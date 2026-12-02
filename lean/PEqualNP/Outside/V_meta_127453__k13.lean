import PEqualNP.Defs
/- SPDX-License-Identifier: Apache-2.0
   Checker and bridge adapted from open-goat/pequalnp-proofs pull request #141322
   (V_meta_126997__k12.lean) by MiguelTorresPerez. Namespace and row payload changed. -/
namespace PEqualNP.Outside.V_meta_127453__k13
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
def w0 : Nat := 18374966859414961920
def w1 : Nat := 18446462603027742720
def w2 : Nat := 17361641481138401520
def w3 : Nat := 12297829382473034410
def w4 : Nat := 14757395258967641292
def w5 : Nat := 18446744069414584320
def w6 : Nat := 18446744073709486080
def w7 : Nat := 18446650250148948650
def w8 : Nat := 17216961135462248174
def w9 : Nat := 18446744072277895850
def w10 : Nat := 187647121205930
def w11 : Nat := 14757395258967588864
def w12 : Nat := 17294086455919964160
def w13 : Nat := 11574427654092267680
def w14 : Nat := 18446744073709529770
def w15 : Nat := 281470681743360
def w16 : Nat := 18432388630850633676
def w17 : Nat := 14757170082422194176
def w18 : Nat := 18446687779573189836
def w19 : Nat := 18441958926089912302
def w20 : Nat := 281470681787050
def w21 : Nat := 2863311530
def w22 : Nat := 5787213827046133840
def w23 : Nat := 71776995251257548
def w24 : Nat := 12249977906276641280
def w25 : Nat := 14757320200119158920
def w26 : Nat := 225176545447116
def w27 : Nat := 18422818335611355050
def w28 : Nat := 18446742978492890880
def w29 : Nat := 18446462603027786410
def w30 : Nat := 6148914691236495360
def w31 : Nat := 71776119077928960
def w32 : Nat := 18442521884633399280
def w33 : Nat := 12297923206033615530
def w34 : Nat := 18374966859163299840
def w35 : Nat := 16204198715729174752
def w36 : Nat := 9838263505978427528
def w37 : Nat := 12297641735351872170
def w38 : Nat := 18014673391583296000
def w39 : Nat := 14757395255531667456
def w40 : Nat := 18384537154654240546
def w41 : Nat := 43690
def w42 : Nat := 6148820867675914240
def w43 : Nat := 264913582878960
def w44 : Nat := 2459565876494641834
def w45 : Nat := 4919131752989213764
def w46 : Nat := 18438018216285503456
def w47 : Nat := 17361588498421825728
def w48 : Nat := 18446744072109465760
def w49 : Nat := 3435973836
def w50 : Nat := 3689330050029789730
def w51 : Nat := 3472328296227680304
def w52 : Nat := 12297829382472990720
def w53 : Nat := 2459565878785256106
def w54 : Nat := 4294945450
def w55 : Nat := 6148914689804861440
def w56 : Nat := 281397667364846
def w57 : Nat := 17216961135462230698
def w58 : Nat := 11574427654260697770
def w59 : Nat := 1085102592318504960
def w60 : Nat := 17357137812790505696
def w61 : Nat := 67555025218437360
def w62 : Nat := 3689348814741897216
def w63 : Nat := 12297829382304604320
def w64 : Nat := 723401728380766730
def w65 : Nat := 12297829379609722880
def w66 : Nat := 4042322160
def w67 : Nat := 18085043209519168250
def w68 : Nat := 3689292520605548544
def w69 : Nat := 281105609588650
def w70 : Nat := 66992066674950382
def w71 : Nat := 11719107999768421026
def w72 : Nat := 18446744069414628010
def w73 : Nat := 14757183328101338124
def w74 : Nat := 71776849222369450
def w75 : Nat := 1012762419733073422
def w76 : Nat := 3684563667122271010
def w77 : Nat := 2459565876494606882
def w78 : Nat := 17361376567555522560
def w79 : Nat := 3689573991001008810
def w80 : Nat := 6124988953138320640
def w81 : Nat := 14757395258967606340
def w82 : Nat := 12297641735351828480
def w83 : Nat := 18446500132452018858
def w84 : Nat := 868082074056920076
def w85 : Nat := 18446744073456906480
def w86 : Nat := 13889313184910721216
def w87 : Nat := 1080880403494997760
def w88 : Nat := 18442521678474969024
def w89 : Nat := 18446725308997431022
def w90 : Nat := 18422537230001766400
def w91 : Nat := 18446743854666219468
def w92 : Nat := 18216212550151630848
def w93 : Nat := 3689348814741940906
def w94 : Nat := 18446737480934750720
def w95 : Nat := 14757395258967623816
def w96 : Nat := 1085102592571146240
def w97 : Nat := 11574427654092270250
def w98 : Nat := 6148914692668172970
def w99 : Nat := 67554819060007104
def w100 : Nat := 4222176191250444
def w101 : Nat := 18446743124521778978
def w102 : Nat := 18446518824149660450
def w103 : Nat := 18442465603381939392
def w104 : Nat := 1085099281151364108
def w105 : Nat := 18446743708637331370
def w106 : Nat := 1152657617789586090
def w107 : Nat := 12249977906108866560
def w108 : Nat := 2459715994191571626
def w109 : Nat := 14757170082994891434
def w110 : Nat := 18446462603027795148
def w111 : Nat := 3038287259199220266
def w112 : Nat := 14757170082422246604
def w113 : Nat := 18378907569219370766
def w114 : Nat := 18379189035606212364
def w115 : Nat := 71777141280145646
def w116 : Nat := 15987159432502824140
def w117 : Nat := 17361641274979971264
def w118 : Nat := 1084821113299406606
def w119 : Nat := 18442520853841248000
def w120 : Nat := 18441677528422547456
def w121 : Nat := 14771750482783227084
def w122 : Nat := 3689573991287335594
def w123 : Nat := 3689573991287291904
def w124 : Nat := 17149969068787280384
def w125 : Nat := 15924971278159598848
def w126 : Nat := 14757395258967638208
def w127 : Nat := 12659530246663416490
def w128 : Nat := 3689480167726754474
def w129 : Nat := 281470681784480
def w130 : Nat := 6149008514797120170
def w131 : Nat := 17361553176610775200
def w132 : Nat := 18446650250148904960
def w133 : Nat := 12297829380182385186
def w134 : Nat := 18446556426588323840
def w135 : Nat := 262705969670826
def w136 : Nat := 18374966859414958080
def w137 : Nat := 150117696964744
def w138 : Nat := 12297829383618359022
def w139 : Nat := 14757245141270676548
def w140 : Nat := 12587190073825341102
def w141 : Nat := 723401731075648170
def w142 : Nat := 6148914691152302160
def w143 : Nat := 12659530246579202730
def w144 : Nat := 17216961134316923562
def w145 : Nat := 14757395256676992068
def w146 : Nat := 18446727516610621680
def w147 : Nat := 17361641477096079360
def w148 : Nat := 62205969867538432
def w149 : Nat := 18398892232440938240
def w150 : Nat := 1229764173535182848
def w151 : Nat := 47851476196393130
def w152 : Nat := 57421771435671756
def w153 : Nat := 3689330050029824682
def w154 : Nat := 6124988953054433280
def w155 : Nat := 6148914691236539050
def w156 : Nat := 225176545394688
def w157 : Nat := 17294086455919968000
def w158 : Nat := 12249977906276638720
def w159 : Nat := 17294097451036244480
def w160 : Nat := 176609055252640
def w161 : Nat := 3689348816746228394
def w162 : Nat := 18446687779573137408
def w163 : Nat := 18446479160126668800
def w164 : Nat := 18446744073709547760
def w165 : Nat := 12297829382473051886
def w166 : Nat := 12297829382472999458
def w167 : Nat := 17216886076613765802
def w168 : Nat := 18446537661876225092
def w169 : Nat := 18446639212082995360
def w170 : Nat := 6872316418017198080
def w171 : Nat := 17361652519204354810
def w172 : Nat := 1085097073538173450
def w173 : Nat := 88304527626320
def w174 : Nat := 14757395257822316680
def w175 : Nat := 17361641479790960800
def w176 : Nat := 281470681805040
def w177 : Nat := 17361641478443520080
def w178 : Nat := 16927600444109941482
def w179 : Nat := 18446744072850505728
def w180 : Nat := 18438018224875438050
def w181 : Nat := 16204200923342365410
def w182 : Nat := 18389322229259435810
def w183 : Nat := 62206846040867020
def w184 : Nat := 18442503124216245984
def w185 : Nat := 18379132960513182732
def w186 : Nat := 13902823983795978432
def w187 : Nat := 18446462809186172976
def w188 : Nat := 18441902704967994572
def w189 : Nat := 17339123139398922400
def w190 : Nat := 22518341739479120
def w191 : Nat := 14766965554206919918
def w192 : Nat := 18389322083230547712
def w193 : Nat := 13511005043687472
def w194 : Nat := 6148895926524396612
def w195 : Nat := 13527593556008217258
def w196 : Nat := 18374967890207113200
def w197 : Nat := 23925373025976320
def w198 : Nat := 14355223815585792
def w199 : Nat := 12321754755499010730
def w200 : Nat := 922126094231666688
def w201 : Nat := 18446649520004508160
def w202 : Nat := 6485282420969986560
def w203 : Nat := 6149102338357701290
def w204 : Nat := 18446649520004505600
def w205 : Nat := 18374966859414918400
def w206 : Nat := 17678305661849825280
def w207 : Nat := 18446726485818470400
def w208 : Nat := 12249977906276658688
def w209 : Nat := 12249977906276606464
def w210 : Nat := 12249977906276642560
def w211 : Nat := 12610271374108305920
def w212 : Nat := 6845575888801649920
def w213 : Nat := 18446744073709527200
def w214 : Nat := 6510615555426900570
def w215 : Nat := 17361553176863419050
def w216 : Nat := 3689330053465746090
def w217 : Nat := 18446744073456885920
def w218 : Nat := 18374961361856821760
def w219 : Nat := 14757320200119123968
def w220 : Nat := 18446556426588367530
def w221 : Nat := 14757183328101335040
def w222 : Nat := 17361641479959390890
def w223 : Nat := 18446641419696186018
def w224 : Nat := 12297829382473054970
def w225 : Nat := 12297829382472993290
def w226 : Nat := 12297829382473031840
def w227 : Nat := 6148914691236515920
def w228 : Nat := 18446612720724707464
def w229 : Nat := 18446744071705233544
def w230 : Nat := 18446744070559908932
def w231 : Nat := 275951648832250
def w232 : Nat := 18446473641093696010
def w233 : Nat := 18446550907555369040
def w234 : Nat := 6149102336926067370
def w235 : Nat := 18446738554676574970
def w236 : Nat := 18446650245854003200
def w237 : Nat := 93823560581120
def w238 : Nat := 11038065953290
def w239 : Nat := 17361464872083148880
def w240 : Nat := 187647121162240
def w241 : Nat := 18446556422293422080
def w242 : Nat := 4919131755279862988
def w243 : Nat := 723578337436019370
def w244 : Nat := 1085367506069793450
def w245 : Nat := 12297652773417781770
def w246 : Nat := 14757395258765525184
def w247 : Nat := 13889313185112837324
def w248 : Nat := 61680
def w249 : Nat := 18085043208171727530
def w250 : Nat := 18446473641093737130
def w251 : Nat := 18446639212082997930
def w252 : Nat := 75058848482372
def w253 : Nat := 18446744072277852160
def w254 : Nat := 18446744070846218240
def w255 : Nat := 52428
def w256 : Nat := 18446744073456844800
def w257 : Nat := 12659524727630441130
def w258 : Nat := 11574438692158220970
def w259 : Nat := 18437962003753520320
def w260 : Nat := 67836294036783296
def w261 : Nat := 18442803153451745216
def w262 : Nat := 17213020434247773922
def w263 : Nat := 17433927567453307072
def w264 : Nat := 3684000708578784032
def w265 : Nat := 17213039186074992624
def w266 : Nat := 18379751934020157184
def w267 : Nat := 14761955157027389440
def w268 : Nat := 18446727173013237920
def w269 : Nat := 18446462946625126480
def w270 : Nat := 9570295239278626
def w271 : Nat := 6148914326164296960
def w272 : Nat := 3689348595698578176
def w273 : Nat := 1030792151280
def w274 : Nat := 17294087486712115440
def w275 : Nat := 6872310514037250560
def w276 : Nat := 18446518897164135082
def w277 : Nat := 18216212550151633032
def w278 : Nat := 18216212550151631940
def w279 : Nat := 6872316419617262090
def w280 : Nat := 18014673391583232000
def w281 : Nat := 432070682126254080
def w282 : Nat := 6148914694099806890
def w283 : Nat := 1085185378065799770
def w284 : Nat := 93827855526570
def w285 : Nat := 17361475910149102170
def w286 : Nat := 18446556422293465770
def w287 : Nat := 6148914689804905130
def w288 : Nat := 93823560624810
def w289 : Nat := 572697258
def w290 : Nat := 71777214456793770
def w291 : Nat := 3689348814455614122
def w292 : Nat := 18446744073423202986
def w293 : Nat := 281470681784994
def w294 : Nat := 14757170082422237866
def w295 : Nat := 11529390970613312000
def w296 : Nat := 768438411859722410
def w297 : Nat := 18446462603027760196
def w298 : Nat := 14757395257687572608
def w299 : Nat := 18446567464654274560
def w300 : Nat := 6872316419617259520
def w301 : Nat := 11574532515718799520
def w302 : Nat := 274877907008000
def w303 : Nat := 14757178912874956808
def w304 : Nat := 281470681763920
def w305 : Nat := 6148820870539225770
def w306 : Nat := 4557407708860328490
def w307 : Nat := 18446725308997413546
def w308 : Nat := 1085190896846110720
def w309 : Nat := 14757390843741259976
def w310 : Nat := 14757324615345540236
def w311 : Nat := 17294091953478104320
def w312 : Nat := 18446738554676554410
def w313 : Nat := 1085097077580475050
def w314 : Nat := 18446650249896304800
def w315 : Nat := 93823560601680
def w316 : Nat := 18446655769181924010
def w317 : Nat := 14757320200119176396
def w318 : Nat := 17361647000171376880
def w319 : Nat := 17361553176610795760
def w320 : Nat := 18374873400926600960
def w321 : Nat := 14757253971723439180
def w322 : Nat := 18446744069414625440
def w323 : Nat := 18446567460359372800
def w324 : Nat := 14757432784955943594
def w325 : Nat := 37529424276138
def w326 : Nat := 17361652515162073770
def w327 : Nat := 11038065994410
def w328 : Nat := 187647121203360
def w329 : Nat := 18446556426335703120
def w330 : Nat := 1085279201373760170
def w331 : Nat := 176609055255210
def w332 : Nat := 4557430888445127210
def w333 : Nat := 18446462601596152490
def w334 : Nat := 17361376567723993770
def w335 : Nat := 281473545054890
def w336 : Nat := 258290743306986
def w337 : Nat := 18446508962904746538
def w338 : Nat := 192062347587246
def w339 : Nat := 18446744072143151778
def w340 : Nat := 18446744069987281578
def w341 : Nat := 187647121223406
def w342 : Nat := 18446650250148913698
def w343 : Nat := 18446744072277893280
def w344 : Nat := 12297829379609764000
def w345 : Nat := 6148914689804882000
def w346 : Nat := 275951648811690
def w347 : Nat := 18446650250148946080
def w348 : Nat := 18446556426588344400
def w349 : Nat := 18422818335527467690
def w350 : Nat := 47851476364167850
def w351 : Nat := 18446742978492887040
def w352 : Nat := 280375465144320
def w353 : Nat := 193166154181290
def w354 : Nat := 18374966859414909696
def w355 : Nat := 18085043209519147690
def w356 : Nat := 723401728380807850
def w357 : Nat := 14757395258967591948
def w358 : Nat := 2290649224
def w359 : Nat := 1145324612
def w360 : Nat := 5497853135693827148
def w361 : Nat := 14468034567615334600
def w362 : Nat := 14178673876263027908
def w363 : Nat := 10127624197330734220
def w364 : Nat := 18446744070762025040
def w365 : Nat := 6149102336926023680
def w366 : Nat := 12297923203170304000
def w367 : Nat := 18446462601596108800
def w368 : Nat := 18446462600164474880
def w369 : Nat := 9838263507123752140
def w370 : Nat := 18446674533894045888
def w371 : Nat := 18446744072648442048
def w372 : Nat := 18446475848706886668
def w373 : Nat := 3689573990428311552
def w374 : Nat := 18084954904991541930
def w375 : Nat := 1085367505901322240
def w376 : Nat := 12297818344407081120
def w377 : Nat := 6148909172203540560
def w378 : Nat := 14757382013288497344
def w379 : Nat := 12297917687000660730
def w380 : Nat := 18446744069414646000
def w381 : Nat := 17294102948594384640
def w382 : Nat := 18446744069667225600
def w383 : Nat := 17361658034195005440
def w384 : Nat := 868082077290777804
def w385 : Nat := 18446727516610560000
def w386 : Nat := 18446650248717314730
def w387 : Nat := 187649984473770
def w388 : Nat := 17361641481138339840
def w389 : Nat := 12297829383904668330
def w390 : Nat := 12297829379609766570
def w391 : Nat := 1085086035472220160
def w392 : Nat := 18446462598732840960
def w393 : Nat := 4294901760

def s0_T : Nat := 3327647950551526958
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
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
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [4,32]
def s0_QM : List Nat := [1,16,64,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 2 4 16 17 255 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 12609708415564820222
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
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
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[4,9,10,15],[0,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [16,512,1024,32768]
def s1_QM : List Nat := [1,256,4096,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_d_3 : List (List Nat) := [[w3,w4,w2,w0]]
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
set_option maxHeartbeats 0 in
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,5],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,32]
def s2_QM : List Nat := [1,2,16,64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 2 4 16 17 255 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_d_2 : List (List Nat) := [[w3,w4,w2]]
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

def s3_T : Nat := 16918030148870662856
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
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
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,9,14],[1,2,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,512,16384]
def s3_QM : List Nat := [2,4,256,1024,4096]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_d_3 : List (List Nat) := [[w3,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 1 = s3_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 12306273760625339080
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ p ∈ s4_Z, SliceProp true s4_R s4_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,6,13],[1,2,4,5,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,64,8192]
def s4_QM : List Nat := [2,4,16,32,4096]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 31 3 5 32 1057 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_d_3 : List (List Nat) := [[w3,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 1 = s4_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 12460524401540771052
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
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
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[5,6,11,13],[4,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [32,64,2048,8192]
def s5_QM : List Nat := [16,512,4096,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_d_3 : List (List Nat) := [[w3,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 1 = s5_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 12304021926451391168
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s6_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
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
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[7,11,13],[3,5,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [128,2048,8192]
def s6_QM : List Nat := [8,32,1024,4096,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_d_3 : List (List Nat) := [[w3,w4,w2,w0]]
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

def s7_T : Nat := 12451517064844979404
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s7_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_Z : List SliceD := [(18374966859414961920,3,[0,1,2],false)]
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
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[7,11,13],[5,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [128,2048,8192]
def s7_QM : List Nat := [32,256,512,4096,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 31 3 5 32 1057 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_3 : List (List Nat) := [[w3,w4,w2,w0]]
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

def s8_T : Nat := 1080317444951510782
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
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
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[4,9,10],[8,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [16,512,1024]
def s8_QM : List Nat := [256,4096,8192,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 15 3 4 16 273 4095 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_d_3 : List (List Nat) := [[w3,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 1 = s8_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 7378697629483820646
def s9_R : List Nat := [0,1]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ p ∈ s9_Z, SliceProp true s9_R s9_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4]
def s9_QM : List Nat := [1,8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 3 2 2 4 5 15 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_d_2 : List (List Nat) := [[w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_x_2 := toC16 s9_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_2 : 1 = s9_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 7668058320836127338
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (17361641481138401520,3,[0,1],false) := mkSlice (w := 4) s10_B s9_B s9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_Z : List SliceD := [(17361641481138401520,3,[0,1],false)]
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
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,5,6],[2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,32,64]
def s10_QM : List Nat := [4,16,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 7 3 3 8 73 511 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [736]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_x_3 := toC16 s10_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_3 : 1 = s10_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 4485090715960753726
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s11_B s9_B s9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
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
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,4,5],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,16,32]
def s11_QM : List Nat := [1,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 3 5 2 4 341 1023 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [480]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_x_3 := toC16 s11_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_3 : 1 = s11_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 1880844493789993498
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s12_B s9_B s9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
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
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,16]
def s12_QM : List Nat := [1,4,32,64,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 31 2 5 32 33 1023 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [480]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_x_3 := toC16 s12_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_3 : 1 = s12_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 274160810678158286
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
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
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,7,8],[0,5,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,128,256]
def s13_QM : List Nat := [1,32,1024,4096,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 31 3 5 32 1057 32767 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_d_4 : List (List Nat) := [[w3,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [1504]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 1 = s13_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 1152376138517843966
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s14_B s11_B s11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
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
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,4,7,8,11],[0,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,16,128,256,2048]
def s14_QM : List Nat := [1,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 3 6 2 4 1365 4095 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_d_4 : List (List Nat) := [[w3,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [2784]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_4 : 1 = s14_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 542692035921446792
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s15_B s12_B s12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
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
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[7,9,10],[1,2,5,6,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [128,512,1024]
def s15_QM : List Nat := [2,4,32,64,2048,8192,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 255 3 8 256 65793 16777215 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_4 : List (List Nat) := [[w3,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [1248]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_4 : 1 = s15_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 12304054911800232128
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (17361376567555522560,3,[0,1,3],false) := mkSlice (w := 20) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (14757170082422194176,3,[0,2,3],false) := mkSlice (w := 18) s16_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_Z : List SliceD := [(18374966859414961920,4,[0,1,2,4],false),(17361376567555522560,3,[0,1,3],false),(14757170082422194176,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_Z_ok : ∀ p ∈ s16_Z, SliceProp true s16_R s16_T p := by
  intro p hp
  simp only [s16_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s16_s_0
  · exact s16_s_1
  · exact s16_s_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[11,14,22,23,25,31],[3,9,10,17,19,20,24,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2048,16384,4194304,8388608,33554432,2147483648]
def s16_QM : List Nat := [8,512,1024,131072,524288,1048576,16777216,1073741824]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 3 3 255 6 8 256 1103823438081 281474976710655 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_P : List (List Nat) := [[0,2,1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_d_5 : List (List Nat) := [[w3,w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 6 [8448]) s16_cfg (LevelN_nil true s16_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_x_5 := toC16 s16_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_5 : 1 = s16_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 7957419012188434030
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (17361641481138401520,3,[0,1],false) := mkSlice (w := 4) s17_B s9_B s9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_Z : List SliceD := [(17361641481138401520,3,[0,1],false)]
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
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,32,64]
def s17_QM : List Nat := [1,128]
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
def s17_d_3 : List (List Nat) := [[w3,w4,w2]]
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

def s18_T : Nat := 30962719891783790
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s18_B s17_B s17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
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
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,5,6],[0,7,11,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,32,64]
def s18_QM : List Nat := [1,128,2048,8192,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 31 5 5 32 1082401 33554431 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_d_4 : List (List Nat) := [[w3,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [2016]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_x_4 := toC16 s18_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_n_4 : 1 = s18_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 7993448358971600622
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,7,15)]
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
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[5,6,7,9,10,11,13,14],[4,8,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [32,64,128,512,1024,2048,8192,16384]
def s19_QM : List Nat := [16,256,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 7 8 3 8 2396745 16777215 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_d_4 : List (List Nat) := [[w3,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [2784]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_x_4 := toC16 s19_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_4 : 1 = s19_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 2170205185142300190
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s20_B s9_B s9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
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
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,4],[0,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,16]
def s20_QM : List Nat := [1,32,64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 7 3 3 8 73 511 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [736]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_x_3 := toC16 s20_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_3 : 1 = s20_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 574780672900204538
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (1229782938247303441,3,[2,3],false) := mkSlice (w := 0) s21_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (1085102592571150095,4,[0,3,1],false) := mkSlice (w := 0) s21_B s17_B s17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_Z : List SliceD := [(1229782938247303441,3,[2,3],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[0,3,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_Z_ok : ∀ p ∈ s21_Z, SliceProp true s21_R s21_T p := by
  intro p hp
  simp only [s21_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s21_s_0
  · exact s21_s_1
  · exact s21_s_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,6,7,8,9,10],[0,2,11,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,64,128,256,512,1024]
def s21_QM : List Nat := [1,4,2048,8192,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 3 3 31 6 5 32 34636833 1073741823 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_P : List (List Nat) := [[0,2,1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5 : List (List Nat) := [[w3,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 11 [135431108452947424]) s21_cfg (LevelN_nil true s21_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_x_5 := toC16 s21_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_n_5 : 1 = s21_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 434041037028460038
def s22_R : List Nat := [0,1,2]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s22_B s9_B s9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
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
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2],[0,3,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4]
def s22_QM : List Nat := [1,8,32,64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 15 2 4 16 17 255 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [480]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_x_3 := toC16 s22_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_n_3 : 1 = s22_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 503847896420845310
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s23_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s23_B s17_B s17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false),(6148914691236517205,3,[1,2,3],false),(18374966859414961920,4,[0,1,2],false),(1085102592571150095,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_Z_ok : ∀ p ∈ s23_Z, SliceProp true s23_R s23_T p := by
  intro p hp
  simp only [s23_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact s23_s_0
  · exact s23_s_1
  · exact s23_s_2
  · exact s23_s_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,2,3,4,9,10],[0,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,4,8,16,512,1024]
def s23_QM : List Nat := [1,2048,4096,8192,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 4 4 31 6 5 32 34636833 1073741823 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_P : List (List Nat) := [[3,2,0,1,4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_4 : List (List Nat) := [[w3,w4,w8,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [2]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_x_4 := toC16 s23_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_n_4 : 1 = s23_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_5 : List (List Nat) := [[w3,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 1) (nx := s23_x_4) (decHints s23_P 25 [149484104159798082,197871665184]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_x_5 := toC16 s23_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_n_5 : 1 = s23_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 572528838726256626
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (12297829382473034410,3,[3,1,2],true) := mkSlice (w := 1) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (1229782938247303441,3,[2,3],false) := mkSlice (w := 0) s24_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (14757395258967641292,4,[2,0,3],false) := mkSlice (w := 2) s24_B s12_B s12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_Z : List SliceD := [(12297829382473034410,3,[3,1,2],true),(1085102592571150095,3,[3,0,1],false),(1229782938247303441,3,[2,3],false),(14757395258967641292,4,[2,0,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_Z_ok : ∀ p ∈ s24_Z, SliceProp true s24_R s24_T p := by
  intro p hp
  simp only [s24_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact s24_s_0
  · exact s24_s_1
  · exact s24_s_2
  · exact s24_s_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,6,7,8,9,10],[0,2,3,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,64,128,256,512,1024]
def s24_QM : List Nat := [1,4,8,2048,8192,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 4 4 127 6 7 128 34630287489 4398046511103 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_P : List (List Nat) := [[2,0,1,4,3,5,6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_d_4 : List (List Nat) := [[w4,w2,w67,w0],[w3,w4,w2,w0,w32],[w87,w3,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 6 [1184034]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_x_4 := toC16 s24_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_n_4 : 3 = s24_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_d_5 : List (List Nat) := [[w3,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 3) (nx := s24_x_4) (decHints s24_P 28 [1157442709608202496,1729677284606978]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_x_5 := toC16 s24_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_n_5 : 1 = s24_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 121036086849700270
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s25_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (6148914691236517205,4,[1,3,2],false) := mkSlice (w := 0) s25_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s25_B s20_B s20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(6148914691236517205,4,[1,3,2],false),(1085102592571150095,4,[0,1,3],false)]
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
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,7,8],[0,6,9,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,128,256]
def s25_QM : List Nat := [1,64,512,1024,4096,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 3 3 63 3 6 64 4161 262143 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_P : List (List Nat) := [[0,1,2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_d_5 : List (List Nat) := [[w3,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 14 [2657158998361243904,30]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_x_5 := toC16 s25_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_n_5 : 1 = s25_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 2232130624925867770
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s26_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s26_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s26_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s26_B s20_B s20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(3689348814741910323,4,[0,2,3],false),(6148914691236517205,4,[2,1,3],false),(18374966859414961920,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_Z_ok : ∀ p ∈ s26_Z, SliceProp true s26_R s26_T p := by
  intro p hp
  simp only [s26_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact s26_s_0
  · exact s26_s_1
  · exact s26_s_2
  · exact s26_s_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,5,6,10,11,12],[2,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,32,64,1024,2048,4096]
def s26_QM : List Nat := [4,256,8192,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 4 4 31 6 5 32 34636833 1073741823 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_P : List (List Nat) := [[0,2,3,1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_d_5 : List (List Nat) := [[w3,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 12 [16293463998075056864,1]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_x_5 := toC16 s26_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_n_5 : 1 = s26_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 8902659752829164
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (14757395258967641292,4,[4,3,2,0],true) := mkSlice (w := 2) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (9838263505978427528,3,[4,3,2],true) := mkSlice (w := 3) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (67555025218437360,4,[0,1,4],false) := mkSlice (w := 4) s27_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s27_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (23925738098196565,4,[1,4,2],false) := mkSlice (w := 0) s27_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s27_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (14355442858917939,4,[4,0,2],false) := mkSlice (w := 0) s27_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s27_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SliceProp true s27_R s27_T (71777214294589695,6,[1,0,4,2],false) := mkSlice (w := 0) s27_B s26_B s26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_Z : List SliceD := [(14757395258967641292,4,[4,3,2,0],true),(9838263505978427528,3,[4,3,2],true),(67555025218437360,4,[0,1,4],false),(2459565876494606882,4,[2,3,4],false),(23925738098196565,4,[1,4,2],false),(3472328296227680304,4,[0,3,4],false),(14355442858917939,4,[4,0,2],false),(17361641481138401520,6,[0,1,3,4],false),(71777214294589695,6,[1,0,4,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_Z_ok : ∀ p ∈ s27_Z, SliceProp true s27_R s27_T p := by
  intro p hp
  simp only [s27_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s27_s_0
  · exact s27_s_1
  · exact s27_s_2
  · exact s27_s_3
  · exact s27_s_4
  · exact s27_s_5
  · exact s27_s_6
  · exact s27_s_7
  · exact s27_s_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(5,[(3,1,2)]),(6,[]),(7,[]),(8,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[3,6,13,15,17,18,20],[1,4,9,12,14,21,22,25,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [8,64,8192,32768,131072,262144,1048576]
def s27_QM : List Nat := [2,16,512,4096,16384,2097152,4194304,33554432,536870912,2147483648]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 10 10 1023 7 10 1024 (ofL [1127000493261825,1]) (ofL [1152921504606846975,1023]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_P : List (List Nat) := [[0,2,3,1,5,7,4,8,9,6,10,11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_d_5 : List (List Nat) := [[w23,w3,w4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 12 [168246841520133]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_x_5 := toC16 s27_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_n_5 : 1 = s27_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_d_6 : List (List Nat) := [[w3,w4,w2,w0,w1,w18],[w68,w3,w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 1) (nx := s27_x_5) (decHints s27_P 55 [16149943457518138416,3027826393481219649,73469371498038016,4681749365570]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_x_6 := toC16 s27_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_n_6 : 2 = s27_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_d_7 : List (List Nat) := [[w3,w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 2) (nx := s27_x_6) (decHints s27_P 40 [7089055139936821730,804492327901204770,8899464884705]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_x_7 := toC16 s27_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_n_7 : 1 = s27_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 8 := lowSearch s27_B s27_l_7 (by decide +kernel)

def s28_T : Nat := 9006297313705774
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (281470681808895,4,[3,0,1,2],false) := mkSlice (w := 0) s28_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (9838263505978427528,3,[4,2,3],true) := mkSlice (w := 3) s28_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (4919131752989213764,3,[4,2,3],true) := mkSlice (w := 2) s28_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (72340172838076673,3,[3,4],false) := mkSlice (w := 0) s28_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (23925738098196565,3,[4,1,2],false) := mkSlice (w := 0) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (1095216660735,3,[0,1,2],false) := mkSlice (w := 0) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6 : SliceProp true s28_R s28_T (5787213827046133840,4,[3,1,4],false) := mkSlice (w := 4) s28_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_7 : SliceProp true s28_R s28_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s28_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_8 : SliceProp true s28_R s28_T (14355442858917939,4,[0,4,2],false) := mkSlice (w := 0) s28_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_9 : SliceProp true s28_R s28_T (67555025218437360,4,[0,4,1],false) := mkSlice (w := 4) s28_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_10 : SliceProp true s28_R s28_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s28_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_11 : SliceProp true s28_R s28_T (71777214294589695,6,[0,4,1,2],false) := mkSlice (w := 0) s28_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_12 : SliceProp true s28_R s28_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s28_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_13 : SliceProp true s28_R s28_T (17361641481138401520,6,[3,0,1,4],false) := mkSlice (w := 4) s28_B s25_B s25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_Z : List SliceD := [(281470681808895,4,[3,0,1,2],false),(9838263505978427528,3,[4,2,3],true),(4919131752989213764,3,[4,2,3],true),(72340172838076673,3,[3,4],false),(23925738098196565,3,[4,1,2],false),(1095216660735,3,[0,1,2],false),(5787213827046133840,4,[3,1,4],false),(3472328296227680304,4,[0,3,4],false),(14355442858917939,4,[0,4,2],false),(67555025218437360,4,[0,4,1],false),(3689348814741910323,6,[0,2,3,4],false),(71777214294589695,6,[0,4,1,2],false),(6148914691236517205,6,[1,2,3,4],false),(17361641481138401520,6,[3,0,1,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_Z_ok : ∀ p ∈ s28_Z, SliceProp true s28_R s28_T p := by
  intro p hp
  simp only [s28_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s28_s_0
  · exact s28_s_1
  · exact s28_s_2
  · exact s28_s_3
  · exact s28_s_4
  · exact s28_s_5
  · exact s28_s_6
  · exact s28_s_7
  · exact s28_s_8
  · exact s28_s_9
  · exact s28_s_10
  · exact s28_s_11
  · exact s28_s_12
  · exact s28_s_13
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(6,[(1,0,1)]),(7,[]),(7,[(1,0,1)]),(8,[]),(8,[(0,0,2)]),(8,[(2,0,2)]),(8,[(2,0,2),(2,1,3)]),(8,[(0,1,2)]),(8,[(2,1,2),(2,0,3)]),(8,[(2,1,2)]),(9,[]),(9,[(1,0,2)]),(10,[]),(11,[]),(11,[(1,0,1)]),(12,[]),(12,[(1,0,2)]),(12,[(1,2,3)]),(12,[(3,2,3)]),(13,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,2,3,5,8,11,12,13,14,15,16,17,18,20],[0,4,6,7,21,22,24,25,26,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,4,8,32,256,2048,4096,8192,16384,32768,65536,131072,262144,1048576]
def s28_QM : List Nat := [1,16,64,128,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 27 27 8191 14 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,3]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_P : List (List Nat) := [[3,1,10,5,0,2,4,6,8,17,20,21,19,22,11,14],[9,12,23,26,25,27,34,33,35,24,30,31,38,46,37,40],[41,28,45,54,59,89,29,36,48,57,79,88,32,39,42,49],[50,52,55,58,60,64,65,18,68,7,92,95,16,44,51,53],[61,63,70,75,76,87,90,94,98,121,43,47,56,62,66,67],[69,71,72,74,80,84,86,91,93,96,101,103,144,73,81,82],[83,85,100,102,107,108,110,111,116,122,125,127,128,130,131,134],[138,15,77,78,99,104,105,106,109,113,114,117,118,119,123,124],[129,133,137,139,141,145,147,158,162,13,97,112,115,120,126,132],[135,136,140,142,143,146,148,149,152,154,155,157,161,150,151,153],[156,159,160,163,164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_2 : List (List Nat) := [[w23,w180,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_2 : LevelN true s28_T 2 s28_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [0]) s28_cfg (LevelN_nil true s28_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_x_2 := toC16 s28_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_n_2 : 1 = s28_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_3 : List (List Nat) := [[w23,w3,w46,w1],[w23,w8,w46,w1],[w8,w0,w259,w1],[w23,w8,w113,w1],[w260,w8,w0,w1],[w8,w0,w261,w1],[w99,w23,w19,w1],[w100,w23,w19,w1],[w23,w8,w88,w1],[w0,w180,w1,w18],[w23,w181,w0,w1],[w23,w8,w114,w1],[w23,w262,w0,w1],[w115,w4,w46,w1],[w19,w32,w1,w101],[w40,w46,w19,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 1) (nx := s28_x_2) (decHints s28_P 10 [12730280549556136704,10]) s28_cfg s28_l_2 s28_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_x_3 := toC16 s28_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_n_3 : 16 = s28_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_4_0 : List (List Nat) := [[w8,w2,w0,w1,w102],[w69,w4,w35,w0,w1],[w8,w2,w0,w182,w1],[w50,w8,w0,w32,w1],[w4,w0,w46,w1,w7],[w74,w4,w35,w0,w1],[w183,w8,w2,w0,w1],[w116,w8,w0,w32,w1],[w3,w0,w46,w1,w18],[w23,w3,w35,w0,w1],[w3,w8,w0,w103,w1],[w3,w4,w46,w1,w28],[w3,w4,w0,w184,w1],[w8,w0,w46,w1,w18],[w23,w35,w8,w0,w1],[w8,w0,w113,w1,w18]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4_0 : LevelN true s28_T 4 s28_d_4_0 := levelStep_fast (nl := 16) (nx := s28_x_3) (decHints s28_P 21 [4255350453416734721,935459001460636780]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_4_1 : List (List Nat) := [[w8,w263,w0,w1],[w23,w75,w8,w0,w1],[w47,w0,w19,w1],[w23,w2,w19,w1],[w70,w104,w0,w1,w18],[w8,w0,w103,w1,w18],[w8,w0,w103,w1],[w8,w0,w185,w1,w18],[w8,w0,w88,w1,w18],[w23,w8,w47,w0,w1],[w8,w0,w88,w1],[w8,w47,w0,w1,w28],[w31,w8,w47,w0,w1],[w181,w0,w1,w18],[w8,w0,w114,w1,w18],[w23,w104,w8,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4_1 : LevelN true s28_T 4 s28_d_4_1 := levelStep_fast (nl := 16) (nx := s28_x_3) (decHints s28_P 58 [16500712998177931489,13596649919499710476,16162094151625744667,14712702245430922675,1220493349274739696,76298641436]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_4_2 : List (List Nat) := [[w23,w8,w2,w1,w28],[w99,w23,w8,w0,w1],[w100,w23,w8,w0,w1],[w264,w8,w0,w46,w1],[w4,w0,w46,w1,w89],[w4,w8,w46,w1,w28],[w56,w4,w35,w0,w1],[w115,w4,w35,w0,w1],[w31,w4,w8,w113,w1],[w2,w0,w19,w1,w102],[w56,w4,w60,w0,w1],[w4,w8,w0,w184,w1],[w4,w265,w8,w0,w1],[w8,w117,w0,w1,w28],[w31,w186,w8,w0,w1],[w2,w40,w16,w1,w101]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4_2 : LevelN true s28_T 4 s28_d_4_2 := levelStep_fast (nl := 16) (nx := s28_x_3) (decHints s28_P 17 [2165026477036056795,5571149900]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_4_3 : List (List Nat) := [[w148,w2,w40,w16,w1],[w40,w19,w32,w1],[w60,w0,w40,w19,w1],[w118,w0,w40,w19,w1],[w31,w2,w40,w19,w1],[w2,w0,w19,w1,w101],[w4,w40,w32,w1,w101],[w148,w4,w40,w32,w1],[w69,w4,w60,w0,w1],[w99,w23,w4,w27,w1],[w100,w23,w4,w27,w1],[w99,w23,w3,w16,w1],[w100,w23,w3,w16,w1],[w2,w0,w19,w1,w187],[w56,w60,w0,w16,w1],[w70,w118,w16,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4_3 : LevelN true s28_T 4 s28_d_4_3 := levelStep_fast (nl := 16) (nx := s28_x_3) (decHints s28_P 27 [1216038986080585216,13315942725396290652,65563]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_4_4 : List (List Nat) := [[w2,w16,w19,w119,w1],[w70,w2,w16,w120,w1],[w56,w70,w2,w16,w1],[w117,w0,w19,w1],[w23,w3,w4,w88,w1],[w23,w3,w4,w114,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4_4 : LevelN true s28_T 4 s28_d_4_4 := levelStep_fast (nl := 16) (nx := s28_x_3) (decHints s28_P 11 [8122161399378192]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_4 : List (List Nat) := ((s28_d_4_0 ++ s28_d_4_1) ++ (s28_d_4_2 ++ (s28_d_4_3 ++ s28_d_4_4)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := (LevelN_append (LevelN_append s28_l_4_0 s28_l_4_1) (LevelN_append s28_l_4_2 (LevelN_append s28_l_4_3 s28_l_4_4)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_x_4 := toC16 s28_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_n_4 : 70 = s28_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_5_0 : List (List Nat) := [[w76,w8,w2,w0,w1],[w4,w35,w0,w27,w1],[w4,w8,w2,w0,w90,w1],[w69,w4,w8,w2,w0,w1],[w50,w8,w2,w0,w1],[w4,w35,w0,w1,w7],[w4,w8,w0,w32,w1,w7],[w74,w4,w8,w2,w0,w1],[w116,w8,w2,w0,w1],[w4,w8,w2,w0,w149,w1],[w42,w4,w8,w0,w32,w1],[w3,w35,w0,w16,w1],[w3,w35,w0,w1,w18]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5_0 : LevelN true s28_T 5 s28_d_5_0 := levelStep_fast (nl := 70) (nx := s28_x_4) (decHints s28_P 114 [73750711670670049,102475927090036961,2166261932449252321,1156317900337819920,1233142976693476624,842472257880895760,13046388350746603521,12760128299493036035,295499038658829]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_5_1 : List (List Nat) := [[w3,w8,w0,w32,w1,w18],[w23,w3,w8,w2,w0,w1],[w3,w4,w0,w46,w1],[w3,w4,w35,w0,w1,w28],[w31,w3,w4,w35,w0,w1],[w56,w3,w4,w2,w0,w1],[w3,w4,w0,w32,w1,w89],[w115,w3,w4,w2,w0,w1],[w51,w2,w0,w19,w1],[w51,w8,w2,w0,w1,w28],[w31,w51,w8,w2,w0,w1],[w35,w8,w0,w16,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5_1 : LevelN true s28_T 5 s28_d_5_1 := levelStep_fast (nl := 70) (nx := s28_x_4) (decHints s28_P 79 [8093577575121120,12745251816846110779,5844547864815734285,2378148474495619329,1733904557189226843,3319154991255195672,3870976]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_5_2 : List (List Nat) := [[w75,w8,w0,w16,w1],[w70,w2,w16,w1],[w8,w2,w0,w1,w91],[w35,w8,w0,w1,w18],[w75,w8,w0,w1,w18],[w2,w0,w19,w1,w18],[w70,w2,w0,w1,w18],[w8,w0,w32,w1,w18],[w61,w8,w0,w1,w18],[w8,w47,w0,w1,w18],[w8,w47,w0,w1],[w104,w8,w0,w1,w18],[w8,w2,w0,w1,w18,w28],[w31,w8,w2,w0,w1,w18],[w23,w8,w2,w0,w1,w18],[w23,w8,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5_2 : LevelN true s28_T 5 s28_d_5_2 := levelStep_fast (nl := 70) (nx := s28_x_4) (decHints s28_P 252 [135389524196879120,16145754313466080017,1157462561212408098,1157430331228360225,1419673887478517774,17361659207745540188,2378480143433851137,2383003441409622290,2440969690002887361,6774011981977481952,9430687487699616226,16212991793672082400,1217292413676282112,558728928550782673,5426279063500099600,10286537212124023692,1220773595788021776,9016770682922535121,11313061131055079552,17708732086812479232,155867739321016608]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_5_3 : List (List Nat) := [[w4,w8,w0,w46,w1],[w4,w35,w0,w19,w1],[w4,w35,w0,w1,w89],[w4,w35,w8,w0,w1,w28],[w31,w4,w35,w8,w0,w1],[w4,w8,w0,w113,w1],[w75,w4,w0,w19,w1],[w75,w4,w8,w0,w1,w28],[w31,w75,w4,w8,w0,w1],[w4,w8,w2,w0,w120,w1],[w56,w4,w8,w2,w0,w1],[w76,w2,w0,w19,w1],[w4,w60,w0,w19,w1],[w118,w4,w0,w19,w1],[w4,w2,w0,w120,w19,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5_3 : LevelN true s28_T 5 s28_d_5_3 := levelStep_fast (nl := 70) (nx := s28_x_4) (decHints s28_P 147 [12683475889485492448,12469911079733632515,72122468998910011,436586384888741137,72529289092919568,7710229687303867905,12687800595135246816,72356664975626246,125271826754442271,1225261769264270870,5904518247426821648,6561205557347661233,1114384]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_5_4 : List (List Nat) := [[w56,w4,w2,w0,w19,w1],[w4,w8,w0,w32,w1,w89],[w115,w4,w8,w2,w0,w1],[w4,w8,w2,w0,w266,w1],[w150,w4,w8,w0,w32,w1],[w8,w2,w0,w1,w28,w91],[w31,w4,w8,w2,w1,w28],[w31,w121,w8,w2,w0,w1],[w121,w8,w2,w0,w1],[w2,w40,w16,w1],[w2,w0,w40,w19,w1],[w4,w40,w32,w1],[w31,w4,w2,w40,w1],[w4,w2,w0,w40,w1,w101]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5_4 : LevelN true s28_T 5 s28_d_5_4 := levelStep_fast (nl := 70) (nx := s28_x_4) (decHints s28_P 131 [74152099185815824,13476741513219273072,17438221610612908535,1013329767765696802,1067389465916146402,1333336527740147437,17815959091419737362,7574774182217519491,2314973836451843872,1290073443449307254,17879121401061840753,1773350801]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_5_5 : List (List Nat) := [[w148,w4,w2,w0,w40,w1],[w31,w77,w4,w2,w1,w28],[w69,w22,w4,w2,w0,w1],[w74,w22,w4,w2,w0,w1],[w74,w4,w2,w27,w1],[w4,w2,w0,w90,w7],[w4,w2,w149,w27,w1],[w3,w4,w2,w0,w1,w102],[w3,w2,w0,w188,w1],[w4,w60,w0,w27,w1],[w4,w2,w0,w90,w19,w1],[w69,w4,w2,w0,w19,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5_5 : LevelN true s28_T 5 s28_d_5_5 := levelStep_fast (nl := 70) (nx := s28_x_4) (decHints s28_P 50 [4927748543989944299,1519308663706183185,12686094861491135553,17429213488644161795,82]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_5_6 : List (List Nat) := [[w56,w4,w2,w0,w27,w1],[w4,w2,w0,w27,w1,w102],[w76,w4,w2,w0,w1,w102],[w76,w4,w267,w2,w0,w1],[w4,w47,w0,w27,w1],[w23,w4,w2,w27,w1],[w4,w2,w0,w27,w1,w268],[w4,w189,w2,w0,w1,w105],[w4,w2,w0,w27,w1,w269],[w69,w190,w4,w2,w0,w1],[w4,w2,w27,w119,w1],[w2,w0,w27,w188,w1],[w4,w2,w0,w90,w105]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5_6 : LevelN true s28_T 5 s28_d_5_6 := levelStep_fast (nl := 70) (nx := s28_x_4) (decHints s28_P 67 [1259900692249734609,2384145425320988747,11196196274527330574,16235782754698015200,16578138774192587008,5648]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_5_7 : List (List Nat) := [[w191,w2,w0,w1,w18],[w3,w4,w2,w0,w182,w1],[w50,w3,w4,w0,w32,w1],[w74,w3,w4,w2,w1,w28],[w183,w3,w4,w2,w0,w1],[w3,w4,w116,w0,w32,w1],[w23,w51,w3,w2,w0,w1],[w3,w47,w0,w16,w1],[w23,w3,w2,w16,w1],[w3,w2,w192,w16,w1],[w3,w60,w0,w16,w1],[w56,w3,w2,w0,w16,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5_7 : LevelN true s28_T 5 s28_d_5_7 := levelStep_fast (nl := 70) (nx := s28_x_4) (decHints s28_P 75 [2454744371973652705,382718282638823457,8940015865286040752,2385236209573055249,5859430725946884370,346419181080801]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_5_8 : List (List Nat) := [[w193,w2,w0,w19,w1],[w60,w2,w0,w16,w19,w1],[w60,w0,w16,w19,w1],[w118,w0,w16,w19,w1],[w78,w2,w0,w16,w19,w1],[w43,w2,w0,w16,w19,w1],[w70,w2,w16,w19,w1],[w2,w0,w19,w1,w91],[w2,w0,w16,w120,w19,w1],[w56,w2,w0,w16,w19,w1],[w3,w2,w0,w16,w1,w187],[w3,w2,w16,w119,w1],[w3,w117,w0,w16,w1],[w194,w3,w4,w0,w32,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5_8 : LevelN true s28_T 5 s28_d_5_8 := levelStep_fast (nl := 70) (nx := s28_x_4) (decHints s28_P 131 [76597533674774785,14776375502206730497,7758597908462633217,1087251364940525931,1216008372779421211,76578854840177120,2436994942864830705,1216554716804219154,13916424251413487916,3474809420462019066,21130143629381856,1]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_5_9 : List (List Nat) := [[w3,w4,w0,w103,w1,w18],[w3,w4,w0,w103,w1],[w3,w4,w0,w185,w1,w18],[w3,w4,w0,w88,w1,w18],[w23,w3,w4,w47,w0,w1],[w3,w4,w0,w88,w1],[w3,w4,w47,w0,w1,w28],[w31,w3,w4,w47,w0,w1],[w3,w4,w0,w114,w1,w18],[w23,w104,w3,w4,w0,w1],[w23,w3,w4,w2,w1,w28]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5_9 : LevelN true s28_T 5 s28_d_5_9 := levelStep_fast (nl := 70) (nx := s28_x_4) (decHints s28_P 54 [580484450765490140,33778048181405136,18278281552948487,1147430045556715595,10223717475851050897,640017]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_5_10 : List (List Nat) := [[w99,w23,w3,w4,w0,w1],[w100,w23,w3,w4,w0,w1],[w3,w195,w4,w0,w32,w1],[w3,w4,w2,w196,w1,w28],[w3,w4,w117,w0,w1,w28],[w31,w3,w186,w4,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5_10 : LevelN true s28_T 5 s28_d_5_10 := levelStep_fast (nl := 70) (nx := s28_x_4) (decHints s28_P 17 [17343918653665444087,2254631481145002209,8951]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_5 : List (List Nat) := (((s28_d_5_0 ++ s28_d_5_1) ++ (s28_d_5_2 ++ (s28_d_5_3 ++ s28_d_5_4))) ++ ((s28_d_5_5 ++ (s28_d_5_6 ++ s28_d_5_7)) ++ (s28_d_5_8 ++ (s28_d_5_9 ++ s28_d_5_10))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := (LevelN_append (LevelN_append (LevelN_append s28_l_5_0 s28_l_5_1) (LevelN_append s28_l_5_2 (LevelN_append s28_l_5_3 s28_l_5_4))) (LevelN_append (LevelN_append s28_l_5_5 (LevelN_append s28_l_5_6 s28_l_5_7)) (LevelN_append s28_l_5_8 (LevelN_append s28_l_5_9 s28_l_5_10))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_x_5 := toC16 s28_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_n_5 : 138 = s28_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_6_0 : List (List Nat) := [[w4,w8,w2,w0,w27,w1],[w4,w8,w2,w0,w1,w7],[w42,w4,w8,w2,w0,w1],[w3,w8,w2,w0,w16,w1],[w3,w8,w2,w0,w1,w18],[w3,w4,w35,w0,w1],[w3,w4,w2,w0,w19,w1],[w3,w4,w2,w0,w1,w89],[w150,w3,w4,w2,w0,w1],[w3,w4,w8,w0,w32,w1],[w3,w4,w8,w2,w0,w1,w28]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6_0 : LevelN true s28_T 6 s28_d_6_0 := levelStep_fast (nl := 138) (nx := s28_x_5) (decHints s28_P 414 [13839591014785945617,63331942792757526,76563461678436881,72356721861966869,1445670950053921761,2310628956784623892,16213206989752613649,77988483255304451,270231439760429073,1517781334692795665,76580504125309205,1153502115970158096,1519143629599351056,4683991195872935445,2382421815534293313,5770536158686632978,1175951123633935632,202944558190825488,4319220000830062608,5859554000586543631,2309801324110237921,5170485345788166400,1225278226294707473,2238683808482263084,4612890001934467328,3765031575303243331,12713785031376532192,144199232029473804,13559207693848070,1157599991025702379]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_6_1 : List (List Nat) := [[w31,w3,w4,w8,w2,w0,w1],[w51,w8,w2,w0,w1],[w8,w2,w0,w16,w1],[w8,w2,w0,w1,w18],[w4,w35,w8,w0,w1],[w75,w4,w8,w0,w1],[w4,w8,w2,w0,w19,w1],[w4,w2,w0,w19,w1],[w70,w4,w2,w0,w1],[w4,w8,w2,w0,w1,w89],[w150,w4,w8,w2,w0,w1],[w4,w8,w0,w32,w1],[w61,w4,w8,w0,w1],[w4,w8,w2,w0,w1,w28]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6_1 : LevelN true s28_T 6 s28_d_6_1 := levelStep_fast (nl := 138) (nx := s28_x_5) (decHints s28_P 513 [10524801296005943573,72083987115335937,1156792889344385048,6711720577272385552,2306423557476921584,1157444900292203535,9259541644385059456,1715891424277176544,1153358074090689008,11315795445383434496,77158576103622664,10093337671521951992,72340366163915249,1155121631672201486,72147691144860384,2250500138076238065,94015044416766215,1153237133432377614,1110999394251448080,1225278694383220408,1738109171414401451,1153502115701719297,1747140740070310160,13983993644298862880,17303395055076032783,409927635328242065,15997158547560456718,3317134085674151426,1157443800526900738,16213241101772918977,1236255762930508273,1261041008534160943,76579890223247616,8073281778464383233,14413911860426319879,9225342507756324873,8655391682997559792,707874549031231608,2471683116332089902,7057424327684194989,2812218833090258959,9307335694]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_6_2 : List (List Nat) := [[w31,w4,w8,w2,w0,w1],[w4,w2,w0,w40,w1],[w77,w2,w0,w16,w1],[w77,w4,w0,w32,w1],[w61,w77,w4,w0,w1],[w77,w4,w2,w0,w1,w28],[w31,w77,w4,w2,w0,w1],[w22,w4,w2,w0,w27,w1],[w22,w4,w2,w0,w1,w7],[w22,w3,w2,w0,w16,w1],[w22,w3,w4,w2,w0,w1,w28],[w31,w22,w3,w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6_2 : LevelN true s28_T 6 s28_d_6_2 := levelStep_fast (nl := 138) (nx := s28_x_5) (decHints s28_P 335 [76807629257683184,2476181214112515952,2498422647171445437,17446986879559672544,1091964717941268689,1010784363837088268,17651544236219327014,1324656229273895169,9258019508522657713,6980720711833772546,1091947567616434786,2884281813118183180,2742138053685872256,7927019272583374630,16938287698125671938,7423904851517648561,11212580354930839394,13142296393827750145,7858609697114463017,8350061937430638098,1157443826281951601,1459469843276338161,3391493164514678542,2221085375413215495,1225137488718204435,74209825559]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_6_3 : List (List Nat) := [[w4,w2,w0,w27,w1,w7],[w42,w4,w2,w0,w27,w1],[w76,w3,w4,w2,w0,w1],[w3,w4,w2,w0,w90,w1],[w3,w4,w2,w0,w1,w105],[w69,w3,w4,w2,w0,w1],[w197,w3,w4,w2,w0,w1],[w51,w4,w2,w0,w27,w1],[w4,w2,w0,w27,w19,w1],[w76,w4,w2,w0,w27,w1],[w76,w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6_3 : LevelN true s28_T 6 s28_d_6_3 := levelStep_fast (nl := 138) (nx := s28_x_5) (decHints s28_P 365 [8147029365532528817,3405268810843690512,1674793982269395992,82157025222406416,1225281593463214385,1891300806252056082,5859553998011043348,1445211004422148433,1469937657614452004,4644449546162713588,797677067507746308,1225173376676077075,1226211794609377463,17757606556551112448,4748501987716294291,1014509759417631041,6566547384281797699,1156883138197136913,1234355871482233104,12758713278733757970,72437024631812357,2107424153812938513,1958799825181873950,6994202448735639059,1159027297778800149,72162168691228966,2315414262247334145,2621636107014]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_6_4 : List (List Nat) := [[w4,w2,w0,w27,w1,w18],[w68,w4,w2,w0,w27,w1],[w4,w189,w2,w0,w27,w1],[w190,w4,w2,w0,w27,w1],[w4,w78,w2,w0,w27,w1],[w43,w4,w2,w0,w27,w1],[w4,w2,w0,w90,w27,w1],[w4,w2,w0,w27,w1,w105],[w69,w4,w2,w0,w27,w1],[w197,w4,w2,w0,w27,w1],[w4,w191,w2,w0,w1],[w151,w4,w2,w0,w1,w18]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6_4 : LevelN true s28_T 6 s28_d_6_4 := levelStep_fast (nl := 138) (nx := s28_x_5) (decHints s28_P 345 [2441286219897839890,7071030845567660290,2166299724688265505,3320015140427075607,6917811606746386659,98804339765743840,3321073707225514083,1225314470912423696,1157448129823379721,1163617712422650624,2162030050202038369,16181680400388654601,1324100029214228529,6926079312807422255,16216074047676539198,1204450124876525747,1593744368747016459,1229025739629658384,16579140999182954342,1166204710804336914,86097318965876238,3391228120454463774,1153502115482570766,17388928460923080720,5787218996387467746,6206651902152671774,20517]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_6_5 : List (List Nat) := [[w151,w68,w4,w2,w0,w1],[w42,w4,w2,w0,w1,w7],[w3,w2,w0,w16,w1,w7],[w152,w3,w2,w0,w1,w7],[w50,w3,w4,w2,w0,w1],[w3,w4,w0,w32,w1,w7],[w61,w3,w4,w0,w1,w7],[w3,w4,w2,w0,w1,w7,w28],[w31,w3,w4,w2,w0,w1,w7],[w74,w3,w4,w2,w0,w1,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6_5 : LevelN true s28_T 6 s28_d_6_5 := levelStep_fast (nl := 138) (nx := s28_x_5) (decHints s28_P 188 [7292740681588412901,306582337630831877,1455000303546998339,12732205221603381627,5900009156102328576,3472803127105753089,76561975540375563,5049466537620935697,1248923511536292880,16648537544017842192,17306208226959885056,3315747786728013892,16144050280010038791,1094147170685553506,302461267231057]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_6_6 : List (List Nat) := [[w74,w3,w4,w2,w0,w1],[w3,w4,w116,w2,w0,w1],[w3,w4,w2,w0,w149,w1],[w42,w3,w2,w0,w16,w1],[w152,w42,w3,w2,w0,w1],[w42,w3,w4,w0,w32,w1],[w61,w42,w3,w4,w0,w1],[w51,w3,w2,w0,w16,w1],[w51,w3,w2,w0,w1,w18],[w51,w3,w4,w2,w0,w1,w28]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6_6 : LevelN true s28_T 6 s28_d_6_6 := levelStep_fast (nl := 138) (nx := s28_x_5) (decHints s28_P 262 [535929525300692235,1670725079941841937,3395163483036131083,5859482517877362879,6851681545137229892,3597193028818703379,135970234397962287,1469068768868249857,1375055933575534606,216191740116263726,216225571563320878,8319102020313411699,3459014115898899456,2163473170759364103,9804621029203521539,13913047618021103121,1013891562122281245,1247902684570272128,9299955156899598600,85297]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_6_7 : List (List Nat) := [[w31,w51,w3,w4,w2,w0,w1],[w3,w2,w0,w16,w1,w18],[w68,w3,w2,w0,w16,w1],[w3,w4,w2,w0,w1,w91],[w198,w3,w4,w2,w0,w1],[w3,w2,w0,w16,w19,w1],[w2,w0,w16,w19,w1],[w270,w2,w0,w16,w1],[w193,w3,w2,w0,w16,w1],[w3,w78,w2,w0,w16,w1],[w43,w3,w2,w0,w16,w1],[w3,w2,w0,w16,w1,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6_7 : LevelN true s28_T 6 s28_d_6_7 := levelStep_fast (nl := 138) (nx := s28_x_5) (decHints s28_P 357 [16279405794187875460,655292802300707363,4702079004497240609,1225405576080396817,1517733132291355635,1783727878587876145,2453919879722308878,1446236995091238928,5828014382997836820,1519143630121681969,72657177124371246,16213241272080614897,4895718330709512992,4572557496641607154,1114063538768641237,1308664107521613348,2861475717472786527,153257729017229821,6980840070301421666,1015703569633976930,148974965399687471,4540496029812789265,2382445987088248325,365163068122989360,9579323542060009742,1823695413701632144,10484690403088982590,1305501911072432658]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_6_8 : List (List Nat) := [[w198,w3,w2,w0,w16,w1],[w194,w3,w4,w2,w0,w1],[w68,w3,w2,w0,w1,w18],[w3,w4,w0,w32,w1,w18],[w61,w3,w4,w0,w1,w18],[w3,w4,w47,w0,w1,w18],[w3,w4,w47,w0,w1],[w104,w3,w4,w0,w1,w18],[w3,w4,w2,w0,w1,w18,w28],[w31,w3,w4,w2,w0,w1,w18]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6_8 : LevelN true s28_T 6 s28_d_6_8 := levelStep_fast (nl := 138) (nx := s28_x_5) (decHints s28_P 258 [1373056098520629985,2167091321285521685,16231347240253346068,306538683586072912,3545477718747455043,17306209841211526164,2449973797417026228,8681919416698938918,14990555672154923128,2463523834899210249,1517173278924351014,15465597429157918,63346571719101297,4545562578855731696,5697071189882900574,5621740280925392901,8034793327020629835,16235724463148109957,1265809535719801218,5708846826100162671,11484105529686495276]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_6_9 : List (List Nat) := [[w23,w3,w4,w2,w0,w1,w18],[w23,w3,w4,w2,w0,w1],[w3,w195,w4,w2,w0,w1],[w3,w4,w2,w0,w192,w1],[w68,w3,w4,w0,w32,w1],[w61,w68,w3,w4,w0,w1],[w3,w4,w2,w0,w119,w1],[w3,w4,w2,w0,w196,w1],[w43,w3,w4,w2,w0,w1,w28],[w43,w31,w3,w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6_9 : LevelN true s28_T 6 s28_d_6_9 := levelStep_fast (nl := 138) (nx := s28_x_5) (decHints s28_P 266 [15416684855699734592,4832364947437592687,4688378564926531312,2387543261645508098,1307154472755081023,1518069465524265523,4706632495286797393,5994889336872506449,217034881705906513,4846791584130276913,3704263682386322224,3472308540717676342,6932130760572855040,3674990085429659187,1009177195585679584,3665982942240351475,648595530729065991,10583617522983572757,5148913236622499911,19308730666466639]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_6_10 : List (List Nat) := [[w3,w4,w2,w0,w1,w28,w105],[w271,w3,w4,w2,w0,w1],[w3,w4,w2,w0,w1,w28,w91],[w272,w3,w4,w2,w0,w1],[w273,w3,w4,w2,w0,w1,w28],[w31,w3,w4,w2,w1,w28],[w31,w3,w199,w4,w2,w0,w1],[w3,w199,w4,w2,w0,w1],[w31,w3,w4,w121,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6_10 : LevelN true s28_T 6 s28_d_6_10 := levelStep_fast (nl := 138) (nx := s28_x_5) (decHints s28_P 106 [4832388024303038227,15051895352163832645,5625034163981054256,1517172197385506839,3522994108332434195,12759899803493661376,1519701120635679001,2324998748378317067,160889615]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_6_11 : List (List Nat) := [[w3,w4,w121,w2,w0,w1],[w31,w3,w4,w274,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6_11 : LevelN true s28_T 6 s28_d_6_11 := levelStep_fast (nl := 138) (nx := s28_x_5) (decHints s28_P 35 [4760626161189134097,90389757700407316,71769636]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_6 : List (List Nat) := (((s28_d_6_0 ++ (s28_d_6_1 ++ s28_d_6_2)) ++ (s28_d_6_3 ++ (s28_d_6_4 ++ s28_d_6_5))) ++ ((s28_d_6_6 ++ (s28_d_6_7 ++ s28_d_6_8)) ++ (s28_d_6_9 ++ (s28_d_6_10 ++ s28_d_6_11))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := (LevelN_append (LevelN_append (LevelN_append s28_l_6_0 (LevelN_append s28_l_6_1 s28_l_6_2)) (LevelN_append s28_l_6_3 (LevelN_append s28_l_6_4 s28_l_6_5))) (LevelN_append (LevelN_append s28_l_6_6 (LevelN_append s28_l_6_7 s28_l_6_8)) (LevelN_append s28_l_6_9 (LevelN_append s28_l_6_10 s28_l_6_11))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_x_6 := toC16 s28_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_n_6 : 123 = s28_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_7_0 : List (List Nat) := [[w3,w4,w8,w2,w0,w1],[w4,w8,w2,w0,w1],[w77,w4,w2,w0,w1],[w22,w3,w4,w2,w0,w1],[w3,w4,w2,w0,w27,w1],[w4,w2,w0,w27,w1],[w151,w4,w2,w0,w1],[w3,w4,w2,w0,w1,w7],[w42,w3,w4,w2,w0,w1],[w51,w3,w4,w2,w0,w1],[w3,w4,w2,w0,w16,w1],[w3,w2,w0,w16,w1],[w152,w3,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_7_0 : LevelN true s28_T 7 s28_d_7_0 := levelStep_fast (nl := 123) (nx := s28_x_6) (decHints s28_P 841 [1175440607271718913,369582876692320336,72372061813626561,16145405493068757776,14632441585994830288,61660662299894016,3106078301746421964,2427523900231254448,17294895808868893104,2234396776961343728,9259547963573722112,12889332005146341618,16153007444013891826,8078052212610206754,15198565753605451901,80502947162685464,1256505876608450928,1155667182726680592,5832444096244915472,2275690483386745088,149377085957607314,13402747717328867627,1346766584359817746,12754504250211438781,11576222471038111772,1010784369626255366,1522055944596792998,2495735428131923727,9291631858391959327,4582200598087241970,3036194336262454424,17296671760014324474,193833704496476258,17343907703329841195,11719052808757604512,11317566411019217937,15060084433240501520,17342253926271757072,17366367315796492720,506382081375170753,1084172275414996752,1103348863727640752,15802303230025715982,10660904327288652801,3106288642535158004,1171264707844178177,517650143347671053,3389010878754201375,72340457165714480,108088040344125697,72388547331490176,1519138411382117653,17366162342243336448,3188307607840424115,14013817493161908527,1157747404239360536,1519156918413148875,2306406663292227872,1299903196841451803,9229863588404399423,3111727729155246087,2207415800287735570,8876383191908245282,17952097608624208812,1953199964743201301,1945595661176185506,1953165975043971840,1081603513299087792,2884565047438155531,2602]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_7_1 : List (List Nat) := [[w3,w4,w2,w0,w1,w18],[w68,w3,w4,w2,w0,w1],[w3,w4,w0,w32,w1],[w61,w3,w4,w2,w0,w1],[w61,w3,w4,w0,w1],[w3,w4,w78,w2,w0,w1],[w43,w3,w4,w2,w0,w1],[w3,w4,w2,w0,w1,w28],[w31,w3,w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_7_1 : LevelN true s28_T 7 s28_d_7_1 := levelStep_fast (nl := 123) (nx := s28_x_6) (decHints s28_P 524 [1520828752619834385,1519150270742730005,79660025724514561,12682447756205274097,17874240580222914561,4967479219580104930,2489142556174524207,2428268277771935807,4845609594898347343,8392462423389438427,298296354737955840,17388769045042540816,72343816054568336,63315394562151409,4648898160646651931,8682224148224815908,2919168175267555242,7275814755069602442,16174879872058035113,11376251952915574847,1009369866049724128,12157852062501637641,12249810710497890448,11574814194379195040,4470431915283009282,18261772754759172,4674968370976841796,2307063398469075968,288383405982222084,2369005486803534644,22427877368530688,4582218663194561390,11091009972632239141,3741296066208346655,2965443543366993136,3684013986193488959,12193600651593225456,10806264381579015081,3432608176470636336,8139312921051406897,3183846336003850395,11614555590827151424,11075070132347473444,5309760741621063929,1437838133697901202,2613565064629359426,170070771]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_7 : List (List Nat) := (s28_d_7_0 ++ s28_d_7_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := (LevelN_append s28_l_7_0 s28_l_7_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_x_7 := toC16 s28_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_n_7 : 22 = s28_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_8 : List (List Nat) := [[w3,w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_8 : LevelN true s28_T 8 s28_d_8 := levelStep_fast (nl := 22) (nx := s28_x_7) (decHints s28_P 48 [10028139490266884891,3147086716407053099,2003006218554780603,13957994150492838972,13243433934080805797,242580284027592]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_x_8 := toC16 s28_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_n_8 : 1 = s28_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 9 := lowSearch s28_B s28_l_8 (by decide +kernel)

def stop_T : Nat := 5995232283084413610
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,8,12),(3,4,12),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (1407396358717445,3,[5,4,1],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (5787213827046133840,4,[3,5,4,1],false) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (6124988953138320640,4,[2,5,4,1],false) := mkSlice (w := 8) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (4278190080,3,[0,1,2],true) := mkSlice (w := 24) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (4042260480,3,[0,1,3],true) := mkSlice (w := 20) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (12297829379609722880,4,[1,3,2,4],true) := mkSlice (w := 33) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (18374966855136706560,4,[0,1,4,2],true) := mkSlice (w := 40) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (14757395255531667456,4,[0,4,3,2],true) := mkSlice (w := 34) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (983055,3,[0,4,1],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (17361641477096079360,4,[0,1,4,3],true) := mkSlice (w := 36) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (18446462598732840960,4,[0,1,2,3],true) := mkSlice (w := 48) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (67555025218437360,4,[0,5,4,1],false) := mkSlice (w := 4) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (13107,4,[0,2,3],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (52982716575792,4,[5,0,3],false) := mkSlice (w := 4) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (13889313184910721216,5,[5,3,4,0],false) := mkSlice (w := 6) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (3674993371882992384,5,[4,5,0,2],false) := mkSlice (w := 8) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (3435973836,5,[2,3,4,0],false) := mkSlice (w := 2) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (18446744069414584320,6,[0,1,4,3,2],true) := mkSlice (w := 32) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (868082074056920076,5,[0,5,3,4],false) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (16557098929935,5,[0,5,1,3],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (280375465148160,6,[5,1,2,0],false) := mkSlice (w := 8) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (1080880403494997760,6,[0,5,4,1],false) := mkSlice (w := 8) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (4042322160,6,[4,1,3,0],false) := mkSlice (w := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (4278255360,6,[4,1,2,0],false) := mkSlice (w := 8) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (14699973487531969536,6,[2,5,4,0],false) := mkSlice (w := 10) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (225176545447116,6,[5,2,0,3],false) := mkSlice (w := 2) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (14757395258967641292,8,[2,5,3,4,0],false) := mkSlice (w := 2) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (18374966859414961920,9,[5,4,1,2,0],false) := mkSlice (w := 8) stop_B s28_B s28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List SliceD := [(1407396358717445,3,[5,4,1],false),(5787213827046133840,4,[3,5,4,1],false),(6124988953138320640,4,[2,5,4,1],false),(4278190080,3,[0,1,2],true),(4042260480,3,[0,1,3],true),(12297829379609722880,4,[1,3,2,4],true),(18374966855136706560,4,[0,1,4,2],true),(14757395255531667456,4,[0,4,3,2],true),(983055,3,[0,4,1],false),(17361641477096079360,4,[0,1,4,3],true),(18446462598732840960,4,[0,1,2,3],true),(67555025218437360,4,[0,5,4,1],false),(13107,4,[0,2,3],false),(52982716575792,4,[5,0,3],false),(13889313184910721216,5,[5,3,4,0],false),(3674993371882992384,5,[4,5,0,2],false),(3435973836,5,[2,3,4,0],false),(18446744069414584320,6,[0,1,4,3,2],true),(868082074056920076,5,[0,5,3,4],false),(16557098929935,5,[0,5,1,3],false),(280375465148160,6,[5,1,2,0],false),(1080880403494997760,6,[0,5,4,1],false),(4042322160,6,[4,1,3,0],false),(4278255360,6,[4,1,2,0],false),(14699973487531969536,6,[2,5,4,0],false),(225176545447116,6,[5,2,0,3],false),(14757395258967641292,8,[2,5,3,4,0],false),(18374966859414961920,9,[5,4,1,2,0],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_Z_ok : ∀ p ∈ stop_Z, SliceProp true stop_R stop_T p := by
  intro p hp
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(12,[(0,1,2)]),(12,[(3,1,2)]),(13,[]),(13,[(1,0,1)]),(13,[(2,0,1)]),(13,[(2,0,2)]),(14,[]),(14,[(1,0,2)]),(15,[]),(15,[(1,0,2)]),(15,[(1,0,1)]),(15,[(3,0,1)]),(15,[(1,1,2)]),(15,[(1,0,1),(1,2,4)]),(16,[]),(17,[]),(18,[]),(18,[(2,1,3)]),(18,[(1,0,3)]),(18,[(2,0,3)]),(18,[(1,1,3)]),(19,[]),(19,[(0,0,2)]),(19,[(0,0,3)]),(19,[(0,1,2)]),(20,[]),(20,[(0,2,3)]),(20,[(0,2,3),(2,0,4)]),(20,[(0,2,3),(1,0,4)]),(20,[(1,2,3)]),(20,[(2,0,1)]),(20,[(3,2,3)]),(20,[(2,2,3)]),(20,[(0,1,3)]),(20,[(1,0,3)]),(20,[(3,0,3)]),(20,[(2,1,2)]),(20,[(1,0,2)]),(20,[(2,0,3)]),(20,[(0,0,1)]),(20,[(0,0,1),(1,0,3)]),(20,[(0,0,3)]),(20,[(0,0,1),(2,0,3)]),(20,[(0,0,1),(1,2,4),(1,0,3)]),(20,[(2,0,2)]),(20,[(0,0,2)]),(21,[]),(21,[(1,0,1)]),(21,[(3,0,3)]),(21,[(1,1,2)]),(21,[(1,0,2)]),(21,[(2,1,2)]),(21,[(1,0,2),(0,3,4)]),(21,[(3,2,3),(1,0,2)]),(21,[(1,0,2),(3,3,4)]),(21,[(2,0,2)]),(21,[(3,2,3)]),(21,[(3,2,3),(1,1,2)]),(21,[(3,1,3)]),(21,[(1,1,2),(0,3,4)]),(21,[(1,1,2),(3,3,4)]),(21,[(3,0,1)]),(22,[]),(22,[(2,0,3)]),(22,[(0,0,1)]),(22,[(2,0,1)]),(22,[(0,0,3)]),(22,[(1,2,3)]),(22,[(3,2,3)]),(22,[(1,0,2)]),(23,[]),(23,[(0,0,1)]),(23,[(2,0,1)]),(23,[(2,0,2)]),(24,[]),(25,[]),(25,[(0,1,2)]),(25,[(1,0,2)]),(25,[(3,0,2)]),(26,[]),(26,[(1,1,4)]),(26,[(1,1,4),(3,3,5)]),(26,[(3,1,4)]),(27,[]),(27,[(0,2,4)]),(27,[(0,2,4),(1,1,5)]),(27,[(1,1,4),(0,2,5)]),(27,[(0,2,4),(1,0,5)]),(27,[(1,1,4),(0,2,4)]),(27,[(1,0,4),(0,2,4)]),(27,[(1,0,1),(0,2,4)]),(27,[(2,0,1),(0,2,4)]),(27,[(2,2,4)]),(27,[(2,2,4),(1,1,5)]),(27,[(2,0,1),(2,2,4),(1,1,6)]),(27,[(2,2,4),(1,0,5)]),(27,[(1,1,4),(2,2,4)]),(27,[(2,2,4),(3,1,4)]),(27,[(1,0,4),(2,2,4)]),(27,[(2,2,4),(3,0,4)]),(27,[(1,0,1),(2,2,4)]),(27,[(2,0,1),(2,2,4)]),(27,[(1,3,4)]),(27,[(1,3,4),(1,1,4)]),(27,[(1,1,3),(1,4,5)]),(27,[(1,1,3),(1,4,5),(1,0,1)]),(27,[(1,3,4),(3,1,5)]),(27,[(1,3,4),(1,0,1)]),(27,[(1,0,1),(3,2,5),(1,3,4)]),(27,[(3,3,4)]),(27,[(3,3,4),(1,1,5)]),(27,[(1,1,4),(3,3,4)]),(27,[(1,0,1),(3,3,4)]),(27,[(1,0,1),(3,2,5),(3,3,4)]),(27,[(3,1,4)]),(27,[(1,1,4),(3,1,4)]),(27,[(1,1,4)]),(27,[(1,1,4),(1,0,4)]),(27,[(1,1,4),(0,2,5),(1,0,4)]),(27,[(1,1,4),(3,0,4)]),(27,[(1,1,4),(0,2,5),(3,0,4)]),(27,[(1,1,4),(2,2,3),(1,4,6)]),(27,[(1,1,4),(2,2,3),(2,4,6)]),(27,[(1,1,4),(2,2,3)]),(27,[(3,1,2),(1,1,4)]),(27,[(1,1,4),(3,2,5)]),(27,[(1,1,4),(3,0,2)]),(27,[(1,1,4),(3,3,5)]),(27,[(1,1,4),(1,0,3)]),(27,[(1,1,4),(1,0,3),(0,4,6)]),(27,[(1,1,4),(1,0,3),(3,4,6)]),(27,[(3,0,4),(1,1,5)]),(27,[(1,0,1),(1,4,5)]),(27,[(1,0,4),(3,1,5)]),(27,[(1,1,4),(3,0,5)]),(27,[(3,1,4),(2,2,5)]),(27,[(3,1,4),(1,0,5)]),(27,[(1,0,1),(2,4,5)]),(27,[(1,0,4),(3,1,4)]),(27,[(3,1,4),(2,2,3)]),(27,[(3,0,2),(3,1,4)]),(27,[(3,1,4),(1,0,3)]),(27,[(3,1,4),(1,0,3),(3,4,6)]),(27,[(3,0,4)]),(27,[(1,0,4)]),(27,[(1,0,4),(3,0,4)]),(27,[(3,0,4),(1,1,5),(1,0,4)]),(27,[(1,0,4),(3,1,5),(3,0,4)]),(27,[(3,1,2),(1,0,4)]),(27,[(3,1,2),(1,0,4),(1,0,1)]),(27,[(1,0,4),(3,0,2)]),(27,[(3,0,2),(1,1,5),(1,0,4)]),(27,[(1,0,4),(3,1,5),(3,0,2)]),(27,[(1,0,4),(0,2,5)]),(27,[(1,0,4),(1,0,3)]),(27,[(1,0,4),(1,0,3),(0,4,6)]),(27,[(1,0,4),(3,1,5),(1,0,3),(0,4,7)]),(27,[(1,0,4),(3,1,5),(1,0,3)]),(27,[(1,0,3),(3,1,5),(1,0,4)]),(27,[(1,0,4),(1,0,1)]),(27,[(1,0,1),(0,2,5),(1,0,4)]),(27,[(1,0,4),(3,1,5),(1,0,1)]),(27,[(3,0,4),(2,2,5)]),(27,[(3,0,4),(1,1,5),(1,0,1)]),(27,[(3,1,2),(3,0,4)]),(27,[(3,1,2),(1,0,1),(3,0,4)]),(27,[(1,0,1),(3,0,4)]),(27,[(1,0,1),(3,4,5),(3,0,4)]),(27,[(2,2,3),(1,4,5)]),(27,[(1,0,1),(2,2,3),(1,4,6)]),(27,[(2,2,3),(2,4,5)]),(27,[(1,0,1),(2,2,3),(2,4,6)]),(27,[(2,2,3)]),(27,[(2,2,3),(1,1,5)]),(27,[(1,0,1),(2,2,3)]),(27,[(1,0,1),(0,2,5)]),(27,[(3,1,2)]),(27,[(3,1,2),(1,0,1)]),(27,[(3,0,2),(1,4,5)]),(27,[(1,0,1),(3,0,2),(1,4,6)]),(27,[(3,0,2),(2,4,5)]),(27,[(3,0,2),(2,4,5),(1,0,1)]),(27,[(3,0,2)]),(27,[(3,0,2),(1,1,5)]),(27,[(3,0,2),(1,1,5),(1,0,1)]),(27,[(1,0,1),(3,0,2)]),(27,[(1,1,3)]),(27,[(1,1,3),(0,4,5)]),(27,[(1,1,3),(3,4,5)]),(27,[(1,0,3)]),(27,[(1,0,3),(0,4,5)]),(27,[(1,0,1),(1,0,3),(0,4,6)]),(27,[(1,0,3),(3,4,5)]),(27,[(1,0,1),(1,0,3),(3,4,6)]),(27,[(1,0,3),(2,4,5)]),(27,[(1,0,1),(1,3,5)]),(27,[(1,0,3),(3,1,5)]),(27,[(1,0,3),(1,0,1)]),(27,[(1,0,1),(3,4,5),(1,0,3)]),(27,[(1,0,3),(3,1,5),(1,0,1)]),(27,[(2,0,1)]),(27,[(1,0,1)]),(27,[(1,0,1),(0,4,5)]),(27,[(1,0,1),(3,4,5)]),(27,[(1,0,1),(3,2,5)]),(27,[(1,0,1),(2,2,5)]),(27,[(1,0,1),(3,3,5)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,3,7,9,11,12,14,16,20,21,24,25,28,30,32,35,36,38,39,40,41,42,44,46,49,52,53,56,57,60,62],[0,2,4,6,8,10,13,15,18,22,23,26,27,29,31,43,45,47,50,51,54,55,58,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,8,128,512,2048,4096,16384,65536,1048576,2097152,16777216,33554432,268435456,1073741824,4294967296,34359738368,68719476736,274877906944,549755813888,1099511627776,2199023255552,4398046511104,17592186044416,70368744177664,562949953421312,4503599627370496,9007199254740992,72057594037927936,144115188075855872,1152921504606846976,4611686018427387904]
def stop_QM : List Nat := [1,4,16,64,256,1024,8192,32768,262144,4194304,8388608,67108864,134217728,536870912,2147483648,8796093022208,35184372088832,140737488355328,1125899906842624,2251799813685248,18014398509481984,36028797018963968,288230376151711744,2305843009213693952,9223372036854775808]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 220 220 33554431 31 25 33554432 (ofL [1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,36028797018963967]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_P : List (List Nat) := [[12,3,0,5,4,15,7,1,38,75,10,28,34,59,8,21],[29,2,19,88,83,9,6,27,87,23,13,47,48,16,62,33],[99,188,63,60,146,96,31,214,92,25,144,220,22,267,127,129],[157,221,35,145,30,156,26,17,222,275,216,224,225,229,236,257],[263,269,150,190,226,227,232,234,57,274,276,37,77,91,39,93],[95,228,231,235,237,239,249,253,254,255,265,268,327,52,407,90],[217,223,230,233,238,243,244,245,14,251,261,270,273,280,290,298],[304,326,331,355,402,215,97,105,46,240,241,242,246,248,252,256],[32,284,285,311,323,328,115,138,149,440,172,195,213,55,94,247],[250,259,260,262,264,266,271,272,278,279,283,286,287,296,297,302],[305,315,321,325,332,334,359,377,400,45,137,147,163,179,202,189],[53,258,277,120,289,294,295,299,300,306,173,308,174,313,176,314],[316,318,329,330,335,337,338,346,348,349,350,352,353,371,375,376],[390,404,219,24,128,130,413,463,467,482,493,191,51,42,170,78],[116,43,44,281,282,160,291,162,167,301,303,307,310,312,178,320],[324,208,339,340,342,354,356,357,358,360,362,363,364,365,366,370],[374,378,381,385,387,388,394,398,401,403,405]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_3 : List (List Nat) := [[w106,w24,w92,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_3 := toC16 stop_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_3 : 1 = stop_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_4 : List (List Nat) := [[w93,w24,w11,w12,w1],[w24,w12,w92,w1,w14],[w200,w24,w12,w1,w14],[w106,w24,w11,w12,w1],[w106,w3,w92,w0,w1],[w30,w3,w11,w12,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 1) (nx := stop_x_3) (decHints stop_P 8 [18090133767383473937]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 6 = stop_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_0 : List (List Nat) := [[w202,w3,w4,w38,w1,w6],[w275,w3,w4,w38,w1,w5],[w13,w3,w4,w38,w94,w6],[w3,w4,w12,w38,w94,w6],[w203,w3,w4,w2,w0,w29],[w15,w153,w3,w2,w0],[w79,w3,w4,w2,w0,w29],[w20,w107,w4,w2,w34,w1],[w20,w154,w4,w2,w34,w1],[w3,w11,w2,w0,w276],[w122,w3,w4,w2,w0,w29]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 6) (nx := stop_x_4) (decHints stop_P 9 [16256321179636293861,2]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_1 : List (List Nat) := [[w122,w3,w11,w2,w0],[w44,w123,w3,w2,w0],[w3,w4,w12,w204,w5],[w155,w3,w4,w12,w0,w1],[w87,w155,w3,w4,w0,w1],[w24,w52,w4,w12,w1,w14],[w24,w11,w4,w12,w1,w14],[w24,w3,w11,w12,w1,w14],[w93,w24,w11,w2,w0,w1],[w24,w11,w12,w2,w1,w14],[w24,w11,w12,w1,w14],[w93,w80,w11,w2,w0,w1],[w156,w93,w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 6) (nx := stop_x_4) (decHints stop_P 52 [3223838756624490593,16289834471688700134,17369558192494465297,1211958533454716759,279613372040828913]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_2 : List (List Nat) := [[w93,w3,w11,w12,w0,w1],[w106,w3,w11,w2,w0,w1],[w3,w12,w92,w0,w1,w14],[w200,w3,w12,w0,w1,w14],[w106,w3,w11,w12,w0,w1],[w24,w3,w95,w12,w1,w6],[w3,w12,w277,w0,w1,w6],[w24,w4,w157,w2,w1,w14],[w96,w24,w4,w12,w1,w14],[w24,w3,w81,w12,w1,w6],[w3,w12,w278,w0,w1,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 6) (nx := stop_x_4) (decHints stop_P 13 [15925001171172659409,34844549641775]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_3 : List (List Nat) := [[w30,w3,w4,w12,w205,w1],[w30,w3,w11,w2,w0,w201],[w30,w24,w3,w11,w12,w1],[w3,w11,w2,w206,w0,w1],[w30,w3,w2,w92,w0,w1],[w30,w3,w11,w2,w0,w207],[w3,w11,w12,w206,w0,w1],[w30,w3,w12,w92,w0,w1],[w30,w3,w11,w12,w0,w207],[w24,w4,w57,w12,w1,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 6) (nx := stop_x_4) (decHints stop_P 8 [5048618345107696]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_4 : List (List Nat) := [[w3,w4,w124,w12,w1,w6],[w3,w4,w125,w12,w1,w6],[w44,w24,w4,w12,w1,w6],[w24,w11,w57,w12,w1,w6],[w3,w11,w124,w12,w1,w6],[w3,w11,w125,w12,w1,w6],[w44,w24,w11,w12,w1,w6],[w208,w3,w4,w12,w1,w6],[w209,w3,w4,w12,w1,w6],[w158,w3,w4,w12,w1,w6],[w210,w3,w4,w12,w1,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 6) (nx := stop_x_4) (decHints stop_P 15 [16279381332720292331,773767088]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_5 : List (List Nat) := [[w24,w3,w126,w12,w1,w6],[w24,w127,w4,w12,w1,w6],[w3,w211,w4,w12,w1,w6],[w212,w3,w4,w12,w1,w6],[w97,w24,w4,w12,w1,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 6) (nx := stop_x_4) (decHints stop_P 4 [17425]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5 : List (List Nat) := ((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ (stop_d_5_3 ++ (stop_d_5_4 ++ stop_d_5_5)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append stop_l_5_3 (LevelN_append stop_l_5_4 stop_l_5_5)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 61 = stop_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_0 : List (List Nat) := [[w128,w36,w3,w2,w0,w7,w5],[w26,w3,w4,w2,w0,w213],[w3,w25,w2,w0,w1,w48],[w129,w3,w33,w4,w2,w0,w1],[w214,w3,w4,w0,w1,w6],[w202,w3,w4,w38,w1,w5],[w13,w3,w4,w38,w1,w94,w5],[w13,w3,w4,w38,w1,w6],[w13,w25,w2,w0,w1,w5,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 61) (nx := stop_x_5) (decHints stop_P 42 [13898438841466228875,4255125544375768003,15285462622162081490,4277807447070007088,19]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_1 : List (List Nat) := [[w21,w13,w25,w2,w0,w1,w5],[w10,w13,w4,w159,w1,w5],[w13,w3,w11,w2,w0,w1,w9],[w20,w13,w3,w4,w2,w0,w6],[w13,w3,w4,w2,w0,w29,w6],[w13,w52,w4,w2,w0,w1,w14],[w279,w3,w4,w2,w0,w1,w6],[w13,w3,w11,w2,w0,w1,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 61) (nx := stop_x_5) (decHints stop_P 14 [14992501732534390305,3292]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_2 : List (List Nat) := [[w30,w13,w3,w11,w2,w0,w1],[w3,w4,w12,w38,w1,w94,w5],[w3,w4,w2,w38,w94,w6],[w62,w3,w2,w38,w1,w6],[w3,w4,w2,w280,w38,w1,w6],[w281,w3,w4,w2,w38,w1,w6],[w130,w3,w25,w2,w0,w5],[w82,w3,w4,w2,w0,w29,w14],[w10,w3,w25,w2,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 61) (nx := stop_x_5) (decHints stop_P 58 [4991481344319388500,4975986549162651438,4991280373220791614,4759728846507691956,1107110694925426501,1655057561948944]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_3 : List (List Nat) := [[w282,w3,w4,w2,w0,w1],[w79,w3,w4,w2,w0,w7,w5],[w3,w17,w39,w2,w0,w7,w9],[w58,w4,w2,w0,w1,w7,w9],[w3,w4,w215,w2,w0,w1,w9],[w71,w3,w17,w2,w0,w7,w5],[w108,w3,w25,w2,w0,w7,w5],[w128,w3,w25,w2,w0,w7,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 61) (nx := stop_x_5) (decHints stop_P 15 [72638213051518993,14]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_4 : List (List Nat) := [[w128,w3,w25,w2,w0,w5],[w53,w3,w17,w2,w0,w7,w5],[w216,w3,w17,w2,w0,w5],[w3,w17,w39,w2,w0,w14],[w122,w3,w4,w2,w0,w7,w5],[w3,w25,w2,w0,w1,w217],[w283,w3,w4,w0,w1,w5],[w3,w4,w131,w218,w1,w5],[w107,w4,w2,w34,w1,w7,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 61) (nx := stop_x_5) (decHints stop_P 53 [7016895316819254613,1589789780552540641,9034245062720184080,1005728912888701204,48104]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_5 : List (List Nat) := [[w58,w3,w4,w2,w0,w1,w14],[w153,w3,w2,w0,w1,w5],[w15,w3,w11,w2,w0,w7],[w153,w3,w2,w0,w1,w6],[w37,w3,w4,w2,w0,w1,w14],[w37,w33,w4,w2,w0,w1,w7],[w3,w33,w4,w2,w0,w1,w29],[w284,w3,w4,w2,w0,w1],[w3,w4,w285,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 61) (nx := stop_x_5) (decHints stop_P 43 [16217731506186040848,16217727656558400577,1093832779337437536,4599439617]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_6 : List (List Nat) := [[w160,w3,w4,w159,w1,w5],[w3,w4,w2,w0,w1,w286],[w287,w3,w4,w2,w0,w1],[w20,w37,w3,w4,w2,w0,w1],[w10,w37,w33,w4,w2,w0,w1],[w20,w203,w3,w4,w2,w0,w5],[w3,w219,w2,w0,w1,w9],[w20,w3,w4,w2,w0,w132],[w288,w3,w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 61) (nx := stop_x_5) (decHints stop_P 32 [1306572903346738402,14897961528978489374,2652127506]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_7 : List (List Nat) := [[w20,w98,w3,w4,w2,w0,w1],[w98,w3,w4,w2,w0,w1,w220],[w3,w4,w2,w0,w1,w220],[w3,w17,w4,w2,w0,w29,w9],[w20,w3,w4,w2,w0,w29],[w3,w109,w4,w2,w0,w1,w9],[w21,w79,w3,w4,w2,w0,w1],[w289,w79,w3,w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 61) (nx := stop_x_5) (decHints stop_P 13 [1081956348165423329,9498649]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_8 : List (List Nat) := [[w79,w3,w4,w2,w0,w6],[w53,w3,w17,w2,w0,w1,w9],[w161,w3,w17,w2,w0,w1,w9],[w20,w53,w3,w4,w2,w0,w1],[w20,w3,w4,w2,w0,w162],[w20,w161,w3,w4,w2,w0,w1],[w20,w133,w3,w4,w2,w0,w1],[w20,w3,w4,w2,w0,w110]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 61) (nx := stop_x_5) (decHints stop_P 22 [11583471435385671265,17476110628514401]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_9 : List (List Nat) := [[w20,w63,w3,w4,w2,w0,w1],[w20,w63,w4,w2,w0,w1],[w107,w4,w2,w34,w1,w9],[w154,w4,w2,w34,w1,w9],[w290,w3,w4,w2,w34,w1],[w20,w3,w4,w2,w34,w1],[w20,w58,w3,w4,w2,w0,w1],[w3,w221,w2,w0,w1,w9],[w20,w3,w4,w2,w0,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 61) (nx := stop_x_5) (decHints stop_P 80 [1007012871571456305,12889946038779262106,13484464352581775915,1018673482913688079,3655553091353583411,11597020533417190466,16265666200674190879,6778707715878211264]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_10 : List (List Nat) := [[w20,w3,w4,w222,w2,w0,w1],[w291,w3,w11,w2,w0,w1],[w20,w3,w11,w2,w0,w1],[w20,w3,w81,w2,w0,w1],[w98,w3,w4,w2,w0,w1,w29],[w37,w3,w4,w2,w0,w29,w6],[w3,w4,w2,w0,w29,w134],[w3,w17,w4,w2,w0,w29,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 61) (nx := stop_x_5) (decHints stop_P 38 [17020054210879893809,3537035714725358606,8282367112926802913,1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_11 : List (List Nat) := [[w3,w109,w4,w2,w0,w1,w292],[w3,w109,w4,w2,w0,w6],[w3,w17,w2,w0,w223,w5],[w293,w3,w4,w2,w0,w1],[w71,w3,w17,w2,w0,w6],[w53,w3,w17,w2,w0,w83,w5],[w3,w17,w2,w0,w83,w5],[w53,w3,w17,w2,w0,w6],[w122,w3,w4,w2,w0,w6],[w3,w17,w11,w2,w0,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 61) (nx := stop_x_5) (decHints stop_P 112 [2026163596760827393,16952675191234367516,11955649928614953195,4927023866290245985,434156179365457590,891728533411421878,7430673716806049804,854511875581329606,13622931769928319254,44]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_12 : List (List Nat) := [[w3,w294,w4,w2,w0,w6],[w41,w123,w3,w4,w2,w0],[w123,w3,w11,w2,w0],[w44,w3,w17,w2,w0,w6],[w26,w3,w11,w2,w0,w14],[w26,w3,w224,w4,w2,w0,w6],[w26,w225,w3,w4,w2,w0,w6],[w135,w3,w4,w2,w0,w6],[w3,w4,w2,w0,w83,w6],[w3,w4,w2,w34,w204,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 61) (nx := stop_x_5) (decHints stop_P 118 [308040354024397920,1161471720981381350,126599986128471558,2184440391642670638,6824466777399893739,12690702529080985118,1579550665033019070,1593735576405351958,2895570761453278910,18289731342]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_13 : List (List Nat) := [[w107,w3,w4,w2,w34,w1,w6],[w30,w3,w4,w2,w34,w1],[w3,w11,w2,w0,w83,w5],[w3,w33,w11,w2,w0,w1],[w155,w3,w4,w2,w0,w1],[w24,w52,w4,w2,w0,w1,w14],[w52,w3,w4,w12,w0,w1,w14],[w87,w52,w3,w4,w0,w1,w14],[w24,w11,w4,w2,w0,w1,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 61) (nx := stop_x_5) (decHints stop_P 47 [13494134743939134548,1589231981298392643,14231112464702209870,3527305852744637970,2241622868024365051,9]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_14 : List (List Nat) := [[w80,w11,w4,w2,w0,w1,w14],[w3,w11,w4,w12,w0,w1,w14],[w24,w3,w11,w2,w0,w1,w14],[w24,w11,w2,w0,w1,w14],[w80,w11,w2,w0,w1,w14],[w156,w3,w11,w2,w0,w14],[w93,w3,w11,w2,w0,w1],[w3,w11,w12,w2,w0,w1,w14],[w3,w11,w12,w0,w1,w14],[w87,w3,w11,w0,w1,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 61) (nx := stop_x_5) (decHints stop_P 111 [5484207851441353149,17689876798637235969,4548142055114395941,16214350352727875103,3392917035023458661,3702276589763113242,12896672254834047519,3408150764054265644,5039896455538491161,6336868257674023419,13966490244726465777,14756882]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_15 : List (List Nat) := [[w24,w3,w95,w2,w0,w1,w6],[w3,w95,w12,w0,w1,w6],[w97,w3,w4,w2,w0,w1,w14],[w3,w4,w157,w2,w0,w1,w14],[w96,w24,w4,w2,w0,w1,w14],[w96,w80,w4,w2,w0,w1,w14],[w96,w3,w4,w12,w0,w1,w14],[w24,w3,w81,w2,w0,w1,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 61) (nx := stop_x_5) (decHints stop_P 38 [5860684986654072577,3387799813219238113,5710622593825705742,3411853570805523]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_16 : List (List Nat) := [[w3,w81,w12,w0,w1,w6],[w30,w3,w4,w2,w205,w0,w1],[w41,w30,w3,w4,w12,w0,w1],[w41,w87,w30,w3,w4,w0,w1],[w30,w24,w3,w11,w2,w0,w1],[w30,w3,w11,w12,w2,w0,w1],[w30,w3,w11,w12,w0,w1],[w87,w30,w3,w11,w0,w1],[w30,w3,w4,w12,w0,w1,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 61) (nx := stop_x_5) (decHints stop_P 77 [16235852492073671711,1144463932234469696,5697566966729015228,8498404592943632132,1079723715932003536,6850298238377655057,17272729344708636600,17374095520500268240,18094671460879380434,251]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_17 : List (List Nat) := [[w30,w3,w4,w2,w136,w0,w1],[w30,w3,w4,w2,w136,w1],[w24,w4,w57,w2,w0,w1,w6],[w3,w4,w124,w2,w0,w1,w6],[w3,w4,w57,w12,w0,w1,w6],[w3,w4,w125,w2,w0,w1,w6],[w44,w24,w4,w2,w0,w1,w6],[w44,w80,w4,w2,w0,w1,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 61) (nx := stop_x_5) (decHints stop_P 25 [6850520072663726865,16939479791854154233,258466278087263]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_18 : List (List Nat) := [[w44,w3,w4,w12,w0,w1,w6],[w24,w11,w57,w2,w0,w1,w6],[w3,w11,w124,w2,w0,w1,w6],[w135,w3,w11,w2,w0,w6],[w3,w11,w57,w12,w0,w1,w6],[w3,w11,w125,w2,w0,w1,w6],[w3,w11,w2,w0,w83,w6],[w44,w24,w11,w2,w0,w1,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 61) (nx := stop_x_5) (decHints stop_P 51 [1229116422204579601,16213487941864919087,1589765183534883121,72586476289765653,51227004767702550]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_19 : List (List Nat) := [[w44,w80,w11,w2,w0,w1,w6],[w44,w3,w11,w12,w0,w1,w6],[w208,w3,w4,w2,w0,w1,w6],[w3,w165,w4,w12,w0,w1,w6],[w209,w3,w4,w2,w0,w1,w6],[w166,w3,w4,w12,w0,w1,w6],[w158,w3,w4,w2,w0,w1,w6],[w226,w3,w4,w12,w0,w1,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 61) (nx := stop_x_5) (decHints stop_P 31 [13114395601442827025,1157924266927320059,18306869705758208319,57824]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_20 : List (List Nat) := [[w210,w3,w4,w2,w0,w1,w6],[w227,w3,w4,w12,w0,w1,w6],[w24,w3,w126,w2,w0,w1,w6],[w3,w126,w12,w0,w1,w6],[w158,w3,w4,w2,w136,w1,w6],[w24,w127,w4,w2,w0,w1,w6],[w3,w211,w4,w2,w0,w1,w6],[w3,w127,w4,w12,w0,w1,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 61) (nx := stop_x_5) (decHints stop_P 41 [18378926265744878849,1014740724920029680,17436553807578353940,2116542279999550688]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_21 : List (List Nat) := [[w295,w3,w4,w2,w0,w1,w6],[w212,w3,w4,w2,w0,w1,w6],[w97,w24,w4,w2,w0,w1,w6],[w80,w97,w4,w2,w0,w1,w6],[w97,w3,w4,w12,w0,w1,w6],[w296,w3,w4,w2,w0,w1,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 61) (nx := stop_x_5) (decHints stop_P 14 [16569375531312611590,17973019]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6 : List (List Nat) := ((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ (stop_d_6_3 ++ stop_d_6_4))) ++ ((stop_d_6_5 ++ (stop_d_6_6 ++ stop_d_6_7)) ++ (stop_d_6_8 ++ (stop_d_6_9 ++ stop_d_6_10)))) ++ (((stop_d_6_11 ++ stop_d_6_12) ++ (stop_d_6_13 ++ (stop_d_6_14 ++ stop_d_6_15))) ++ ((stop_d_6_16 ++ (stop_d_6_17 ++ stop_d_6_18)) ++ (stop_d_6_19 ++ (stop_d_6_20 ++ stop_d_6_21)))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 stop_l_6_4))) (LevelN_append (LevelN_append stop_l_6_5 (LevelN_append stop_l_6_6 stop_l_6_7)) (LevelN_append stop_l_6_8 (LevelN_append stop_l_6_9 stop_l_6_10)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_11 stop_l_6_12) (LevelN_append stop_l_6_13 (LevelN_append stop_l_6_14 stop_l_6_15))) (LevelN_append (LevelN_append stop_l_6_16 (LevelN_append stop_l_6_17 stop_l_6_18)) (LevelN_append stop_l_6_19 (LevelN_append stop_l_6_20 stop_l_6_21)))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 188 = stop_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_0 : List (List Nat) := [[w10,w3,w4,w2,w0,w228,w5],[w137,w3,w4,w2,w0,w7,w5],[w13,w3,w4,w2,w0,w1,w5,w229],[w36,w3,w4,w2,w0,w1,w5,w48],[w36,w3,w4,w2,w0,w1,w48],[w36,w13,w4,w2,w0,w1,w5,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 70 [2369260778602758882,3612134489501802542,3619525361885520672,6561226847819801522,2477607767082443490,41971160865580]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_1 : List (List Nat) := [[w22,w36,w4,w2,w0,w1,w5,w9],[w36,w3,w17,w2,w0,w7,w5],[w36,w3,w167,w2,w0,w1,w5],[w36,w3,w17,w2,w0,w6],[w3,w4,w2,w0,w168,w7,w5],[w15,w3,w4,w2,w0,w168],[w13,w3,w4,w2,w0,w1,w5,w230]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 146 [13308168802987978791,940691372905595160,232132206511070464,6188098780308747011,139244238252455392,2383606931670349262,16222252697213022497,279576399319204096,1276222891470544913,1225053865721422047,4990299964980596992,2413823923217]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_2 : List (List Nat) := [[w3,w4,w2,w0,w297,w5],[w45,w3,w4,w2,w0,w1,w48],[w45,w13,w4,w2,w0,w1,w5,w9],[w21,w45,w13,w4,w2,w0,w1,w5],[w10,w3,w4,w2,w0,w169,w5],[w26,w3,w4,w2,w0,w169,w5],[w3,w4,w2,w0,w1,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 178 [1225842538272077360,1226686667113444115,4689465545254318870,8134119956650267713,2175717608307208743,266753354277544498,2455836192594529824,1013990973993198097,3175439256979046779,1275382069748413283,6994871167076078385,13119279724051372827,1459470003267023280,2981552449]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_3 : List (List Nat) := [[w129,w3,w4,w2,w0,w1,w5],[w3,w4,w2,w0,w1,w7,w48],[w10,w3,w4,w2,w0,w1,w48],[w63,w3,w4,w2,w0,w1,w48],[w26,w3,w4,w2,w0,w1,w48],[w3,w298,w4,w2,w0,w1,w48],[w129,w3,w4,w2,w0,w1,w48],[w129,w3,w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 282 [13164628031360278834,11592583247242060070,1204116158070563098,12978866848429972238,13958259858925104289,3535931205183022887,2531988511081423390,3522396697401811515,3612768925067436594,2718524023719977483,12912865090426577527,7881629595020696483,2483492424525165078,7115940553995479915,12840646228148183862,3633115320176264803,2178522015489647539,806490764039885748,1351534067067318586,11357282261242090516,1962181008745052972,4256248248575662865,1005447425463882011,8074105860]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_4 : List (List Nat) := [[w3,w4,w2,w0,w1,w299],[w170,w3,w4,w2,w0,w1,w7],[w10,w170,w3,w4,w2,w0,w1],[w214,w3,w4,w0,w1,w5],[w13,w3,w4,w38,w1,w5],[w13,w3,w4,w67,w0,w1,w6],[w10,w13,w4,w2,w0,w7,w5],[w13,w4,w2,w0,w1,w7,w5,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 259 [698367668243247584,16145686431158829073,1232608610117091600,1154858024096044180,1157442774032794718,7721183109318770960,2314865743919720114,2832237835108618606,2821266721520888615,2531906049517232935,2788426579046460267,11038339408790467179,1084842709526193490,2500538116718340897,8872974324671062819,2958622732779119909,10643027310937842469,3581272215367392068,2545442051500946771,2612690514420311310,254397521682]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_5 : List (List Nat) := [[w21,w13,w4,w2,w0,w1,w7,w5],[w26,w13,w3,w4,w2,w0,w7,w5],[w13,w3,w25,w2,w0,w1,w7,w5],[w13,w3,w25,w2,w0,w1,w5],[w50,w13,w3,w2,w0,w1,w7,w5],[w13,w3,w4,w2,w0,w1,w5,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 62 [1392089082634498481,1260219568648125251,4455041964357796063,17734968848866935165,1004641577792273696,8082628]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_6 : List (List Nat) := [[w54,w13,w3,w4,w2,w0,w1,w5],[w26,w13,w4,w2,w0,w7,w5],[w13,w25,w2,w0,w1,w7,w5],[w50,w13,w2,w0,w1,w7,w5],[w13,w3,w4,w2,w0,w1,w5,w72],[w10,w13,w4,w2,w0,w1,w5,w9],[w10,w13,w4,w171,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 81 [4734449851426939666,1949567931427905307,9026695881058407476,6612617403443729492,6071768052305972164,2387788738496056260,2823614185242438322,1090]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_7 : List (List Nat) := [[w49,w13,w3,w4,w2,w0,w1,w9],[w13,w3,w4,w2,w0,w1,w9,w6],[w20,w13,w3,w4,w2,w0,w1,w5],[w13,w3,w4,w2,w0,w1,w29,w5],[w21,w13,w3,w4,w2,w0,w1,w6],[w26,w13,w3,w4,w2,w0,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 55 [12751695093104255947,4907236097544818722,4288258220551645967,12947907765207372803,1140243]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_8 : List (List Nat) := [[w26,w13,w3,w4,w2,w0,w6],[w13,w3,w138,w4,w2,w0,w1,w5],[w30,w13,w3,w4,w2,w0,w1,w5],[w13,w3,w11,w2,w0,w1,w5,w6],[w13,w3,w11,w2,w0,w1,w5],[w62,w13,w3,w2,w0,w1,w5,w6],[w300,w3,w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 113 [12710851710869721425,15067643853988240209,1967036971947662102,1225316718327380661,2248147649516664752,139894233871806736,17600986741913628851,3679974167111868273,16262656447927554305,272503921787663297,1653923959735038]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_9 : List (List Nat) := [[w13,w52,w3,w4,w2,w0,w1,w6],[w13,w3,w4,w2,w0,w1,w6,w14],[w41,w13,w3,w4,w2,w0,w1,w6],[w30,w13,w3,w4,w2,w0,w1,w6],[w13,w3,w11,w2,w0,w1,w6],[w62,w13,w3,w2,w0,w1,w6],[w301,w3,w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 160 [9363014476909199664,72533634341469199,2234700312719611212,16073630689062683721,17368994113215596608,10516766340449239041,5503714669588955365,17371724291943752902,13910234688948048909,10668452216089882628,13390249782634917789,12804772442868527811,12804212796063077057,12950418348080755635,14543165197481391073,10440383746516562866,1962192003323861819]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_10 : List (List Nat) := [[w3,w4,w2,w38,w1,w7,w5],[w231,w3,w4,w2,w0,w7,w5],[w10,w3,w4,w2,w38,w1,w5],[w3,w4,w2,w38,w1,w94,w5],[w302,w3,w4,w2,w38,w1,w5],[w3,w4,w2,w38,w1,w6],[w62,w3,w2,w67,w0,w1,w6],[w10,w3,w4,w2,w0,w232,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 237 [4990905664192581187,12980600045917455685,16438748809839014514,1014121360271617571,4775753298045178594,2634874345818088002,8882580969040847886,12979624906820915956,4909562694670250610,4963620255252236831,4819545453016269378,9166308074681873678,4986684579184291640,6791239405094063700,5341063954276108415,4929563647389155157,16442893152949637343,16427285220041362928,16433991356204642625,1014684311299100192,34]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_11 : List (List Nat) := [[w3,w303,w2,w0,w1,w5],[w64,w22,w3,w4,w0,w1,w6],[w64,w52,w3,w4,w2,w0,w1,w6],[w64,w30,w3,w4,w2,w0,w1,w6],[w64,w62,w3,w2,w0,w1,w6],[w3,w4,w2,w0,w233,w7,w5],[w304,w3,w4,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 171 [1226299701050233312,1224997791483406864,4689465545254349328,5768887926373880897,4851279857482742867,17639808650170085395,16073644233577480461,1215765265360440944,16494167502711182660,1015281852264550000,2391659897953919271,8585750615910646113,12817598451799887889,272]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_12 : List (List Nat) := [[w10,w22,w4,w2,w0,w7,w5],[w26,w22,w3,w4,w2,w0,w7,w5],[w22,w3,w25,w2,w0,w1,w5],[w26,w22,w4,w2,w0,w7,w5],[w22,w25,w2,w0,w1,w7,w5],[w50,w22,w2,w0,w1,w7,w5],[w172,w22,w4,w0,w1,w7,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 122 [8134139137197494498,1392460365947413006,5986182210390330865,8594334275750216515,4774060913172161860,4702003426226346782,16464391975461774388,4846118614357793737,4863407968700392500,8578870337347994748,68]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_13 : List (List Nat) := [[w10,w22,w4,w2,w0,w1,w5,w9],[w20,w22,w3,w4,w2,w0,w1,w5],[w22,w3,w4,w2,w0,w1,w29,w5],[w26,w22,w3,w4,w2,w0,w5,w6],[w26,w22,w3,w4,w2,w0,w6],[w22,w3,w11,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 95 [8305792454061662834,1612585789016188711,12710851710869721425,12686928500969511761,244113922524005697,3531125040725693267,2257241516013732627,21328]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_14 : List (List Nat) := [[w22,w3,w11,w2,w0,w1,w6],[w62,w22,w3,w2,w0,w1,w6],[w130,w3,w4,w2,w0,w7,w5],[w130,w3,w4,w2,w0,w5],[w82,w3,w25,w2,w0,w7,w5],[w234,w3,w4,w2,w0,w1,w5,w9],[w234,w3,w4,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 208 [9515526653003129668,3678951901473472787,3703299427350295269,16073686558329605708,16443824288350419264,158210504426124480,12937491129506673184,2177123643168336008,12837354644626744114,3954778613167957686,229726147110728242,7721054815790359170,17510892802604589073,1590354638523282899,1170393205731129120,2842070509931073762,274]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_15 : List (List Nat) := [[w82,w3,w4,w2,w0,w29,w5],[w10,w3,w25,w2,w0,w1,w5],[w10,w3,w4,w2,w0,w7,w6],[w10,w15,w3,w4,w2,w0,w7],[w10,w3,w139,w4,w2,w0,w7,w5],[w3,w139,w4,w2,w0,w7,w5],[w10,w3,w25,w4,w2,w0,w7,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 107 [12895461645759938786,4935404318046031888,1016739422043976161,16226773202068443155,1157707716869943552,1779356220303426590,2449990209108844577,167144565153888128,569345]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_16 : List (List Nat) := [[w10,w3,w25,w2,w0,w7,w5],[w10,w50,w3,w2,w0,w7,w5],[w305,w3,w4,w2,w0,w1,w5],[w65,w3,w4,w2,w0,w1,w14],[w3,w17,w4,w2,w0,w7,w5,w9],[w3,w25,w2,w0,w1,w5,w9],[w3,w39,w4,w2,w0,w1,w7,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 134 [1779257290832019761,1376051657318697774,1374480872267518276,16222547665713506162,4833275063860072707,5625016899463345377,2237841170593367536,3462726136683880246,231950720299893552,3544676014280160381,16240020895332118954,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_17 : List (List Nat) := [[w59,w3,w4,w2,w0,w1,w7,w9],[w20,w3,w4,w2,w0,w7,w5],[w21,w3,w17,w4,w2,w0,w7,w5],[w21,w3,w25,w2,w0,w1,w5],[w3,w4,w2,w0,w134,w7,w5],[w54,w55,w3,w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 126 [1234234559984270111,1373954201144598546,16231275505940566321,4913480180848134324,3720276036096693117,221574912536424975,1244298995647742175,1013327577887216146,1510360781951156499,1157760597592838946,14]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_18 : List (List Nat) := [[w111,w3,w4,w2,w0,w1,w7,w5],[w306,w3,w4,w2,w0,w1,w7,w5],[w140,w4,w2,w0,w1,w7,w5],[w71,w3,w4,w2,w0,w1,w7,w5],[w71,w4,w2,w0,w1,w7,w5],[w84,w3,w17,w2,w0,w7,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 90 [7497917543376583424,1026891388802069619,1022072131621385404,14124492950175761531,8596180093998350411,4742541168799310882,306276786194438942,3826991168]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_19 : List (List Nat) := [[w108,w3,w4,w2,w0,w7,w5],[w128,w3,w4,w2,w0,w7,w5],[w3,w17,w25,w2,w0,w7,w5],[w3,w17,w39,w2,w0,w7,w5],[w3,w17,w4,w2,w0,w7,w5,w14],[w3,w17,w4,w2,w0,w5,w14],[w54,w3,w17,w4,w2,w0,w7,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 145 [3814599599893643490,10019680176479265419,13974819469378722587,3814795759397309727,2234084490153908400,8902211082433647100,77772988891864337,17645456287581938929,6946784907137114436,6944563872701385473,17394595298174567953,27233561679894080,1711345894]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_20 : List (List Nat) := [[w54,w3,w17,w4,w2,w0,w5],[w26,w3,w25,w2,w0,w7,w5],[w26,w3,w4,w2,w0,w5,w14],[w54,w26,w3,w4,w2,w0,w5],[w137,w3,w25,w2,w0,w7,w5],[w3,w25,w131,w2,w0,w1,w5],[w173,w3,w25,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 138 [2025599923988291680,2025513037565661446,4939074470646690017,16247648345920638993,1446072290073710688,12817632761826645598,16213241320141033496,15066024286852695122,4928613928328773911,8885937545789340929,778561]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_21 : List (List Nat) := [[w3,w25,w2,w0,w1,w7,w6],[w15,w3,w25,w2,w0,w1,w7],[w3,w25,w2,w0,w1,w5,w14],[w54,w3,w25,w2,w0,w1,w5],[w3,w25,w167,w2,w0,w1,w5],[w66,w3,w25,w2,w0,w1,w5],[w3,w25,w2,w0,w1,w6],[w15,w3,w25,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 275 [1157440579237515588,2030945397249270155,1157442756819371198,3536526242131218891,4691819538541523729,1374463286255554881,1158290494049883156,3473598376891854355,1373882734135756080,4846791579078537523,1476351925522862865,15272625884667068740,221014769078895377,1233424519936409668,1459470105553663232,72108240592900417,4468381450684662017,76794226196567109,15273114879545836608,2066971120657]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_22 : List (List Nat) := [[w50,w3,w2,w0,w1,w5,w14],[w54,w50,w3,w2,w0,w1,w5],[w53,w3,w4,w2,w0,w1,w7,w5],[w3,w4,w2,w0,w1,w307,w5],[w216,w3,w4,w2,w0,w1,w5],[w3,w39,w4,w2,w0,w1,w14],[w3,w73,w2,w0,w1,w7,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 166 [4675074023679726433,3544635682575356225,1014270757271843121,3535437918322568723,8219486129632665953,1310870616637092466,7740318279624515859,5698766640836059410,7269165013864443412,4908386694499221745,76578854840439313,2387229002240497073,15890]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_23 : List (List Nat) := [[w3,w4,w2,w0,w1,w7,w217],[w308,w3,w4,w2,w0,w1,w7],[w3,w4,w131,w0,w1,w235,w5],[w3,w309,w2,w0,w1,w7,w5],[w3,w4,w2,w218,w1,w7,w5],[w3,w310,w2,w0,w1,w7,w5],[w173,w172,w3,w4,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 208 [4733534120962128964,2601773567089964076,1289174234201072676,1157442774032794750,2388070128512205072,1302795871286538785,1662184633420295983,1707146902250722071,1460258605920360257,1518083959096942881,1319962056372392315,3540147153011810834,1301957076221755649,1684140519389794882,4822750350220819]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_24 : List (List Nat) := [[w3,w4,w311,w2,w0,w1,w7,w5],[w141,w3,w4,w2,w0,w1,w7,w5],[w3,w4,w2,w0,w1,w312,w5],[w313,w3,w4,w2,w0,w1,w5],[w63,w4,w2,w0,w1,w7,w5],[w142,w4,w2,w0,w1,w7,w5],[w3,w4,w2,w34,w1,w7,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 182 [8885755756146049819,12619671212691424945,72340379320233991,12832007072530503185,12331720489283250982,2383085260716319073,17601440638421754226,17358091446984632333,16432260934870034445,321801177605922609,8594966298673221189,6067531927794349028,2125944744671728724,2604559519147567938,652530133091107771]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_25 : List (List Nat) := [[w3,w4,w2,w0,w1,w314,w5],[w315,w3,w4,w2,w0,w1,w5],[w143,w4,w2,w0,w1,w7,w5],[w58,w3,w4,w2,w0,w1,w7,w5],[w58,w4,w2,w0,w1,w7,w5],[w3,w4,w2,w0,w1,w316,w5],[w3,w4,w215,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 178 [8233624947931689538,4702926879532167794,78731703456374964,8585750615809880352,1663823950262440465,8149107261948625264,1115487196486311447,72534717691413509,87223287430635777,8246673088017662209,3607984603243685554,2842352323891912465,1165889634658858674,62]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_26 : List (List Nat) := [[w59,w3,w4,w2,w0,w1,w14],[w3,w11,w2,w0,w1,w7,w5],[w15,w3,w4,w2,w0,w7,w6],[w3,w11,w2,w0,w1,w7,w6],[w33,w4,w2,w0,w1,w7,w5],[w37,w3,w4,w2,w0,w1,w7,w5],[w37,w4,w2,w0,w1,w7,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 180 [16213246598526882033,1373055901272773154,1411299457434128403,12745734475963503630,819109856254365200,1157440579321283601,1243523401378476385,1014173325348322836,1590053247246339603,2269273326576798303,1373954131890998815,1239018775740683022,3259673856578858516,1288643132855817280,62]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_27 : List (List Nat) := [[w15,w3,w4,w2,w0,w1,w14],[w54,w15,w3,w4,w2,w0,w1],[w15,w3,w33,w4,w2,w0,w1,w7],[w15,w33,w4,w2,w0,w1,w7],[w15,w37,w3,w4,w2,w0,w1,w7],[w15,w37,w4,w2,w0,w1,w7],[w15,w3,w4,w2,w0,w1,w29]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 132 [72340198075142865,16231276598673805569,3954513697948410277,1013327924687992289,4930900636594195200,17789501171590631441,2067169825447031042,1156879820626202671,135401618925383184,1243292637348237569,15892]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_28 : List (List Nat) := [[w3,w4,w2,w0,w1,w236,w14],[w3,w95,w2,w0,w1,w7,w5],[w3,w95,w2,w0,w1,w5],[w54,w237,w3,w4,w2,w0,w1],[w3,w317,w2,w0,w1,w7,w5],[w3,w4,w318,w0,w1,w7,w5],[w3,w4,w319,w0,w1,w7,w5],[w3,w4,w2,w320,w1,w7,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 242 [4747129427336421700,1373055901271062241,1243301022736060432,1246147193764617748,1226742720447582467,6057705785911546118,1225278776032706836,9084655537059082303,1157442778260771140,4944411505238454529,76578854891099921,16246487265285576625,72340379535479875,1302738837592281105,3540147153011810834,1302045037151977729,4265474134594]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_29 : List (List Nat) := [[w10,w3,w321,w2,w0,w1,w5],[w10,w3,w4,w2,w0,w1,w322],[w10,w3,w4,w2,w0,w1,w323],[w160,w3,w4,w171,w0,w1,w5],[w10,w3,w4,w159,w2,w1,w5],[w238,w3,w4,w239,w0,w1,w5],[w10,w37,w4,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 126 [16290102691642867938,7936119214745657876,1018114925016457505,2399892077613555744,4476875084027273490,4478026147104435295,16303666452891577439,2612775950426993393,153423795488251678,1288615404559799010,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_30 : List (List Nat) := [[w10,w3,w4,w2,w0,w132,w5],[w240,w3,w4,w2,w0,w1,w72],[w65,w3,w4,w2,w0,w1,w72],[w3,w39,w4,w2,w0,w1,w72],[w59,w3,w4,w2,w0,w1,w72],[w15,w3,w4,w2,w0,w1,w72],[w10,w3,w81,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 132 [5629796540108374242,3323672060200292897,2525992818872414497,2454846823807983902,16241072219372983825,8174639232555446820,2483454965563139863,16232132056670971105,797736840867483174,301137687347490]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_31 : List (List Nat) := [[w10,w3,w4,w2,w0,w29,w5],[w41,w3,w4,w2,w0,w1,w241],[w3,w81,w2,w0,w1,w5],[w41,w55,w3,w4,w2,w0,w1],[w41,w15,w3,w4,w2,w0,w1],[w10,w130,w3,w4,w2,w0,w5],[w10,w3,w39,w4,w2,w0,w1,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 147 [2408899272295710946,17375219552394285342,2408901484475441683,13164628031356056355,1019135211195142182,2788408935200532261,16208771791287923307,1306345231911748322,4702039562371797006,16299109110587143137,7269390492886902960,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_32 : List (List Nat) := [[w10,w140,w4,w2,w0,w1,w5],[w10,w71,w4,w2,w0,w1,w5],[w3,w4,w324,w2,w0,w1,w5],[w325,w3,w4,w2,w0,w1,w5],[w10,w3,w4,w144,w2,w0,w1,w5],[w10,w3,w138,w4,w2,w0,w1,w5],[w10,w3,w4,w2,w0,w110,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 104 [6121643010068775143,16303279153090798663,2166849638932685380,4472755487816229430,1648887158311890450,1234568068937687330,4747077548121338112,50689641487892]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_33 : List (List Nat) := [[w10,w3,w73,w2,w0,w1,w5],[w3,w4,w2,w326,w0,w1,w5],[w327,w3,w4,w2,w0,w1,w5],[w328,w3,w4,w2,w0,w1,w5],[w3,w4,w2,w0,w1,w329,w5],[w10,w63,w4,w2,w0,w1,w5],[w10,w142,w4,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 124 [16290102691642867938,2009356842128450068,16285685726596698642,2742165592396141078,2171053926313455136,8247135965860229649,2815947647556416114,2625071590876782622,17816770589820929054,71809293]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_34 : List (List Nat) := [[w10,w3,w4,w2,w34,w1,w5],[w330,w3,w4,w2,w0,w1,w5],[w331,w3,w4,w2,w0,w1,w5],[w10,w143,w4,w2,w0,w1,w5],[w10,w58,w4,w2,w0,w1,w5],[w10,w3,w11,w2,w0,w1,w5],[w10,w15,w3,w4,w2,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 175 [2356546192861716706,2612693812959390018,2840401885028315767,16289925671345919767,2387495912380463969,1217943216653738002,153429225999832855,1504783788660621538,1446799067237454306,11615312596153994094,1159131675409899937,4688262687136551956,4937975675756052]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_35 : List (List Nat) := [[w10,w3,w11,w2,w0,w1,w6],[w10,w3,w33,w4,w2,w0,w1,w5],[w10,w33,w4,w2,w0,w1,w5],[w15,w20,w3,w4,w2,w0,w1],[w10,w15,w3,w33,w4,w2,w0,w1],[w10,w15,w33,w4,w2,w0,w1],[w10,w15,w37,w3,w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_35 : LevelN true stop_T 7 stop_d_7_35 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 124 [1204397620747919617,4519074899181582,85896121205055745,16231283231279687137,1157443464703516373,76579258634604560,1165887014775615747,2167430855882903342,2238008712034844944,257]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_36 : List (List Nat) := [[w10,w15,w37,w4,w2,w0,w1],[w20,w42,w3,w4,w2,w0,w5],[w242,w3,w4,w2,w0,w1,w9],[w3,w4,w2,w0,w1,w132,w9],[w3,w219,w2,w0,w1,w5],[w98,w3,w4,w2,w0,w1,w9],[w98,w3,w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_36 : LevelN true stop_T 7 stop_d_7_36 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 245 [1459481904839394017,16150532232589676574,14051761948995227952,4189041574727921856,259435144182047246,6859158227865803577,3594553561907311421,216805212086989585,3544632184704025683,1153220590023294303,4990292629744791809,3616409230615254033,4157827562735104050,12858465890717609998,12908216529340885798,12624270813356826684,7936225589306062329,2162408878975165219,12856412610405214642,6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_37 : List (List Nat) := [[w20,w65,w3,w4,w2,w0,w1,w9],[w20,w65,w3,w4,w2,w0,w1],[w3,w145,w4,w2,w0,w1,w9],[w3,w4,w2,w0,w1,w29,w9],[w21,w3,w17,w4,w2,w0,w1,w9],[w21,w20,w3,w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_37 : LevelN true stop_T 7 stop_d_7_37 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 113 [2167115371768378162,16232118636270141466,2742356555231985968,14898160482570610546,2175116436673785954,1008684131701640977,1906423495921924089,1653672424581296289,12320234540651096598,12320352274983898906,734350239283]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_38 : List (List Nat) := [[w111,w3,w4,w2,w0,w1,w5,w9],[w332,w3,w4,w2,w0,w1,w5,w9],[w108,w3,w4,w2,w0,w1,w5,w9],[w79,w3,w4,w2,w0,w1,w5,w9],[w79,w3,w4,w2,w0,w1,w5],[w3,w17,w39,w2,w0,w1,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_38 : LevelN true stop_T 7 stop_d_7_38 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 100 [6926641927687256866,8583969819049684750,80503038991362850,314983744920493555,12398144661100272,14898821263274237964,462235470018913534,14676957039696020160,95579149006]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_39 : List (List Nat) := [[w3,w17,w4,w2,w0,w9,w6],[w26,w3,w4,w2,w0,w9,w6],[w53,w3,w4,w2,w0,w1,w9],[w3,w4,w2,w0,w1,w162,w9],[w161,w3,w4,w2,w0,w1,w9],[w20,w3,w39,w4,w2,w0,w1,w9],[w20,w3,w39,w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_39 : LevelN true stop_T 7 stop_d_7_39 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 174 [1035944524268702816,16573499518109712224,889005388228618417,16618670071482312806,18207875589668326128,1252389695697198026,2747303705729961510,12979901213699208718,7136831476742629817,17731066054567369486,2483560244925846045,1039116968501382762,7673958284126022043,16231568935997399297,2167676038083289344,18046742]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_40 : List (List Nat) := [[w133,w3,w4,w2,w0,w1,w9],[w3,w4,w2,w0,w1,w110,w9],[w49,w20,w3,w4,w2,w0,w1],[w3,w174,w4,w175,w2,w0,w1,w5],[w243,w3,w4,w2,w0,w1,w5,w9],[w244,w3,w4,w2,w0,w1,w5,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_40 : LevelN true stop_T 7 stop_d_7_40 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 98 [16299093446807924962,1005605499534778930,16071834829567729738,18019363019891590304,18071567211962636838,8005810303684317623,16094191556602575378,7074128130706978208,1017878534790981159]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_41 : List (List Nat) := [[w244,w3,w4,w2,w0,w1,w5],[w245,w3,w4,w2,w0,w1,w5,w9],[w3,w73,w2,w0,w1,w5,w9],[w63,w3,w4,w2,w0,w1,w9],[w63,w4,w2,w0,w1,w9],[w3,w246,w4,w2,w0,w1,w9],[w3,w4,w2,w34,w1,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_41 : LevelN true stop_T 7 stop_d_7_41 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 243 [13164628031410807090,12948097693535770406,2469135940317102627,12252606703138485169,2381880990510926016,2530498721668468385,2531906371455232306,11592034694323203890,13345048778233548328,7665903282352715552,8255347199537472310,2788408933242532466,16407216248201099883,14269504143631705952,16341296826255804062,2842347041654495216,2752656661145172914,2813385441369009583,13483974284610838711,78040372850351]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_42 : List (List Nat) := [[w20,w3,w4,w2,w0,w1,w85],[w176,w3,w4,w2,w0,w1,w9],[w58,w3,w4,w2,w0,w1,w9],[w3,w247,w4,w2,w0,w1,w9],[w3,w4,w2,w0,w1,w163,w9],[w3,w4,w222,w2,w0,w1,w9],[w20,w59,w3,w4,w2,w0,w1,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_42 : LevelN true stop_T 7 stop_d_7_42 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 159 [17587036004508443203,16448258780933893946,8017444250334478432,1689456174927254596,13406636732673823162,16285264871379154809,2500045221165802145,700787134907347488,14629799021336731248,720877385774270875,3034052281615668218,2385314584684097810,2820004462741072702,8584585185045278]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_43 : List (List Nat) := [[w20,w59,w3,w4,w2,w0,w1],[w20,w3,w4,w175,w2,w0,w1,w5],[w52,w3,w4,w2,w0,w1,w9],[w3,w11,w4,w2,w0,w1,w9],[w3,w11,w2,w0,w1,w9],[w20,w3,w4,w2,w0,w1,w6],[w20,w3,w4,w2,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_43 : LevelN true stop_T 7 stop_d_7_43 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 270 [142693386968637665,1225263740471075137,12802239758431582898,3318926576806202922,3904658273784177438,16620009370215836908,7665245019647424001,3460502758143439630,4575648372353343286,13118426313041376187,807950145516449898,13527616462078918499,12336392558089402362,809164913933790128,1445679738681069475,1013363861720423956,4689406168468054288,4683767806036468033,1096116339644490049,1797799475080541259,13141803210400534787,17586865445624570128,8074105880]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_44 : List (List Nat) := [[w37,w3,w4,w2,w0,w1,w9],[w3,w112,w4,w2,w0,w1,w9],[w3,w4,w2,w0,w333,w1,w9],[w20,w3,w33,w4,w2,w0,w1,w5],[w41,w20,w3,w4,w2,w0,w1],[w3,w145,w4,w177,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_44 : LevelN true stop_T 7 stop_d_7_44 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 113 [3035989247545966818,13383765856692806146,14631636234355253257,11077923662409170958,8762774109615266560,1369676658694595111,16069090864887210289,1386567128288675121,8188128076054]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_45 : List (List Nat) := [[w3,w4,w177,w2,w0,w1,w29,w5],[w21,w55,w3,w4,w2,w0,w1,w29],[w21,w3,w17,w4,w2,w0,w29,w5],[w37,w3,w4,w2,w0,w1,w29,w5],[w55,w3,w4,w2,w0,w1,w29],[w3,w17,w4,w2,w0,w29,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_45 : LevelN true stop_T 7 stop_d_7_45 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 88 [2431727931348906615,2753475084171748266,1878051093633702450,135690686797261809,2027165457033781505,806256556605636636,13961464583735493635,6695153]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_46 : List (List Nat) := [[w26,w3,w4,w2,w0,w29,w5],[w3,w4,w2,w0,w1,w29,w6],[w3,w4,w2,w0,w29,w6],[w3,w4,w2,w0,w1,w29,w14],[w21,w98,w3,w4,w2,w0,w1],[w21,w3,w4,w2,w0,w1,w134],[w21,w3,w109,w4,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_46 : LevelN true stop_T 7 stop_d_7_46 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 184 [1874308313572835618,1238789175418689038,1243522779133841424,9435994499916763460,17550300232963126084,451486073369072004,13119279722239362577,1243995431748188400,17370399226497077572,4472094835638194610,12745804875679350292,11592881312308797484,13770489940399952419,13403244250786802194,6610071073689]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_47 : List (List Nat) := [[w3,w109,w4,w2,w0,w1,w5],[w21,w3,w17,w4,w2,w0,w6],[w21,w26,w3,w4,w2,w0,w6],[w3,w4,w334,w2,w0,w1,w5],[w21,w3,w73,w2,w0,w1,w5],[w21,w30,w3,w4,w2,w0,w1],[w21,w335,w3,w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_47 : LevelN true stop_T 7 stop_d_7_47 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 198 [31274629568934450,1163818430004073056,126593440355512674,7378849360471549686,7045466119290764896,479077427294109758,7396618961865277542,13767892962692698369,17563772920304572003,16301891278103143995,81700479079162950,11679771181864600610,3553115436827730594,1022399638700609550,5408247768034616122,16405095749523644586,151952288]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_48 : List (List Nat) := [[w21,w3,w33,w4,w2,w0,w1],[w55,w3,w11,w2,w0,w1],[w336,w3,w4,w2,w0,w1,w5],[w3,w4,w178,w2,w0,w1,w6],[w15,w3,w4,w178,w2,w0,w1],[w3,w4,w2,w0,w1,w337,w5],[w111,w3,w4,w2,w0,w1,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_48 : LevelN true stop_T 7 stop_d_7_48 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 220 [16384369992524825059,1202524441136019888,1157493360191078656,1463915294419267632,1153220590026428465,1293677981246496513,7935384523005575444,3823045984299065633,1241925069060465712,85658222449594627,4252524077983478529,1945854359878974276,1225261686572590149,2788416955245230870,4927047118937465451,1153220829757115893,89824414731777]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_49 : List (List Nat) := [[w15,w111,w3,w4,w2,w0,w1],[w338,w3,w4,w2,w0,w1,w5],[w3,w140,w4,w2,w0,w1,w6],[w3,w4,w2,w0,w1,w223,w5],[w3,w4,w2,w0,w1,w339],[w71,w3,w17,w2,w0,w1,w5],[w71,w3,w4,w2,w0,w1,w6],[w84,w3,w17,w2,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_49 : LevelN true stop_T 7 stop_d_7_49 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 306 [4255343350352052481,1009105637385911108,2316664914377915195,8581353003190788727,6008648407416312177,3679725743883809604,1216587989953544977,12781463137250381874,7721059508923801879,3603127140030228146,2842389505996415538,12854177591953110706,7721183135264214565,18028106836903405234,6578434436139111197,4903858168209168625,7561549594807782959,1246428667935998976,1202826138654126303,5484828607435916000,288307956213104645,1026907233935708224,19142423171322592,2181225743049950212,1088]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_50 : List (List Nat) := [[w108,w3,w4,w2,w0,w1,w5,w340],[w3,w11,w2,w0,w1,w179],[w53,w3,w17,w2,w0,w1,w5],[w3,w17,w39,w2,w0,w6],[w3,w17,w4,w2,w0,w6,w14],[w41,w3,w17,w4,w2,w0,w6],[w123,w3,w4,w2,w0,w6],[w3,w17,w11,w2,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_50 : LevelN true stop_T 7 stop_d_7_50 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 351 [3797567155834196518,6918426988862702523,28892995474097835,12369893230269674677,3727779462657029035,5423459924446296763,4544154835111501643,3742788292891574531,465830114073011728,16957254463912280366,6944832186534128401,1531538338195193857,2212674923739021632,868174510477624641,4746618497996426848,16573781631071290434,6941843285803583665,16599125146953344524,14305151388606163120,78257060458137185,16148813211913979638,13065418381629195876,14654722462009269889,7201263274730456576,7352216231689085030,2184266668738373120,7205161721770548971,31162384330524000,1794430358937269]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_51 : List (List Nat) := [[w3,w165,w4,w2,w0,w1,w5],[w166,w3,w4,w2,w0,w1,w5],[w66,w26,w3,w4,w2,w0,w6],[w26,w3,w4,w2,w0,w6,w14],[w41,w26,w3,w4,w2,w0,w6],[w26,w3,w11,w2,w0,w6],[w248,w26,w3,w4,w2,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_51 : LevelN true stop_T 7 stop_d_7_51 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 241 [2842389497420787729,5409722763741410994,2531425562749968437,2171616910878313266,5063812097505116419,12962595858154591761,1779450734570442305,1590233500060016897,1446011782697148688,1780629398679030670,1170397477763027041,1445901841321693246,7352319910293286420,11885297045494645840,13042536744170556929,1015929039044821278,1264210878515351312,360508362408198]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_52 : List (List Nat) := [[w135,w3,w4,w144,w2,w0,w1,w5],[w135,w3,w4,w2,w0,w1,w5],[w3,w4,w144,w2,w0,w1,w6],[w53,w3,w4,w2,w0,w1,w83,w5],[w3,w4,w2,w0,w1,w83,w5],[w53,w3,w4,w2,w0,w1,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_52 : LevelN true stop_T 7 stop_d_7_52 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 162 [2842336931016225552,7003626431165413042,16400721391918510561,1851898995872772960,12903150980453958449,6985960370592690265,17366341000483639310,8219486129583296843,1832702412887339634,1253482899876941918,6995885043427141275,8000187781883848198,25863855719]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_53 : List (List Nat) := [[w341,w3,w4,w2,w0,w1,w5],[w3,w138,w4,w2,w0,w1,w6],[w3,w4,w2,w0,w1,w342,w5],[w133,w3,w4,w2,w0,w1,w6],[w3,w4,w2,w0,w110,w6],[w49,w3,w33,w4,w2,w0,w1],[w3,w4,w2,w0,w1,w343],[w3,w73,w2,w0,w1,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_53 : LevelN true stop_T 7 stop_d_7_53 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 323 [13164628031377056050,3473152805090496806,3535537772373022256,13897883051004997904,1157446209986768976,13166035058725839120,16270131142113520422,3766476248303145136,3533936900031320523,372688207298487043,1250890134976684803,1226742728469188867,16091468191653498886,1446011796329665984,14628759620023095406,3907492367748352819,3617013795864615354,11969203000782058034,8246813168461296486,7721054784453767794,17673340860686863162,4786384016577293,76807557288820753,5856158434772128030,472783077441]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_54 : List (List Nat) := [[w15,w3,w73,w2,w0,w1],[w344,w3,w4,w2,w0,w1,w5],[w345,w3,w4,w2,w0,w1,w5],[w346,w3,w4,w2,w0,w1,w5],[w3,w4,w2,w249,w0,w1,w6],[w141,w3,w4,w2,w0,w1,w250,w5],[w3,w4,w2,w0,w1,w250,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_54 : LevelN true stop_T 7 stop_d_7_54 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 187 [207518805281276161,1169547474327845694,1169547474327845633,16231276883316783873,1306362123833773601,7003344940082209291,16244807897016922625,1648883037296792097,11173776682767225362,4848884967661568227,3679725744696044315,2383614421619639057,8869295212162392334,16222646621688721937,3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_55 : List (List Nat) := [[w141,w3,w4,w2,w0,w1,w6],[w3,w4,w2,w0,w1,w347,w5],[w63,w3,w4,w2,w0,w1,w6],[w3,w4,w2,w0,w1,w348,w5],[w142,w3,w4,w2,w0,w1,w6],[w107,w3,w4,w2,w34,w1,w5],[w3,w4,w2,w34,w349,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_55 : LevelN true stop_T 7 stop_d_7_55 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 234 [1273299629020457745,12748196423406824347,12806753755638446521,1158853584870353674,13166035058725839120,16216105538771118886,14703675627058431040,4841663241556919057,13897883416127030046,1618770455809964892,8133907107040143143,17371317535959630881,6045010557530270733,6981199228820124469,2689261688435630674,2487660324642229042,1021121805046022075,3324561295220863527,2464105485399351851,1422712937521331]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_56 : List (List Nat) := [[w350,w3,w4,w2,w34,w1,w5],[w154,w3,w4,w2,w34,w1,w5],[w3,w4,w2,w34,w1,w351,w5],[w352,w3,w4,w2,w34,w1,w5],[w3,w4,w2,w34,w1,w6],[w30,w3,w4,w2,w0,w1,w85],[w176,w3,w4,w2,w0,w6],[w353,w3,w4,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_56 : LevelN true stop_T 7 stop_d_7_56 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 338 [2499746630212935906,2500661124578747406,18136601591258603358,5928111852967040269,3612764488633201442,4779510191071571327,8882862444017662770,2822422451595246516,2646792443082642759,16432243343378816578,4766020227126141616,16293194359435960843,4987232204108128784,12984797277053415220,7762997824972190528,16091561873218290773,1027017408784319184,16121550436090725461,4916719286979215920,15050802219186397411,16400125486622248147,4702039580462887168,4916582998006104801,13133687495280628659,1005341437855162643,2441236944145092941,2840401885028315767,4909830906189591]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_57 : List (List Nat) := [[w3,w143,w4,w2,w0,w1,w6],[w58,w3,w4,w2,w0,w1,w251,w5],[w3,w4,w2,w0,w1,w251,w5],[w58,w3,w4,w2,w0,w1,w6],[w3,w221,w2,w0,w1,w5],[w3,w4,w57,w2,w0,w1,w5],[w44,w3,w4,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_57 : LevelN true stop_T 7 stop_d_7_57 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 238 [7134600194964074513,1382904363650073683,1874098901925167153,11754692037584155154,7721183109207621889,5793319140468074162,1080882643892548420,17298778734872887573,13061657042324021328,1897134814965051668,725098231989552128,4702061837251465242,3797065975209168404,7740318279652159542,16285953797544677634,2449995683261194801,2477012943848346147,6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_58 : List (List Nat) := [[w15,w3,w11,w2,w0,w6],[w3,w11,w57,w2,w0,w1,w5],[w44,w3,w11,w2,w0,w1,w5],[w15,w3,w11,w2,w0,w1],[w15,w62,w3,w2,w0,w6],[w3,w33,w4,w2,w0,w1,w6],[w37,w3,w4,w2,w0,w1,w6],[w3,w112,w4,w2,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_58 : LevelN true stop_T 7 stop_d_7_58 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 388 [16231326000644948273,1005221985722240514,7223777172529549637,1463915147029799184,16384972940841656129,5419032544044528817,86425131841291025,1253483264096613707,6989693296284100171,7256625231372366003,1913749493358061056,207518805265481984,1162756714220766526,1153220590037901087,4689465544577187856,4702040797528195809,1252075876378477281,1535972888516952160,5827458850563883825,11186400588834226453,4907575799243157811,1022511939478165939,11183468061556675344,459386060653834297,9579326907336049691,11172868905866825905,692215149535237019,6926143831449232990,27027511404051974,16544905678753150470,1711302145]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_59 : List (List Nat) := [[w52,w3,w4,w2,w0,w1,w14],[w3,w11,w4,w2,w0,w1,w14],[w3,w11,w2,w0,w1,w14],[w3,w95,w2,w0,w1,w6],[w96,w3,w4,w2,w0,w1,w14],[w3,w81,w2,w0,w1,w6],[w41,w30,w3,w4,w2,w0,w1],[w30,w3,w11,w2,w0,w1],[w30,w3,w4,w2,w0,w1,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_59 : LevelN true stop_T 7 stop_d_7_59 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 376 [18126763174106771473,17523509659413771200,17537867983954763659,7351072054643384219,17322551735335936353,13141803770439623060,1096116748933209592,17515001398966563907,451501269514761501,10333184925071509009,11475487762027180222,12722508504813015360,220986389331927808,437137528010650385,1927347543355031824,30984311827154241,4904908126115103732,5435578944388332735,4987226709480760337,798035504588046132,76567863854628913,4690888098637221990,3675058328402399557,4593447100505537423,793509779937967632,217020518514044931,14787885146227925040,220116743844211955,15159061327700545470,16220612452927610364,16083202052988146481,3686745281800229233,48]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_60 : List (List Nat) := [[w3,w4,w57,w2,w0,w1,w6],[w44,w3,w4,w2,w0,w1,w6],[w3,w11,w57,w2,w0,w1,w6],[w44,w3,w11,w2,w0,w1,w6],[w156,w3,w11,w2,w0,w6],[w3,w165,w4,w2,w0,w1,w6],[w166,w3,w4,w2,w0,w1,w6],[w3,w4,w2,w354,w0,w1,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_60 : LevelN true stop_T 7 stop_d_7_60 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 332 [243444274462581603,8205334517912057363,1384644761545290005,1036726241875840817,8004694922540434528,7148908472554227225,7002822956695352479,2157755712444747550,3766470428672058295,14921287596303479263,16653731099199999543,16073739889458307845,6919236027480960881,17928657725271640854,16578577475029051421,293261810449358065,4973768988597030977,16149221141646535508,1291213706500269120,3467229670506828884,3535379698701059382,3482832682474287379,3536908129217687569,1238546044309877008,3483395632427708691,1157531825601582495,18310176891581043982,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_61 : List (List Nat) := [[w3,w4,w2,w355,w0,w1,w6],[w356,w3,w4,w2,w0,w1,w6],[w226,w3,w4,w2,w0,w1,w6],[w227,w3,w4,w2,w0,w1,w6],[w3,w126,w2,w0,w1,w6],[w3,w4,w2,w136,w1,w6],[w3,w224,w4,w2,w0,w1,w6],[w225,w3,w4,w2,w0,w1,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_61 : LevelN true stop_T 7 stop_d_7_61 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 335 [16430895075606414148,1244138346695996434,2180028522198995268,4327467847196621841,76811998519641148,221107518934635363,3536525485310796561,6167712620092788913,14920765607438070035,6133362020808921403,4987226643086040883,1382904363697168180,1154629073075450123,2126226035414427137,30984311827154241,1527033424916067893,6216184229354214193,819960136349341201,1203658555980344309,1310792755860870465,244040871521095861,3536224078028587844,1953211770423709467,3536384829297983763,1954020295833760016,54648118655119]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_62 : List (List Nat) := [[w3,w357,w2,w0,w1,w6],[w3,w127,w4,w2,w0,w1,w6],[w97,w3,w4,w2,w0,w1,w6],[w3,w4,w157,w2,w0,w1,w6],[w37,w3,w33,w4,w2,w0,w1],[w3,w33,w112,w4,w2,w0,w1],[w15,w3,w33,w4,w2,w0,w1,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_62 : LevelN true stop_T 7 stop_d_7_62 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 247 [1225842473847567920,1154629073075638579,6057653005829826049,306252339190448404,7134603701215163459,3679725745693999443,307095646122279697,1067090963846156390,11476348332683493393,2158315503716990198,8787423319670392169,16180160183735549199,4675090137337815136,1089309925476196100,2167731485590552861,10727639436999323716,17994607314693896633,12817413584357101314,12739308998067269644,3515904806743748620,6985885231761522891,3405778945]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_63 : List (List Nat) := [[w15,w20,w3,w33,w4,w2,w0,w1],[w15,w37,w3,w4,w2,w0,w1,w29],[w41,w15,w37,w3,w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_63 : LevelN true stop_T 7 stop_d_7_63 := levelStep_fast (nl := 188) (nx := stop_x_6) (decHints stop_P 26 [9580861754516258515,3515904952235986989,305]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7 : List (List Nat) := ((((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ stop_d_7_7))) ++ (((stop_d_7_8 ++ stop_d_7_9) ++ (stop_d_7_10 ++ stop_d_7_11)) ++ ((stop_d_7_12 ++ stop_d_7_13) ++ (stop_d_7_14 ++ stop_d_7_15)))) ++ ((((stop_d_7_16 ++ stop_d_7_17) ++ (stop_d_7_18 ++ stop_d_7_19)) ++ ((stop_d_7_20 ++ stop_d_7_21) ++ (stop_d_7_22 ++ stop_d_7_23))) ++ (((stop_d_7_24 ++ stop_d_7_25) ++ (stop_d_7_26 ++ stop_d_7_27)) ++ ((stop_d_7_28 ++ stop_d_7_29) ++ (stop_d_7_30 ++ stop_d_7_31))))) ++ (((((stop_d_7_32 ++ stop_d_7_33) ++ (stop_d_7_34 ++ stop_d_7_35)) ++ ((stop_d_7_36 ++ stop_d_7_37) ++ (stop_d_7_38 ++ stop_d_7_39))) ++ (((stop_d_7_40 ++ stop_d_7_41) ++ (stop_d_7_42 ++ stop_d_7_43)) ++ ((stop_d_7_44 ++ stop_d_7_45) ++ (stop_d_7_46 ++ stop_d_7_47)))) ++ ((((stop_d_7_48 ++ stop_d_7_49) ++ (stop_d_7_50 ++ stop_d_7_51)) ++ ((stop_d_7_52 ++ stop_d_7_53) ++ (stop_d_7_54 ++ stop_d_7_55))) ++ (((stop_d_7_56 ++ stop_d_7_57) ++ (stop_d_7_58 ++ stop_d_7_59)) ++ ((stop_d_7_60 ++ stop_d_7_61) ++ (stop_d_7_62 ++ stop_d_7_63))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 stop_l_7_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_8 stop_l_7_9) (LevelN_append stop_l_7_10 stop_l_7_11)) (LevelN_append (LevelN_append stop_l_7_12 stop_l_7_13) (LevelN_append stop_l_7_14 stop_l_7_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_16 stop_l_7_17) (LevelN_append stop_l_7_18 stop_l_7_19)) (LevelN_append (LevelN_append stop_l_7_20 stop_l_7_21) (LevelN_append stop_l_7_22 stop_l_7_23))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_24 stop_l_7_25) (LevelN_append stop_l_7_26 stop_l_7_27)) (LevelN_append (LevelN_append stop_l_7_28 stop_l_7_29) (LevelN_append stop_l_7_30 stop_l_7_31))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_32 stop_l_7_33) (LevelN_append stop_l_7_34 stop_l_7_35)) (LevelN_append (LevelN_append stop_l_7_36 stop_l_7_37) (LevelN_append stop_l_7_38 stop_l_7_39))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_40 stop_l_7_41) (LevelN_append stop_l_7_42 stop_l_7_43)) (LevelN_append (LevelN_append stop_l_7_44 stop_l_7_45) (LevelN_append stop_l_7_46 stop_l_7_47)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_48 stop_l_7_49) (LevelN_append stop_l_7_50 stop_l_7_51)) (LevelN_append (LevelN_append stop_l_7_52 stop_l_7_53) (LevelN_append stop_l_7_54 stop_l_7_55))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_56 stop_l_7_57) (LevelN_append stop_l_7_58 stop_l_7_59)) (LevelN_append (LevelN_append stop_l_7_60 stop_l_7_61) (LevelN_append stop_l_7_62 stop_l_7_63))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 446 = stop_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_0 : List (List Nat) := [[w45,w36,w3,w2,w0,w1,w5],[w3,w4,w2,w0,w1,w228,w5],[w137,w3,w4,w2,w0,w1,w5],[w3,w4,w2,w0,w1,w5,w229],[w358,w3,w4,w2,w0,w1,w5],[w36,w13,w3,w4,w2,w0,w1,w5],[w22,w36,w3,w4,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 572 [13164628035011576032,3292168586452271910,2531988499819667566,8246779559388324643,3488924884072313458,1235690494824276016,9299371178483409119,1225053872583608241,2162010791803425248,1464814633942850209,4473271816685683777,207448320790055696,2310364270016135440,167198687411177648,2310381798768518322,10926320030588944,10896925397226146,2670111976446820369,7721054784461416231,4455013308335986354,4192916894242436011,4013563994559951619,7665245019647424000,16070535631844946694,16117182104484050016,12336831327921439840,12371399930425838256,12901611925127871419,3503979746071087924,2307755068527517744,12826897290138494240,3616953659576852516,8583915913436346082,2752656660444703522,12858465721965929035,734150971146529574,1019979691711406114,5932052539907837477,9811293942525394,2450228879584023778,2689230560469078528,5631512800799106386,2697131770534897447,10444502717332923173,89269586]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_1 : List (List Nat) := [[w36,w3,w4,w2,w0,w1,w7,w5],[w10,w36,w3,w4,w2,w0,w1,w5],[w36,w3,w4,w2,w0,w1,w5,w9],[w21,w36,w3,w4,w2,w0,w1,w5],[w36,w3,w17,w2,w0,w1,w5],[w66,w36,w3,w4,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 304 [6980316661761128624,1781367195949957157,16093065665765716275,13105651880650876256,7721183127461035448,2486585275703240370,2306456193610031739,15095538246033088622,16171898638747304480,10136383416612946464,147106298024672176,3919200173481996857,7353804662493999375,7353804662493807106,16171061428159148663,2315548546832539171,2314971292222992414,806742649861246496,16150486636434722850,13105567138731396529,16479204497359363588,16522388099379032065,2315446152612478465,2314900924013421202,2958340548921925710,7080276549473295118,60177907746]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_2 : List (List Nat) := [[w36,w3,w4,w2,w0,w1,w6],[w15,w36,w3,w4,w2,w0,w1],[w3,w4,w2,w0,w1,w168,w5],[w252,w3,w4,w2,w0,w1,w5],[w3,w4,w2,w0,w1,w5,w230],[w359,w3,w4,w2,w0,w1,w5],[w45,w13,w3,w4,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 520 [9286511356048083712,3317110996820947168,6980557343978025445,1005866231280041479,6044054042492134774,9659641622805106912,9659642742401709792,71503856244750495,6072433403561905653,3391393098219806943,1918815472352092183,1288048245273003072,1900764584588926992,1172366437605524801,1900764322712510788,2233804111185194512,1011251836819083287,1490974411947508060,4521260801411856,3535379672462545667,76562361967711025,1446013101185241905,12750643821952950596,11746438121110059699,808311483656089827,11963455872101474307,17320897151294976102,18067240747880400397,12336392558089389581,13455349046326931627,807467096181259195,11542779311438405819,6534775865048498224,13524367661713435395,4035401429291147316,13489604331795001568,13524427010958664451,13525635018619773035,12336392558089362107,3475295893337123760,2842020384251294986,13092232062145312434,17632918222276986195,4327736797046035213,2257769420175835227,3847958776]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_3 : List (List Nat) := [[w45,w22,w3,w4,w2,w0,w1,w5],[w45,w3,w4,w2,w0,w1,w7,w5],[w10,w45,w3,w4,w2,w0,w1,w5],[w45,w3,w4,w2,w0,w1,w5,w9],[w21,w45,w3,w4,w2,w0,w1,w5],[w66,w45,w3,w4,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 369 [2537692836214026275,3617149555238859534,5980907691047793973,2175297156949161139,3844723139823227442,6980316867922497077,1370000297575781181,63915923088610171,1009337394561867573,3845336171415614211,3473124905508200275,1004836246476851998,3675850306648493030,2789612901669964544,16092771051538284816,6980301456000548448,12937780370017026142,796627210820706107,3675842963611816163,16426332030389063225,6980538947508306692,17511459192101539327,16357971062244505101,12923982036750711985,16293513485402300212,16358097658208986992,16359059509596267297,225233242704776690,216985335177095476,3472342592815149827,4914055779713081886,3473213978394768192,3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_4 : List (List Nat) := [[w45,w3,w4,w2,w0,w1,w6],[w15,w45,w3,w4,w2,w0,w1],[w360,w3,w4,w2,w0,w1,w5],[w3,w4,w2,w0,w1,w169,w5],[w3,w4,w2,w0,w1,w5,w48],[w3,w4,w2,w0,w1,w48],[w170,w3,w4,w2,w0,w1],[w13,w3,w4,w67,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 592 [3819110758946474755,3521869269451159552,13757296453628128,4517980199867076747,16091365032883793968,3692392261533716848,364234383922626528,2246735947906287630,16077376278462213639,16151893950067241584,556440974817025885,12745275869868612366,16502790129242017284,12539340800946988209,6582943584324834485,1968830681030346165,383229396726128401,1969675117210704545,13091990165832412945,12982541895144155671,313867781995344149,1274829930073297985,1564353126278017355,2236911395749826993,12926284177098214170,4193330344666311475,3509310794408965011,7762995979844038709,6584459516004705819,13486938910172361478,4299595875873405883,6573895613668176731,13491582970857829203,13487079165827165115,1962245329368953643,3509152628746170547,6557505699174413232,16336159703979265883,838498220202258865,13092726845812881675,12731883058164331953,13092723560176334261,12804490963576796593,12804490963526464178,10416902840823554544,12106380462961376,3124104771058336335,387223737833577259,12817467794862574768,6564843848398451381,2677304582176713472,12838370704942627115,3617000914997683489,2531906049517401522,8877490222001758839,8226707292814257042,2788408933242532466,658138674539]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_5 : List (List Nat) := [[w13,w3,w4,w2,w0,w1,w7,w5],[w13,w4,w2,w0,w1,w7,w5],[w10,w13,w3,w4,w2,w0,w1,w5],[w10,w13,w4,w2,w0,w1,w5],[w13,w3,w4,w2,w0,w1,w5,w9],[w21,w13,w3,w4,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 457 [8939956641193308228,12966975049702899984,12917508715935637265,2677323042244772273,12989786635429597684,8887772910521237745,7721183137857124191,6913856322483136178,6324709419671835576,1963817600984044608,17600548639338746949,14191400721284289872,4487771175043314779,17602254565823239237,5557190446153856049,2475609933516915124,16308232501260866088,11957649845636883088,2239944890237461426,6850573509578981929,4891502030283427621,1953192531015839007,5932632700941875234,17590534244324618018,1956006662661872593,4621890444347945499,1964162190803685915,17605772875874314098,2612333035662755156,7721054784461416231,773125673802024626,12252266793380556902,1221013199675165696,16281554662135117855,6201334519540462125,16317230257906627963,17722497483544405680,154567773223248565,6561226847855030498,171385903921885922,2954960259250300130,2466598362212606735,37183]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_6 : List (List Nat) := [[w26,w13,w3,w4,w2,w0,w1,w5],[w49,w13,w3,w4,w2,w0,w1,w5],[w13,w3,w4,w2,w0,w1,w5,w6],[w13,w3,w4,w2,w0,w1,w6],[w15,w13,w3,w4,w2,w0,w1],[w3,w4,w2,w67,w0,w1,w7,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 515 [2716321836418420769,7719863713445531871,4878969658481660523,4674474022211179780,11939324437493537541,4680845596190026543,16001101851178324212,2667605105410454878,2842399440049861323,773132265024042674,8362616866722754662,3460368749430835872,13065990770015841195,1959917273364714931,12905910372653874193,1274520898317791664,4914626761100825099,8643237758510236665,6905695625222688539,1986568687820953534,2971304801594397109,4292970261756949099,367918078828471611,16262590342320635419,13411450426377744465,5497866753783476401,2250703716797390677,17991689066218533363,5500235335691816949,14216745774629605813,16518167371573827316,17565475725834408369,12698903766701653041,13338258776405253011,13059193968268652979,1954064276469289907,12951421998873858489,9489563465618272348,1946593256623774523,10761872293515442971,12907089979795288293,15254735733959564115,10440383746516794201,16444114602558731579,302906809208910896,4934613976489416004,12629578963585484207,17375314129694332917,321357721293300787,17524165343056961]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_7 : List (List Nat) := [[w10,w3,w4,w2,w67,w0,w1,w5],[w3,w361,w4,w2,w0,w1,w5],[w3,w4,w2,w38,w1,w5],[w231,w3,w4,w2,w0,w1,w5],[w3,w4,w2,w67,w0,w1,w6],[w3,w362,w4,w2,w0,w1,w5],[w3,w4,w2,w0,w1,w232,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 522 [2607058290774003938,2842407853711303716,8246779384030801742,144813548449711218,16149943587409232507,178771954036449313,2368929550993205170,9079819944766480608,2314885530901161138,13077181547468038176,13497205562837120242,16509797914269143730,3133194391632172978,3121753091329448783,2203757881271115605,2716324246129901461,2676586374339317792,5859828688110018336,5931893823635787813,11697294360971464930,11624095345002430994,2671286462574359066,1013892734933680724,3838687516307050773,4923326043092491061,5784100031389975603,16522439657798321246,9796831003570112496,4990064564828981887,6072264119031971909,8867034973441640575,2182871775405017008,1010971118844009440,16522401776424444027,1005802742369025537,2806047525308404151,4979469382386716901,17654362400709743956,5884548508706492726,4990359219990130911,12777804250311103760,1248955139854753556,23161433313557]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_8 : List (List Nat) := [[w64,w22,w3,w4,w0,w1,w5],[w64,w3,w4,w2,w0,w1,w7,w5],[w10,w64,w3,w4,w2,w0,w1,w5],[w64,w3,w4,w2,w0,w1,w6],[w363,w3,w4,w2,w0,w1,w5],[w3,w4,w2,w0,w1,w233,w5],[w3,w4,w2,w0,w1,w5,w364]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 583 [5931904106375359378,10534572991236154034,2499746468158973266,2535002274143872807,3687975766175458083,3849212854261953147,4631180023315379263,12746331865374200078,16124872333323224081,4923653013788437616,12858465558732962629,2891964224830073638,5828311375113495986,12836424575724204258,9521215380322788641,1969555326053257794,5212148370920199428,4631183934299889493,4563628448309054272,1006465984513498964,5032759718000739799,6822764602485657172,6072363324187439327,8104601891491377375,528899238079694683,1010859106697742167,6559226805751320071,8102104060228694023,12539340798152466544,506381209840219317,1669552531223984062,1979461162033837167,1249099176884901799,1918950547134312533,6563815324013501275,1677327483991972727,3131328967818154673,1232598007085405361,3978656539911586075,3966324607118947047,13148043157049798777,7364342679291542451,13507055834051869552,12931439504622072503,13491384854515136368,13487079326939331387,12914999623138195243,17559658878461360944,11580410]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_9 : List (List Nat) := [[w22,w3,w4,w2,w0,w1,w7,w5],[w22,w4,w2,w0,w1,w7,w5],[w10,w22,w3,w4,w2,w0,w1,w5],[w10,w22,w4,w2,w0,w1,w5],[w22,w3,w4,w2,w0,w1,w5,w9],[w21,w22,w3,w4,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 441 [4017513350085260100,2672608374320033559,3727912948107277745,5926296444971784987,8006066653436919618,13958259961837908821,2500116352005944103,3522295608639691570,6060508331774253851,3695346101218455579,4907617123776676948,3593798028059037887,5171288241096373061,5900872151989492526,12989283916812109124,2442106877270840305,2531988521371099730,8246782383600230971,5107674761615700594,12804336446112867647,2676583290549458209,8246726719362561070,4903840423184806322,17449041117135185666,12845766920506778964,2821266728231570977,4733534096450724903,14103929537268953524,3644383015480605240,16397880258062340976,16368669867252103857,12909420501150159760,6427395541240607349,5943359703007543091,8246339623470036706,3738606107798697186,2468491746]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_10 : List (List Nat) := [[w26,w22,w3,w4,w2,w0,w1,w5],[w49,w22,w3,w4,w2,w0,w1,w5],[w22,w3,w4,w2,w0,w1,w5,w6],[w22,w3,w4,w2,w0,w1,w6],[w15,w22,w3,w4,w2,w0,w1],[w3,w4,w2,w0,w1,w5,w253],[w3,w4,w2,w0,w1,w253]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 586 [3628534637186732065,13065596394074690851,6581360309662102323,12802062556042682129,12890780698665764165,8287244909665645909,4265528064134378443,3329625989225523058,11778054265949728822,6572192445184140035,13912493567759369525,807001071920615731,3966283735669874707,1959683893110256688,8877537092674213007,10891715125254927795,13344644211813853491,5887202086039658035,1953216552466702768,3472365142398403388,1953212876863877899,3836626200709821779,6108372231440764443,3734361455574603035,6036260913247850316,3730417670553803550,13347266014201243379,13347424344412470019,4255428553381657427,12804772077743419824,16085480436510340017,367952782164209728,13083208822633912789,13050898816657516275,12818717171369882963,4274959738743271859,9487731686516275995,806341159741832115,12348873524846461699,3472388175966223110,13511274284260024416,5983800365811280827,12325003288373801139,806341196274907904,11581863187683455163,3503853495505662000,16725055215769268448,361695392502417409,5802073760166971400,795730343277318149,134250720]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_11 : List (List Nat) := [[w365,w3,w4,w2,w0,w1],[w82,w3,w4,w2,w0,w7,w5],[w82,w3,w4,w2,w0,w1,w5,w9],[w21,w82,w3,w4,w2,w0,w1,w5],[w10,w3,w4,w2,w0,w1,w7,w5],[w10,w3,w4,w2,w0,w7,w5],[w65,w3,w4,w2,w0,w1,w7,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 437 [578714408933429392,13065418383309176960,914319029026430593,6127237133044408523,12691287347734546432,3624270914818432552,3602938947517448232,8570392657000886834,9287128331802348339,12856412109125350002,12321960776337419046,3459662590336076971,14505852635792278283,13891036529312805056,482565818612655984,153318277064548926,154739802791608546,3612852410437738528,2450770327866712587,16231326006903832832,1729672611750810693,1264131269305766017,12856412109125350002,1364838506452577062,18036679798323421665,2531340890775347832,2999156829603045155,2842354323067346702,10020918157266826930,11461143865138026863,2788408935200532265,1446520878414606955,2383601696700857876,1225261676911210785,7721054815783078672,969168576802]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_12 : List (List Nat) := [[w3,w4,w2,w0,w1,w7,w5,w9],[w21,w3,w4,w2,w0,w1,w7,w5],[w55,w3,w4,w2,w0,w1,w7,w5],[w3,w86,w4,w2,w0,w1,w7,w5],[w84,w3,w4,w2,w0,w1,w7,w5],[w3,w17,w4,w2,w0,w7,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 452 [1374411126504111647,7147302627672952590,12247736206356333043,4736536915387927199,12246318710259359555,13776847176669045041,12905080334519079735,255351762359223088,1239757492988261443,3783269102751253306,3506262399056229026,9286231062444593631,7721054815786634740,1376146763427324706,1016053533013970960,1261307036026601752,1158285004167647556,1243295986080616464,105023086718017860,2317040183629127155,76697606205751520,10745008173727419906,8902330052961841531,154444323052922139,17603602498121106352,16073644214403970333,1682960895112726656,9803760525007762496,12970617634612084959,4630830733388103688,62896962587910011,10308317602072802379,5886679764468559887,13806050603127910837,1044976195987013640,627416521329562079,10018803313111228047,116827202342400123,13050170697724955406,17296215237403037777,14017631895467]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_13 : List (List Nat) := [[w26,w3,w4,w2,w0,w7,w5],[w3,w25,w4,w2,w0,w1,w7,w5],[w3,w25,w4,w2,w0,w1,w5],[w3,w25,w2,w0,w1,w7,w5],[w3,w25,w2,w0,w1,w5],[w252,w3,w4,w2,w0,w1,w7,w5],[w50,w3,w2,w0,w1,w7,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 513 [1765427044507236049,13668732394854552596,17586284659226844600,17798066349544522832,119926898481393425,1707387559921911108,17798066412561595275,10237879600700388369,12899306796509764463,1011215348057003320,108092717817675793,4900254046531618513,13767522335966564613,3570099962015059981,339393631874276371,626810117184948367,413770297513410699,18303949262918911246,12745269469044933889,3485751057482898948,13875366466689692555,4544262798727779781,1176635853821194295,12724390718385096129,4689872020553183464,932616740418950236,6635123160760205652,14920834551309538481,2157572702291685649,7345523854924579318,6630922306796289877,383332656373303407,14251043208689635408,2158631961563056981,415650636567871511,111236671990976270,8867995533050986844,72392812763824609,11390748328811626753,1264257246922748811,6655227932110326667,4968023853693635377,17514997013762219507,10031965630838508484,17587054607795958155,5021930392643507396,17427554309709775227,12761353662695846340,17385897810818806040,212948765]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_14 : List (List Nat) := [[w3,w39,w4,w2,w0,w1,w7,w5],[w49,w3,w4,w2,w0,w1,w7,w5],[w3,w4,w2,w0,w1,w7,w146,w5],[w43,w3,w4,w2,w0,w1,w7,w5],[w3,w4,w131,w2,w0,w1,w7,w5],[w3,w4,w2,w0,w1,w7,w235,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 399 [1156879820623564593,1227197093864610447,17366184311534982047,16216531388693745945,3462736428945117506,13262521542996332830,3675285502626603283,16403019692500136907,1166937212110178819,13262532125277257951,1022511607155702579,1950534733384455232,12777016776644563729,8192400533367361799,1275611023077036401,1248480153342144855,1447571933862629717,5842770864346174014,94858308952015329,12763555255096250705,12961678663561069077,13957838595739097921,1953229648777455559,12760303423316554836,16088006919839826193,1243482169390943089,12844844779701784340,1374467699121209890,17368045449781777691,14921570754436917021,16282515915369944855,16238605949425776513,5]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_15 : List (List Nat) := [[w173,w3,w4,w2,w0,w1,w7,w5],[w172,w3,w4,w2,w0,w1,w7,w5],[w3,w4,w147,w2,w0,w1,w7,w5],[w3,w4,w2,w0,w1,w7,w5,w85],[w66,w3,w4,w2,w0,w1,w7,w5],[w59,w3,w4,w2,w0,w1,w7,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 423 [9358199756388635953,4747164630432748560,14921852393093144852,4709377701097877776,3766101249860209905,1243292861771920456,4906021862678626783,1007822112359199809,6072335836396341192,4978519470592882612,8859788834062503153,2383602245134705783,1225261677429195041,14920708302659767056,1305504589521420586,4891228131308737602,3761689263525596660,312861495031781876,9286233592584094804,16231330704458976845,17642866882848768944,4687762843955726365,9358273939791089217,4847206855475484441,4689444662149333827,16470860866843315010,17583208820849653697,12980530104823453469,3148651744252412485,16073830983833566786,16231255639452417153,16073630180623581557,17366286368602398593,1259618185997517240,17501400804166300020,57814]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_16 : List (List Nat) := [[w3,w4,w2,w0,w1,w7,w5,w6],[w3,w4,w2,w0,w1,w7,w6],[w15,w3,w4,w2,w0,w1,w7,w5],[w15,w3,w4,w2,w0,w1,w7],[w3,w4,w2,w0,w1,w236,w7,w5],[w3,w4,w2,w0,w1,w7,w5,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 487 [1374496269188403524,12781514878628213008,10020528811533218584,16231276609246663697,1228094023165800511,797430776681468171,4907546149285597201,7201546110418583987,379428479330943747,17424160913813407761,2219995240215392588,4904780913597713153,9301078119579472155,17883257662097332241,1202754739255607651,10511398167702876432,12758801184669569046,1157781423245033744,76578855017582606,4905564864474913969,1382342310403242977,17983400047173770737,2058672490849347869,110689132985192464,628446460677010161,9804767513765223195,1226461506626850944,3022705959101339656,9347424147299376305,1951485479418627089,3423159585001890132,1374463416230548545,2067434872440566032,792912896559498254,1244120367339794913,120453780273827347,221927484609871089,4690694222766480881,1711330561194279953,1225226536306154993]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_17 : List (List Nat) := [[w3,w4,w2,w0,w1,w5,w14],[w54,w3,w4,w2,w0,w1,w7,w5],[w54,w3,w4,w2,w0,w1,w5],[w237,w3,w4,w2,w0,w1,w7,w5],[w137,w10,w3,w4,w2,w0,w1,w5],[w10,w3,w139,w4,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 434 [1264822326167287344,1203369774173718739,1747121850632375811,437046235998107377,13237769782773800715,4689528422728785328,12777094005961001793,10164918003962877248,17370578465195758769,1374454453431288114,1459465956653011731,17366368282704142641,4689779789938161181,3576384843410183185,8878759816844247307,1202842722395796481,12825143501881913675,5214946473489928208,1155159083917016884,4901976737955131697,1651678794127642886,4647504879576150323,2157524082726540305,17298760480497545609,17586901920181725725,6493611089058679325,3536523147339218705,1157707683068981473,1201920420296602059,2932449953393532686,12686113626517499424,2387231958420685352,8865529385124421966,5264129507647950338,8714646649271438155,10439156065828020704,8134064585390493172,1918816085117153831,1487699125019255]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_18 : List (List Nat) := [[w3,w139,w4,w2,w0,w1,w5],[w160,w10,w3,w4,w2,w0,w1,w5],[w10,w3,w4,w2,w171,w0,w1,w5],[w238,w10,w3,w4,w2,w0,w1,w5],[w10,w3,w4,w239,w2,w0,w1,w5],[w240,w10,w3,w4,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 281 [2184398917813645536,1010405038901698123,71499801808276997,136598213091876357,10055168329240413438,2963110042508587042,2927866501834858258,1020524770301729550,2455836264064279131,2999924165308375569,2604246265146434130,3324133586375934706,12258218616153077540,2614101157825642722,17387870555175265714,5828311375114539558,2387225759667314466,2473139261622329678,3326930729130373669,12835735997239272484,8246783483190726177,16078425861466301042,15716983729880575137,16073935179990753810,1233459967375322785]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_19 : List (List Nat) := [[w10,w3,w4,w2,w0,w1,w5,w72],[w3,w4,w2,w0,w1,w5,w72],[w41,w10,w3,w4,w2,w0,w1,w5],[w41,w3,w4,w2,w0,w1,w5],[w10,w3,w4,w2,w0,w1,w241,w5],[w10,w42,w3,w4,w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 438 [17375979457705238785,16232099923503540765,16260838065596932401,1635487323219502960,5707268400576733758,17379690943796598013,219330652711156253,17393201244954443777,250847054009666333,5570742858229807025,12761826891094299665,1284918843248690501,5409018088644350219,797157689205525265,153159818156818689,16301656193406569250,2316554593841045270,2716197318869262702,819690325430640974,7718589268157979515,5413522856634294450,12732234746114811058,1084847506394915616,8871511963736416551,3558142939059332978,8246778047562314259,7721054784453767794,1157442826595797777,16073927689724892180,2455202936978163121,12830318222672730785,12817106155132316454,2306558799875719049,8215414105082700654,3639814716189487655,13164628032179593778,8246795578001010726,7022258]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_20 : List (List Nat) := [[w10,w65,w3,w4,w2,w0,w1,w5],[w10,w3,w4,w2,w0,w1,w5,w9],[w21,w10,w3,w4,w2,w0,w1,w5],[w10,w55,w3,w4,w2,w0,w1,w5],[w10,w3,w86,w4,w2,w0,w1,w5],[w10,w84,w3,w4,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 344 [1017850947004669986,3432269659996299296,2157644372929028114,16290105763358122714,10136384091732353297,4152938401407679418,1006641571424766770,16222293734108225401,10439216023707786736,12745875731368185335,2355912681672305446,2317296493026878082,16330767078692614526,11682534392930108000,17373376775390383657,2585419408532898196,1160259074482315521,2458422699159090976,8147030559901737284,12837425113857069607,12826822256470655527,3035462768395324963,8240310815689990657,8072552455393539931,5136152721513466670,14636120960078313330,8391456742129694498,514552168416480881,19272862032726194]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_21 : List (List Nat) := [[w10,w3,w39,w4,w2,w0,w1,w5],[w49,w10,w3,w4,w2,w0,w1,w5],[w10,w3,w4,w2,w0,w1,w146,w5],[w10,w43,w3,w4,w2,w0,w1,w5],[w10,w3,w4,w147,w2,w0,w1,w5],[w10,w3,w4,w2,w0,w1,w5,w85]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 385 [16074150941683618305,1153234547878469297,2309802015031432212,16073380142427124191,2789612901699230385,11802714174908335585,2383143907365794464,13969913854015775351,12366997414386117137,11761591192456504747,17983118868434062138,16073524137145571597,5829636286719875472,8482285194293915879,1040737722122465879,123693347505245809,2819553426590340471,2475610290790670955,16285668135646941733,2387225759567635024,17303545903236130062,1504785095974857757,2315415361237684962,154461451333672434,2306433318411966178,8147611020536389982,8391252545287255566,8485308856152820551,17358962164684386903,13970010425642166541,16093455540532245111,16101013043706755728,2411411829872032193,2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_22 : List (List Nat) := [[w66,w10,w3,w4,w2,w0,w1,w5],[w10,w59,w3,w4,w2,w0,w1,w5],[w10,w3,w4,w2,w0,w1,w5,w6],[w10,w3,w4,w2,w0,w1,w6],[w10,w15,w3,w4,w2,w0,w1,w5],[w10,w15,w3,w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 484 [16326147548737833762,6981268000521470530,16304405325195698690,8263012364898681874,16647275539861324255,8582486437806937874,2157918890023678465,8174726782504077276,2816844398783787553,16231326006198395175,81083532520919301,2167427762616404753,1153205247630024979,12754509437709851297,12834721444881763864,1009336048987237158,6060455353081629441,4546410315592610897,13308138045916119430,1263289499398118152,76808035702472840,626308246105572366,1261492436980276720,11495122768538702980,1157718753766605100,17370487203096956944,16073911249725893405,14564062925571355089,16223855583931007233,11601583394145571905,63553927643405850,10016320039733549553,12993258875150709195,17402242215666259985,17785241688271179037,17501341374384012573,12988858172126726345,85304546654978481,111200762311491592,135461020168716728]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_23 : List (List Nat) := [[w3,w4,w2,w0,w1,w5,w254],[w3,w4,w2,w0,w1,w254],[w3,w366,w4,w2,w0,w1],[w42,w3,w4,w2,w0,w1,w5,w9],[w21,w42,w3,w4,w2,w0,w1,w5],[w242,w3,w4,w2,w0,w1,w5],[w3,w4,w2,w0,w1,w132,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 566 [268870427522840112,3472328858247639971,13524427010913383179,433193315083878507,13527608331941905158,807605222060503178,12685145584681267371,842369990961904555,219000385431089339,1009661749513292291,9231958901915683723,9259489138412924936,5887754693128159360,12684529091014055176,12684828705031061680,9800369468224507068,9259409664354833376,1954013241785255168,16359466406737419096,881495566942667616,3675844453973680899,16402640961008579339,12695859281279520259,216234574012764977,4746545761659858995,14088133974600715837,2483489136593350705,10440200516752534379,2025494062234280732,3522038316557075203,12683063439866737920,3472328299180515380,12919478458810118368,232447611732242484,3665963445842359246,220116743210876419,16073628755946587283,17514552489775676833,16145686431159004445,16145435252329677072,1482829537165385137,16232116848463774785,115708965886695856,112591159184851681,16875521]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_24 : List (List Nat) := [[w65,w3,w4,w2,w0,w1,w9],[w65,w3,w4,w2,w0,w1,w6],[w21,w3,w4,w2,w0,w1,w9],[w3,w86,w4,w2,w0,w1,w5,w9],[w3,w17,w4,w2,w0,w1,w5,w9],[w26,w3,w4,w2,w0,w1,w5,w9],[w3,w39,w4,w2,w0,w1,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 598 [3013435032487375026,16083087704415441554,2160832679408904913,3004623204199314141,2483488917617285902,3004687322085223275,12856412610373298446,2158252209160219430,1166450652659965933,9295741067917791280,16145422325298868481,1225842881869721648,1225053866268487987,1853512795157500128,30984311827155265,2369420492595695794,10439077994858328722,12732697258376428078,16350615258973483648,8217823788879384048,3921068055407800871,16793343442897728099,12856412109125350002,279750543234722598,12842898017091460595,10140904622189621475,16152441747703466656,7473127504588471088,2675307006273170347,3468402852920757797,10307627128781726175,13452439064307240457,12898421537664338122,17294667763335888944,864710889094217245,3413176433307052710,6175942531390426548,2158918228631404736,17356979083770988206,14608192894565300969,11788917923823467432,12250653775058018483,1155764901564702603,16071834832072216090,334492371277181344,13699376815583923706,10424162338024594086,12819784823889583974,7052825161708274665,13116329745566403339,17158144374265738761,476851528794136672,11077020438581625334,700785377086640158,16275846803958228635,990719]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_25 : List (List Nat) := [[w49,w3,w4,w2,w0,w1,w9],[w3,w174,w4,w2,w0,w1,w5,w9],[w3,w174,w4,w2,w0,w1,w5],[w3,w4,w78,w2,w0,w1,w5,w9],[w43,w3,w4,w2,w0,w1,w5,w9],[w3,w4,w2,w0,w1,w9,w85]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 525 [7057668154906587315,12732708636207036683,12911571617103985467,15783932741020595104,9158056283953116720,1009714719695813425,13144424478260882102,1725299819551095600,13455254859648056251,12915122767091381050,3904690274914317227,1035944522500071182,485187022191866720,8867131039924938406,6932741003127699040,17428656135517675743,7257100690682566244,16175638347776026112,136429485840146272,387315485888243246,6980684995773877088,434041012774527072,5428533025298210822,6919327692939461093,4268064384811589728,766703066116145730,3509149271960894395,16086912892665866496,13450766700418823921,1011102157545676954,7685658705054016516,13519992937660441631,12263499330935819451,13090287577685408297,8910946430074561459,2604252297528322444,8318748437325619470,8322000338243497587,2157429769509058867,12882115247569860543,16097610434050026427,8914834752007535857,8120958478903125913,4304239181943248651,16072180469772038923,3509325262635892209,17428832750696078842,50396627282365247]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_26 : List (List Nat) := [[w59,w3,w4,w2,w0,w1,w9],[w3,w4,w175,w2,w0,w1,w5,w9],[w3,w4,w2,w0,w1,w9,w6],[w15,w3,w4,w2,w0,w1,w9],[w3,w4,w2,w0,w367,w1,w5,w9],[w20,w3,w4,w2,w0,w1,w5,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 526 [17325513793520854935,11211598506642313261,3312867057963556615,13230338954088986416,916327357664426425,13387983068989272267,12354986450436585849,12878810252595365723,3313168763192523194,4255403240885247808,10856876940944716347,14066354322224045995,3524834902153083832,13314236626914423563,3606040500182399674,13378834580390456075,3904658673413831345,13492590922103992383,206936898301654259,13476647363809063687,13699380978493884091,206999238826733670,17345063330954211512,12751092129208422388,6534920228842482602,13527330080961901483,18138453155970807035,3509160675367400436,11146459589678129056,3508500970487198475,723298343511038368,11140121634745942751,12745237495624546971,16188756112783772860,765835192019127474,16833220366459255310,401306737984973313,12149475568466374826,54269281006989216,16619982473899598755,13450845539938208256,11582039640636502186,11142762249519147532,4182501150886108330,12370157164138012320,11788914443222235788,2158132185113993395,792103528488346093,17582861815535382442,11646762364319326253,12252951030943854771,254431]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_27 : List (List Nat) := [[w20,w3,w4,w2,w0,w1,w5],[w21,w3,w145,w4,w2,w0,w1,w5],[w3,w145,w4,w2,w0,w1,w5],[w21,w3,w4,w177,w2,w0,w1,w5],[w21,w3,w4,w2,w0,w1,w29,w5],[w3,w4,w2,w0,w1,w29,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 500 [3387003794884845441,4977961589647546292,12798126992781853019,3310439399029674160,6846649298050943745,11284914130616317003,2157660856208834320,4824551554958732029,3886627777436381456,11246598637407378929,2158372185901896092,1268939862789002479,206896890475766172,7096377817464638235,13119317725535756896,2159019038676672356,1008701721766146574,13164628026545170170,16083304673501143078,7473176054795730848,16479204321689738761,16167929319962062337,13114564990682006881,6944656592463749124,6944656204392433152,7362824525120407046,12745750309339816928,16288150213453078309,12833889027571458224,2821327215084146218,2448288703545747239,3441060320094997002,2160214955963523258,16114216127256394782,18188456302896681746,4189028417354756860,2236505816105394955,14970685636874346994,2157529606835388703,1215998396405248075,4901625993864551930,1662636412657271327,2234202202568732145,18176844548211873714,4707487656625586452,1491250117451988500,17345916189067119406,16073377440079126829,36233241942866706]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_28 : List (List Nat) := [[w21,w3,w4,w2,w0,w368,w1,w5],[w21,w55,w3,w4,w2,w0,w1],[w21,w3,w86,w4,w2,w0,w1,w5],[w21,w3,w17,w4,w2,w0,w1,w5],[w21,w26,w3,w4,w2,w0,w1,w5],[w21,w3,w4,w78,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 400 [2065078250895968778,2065476172210437290,7665303218363183644,7721054815783754912,3509335083078363682,12897132278374202,11178658381386926850,7002520258010001634,217029349729836530,1359809077297948530,8228699814291966269,16328682120567763495,135788752721310352,2314885540935269154,16317169744088146030,2441001738815275684,12695386623803842304,6174963795339714048,1359807556845946293,3606995302886858500,17296284496368365618,2789612901699813609,5058853816434790,16095895974813804060,838386042923933730,1899187124547162138,11637633428066340337,12837354650708650506,17415665651194144438,16115684936245713677,6999402417700598192,2512764509620276778,144756074541527586,806750568476460770,148728090658]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_29 : List (List Nat) := [[w21,w43,w3,w4,w2,w0,w1,w5],[w21,w3,w4,w2,w0,w1,w6],[w21,w15,w3,w4,w2,w0,w1],[w369,w3,w4,w2,w0,w1,w5],[w3,w4,w2,w0,w1,w134,w5],[w49,w55,w3,w4,w2,w0,w1],[w55,w3,w4,w2,w0,w1,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 581 [16310668211658033954,4479439102443268016,8422349426019946998,220292523650884146,12324997997116743728,808601789866358069,17947652706050146235,806197159798219053,4554881399633523467,17562686693573897009,3311043696458870823,17324146757989695554,3510099761990861357,12374690181377100643,771024534880584319,11581476703049595579,12447017675154334431,13410476853772812491,13401035304640088505,11071575077694399738,12734660885152926218,11546837050205129472,11586368419801116682,765623619477420298,1010281894167759646,71499801808276997,12673162659400573131,10685081477959732048,1288057801836007835,2094982697934946571,1288048245273003072,1268767194856087568,1172538239521723540,1851343454690350228,1157442701146263568,3459047638081572865,14628551462299566848,13514969345699843,217020506384304899,4123379920312206083,11212239244887700379,75999390524637673,1733905321351708942,1009088895331179280,3535379693937398531,1154118012465254659,1257117767154339329,1459470380427874528,4955571969131545]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_30 : List (List Nat) := [[w3,w4,w178,w2,w0,w1,w5],[w111,w3,w4,w2,w0,w1,w5],[w3,w4,w2,w0,w1,w370,w5],[w3,w4,w2,w0,w1,w5,w371],[w3,w86,w4,w2,w0,w1,w6],[w15,w3,w86,w4,w2,w0,w1],[w3,w140,w4,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 640 [12745885272814854914,8876633499367583271,16150043649796190723,12860914002396578610,2860632916230306594,3509002506304234207,2531063842983783200,2512779903083105056,13236114500524830777,8873539493223758631,8863694466113546162,827257157642298079,2860348883792299954,17438647070807456526,2789612901688823325,2821267332233111008,482565924028360487,2165425337020853744,1009105568665392197,306274053461317553,16145424318179705104,1226197431001131536,1014507302865142853,1159590571179774283,72340173090783278,12914980897881993217,3472331435279003707,12949726223196992379,459423264639314875,4304239663230878467,12911885738297736059,4252444453987660727,12734830317873609659,3473314056905405195,16154476747499483195,6044044202496634354,16166480364660538398,18304037351501914240,265747425456665858,12698747629740470331,16622442083531523,3315701708143338207,4290233482824340795,268029064936404192,16157523497126518587,2162765775956017234,12698747650463963963,8575824589352876803,16103903834882405749,8896776432466213809,1006373601780545283,6570881269259088731,824355574520098295,3666065369633091587,528901878136396547,229689838214514487,619534540592]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_31 : List (List Nat) := [[w71,w3,w4,w2,w0,w1,w5],[w3,w4,w2,w0,w1,w372,w5],[w84,w3,w17,w2,w0,w1,w5],[w84,w3,w4,w2,w0,w1,w6],[w3,w4,w167,w2,w0,w1,w5],[w108,w3,w4,w2,w0,w1,w5],[w3,w4,w2,w0,w1,w5,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 748 [12826387149266886658,12847403809968039205,229109292994715428,3310345518065911218,178739429236584979,10355215851519627808,2842337141125668653,12745225625668073138,2821268832309616133,482565924028360487,6072292696585874928,76749270033281247,4619181390722085134,1347667077636362244,6057723380093804560,4684958920773735700,3319176776584805908,72340172839063808,3102421742445936644,4921031417036803588,4984922816865633280,288316753314728788,16162012031413911616,16452868021136973891,3310146705374069765,356397829398463555,9224586176331197936,289360694423187460,16092563432439809028,306450443444075440,626005905960207424,19190894275256126,4901574820312583669,10029624057336448000,1960527852021678987,2175300398967206792,10016985466994286336,16162016843057367931,9634059779049194290,220257470009723704,5429119050681725699,37348224662851717,10016568693083013171,12849423238174323323,10340308882517862437,13056743471539323535,1954565034336062240,10340308785710608610,8583903641321111599,9287128721870514978,12856412109125350002,1960808014214621990,3473298974054038195,3509160836246582027,7665245019647424000,13836899738872459270,13527608331847348278,807605222060503178,12685145584681267371,842370265839811499,219000385431089339,855432982301187]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_32 : List (List Nat) := [[w3,w4,w2,w0,w1,w179],[w373,w3,w4,w2,w0,w1],[w3,w17,w39,w2,w0,w1,w5],[w3,w17,w4,w2,w0,w5,w6],[w3,w17,w4,w2,w0,w6],[w255,w3,w4,w2,w0,w1,w5],[w66,w26,w3,w4,w2,w0,w1,w5],[w26,w3,w4,w2,w0,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 638 [13022188374881515696,5787126280038678660,16168817608358560944,23934532935858352,16144079754837885109,1947013030248710272,14629952222382261424,597654396021616843,2163047557297930376,9561147852299393051,4922842508844602080,1153231502540084405,486635119358909936,16145932502723461136,5408277880626221074,1246177687140106257,16068999688103203924,1948007383209875506,7701682441222101845,15998619819100349151,6919981067573003782,469269295101511168,13668431880072988166,16148612351997883777,459614030371096160,65497972100042246,17956659863561655579,577873662191903533,3310298904837093384,879010104899798339,1968219389649718030,3466983222310635520,95703055456940767,1153285512022262100,221040544589426912,1181139376134099729,1492100158041690209,1227478580969162049,5332614576313991456,4689444692214565450,12845555048425730574,6577019093619358501,91465271151248404,112593157169946113,6958062592788005121,17372652368592506630,1309974363041563008,1181140333555027969,6989874698121511265,108354747072253696,90375466131518548,3165416124801]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_33 : List (List Nat) := [[w26,w3,w4,w2,w0,w6],[w3,w4,w144,w2,w0,w1,w5],[w53,w3,w4,w2,w0,w1,w5],[w3,w4,w2,w0,w1,w162,w5],[w3,w39,w4,w2,w0,w1,w6],[w3,w138,w4,w2,w0,w1,w5],[w133,w3,w4,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 713 [577873661261449392,15027257451095298187,17330124629379315038,9245978001338729517,1120004335206336688,4818658641114923256,217126118959841283,698985078473315216,3485801711778078195,434041037056770939,12902341635290129926,3461494662583925173,3473756214275208095,6103955913565211440,43711085617894665,11544202847649843,2676741294447375874,11179256210932259621,2157932504420638466,12829574591571689707,11181910119382845792,16095900414983647458,7740318279609101537,2190191292694322946,2821266740716906930,3311841939349221995,1852461933832767124,16074366389842938289,4899941657410014897,27127224130212102,5770806638411841900,5859469267746165147,1851343454959059204,1801458546957626896,3311835675759214608,4973768398374565476,8002897708670098260,1531247238196887580,4521198709905424,16168222160007991321,1157531069961154032,4689465546597314566,14641730360436670740,237336934437818115,273378932807179763,6006617743850961712,3523137668281840398,262385241815187659,12704742526036718339,788322363063159556,14355588895954101,4818622916558106443,8874258411931086907,3220736898618929667,16082391381601202763,13599941795987008578,16285899169211841325,14640272141064483382,3315330383582014643,13897842513221197875,2788408935200532257,14628769308445422187]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_34 : List (List Nat) := [[w3,w4,w2,w0,w1,w110,w5],[w49,w3,w4,w2,w0,w1,w6],[w49,w15,w3,w4,w2,w0,w1],[w3,w4,w2,w374,w0,w1,w5],[w243,w3,w4,w2,w0,w1,w5],[w3,w4,w2,w0,w1,w5,w256],[w3,w4,w2,w0,w1,w256],[w375,w3,w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 760 [16073712167895192032,1216002814314022080,1886759728739824075,2162027850658497536,1005711881195618561,5859469267746165068,2067516237072843012,2180550360978959888,252202682940395536,492068781052669427,10065604175785013296,16069019627482495747,3472278624132939330,13897891516961196032,229878072734890806,747604941509929824,13168770845225529446,3723258266543373243,773268642424664235,16198041226455941280,777716069331959968,3310322337867410608,11574427007162780404,11537829849928343712,12250324916660502026,12745850101883251200,226308633854607397,2326025653851406898,2608499270013530747,2886288551202411099,2644258566997025828,12829418470888718376,4936196031112290368,2308009576928247848,12847406504375112283,810683427211716644,1019416613857804466,17437977350349423195,2789612901693021981,8250843566390379584,2788408933242532466,4916583000210687083,806218292698756019,12695845309971972275,5063179284441162819,12709228793676443696,812125875335836803,12989419542216442884,12973656943499096139,4629771061644954436,411429418171383872,792783076191851867,6775015119421505547,815157375946938459,36275135052810240,9259500911679047944,6150523720651245568,14629104464422889563,5802144129980697776,557061]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_35 : List (List Nat) := [[w376,w3,w4,w2,w0,w1,w5],[w377,w3,w4,w2,w0,w1,w5],[w3,w378,w4,w2,w0,w1,w5],[w3,w4,w2,w0,w1,w146,w6],[w3,w379,w4,w2,w0,w1,w5],[w245,w3,w4,w2,w0,w1,w5],[w3,w73,w4,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 606 [12827794524150441298,12847399411921200421,6566725101838982948,2329169196096356869,5919180933123742475,2964805761222566482,8876122536906225449,8246779834263087029,13072584891116728946,8894667912289931697,3870570476525877171,260098234250475291,806345556935520695,3978777943176853255,6302003963771689783,12805901096631097269,6284521996316777329,1959544508581747483,555033998111334427,364234933497278949,360567279175367438,18303162472403598174,1227250162532898053,4786952869059408,1216061050111198532,1276078906193301525,1170940319702009153,5859494367487660097,1517740911535985073,16308152392429469963,158244140750135888,12826905202221339219,239344999639754018,6134559239176344322,5931489384182525522,5958880586114413138,6135398190245303123,5929874175830597664,815187082624377522,16307783093904868690,1005023025639531858,2730631315184906996,12858465721965929003,1009902989834611494,5766208803578425435,16163665747839437598,16163454110825055408,6764489163890810960,21441406283]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_36 : List (List Nat) := [[w3,w73,w2,w0,w1,w5],[w3,w4,w2,w0,w1,w5,w380],[w43,w3,w4,w2,w0,w1,w5,w6],[w43,w3,w4,w2,w0,w1,w6],[w43,w15,w3,w4,w2,w0,w1],[w3,w257,w4,w2,w0,w1,w5],[w257,w4,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 636 [5416523399000602032,17294598684405672779,12704742523212373789,13063626084512189188,194974222441796866,17294195162045658288,1419553328654722349,16075901283666563121,4878615414436082514,1239358584829066084,4990290425149404464,1172419218730456081,1518470822904938000,94858514908924693,1780629743089004881,797507739760988161,76755966422491153,1160416944127613601,1459469873690247445,16222284583037702162,96012745437274515,4707069773208924389,1536098124669497600,6072265513752007952,6070853465944391960,12687009607974932752,4635418995503209304,12776995359135121680,5770608319624056849,298695460452928270,10472299674253466384,3319632403726664081,1241651286504722521,1241651286504443963,311893082847121467,8876718041418716241,8194114078658017207,8086345280514455608,4014813040795547952,5420211581845199728,3490351800072549559,12716763981473167115,608469192306535943,14355808048842583,13065418038370108291,5787136035393642113,5887754706012014512,9225764581488481544,2148011528]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_37 : List (List Nat) := [[w258,w3,w4,w2,w0,w1,w5],[w258,w4,w2,w0,w1,w5],[w3,w4,w381,w2,w1,w5],[w3,w4,w2,w0,w1,w382],[w3,w4,w2,w383,w0,w1],[w3,w4,w2,w249,w0,w1,w5],[w141,w3,w4,w2,w0,w1,w5],[w384,w3,w4,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 648 [12826387149266886658,5414648924950832421,2357918081118372482,2308009577465118731,2893606885776314907,660217287636713512,9393948533123610400,2788416955167703266,12718174145585001067,9800369468224505783,554078015655549184,5766103430537419614,36275671748050971,1969510229863004936,5799237397825718400,16717845969163903056,13042571327151015936,1947727332551167489,795730343308565333,1972022141394420992,3184208499776344,576602452049723528,9266439586562734971,554752339664732190,5887754681229435003,36169569001297160,2715919456363815048,158244097413526016,4013554075461354275,2320248819363773216,12745797333874266715,3146646917559266082,17510605737779995314,2356229243382133420,17510033972144505611,8920225686648743213,2716324037585274802,3310183875277533739,2307182073318924149,201290527346309808,3102455342732027314,8583863823264554226,2354163444328655650,2821266740610130475,16116983054847095403,773686796101531986,12730368486523407536,12342959939436718938,12324857578974261472,2182938202341247664,5812927820849656544,5426849348063349504,16154036975821305259,188062391515826]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_38 : List (List Nat) := [[w3,w4,w2,w0,w1,w385,w5],[w3,w4,w147,w2,w0,w1,w6],[w63,w3,w4,w2,w0,w1,w5],[w142,w3,w4,w2,w0,w1,w5],[w3,w246,w4,w2,w0,w1,w5],[w3,w4,w2,w34,w1,w5],[w3,w4,w2,w0,w1,w85,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 722 [193956830576488928,342800352893001745,16145686431185742608,13452548959408881936,12758771085489167130,1464813648841081925,3104300661036200208,10376592677612478721,12322198229503443201,1946000538713084639,1153221237784910660,306245920086491393,4611987147460575504,72509562440126640,5278519693114671361,5908843727204467729,5934372357580468261,12847410469381976578,3049745295668731684,12734542780088828383,5931842292977699618,3618573989768541154,3509077194988777951,4259932918851467049,8255347414285826867,2788408933242532466,6310585093617564523,6294748563595030581,12919558223374432007,4346782263531331444,8102172591347760079,17542491929941865331,8120961598714509341,4276083955669906187,15856597816172589541,8319194402655925175,4265818502843129659,6934298451851998011,6141509526298801787,7183769425903565627,6934136464580866527,6934271704509580213,434041027001596795,6945595162898400774,5421032543615321600,13142541905108995643,7184286369860748211,13065705010909690720,445292669588286962,11249420680922489567,3339859744153078677,17489647218579715451,817732216692061495,13354126030641427861,3310344923127691248,1005222266768299334,13055358300558439213,3750165697594086484,485187020457861855,5000508811814261829,4993282717471017828,12988386085239521326,6072591678601821115,13525448000743717716,7362810707019321410,291419322802506580]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_39 : List (List Nat) := [[w176,w3,w4,w2,w0,w1,w5],[w66,w3,w4,w2,w0,w1,w6],[w3,w143,w4,w2,w0,w1,w5],[w58,w3,w4,w2,w0,w1,w5],[w3,w247,w4,w2,w0,w1,w5],[w3,w4,w2,w0,w1,w163,w5],[w59,w3,w4,w2,w0,w1,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 703 [96190711763574257,17367007524695331157,5860613668710980877,4252893388536369536,11601571960961317700,4268080094501663199,16085479772893756177,4977956780438000080,5843720833745609044,10667678507043315467,289368616577089715,810728475165199152,4995622287727872283,3765488001375843339,4626396608911356732,3311343852001669220,4733758980215236339,4613168520927417531,507529394970672052,11202518631163834480,2159396985125843827,13221214389596615628,11202061233909624887,8993460280139412659,3510286737227604703,3687893599422609152,8318277638193388432,7124465925772392880,8874263557836017720,3004564116504687104,17970170665447502411,17942904673353770541,156228510666129453,16328682610922357371,17498769322495912368,10385303899935398941,12852713046944151328,7721183135264214569,13127412400408700594,16518648937801713920,7926619976990057649,554189573287382533,16149438454156296446,1227707097408622735,1156230893355864288,1225053865873780218,1160911514643796192,6057793748838756832,73272902346347796,1160153314977781060,76578854587668913,4504705581515152,16148609598785872607,12754617462331334672,4923525177239670809,15488160666680891829,76807557288824321,1244472450704478494,1157754124839751748,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_40 : List (List Nat) := [[w3,w4,w2,w0,w1,w386,w5],[w387,w3,w4,w2,w0,w1,w5],[w52,w3,w4,w2,w0,w1,w5],[w30,w3,w4,w2,w0,w1,w5],[w3,w11,w4,w2,w0,w1,w5],[w3,w11,w2,w0,w1,w5,w6],[w3,w11,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 711 [9807491101080406832,3472278626857157507,12253363072177340430,229819692862877920,6564852566366836763,9271223002028421971,3503856605462743864,806206608239009848,12861096370339066035,2892914402294177799,2353175473634456139,12827038029700008864,3027123609880170017,13164628031339889152,9287128363737718822,12856412109125350002,147214207378156326,2716236076502155779,144962516169149216,2531026299854717443,8083384237883092515,174350806355554336,3044167447736234798,7721054784461416231,16154605583633417906,241787232630923312,1009666151753462960,17510855182253032195,3580150407542731639,4768734774719209520,1945519648547921968,16083164599814058415,3472292712519054690,1036636525151871456,16479204302027011614,16167929809856769537,13114564990682006881,7494095747002949636,5431347060574117984,6944657142205167104,136598207987058176,16168028242821801518,221076828610049584,1166450664661848849,437137527962382603,27039396915446032,1446014763282492635,4661596166944408896,1157443456815083024,17294105143860572491,517334377349379629,7807259739716416223,1063377127055575883,8227496026730000560,3311236763853279312,7806063531422056547,157426975543133520,8277335104221656240,2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_41 : List (List Nat) := [[w62,w3,w2,w0,w1,w5,w6],[w15,w3,w4,w2,w0,w1,w6],[w15,w3,w4,w2,w0,w6],[w52,w3,w4,w2,w0,w1,w6],[w3,w4,w2,w0,w1,w6,w14],[w41,w3,w4,w2,w0,w1,w6],[w30,w3,w4,w2,w0,w1,w6],[w3,w11,w4,w2,w0,w1,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 760 [1159115148167086902,17780217930273980672,1373882734265713699,12757308168081705776,4985274871766511664,1170954268585235473,12757308159484277115,4521952208228368,4504936132903169,6281940943531536385,12970740765310389761,4907549238928871441,14551574534315644955,4903872777040105952,3311236510654664960,4690529296224157991,1951483881825308744,9331741008867688708,7434863407147290625,14684840358244814992,49733777959362192,3310368981483457712,10991520012219506934,12695659491430697737,3460225628154900480,216353046194749467,17553609692075459342,217126118617248711,17150555136483865358,17739924827583479859,230493525832065805,3769336099518821182,16083217423868726669,7224020299882235762,4818589450138312976,1833773238898783840,1905830830770184369,1790419105404551435,16087151525563239745,3320631430569741170,797332353479020941,837720043989168513,6922035973234295519,3310158236040792843,1202772559007887815,10461282154346253080,5707802401727714015,8138868128467596358,969082270059278608,1270910030292476992,1084066859719934687,1459470229608427767,219272356478509377,3580365345943061262,1009666151753463808,15264937145614405123,217070946483285823,16658234547700706803,15109324961125294131,6774530041220829151,16096008964187159859,16501342316533776770,3311885182750865089,387315485888218759,2163558372377364576,6919041978757832809,7796539156300431499,6944557248851866080,460176532854639360,31483454]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_42 : List (List Nat) := [[w3,w11,w2,w0,w1,w6],[w255,w3,w4,w2,w0,w1,w6],[w62,w3,w2,w0,w1,w6],[w3,w4,w388,w2,w0,w1,w6],[w3,w4,w2,w0,w1,w6,w164],[w248,w3,w4,w2,w0,w1,w6],[w96,w3,w4,w2,w0,w1,w6],[w3,w389,w4,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 727 [5795855106073701872,7792056590807539189,3310339243684916464,17316429521077930903,3310159138746974242,2519038780037070920,2517512969094760133,2823176427186160175,3464819383428145887,95703055456436959,105885104378806612,4923387729458507248,12768568073404616179,1225085821674062608,1932289774933050976,16171885376323011905,626153217642399920,17782657239728455819,12633431002710769430,792786963620915958,17775543855548133387,795730358493851474,10016017713153673984,17620384069122749151,16085761948385318957,4612882547512048176,4963041685069368836,9511614524818726404,18085043209749504,4629775442527918875,4630826608905699412,3537224788566487264,4571961973466673424,829470700469912287,1542009073158915652,95077166861388641,1244472437993157974,810102592411600196,9430351523381042961,6129598209012864285,3311002336055681759,819689779132150248,661448651950885771,12771100997876125700,3765488001330811312,4900779730535649596,7152524422778589446,14128103309006934198,13177819778846560579,16068915569520296113,310819706193855122,289360919688905856,15057679063424304132,8277405027136044303,4746869109118001227,289432439915237380,1098882982090915908,12937488093988257869,36892498218729905,12754212505886196497,12777927495116110007,1733912333690542101,4899934747159957528,1382896117284868357,16232121021409335323,528776]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_43 : List (List Nat) := [[w390,w3,w4,w2,w0,w1,w5],[w3,w33,w4,w2,w0,w1,w5],[w37,w3,w4,w2,w0,w1,w5],[w3,w112,w4,w2,w0,w1,w5],[w15,w3,w33,w4,w2,w0,w1],[w15,w37,w3,w4,w2,w0,w1],[w15,w3,w112,w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 606 [6566309496416641026,2644258567023120978,12829365693525266472,2427688805334196240,2356262429436415528,1225660156482101515,2821267732838822672,1635487428635207463,10634066555932512641,7634456460331170227,3677526839593652703,8920358936787690207,11212655982963702019,17344207256538428595,3509289903560912941,914453926033892063,17594986746117664971,257550260852333456,3461494846015642377,13596402470412907231,6567696475420130087,16069577002323749298,3312681200118646034,201298627479604160,16140041912360481506,3312681254186329745,2789612901689262784,8246779834271475168,30160370251772530,14631263767955337951,4468103758031401952,1010229107898516191,5766860413848313931,16149438453350970848,17942503507457077295,1011344620184488237,10419369729545573087,14684864014427590811,16111942059574369936,1010444448416266897,1987659263660531403,16069014562790706843,16202253344624014994,10511624785648880816,10420092589721119131,20598220774780409,3312688935318662665,6420884031687286871,13382617270710286681,11037754924374814729,11177530530139606607,2160762311300476990,12739289921132552045,11025350217156315916,16166002850006801152,14631263767270125679,9079795274016928736,914477887074405893,16544909881025365374,24065]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8 : List (List Nat) := (((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ (stop_d_8_3 ++ stop_d_8_4))) ++ ((stop_d_8_5 ++ (stop_d_8_6 ++ stop_d_8_7)) ++ (stop_d_8_8 ++ (stop_d_8_9 ++ stop_d_8_10)))) ++ (((stop_d_8_11 ++ stop_d_8_12) ++ (stop_d_8_13 ++ (stop_d_8_14 ++ stop_d_8_15))) ++ ((stop_d_8_16 ++ (stop_d_8_17 ++ stop_d_8_18)) ++ (stop_d_8_19 ++ (stop_d_8_20 ++ stop_d_8_21))))) ++ ((((stop_d_8_22 ++ stop_d_8_23) ++ (stop_d_8_24 ++ (stop_d_8_25 ++ stop_d_8_26))) ++ ((stop_d_8_27 ++ (stop_d_8_28 ++ stop_d_8_29)) ++ (stop_d_8_30 ++ (stop_d_8_31 ++ stop_d_8_32)))) ++ (((stop_d_8_33 ++ stop_d_8_34) ++ (stop_d_8_35 ++ (stop_d_8_36 ++ stop_d_8_37))) ++ ((stop_d_8_38 ++ (stop_d_8_39 ++ stop_d_8_40)) ++ (stop_d_8_41 ++ (stop_d_8_42 ++ stop_d_8_43))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 (LevelN_append stop_l_8_3 stop_l_8_4))) (LevelN_append (LevelN_append stop_l_8_5 (LevelN_append stop_l_8_6 stop_l_8_7)) (LevelN_append stop_l_8_8 (LevelN_append stop_l_8_9 stop_l_8_10)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_11 stop_l_8_12) (LevelN_append stop_l_8_13 (LevelN_append stop_l_8_14 stop_l_8_15))) (LevelN_append (LevelN_append stop_l_8_16 (LevelN_append stop_l_8_17 stop_l_8_18)) (LevelN_append stop_l_8_19 (LevelN_append stop_l_8_20 stop_l_8_21))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_22 stop_l_8_23) (LevelN_append stop_l_8_24 (LevelN_append stop_l_8_25 stop_l_8_26))) (LevelN_append (LevelN_append stop_l_8_27 (LevelN_append stop_l_8_28 stop_l_8_29)) (LevelN_append stop_l_8_30 (LevelN_append stop_l_8_31 stop_l_8_32)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_33 stop_l_8_34) (LevelN_append stop_l_8_35 (LevelN_append stop_l_8_36 stop_l_8_37))) (LevelN_append (LevelN_append stop_l_8_38 (LevelN_append stop_l_8_39 stop_l_8_40)) (LevelN_append stop_l_8_41 (LevelN_append stop_l_8_42 stop_l_8_43))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 295 = stop_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_9_0 : List (List Nat) := [[w36,w3,w4,w2,w0,w1,w5],[w45,w3,w4,w2,w0,w1,w5],[w13,w3,w4,w2,w0,w1,w5],[w3,w4,w2,w67,w0,w1,w5],[w64,w3,w4,w2,w0,w1,w5],[w22,w3,w4,w2,w0,w1,w5],[w82,w3,w4,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 295) (nx := stop_x_8) (decHints stop_P 679 [10418280651060940507,4560880355208266421,3389249049997412363,66918260750159622,13023072639295491853,2373403736538133492,17314938347664181039,12969028950255788145,12751098285230347445,16191554122267183872,937010114454389488,14118832493215002844,9363125204415940683,10588123186350534896,11672694445533352080,882506840770756437,50377625625231167,18176349995321197829,17654204050382828995,14120104298361323714,10570709595508240608,5718211825399180123,6594029297880708530,13095094544577508024,16354082136327422386,13092262311933913947,13092213414370714101,1100283621604963042,12818855761958375860,6590443773332993458,6569392152834667961,3124120844626504491,2173861117357140827,13084638188112731931,16337180091193448375,18383512599534482674,6438268208043431333,8887769088325563867,2186870034443450773,9584499276291159339,6986654797909494059,13038683522990446981,13372599037916162965,10787798506414887138,9630681693493049689,1050762123414980085,4551895861031319477,8133266918540702385,8876121978354667354,1005067656940640181,5959717091242325415,5960843503554392757,3124252062827016441,13094074471149198171,12878143751368061618,9345732001696286130,10570711104637053787,2173932279774427407,17919580963325784383,13363576815923191706,17704131389327323621,3124190920681544454,1971199340284959531,1957705858714119003,1988321788775046699,580313991835300857,65305173166489739,2160513412701356264,13308227187573293122,16764635216614857480,361695512501356544,5802073760166971400,16179182245445849093,524416]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_9_1 : List (List Nat) := [[w3,w4,w2,w0,w1,w7,w5],[w10,w3,w4,w2,w0,w1,w5],[w42,w3,w4,w2,w0,w1,w5],[w65,w3,w4,w2,w0,w1,w5],[w3,w4,w2,w0,w1,w5,w9],[w21,w3,w4,w2,w0,w1,w5],[w55,w3,w4,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 295) (nx := stop_x_8) (decHints stop_P 719 [16284206960351951375,5570261087185600287,4555101473440877960,5115719568928484996,10054371428909236143,17347740968107595512,5754345901090004744,2953731059902787832,15337154580713869195,3157900716198489988,17963718441686767247,2199374639480823670,15586263750993792333,4577619042005905284,17910700886279139206,16760831920039358323,16130640265418217712,17977229224962486353,16734599046699547019,11237840338166207441,10745017316500905465,10055238318148156559,12676970993764593743,9817070418089866745,10369811752782394223,13802154004273503743,17909561762496370874,15601546461957819267,13814502530727510995,15581643888515227134,4391800743071119491,9262505913506352520,65303191074734229,512846728416755848,628445761351811200,15632530876466418971,577873625449025288,1970354721502791688,38280714139291781,651572342975160456,689807512432578779,579197988808698777,13596535534821667295,16788433157122812172,14631263422186377104,137812331635346608,11024982977835237529,17590814923355189472,15408590695387770689,18266520880120707509,10709291176970997752,11212658235211018030,2285328270250275871,17977508454422667156,17347215675996759837,15680291273400655762,16072108525954276853,804927147344966273,11075998233650180281,9274554137185028957,13078980033758584075,8354380134810492816,15040195227641837579,13051151278903216634,12734915169268641981,15038289371731114386,16105077716567165370,17878723787039243649,2256856671089979576,12514787554851009269,16134975176477350811,8040226106926301009,11212746264860807069,10745567773470225695,18075649668827122443,13463804705456847209,16072107967920061145,650164947406337681,689807795900420315,579197988808698777,13596535534821937631,717320294665152780,914453967477532928,12186160088952385739,65584326735666064,1011534106105453321,2416677343]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_9_2 : List (List Nat) := [[w3,w86,w4,w2,w0,w1,w5],[w84,w3,w4,w2,w0,w1,w5],[w3,w17,w4,w2,w0,w1,w5],[w26,w3,w4,w2,w0,w1,w5],[w3,w39,w4,w2,w0,w1,w5],[w49,w3,w4,w2,w0,w1,w5],[w3,w4,w78,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 295) (nx := stop_x_8) (decHints stop_P 738 [837524159435616944,3124184615971434539,17294279944199424843,194417375553900486,16071098258361449259,10511123012393832081,13054530958681713423,13054628404277574402,5404419952089246548,729003560293564459,3034851898862722816,10748732230250486672,698303457614149897,651060455957192456,17705151726551238921,4542356172267297549,13084411573961796597,16071010265008374461,1005905671109871009,411235306203035035,1011422057294853296,8799462478007673311,15842381391968476664,597654396021616779,41648190629893880,5440396006977439928,2159484853933094920,11664208720218415002,5440442503583544587,2157365511131792560,600304219101126858,5404465444322345045,1054369915680067080,10029780852291733512,195221129206988939,13668578025464444031,12722943953818290445,13006121899671883197,12721516627733509300,361696362904018696,16180783490990911563,5784861950269671409,37348213956497413,17415947022347042635,2159916423121480477,917802557858773307,2950028503621014873,10416997951003953215,5444899610899427548,410354266682996744,5405639311747516425,710176488297209328,23935632449181961,1011422057298854037,16125983923938701791,689302517077444529,9561246474148287787,698584642678115200,13596609008811090399,13020011074938679052,17343375081194128884,12704743236094135164,18003998987373267716,382812519415176965,13019906932008291152,13483196788141657600,17927455694815344048,137460210800319261,576577233995366536,12707756292723749083,1044851057198718469,12817221578467575936,13080055039493933071,411243772906264661,36037653384136832]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_9_3 : List (List Nat) := [[w3,w4,w2,w0,w1,w146,w5],[w43,w3,w4,w2,w0,w1,w5],[w391,w3,w4,w2,w0,w1,w5],[w3,w4,w147,w2,w0,w1,w5],[w3,w4,w2,w0,w1,w5,w85],[w66,w3,w4,w2,w0,w1,w5],[w59,w3,w4,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 295) (nx := stop_x_8) (decHints stop_P 708 [13897857027433543605,6683173576575416455,2157709489762066203,3339337189381237036,6320198828881592799,13084394356106795899,5887642360268109186,6323299184612486021,5959024859286714712,1987655036813712889,13093584656559094105,14822108521373491026,13970021037194423133,3123346969097635928,6601184092649919157,6581266854150772011,17968728477069445163,16526897484411162508,3122601114472240562,6150603965593728389,18068968749767243144,17359138790518930461,14551385546113932317,6390749549459198431,15122839611725742232,9236071368246724609,6132503803122547072,360456197750515739,1970354927644474117,7688346692583557,576602454146679016,13029440573457615819,12876554063673368050,11025013061638546101,3100396149428726528,13105698171014286512,12878052115964146357,12718212660280100866,12694287645240155026,3099239300482139569,16072787086612279984,6137095363759179985,2158693111913742123,803925453224984356,2159921966119514345,6319365545069307309,13669996714308531579,3110613336617990130,4031484286683230393,4033302405157948309,12436738292178558457,6437994167520850101,12732435568715226968,12875994929709159090,12876554092308794261,9273671086246113968,17954456991119227163,12876554104458664880,13358203800560722613,13092722666929589137,13356281343201359282,12877395190158307504,12732438871391974834,804766830636536034,10430286017907600139,16275895807408838921,690715337302935809,16275736416200196793,556106778455574787,17337498656779752747,5805309036434800475,6463428390971486288,12878415525399532843,12723428366421766290,9896915234818]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_9_4 : List (List Nat) := [[w3,w4,w2,w0,w392,w1,w5],[w3,w4,w2,w0,w1,w5,w6],[w3,w4,w2,w0,w1,w6],[w393,w3,w4,w2,w0,w1,w5],[w15,w3,w4,w2,w0,w1,w5],[w15,w3,w4,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 295) (nx := stop_x_8) (decHints stop_P 550 [137389840974789808,578397952303816584,12739281489990582408,1972022520254760972,577223355967806296,9259451961193070677,98964879100641288,10979504005880774808,9723496483403210233,13078980032170295503,2157427759749078512,2157445157702536062,2157377088132255886,7718589226452713690,2157377099560585392,986497354366574494,14829476024593392095,775146423885270220,17347252095602728432,10426589936872389917,9276500475225582347,14702986956652989451,16275903083723718784,5731828345390274830,10144780308428312817,18311064463232437448,17506018551305138655,10144558967008463389,2159679150223231160,17921214758352975915,10145702802698755869,13555259566971473096,11465593944075607544,11496784727781339615,17428798680447522303,9285023908444997643,1044882770663835824,10019608430500646528,612523091764031627,9259541916301701296,599459794073455360,12731685492437090389,17428817349036769280,10437946521153411341,3141552740707016176,9803431532482824336,700461139268254896,3428822170794258735,914453979722352899,13371393030927092014,649337485071587465,17329992771889070216,207052886912137721,2318783760994328464,14907442506302522089,11067020350533124348,18036777279947141951,9322323243364644924,9322193910917466296,209641811784851352]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ stop_d_9_1) ++ (stop_d_9_2 ++ (stop_d_9_3 ++ stop_d_9_4)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) (LevelN_append stop_l_9_2 (LevelN_append stop_l_9_3 stop_l_9_4)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 34 = stop_d_9.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_10 : List (List Nat) := [[w3,w4,w2,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 34) (nx := stop_x_9) (decHints stop_P 52 [69295472348290061,7059972481065074959,17883707220742566415,14613559351061765312,15894045075208679677,18392670039960308255,6851378214933769988,3410908403985672900,203371774]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 5995232283084413610
def wit : Circuit := ⟨[⟨.and, [0,3]⟩, ⟨.and, [2,3]⟩, ⟨.and, [5,6]⟩, ⟨.or, [4,8]⟩, ⟨.or, [0,5]⟩, ⟨.and, [1,9]⟩, ⟨.or, [7,11]⟩, ⟨.not, [12]⟩, ⟨.or, [9,10]⟩, ⟨.and, [13,14]⟩, ⟨.not, [6]⟩, ⟨.and, [7,16]⟩, ⟨.or, [15,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 16) (p1 := 18) (p2 := 30) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127453__k13

theorem PEqualNP.Outside.V_meta_127453__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5995232283084413610 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5995232283084413610 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127453__k13.upper, PEqualNP.Outside.V_meta_127453__k13.lower⟩
