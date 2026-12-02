import PEqualNP.Defs
/- SPDX-License-Identifier: Apache-2.0
   Checker and bridge adapted from open-goat/pequalnp-proofs pull request #141322
   (V_meta_126997__k12.lean) by MiguelTorresPerez. Namespace and row payload changed. -/
namespace PEqualNP.Outside.V_meta_127302__k13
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
def w1 : Nat := 18374966859414961920
def w2 : Nat := 18446462603027742720
def w3 : Nat := 12297829382473034410
def w4 : Nat := 17361641481138401520
def w5 : Nat := 18446744069414584320
def w6 : Nat := 868082074056920076
def w7 : Nat := 18422818335611355050
def w8 : Nat := 18446744073692839680
def w9 : Nat := 18446744072277895850
def w10 : Nat := 18446744073703980970
def w11 : Nat := 18446650248717314730
def w12 : Nat := 6124988953138320640
def w13 : Nat := 18446650250148948650
def w14 : Nat := 18446462598732840960
def w15 : Nat := 18432388630850633676
def w16 : Nat := 4289396650
def w17 : Nat := 71777214289019050
def w18 : Nat := 13889313184910721216
def w19 : Nat := 4294901760
def w20 : Nat := 18446742978492890880
def w21 : Nat := 71776119077928960
def w22 : Nat := 6144129543616877892
def w23 : Nat := 17216961135462248174
def w24 : Nat := 18446744072850558156
def w25 : Nat := 4278255360
def w26 : Nat := 18446687779573189836
def w27 : Nat := 6148914691230946560
def w28 : Nat := 225176545447116
def w29 : Nat := 18446743708631760810
def w30 : Nat := 71776849222369450
def w31 : Nat := 18441958926089912302
def w32 : Nat := 281251638476748
def w33 : Nat := 1084258154755919628
def w34 : Nat := 71776849216798890
def w35 : Nat := 1085102592520621068
def w36 : Nat := 18374967735588290508
def w37 : Nat := 57421771435671756
def w38 : Nat := 12321755120565660330
def w39 : Nat := 18374873399500515840
def w40 : Nat := 3435973836
def w41 : Nat := 18432107379212156928
def w42 : Nat := 4919131752989213764
def w43 : Nat := 1426085120
def w44 : Nat := 18374966857988876800
def w45 : Nat := 18429010879589711808
def w46 : Nat := 18446462598738411520
def w47 : Nat := 18446462602168762368
def w48 : Nat := 3472328296227680304
def w49 : Nat := 18446727516357980400
def w50 : Nat := 187647121205930
def w51 : Nat := 18394107449893519172
def w52 : Nat := 18446742978476179200
def w53 : Nat := 3689348813882916864
def w54 : Nat := 281470681795788
def w55 : Nat := 3689348814455579170
def w56 : Nat := 3689292520605548544
def w57 : Nat := 71776995251257548
def w58 : Nat := 3689348814740796194
def w59 : Nat := 18441677528422547456
def w60 : Nat := 71777214277877760
def w61 : Nat := 3689348814738567936
def w62 : Nat := 2459565876494606882
def w63 : Nat := 17361553176610775200
def w64 : Nat := 18446744070840669440
def w65 : Nat := 12316969972951591662
def w66 : Nat := 3674993371882992384
def w67 : Nat := 18446727516610621680
def w68 : Nat := 18427603483229880234
def w69 : Nat := 1084821113299406606
def w70 : Nat := 12297829383899119530
def w71 : Nat := 18374966859431673600
def w72 : Nat := 3684563667122271010
def w73 : Nat := 14757395255531667456
def w74 : Nat := 18446744069414636748
def w75 : Nat := 5787213827046133840
def w76 : Nat := 6148820867675914240
def w77 : Nat := 18446743854666219468
def w78 : Nat := 12321754755499010730
def w79 : Nat := 14757170082422194176
def w80 : Nat := 18446556058647287040
def w81 : Nat := 47851476201963690
def w82 : Nat := 18446744073692839884
def w83 : Nat := 18422818331321958400
def w84 : Nat := 23925738092625920
def w85 : Nat := 14738254668489084040
def w86 : Nat := 1145324612
def w87 : Nat := 13527612320434006698
def w88 : Nat := 12297829383904668330
def w89 : Nat := 93459914446080
def w90 : Nat := 14757395257822316680
def w91 : Nat := 18446744073423220462
def w92 : Nat := 14771750482783227084
def w93 : Nat := 281397667364846
def w94 : Nat := 19140590478557252
def w95 : Nat := 18389322302270537472
def w96 : Nat := 17578661999635788530
def w97 : Nat := 4291624908
def w98 : Nat := 23925373025976320
def w99 : Nat := 6148914689804861440
def w100 : Nat := 13522827173100698538
def w101 : Nat := 1085086035472220160
def w102 : Nat := 23925742382022570
def w103 : Nat := 3703704257600828262
def w104 : Nat := 18446650250132236800
def w105 : Nat := 6124988953143891200
def w106 : Nat := 18446744069616700428
def w107 : Nat := 17578661995559780352
def w108 : Nat := 281109898919850
def w109 : Nat := 18446744069419040836
def w110 : Nat := 14757395259825520622
def w111 : Nat := 1085102592554307086
def w112 : Nat := 4294945450
def w113 : Nat := 4294967040
def w114 : Nat := 18446744073709551360
def w115 : Nat := 281470681808640
def w116 : Nat := 1012762419733073422
def w117 : Nat := 66992066674950382
def w118 : Nat := 18378344610675883788
def w119 : Nat := 18446744073706209228
def w120 : Nat := 18432388630837264128
def w121 : Nat := 14757395258954271744
def w122 : Nat := 18446744069414649600
def w123 : Nat := 18374686483949813760
def w124 : Nat := 18085043209519168250
def w125 : Nat := 17361376567555522560
def w126 : Nat := 15046755950319947984
def w127 : Nat := 9838263505978427528
def w128 : Nat := 18428729679490842624
def w129 : Nat := 281200098869184
def w130 : Nat := 18446743803126611904
def w131 : Nat := 16204198715729174752
def w132 : Nat := 3689348595698578176
def w133 : Nat := 13455272147882261178
def w134 : Nat := 264913582878960
def w135 : Nat := 18432387754677305088
def w136 : Nat := 18389322083230547712
def w137 : Nat := 18428987789493201600
def w138 : Nat := 12321755120570116846
def w139 : Nat := 71777215715104170
def w140 : Nat := 4282711876
def w141 : Nat := 18446744073697296196
def w142 : Nat := 6126114870225294596
def w143 : Nat := 18378064183671128064
def w144 : Nat := 18446462598934953984
def w145 : Nat := 14738254669346963370
def w146 : Nat := 18446462603027808170
def w147 : Nat := 18446475844614097932
def w148 : Nat := 71777214291247308
def w149 : Nat := 14771750701823216844
def w150 : Nat := 71777214293475566
def w151 : Nat := 8589339976678790400
def w152 : Nat := 4279041804
def w153 : Nat := 18446744070845125956
def w154 : Nat := 17578661999652434928
def w155 : Nat := 12297829383887978240
def w156 : Nat := 280427004755724
def w157 : Nat := 52636623814918314
def w158 : Nat := 6129774100756845824
def w159 : Nat := 281474959998720
def w160 : Nat := 6148914326158726400
def w161 : Nat := 13527612320719223722
def w162 : Nat := 18446462598749552640
def w163 : Nat := 17578393774649966592
def w164 : Nat := 18422537230001766400
def w165 : Nat := 18446744069427953868
def w166 : Nat := 17578658688232845552
def w167 : Nat := 18441958926085455786
def w168 : Nat := 18374966859428331468
def w169 : Nat := 17578661999602102512
def w170 : Nat := 18446687778714209484
def w171 : Nat := 14757395259826621644
def w172 : Nat := 18446744070270235392
def w173 : Nat := 12587190073825341102
def w174 : Nat := 18422724877122972330
def w175 : Nat := 1085099281151364108
def w176 : Nat := 280375465148160
def w177 : Nat := 723401728380766730
def w178 : Nat := 262705969688302
def w179 : Nat := 18446537661876225092
def w180 : Nat := 13907046108447621312
def w181 : Nat := 1085097073538173450
def w182 : Nat := 18446674533894045888
def w183 : Nat := 67555025218437360
def w184 : Nat := 17216886076613765802
def w185 : Nat := 13527593556008217258
def w186 : Nat := 18446462600163360768
def w187 : Nat := 281474976710400
def w188 : Nat := 14757395258963184776
def w189 : Nat := 6148914691235403076
def w190 : Nat := 17357137812790505696
def w191 : Nat := 17578380520380888050
def w192 : Nat := 23925738097082436
def w193 : Nat := 6124988953142777156
def w194 : Nat := 3689348818172313514
def w195 : Nat := 281474971140010
def w196 : Nat := 14762180406586166476
def w197 : Nat := 18374966859419418436
def w198 : Nat := 18157383380992961194
def w199 : Nat := 18446744069431296170
def w200 : Nat := 16711850
def w201 : Nat := 18446650245870715050
def w202 : Nat := 18446744073491510016
def w203 : Nat := 18432388629420092040
def w204 : Nat := 18389322300846680610
def w205 : Nat := 14771750700680120490
def w206 : Nat := 18446744070559908932
def w207 : Nat := 14757395259823292364
def w208 : Nat := 17216961134316923562
def w209 : Nat := 17510262536618963712
def w210 : Nat := 18446744072837188608
def w211 : Nat := 1430541636
def w212 : Nat := 17577817561837401072
def w213 : Nat := 18446744072563112874
def w214 : Nat := 18389322302272765730
def w215 : Nat := 18398892597507587840
def w216 : Nat := 18446463693949501440
def w217 : Nat := 18422818334185269930
def w218 : Nat := 18446462603027808000
def w219 : Nat := 18374967954631622400
def w220 : Nat := 4294954188
def w221 : Nat := 13369548
def w222 : Nat := 14699973487531969536
def w223 : Nat := 18374966855136706560
def w224 : Nat := 18446744073709486080
def w225 : Nat := 281470681743360
def w226 : Nat := 17294086455919964160
def w227 : Nat := 18420003542893920160
def w228 : Nat := 70369817935872250
def w229 : Nat := 11574427654092267680
def w230 : Nat := 3399973773903864354
def w231 : Nat := 15987159432502824140
def w232 : Nat := 67553994426286080
def w233 : Nat := 4222124651642880
def w234 : Nat := 17149969068787297792
def w235 : Nat := 18446612720724707464
def w236 : Nat := 18446500132451983906
def w237 : Nat := 6148895926524396612
def w238 : Nat := 17361588498421825728
def w239 : Nat := 12297904441321516782
def w240 : Nat := 18446743270550667076
def w241 : Nat := 280667522924356
def w242 : Nat := 71776411135705156
def w243 : Nat := 4971767573646361668
def w244 : Nat := 17732923536900096
def w245 : Nat := 71776943711649984
def w246 : Nat := 17361641137541017760
def w247 : Nat := 18398892232440938240
def w248 : Nat := 18446463479201071308
def w249 : Nat := 13889366167627297008
def w250 : Nat := 18084954904991541930
def w251 : Nat := 18442520853841248000
def w252 : Nat := 18374967890207113200
def w253 : Nat := 18446743708637331370
def w254 : Nat := 876173328588
def w255 : Nat := 1030792151280
def w256 : Nat := 18446674532834328768
def w257 : Nat := 18378255548875058700
def w258 : Nat := 18374949042464550604
def w259 : Nat := 243869669187020
def w260 : Nat := 71870309131244970
def w261 : Nat := 18423663129908871168
def w262 : Nat := 18445618156617269162
def w263 : Nat := 866956161057488810
def w264 : Nat := 17573876852032992226
def w265 : Nat := 4552645741179191086
def w266 : Nat := 890881547175791628
def w267 : Nat := 18446462598737297408
def w268 : Nat := 281470681743428
def w269 : Nat := 13895224159423021248
def w270 : Nat := 17578661999652566002
def w271 : Nat := 868082074107383566
def w272 : Nat := 17866896771184088320
def w273 : Nat := 18378344609249536520
def w274 : Nat := 1426347268
def w275 : Nat := 18446744073636871082
def w276 : Nat := 936481537017907370
def w277 : Nat := 14757395256957752576
def w278 : Nat := 3689348815600903782
def w279 : Nat := 3689348815881664290
def w280 : Nat := 14757395259248401800
def w281 : Nat := 71777215434343662
def w282 : Nat := 18374966859134201412
def w283 : Nat := 14757395259239488768
def w284 : Nat := 868926511872085006
def w285 : Nat := 18446744070840931588
def w286 : Nat := 12297829383899381678
def w287 : Nat := 4222286762
def w288 : Nat := 6148914691163836672
def w289 : Nat := 70651297202307242
def w290 : Nat := 6147788774144234752
def w291 : Nat := 281470681808652
def w292 : Nat := 47851476196393130
def w293 : Nat := 281474959998924
def w294 : Nat := 3689348814751937484
def w295 : Nat := 12297923207459700650
def w296 : Nat := 1012762419749850894
def w297 : Nat := 18446744069430182126
def w298 : Nat := 13513256877861419912
def w299 : Nat := 13527612320708082432
def w300 : Nat := 4919131756126601028
def w301 : Nat := 18423944252698329006
def w302 : Nat := 17555862178641408930
def w303 : Nat := 18446744072846101640
def w304 : Nat := 18446744073708437486
def w305 : Nat := 4293853166
def w306 : Nat := 18427603478940483584
def w307 : Nat := 18446744070272463650
def w308 : Nat := 18441958634032136106
def w309 : Nat := 18427603410216550314
def w310 : Nat := 3684563670553788330
def w311 : Nat := 18422818335615811566
def w312 : Nat := 18441902704967994572
def w313 : Nat := 14762180333572836556
def w314 : Nat := 17363048856022282480
def w315 : Nat := 18441958925232032972
def w316 : Nat := 18445336677350834170
def w317 : Nat := 1083695196212432650
def w318 : Nat := 14757395255536123972
def w319 : Nat := 18422818335616925610
def w320 : Nat := 15982393047300199680
def w321 : Nat := 18446744072345267886
def w322 : Nat := 17578661998288347810
def w323 : Nat := 18446744073418763946
def w324 : Nat := 3746770585886794410
def w325 : Nat := 18446744072282352366
def w326 : Nat := 18432388630846177160
def w327 : Nat := 14771750701825445102
def w328 : Nat := 14699973487536426052
def w329 : Nat := 18134583561346022314
def w330 : Nat := 281470681746444
def w331 : Nat := 18443366322432704256
def w332 : Nat := 18446744073693626124
def w333 : Nat := 17578661999636706048
def w334 : Nat := 6144035793070718976
def w335 : Nat := 12302426809957023744
def w336 : Nat := 4923841768745926656
def w337 : Nat := 3148528554
def w338 : Nat := 6144129251559101696
def w339 : Nat := 4278255564
def w340 : Nat := 4278203136
def w341 : Nat := 18446518897147392768
def w342 : Nat := 225180823650252
def w343 : Nat := 52636550801588394
def w344 : Nat := 6129774027743515904
def w345 : Nat := 6144129543612421376
def w346 : Nat := 18398892597512044356
def w347 : Nat := 4899991162795873536
def w348 : Nat := 18441940234392235758
def w349 : Nat := 17216961135457791658
def w350 : Nat := 1085102592570953484
def w351 : Nat := 281470681808844
def w352 : Nat := 17216961135747465198
def w353 : Nat := 4919131751848345668
def w354 : Nat := 4919131753274430788
def w355 : Nat := 4008636142
def w356 : Nat := 15982393049595305420
def w357 : Nat := 3689330050029789730
def w358 : Nat := 15987178196928613580
def w359 : Nat := 18446475848706886668
def w360 : Nat := 17197820544983690922
def w361 : Nat := 18446518892869189632
def w362 : Nat := 6148914690950186052
def w363 : Nat := 12297829383618359022
def w364 : Nat := 18432332555757604044
def w365 : Nat := 14757451334060670924
def w366 : Nat := 18432388629994982604
def w367 : Nat := 14757451553103989964

def s0_T : Nat := 211109453807616750
def s0_R : List Nat := [0,1,2,3]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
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
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[5,6,9],[4,10,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [32,64,512]
def s0_QM : List Nat := [16,1024,4096,8192,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_d_3 : List (List Nat) := [[w3,w0,w4,w1]]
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

def s1_T : Nat := 7378697629483820646
def s1_R : List Nat := [0,1]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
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
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4]
def s1_QM : List Nat := [1,8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 2 2 4 5 15 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_d_2 : List (List Nat) := [[w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_x_2 := toC16 s1_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_2 : 1 = s1_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 772942080207620794
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,4,12)]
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
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[4,7,11],[6,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [16,128,2048]
def s2_QM : List Nat := [64,256,8192,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_d_3 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 1 = s2_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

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
def s3_d_3 : List (List Nat) := [[w3,w0,w4,w1]]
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

def s4_T : Nat := 434041037028460038
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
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
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2],[0,3,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4]
def s4_QM : List Nat := [1,8,32,64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 15 2 4 16 17 255 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_d_3 : List (List Nat) := [[w3,w0,w4]]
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
def s5_d_2 : List (List Nat) := [[w3,w0,w4]]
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

def s6_T : Nat := 1080317444951510782
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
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
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[4,9,10],[8,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [16,512,1024]
def s6_QM : List Nat := [256,4096,8192,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 15 3 4 16 273 4095 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_d_3 : List (List Nat) := [[w3,w0,w4,w1]]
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

def s7_T : Nat := 7957419012188434030
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (17361641481138401520,3,[0,1],false) := mkSlice (w := 4) s7_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_Z : List SliceD := [(17361641481138401520,3,[0,1],false)]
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
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,32,64]
def s7_QM : List Nat := [1,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 3 5 2 4 341 1023 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_3 : List (List Nat) := [[w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [480]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 1 = s7_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 461063047115834982
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (4222189076152335,3,[0,1],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_Z : List SliceD := [(4222189076152335,3,[0,1],false)]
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
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[5,6,9,10],[7,8,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [32,64,512,1024]
def s8_QM : List Nat := [128,256,8192,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_d_4 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [736]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 1 = s8_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 2170205185142300190
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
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
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,4],[0,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,16]
def s9_QM : List Nat := [1,32,64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 7 3 3 8 73 511 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_d_3 : List (List Nat) := [[w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [736]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 1 = s9_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 264027556895392682
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s10_B s5_B s5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_Z : List SliceD := [(1085102592571150095,3,[0,3,1],false)]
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
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[7,9],[0,6,10,11,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [128,512]
def s10_QM : List Nat := [1,64,1024,2048,4096,8192,32768]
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
def s10_d_3 : List (List Nat) := [[w3,w0,w4,w1]]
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

def s11_T : Nat := 3386195639074172670
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s11_B s5_B s5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(18374966859414961920,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_Z_ok : ∀ p ∈ s11_Z, SliceProp true s11_R s11_T p := by
  intro p hp
  simp only [s11_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact s11_s_0
  · exact s11_s_1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,4,7,11,13],[0,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,16,128,2048,8192]
def s11_QM : List Nat := [1,4096,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 2 2 7 6 3 8 37449 262143 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_P : List (List Nat) := [[2,0,3,1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_d_3 : List (List Nat) := [[w0,w23,w4,w1],[w3,w0,w226,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_x_3 := toC16 s11_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_3 : 2 = s11_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_d_4 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 2) (nx := s11_x_3) (decHints s11_P 4 [12816]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 1 = s11_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 10995706271387654296
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (17361641481138401520,3,[0,1],true) := mkSlice (w := 4) s12_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_Z : List SliceD := [(17361641481138401520,3,[0,1],true)]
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
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,4],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,16]
def s12_QM : List Nat := [1,2,4,32,64]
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
def s12_d_3 : List (List Nat) := [[w3,w0,w4]]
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

def s13_T : Nat := 16999659137676274666
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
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
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[5,6,8,11],[0,2,4,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [32,64,256,2048]
def s13_QM : List Nat := [1,4,16,1024,4096]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 31 4 5 32 33825 1048575 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_d_4 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [2016]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 1 = s13_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 1688875630460934
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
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
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2],[0,3,5,6,9,10])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4]
def s14_QM : List Nat := [1,8,32,64,512,1024]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 63 2 6 64 65 4095 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_d_4 : List (List Nat) := [[w3,w0,w4,w1]]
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

def s15_T : Nat := 8444378152304670
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s15_B s4_B s4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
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
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,4],[0,5,6,9,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,16]
def s15_QM : List Nat := [1,32,64,512,1024,4096]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 63 3 6 64 4161 262143 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_4 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [2272]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_4 : 1 = s15_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 16916341273240201922
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (71777214294589695,4,[1,2,0],false) := mkSlice (w := 0) s16_B s12_B s12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_Z : List SliceD := [(71777214294589695,4,[1,2,0],false)]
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
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,11,13,14],[0,3,5,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,2048,8192,16384]
def s16_QM : List Nat := [1,8,32,1024,4096]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 31 4 5 32 33825 1048575 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_d_4 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [0]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 1 = s16_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 30962719891783790
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s17_B s7_B s7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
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
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,5,6],[0,7,11,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,32,64]
def s17_QM : List Nat := [1,128,2048,8192,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 31 5 5 32 1082401 33554431 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_d_4 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [2016]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_x_4 := toC16 s17_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_4 : 1 = s17_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 465566715463730806
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (4222189076152335,3,[0,1],false) := mkSlice (w := 0) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s18_B s5_B s5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false),(4222189076152335,3,[0,1],false),(6148914691236517205,3,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_Z_ok : ∀ p ∈ s18_Z, SliceProp true s18_R s18_T p := by
  intro p hp
  simp only [s18_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s18_s_0
  · exact s18_s_1
  · exact s18_s_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[4,5,6,9,10],[0,7,8,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [16,32,64,512,1024]
def s18_QM : List Nat := [1,128,256,4096,8192,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 3 3 63 5 6 64 17043521 1073741823 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_P : List (List Nat) := [[1,0,3,2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_d_4 : List (List Nat) := [[w3,w0,w23,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [1]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_x_4 := toC16 s18_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_n_4 : 1 = s18_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_d_5 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 1) (nx := s18_x_4) (decHints s18_P 15 [16145422325395755809,4]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_x_5 := toC16 s18_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_n_5 : 1 = s18_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 169450521589580378
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (14355442858917939,3,[0,2],false) := mkSlice (w := 0) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s19_B s4_B s4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_Z : List SliceD := [(14355442858917939,3,[0,2],false),(14757395258967641292,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_Z_ok : ∀ p ∈ s19_Z, SliceProp true s19_R s19_T p := by
  intro p hp
  simp only [s19_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact s19_s_0
  · exact s19_s_1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,4,9],[0,2,5,7,8,11,12,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,16,512]
def s19_QM : List Nat := [1,4,32,128,256,2048,4096,8192]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 2 2 255 3 8 256 65793 16777215 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_P : List (List Nat) := [[0,1,4,2,3,5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_d_3 : List (List Nat) := [[w3,w0,w4,w227],[w228,w3,w0,w4],[w177,w75,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_x_3 := toC16 s19_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_3 : 3 = s19_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_d_4 : List (List Nat) := [[w229,w3,w0,w4,w1],[w3,w0,w4,w124,w1],[w177,w3,w0,w4,w1],[w75,w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 3) (nx := s19_x_3) (decHints s19_P 14 [9027060258308865]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_x_4 := toC16 s19_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_4 : 4 = s19_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_d_5 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 4) (nx := s19_x_4) (decHints s19_P 13 [12538371029379060192]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_x_5 := toC16 s19_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_5 : 1 = s19_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 13492029878169326
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (361700864190383365,3,[1,4,3],false) := mkSlice (w := 0) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (67555025218437360,3,[0,1,4],false) := mkSlice (w := 4) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (23925738098196565,3,[1,4,2],false) := mkSlice (w := 0) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (217020518514230019,3,[0,4,3],false) := mkSlice (w := 0) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (71777214294589695,5,[0,1,4,2],false) := mkSlice (w := 0) s20_B s11_B s11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_Z : List SliceD := [(361700864190383365,3,[1,4,3],false),(67555025218437360,3,[0,1,4],false),(23925738098196565,3,[1,4,2],false),(217020518514230019,3,[0,4,3],false),(71777214294589695,5,[0,1,4,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_Z_ok : ∀ p ∈ s20_Z, SliceProp true s20_R s20_T p := by
  intro p hp
  simp only [s20_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact s20_s_0
  · exact s20_s_1
  · exact s20_s_2
  · exact s20_s_3
  · exact s20_s_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(4,[(1,0,1)]),(4,[(0,2,3)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[7,9,10,16,19,21],[0,4,8,20,22,23,24,25,26,27,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [128,512,1024,65536,524288,2097152]
def s20_QM : List Nat := [1,16,256,1048576,4194304,8388608,16777216,33554432,67108864,134217728,536870912,1073741824,2147483648]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 7 7 8191 6 13 8192 (ofL [4504149450301441,32]) (ofL [1152921504606846975,262143]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_P : List (List Nat) := [[0,1,3,4,7,6,5,8,9,10,2,11,12,16,13,14],[15,17,18,19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_3 : List (List Nat) := [[w230,w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_x_3 := toC16 s20_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_3 : 1 = s20_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_4 : List (List Nat) := [[w56,w23,w4,w1,w2],[w101,w0,w23,w1,w2],[w21,w0,w23,w4,w2],[w62,w4,w1,w2,w26],[w101,w62,w0,w1,w2],[w21,w62,w0,w4,w2],[w30,w3,w0,w4,w2],[w3,w231,w4,w1,w2],[w57,w3,w0,w4,w2],[w21,w3,w0,w125,w2],[w21,w101,w3,w0,w2],[w232,w21,w3,w0,w2],[w233,w21,w3,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 1) (nx := s20_x_3) (decHints s20_P 3 [1300]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_x_4 := toC16 s20_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_4 : 13 = s20_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5 : List (List Nat) := [[w3,w0,w23,w4,w1,w2],[w0,w23,w4,w1,w2],[w62,w0,w4,w1,w2],[w3,w0,w4,w1,w2,w13],[w76,w3,w0,w4,w1,w2],[w3,w0,w4,w1,w2,w26],[w56,w3,w0,w4,w1,w2],[w3,w0,w125,w1,w2],[w101,w3,w0,w1,w2],[w21,w3,w0,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 13) (nx := s20_x_4) (decHints s20_P 60 [146480385296065248,4256185021401965200,1154331377837052491,8893220267342303925,7364555575691]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_x_5 := toC16 s20_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_5 : 10 = s20_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6 : List (List Nat) := [[w3,w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 10) (nx := s20_x_5) (decHints s20_P 45 [12722687239053117248,266305157104406784,3681042889556701233,11057]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_x_6 := toC16 s20_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_6 : 1 = s20_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T : Nat := 574780672900204538
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (1229782938247303441,3,[2,3],false) := mkSlice (w := 0) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s21_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (1085102592571150095,4,[0,3,1],false) := mkSlice (w := 0) s21_B s7_B s7_L (by decide +kernel)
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
def s21_d_5 : List (List Nat) := [[w3,w0,w4,w1]]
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

def s22_T : Nat := 1880844493789993498
def s22_R : List Nat := [0,1,2]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s22_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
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
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,16]
def s22_QM : List Nat := [1,4,32,64,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 31 2 5 32 33 1023 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_d_3 : List (List Nat) := [[w3,w0,w4]]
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

def s23_T : Nat := 1945021767747508990
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (6148914691236517205,3,[2,1,3],false) := mkSlice (w := 0) s23_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s23_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s23_B s22_B s22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_Z : List SliceD := [(6148914691236517205,3,[2,1,3],false),(3689348814741910323,4,[0,2,3],false),(18374966859414961920,4,[0,1,2],false)]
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
set_option maxHeartbeats 0 in
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(2,[(1,0,1)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,2,4,5,6,11,12],[0,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,4,16,32,64,2048,4096]
def s23_QM : List Nat := [1,1024,8192,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 4 4 31 7 5 32 1108378657 34359738367 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_P : List (List Nat) := [[1,0,2,4,3,5,6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_3 : List (List Nat) := [[w23,w4,w124,w1],[w3,w234,w23,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_x_3 := toC16 s23_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_n_3 : 2 = s23_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_4 : List (List Nat) := [[w3,w23,w4,w1],[w3,w0,w4,w124,w1],[w75,w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 2) (nx := s23_x_3) (decHints s23_P 9 [14046794497]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_x_4 := toC16 s23_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_n_4 : 3 = s23_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_5 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 3) (nx := s23_x_4) (decHints s23_P 18 [16150226440581812993,7717]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_x_5 := toC16 s23_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_n_5 : 1 = s23_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 241509215155913562
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (14355442858917939,3,[0,2],false) := mkSlice (w := 0) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s24_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s24_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s24_B s4_B s4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_Z : List SliceD := [(14355442858917939,3,[0,2],false),(1085102592571150095,3,[0,3,1],false),(6148914691236517205,4,[2,1,3],false),(14757395258967641292,4,[0,2,3],false)]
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
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[3,4,8,9],[2,5,7,10,11,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [8,16,256,512]
def s24_QM : List Nat := [4,32,128,1024,2048,4096]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 4 4 63 4 6 64 266305 16777215 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_P : List (List Nat) := [[0,1,2,3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_d_5 : List (List Nat) := [[w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 11 [48980348228473312]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_x_5 := toC16 s24_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_n_5 : 1 = s24_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 13350742633967214
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (23925738098196565,3,[1,4,2],false) := mkSlice (w := 0) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (3689348814741910323,4,[0,2,4,3],false) := mkSlice (w := 0) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (14757395258967641292,4,[2,4,3,0],true) := mkSlice (w := 2) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (361700864190383365,3,[1,4,3],false) := mkSlice (w := 0) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (1030792151280,3,[0,1],false) := mkSlice (w := 4) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (217020518514230019,3,[0,4,3],false) := mkSlice (w := 0) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (280375465148160,4,[0,1,2],false) := mkSlice (w := 8) s25_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (17361641481138401520,6,[0,3,1,4],false) := mkSlice (w := 4) s25_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (71777214294589695,6,[0,4,1,2],false) := mkSlice (w := 0) s25_B s23_B s23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_Z : List SliceD := [(23925738098196565,3,[1,4,2],false),(3689348814741910323,4,[0,2,4,3],false),(14757395258967641292,4,[2,4,3,0],true),(361700864190383365,3,[1,4,3],false),(1030792151280,3,[0,1],false),(217020518514230019,3,[0,4,3],false),(280375465148160,4,[0,1,2],false),(17361641481138401520,6,[0,3,1,4],false),(71777214294589695,6,[0,4,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_Z_ok : ∀ p ∈ s25_Z, SliceProp true s25_R s25_T p := by
  intro p hp
  simp only [s25_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s25_s_0
  · exact s25_s_1
  · exact s25_s_2
  · exact s25_s_3
  · exact s25_s_4
  · exact s25_s_5
  · exact s25_s_6
  · exact s25_s_7
  · exact s25_s_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(6,[(0,0,2)]),(7,[]),(8,[]),(8,[(1,0,2),(1,0,1)]),(8,[(1,0,2)]),(8,[(3,0,2)]),(8,[(1,0,1),(0,3,4)]),(8,[(1,0,1)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[6,9,10,11,13,14,16,18,19,21],[0,4,7,8,15,20,22,23,24,26,27,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [64,512,1024,2048,8192,16384,65536,262144,524288,2097152]
def s25_QM : List Nat := [1,16,128,256,32768,1048576,4194304,8388608,16777216,67108864,134217728,536870912]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 15 15 4095 10 12 4096 (ofL [281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_P : List (List Nat) := [[4,0,1,2,3,6,5,16,17,15,8,18,19,21,20,22],[23,24,25,26,28,10,13,7,11,27,12,29,30,14,31,32],[33,9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_d_4 : List (List Nat) := [[w178,w21,w3,w0,w4],[w0,w126,w1,w2,w13],[w21,w3,w0,w126,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 1 [1]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_x_4 := toC16 s25_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_n_4 : 3 = s25_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_d_5_0 : List (List Nat) := [[w3,w0,w4,w1,w2,w235],[w127,w3,w4,w1,w2,w26],[w21,w127,w3,w0,w4,w2],[w0,w23,w4,w1,w2,w13],[w50,w0,w23,w4,w1,w2],[w178,w3,w0,w4,w1,w2],[w21,w3,w0,w23,w4,w2],[w3,w0,w126,w1,w2],[w3,w0,w4,w1,w2,w236],[w62,w0,w4,w1,w2,w13],[w28,w62,w3,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5_0 : LevelN true s25_T 5 s25_d_5_0 := levelStep_fast (nl := 3) (nx := s25_x_4) (decHints s25_P 31 [1803996951568781572,7009660508836344177]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_d_5_1 : List (List Nat) := [[w21,w62,w3,w0,w4,w2],[w3,w0,w4,w1,w2,w179],[w21,w42,w3,w0,w4,w2],[w3,w0,w63,w1,w2,w13],[w3,w0,w63,w1,w2],[w237,w3,w0,w4,w1,w2],[w3,w0,w238,w1,w2],[w3,w239,w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5_1 : LevelN true s25_T 5 s25_d_5_1 := levelStep_fast (nl := 3) (nx := s25_x_4) (decHints s25_P 17 [216250620002193792,544]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_d_5 : List (List Nat) := (s25_d_5_0 ++ s25_d_5_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := (LevelN_append s25_l_5_0 s25_l_5_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_x_5 := toC16 s25_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_n_5 : 19 = s25_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_d_6 : List (List Nat) := [[w127,w3,w0,w4,w1,w2],[w3,w0,w23,w4,w1,w2],[w62,w3,w0,w4,w1,w2],[w42,w3,w0,w4,w1,w2],[w3,w0,w4,w1,w2,w13],[w50,w3,w0,w4,w1,w2],[w3,w0,w4,w1,w2,w26],[w28,w3,w0,w4,w1,w2],[w21,w3,w0,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 19) (nx := s25_x_5) (decHints s25_P 224 [2378343574388416737,821359517500516113,3464729571435483419,1171238329257931579,1300995027738118977,148955835659392692,2455042539612426562,72372083098238900,1009934143874806286,16236885191212215297,63420798152548658,1400637274203429633,3750990523871018003,3464115909393658700,2396478922685157925,16285059898868310608,18305365238154853889,2]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_x_6 := toC16 s25_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_n_6 : 9 = s25_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_d_7 : List (List Nat) := [[w3,w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 9) (nx := s25_x_6) (decHints s25_P 33 [1945648540472621177,5416423342083186747,391077349344]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_x_7 := toC16 s25_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_n_7 : 1 = s25_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 17872896521109326
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (1095216660735,3,[1,0,2],false) := mkSlice (w := 0) s26_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (72340172838076673,3,[3,4],false) := mkSlice (w := 0) s26_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (1157442765409226768,3,[3,4],false) := mkSlice (w := 4) s26_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (264913582878960,3,[3,1,0],false) := mkSlice (w := 4) s26_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (14757395258967641292,4,[2,4,3,0],true) := mkSlice (w := 2) s26_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (11574427654092267680,4,[3,4,1],false) := mkSlice (w := 5) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (67555025218437360,4,[4,0,1],false) := mkSlice (w := 4) s26_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (2459565876494606882,4,[3,4,2],true) := mkSlice (w := 1) s26_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_8 : SliceProp true s26_R s26_T (23925738098196565,4,[1,4,2],false) := mkSlice (w := 0) s26_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_9 : SliceProp true s26_R s26_T (281470681808895,5,[3,1,0,2],false) := mkSlice (w := 0) s26_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_10 : SliceProp true s26_R s26_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s26_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_11 : SliceProp true s26_R s26_T (71777214294589695,6,[4,0,1,2],false) := mkSlice (w := 0) s26_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_12 : SliceProp true s26_R s26_T (17361641481138401520,6,[3,0,4,1],false) := mkSlice (w := 4) s26_B s24_B s24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_Z : List SliceD := [(1095216660735,3,[1,0,2],false),(72340172838076673,3,[3,4],false),(1157442765409226768,3,[3,4],false),(264913582878960,3,[3,1,0],false),(14757395258967641292,4,[2,4,3,0],true),(11574427654092267680,4,[3,4,1],false),(67555025218437360,4,[4,0,1],false),(2459565876494606882,4,[3,4,2],true),(23925738098196565,4,[1,4,2],false),(281470681808895,5,[3,1,0,2],false),(6148914691236517205,6,[1,2,3,4],false),(71777214294589695,6,[4,0,1,2],false),(17361641481138401520,6,[3,0,4,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_Z_ok : ∀ p ∈ s26_Z, SliceProp true s26_R s26_T p := by
  intro p hp
  simp only [s26_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s26_s_0
  · exact s26_s_1
  · exact s26_s_2
  · exact s26_s_3
  · exact s26_s_4
  · exact s26_s_5
  · exact s26_s_6
  · exact s26_s_7
  · exact s26_s_8
  · exact s26_s_9
  · exact s26_s_10
  · exact s26_s_11
  · exact s26_s_12
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(6,[(1,0,1)]),(6,[(3,1,2)]),(7,[]),(8,[]),(8,[(0,0,2)]),(8,[(0,1,2)]),(9,[]),(9,[(0,2,3)]),(9,[(1,0,1)]),(10,[]),(11,[]),(11,[(1,0,1)]),(11,[(1,0,1),(1,0,2)]),(11,[(1,0,1),(0,3,4)]),(11,[(3,0,2)]),(11,[(1,0,2)]),(12,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,6,8,9,10,11,12,13,14,16,18,19,20,21],[0,4,5,7,15,22,23,24,25,26,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,8,64,256,512,1024,2048,4096,8192,16384,65536,262144,524288,1048576,2097152]
def s26_QM : List Nat := [1,16,32,128,32768,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 24 24 16383 16 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,1073807364]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,17592186044415]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_P : List (List Nat) := [[1,0,5,2,9,4,6,13,10,3,15,16,17,22,23,25],[21,24,26,27,37,29,34,36,45,61,28,30,32,33,35,38],[39,40,43,18,44,60,66,73,14,31,41,42,46,47,48,51],[53,58,62,63,68,70,74,12,7,49,50,54,55,56,59,64],[65,67,69,71,72,20,11,52,57,8,75,76,78,79,86,19],[77,80,81,82,83,84,85,87,88,89,90,91,92,93]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_d_4 : List (List Nat) := [[w30,w0,w63,w2,w20],[w3,w92,w4,w45,w2],[w3,w4,w128,w45,w26],[w129,w3,w4,w45,w26],[w3,w0,w4,w128,w130],[w3,w180,w4,w15,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_x_4 := toC16 s26_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_n_4 : 6 = s26_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_d_5_0 : List (List Nat) := [[w3,w0,w131,w1,w2,w20],[w21,w3,w0,w131,w1,w2],[w21,w3,w0,w4,w51,w2],[w3,w0,w4,w1,w2,w240],[w241,w3,w0,w4,w1,w2],[w242,w3,w0,w4,w1,w2],[w132,w42,w3,w4,w1,w2],[w243,w3,w0,w4,w1,w2],[w3,w0,w63,w1,w2,w20],[w30,w3,w0,w4,w2,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_0 : LevelN true s26_T 5 s26_d_5_0 := levelStep_fast (nl := 6) (nx := s26_x_4) (decHints s26_P 11 [506883718848002]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_d_5_1 : List (List Nat) := [[w48,w4,w1,w15,w2,w13],[w48,w4,w1,w2,w13,w26],[w4,w1,w15,w2,w13,w26],[w0,w4,w1,w2,w13,w77],[w32,w0,w4,w1,w2,w13],[w57,w0,w4,w1,w2,w13],[w0,w63,w1,w2,w13,w20],[w30,w0,w63,w1,w2],[w181,w0,w1,w2,w13,w20],[w30,w0,w4,w2,w13,w20],[w50,w4,w1,w15,w2,w26],[w50,w0,w4,w1,w2,w77]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_1 : LevelN true s26_T 5 s26_d_5_1 := levelStep_fast (nl := 6) (nx := s26_x_4) (decHints s26_P 33 [4622590700043244337,11598653759101739812,18264345]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_d_5_2 : List (List Nat) := [[w50,w32,w0,w4,w1,w2],[w50,w57,w0,w4,w1,w2],[w3,w4,w1,w45,w2,w26],[w3,w0,w4,w45,w2,w20],[w21,w3,w0,w4,w45,w2],[w3,w0,w4,w1,w2,w130],[w129,w3,w0,w4,w1,w2],[w3,w4,w45,w2,w26],[w3,w0,w4,w128,w45,w2],[w3,w0,w4,w45,w2,w130],[w129,w3,w0,w4,w45,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_2 : LevelN true s26_T 5 s26_d_5_2 := levelStep_fast (nl := 6) (nx := s26_x_4) (decHints s26_P 29 [3477588360305054112,12697811601832064944,573375]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_d_5_3 : List (List Nat) := [[w244,w3,w0,w4,w45,w2],[w3,w4,w1,w15,w2,w182],[w245,w3,w0,w4,w1,w2],[w21,w3,w18,w4,w15,w2],[w3,w18,w4,w1,w2,w77],[w32,w3,w18,w4,w1,w2],[w57,w3,w18,w4,w1,w2],[w3,w180,w0,w4,w1,w2],[w3,w18,w92,w4,w1,w2],[w133,w0,w4,w1,w2,w20],[w21,w133,w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_3 : LevelN true s26_T 5 s26_d_5_3 := levelStep_fast (nl := 6) (nx := s26_x_4) (decHints s26_P 16 [12326363945105378052,843]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_d_5_4 : List (List Nat) := [[w21,w48,w3,w4,w15,w2],[w32,w48,w3,w4,w1,w2],[w57,w48,w3,w4,w1,w2],[w32,w21,w3,w0,w4,w15],[w32,w3,w0,w4,w36,w2],[w57,w3,w0,w4,w2,w20],[w3,w0,w4,w36,w2,w20],[w3,w0,w4,w36,w2,w77],[w3,w0,w246,w1,w2,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_4 : LevelN true s26_T 5 s26_d_5_4 := levelStep_fast (nl := 6) (nx := s26_x_4) (decHints s26_P 6 [31524867]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_d_5 : List (List Nat) := ((s26_d_5_0 ++ s26_d_5_1) ++ (s26_d_5_2 ++ (s26_d_5_3 ++ s26_d_5_4)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := (LevelN_append (LevelN_append s26_l_5_0 s26_l_5_1) (LevelN_append s26_l_5_2 (LevelN_append s26_l_5_3 s26_l_5_4)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_x_5 := toC16 s26_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_n_5 : 53 = s26_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_d_6_0 : List (List Nat) := [[w3,w0,w131,w1,w2],[w3,w0,w23,w4,w1,w2,w20],[w21,w3,w0,w23,w4,w1,w2],[w3,w0,w4,w1,w51,w2],[w3,w0,w4,w1,w2,w179],[w42,w3,w0,w4,w1,w2,w20],[w21,w42,w3,w0,w4,w1,w2],[w75,w3,w0,w4,w1,w2,w20],[w21,w75,w3,w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6_0 : LevelN true s26_T 6 s26_d_6_0 := levelStep_fast (nl := 53) (nx := s26_x_5) (decHints s26_P 93 [1111176279524125664,5837246008827118779,6773992187480328961,2162285870931533313,16147902892249063426,148771688718371601,221093105270264000,538120225]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_d_6_1 : List (List Nat) := [[w3,w0,w63,w1,w2],[w3,w0,w4,w1,w2,w13,w20],[w30,w3,w0,w4,w1,w2],[w48,w0,w4,w1,w2,w13],[w0,w4,w1,w15,w2,w13],[w0,w4,w1,w2,w13,w26],[w183,w0,w4,w1,w2,w13],[w134,w0,w4,w1,w2,w13],[w0,w63,w1,w2,w13],[w181,w0,w1,w2,w13],[w0,w4,w1,w2,w13,w20],[w30,w0,w4,w1,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6_1 : LevelN true s26_T 6 s26_d_6_1 := levelStep_fast (nl := 53) (nx := s26_x_5) (decHints s26_P 325 [14758401395155545056,13944864151807315153,382821434000474642,2381880904082654000,1166746798916928018,12817300615445090353,1205627706882931723,4828706734003129872,2468338299719819268,1459448874345971716,11174591154245354289,1369397615096890817,148619887753826525,217018345446432800,16203275263924015113,2324422695216758852,14559975812966129696,3617273618548665901,4846791352081003058,16329437454932259731,220912506320784945,1015577211155083489,797735487417876738,8944988947522784784,673259916]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_d_6_2 : List (List Nat) := [[w0,w4,w1,w2,w13],[w50,w0,w4,w1,w15,w2],[w50,w0,w4,w1,w2,w26],[w50,w0,w4,w1,w2,w20],[w3,w0,w4,w1,w247,w2],[w3,w0,w4,w1,w45,w2],[w3,w0,w4,w45,w2],[w3,w0,w4,w1,w2,w182],[w3,w18,w4,w1,w15,w2],[w3,w18,w4,w1,w2,w26],[w3,w18,w0,w4,w1,w2,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6_2 : LevelN true s26_T 6 s26_d_6_2 := levelStep_fast (nl := 53) (nx := s26_x_5) (decHints s26_P 220 [1297600759613100512,3319768866648953091,13898391084760695314,4674756057076624905,1288044955579302880,1225561296494318043,1162230442765652187,323703786706109726,17104917887388471646,16162821048822996950,1220492051878905306,16171650024945545743,16154677176682021651,30786742190661701,13458459942494199859,1154561786444253150,639141724067739905,860578382946000]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_d_6_3 : List (List Nat) := [[w21,w3,w18,w0,w4,w1,w2],[w133,w0,w4,w1,w2],[w48,w3,w4,w1,w15,w2],[w48,w3,w4,w1,w2,w26],[w48,w3,w0,w4,w1,w2,w20],[w21,w48,w3,w0,w4,w1,w2],[w3,w4,w1,w15,w2,w26],[w28,w3,w4,w1,w15,w2],[w21,w3,w0,w4,w15,w2],[w3,w0,w4,w1,w41,w15,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6_3 : LevelN true s26_T 6 s26_d_6_3 := levelStep_fast (nl := 53) (nx := s26_x_5) (decHints s26_P 167 [18231421278529581314,14848093085006432961,4512524671115515,3738193359536324625,72935034639209984,12489394377509044496,2311208973901544448,3461522887182184528,6130829906741444099,4972279721589866774,229870543625168096,1269360518421151914,13404489646692430314,341]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_d_6_4 : List (List Nat) := [[w3,w0,w4,w1,w2,w77],[w32,w3,w0,w4,w1,w15,w2],[w32,w3,w0,w4,w1,w2],[w3,w0,w4,w1,w2,w248],[w37,w3,w4,w1,w2,w26],[w0,w184,w4,w1,w2],[w3,w0,w4,w1,w135,w2],[w3,w0,w4,w1,w2,w26,w20],[w57,w3,w0,w4,w1,w2,w26],[w57,w3,w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6_4 : LevelN true s26_T 6 s26_d_6_4 := levelStep_fast (nl := 53) (nx := s26_x_5) (decHints s26_P 168 [216478356694162331,17660304111298591395,229702616326624640,15119926803371692273,306426974595018999,3104408076873109918,9079559078142890720,1225000951706882049,279504724889239584,4786040972779024,64476465745152481,5999154502631458,197249477672883649]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_d_6_5 : List (List Nat) := [[w3,w0,w4,w1,w36,w2],[w3,w0,w4,w36,w2],[w3,w0,w4,w1,w2,w26],[w28,w3,w0,w4,w1,w2,w20],[w185,w0,w4,w1,w2],[w3,w249,w0,w1,w2],[w3,w0,w4,w1,w136,w2],[w0,w4,w250,w1,w2],[w3,w0,w4,w1,w251,w2],[w3,w0,w4,w1,w252,w2],[w134,w3,w0,w4,w1,w2,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6_5 : LevelN true s26_T 6 s26_d_6_5 := levelStep_fast (nl := 53) (nx := s26_x_5) (decHints s26_P 211 [13536270173159310816,575903016463061413,1154414661413630202,13618932642662583824,229689424045212945,365319404153541153,207450429436527889,1288047115696603486,31543889374482688,2166320571637310433,1153220577642078467,1224997790627664864,63331938527674400,2164227011337322513,1806842408706616841,151916593]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_d_6_6 : List (List Nat) := [[w3,w0,w4,w1,w2,w20,w253],[w3,w0,w4,w1,w2,w20,w77],[w254,w3,w0,w4,w1,w2,w20],[w132,w3,w0,w4,w1,w2],[w255,w3,w0,w4,w1,w2,w20],[w78,w0,w4,w1,w2],[w3,w0,w92,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6_6 : LevelN true s26_T 6 s26_d_6_6 := levelStep_fast (nl := 53) (nx := s26_x_5) (decHints s26_P 107 [13603704351227911953,4822587203632389,888863891880350033,1308739765888521697,4905151311187677474,207615356818244625,1237176328773923333,281548717884208]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_d_6 : List (List Nat) := ((s26_d_6_0 ++ (s26_d_6_1 ++ s26_d_6_2)) ++ ((s26_d_6_3 ++ s26_d_6_4) ++ (s26_d_6_5 ++ s26_d_6_6)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := (LevelN_append (LevelN_append s26_l_6_0 (LevelN_append s26_l_6_1 s26_l_6_2)) (LevelN_append (LevelN_append s26_l_6_3 s26_l_6_4) (LevelN_append s26_l_6_5 s26_l_6_6)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_x_6 := toC16 s26_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_n_6 : 70 = s26_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_d_7_0 : List (List Nat) := [[w3,w0,w23,w4,w1,w2],[w42,w3,w0,w4,w1,w2],[w75,w3,w0,w4,w1,w2],[w3,w0,w4,w1,w7,w2],[w3,w0,w4,w1,w2,w13],[w0,w4,w1,w2,w13],[w50,w0,w4,w1,w2],[w76,w3,w0,w4,w1,w2],[w3,w18,w0,w4,w1,w2],[w48,w3,w0,w4,w1,w2],[w3,w0,w4,w1,w15,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_7_0 : LevelN true s26_T 7 s26_d_7_0 := levelStep_fast (nl := 70) (nx := s26_x_6) (decHints s26_P 500 [3316532101433544672,16150154695554555963,10083005103851560992,14845850157204922592,903737019707043330,3521868648054537952,17032719206977645792,148058045598138822,3315353159263715424,289360811579672068,217020711790707459,4621397877976368654,12691179072280084512,12731683843728933408,18085043253554720,13563782408306722,10067861989302153922,14637333070734042663,14132936941322914228,1022249112163212328,836581617501193997,16202556228424359950,3472328571052622290,4756323535318931504,15069326039467491361,2310630385384821278,1226123707729080322,290761464283861251,17356903071074876846,1093818179944243392,1222179755697319424,50349733887090934,220116790503408494,220445513724513246,4469823183870674574,699186316089230852,27029091951379485,3676499735596131685,217020711790707504,5833304027629205006,8082424839255]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_d_7_1 : List (List Nat) := [[w37,w3,w0,w4,w1,w2],[w3,w79,w0,w4,w1,w2],[w3,w0,w4,w1,w2,w26],[w28,w3,w0,w4,w1,w2],[w56,w3,w0,w4,w1,w2],[w183,w3,w0,w4,w1,w2],[w3,w0,w125,w4,w1,w2],[w134,w3,w0,w4,w1,w2],[w3,w0,w4,w1,w2,w20],[w21,w3,w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_7_1 : LevelN true s26_T 7 s26_d_7_1 := levelStep_fast (nl := 70) (nx := s26_x_6) (decHints s26_P 511 [1010793194200252384,10235221830797680135,1011074737886683574,1154048572768780555,1085386064738128096,72077249688768537,3319154093620002928,18806374376949472,3526564802864611365,6291536377541590352,14355430779138167,7330829038060881715,5904253234965319613,341711854384144864,12835107069956754830,12713698452630143349,221718113191851856,1591767515092426503,2162132939918546912,1225848814305349713,436289529582903555,27127014999590414,2242230892869586438,76562628201877001,1153253562185224199,1160274007864381441,1157432801084125206,27268652609822750,7927373420057902595,7388920773221752727,1242298381143409132,12422635253993226736,17298645013161423281,1612836159201721553,3530874016851238753,8076750145851889505,17798519329219751719,8145095521976414498,2060819903052931355,13371766837347424385,1689161098089929502,531830892861134481]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_d_7 : List (List Nat) := (s26_d_7_0 ++ s26_d_7_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := (LevelN_append s26_l_7_0 s26_l_7_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_x_7 := toC16 s26_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_n_7 : 21 = s26_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_d_8 : List (List Nat) := [[w3,w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_8 : LevelN true s26_T 8 s26_d_8 := levelStep_fast (nl := 21) (nx := s26_x_7) (decHints s26_P 42 [8866245211098671883,841041780551682827,13482418542370155532,4259099356709985084,8942806413101243244,39963]) s26_cfg s26_l_7 s26_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_x_8 := toC16 s26_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_n_8 : 1 = s26_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 9 := lowSearch s26_B s26_l_8 (by decide +kernel)

def stop_T : Nat := 14378584494445870
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,2,18),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (71776119077928960,4,[0,5,2,1],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (771,3,[0,3],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (16711935,4,[0,4,1,2],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (1085102592318504960,4,[3,4,1,0],true) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (1431655765,4,[3,4,1,2],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (6148914689804861440,4,[1,4,3,2],true) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (61680,4,[0,3,1],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (93823560602965,4,[3,5,1,2],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (72340172838076673,4,[3,5,4],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (4294901760,5,[0,3,1,2],false) := mkSlice (w := 16) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (217017207094444032,4,[0,5,3],false) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (23925738098196565,4,[5,2,4,1],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (1095216660735,4,[0,5,1,2],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (4222189076152335,5,[0,5,1,4],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (3435973836,5,[2,0,3,4],true) := mkSlice (w := 2) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (14757170082422194176,5,[0,3,2,5],false) := mkSlice (w := 18) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (17361376567555522560,5,[0,5,3,1],false) := mkSlice (w := 20) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (868082074056920076,5,[4,0,3,5],true) := mkSlice (w := 2) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (5787213827046133840,5,[3,5,4,1],false) := mkSlice (w := 4) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (65535,6,[0,3,1,2],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (6148820867675914240,6,[3,2,5,1],false) := mkSlice (w := 16) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (71777214294589695,7,[0,5,4,2,1],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (217020518514230019,6,[5,4,0,3],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (3472328296227680304,6,[5,4,0,3],false) := mkSlice (w := 4) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (361700864190383365,6,[3,1,5,4],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (1085086035472220160,6,[0,1,3,5],false) := mkSlice (w := 16) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (6148914691236517205,8,[3,5,4,2,1],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (1085102592571150095,9,[1,5,4,0,3],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List SliceD := [(71776119077928960,4,[0,5,2,1],false),(771,3,[0,3],false),(16711935,4,[0,4,1,2],false),(1085102592318504960,4,[3,4,1,0],true),(1431655765,4,[3,4,1,2],false),(6148914689804861440,4,[1,4,3,2],true),(61680,4,[0,3,1],false),(93823560602965,4,[3,5,1,2],false),(72340172838076673,4,[3,5,4],false),(4294901760,5,[0,3,1,2],false),(217017207094444032,4,[0,5,3],false),(23925738098196565,4,[5,2,4,1],false),(1095216660735,4,[0,5,1,2],false),(4222189076152335,5,[0,5,1,4],false),(3435973836,5,[2,0,3,4],true),(14757170082422194176,5,[0,3,2,5],false),(17361376567555522560,5,[0,5,3,1],false),(868082074056920076,5,[4,0,3,5],true),(5787213827046133840,5,[3,5,4,1],false),(65535,6,[0,3,1,2],false),(6148820867675914240,6,[3,2,5,1],false),(71777214294589695,7,[0,5,4,2,1],false),(217020518514230019,6,[5,4,0,3],false),(3472328296227680304,6,[5,4,0,3],false),(361700864190383365,6,[3,1,5,4],false),(1085086035472220160,6,[0,1,3,5],false),(6148914691236517205,8,[3,5,4,2,1],false),(1085102592571150095,9,[1,5,4,0,3],false)]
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
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(6,[(1,1,2)]),(7,[]),(7,[(1,0,1)]),(8,[]),(8,[(0,0,2)]),(8,[(2,0,2)]),(8,[(0,1,2)]),(8,[(2,1,2)]),(9,[]),(9,[(2,2,3)]),(9,[(0,2,3)]),(10,[]),(10,[(1,0,1)]),(11,[]),(11,[(1,1,2)]),(12,[]),(12,[(1,0,1)]),(13,[]),(13,[(1,0,1)]),(14,[]),(14,[(3,2,3)]),(14,[(1,1,3)]),(14,[(1,2,3)]),(14,[(1,0,3)]),(15,[]),(15,[(1,0,3)]),(15,[(1,2,3)]),(15,[(1,1,3)]),(16,[]),(16,[(1,0,1)]),(17,[]),(18,[]),(19,[]),(19,[(1,0,1)]),(19,[(2,0,1)]),(19,[(3,0,1)]),(19,[(0,0,1)]),(20,[]),(20,[(3,1,3)]),(20,[(0,1,3)]),(20,[(1,0,2)]),(20,[(2,0,2)]),(20,[(1,0,3)]),(20,[(0,1,3),(2,0,4)]),(20,[(3,0,2)]),(20,[(2,0,3)]),(20,[(3,1,3),(1,2,4)]),(20,[(1,0,3),(3,1,4)]),(20,[(3,0,3)]),(20,[(1,2,3)]),(20,[(2,2,3)]),(21,[]),(21,[(1,0,4)]),(21,[(1,0,4),(3,3,5)]),(21,[(3,0,4)]),(21,[(3,3,4)]),(21,[(3,3,4),(1,0,1)]),(21,[(2,0,1),(3,3,4)]),(21,[(3,3,4),(0,2,4)]),(21,[(1,0,1)]),(21,[(2,0,1)]),(21,[(0,2,4)]),(21,[(3,0,4),(1,1,5)]),(21,[(1,1,4)]),(21,[(1,1,4),(3,3,5)]),(21,[(2,0,1),(1,1,4)]),(21,[(3,1,4)]),(21,[(1,0,1),(3,1,4)]),(21,[(3,2,4),(3,3,4)]),(21,[(3,2,4)]),(22,[]),(23,[]),(23,[(1,0,3)]),(23,[(3,0,3)]),(23,[(1,2,3)]),(23,[(3,2,3)]),(23,[(3,2,3),(1,0,2)]),(23,[(1,0,2)]),(24,[]),(24,[(3,0,2)]),(24,[(1,0,2)]),(24,[(2,0,2)]),(24,[(1,0,1)]),(24,[(1,0,1),(0,3,4)]),(25,[]),(25,[(1,0,2)]),(25,[(3,0,2)]),(25,[(1,0,3)]),(25,[(1,0,3),(1,2,3)]),(25,[(1,2,3)]),(25,[(2,2,3)]),(26,[]),(26,[(1,0,4)]),(26,[(3,3,4)]),(26,[(3,3,4),(1,0,1)]),(26,[(3,3,4),(2,0,1)]),(26,[(1,1,4)]),(26,[(1,1,4),(3,0,5)]),(26,[(1,0,1)]),(26,[(2,0,1)]),(26,[(1,0,4),(1,0,1)]),(26,[(1,0,4),(2,0,1)]),(26,[(1,0,1),(3,4,5)]),(26,[(3,3,4),(3,0,1)]),(26,[(1,0,4),(0,2,5)]),(26,[(2,0,4)]),(26,[(2,1,4)]),(26,[(2,0,1),(2,1,4)]),(26,[(3,0,1)]),(26,[(3,3,4),(0,0,1)]),(26,[(2,1,4),(1,0,5)]),(26,[(0,0,1)]),(26,[(1,0,4),(3,3,5)]),(26,[(1,1,4),(0,2,5)]),(26,[(2,0,1),(2,2,5)]),(26,[(3,0,1),(1,4,5)]),(27,[]),(27,[(1,0,3)]),(27,[(1,0,4)]),(27,[(1,1,4)]),(27,[(1,3,4)]),(27,[(1,3,4),(3,0,1)]),(27,[(1,3,4),(3,1,5),(3,0,1)]),(27,[(1,3,4),(1,0,1)]),(27,[(1,0,4),(3,3,5),(1,3,4)]),(27,[(1,3,4),(1,0,4)]),(27,[(1,0,4),(1,1,3),(1,4,6)]),(27,[(1,3,4),(3,1,5),(1,0,4)]),(27,[(1,3,4),(1,0,4),(0,2,6)]),(27,[(1,0,4),(3,2,5),(1,3,4)]),(27,[(2,0,4),(1,3,4)]),(27,[(2,0,4),(1,1,3),(1,4,6)]),(27,[(1,3,4),(3,1,5),(2,0,4)]),(27,[(1,3,4),(3,0,5)]),(27,[(3,0,2),(1,3,4)]),(27,[(1,3,4),(1,0,1),(0,2,6)]),(27,[(2,2,4),(1,3,5),(1,3,4)]),(27,[(2,2,4),(1,3,4)]),(27,[(1,1,4),(3,3,5),(1,3,4)]),(27,[(1,3,4),(1,1,4)]),(27,[(2,1,4),(1,3,5),(1,3,4)]),(27,[(1,3,4),(3,1,5),(2,1,4),(1,3,7)]),(27,[(2,1,4),(1,3,4)]),(27,[(1,3,4),(3,1,5),(2,1,4)]),(27,[(1,3,4),(0,2,5)]),(27,[(1,3,4),(0,1,5)]),(27,[(1,1,3),(1,4,5)]),(27,[(0,1,2),(1,1,3),(1,4,6)]),(27,[(1,3,4),(3,1,5)]),(27,[(1,3,4),(0,1,2),(1,3,6)]),(27,[(1,3,4),(0,1,2)]),(27,[(3,1,2),(1,0,5),(1,3,4)]),(27,[(3,1,2),(1,3,4)]),(27,[(3,3,4),(1,0,5)]),(27,[(3,3,4),(1,1,5)]),(27,[(0,1,2),(1,3,5),(3,3,4),(1,1,7)]),(27,[(0,1,2),(3,3,4),(1,1,6)]),(27,[(3,3,4),(1,1,3)]),(27,[(1,1,3),(3,4,5),(3,3,4)]),(27,[(3,3,4),(0,1,2),(1,1,3)]),(27,[(3,1,2),(3,3,4),(1,1,3)]),(27,[(3,3,4)]),(27,[(3,3,4),(3,0,1)]),(27,[(3,3,4),(1,0,1)]),(27,[(3,0,2),(3,3,4)]),(27,[(3,3,4),(1,0,1),(0,2,6)]),(27,[(3,3,4),(3,0,1),(1,3,6)]),(27,[(3,3,4),(0,1,2),(1,3,6)]),(27,[(3,3,4),(0,1,2)]),(27,[(3,3,4),(3,1,2),(1,0,6)]),(27,[(3,1,2),(3,3,4)]),(27,[(2,2,3)]),(27,[(2,2,3),(1,0,4)]),(27,[(1,1,3)]),(27,[(1,0,4),(1,1,3)]),(27,[(1,0,4),(1,1,3),(1,1,4)]),(27,[(1,1,3),(3,4,5),(1,0,4)]),(27,[(3,1,2),(1,0,4),(1,1,3)]),(27,[(2,0,4),(1,1,3)]),(27,[(2,0,4),(1,1,3),(1,1,4)]),(27,[(2,0,4),(1,1,3),(3,4,6)]),(27,[(1,1,3),(1,1,4)]),(27,[(2,1,4),(1,1,3)]),(27,[(1,1,3),(0,4,5)]),(27,[(1,1,3),(3,4,5)]),(27,[(1,1,3),(3,4,5),(0,1,2)]),(27,[(3,1,2),(1,1,3),(3,4,6)]),(27,[(0,1,2),(1,1,3)]),(27,[(0,1,2),(1,4,5),(1,1,3)]),(27,[(3,1,2),(1,4,5),(1,1,3)]),(27,[(3,1,2),(1,1,3)]),(27,[(2,1,3),(1,4,5)]),(27,[(2,1,3)]),(27,[(2,1,3),(1,1,4)]),(27,[(3,0,4)]),(27,[(3,0,2)]),(27,[(3,0,1)]),(27,[(1,0,1)]),(27,[(1,0,4),(3,3,5)]),(27,[(2,2,4),(1,3,5),(1,0,4)]),(27,[(2,2,4),(1,0,4)]),(27,[(1,1,4),(3,3,5),(1,0,4)]),(27,[(1,0,4),(1,1,4)]),(27,[(3,1,2),(1,0,4),(1,1,4)]),(27,[(1,0,4),(0,2,5)]),(27,[(1,0,4),(3,2,5)]),(27,[(3,1,2),(1,3,5),(1,0,4)]),(27,[(3,1,2),(1,4,5),(1,0,4)]),(27,[(3,1,2),(1,0,4)]),(27,[(2,0,4)]),(27,[(2,0,4),(1,1,4),(3,3,6)]),(27,[(2,0,4),(1,1,4)]),(27,[(3,0,4),(1,3,5)]),(27,[(1,0,1),(0,2,5)]),(27,[(3,0,1),(1,3,5)]),(27,[(3,0,1),(1,4,5)]),(27,[(0,2,4),(1,3,5)]),(27,[(0,2,4)]),(27,[(0,2,4),(1,0,5)]),(27,[(2,2,4),(1,3,5)]),(27,[(2,2,4)]),(27,[(0,1,4),(1,3,5)]),(27,[(0,1,4)]),(27,[(0,1,4),(1,0,5)]),(27,[(1,1,4),(3,3,5)]),(27,[(1,1,4),(3,3,5),(0,1,2)]),(27,[(3,1,2),(1,1,4),(3,3,6)]),(27,[(0,1,2),(1,3,5),(1,1,4)]),(27,[(0,1,2),(1,1,4)]),(27,[(3,1,2),(1,3,5),(1,1,4)]),(27,[(3,1,2),(1,1,4)]),(27,[(3,1,4),(1,3,5)]),(27,[(3,1,4),(1,0,5)]),(27,[(3,1,4),(2,2,5)]),(27,[(3,1,4)]),(27,[(2,1,4),(1,3,5)]),(27,[(2,1,4)]),(27,[(0,1,2),(1,3,5)]),(27,[(0,1,2)]),(27,[(0,1,2),(1,4,5)]),(27,[(3,1,2),(1,3,5)]),(27,[(3,1,2),(1,0,5)]),(27,[(3,1,2),(1,4,5)]),(27,[(3,1,2)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,3,5,8,10,12,19,21,24,26,28,32,34,35,36,37,40,42,44,48,49,52],[0,4,6,7,11,13,14,16,18,20,23,25,27,29,30,38,39,41,43,45,46,47,50,51,54,56,57,58,60,61])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,8,32,256,1024,4096,524288,2097152,16777216,67108864,268435456,4294967296,17179869184,34359738368,68719476736,137438953472,1099511627776,4398046511104,17592186044416,281474976710656,562949953421312,4503599627370496]
def stop_QM : List Nat := [1,16,64,128,2048,8192,16384,65536,262144,1048576,8388608,33554432,134217728,536870912,1073741824,274877906944,549755813888,2199023255552,8796093022208,35184372088832,70368744177664,140737488355328,1125899906842624,2251799813685248,18014398509481984,72057594037927936,144115188075855872,288230376151711744,1152921504606846976,2305843009213693952]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 251 251 1073741823 23 30 1073741824 (ofL [1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1073741823]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_P : List (List Nat) := [[1,10,26,0,3,2,15,39,18,6,44,4,5,24,20,40],[31,77,8,58,37,22,45,38,62,47,66,78,105,35,85,42],[99,101,98,126,123,61,48,63,91,59,41,100,23,70,51,103],[16,81,106,115,251,86,253,262,280,252,269,28,271,273,281,284],[285,296,87,113,32,125,259,263,266,272,286,102,254,258,267,268],[270,274,275,276,278,283,291,295,82,404,73,180,256,96,282,287],[289,293,49,305,306,405,191,127,255,257,260,261,264,265,279,288],[290,292,60,110,298,300,301,302,68,311,316,362,366,397,400,406],[423,427,512,76,164,84,11,297,299,303,304,313,326,327,328,333],[340,343,350,363,364,365,367,368,369,371,374,375,376,382,384,389],[398,403,424,426,429,430,431,432,433,434,435,439,440,444,19,277],[294,46,131,307,309,310,315,317,319,320,12,329,339,351,361,74],[370,373,377,378,379,381,383,392,393,394,399,401,408,409,412,413],[414,418,422,428,437,442,443,445,446,447,454,455,468,472,481,482],[483,486,155,168,241,9,29,104,107,111,308,312,314,321,324,325],[71,330,334,335,338,341,342,344,345,346,348,349,352,356,357,358],[359,372,380,387,388,395,402,407,411,416,419]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_4 : List (List Nat) := [[w6,w58,w3,w1,w46],[w0,w137,w2,w11,w8],[w0,w137,w2,w29,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 3 = stop_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_0 : List (List Nat) := [[w16,w6,w38,w0,w1,w2],[w102,w6,w3,w0,w1,w2],[w16,w6,w58,w3,w1,w2],[w6,w3,w0,w1,w46,w10],[w22,w18,w1,w7,w41,w5],[w103,w3,w4,w1,w59,w5],[w93,w103,w3,w4,w1,w5],[w16,w138,w0,w4,w1,w2],[w102,w3,w18,w0,w1,w2],[w58,w3,w0,w4,w1,w46]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 5 [2634668496]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_1 : List (List Nat) := [[w3,w0,w1,w7,w256,w5],[w6,w0,w1,w2,w11,w64],[w6,w0,w1,w2,w80,w9],[w18,w0,w1,w2,w80,w9],[w6,w0,w1,w2,w104,w9],[w6,w0,w1,w13,w52,w9],[w139,w0,w4,w2,w13,w5],[w0,w1,w13,w49,w9,w10],[w43,w0,w1,w13,w49,w9],[w30,w6,w3,w0,w14,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 5 [396036]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_2 : List (List Nat) := [[w139,w6,w3,w0,w2,w5],[w22,w0,w4,w1,w186,w9],[w6,w0,w1,w11,w20,w8],[w6,w0,w39,w2,w11,w8],[w34,w6,w0,w2,w11,w8],[w187,w6,w3,w0,w1,w8],[w0,w1,w257,w2,w11,w5],[w6,w0,w39,w2,w29,w5],[w81,w3,w18,w15,w2,w5],[w0,w4,w1,w36,w11,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_3 : List (List Nat) := [[w0,w4,w1,w36,w11,w82],[w0,w4,w39,w36,w11,w5],[w34,w0,w4,w36,w11,w5],[w28,w0,w4,w39,w11,w8],[w28,w34,w0,w4,w11,w8],[w0,w4,w258,w1,w11,w5],[w28,w0,w4,w39,w29,w5],[w259,w0,w4,w1,w11,w5],[w34,w0,w4,w11,w20,w8],[w18,w0,w39,w2,w11,w8],[w0,w4,w39,w11,w67,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 4 [63736700672]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_4 : List (List Nat) := [[w34,w18,w0,w2,w11,w8],[w34,w0,w4,w11,w67,w8],[w0,w1,w137,w2,w11,w5],[w18,w0,w39,w2,w29,w5],[w0,w4,w39,w67,w29,w5],[w260,w0,w4,w2,w29,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 3 [12447165]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5 : List (List Nat) := ((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ (stop_d_5_3 ++ stop_d_5_4)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 (LevelN_append stop_l_5_3 stop_l_5_4)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 47 = stop_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_0 : List (List Nat) := [[w105,w0,w23,w4,w1,w2,w5],[w140,w3,w0,w4,w51,w2,w8],[w25,w3,w0,w4,w51,w2,w141],[w6,w142,w0,w1,w7,w2,w5],[w6,w3,w0,w1,w143,w7,w5],[w6,w3,w0,w1,w7,w261,w5],[w16,w6,w3,w0,w1,w2,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 5 [11858400]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_1 : List (List Nat) := [[w6,w3,w0,w1,w7,w144,w5],[w6,w3,w0,w1,w262,w2,w5],[w263,w6,w3,w0,w1,w2,w5],[w16,w6,w3,w0,w107,w1,w2],[w6,w22,w0,w1,w7,w2,w5],[w6,w3,w0,w1,w7,w41,w5],[w3,w0,w264,w1,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 5 [3035684896]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_2 : List (List Nat) := [[w6,w3,w0,w1,w7,w59,w5],[w265,w3,w0,w1,w7,w2,w5],[w16,w6,w3,w0,w1,w2,w24],[w6,w3,w0,w1,w7,w47,w5],[w6,w3,w0,w1,w68,w2,w5],[w6,w3,w145,w0,w1,w2,w5],[w16,w6,w53,w3,w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 7 [4398608604928]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_3 : List (List Nat) := [[w6,w78,w0,w1,w7,w2,w5],[w6,w27,w0,w1,w7,w2,w5],[w16,w6,w3,w0,w1,w2,w8],[w6,w38,w0,w1,w7,w2,w5],[w16,w60,w6,w3,w0,w1,w2],[w266,w3,w0,w1,w7,w2,w5],[w6,w3,w0,w1,w83,w2,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 7 [16297740587744]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_4 : List (List Nat) := [[w6,w58,w3,w1,w7,w2,w5],[w16,w6,w3,w0,w1,w2,w10],[w6,w27,w0,w1,w2,w5,w10],[w6,w3,w188,w1,w2,w5,w10],[w6,w58,w3,w1,w2,w5,w10],[w17,w6,w3,w0,w2,w5,w10],[w6,w3,w0,w1,w14,w2,w10],[w19,w6,w3,w0,w1,w2,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 13 [2359044029570743250,40]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_5 : List (List Nat) := [[w6,w3,w0,w1,w7,w46,w5],[w16,w84,w6,w3,w0,w1,w2],[w16,w6,w3,w0,w1,w146,w5],[w16,w6,w3,w0,w1,w46,w5],[w3,w0,w1,w7,w2,w147,w5],[w6,w0,w1,w7,w2,w11,w5],[w6,w3,w0,w1,w2,w29,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 10 [3103534339278569759,0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_6 : List (List Nat) := [[w108,w6,w3,w0,w1,w2,w5],[w33,w22,w0,w1,w7,w2,w5],[w22,w0,w4,w1,w7,w41,w5],[w32,w22,w0,w4,w1,w7,w5],[w22,w0,w4,w1,w2,w5,w10],[w16,w22,w0,w4,w1,w2,w5],[w33,w3,w0,w1,w7,w41,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 8 [1445075201028501984]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_7 : List (List Nat) := [[w32,w33,w3,w0,w1,w7,w5],[w33,w3,w0,w1,w2,w5,w10],[w16,w33,w3,w0,w1,w2,w5],[w189,w0,w4,w1,w7,w2,w5],[w65,w0,w4,w1,w2,w5,w10],[w16,w65,w0,w4,w1,w2,w5],[w22,w85,w4,w1,w31,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 7 [198688]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_8 : List (List Nat) := [[w103,w3,w4,w1,w31,w2,w5],[w103,w3,w4,w1,w2,w5],[w3,w85,w4,w1,w59,w31,w5],[w93,w3,w85,w4,w1,w31,w5],[w69,w22,w0,w1,w7,w2,w5],[w22,w0,w4,w1,w7,w59,w5],[w93,w22,w0,w4,w1,w7,w5],[w3,w18,w0,w1,w7,w59,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 9 [11398350064818779857,48]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_9 : List (List Nat) := [[w3,w0,w190,w1,w7,w59,w5],[w69,w3,w0,w1,w7,w59,w5],[w93,w69,w3,w0,w1,w7,w5],[w69,w3,w0,w1,w2,w5,w10],[w16,w69,w3,w0,w1,w2,w5],[w3,w0,w4,w1,w31,w46,w5],[w3,w0,w4,w1,w7,w267,w109]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 12 [1131105558813473]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_10 : List (List Nat) := [[w268,w3,w0,w4,w1,w7,w109],[w94,w58,w3,w4,w1,w2,w5],[w3,w0,w191,w1,w2,w5,w10],[w35,w3,w0,w1,w7,w47,w5],[w54,w35,w3,w0,w1,w7,w5],[w138,w0,w4,w1,w7,w2,w5],[w16,w148,w3,w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 5 [9110167348]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_11 : List (List Nat) := [[w3,w0,w4,w1,w7,w46,w24],[w16,w192,w3,w0,w4,w1,w2],[w108,w3,w0,w4,w1,w2,w24],[w193,w0,w4,w1,w7,w2,w5],[w16,w3,w0,w4,w1,w95,w2],[w16,w3,w0,w4,w1,w68,w2],[w3,w18,w0,w1,w68,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 12 [21110829447315972]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_12 : List (List Nat) := [[w3,w18,w145,w0,w1,w2,w5],[w16,w194,w3,w0,w4,w1,w2],[w16,w53,w3,w0,w4,w1,w146],[w19,w27,w0,w4,w1,w7,w2],[w16,w61,w3,w0,w4,w1,w2],[w0,w4,w1,w7,w2,w11,w8],[w16,w38,w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 12 [1004306787193586868,40265]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_13 : List (List Nat) := [[w16,w3,w0,w149,w4,w1,w2],[w3,w269,w0,w1,w7,w2,w5],[w3,w18,w0,w1,w83,w2,w10],[w102,w3,w0,w4,w1,w2,w10],[w102,w3,w0,w4,w1,w2],[w17,w27,w0,w4,w7,w2,w5],[w16,w58,w3,w0,w4,w1,w2],[w3,w0,w4,w1,w46,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 22 [18364289158185279232,4907546228878458354,1191066358202655]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_14 : List (List Nat) := [[w3,w0,w270,w1,w2,w5,w10],[w195,w3,w0,w4,w1,w2,w10],[w3,w18,w110,w1,w7,w2,w5],[w3,w18,w0,w1,w7,w46,w5],[w16,w3,w0,w196,w4,w1,w2],[w16,w84,w3,w18,w0,w1,w2],[w3,w0,w110,w4,w1,w46,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 15 [1004497261809627316,76563529]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_15 : List (List Nat) := [[w16,w271,w3,w0,w1,w2,w5],[w3,w18,w0,w1,w2,w29,w5],[w108,w3,w18,w0,w1,w2,w5],[w6,w3,w0,w1,w14,w2,w64],[w19,w6,w3,w0,w1,w2,w64],[w0,w4,w1,w2,w11,w64],[w17,w6,w12,w0,w2,w5,w9],[w6,w12,w0,w1,w14,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 22 [3030351683877210459,49792122461334477,790288]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_16 : List (List Nat) := [[w19,w6,w12,w0,w1,w2,w9],[w35,w12,w0,w1,w2,w5,w9],[w40,w55,w12,w4,w1,w2,w9],[w40,w17,w12,w0,w4,w2,w9],[w111,w12,w0,w1,w2,w5,w9],[w150,w12,w0,w4,w2,w5,w9],[w12,w0,w4,w197,w2,w5,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 3 [57437]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_17 : List (List Nat) := [[w86,w17,w12,w0,w4,w2,w5],[w12,w0,w96,w1,w2,w5,w9],[w19,w17,w12,w0,w4,w2,w9],[w0,w4,w1,w2,w80,w9],[w12,w0,w1,w2,w49,w9],[w6,w12,w3,w0,w1,w144,w5],[w6,w3,w0,w272,w1,w2,w5],[w6,w12,w0,w198,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 19 [6124907983241736368,3037790294]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_18 : List (List Nat) := [[w6,w12,w3,w0,w1,w47,w5],[w6,w151,w3,w0,w1,w2,w5],[w6,w12,w87,w0,w1,w2,w5],[w12,w3,w0,w1,w2,w147,w5],[w6,w3,w0,w1,w2,w80,w5],[w6,w12,w0,w1,w2,w11,w5],[w35,w12,w3,w0,w1,w47,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 8 [14087591038720]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_19 : List (List Nat) := [[w54,w35,w12,w3,w0,w1,w5],[w151,w3,w18,w0,w1,w2,w5],[w3,w18,w0,w1,w2,w80,w5],[w6,w0,w1,w2,w13,w9,w8],[w6,w0,w1,w14,w13,w9],[w0,w4,w44,w2,w13,w9,w8],[w17,w0,w4,w2,w13,w9,w8],[w0,w4,w1,w2,w104,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 31 [1432184195416932096,16092974477118082816,7472105053494491936,185489334]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_20 : List (List Nat) := [[w0,w4,w44,w2,w13,w5,w10],[w0,w4,w1,w14,w13,w9,w10],[w43,w17,w0,w4,w2,w13,w5],[w43,w0,w4,w1,w14,w13,w9],[w0,w1,w13,w49,w9],[w0,w4,w1,w13,w52,w9],[w6,w3,w0,w1,w2,w5,w199],[w200,w6,w3,w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 72 [3601684206860317173,6917792914474862315,792650027360126896,15284947796025370235,12722915653205950655,4223211545103856,13236273574932101520,16822449]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_21 : List (List Nat) := [[w30,w6,w3,w0,w2,w5,w8],[w25,w30,w6,w3,w0,w2,w5],[w30,w6,w3,w0,w1,w14,w5],[w6,w3,w0,w1,w14,w13,w8],[w112,w6,w3,w0,w1,w2,w8],[w6,w3,w0,w1,w2,w104,w5],[w6,w3,w0,w1,w2,w201,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 8 [161994481174335984]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_22 : List (List Nat) := [[w6,w3,w0,w1,w13,w52,w5],[w30,w3,w0,w4,w1,w14,w8],[w30,w3,w0,w4,w14,w8],[w6,w142,w0,w1,w2,w5,w9],[w152,w6,w3,w0,w1,w2,w9],[w6,w3,w0,w1,w273,w2,w5],[w274,w6,w3,w0,w1,w2,w5],[w6,w3,w0,w1,w2,w9,w202]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 18 [2520520090280213775,4788606773605663]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_23 : List (List Nat) := [[w6,w3,w0,w1,w2,w5,w275],[w6,w276,w3,w0,w1,w2,w5],[w6,w27,w0,w1,w2,w5,w9],[w17,w6,w3,w0,w2,w5,w8],[w6,w27,w0,w1,w2,w9,w8],[w6,w3,w0,w44,w2,w9,w8],[w17,w6,w3,w0,w2,w9,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 4 [32]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_24 : List (List Nat) := [[w6,w70,w0,w1,w2,w5,w9],[w25,w17,w6,w3,w0,w2,w5],[w6,w3,w0,w44,w2,w5,w10],[w43,w17,w6,w3,w0,w2,w5],[w17,w6,w38,w0,w1,w2,w5],[w17,w6,w3,w0,w1,w14,w2],[w19,w17,w6,w3,w0,w1,w2],[w6,w3,w0,w1,w2,w52,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 7 [58810682494218928]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_25 : List (List Nat) := [[w6,w3,w0,w1,w71,w2,w9],[w22,w0,w4,w1,w2,w153,w9],[w22,w0,w4,w1,w2,w9,w8],[w17,w22,w0,w4,w1,w2,w5],[w19,w22,w0,w4,w1,w2,w9],[w33,w3,w0,w1,w2,w9,w8],[w17,w33,w3,w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 5 [1106161]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_26 : List (List Nat) := [[w3,w0,w4,w1,w203,w2,w8],[w97,w17,w3,w0,w4,w1,w2],[w65,w0,w4,w1,w2,w9,w8],[w17,w65,w0,w4,w1,w2,w5],[w3,w0,w4,w1,w204,w2,w8],[w19,w3,w0,w205,w4,w1,w2],[w194,w3,w0,w4,w1,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 3 [2896]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_27 : List (List Nat) := [[w3,w277,w0,w4,w1,w2,w9],[w17,w35,w3,w0,w1,w2,w5],[w278,w3,w4,w1,w2,w5],[w279,w3,w0,w4,w1,w2,w5],[w3,w0,w280,w4,w1,w2,w5],[w111,w3,w0,w44,w1,w2,w5],[w17,w111,w3,w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 3 [64]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_28 : List (List Nat) := [[w281,w3,w0,w4,w1,w2,w5],[w3,w0,w4,w282,w1,w2,w5],[w3,w0,w96,w1,w2,w9,w8],[w3,w0,w96,w1,w2,w5,w10],[w43,w3,w0,w96,w1,w2,w5],[w3,w0,w283,w4,w1,w2,w9],[w3,w0,w154,w1,w2,w9,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 4 [5266187]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_29 : List (List Nat) := [[w139,w3,w0,w4,w2,w5],[w3,w0,w1,w2,w49,w9,w10],[w43,w3,w0,w1,w2,w49,w9],[w17,w38,w18,w0,w1,w2,w5],[w17,w284,w3,w0,w1,w2,w5],[w6,w3,w155,w0,w1,w2,w8],[w3,w155,w18,w0,w1,w2,w8],[w6,w3,w0,w1,w2,w5,w285]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 16 [6061582263809865211,8838992775947]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_30 : List (List Nat) := [[w156,w6,w3,w0,w1,w5,w8],[w152,w6,w3,w0,w1,w2,w8],[w6,w12,w3,w0,w1,w143,w5],[w25,w156,w6,w3,w0,w1,w5],[w6,w3,w286,w0,w1,w2,w5],[w287,w6,w3,w0,w1,w2,w5],[w6,w288,w3,w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 4 [32992]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_31 : List (List Nat) := [[w289,w6,w3,w0,w1,w2,w5],[w6,w290,w3,w0,w1,w2,w5],[w157,w6,w3,w0,w1,w2,w5],[w6,w158,w3,w0,w1,w2,w5],[w6,w3,w0,w1,w14,w20,w8],[w113,w6,w3,w0,w1,w2,w8],[w6,w0,w1,w11,w20,w5],[w291,w6,w3,w0,w1,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31 : LevelN true stop_T 6 stop_d_6_31 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 7 [2265293393664]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_32 : List (List Nat) := [[w6,w27,w3,w0,w1,w14,w2],[w19,w6,w27,w3,w0,w1,w2],[w6,w3,w0,w1,w2,w11,w8],[w6,w0,w1,w2,w11,w8],[w159,w6,w3,w0,w1,w2,w8],[w6,w3,w0,w1,w14,w8,w114],[w6,w3,w88,w0,w1,w2,w8],[w19,w115,w6,w3,w0,w1,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_32 : LevelN true stop_T 6 stop_d_6_32 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 10 [2163732651475792864,8517663]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_33 : List (List Nat) := [[w6,w38,w0,w1,w2,w5,w10],[w34,w6,w3,w0,w1,w2,w5],[w6,w0,w39,w1,w2,w11,w5],[w6,w0,w1,w2,w11,w29,w5],[w89,w6,w0,w1,w2,w11,w5],[w34,w6,w0,w1,w2,w11,w5],[w6,w160,w3,w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_33 : LevelN true stop_T 6 stop_d_6_33 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 20 [13476406297040559392,923340805091856880,1823]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_34 : List (List Nat) := [[w81,w6,w3,w0,w1,w2,w5],[w6,w105,w3,w0,w1,w2,w5],[w22,w3,w18,w1,w41,w5],[w22,w3,w0,w4,w1,w186,w5],[w292,w33,w3,w0,w1,w41,w5],[w33,w27,w3,w0,w1,w2,w5],[w81,w3,w0,w4,w15,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_34 : LevelN true stop_T 6 stop_d_6_34 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 27 [13380801814188497698,12836866124714857209,4543585745947179449,3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_35 : List (List Nat) := [[w37,w3,w161,w4,w1,w2,w5],[w81,w66,w3,w0,w4,w2,w5],[w3,w0,w4,w1,w36,w14,w8],[w3,w0,w4,w1,w36,w14,w82],[w3,w0,w4,w1,w14,w82],[w0,w4,w1,w36,w11,w5],[w28,w0,w4,w1,w11,w8],[w28,w0,w4,w39,w1,w11,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_35 : LevelN true stop_T 6 stop_d_6_35 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 41 [16148571270547440605,17356206604803769139,5833304107826470960,17339017046164180736,266050]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_36 : List (List Nat) := [[w28,w0,w4,w1,w11,w29,w5],[w89,w28,w0,w4,w1,w11,w5],[w28,w34,w0,w4,w1,w11,w5],[w293,w3,w0,w4,w1,w5],[w157,w3,w18,w0,w1,w2,w5],[w158,w3,w18,w0,w1,w2,w5],[w0,w4,w1,w11,w20,w8],[w0,w4,w1,w11,w20,w29,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_36 : LevelN true stop_T 6 stop_d_6_36 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 29 [18023140383977123616,18397449669757121360,16164252050070941472,1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_37 : List (List Nat) := [[w34,w0,w4,w1,w11,w20,w5],[w3,w0,w154,w1,w2,w5,w10],[w0,w4,w1,w2,w11,w8,w10],[w195,w3,w0,w4,w1,w2,w8],[w294,w3,w4,w1,w2,w5],[w0,w4,w39,w2,w11,w8],[w0,w4,w1,w2,w11,w29,w8],[w34,w0,w4,w1,w2,w11,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_37 : LevelN true stop_T 6 stop_d_6_37 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 24 [6152468216981181173,12746783101155545003,99709057283408]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_38 : List (List Nat) := [[w34,w0,w4,w2,w11,w8],[w3,w295,w0,w4,w1,w2,w8],[w159,w3,w18,w0,w1,w2,w8],[w187,w3,w0,w4,w1,w8],[w296,w3,w70,w0,w1,w2,w5],[w38,w18,w0,w1,w2,w5,w10],[w16,w38,w0,w4,w1,w2,w10],[w34,w3,w18,w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_38 : LevelN true stop_T 6 stop_d_6_38 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 21 [5835169171209388117,17296108730092025391,4933901]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_39 : List (List Nat) := [[w18,w0,w39,w1,w2,w11,w5],[w0,w4,w39,w1,w11,w67,w5],[w0,w4,w39,w2,w29,w5],[w18,w0,w1,w2,w11,w29,w5],[w0,w4,w1,w11,w67,w29,w5],[w89,w18,w0,w1,w2,w11,w5],[w89,w0,w4,w1,w11,w67,w5],[w34,w18,w0,w1,w2,w11,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_39 : LevelN true stop_T 6 stop_d_6_39 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 50 [468094058242377087,651067086760836127,6165986577906798346,17358415995132456827,17304535732621272516,1058504422728929549,1599]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_40 : List (List Nat) := [[w34,w0,w4,w1,w11,w67,w5],[w160,w3,w18,w0,w1,w2,w5],[w81,w3,w18,w0,w1,w2,w5],[w105,w3,w18,w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_40 : LevelN true stop_T 6 stop_d_6_40 := levelStep_fast (nl := 47) (nx := stop_x_5) (decHints stop_P 4 [36959791]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6 : List (List Nat) := (((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ (stop_d_6_3 ++ stop_d_6_4))) ++ ((stop_d_6_5 ++ stop_d_6_6) ++ (stop_d_6_7 ++ (stop_d_6_8 ++ stop_d_6_9)))) ++ (((stop_d_6_10 ++ stop_d_6_11) ++ (stop_d_6_12 ++ (stop_d_6_13 ++ stop_d_6_14))) ++ ((stop_d_6_15 ++ stop_d_6_16) ++ (stop_d_6_17 ++ (stop_d_6_18 ++ stop_d_6_19))))) ++ ((((stop_d_6_20 ++ stop_d_6_21) ++ (stop_d_6_22 ++ (stop_d_6_23 ++ stop_d_6_24))) ++ ((stop_d_6_25 ++ stop_d_6_26) ++ (stop_d_6_27 ++ (stop_d_6_28 ++ stop_d_6_29)))) ++ (((stop_d_6_30 ++ stop_d_6_31) ++ (stop_d_6_32 ++ (stop_d_6_33 ++ stop_d_6_34))) ++ ((stop_d_6_35 ++ (stop_d_6_36 ++ stop_d_6_37)) ++ (stop_d_6_38 ++ (stop_d_6_39 ++ stop_d_6_40))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 stop_l_6_4))) (LevelN_append (LevelN_append stop_l_6_5 stop_l_6_6) (LevelN_append stop_l_6_7 (LevelN_append stop_l_6_8 stop_l_6_9)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_10 stop_l_6_11) (LevelN_append stop_l_6_12 (LevelN_append stop_l_6_13 stop_l_6_14))) (LevelN_append (LevelN_append stop_l_6_15 stop_l_6_16) (LevelN_append stop_l_6_17 (LevelN_append stop_l_6_18 stop_l_6_19))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_20 stop_l_6_21) (LevelN_append stop_l_6_22 (LevelN_append stop_l_6_23 stop_l_6_24))) (LevelN_append (LevelN_append stop_l_6_25 stop_l_6_26) (LevelN_append stop_l_6_27 (LevelN_append stop_l_6_28 stop_l_6_29)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_30 stop_l_6_31) (LevelN_append stop_l_6_32 (LevelN_append stop_l_6_33 stop_l_6_34))) (LevelN_append (LevelN_append stop_l_6_35 (LevelN_append stop_l_6_36 stop_l_6_37)) (LevelN_append stop_l_6_38 (LevelN_append stop_l_6_39 stop_l_6_40))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 301 = stop_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_0 : List (List Nat) := [[w37,w3,w23,w4,w1,w2,w5,w8],[w116,w3,w0,w1,w2,w5,w8],[w25,w116,w3,w0,w1,w2,w5],[w3,w0,w4,w1,w2,w5,w297],[w117,w21,w3,w0,w4,w1,w2,w5],[w117,w3,w0,w4,w1,w2,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 106 [13937542898964759888,689297531549647366,4540175013055011081,11050592408025833495,1948215792211804048,4662140687511388340,289393883635516420,18067394182660867,8260]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_1 : List (List Nat) := [[w19,w117,w3,w0,w4,w1,w2,w5],[w150,w3,w0,w4,w1,w2,w5],[w19,w3,w0,w23,w4,w1,w2,w8],[w3,w0,w23,w4,w1,w162,w5],[w3,w0,w23,w4,w1,w71,w2,w5],[w3,w0,w4,w1,w51,w2,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 80 [3508870358394736736,12624786037865187728,5262556375864756988,1215690541417738242,1005157084966104587,15064192071785245873,135179099170019593]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_2 : List (List Nat) := [[w3,w0,w4,w51,w2,w5,w8],[w25,w3,w0,w4,w51,w2,w5],[w3,w0,w4,w1,w51,w2,w5,w141],[w3,w0,w4,w1,w2,w5,w141],[w140,w3,w0,w4,w1,w51,w2,w5],[w140,w3,w0,w4,w1,w2,w5],[w25,w3,w0,w4,w1,w2,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 90 [1069007717733961135,12415873095621913742,53199582851154144,328201696608288772,354955356079850318,3459659529171190195,289385980287517488,8448913704879182]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_3 : List (List Nat) := [[w3,w298,w4,w1,w15,w2,w5],[w42,w3,w4,w1,w15,w2,w5,w8],[w42,w3,w4,w1,w41,w15,w5],[w32,w42,w3,w4,w1,w15,w5],[w3,w299,w0,w4,w1,w2,w5],[w300,w3,w0,w4,w1,w2,w5],[w42,w3,w207,w4,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 112 [13380197997673165627,12745222474805805603,580403867418079754,1045576747975839360,3954395828268978178,22764498661344000,229123929764147205,3674966992915476528,537594624]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_4 : List (List Nat) := [[w6,w3,w0,w1,w118,w7,w2,w5],[w6,w3,w0,w1,w7,w301,w2,w5],[w6,w3,w0,w302,w1,w7,w2,w5],[w6,w3,w0,w163,w1,w7,w2,w5],[w6,w3,w0,w1,w7,w2,w5,w106],[w6,w3,w0,w107,w1,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 40 [3391228188655464491,13480100591008684989,13380444015493644699,1094105393722957577,63]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_5 : List (List Nat) := [[w6,w3,w0,w1,w7,w15,w2,w5],[w6,w3,w0,w1,w7,w31,w2,w5],[w6,w72,w3,w0,w1,w7,w2,w5],[w6,w56,w3,w0,w1,w7,w2,w5],[w6,w3,w0,w1,w7,w2,w5,w24],[w6,w53,w3,w0,w1,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 49 [17298609850465463083,2589589700717034432,17872542264053272507,12979094988405082125,145556715736665595,271]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_6 : List (List Nat) := [[w21,w6,w3,w0,w1,w7,w2,w5],[w6,w3,w0,w1,w7,w2,w5,w8],[w60,w6,w3,w0,w1,w7,w2,w5],[w6,w3,w0,w1,w164,w7,w2,w5],[w98,w6,w3,w0,w1,w7,w2,w5],[w6,w3,w0,w1,w83,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 39 [2373820019525033487,7782626907060724208,1476912089882745616,657246251129749007]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_7 : List (List Nat) := [[w6,w3,w0,w1,w7,w2,w5,w10],[w6,w3,w0,w1,w2,w5,w10],[w16,w6,w3,w0,w1,w7,w2,w5],[w16,w6,w3,w0,w1,w2,w5],[w84,w6,w3,w0,w1,w7,w2,w5],[w6,w3,w0,w1,w7,w14,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 96 [15645368711266832332,7839866017599734797,17483521318886245135,17872551679676911491,15006239437182000385,197507514490700797,17359215954463031840,287719397128994899,139645690722664671,14348329831908832031,100189363341559494,88993875621423]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_8 : List (List Nat) := [[w19,w6,w3,w0,w1,w7,w2,w5],[w22,w0,w4,w1,w7,w15,w2,w5],[w22,w0,w4,w1,w7,w2,w5],[w33,w3,w0,w1,w7,w15,w2,w5],[w33,w3,w0,w1,w7,w2,w5],[w3,w0,w4,w1,w15,w2,w5,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 92 [8642690324094584272,4345798754379462642,4309232291426808156,12766531735681841954,4539959044189846717,1227715863561483258,9800134063949001003,10660512559439560448,13741815342890844383,11550788]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_9 : List (List Nat) := [[w16,w3,w0,w4,w1,w15,w2,w5],[w3,w0,w4,w1,w7,w41,w15,w5],[w3,w0,w4,w1,w7,w41,w5],[w32,w3,w0,w4,w1,w7,w15,w5],[w3,w0,w4,w1,w7,w2,w5,w119],[w97,w3,w0,w4,w1,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 86 [15344242496629113872,5425646497750745311,2339635356899147071,8908255443058917599,8650835350144237483,556116527343078415,8283439452068535131,14199271868260664570,4668859863133227839,1137999002403904]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_10 : List (List Nat) := [[w65,w0,w4,w1,w7,w2,w5],[w3,w0,w4,w1,w7,w2,w5,w165],[w37,w72,w3,w4,w1,w2,w5],[w37,w3,w0,w4,w1,w2,w5,w10],[w16,w37,w3,w0,w4,w1,w2,w5],[w3,w0,w4,w1,w7,w2,w5,w303]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 69 [4251680704331526449,4901052394150822369,12695993756180128944,17439065547662884883,13343893034733971469,19144745869593409]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_11 : List (List Nat) := [[w3,w85,w4,w1,w31,w2,w5],[w3,w85,w0,w4,w1,w2,w5,w10],[w22,w0,w4,w1,w7,w31,w2,w5],[w3,w18,w0,w1,w7,w31,w2,w5],[w3,w0,w190,w1,w7,w31,w2,w5],[w69,w3,w0,w1,w7,w31,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 46 [1255687908567910385,17560247366544783999,17834003768611487607,1693186314779828688,13770970683392662706,63927790014113488]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_12 : List (List Nat) := [[w69,w3,w0,w1,w7,w2,w5],[w3,w0,w4,w1,w164,w31,w2,w5],[w98,w3,w0,w4,w1,w31,w2,w5],[w3,w0,w4,w1,w31,w2,w5,w10],[w16,w3,w0,w4,w1,w31,w2,w5],[w3,w0,w4,w1,w7,w59,w31,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 73 [14660327066497038609,11050526789315204927,7859520810152099199,17591504321588036353,6561186192344959959,13023367682065756863,5748844096122717684,2571]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_13 : List (List Nat) := [[w3,w0,w4,w1,w7,w59,w5],[w93,w3,w0,w4,w1,w7,w31,w5],[w3,w0,w4,w1,w7,w2,w5,w304],[w305,w3,w0,w4,w1,w7,w2,w5],[w3,w0,w4,w1,w7,w2,w5,w109],[w3,w0,w4,w1,w7,w2,w109]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 86 [2592805711465130875,13092099887402590240,16425119644919312389,17940087130814746098,1487507577858994676,13423827787303625728,1531469155681639185,9800309637919080705,234714001814078464]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_14 : List (List Nat) := [[w3,w0,w4,w1,w7,w306,w2],[w94,w72,w3,w4,w1,w2,w5],[w94,w3,w0,w4,w1,w2,w5,w10],[w16,w94,w3,w0,w4,w1,w2,w5],[w3,w0,w191,w1,w7,w2,w5],[w3,w0,w4,w1,w7,w2,w5,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 82 [10380814806529651979,459372336085928848,1418937008018420657,17314937610616633391,5425818164433814075,12948166554645369777,5474569230748848531,1094957371]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_15 : List (List Nat) := [[w98,w72,w3,w0,w4,w1,w2,w5],[w72,w3,w0,w4,w1,w2,w5,w10],[w3,w0,w4,w1,w7,w135,w2,w5],[w3,w0,w4,w1,w7,w308,w2,w5],[w3,w0,w166,w1,w7,w2,w5],[w3,w0,w4,w1,w136,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 55 [770414898705929944,13020042498364407985,76819268497814709,38289082497434114,194066672274251]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_16 : List (List Nat) := [[w3,w0,w4,w1,w7,w309,w2,w5],[w3,w0,w4,w1,w7,w120,w2,w5],[w3,w0,w4,w1,w7,w167,w2,w5],[w3,w0,w4,w1,w167,w2,w5],[w310,w3,w0,w4,w1,w2,w5],[w35,w3,w0,w1,w7,w2,w5,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 78 [5767721387448892331,1229008486822621365,229695725293801488,689051911270171712,5814221886581836563,17392624959931421963,37]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_17 : List (List Nat) := [[w35,w3,w0,w1,w7,w2,w5],[w148,w3,w0,w4,w1,w7,w2,w5],[w3,w0,w4,w1,w83,w7,w2,w24],[w16,w3,w0,w4,w1,w7,w2,w24],[w16,w3,w0,w4,w1,w2,w24],[w192,w3,w0,w4,w1,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 77 [13096216800566198289,612519352639446012,17306506810443629632,5206406458027025416,16160046036978188767,4734554303697519680,3887803361759900447,773596386331]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_18 : List (List Nat) := [[w3,w0,w4,w1,w7,w14,w2,w24],[w19,w3,w0,w4,w1,w7,w2,w24],[w3,w0,w4,w1,w7,w47,w5,w24],[w3,w0,w4,w1,w7,w47,w5],[w54,w3,w0,w4,w1,w7,w5,w24],[w3,w0,w4,w1,w168,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 63 [1588084046684876909,306315237869543172,16721285882291335610,122082113255244831,14199274238061337435,1172608330162766431,176]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_19 : List (List Nat) := [[w3,w0,w4,w1,w7,w311,w2,w5],[w3,w0,w169,w1,w7,w2,w5],[w3,w0,w4,w1,w95,w7,w2,w5],[w3,w0,w4,w1,w7,w68,w2,w5],[w3,w0,w4,w1,w68,w2,w5],[w3,w145,w0,w4,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 98 [1229008486822687839,459379306289700896,17296923949233648816,2184681177293215099,13333190388275499487,5241978880162726064,297331241043408048,4899972482742815120,21996314096]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_20 : List (List Nat) := [[w16,w53,w3,w0,w4,w1,w7,w2],[w16,w53,w3,w0,w4,w1,w2],[w78,w0,w4,w1,w7,w2,w5],[w3,w0,w92,w4,w1,w7,w2,w5],[w27,w0,w4,w1,w7,w2,w5],[w61,w3,w0,w4,w1,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 78 [21282101090055344,12858022128495685785,16092851839236879428,1005199999510835584,16478920881158885368,5995789945355834160,6132585542393393173,73377131293267259,2751]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_21 : List (List Nat) := [[w16,w3,w0,w4,w1,w2,w8],[w3,w0,w4,w1,w7,w14,w2,w8],[w19,w3,w0,w4,w1,w7,w2,w8],[w38,w0,w4,w1,w7,w2,w5],[w3,w0,w149,w4,w1,w7,w2,w5],[w16,w60,w3,w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 109 [307212637006213915,12390636176773746256,21117473822340155,1166629163387712438,2337917485127632048,4253192498652942368,15327069383792243888,5421150808395795218,4272508925884031803,6144119130979284575,2180419807]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_22 : List (List Nat) := [[w3,w0,w4,w1,w7,w312,w2,w5],[w3,w0,w313,w4,w1,w7,w2,w5],[w3,w0,w314,w1,w7,w2,w5],[w98,w3,w18,w0,w1,w7,w2,w5],[w3,w0,w4,w1,w7,w315,w2,w5],[w3,w0,w4,w1,w83,w2,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 78 [12754839571205395376,1218988661730771724,17849939096526417153,14034642364471988493,9286223742234832898,4253226572178381823,18356484772005481649,16085533211044291217,16513873]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_23 : List (List Nat) := [[w27,w0,w4,w1,w7,w2,w5,w10],[w3,w18,w0,w1,w7,w2,w5,w10],[w58,w3,w0,w4,w1,w7,w2,w5],[w3,w0,w4,w1,w316,w2,w5,w10],[w317,w3,w0,w4,w1,w2,w5,w10],[w17,w3,w0,w4,w7,w2,w5,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 40 [17947089960725967173,12762269296330873101,16102042382013558788,12772455114153203984,15905524991]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_24 : List (List Nat) := [[w16,w3,w0,w4,w1,w2,w10],[w3,w0,w4,w1,w7,w14,w2,w10],[w19,w3,w0,w4,w1,w7,w2,w10],[w27,w0,w4,w1,w2,w5,w10],[w3,w188,w0,w4,w1,w2,w5,w10],[w58,w3,w0,w4,w1,w2,w5,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 55 [12948324210458276068,816633362294625345,2106342398063491899,5985073077262996831,296375846843995220,1978944031]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_25 : List (List Nat) := [[w17,w3,w0,w4,w1,w2,w5,w10],[w17,w3,w0,w4,w2,w5,w10],[w3,w0,w4,w1,w14,w2,w10],[w19,w3,w0,w4,w1,w2,w10],[w3,w0,w110,w4,w1,w7,w2,w5],[w3,w0,w4,w1,w7,w46,w5],[w16,w84,w3,w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 132 [292183375462053195,5428260596926596107,5835135556095044427,16954903930782018379,3558370694956518219,12813222818897150788,17596484018808878145,5555493946467869,1025495864650185499,17559583258032955871,1953237651315247979,10323288300826147643,4255830502721731394,5416975340696961083,291853245211]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_26 : List (List Nat) := [[w16,w3,w0,w110,w4,w1,w2,w5],[w16,w3,w318,w0,w4,w1,w2,w5],[w16,w3,w0,w4,w1,w146,w5],[w16,w3,w0,w4,w1,w46,w5],[w3,w0,w196,w4,w1,w7,w2,w5],[w84,w3,w18,w0,w1,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 98 [12996527488018788420,12905924845401292836,12985068711089298241,4985275554863989764,4958181996887753103,4928261822512907264,17589725013990290063,14632234446480520275,8139008239794655296,249604]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_27 : List (List Nat) := [[w0,w4,w1,w7,w2,w11,w5],[w3,w0,w4,w1,w7,w2,w170,w5],[w3,w0,w1,w7,w2,w49,w5],[w3,w0,w4,w1,w7,w2,w52,w5],[w3,w0,w4,w1,w7,w2,w29,w5],[w3,w0,w4,w1,w2,w29,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 108 [741721887121117407,807474789803075849,4253192776489939755,14632277974826830592,12746606761598794528,12733003055549776364,5785800612226557440,17430338711539370757,13333190379524032029,3590643187888]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_28 : List (List Nat) := [[w108,w3,w0,w4,w1,w2,w5],[w3,w0,w171,w4,w1,w7,w2,w5],[w3,w0,w4,w1,w71,w7,w2,w5],[w3,w0,w4,w1,w7,w319,w2,w5],[w6,w3,w0,w1,w2,w5,w64],[w3,w0,w4,w1,w14,w2,w64]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 127 [10377333680354558011,16663352173073161,17429974338118108083,5459521615454109496,1301136630315961276,794334142478180555,14324174269666302891,1347334960310152198,12878051966512853008,6105401930951909042,1032146384376275167,5828578210479320043,53]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_29 : List (List Nat) := [[w19,w3,w0,w4,w1,w2,w64],[w6,w12,w0,w1,w2,w5,w9],[w12,w73,w0,w4,w1,w2,w9],[w12,w0,w4,w1,w2,w5,w9,w24],[w40,w12,w0,w4,w1,w2,w5,w9],[w40,w12,w0,w4,w1,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 102 [4734520447605093403,1424198731355539551,14753806452805950750,17388299149073518604,16506062093337039285,13898120892989264337,10310147274563175923,11609454419411030292,10364454966628064027,22772]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_30 : List (List Nat) := [[w12,w90,w0,w4,w1,w2,w5,w9],[w12,w0,w4,w1,w2,w5,w9,w91],[w86,w12,w0,w4,w1,w2,w5,w9],[w55,w12,w0,w4,w1,w2,w5,w9],[w17,w12,w0,w4,w2,w5,w9],[w12,w0,w4,w1,w14,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 87 [17718836318677176656,17315591315867192428,12735439799100403701,17347778627081646257,6848665449289177613,12733260401288547839,8714998602419476208,7642028048330875109,6163446344998539599,133601267238719962]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_31 : List (List Nat) := [[w19,w12,w0,w4,w1,w2,w9],[w6,w12,w3,w0,w163,w1,w2,w5],[w6,w12,w3,w0,w1,w2,w5,w106],[w6,w12,w3,w0,w107,w1,w2,w5],[w6,w56,w12,w3,w0,w1,w2,w5],[w6,w12,w3,w0,w1,w2,w5,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 59 [15122169117569540566,2097840018087875921,8002366255264751360,10305003063085146577,9158790034047830969,17305961839132674054,47910]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_32 : List (List Nat) := [[w6,w53,w12,w3,w0,w1,w2,w5],[w6,w12,w3,w0,w1,w14,w2,w5],[w19,w6,w12,w3,w0,w1,w2,w5],[w12,w3,w0,w166,w1,w2,w5],[w3,w0,w320,w4,w1,w2,w5],[w12,w0,w208,w4,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 104 [1400385337779986655,9235519569900175839,418857793029670128,12829834752387735339,13837451122929405962,14649272235575675572,1369381331016880145,3819108571991267585,1154435418570445280,240170321]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_33 : List (List Nat) := [[w35,w12,w3,w0,w1,w2,w5,w24],[w35,w12,w3,w0,w1,w2,w5],[w12,w3,w0,w4,w1,w14,w2,w24],[w19,w12,w3,w0,w4,w1,w2,w24],[w12,w3,w0,w4,w1,w47,w5,w24],[w12,w3,w0,w4,w1,w47,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 79 [1442282658086274049,9231001557180046321,18208534600832270344,18926026826894277,5452515338473041988,12322325427501706016,14605660338868453547,2679154537668]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_34 : List (List Nat) := [[w54,w12,w3,w0,w4,w1,w5,w24],[w151,w3,w0,w4,w1,w2,w5],[w12,w87,w0,w4,w1,w2,w5],[w12,w3,w0,w169,w1,w2,w5],[w3,w0,w4,w1,w2,w80,w5],[w12,w0,w4,w1,w2,w11,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 167 [12702118322825806763,216225940929523796,6597606456914411571,5766121435118784588,1528687990917714101,369518734392643807,6126390852128671120,5407343988570121483,2158727869674882309,3821591264990715768,23084474308952112,13046371039159079001,17295328209970005332,3340187316056484365,124171]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_35 : List (List Nat) := [[w12,w3,w0,w4,w1,w2,w170,w5],[w12,w3,w0,w1,w2,w49,w5],[w12,w3,w0,w171,w4,w1,w2,w5],[w6,w0,w1,w2,w13,w5,w9],[w0,w4,w1,w2,w13,w9,w8],[w0,w4,w44,w1,w2,w13,w5,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_35 : LevelN true stop_T 7 stop_d_7_35 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 127 [2363082195956081410,382812084450120965,6381421154106936149,796556824736297237,14480722895640071345,14989618797926678784,467406744003366405,16786709897825326944,8576550244231154383,13583383518834554464,5758116694927587927,20658]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_36 : List (List Nat) := [[w0,w4,w1,w2,w13,w5,w9,w10],[w43,w0,w4,w1,w2,w13,w5,w9],[w17,w0,w4,w1,w2,w13,w5,w9],[w0,w4,w1,w14,w13,w9],[w21,w6,w3,w0,w1,w13,w5],[w30,w6,w3,w0,w1,w2,w5],[w6,w3,w0,w1,w2,w13,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_36 : LevelN true stop_T 7 stop_d_7_36 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 152 [13569428554414968827,12705586904438605318,17940880192958422784,977000627944033035,6917810571352998128,40690773566359472,10416984681710483147,13143674177560379568,13143668321680814263,9259647205552208480,1153212329199056352,2262759750163236992,18027661418885670926,11503035384561717060,16282950398847682561,8]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_37 : List (List Nat) := [[w25,w6,w3,w0,w1,w2,w13,w5],[w6,w3,w0,w1,w14,w13,w5],[w112,w6,w3,w0,w1,w2,w5],[w3,w0,w4,w1,w2,w5,w199],[w200,w3,w0,w4,w1,w2,w5],[w30,w3,w0,w4,w1,w2,w5,w8],[w30,w3,w0,w4,w2,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_37 : LevelN true stop_T 7 stop_d_7_37 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 146 [16160308259956730632,15632199915547123731,7314842557478368,3162078698851565576,1012099218579394688,463659874617524895,3467266273609712179,306249311489111070,17589726644188430436,13015137065433777377,16964690374088142903,11485968348788961259,220708456037]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_38 : List (List Nat) := [[w25,w30,w3,w0,w4,w2,w5],[w30,w3,w0,w4,w1,w14,w5],[w3,w0,w4,w1,w14,w13,w8],[w112,w3,w0,w4,w1,w2,w8],[w3,w0,w4,w1,w2,w104,w5],[w3,w0,w4,w1,w2,w201,w5],[w3,w0,w1,w13,w49,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_38 : LevelN true stop_T 7 stop_d_7_38 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 233 [436345648559930419,11033259866462752243,14116448662489380475,5328294603266968829,16999681657389079030,11053622781829313071,3580836716931751782,306302237057172494,410999594403910707,9358294965204300608,2335040067491525980,13564559139255888,6931896559541224195,3675917909737135995,2175377404154327931,12731689113137382267,12731676941649490108,17294086865832419180,17356890560495902720,11026982769191293453,3316819764264855040]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_39 : List (List Nat) := [[w3,w0,w4,w1,w13,w52,w5],[w6,w3,w0,w1,w118,w2,w5,w9],[w6,w3,w0,w209,w1,w2,w5,w9],[w6,w3,w0,w1,w2,w5,w9,w321],[w6,w3,w0,w322,w1,w2,w5,w9],[w6,w3,w0,w1,w2,w5,w9,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_39 : LevelN true stop_T 7 stop_d_7_39 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 64 [3415625136098446080,8906149742129396210,10740507875050905723,2161392520305122801,17487755502520605466,43634814182181405,8786819745596899771,47376732847536]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_40 : List (List Nat) := [[w6,w3,w0,w1,w2,w9,w8],[w25,w6,w3,w0,w1,w2,w5,w9],[w60,w6,w3,w0,w1,w2,w9],[w6,w3,w0,w44,w1,w2,w5,w9],[w6,w3,w0,w1,w2,w5,w9,w10],[w43,w6,w3,w0,w1,w2,w5,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_40 : LevelN true stop_T 7 stop_d_7_40 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 81 [1154835272455422020,13376217744051466604,5704672985623856882,17487806571294538518,17356991771289247881,12876319979829479181,11664186627210612738,1123351271624644345,7812632331221139956,683819]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_41 : List (List Nat) := [[w17,w6,w3,w0,w1,w2,w5,w9],[w17,w6,w3,w0,w1,w2,w5],[w6,w3,w0,w1,w14,w2,w9],[w19,w6,w3,w0,w1,w2,w9],[w3,w0,w4,w1,w2,w9,w210],[w3,w0,w4,w1,w2,w5,w323],[w324,w3,w0,w4,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_41 : LevelN true stop_T 7 stop_d_7_41 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 140 [17586423479801679888,13898309596431888550,38288035967803420,14429396852876693521,4471352905414169852,13479291282538569217,1084154641360410864,1504407934428301045,18136523539057962752,13478725509201518773,5035098294959988821,220114201725502803,219343077914838019,6461060145203]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_42 : List (List Nat) := [[w22,w0,w4,w1,w2,w5,w9],[w33,w3,w0,w1,w2,w5,w9],[w3,w0,w4,w1,w15,w2,w9,w8],[w17,w3,w0,w4,w1,w15,w2,w5],[w97,w3,w0,w4,w1,w2,w9],[w3,w0,w4,w1,w203,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_42 : LevelN true stop_T 7 stop_d_7_42 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 147 [153124908978693717,11092987166180053536,76700997835002866,72314659830403225,4551891823573866766,1842131237001360060,9169728024069741563,4612250073439398769,15542167965212389387,5449086435000524282,1289170791933414158,2604206602923052827,12691707456033372660,13447470323956515586,1140863744]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_43 : List (List Nat) := [[w211,w3,w0,w4,w1,w2,w5],[w19,w3,w0,w4,w1,w15,w2,w9],[w65,w0,w4,w1,w2,w5,w9],[w3,w0,w4,w1,w2,w5,w325],[w3,w0,w4,w1,w204,w2,w5],[w37,w3,w0,w4,w1,w2,w9,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_43 : LevelN true stop_T 7 stop_d_7_43 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 106 [3459613611728241076,17415806942305321776,383445922894372615,14553433883629453598,3478151334237049568,50672380693840436,17344245682776574782,17501005791395774681,770360731030002471,299]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_44 : List (List Nat) := [[w37,w17,w3,w0,w4,w1,w2,w5],[w3,w0,w212,w1,w2,w5,w9],[w3,w0,w4,w1,w2,w172,w9],[w3,w0,w4,w1,w2,w5,w213],[w3,w0,w205,w4,w1,w2,w5],[w19,w66,w3,w0,w4,w1,w2,w9],[w3,w0,w4,w1,w120,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_44 : LevelN true stop_T 7 stop_d_7_44 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 159 [18424261310577422368,1814388803303226125,18104386525552255008,12806283873573941401,64215877712630864,162663137828528179,3477354181122327044,793202326332195888,229737131454205986,17584639471717659712,7281001961079770089,13141505813409501185,2964324528]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_45 : List (List Nat) := [[w3,w73,w0,w4,w1,w2,w9,w10],[w43,w3,w73,w0,w4,w1,w2,w9],[w35,w3,w0,w1,w2,w5,w9],[w17,w3,w0,w4,w1,w2,w5,w24],[w40,w17,w3,w0,w4,w1,w2,w5],[w3,w0,w4,w1,w168,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_45 : LevelN true stop_T 7 stop_d_7_45 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 64 [7044156805585051125,16196617398359887344,13969959730790457409,13970074802892066306,5256052656140705730,76562533460939019,194278023827742]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_46 : List (List Nat) := [[w40,w55,w3,w4,w1,w2,w9],[w40,w3,w0,w4,w44,w1,w2,w9],[w40,w17,w3,w0,w4,w1,w2,w9],[w3,w0,w4,w1,w326,w2,w5,w9],[w3,w90,w4,w1,w2,w5,w91],[w3,w90,w0,w4,w1,w2,w9,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_46 : LevelN true stop_T 7 stop_d_7_46 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 52 [15416015055902097588,10304711692898055039,12733240867598413892,16144054512163425104,12683266865871576896,176]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_47 : List (List Nat) := [[w3,w90,w0,w4,w1,w2,w5,w10],[w43,w3,w90,w0,w4,w1,w2,w5],[w111,w3,w0,w1,w2,w5,w9],[w3,w0,w4,w44,w1,w2,w5,w91],[w17,w3,w0,w4,w1,w2,w5,w91],[w150,w3,w0,w4,w1,w2,w5,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_47 : LevelN true stop_T 7 stop_d_7_47 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 61 [16433081282054111711,288707263113310209,17604464926959618318,5737352023771203850,12509906782542938591,3458962447453372591,935631]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_48 : List (List Nat) := [[w3,w0,w4,w1,w197,w2,w5,w9],[w86,w55,w3,w4,w1,w2,w5],[w86,w3,w0,w4,w44,w1,w2,w5],[w86,w17,w3,w0,w4,w1,w2,w5],[w3,w0,w96,w1,w2,w5,w9],[w3,w0,w4,w1,w214,w2,w5,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_48 : LevelN true stop_T 7 stop_d_7_48 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 72 [12685307748875916943,288423893154930160,13969959696928981471,49743035361091336,833359582829142027,16071952529066297611,651063766428810177,234191626104213003]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_49 : List (List Nat) := [[w55,w3,w0,w4,w1,w2,w9,w8],[w55,w3,w0,w4,w1,w2,w5,w10],[w43,w55,w3,w0,w4,w1,w2,w5],[w19,w55,w3,w0,w4,w1,w2,w9],[w3,w0,w4,w1,w214,w2,w5],[w27,w0,w4,w1,w2,w5,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_49 : LevelN true stop_T 7 stop_d_7_49 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 76 [16072181716412449247,17469708541302688705,451710291602525213,337865689459329291,795888707851984421,5887706310920635184,4924579814868780368,1162167269]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_50 : List (List Nat) := [[w17,w3,w0,w4,w1,w2,w5,w8],[w17,w3,w0,w4,w2,w5,w8],[w27,w0,w4,w1,w2,w9,w8],[w3,w121,w0,w4,w1,w2,w9,w8],[w61,w3,w0,w4,w1,w2,w9,w8],[w3,w0,w4,w44,w2,w9,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_50 : LevelN true stop_T 7 stop_d_7_50 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 79 [363455327733285696,12993082837245624500,5887701028229674064,16520703465403733312,5786775736087299392,11105300667206373134,3837264842942637067]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_51 : List (List Nat) := [[w17,w3,w0,w4,w1,w2,w9,w8],[w17,w3,w0,w4,w2,w9,w8],[w70,w0,w4,w1,w2,w5,w9],[w25,w17,w3,w0,w4,w2,w5],[w60,w3,w0,w4,w1,w2,w9,w10],[w3,w0,w4,w44,w2,w5,w10],[w19,w3,w0,w4,w44,w1,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_51 : LevelN true stop_T 7 stop_d_7_51 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 92 [2164895237929173847,9723803806561268740,12700180753573536779,5412839351950258177,4661421208401816387,1419118351762131758,17590585921321119925,13969955696769502102,18166678340294820031,4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_52 : List (List Nat) := [[w3,w0,w4,w1,w14,w2,w9,w10],[w43,w17,w3,w0,w4,w2,w5],[w43,w3,w0,w4,w1,w14,w2,w9],[w19,w17,w3,w0,w4,w1,w2,w9],[w17,w38,w0,w4,w1,w2,w5],[w17,w3,w0,w327,w4,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_52 : LevelN true stop_T 7 stop_d_7_52 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 74 [13884792066624810779,815083221287964235,13434027404956840420,15122864286456639156,5815298246138596097,337963535759880709,5814346133504262326,12897198876359053791,4199935705264]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_53 : List (List Nat) := [[w17,w3,w328,w0,w4,w1,w2,w5],[w17,w3,w0,w4,w1,w14,w2],[w19,w17,w3,w0,w4,w1,w2],[w3,w0,w1,w2,w49,w9],[w3,w0,w4,w1,w2,w52,w9],[w3,w0,w4,w1,w71,w2,w9],[w6,w3,w0,w1,w215,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_53 : LevelN true stop_T 7 stop_d_7_53 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 179 [795770501232373792,5814346178641136459,4466663667774987787,18175695817241594635,15051307079038139403,17425504281371623969,14630788579172752397,17783442830304938955,2513021308582103817,793231673038921760,945176138089522690,10379396560855355871,5816235982432063664,157185340727100683,795729806592182672,17294075504391560477,810095497312160781,13937539989783996171,327174]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_54 : List (List Nat) := [[w6,w99,w3,w0,w1,w2,w8],[w3,w155,w0,w4,w1,w2,w8],[w6,w3,w173,w0,w1,w2,w5,w8],[w25,w6,w3,w173,w0,w1,w2,w5],[w6,w142,w3,w0,w1,w2,w5],[w6,w3,w0,w1,w118,w2,w5,w8],[w6,w3,w0,w1,w143,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_54 : LevelN true stop_T 7 stop_d_7_54 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 82 [1232562293624455904,16077291246383641568,12797840380219028945,1157433980752038329,9800114333139704622,1292832615330602752,2157394657388600817,3437636985041907837,4219967803208957]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_55 : List (List Nat) := [[w156,w6,w3,w0,w1,w5],[w152,w6,w3,w0,w1,w2,w5],[w6,w3,w0,w329,w1,w2,w5],[w6,w3,w0,w1,w2,w5,w202],[w6,w3,w0,w1,w144,w5],[w330,w6,w3,w0,w1,w5],[w6,w3,w0,w198,w1,w2,w5],[w6,w3,w0,w1,w331,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_55 : LevelN true stop_T 7 stop_d_7_55 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 137 [1011199437980567680,9259550401949597928,13544571204228645600,16081800149855632304,15122826829919811537,17073956096290417147,11173448396812513504,76578855293465057,923764908010506368,2157587188946030446,9214412726530793693,10362798076146486768,1007607852601703945,9082228900915887072,1143962602762342187,215627226226036496]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_56 : List (List Nat) := [[w6,w22,w3,w0,w1,w2,w5],[w6,w3,w0,w1,w41,w5],[w32,w6,w3,w0,w1,w5],[w6,w3,w100,w0,w1,w2,w5],[w6,w3,w0,w1,w47,w5],[w54,w6,w3,w0,w1,w5],[w6,w3,w87,w0,w1,w2,w5],[w6,w3,w0,w1,w95,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_56 : LevelN true stop_T 7 stop_d_7_56 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 146 [1153204148119670800,81571741203171456,1007486631916013054,9800369387356545044,578721352103364736,13798757141491777672,16177070608142301179,16225095136870203938,38280669848208048,18230816508425084962,17545989131316813633,18305934021340422157,2161678024753737996,4247454169551612686,12256]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_57 : List (List Nat) := [[w6,w3,w0,w1,w174,w2,w5],[w6,w3,w0,w1,w2,w20,w5,w8],[w6,w3,w0,w1,w14,w20,w5],[w113,w6,w3,w0,w1,w2,w5],[w6,w3,w0,w1,w2,w5,w122],[w6,w3,w0,w1,w2,w122],[w6,w3,w0,w1,w2,w216],[w6,w3,w78,w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_57 : LevelN true stop_T 7 stop_d_7_57 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 149 [13481552551462745568,13393805280790902496,16193743043652869899,16176938658865087155,1011067384913157396,13682035658560581128,13670360409430887355,9259550401949646338,13527453221253055200,9249755623082983467,15792725866309673088,13525066694220873952,1081424696009687739,2216720691235774]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_58 : List (List Nat) := [[w6,w3,w0,w1,w217,w2,w5],[w6,w3,w0,w1,w2,w5,w8,w332],[w6,w3,w0,w333,w1,w2,w5,w8],[w6,w3,w0,w1,w2,w5,w8,w10],[w6,w27,w3,w0,w1,w2,w5,w8],[w6,w27,w3,w0,w1,w2,w5],[w6,w3,w0,w1,w14,w2,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_58 : LevelN true stop_T 7 stop_d_7_58 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 87 [1346905583771628512,12636570521240592603,6120958208321297154,7796003011405288991,14055577168467659184,15780762632183620102,7707567299819008043,16071343619743146463,481692677309467105,784153267598732078,778719]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_59 : List (List Nat) := [[w19,w6,w3,w0,w1,w2,w8],[w6,w3,w0,w1,w2,w5,w8,w114],[w115,w6,w3,w0,w1,w2,w5,w8],[w6,w3,w70,w0,w1,w2,w5],[w6,w3,w0,w1,w218,w5],[w6,w3,w0,w1,w162,w5],[w6,w3,w38,w0,w1,w2,w5],[w6,w38,w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_59 : LevelN true stop_T 7 stop_d_7_59 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 132 [10210469780994712031,16090807185347506656,12707742028497096161,11171653902801956877,1153519647359712811,13668427028364820481,9259542123400136717,16729671653353095904,578721382582172417,612492563061966878,10367334565481744126,9509104099350416816,18437763535130452172,18306230266950974656,16]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_60 : List (List Nat) := [[w3,w0,w1,w2,w147,w5],[w6,w3,w0,w1,w2,w11,w5],[w6,w0,w1,w2,w11,w5],[w6,w3,w0,w1,w2,w52,w5],[w6,w3,w88,w0,w1,w2,w5],[w6,w3,w0,w1,w71,w2,w5],[w6,w3,w0,w1,w219,w2,w5],[w33,w22,w3,w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_60 : LevelN true stop_T 7 stop_d_7_60 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 103 [5984715591801237984,13132420891889730015,13127758768238529787,2377347419516837362,2157490161825669599,16068912868320468767,7129483666639423969,3104103906138856945,16275830944075734877,17795676918047141388,10066032369937194976,2421699690208706528,1183086617691300251,1007714647549151360,8823]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_61 : List (List Nat) := [[w22,w3,w0,w4,w1,w41,w5],[w32,w22,w3,w0,w4,w1,w5],[w334,w22,w3,w0,w4,w1,w2,w5],[w22,w3,w335,w0,w4,w1,w2,w5],[w22,w3,w0,w4,w1,w2,w5,w153],[w3,w0,w4,w1,w2,w5,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_61 : LevelN true stop_T 7 stop_d_7_61 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 113 [12685145471630123042,17730427650503629575,9159751755248655338,2309819829763552034,153175726575763459,6582910128993619746,17376208833707618352,2601677615103971101,4756649214514057280,293738655808]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_62 : List (List Nat) := [[w211,w22,w3,w0,w4,w1,w2,w5],[w21,w22,w3,w0,w4,w1,w2,w5],[w22,w3,w0,w4,w1,w2,w5,w8],[w19,w22,w3,w0,w4,w1,w2,w5],[w33,w3,w0,w1,w41,w5],[w32,w33,w3,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_62 : LevelN true stop_T 7 stop_d_7_62 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 131 [378305668042466336,17313532421319794512,689209135207672071,1004340102865918222,90317867043143444,11055776342864363673,6594879932531251456,9633909579749164472,14424045416995499042,3521676542443291330,16335697099412714486,3171875455617]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_63 : List (List Nat) := [[w33,w3,w0,w1,w2,w5,w8],[w3,w78,w0,w4,w1,w15,w2,w5],[w27,w3,w0,w4,w1,w15,w2,w5],[w32,w3,w0,w4,w1,w5,w8],[w97,w3,w0,w4,w1,w2,w8],[w19,w3,w0,w4,w1,w15,w2,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_63 : LevelN true stop_T 7 stop_d_7_63 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 119 [14119226281440119184,16153014522086366705,9455077806985251216,218722278445659003,17802462205559440645,3906417160755130141,2314888604112547504,1959925668937204416,4734424519421396020,2508750759299195986,24720]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_64 : List (List Nat) := [[w189,w3,w0,w4,w1,w2,w5],[w3,w88,w0,w4,w1,w15,w2,w5],[w3,w0,w4,w1,w71,w15,w2,w5],[w3,w65,w0,w4,w1,w2,w5,w8],[w3,w0,w4,w1,w2,w165,w8],[w37,w27,w3,w0,w4,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_64 : LevelN true stop_T 7 stop_d_7_64 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 84 [3459618950324793412,2014500680219231024,1999349687776240196,1006001487347671478,3397955121454952557,3315804931059155992,12697301508433129477,674544026881]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_65 : List (List Nat) := [[w37,w61,w3,w4,w1,w2,w5],[w336,w3,w100,w0,w4,w1,w2,w5],[w3,w100,w0,w4,w1,w2,w5,w213],[w337,w3,w0,w4,w1,w2,w5],[w19,w3,w100,w0,w4,w1,w2,w5],[w19,w3,w0,w4,w1,w2,w172]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_65 : LevelN true stop_T 7 stop_d_7_65 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 81 [16163521256530923600,19058088500790064,3752347587523379995,4734502858823787328,14370624227378690,23420560201895987]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_66 : List (List Nat) := [[w66,w3,w88,w0,w4,w1,w2,w5],[w338,w3,w0,w4,w1,w2,w5],[w175,w3,w0,w1,w2,w5,w8],[w25,w175,w3,w0,w1,w2,w5],[w220,w3,w0,w4,w1,w2,w8],[w3,w0,w4,w1,w36,w2,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_66 : LevelN true stop_T 7 stop_d_7_66 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 111 [16077273433365394275,216226215805125035,16234380104548220979,12820359366784170672,135955978624638478,3904110910519362307,216647832086523918,3738017679524692016,220379371918123875]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_67 : List (List Nat) := [[w3,w0,w4,w1,w36,w2,w5,w82],[w3,w0,w4,w1,w2,w5,w82],[w339,w3,w0,w4,w1,w2,w5],[w3,w0,w4,w1,w36,w14,w5],[w3,w0,w4,w1,w2,w74,w8],[w25,w3,w0,w4,w1,w2,w74],[w3,w0,w4,w1,w14,w74]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_67 : LevelN true stop_T 7 stop_d_7_67 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 139 [793813306601124704,526672680596806468,3509178282505601822,3521868227136204848,720593729868440323,217033639035339758,3675065874355451983,16154473299047619332,1959542901902159927,3473126210199028483,11652466107668962819,526666061288704539,62]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_68 : List (List Nat) := [[w3,w0,w4,w1,w2,w74,w82],[w340,w3,w0,w4,w1,w2,w74],[w3,w0,w4,w1,w2,w341,w5],[w28,w3,w0,w4,w1,w14,w8],[w342,w3,w0,w4,w1,w2,w5],[w28,w0,w4,w1,w11,w5],[w343,w3,w0,w4,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_68 : LevelN true stop_T 7 stop_d_7_68 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 168 [16154473299047619332,12746141528563414258,7125542346900577073,445857338302333155,3472337851374419637,3318784465463083779,16933663190738203103,3738247085269462512,3472328861214978051,216228870905278512,207040251450032910,4624619586037874177,206884520970224351,10378460691765612034,13236154072488770313,265275527]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_69 : List (List Nat) := [[w344,w3,w0,w4,w1,w2,w5],[w3,w0,w4,w1,w120,w167,w2,w5],[w345,w3,w0,w4,w1,w2,w5],[w3,w0,w4,w1,w346,w2,w5],[w35,w3,w0,w1,w47,w5],[w54,w35,w3,w0,w1,w5],[w35,w3,w0,w1,w2,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_69 : LevelN true stop_T 7 stop_d_7_69 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 99 [3472278652308718472,9821309187580510211,6413179751094071525,238694285834061104,12984354574736624469,17415701097448604080,6853136120735013653,4733353920175731122,4939283562932]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_70 : List (List Nat) := [[w25,w35,w3,w0,w1,w2,w5],[w54,w3,w0,w4,w1,w5,w8],[w25,w54,w3,w0,w4,w1,w5],[w3,w138,w0,w4,w1,w2,w5],[w193,w3,w0,w4,w1,w2,w5],[w3,w87,w0,w4,w1,w68,w2,w5],[w157,w3,w0,w4,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_70 : LevelN true stop_T 7 stop_d_7_70 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 152 [6558452726581903840,4625251656557150688,1009654581190476208,3581207105529311971,3675186898009260827,16198026600447533824,3593928591226822708,13679024983319008,2397587428810437379,12858022140305952993,13330667129973637296,13043620803211102976,796607135128441008,64526]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_71 : List (List Nat) := [[w347,w3,w87,w0,w4,w1,w2,w5],[w3,w0,w4,w1,w95,w68,w2,w5],[w158,w3,w0,w4,w1,w2,w5],[w3,w0,w4,w1,w174,w348,w2,w5],[w3,w0,w4,w1,w14,w20,w8],[w113,w3,w0,w4,w1,w2,w8],[w0,w4,w1,w11,w20,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_71 : LevelN true stop_T 7 stop_d_7_71 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 161 [13763194754033732427,13608656787688279,206917437717754627,11531756773434538745,6825968664109250027,16526803651349115439,364288349440063888,16155262061553861043,3697461566249376576,21987965052968709,6920817717100743599,11027355079826867712,3311746812433271184,3341769891892027584,106956384]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_72 : List (List Nat) := [[w3,w121,w0,w4,w1,w2,w5,w10],[w61,w3,w0,w4,w1,w2,w5,w10],[w3,w0,w4,w1,w14,w2,w8,w10],[w27,w3,w0,w4,w1,w14,w2],[w19,w27,w3,w0,w4,w1,w2],[w3,w0,w349,w4,w1,w2,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_72 : LevelN true stop_T 7 stop_d_7_72 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 59 [18068183114391052511,1031045996682272813,3338070250566601552,16955044314300239083,4994740136631397205,1004783612362498484,1482203278204830]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_73 : List (List Nat) := [[w3,w121,w4,w1,w2,w5,w119],[w350,w3,w0,w1,w2,w5,w8],[w351,w3,w0,w4,w1,w5,w8],[w221,w61,w3,w4,w1,w2,w5],[w3,w161,w0,w4,w1,w2,w5,w8],[w3,w0,w154,w1,w2,w5,w8],[w19,w61,w3,w0,w4,w1,w2,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_73 : LevelN true stop_T 7 stop_d_7_73 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 115 [289371686402449216,4619360726010561600,16469734519805839648,4734481339758363488,3521867908567401474,6126303211724600579,16093028456807530672,42027873663237378,657051177548907781,4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_74 : List (List Nat) := [[w3,w161,w0,w4,w1,w2,w5],[w3,w0,w4,w1,w2,w11,w8],[w0,w4,w1,w2,w11,w8],[w159,w3,w0,w4,w1,w2,w8],[w3,w0,w4,w1,w14,w8,w114],[w3,w88,w0,w4,w1,w2,w8],[w19,w115,w3,w0,w4,w1,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_74 : LevelN true stop_T 7 stop_d_7_74 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 204 [12901000946923151957,17357440586817220788,5807673340595457821,3311568521550281663,8710489092962773984,16144050836722936811,11393526561830273873,9057708187910656,1004308253200482818,17727585442624635054,3310447951541018669,2162874470856783137,6826897243367671302,16101216577310233311,64021502694913554,16275799821100404963,16088321516584128523,16203763443650397970,16092517171293199868,2158350479313188626,222]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_75 : List (List Nat) := [[w3,w70,w0,w352,w4,w1,w2,w5],[w353,w3,w70,w0,w4,w1,w2,w5],[w354,w3,w0,w4,w1,w2,w5],[w3,w38,w0,w4,w1,w2,w5,w10],[w38,w0,w4,w1,w2,w5,w10],[w3,w0,w4,w1,w2,w11,w29,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_75 : LevelN true stop_T 7 stop_d_7_75 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 73 [17041952985306569644,2427522779491732978,3472278652308368130,4266123471958065155,2159778245528040715,5407428493109633262,7348206492259999819,3190965]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_76 : List (List Nat) := [[w89,w3,w0,w4,w1,w2,w11,w5],[w34,w3,w0,w4,w1,w2,w5],[w0,w4,w39,w1,w2,w11,w5],[w0,w4,w1,w2,w11,w29,w5],[w89,w0,w4,w1,w2,w11,w5],[w34,w0,w4,w1,w2,w11,w5],[w3,w0,w4,w1,w2,w52,w29,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_76 : LevelN true stop_T 7 stop_d_7_76 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 204 [16144854018903705163,12731688859691254608,17657219216287216388,3310340064292090157,13043834446974934977,16091450071894207991,24039400196783378,796662168011735221,2184548043747889887,206966704901657311,10416908410840809988,6778725628905194207,6198647099989364235,5789659148153735941,17676711344488211717,3395134826179745173,16549358836482498475,52072918474969266,12731769608146537227,16103534290459090688,13547636349568153090,16071993768583433047,194292789326866]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_77 : List (List Nat) := [[w160,w3,w0,w4,w1,w2,w5],[w81,w3,w0,w4,w1,w2,w5],[w105,w3,w0,w4,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_77 : LevelN true stop_T 7 stop_d_7_77 := levelStep_fast (nl := 301) (nx := stop_x_6) (decHints stop_P 88 [216225940929381557,17663926009788170291,10376770742393720605,1946733729185640475,17428753665235279643,12330968046358175227,4913483281442314496,2512760560843741648,1718558199]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7 : List (List Nat) := ((((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8)))) ++ (((stop_d_7_9 ++ stop_d_7_10) ++ (stop_d_7_11 ++ (stop_d_7_12 ++ stop_d_7_13))) ++ ((stop_d_7_14 ++ stop_d_7_15) ++ (stop_d_7_16 ++ (stop_d_7_17 ++ stop_d_7_18))))) ++ ((((stop_d_7_19 ++ stop_d_7_20) ++ (stop_d_7_21 ++ (stop_d_7_22 ++ stop_d_7_23))) ++ ((stop_d_7_24 ++ stop_d_7_25) ++ (stop_d_7_26 ++ (stop_d_7_27 ++ stop_d_7_28)))) ++ (((stop_d_7_29 ++ stop_d_7_30) ++ (stop_d_7_31 ++ (stop_d_7_32 ++ stop_d_7_33))) ++ ((stop_d_7_34 ++ stop_d_7_35) ++ (stop_d_7_36 ++ (stop_d_7_37 ++ stop_d_7_38)))))) ++ (((((stop_d_7_39 ++ stop_d_7_40) ++ (stop_d_7_41 ++ stop_d_7_42)) ++ ((stop_d_7_43 ++ stop_d_7_44) ++ (stop_d_7_45 ++ (stop_d_7_46 ++ stop_d_7_47)))) ++ (((stop_d_7_48 ++ stop_d_7_49) ++ (stop_d_7_50 ++ (stop_d_7_51 ++ stop_d_7_52))) ++ ((stop_d_7_53 ++ stop_d_7_54) ++ (stop_d_7_55 ++ (stop_d_7_56 ++ stop_d_7_57))))) ++ ((((stop_d_7_58 ++ stop_d_7_59) ++ (stop_d_7_60 ++ (stop_d_7_61 ++ stop_d_7_62))) ++ ((stop_d_7_63 ++ stop_d_7_64) ++ (stop_d_7_65 ++ (stop_d_7_66 ++ stop_d_7_67)))) ++ (((stop_d_7_68 ++ stop_d_7_69) ++ (stop_d_7_70 ++ (stop_d_7_71 ++ stop_d_7_72))) ++ ((stop_d_7_73 ++ stop_d_7_74) ++ (stop_d_7_75 ++ (stop_d_7_76 ++ stop_d_7_77)))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_9 stop_l_7_10) (LevelN_append stop_l_7_11 (LevelN_append stop_l_7_12 stop_l_7_13))) (LevelN_append (LevelN_append stop_l_7_14 stop_l_7_15) (LevelN_append stop_l_7_16 (LevelN_append stop_l_7_17 stop_l_7_18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_19 stop_l_7_20) (LevelN_append stop_l_7_21 (LevelN_append stop_l_7_22 stop_l_7_23))) (LevelN_append (LevelN_append stop_l_7_24 stop_l_7_25) (LevelN_append stop_l_7_26 (LevelN_append stop_l_7_27 stop_l_7_28)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_29 stop_l_7_30) (LevelN_append stop_l_7_31 (LevelN_append stop_l_7_32 stop_l_7_33))) (LevelN_append (LevelN_append stop_l_7_34 stop_l_7_35) (LevelN_append stop_l_7_36 (LevelN_append stop_l_7_37 stop_l_7_38)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_39 stop_l_7_40) (LevelN_append stop_l_7_41 stop_l_7_42)) (LevelN_append (LevelN_append stop_l_7_43 stop_l_7_44) (LevelN_append stop_l_7_45 (LevelN_append stop_l_7_46 stop_l_7_47)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_48 stop_l_7_49) (LevelN_append stop_l_7_50 (LevelN_append stop_l_7_51 stop_l_7_52))) (LevelN_append (LevelN_append stop_l_7_53 stop_l_7_54) (LevelN_append stop_l_7_55 (LevelN_append stop_l_7_56 stop_l_7_57))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_58 stop_l_7_59) (LevelN_append stop_l_7_60 (LevelN_append stop_l_7_61 stop_l_7_62))) (LevelN_append (LevelN_append stop_l_7_63 stop_l_7_64) (LevelN_append stop_l_7_65 (LevelN_append stop_l_7_66 stop_l_7_67)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_68 stop_l_7_69) (LevelN_append stop_l_7_70 (LevelN_append stop_l_7_71 stop_l_7_72))) (LevelN_append (LevelN_append stop_l_7_73 stop_l_7_74) (LevelN_append stop_l_7_75 (LevelN_append stop_l_7_76 stop_l_7_77)))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 495 = stop_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_0 : List (List Nat) := [[w6,w3,w0,w23,w1,w2,w5],[w3,w23,w4,w1,w15,w2,w5],[w37,w3,w23,w4,w1,w2,w5],[w116,w3,w0,w23,w1,w2,w5],[w116,w3,w0,w1,w2,w5],[w3,w0,w4,w1,w31,w2,w5],[w117,w3,w0,w4,w1,w2,w5],[w3,w0,w4,w1,w2,w5,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 525 [1157491272769863936,1225508161324062432,16145688407078605056,78830594491026965,153131736938651934,13914347803303653678,1563068002655661077,2385235630559928667,2383162939498631857,1302123111095865642,1306362860799105947,2187357514794119515,1288080139967533026,76594248238620705,16212974149139693840,72339142030197426,14849178228244908142,2369223124901159275,10439662320306168209,10478629012478500443,15195530632061753009,2418729426020273424,10787732515554666785,17011721837913824985,2387225952572745154,2387225690771624465,1812331620030066977,2387289426205878560,2477666157166178529,3319682902358360742,1808494387044290064,17366162606112448784,13096118414773117201,3412359539988812533,5556036425014251566,3315845601738902811,1153253565741932546,699149323659644448,876302011085226016,4774574286289876400,2368993460094104107,19010164885063]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_1 : List (List Nat) := [[w355,w3,w0,w4,w1,w2,w5],[w3,w0,w23,w4,w123,w1,w2,w5],[w21,w3,w0,w23,w4,w1,w2,w5],[w3,w0,w23,w4,w1,w2,w5,w8],[w25,w3,w0,w23,w4,w1,w2,w5],[w19,w3,w0,w23,w4,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 378 [4746816071535762196,12122399453481289,1153397602067158113,4612162111711326235,16145422260605292609,6582976230922977299,7386552214766592,13033517381465596027,216455494581094661,16186881751178462643,5620784933996060809,6775716221528441379,409836018681962619,3475986556103187246,16148502748056997379,13916632201093713392,146878132402199569,1365242618343637026,1315637200750142981,1062898649891230228,9015857361212994062,16289855266627912172,16198263690439602736,3372966386461281985,1004391635846541339,10569999731400579845,4612583489461599634,7088104005992103940,16207329430354334176,16149910119347257779,3317673185300746276,810000530299650]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_2 : List (List Nat) := [[w3,w0,w4,w1,w51,w2,w5],[w3,w0,w4,w1,w2,w5,w206],[w42,w3,w4,w1,w15,w2,w5],[w42,w3,w0,w4,w1,w2,w5,w8],[w25,w42,w3,w0,w4,w1,w2,w5],[w6,w3,w0,w1,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 373 [12400034581771714832,1731007064821207388,1010688709160426496,13164024369395728491,12684026269368282626,15051180235735892118,7523278576048455932,297011063380242912,347868218012801982,17429208919015752254,1011706860652376272,7722268944755261985,1648407583686571696,414632507805647105,7712052278971858968,9844306701722234987,1119391828978765568,1138669644517875714,2165403805809332236,1279305693748290037,14402701334233939996,16153008276398407738,16177475958044654864,4468134519543171784,229731066175269891,13898138138773093662,17382834830278574090,4540080950467211591,3392071565087283635,1995427628334136851,2139669354656092603,17418536122619937008,13668672550996210160,12825606599688256443,9153055569823335999,5734204168432525061,206381696827149]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_3 : List (List Nat) := [[w3,w0,w4,w1,w7,w15,w2,w5],[w37,w3,w0,w4,w1,w7,w2,w5],[w3,w85,w0,w4,w1,w7,w2,w5],[w3,w0,w4,w1,w7,w31,w2,w5],[w94,w3,w0,w4,w1,w7,w2,w5],[w72,w3,w0,w4,w1,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 348 [13911103684071218268,1008331069637876901,12766475640218004296,12842894112972618515,16073558228003640243,9439351077770347648,135427245126955489,18082102008197711886,17632923682511355723,1013414430239670243,72721768058146330,5409314723049087921,1837713912797246177,828445796634475310,14411306604123185409,12770887014823980560,16365501925796494099,1213706566464771249,16712867563256680464,3167650044613234747,9167943521705786959,7860700251947250205,4322525228815359473,6871185806267913407,16090072780987653922,17632923690064653121,14186626834186616645,13767868111197574597,1248024085259427320,4256184227097324558,10304385484780014015,1568291963207177713,4268308209493592891,17560858459459674427,4256940940751223739,2394572845897277198,1419035314948346427,13600654708748694449,35]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_4 : List (List Nat) := [[w72,w3,w0,w4,w1,w2,w5],[w3,w79,w0,w4,w1,w7,w2,w5],[w56,w3,w0,w4,w1,w7,w2,w5],[w3,w73,w0,w4,w1,w7,w2,w5],[w3,w0,w4,w1,w7,w2,w5,w24],[w40,w3,w0,w4,w1,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 412 [1216536134537657105,4281518178133905952,4278986650641120043,2382441840248074278,1418980426628783889,1234287641698349403,2387225704102621474,2387289426208954801,3324696917932989243,7933849043629224417,413978291477355967,1491055527041675521,13238622479969222913,5404467600372245687,13020375029062611019,17560591903332048380,580111146749217787,13236612229085495371,1085323589607667642,8884380546207715842,12817531188566974587,4257976899036580688,4255919364379709456,77882029690151391,795888707600847105,1958251120001287776,17474212076352245293,10380316743378673730,14644624128652176784,12804685776589552817,17322536105813472177,265814582347694140,604009171748406768,12204620801173829872,4256270732031818315,1313661377941803024,2242540902315805466,10397437219053641503,1196296033213328]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_5 : List (List Nat) := [[w53,w3,w0,w4,w1,w7,w2,w5],[w21,w3,w0,w4,w1,w7,w2,w5],[w3,w0,w4,w1,w7,w2,w5,w8],[w60,w3,w0,w4,w1,w7,w2,w5],[w3,w0,w4,w1,w164,w7,w2,w5],[w98,w3,w0,w4,w1,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 399 [14648825116692807921,13645690525187882079,1035644247270425524,5452253230202662987,17330096618698246929,10416908490351059011,21117632825215853,1492011946985557835,1491095109425459107,11559104241731419313,4013240203429428016,5976435995825813434,4286155331200550320,12685008144338494394,13899545862780683444,17838566538888942017,2179480544557869325,12807306926191347855,7351203578024342449,6030488075783046064,9002700814461714887,5409865190116473487,13515049682995408781,12686793305023623444,5450398643314082244,5816597978592005034,2355934082661846286,4272573590115749920,5421009040832880779,4286084871103382383,7203385417230128049,4251783992675147249,5451898735381125707,4278951499179036219,12950843674961687482,1184346303837703683,10159193532090450399,12948893665052412875,11308796739159831012,13333195176938505775,13020093695792494519,674564]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_6 : List (List Nat) := [[w3,w0,w4,w1,w83,w7,w2,w5],[w3,w0,w4,w1,w7,w2,w5,w10],[w3,w0,w4,w1,w2,w5,w10],[w16,w3,w0,w4,w1,w7,w2,w5],[w16,w3,w0,w4,w1,w2,w5],[w84,w3,w0,w4,w1,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 433 [4275388377023427851,12774162753217683259,12811356327493960195,4254506440149502211,338813080999525662,4268119549732434022,16076758833660893952,18338589498158937985,15632352686390742837,2002726008732838132,13741811620225453339,17598774446749103294,11871364746329344804,4738263728472177227,18094087792710760207,1964725346845268987,17359565527257652251,13024338927148840032,4614488348301770430,18107163065391575106,10665812557661163188,8019578651650288459,4968677855893518550,17858020125802777419,1241811458060431652,12686142156154420171,4258703975307191219,4674470585256581916,645066221195342771,5165424878902555999,5421133345777720123,4800638445195377467,2157294706944946609,5280822685397566121,13547957639026780992,17613659458025186207,1005566173826980900,1962219297144314757,13020394438315269947,17359036011718671681,14173879708192846995,6866658813369695179,16450325370081095503,5300529729826964401,17930154702808510283,12811556840124576038,13449069833021931972,2157476058271822772,12734219325595799545,17632635634154759680,4934441]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_7 : List (List Nat) := [[w3,w0,w4,w1,w7,w14,w2,w5],[w19,w3,w0,w4,w1,w7,w2,w5],[w3,w0,w356,w4,w1,w2,w5],[w3,w0,w4,w1,w2,w5,w64],[w12,w0,w4,w1,w2,w5,w9],[w6,w12,w3,w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 566 [2220076296418931979,1297610911976912106,5420357352829329887,14173226002170351760,13821330700043529395,17294865695582692531,17632636672926239261,1010126721025854329,5404402341073171823,5428228547571659498,4272639460523100945,6938646909891773360,12329636537555007035,2315048118697044494,12173706676037529679,12989776575259369547,1567554009771061252,3105428624055013920,2381888674219103665,3103737848782708523,2387225703657188114,3110581121132865200,11971238993251598626,12766318120178680322,6569444722247555861,2025243360496890411,12805171400723362036,4634702377798386110,17357331319604188188,14897543377930900614,3121645737198568532,10666023949106590804,13065705079048606980,5066356416102708562,3122771654285298164,14236175247230350635,18109067312490719827,18157211599575776085,13059478980918197367,8045387493967421375,16138366068991182587,14212394013215552689,17671162836393708195,14241953171404438676,13046641559022318932,17638919641195478975,13668444567075341591,12766345045711433753,11464389898248727325,3292149872164839194,3137795264359698987,15792864942445235640,12815856800586666203,1211698745978239771,14551455790189949403,15792957499175066097,13478180751885196075]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_8 : List (List Nat) := [[w12,w3,w79,w0,w4,w1,w2,w5],[w56,w12,w3,w0,w4,w1,w2,w5],[w12,w3,w73,w0,w4,w1,w2,w5],[w12,w3,w0,w4,w1,w2,w5,w24],[w40,w12,w3,w0,w4,w1,w2,w5],[w53,w12,w3,w0,w4,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 412 [1346916800754889131,12356605283621998816,16215972145168823808,1382970183990818737,1519056312881296158,12357930845195023118,1383075270763784968,3106000165650025387,12347380086880254643,6952285730778034698,12356658547570032646,11750756192531380812,5993198143569860011,382903826221237547,1423664497558880342,1034261459471754661,6173084147245994321,10376892007255527649,217369078146997001,15109579853817594576,5554294372166717874,2237815476572561631,12811381574363894269,15216877822746041852,16108282929740773874,79565188074518977,16225115962946482435,12912156521883637073,689051911740927258,2241389912578333467,1521686090014069183,5787332358026834001,1539318338339295923,1539599814563802458,5408359928256877355,5766120816199599392,11500519926730020101,83931478431069]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_9 : List (List Nat) := [[w12,w3,w0,w4,w1,w14,w2,w5],[w19,w12,w3,w0,w4,w1,w2,w5],[w0,w4,w1,w2,w13,w5,w9],[w6,w3,w0,w1,w2,w13,w5],[w3,w79,w0,w4,w1,w13,w5],[w357,w3,w0,w4,w1,w2,w5],[w21,w3,w0,w4,w1,w13,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 646 [5765545430343819429,7281763331154386421,5766109796647175510,6508260142132580533,18419968032244083386,18012898024222488041,11901695625755216725,3841820806771594155,11629244950468321328,13596678105335796139,768764602547352346,459396964930292402,12329449140514671280,12745092490349685531,6537736548745223665,4403939954915214643,27029333252574976,652740711242139142,650489083646773519,651058219309723657,1942742380828885222,2159143828640888326,11321475930697936765,434139994853344768,11989110418009227494,1153211810178928656,1157757193253585120,18137086487987728827,4644887067704605,1045644938232466945,15122857259957034480,1013553037023764235,17359125317229026800,1153338748077931805,2162144637791830139,4521196376914801,6980597570725807537,8863383202815868944,8871538250377408001,13118430944266972479,64772266417172487,8893210725985327232,11999753282747336747,1009505090765128059,8910284430380137249,36037258112629514,4469277684991557640,28761059527493640,1369956385492820002,6964595148432878640,11748079465760056067,990800144882336635,12911873299888020976,3594034337824316935,8876841393233539883,3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_10 : List (List Nat) := [[w30,w3,w0,w4,w1,w2,w5],[w3,w0,w4,w1,w2,w13,w5,w8],[w25,w3,w0,w4,w1,w2,w13,w5],[w3,w0,w4,w1,w14,w13,w5],[w112,w3,w0,w4,w1,w2,w5],[w6,w76,w3,w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 502 [12839897859297325435,7134713056323109671,2158077099761872950,9778924133314165518,8909100458891226235,17910191640958171955,8888760254569430301,8878895278044117811,3702912404402109235,17849540063673382063,16148502788177092125,13240221948466654896,145811171102892798,7568590583156289627,241776331823035991,461248864928337411,2158460553857794935,8891294107102064766,4013758462144232180,8134454079118312283,16275784079544363827,6980410304030160441,3491172826144906737,3810572080524682131,818251343652401166,797313854953535744,2159089761504334006,15122807018727279517,1009087861754277902,10416931515652354054,10403421440169094144,6947895199701965065,12637204037204239995,12746882806424756326,2622852028934938727,17610810946912600544,432708843215021626,1946039924110853732,6938428552038621626,12707751860684983744,7928878540342902277,434039353802752102,13514748387974864902,16193567335620784352,191365224849426]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_11 : List (List Nat) := [[w76,w3,w0,w4,w1,w15,w2,w5],[w66,w76,w3,w0,w4,w1,w2,w5],[w6,w3,w0,w1,w2,w5,w9],[w3,w222,w0,w4,w1,w2,w5,w9],[w3,w0,w4,w1,w15,w2,w5,w9],[w37,w3,w0,w4,w1,w2,w5,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 384 [2458405403457151104,6591868749713093088,4255322068067233659,16183043011595907808,14883678118086065,1006467518581416107,16181621480507550531,12337013265477012148,6776423066277044272,16069903125058805931,1153253616742501601,16275728248055132384,17352665188990519743,1153151565033091222,1153253565745987856,52841438446231776,212195982202434015,17428890215798534623,9159756179325280501,2157235155944141279,1015767326990065839,179582263591176976,4674796946680045390,16077270887249539551,12969013409727099104,18157207619528494607,18370709708260680203,5827412589555552144,1216552098508508665,10647083806243291649,54089718599381648,17490062490259619852,5116663544397565997,3471695535101108034,17447140945151926850,3310427276264362029,89511576793186400,12817367882168926478,80519096248053232,18005667485376896814,206932434631036973,85514]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_12 : List (List Nat) := [[w66,w3,w0,w4,w1,w2,w5,w9],[w3,w73,w0,w4,w1,w2,w9],[w3,w0,w4,w1,w2,w5,w9,w24],[w40,w3,w0,w4,w1,w2,w5,w9],[w40,w3,w0,w4,w1,w2,w9],[w3,w90,w0,w4,w1,w2,w5,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 401 [17951385545883049739,28725856896135213,3101633251379437378,16071977852714803010,16145432218770431490,5701592389848793632,3436457673500196794,3472539392843399091,3113821410103313,1199911380573683897,4521196425056438,13190481462689869297,72339137751420688,10583618072750330158,16073679056836886704,823906990991389202,9079904324833641502,4912587377801814076,11664453740475454175,16145477249305477184,144763908710736306,16196898857796248702,4930881145447833665,319198202203271664,72076290327318961,16145423381907312641,121890352596783216,968011897111583504,4504896726054897,1359824309575352577,17545747089256939783,653830381240184887,792827095893114628,11614211555689631343,2355383764776783792,16104321493206307808,16225903289979046930,11853835]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_13 : List (List Nat) := [[w3,w0,w4,w1,w2,w5,w9,w91],[w86,w3,w0,w4,w1,w2,w5,w9],[w55,w3,w0,w4,w1,w2,w5,w9],[w55,w3,w0,w4,w1,w2,w5],[w3,w0,w4,w1,w2,w5,w9,w8],[w3,w0,w4,w1,w2,w9,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 467 [16158945268216065819,2603275395545698883,4630760363393082379,17600105685556735476,297838867690230317,1289336126754020100,12696260829266424288,5412748075054480911,4468735072670859744,16168536139368685316,16109569673209252676,2512739469433550626,5350469874417119416,1124194429836464139,4661824710911242425,3311274108633931585,16071951029632651074,2512905435291367714,794235257341653179,2449973735951741214,2499698660767477961,13123492278234325727,72351859975774304,792828182586765840,12682336320357447695,16149943456714719408,16184540337439514642,153128665232705971,4619315964752363552,17661785839308402715,4644415245978493485,289360682227351584,3311633040392274036,4644415181104739570,4738994427779891296,17589964052131173396,13813017037719739248,8194048949766500799,1382026404326805943,18105017917334294004,9132939385437550415,3665809347772682975,14631619265047905298,12991956818852532148,4840792079731518332,16673220776599432004,13424869043935605826,725697704]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_14 : List (List Nat) := [[w25,w3,w0,w4,w1,w2,w5,w9],[w60,w3,w0,w4,w1,w2,w9],[w3,w0,w4,w44,w1,w2,w5,w9],[w3,w0,w4,w1,w2,w5,w9,w10],[w43,w3,w0,w4,w1,w2,w5,w9],[w17,w3,w0,w4,w1,w2,w5,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 443 [2351077223376558916,5117296870460506116,4912093607257977284,16087104434904720730,289360957640307441,3665736253039718516,12713856379929166968,12739276043426242928,17801446061367916300,792836944255018765,6968864108767317499,284253446269170400,651052377631105056,16080959016465533230,792739090532383026,795818063873942795,5815566637253656501,12691230740175707918,17303637958815772848,16937458414731874861,306441306742131467,824171145349562550,12732875911145950475,17343558652144049999,1948663610507768621,1949567920230227963,17722191535365112244,2512802782305849645,3311342270690755594,17611032374566779795,12989705975625944033,12982545654995092494,12971563213202337265,14141800114213774336,16520640612955714897,3311308107324448576,4898595104310117601,16370018615498355755,794619300805884596,306257487776057867,792986153111978166,17776235473573456651,828413821127101226,2512747105617515231,13464407235441651894,12732911095507004912,15217088078619633392,16194878086375989003,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_15 : List (List Nat) := [[w17,w3,w0,w4,w1,w2,w5],[w3,w0,w4,w1,w14,w2,w9],[w19,w3,w0,w4,w1,w2,w9],[w3,w0,w358,w4,w1,w2,w5],[w3,w0,w4,w1,w215,w2,w5],[w6,w99,w3,w0,w1,w2,w5],[w40,w99,w3,w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 493 [12685363635253457163,2355967742601535408,10428563156199686879,4395708735161823405,1205287947872264374,13461462492803805195,16118586307964353232,15123298383081553848,18427279358680806138,15267149659628310573,13047736541482368963,4412961367774134192,15267133170583014396,12696456530756681667,14070053424389631487,3131457504411599,1155166757448253625,16098815060722366219,3174459258626423249,4538921605259008,147213749449682945,505884060786100489,17798419861769683147,17345339799993017389,16072189481812214573,8117281648950051650,72446479195768331,3311835448068800782,11979685030684684404,13448223594731649546,17501095588337385377,3310157760062053389,17319510325853024336,4630510278392136237,16088070953268872800,11988692641403240242,5556102739345146368,877646335466032411,3316635055301862112,10376770811079372298,12777210338053214235,12682618144369521089,4818570590400020913,5765200160422502408,10736741696836038146,7039654348737309408,31771674144792677,9524542428133916167,16144578732484309216,2224941140946182166,1274676887198640352,217973019]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_16 : List (List Nat) := [[w99,w3,w0,w4,w1,w2,w8],[w6,w3,w173,w0,w1,w2,w5],[w6,w3,w0,w1,w118,w2,w5],[w6,w3,w0,w209,w1,w2,w5],[w6,w3,w0,w1,w2,w359,w5],[w6,w3,w0,w163,w1,w2,w5],[w6,w3,w0,w1,w2,w5,w106],[w6,w3,w0,w107,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 370 [195067842947827483,1954742755608956423,1972666460744562944,630749160696557904,1963011993737899504,10739144670908581120,4509097642558816,12538321095751697121,16145686212145905681,11172895973032599056,16145856640175931648,12983297220192243728,102186073400820447,16838966359891090331,1286644654507388418,1733114959754271643,12684864302069440256,9844308700224401417,16071570318321442560,16142358985155972930,1158797385710758321,700784735000113840,3312873683477726896,9235508109503041829,187759210650267649,10007045653617713840,11181088971456372766,1368534350492631264,2296853972851039153,15060055305530409089,1011075700103438109,16188735528066416136,698228443820657080,383614444452896654,3391211646081765886,527729366135447315,2145442574]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_17 : List (List Nat) := [[w6,w3,w0,w1,w15,w2,w5],[w6,w66,w3,w0,w1,w2,w5],[w6,w3,w0,w1,w2,w26,w5],[w6,w56,w3,w0,w1,w2,w5],[w6,w3,w0,w1,w2,w5,w24],[w6,w53,w3,w0,w1,w2,w5],[w6,w3,w0,w123,w1,w2,w5],[w6,w3,w0,w1,w2,w20,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 328 [698069002482618384,1648489047336364464,2454984177130844178,81066444794491409,38454332051450638,9371578863626354722,12843705257985463007,12150707310956329,5971528008755511451,137410369962451643,15785135445797184030,153368755246203569,18303387550945773232,13482564926929166087,16177071560540062944,76007069837017199,17433700024751884350,1288236261519122471,18302913169730769967,5623961154792587789,18306218650405524191,16086296078895472390,1458916556364713810,72166304894553503,580680689670533808,578853841708047262,613299374004911624,1045270176800448187,16177070649396738945,612730540079974531,16069098615966195518,7124429078577152610,3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_18 : List (List Nat) := [[w176,w6,w3,w0,w1,w2,w5],[w21,w6,w3,w0,w1,w2,w5],[w6,w3,w0,w223,w1,w2,w5],[w6,w3,w0,w1,w2,w5,w8],[w25,w6,w3,w0,w1,w2,w5],[w60,w6,w3,w0,w1,w2,w5],[w6,w3,w0,w1,w14,w2,w5],[w6,w3,w0,w1,w2,w5,w224]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 362 [1218429864076503040,17906313115629381632,16071104639254087213,9259542155612391010,13527602377007171584,578713358413367298,15780853923941744648,16145651462305603627,15833340155911987335,16202551772568477440,15792716589275410879,15843115592188963803,10127477086775801824,7124551732790832624,153293525368179129,14758822703863775195,486936175066345478,6988287957094974175,147883076015223148,1598197471608208898,16086310027381113051,3310393074054598242,66911979174889479,15785873199586721200,2449990897873613535,3976107669198864939,15842334376845838379,12875793468247371916,12875829190539139842,560552808201661,16153006687550370271,986530052273520054,1288142940517097454,2295447118330454029,16158666921315369979,536736522440650863,13520927239895542542,8277343929591795359,16207643558659555593,12046549353903365618,16081793943059959216,9862916972952292962,3624542245216272]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_19 : List (List Nat) := [[w19,w6,w3,w0,w1,w2,w5],[w225,w6,w3,w0,w1,w2,w5],[w3,w0,w360,w4,w1,w2,w5],[w3,w0,w4,w1,w2,w5,w210],[w22,w3,w0,w4,w1,w15,w2,w5],[w22,w3,w0,w4,w1,w2,w5],[w33,w3,w0,w1,w15,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 374 [17933352273521277152,13478708594545313581,2158314989087865663,4602949496339423407,969082670834125744,9223912656734313230,16230411334922035168,16145686212159660289,12754211741212082448,1013319919537754376,1288048601740283418,7926617978808627679,1984779979904974984,17428717303970610693,12714189699053125900,12837141697620213250,1183086647884907186,17708683708552740894,16112522811353947331,11212571235052563904,8277380481083825953,17704265255566909726,84176549005363245,3146892013977018113,6557666427002776412,9430258354545976758,4624622334819970547,2184065765958881538,16094764659310177372,17374255001783508721,1302123111085344045,2098419804218924818,7506926314767654175,9430356349217680882,13406980468274797352,7935876591246844905,12888025660652509964,4477112110716759596,10656113045152850444,3063256279006413535,129539909929]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_20 : List (List Nat) := [[w33,w3,w0,w1,w2,w5],[w21,w3,w0,w4,w1,w15,w2,w5],[w3,w0,w4,w1,w15,w2,w5,w8],[w3,w0,w4,w1,w41,w15,w5],[w3,w0,w4,w1,w41,w5],[w32,w3,w0,w4,w1,w15,w5],[w32,w3,w0,w4,w1,w5],[w3,w0,w4,w1,w2,w5,w119]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 567 [14535662632777259449,2507201631898801840,6583028714201664363,2788409440275128217,11050526823952243497,14424449264543040223,589415955023540240,12961541916025324302,3312315851611278085,3522092045409737576,194183192559750704,10020775587892015902,8428349122391686575,16080996934568455954,7732696298300318160,10097224244886917634,54056439108282633,1009562967548759536,5116668081902610178,16151077397058477890,194420078439227171,15271877426671452386,2331557344559431599,9587135253196463,17294387719103707570,12889317672191394003,15050787927285762489,3317326495514364195,731186236762381147,17336888386803327550,6582869848508432339,3310149921746745088,7928878987047207061,13284355426440207195,2914492126427049605,11205535869081626715,2904666704882890907,11180219199930707498,9822219018378203359,11207693348287032872,17450367195732412571,2751172603848206381,7523377975193658926,3208852712324491882,17910191653501446188,3208395144156456237,5757902659926123208,17415450111577366632,306246654517648355,2312930399715737883,12686118844891136512,10664687105564777225,2513083360396116162,2747202675260021504,8778]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_21 : List (List Nat) := [[w97,w3,w0,w4,w1,w2,w5],[w19,w3,w0,w4,w1,w15,w2,w5],[w3,w65,w0,w4,w1,w2,w5],[w3,w0,w4,w1,w2,w5,w165],[w37,w3,w0,w4,w1,w2,w5,w8],[w3,w100,w0,w4,w1,w2,w5],[w3,w0,w212,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 451 [4982999032666900,12970530290706592802,154248718382400034,17415449467564327346,17582083023164087051,144150381071704109,17295245268966587906,9430326538004783345,16145449941448269903,16168518609108807158,3310623030163408417,563195204727922568,16069004540500814638,409862776269176978,428141160895091118,6930460444042723553,655574875033886737,1252282356305366544,75999442055926240,7926618391123656720,1994547922412175496,16077289223045099967,401628683942561538,16187309770438017598,5621141054071320049,16151067179306291935,17577840728540305233,3317693731714969073,194746019973774853,1302122119370058622,17391514949003193150,2450275986448663309,12689238944014930491,7327421468703437491,10583181706094573115,1164904941107555833,12831236022278541535,12763519245119884056,12832674454684384018,12836306444973487539,10571833080345603573,6583016619582337721,11054977662463434649,10786845379466570603,3124229935148536361,12501879705]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_22 : List (List Nat) := [[w3,w0,w4,w1,w2,w5,w172],[w19,w66,w3,w0,w4,w1,w2,w5],[w3,w0,w184,w4,w1,w2,w5],[w3,w0,w4,w1,w135,w2,w5],[w176,w3,w79,w0,w4,w1,w5],[w175,w3,w0,w1,w2,w5],[w57,w3,w0,w4,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 537 [13042916281181805344,206954483969708472,2671989374724677708,10098258923880480,16163466351564963842,5958268195567569223,17294436128043369141,3122771379416516909,17321721605784612907,13699046762928429,770602326042811187,14496507395188525744,4470581159778972128,10655652030769725611,556106599410151454,8863102818517217550,16824886361710395649,193962328081281025,1708466376088971184,535937731043299552,1195987249153499248,12326734101786336703,103706030014108383,12321948696268768688,11055777136081263360,548886718826154384,6557375985742797704,13093567068986959984,9703117207523876986,9673179563859410990,11024961423666513926,28710958905600688,589417948616067080,3317192693842968704,7714110566872124087,12446483730294407296,7926900496565012064,16143766389966962790,16154658360160946740,217020918704169008,4225341834802695683,229686939719959344,3473170328861016878,206963934000]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_23 : List (List Nat) := [[w3,w0,w4,w1,w2,w26,w5,w8],[w25,w3,w0,w4,w1,w2,w26,w5],[w220,w3,w0,w4,w1,w2,w5],[w3,w0,w4,w1,w36,w2,w5],[w3,w0,w4,w1,w2,w5,w74],[w3,w0,w4,w1,w2,w74],[w3,w0,w4,w1,w2,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 380 [16207081429827328864,6209918059673422029,1010776848430280752,5984727840157967071,217020518794792502,3702856314245047011,63927818752557878,733509509392302131,16168169159831782627,2296942326760595472,1728830568530682288,3463549663553102559,11748256568392749473,3488882795891788291,3111989932431771056,3657770357876458288,229124138202075840,11736155685220011824,263077273984249906,3311071712268967683,16186785240271872090,3314942131014705589,16070992874727932170,16153009586069964962,77089710339141106,117095104851804432,16166521540961109680,3310152765034726086,16184298719919923114,6963023561334263968,481892513136799770,8103067066180837408,3163092444672]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_24 : List (List Nat) := [[w28,w3,w0,w4,w123,w1,w5],[w28,w3,w0,w4,w1,w2,w5,w8],[w25,w28,w3,w0,w4,w1,w2,w5],[w28,w3,w0,w4,w1,w14,w5],[w3,w185,w0,w4,w1,w2,w5],[w3,w0,w166,w1,w2,w5],[w3,w0,w4,w1,w136,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 427 [3459609144961401603,251641928570078451,3521876344799691530,3459661728697221168,217017413258981856,5776480001811222192,1009774850885939936,14568569810146962932,3949110080566258438,3473085490334457904,12915939860862329702,3472328300716819250,12951279611365699120,9956878638512091185,17504444392632371,17861392867883261955,16071658351924124205,598725854347792290,611224552833474318,8897706209188710800,9779145342451151072,8901412470780760544,106793021927895775,36037653367064606,40694987196794888,4469664337046306824,14678671531615780898,12685715463305544159,10418761216549105670,38348798497949408,9995511636535455897,38282464598232705,612639085051773047,10378837184445679232,12353620655517306889,16172681477543592160,3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_25 : List (List Nat) := [[w3,w0,w208,w4,w1,w2,w5],[w3,w0,w4,w1,w120,w2,w5],[w362,w3,w0,w4,w1,w2,w5],[w35,w3,w0,w1,w2,w5,w24],[w35,w3,w0,w1,w2,w5],[w3,w0,w4,w1,w2,w5,w24,w8],[w25,w3,w0,w4,w1,w2,w5,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 360 [795179562005737728,1204167800754604817,792652354975477984,11060278838676160769,1228107145081260299,13189668923519336491,8072252496792313872,8498662589886184967,5841677976037578001,84995547731309279,9253949427877633,690986069478481925,6226754890381197461,2163511649373588998,16069404231555265909,15109734942785799346,12817362479265141172,10233517417269960177,16108815124998783490,11177378690500527538,12725772528814590384,14642924209565756937,1359806004858307039,411436014702169267,301187789426994672,169975818667885632,4891044632586128414,12889053675817091552,3121522462471507465,12702649178117587380,3099356427861630469,17428978584319443424,5621407141521820461,735210123319]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_26 : List (List Nat) := [[w148,w3,w0,w4,w1,w2,w5],[w3,w0,w4,w1,w14,w2,w24],[w19,w3,w0,w4,w1,w2,w24],[w3,w0,w4,w1,w47,w5,w24],[w3,w0,w4,w1,w47,w5],[w54,w3,w0,w4,w1,w5,w24],[w54,w3,w0,w4,w1,w5],[w3,w363,w0,w4,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 281 [1143932862751174880,15901978230659211296,16084878957940243970,157069315726243888,3316250557736030974,1972024750637772290,18304234035354906703,1983256949677906710,1872936705028833759,10233782400426234079,11024849400224416258,16106857957014572528,16068974313874328001,144678984908541136,8574954138759661934,1992264173638176736,1296475951651799519,2316222859312423132,720752578972918752,137925774056497312,2309593301656535210,3310955155700244512,1009282671533285275,1950078091011365649,1274818724078164736,12831066502614028768,12817264013146763537,72075190753893153,1945705045068705281,188443]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_27 : List (List Nat) := [[w3,w0,w4,w1,w168,w2,w5],[w40,w3,w0,w4,w1,w2,w5,w8],[w40,w25,w3,w0,w4,w1,w2,w5],[w3,w87,w0,w4,w1,w2,w5],[w3,w0,w169,w1,w2,w5],[w3,w0,w4,w1,w95,w2,w5],[w3,w0,w4,w1,w174,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 503 [17433738657865400592,108309789252067857,144150510257233696,194217879961338382,657532927309736814,1009336283427637536,122969509867841640,2629541775087624219,11385579527192334816,2594126470628761637,3738017384782049760,12974311081918857760,16177009988965768001,2355967409034117185,828935074928965888,16168123189117712399,2162303012251414704,15793546308939746201,13813349208279793247,824354309062156290,16514119350766996993,648535943594246656,8072245416433761801,689053079567364103,459609183344156619,144232837615242096,8574966313297473026,16129067061916869600,16133565959881708912,8072245056254580080,1104190053729300487,16151315784665465376,7629261598565093526,2163511649373588997,13402835666656736629,4286084528307015687,8896595015203217451,27829743056187399,9784412245526704,40694989613105787,12817367727758442649,13434263759898260151,1708688408755767043,4262616068576]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_28 : List (List Nat) := [[w3,w0,w4,w1,w364,w2,w5],[w132,w3,w0,w4,w1,w2,w5],[w3,w0,w4,w1,w2,w20,w5,w8],[w3,w0,w4,w1,w14,w20,w5],[w113,w3,w0,w4,w1,w2,w5],[w3,w0,w365,w4,w1,w2,w5],[w3,w0,w4,w1,w2,w5,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 611 [16153157918337663488,13249623149116395552,12538237830746799618,16724119406802503170,10956299669023889440,2189840719282614400,9799982382903624160,9570587474832048,6944559971925262344,12330862818663367648,12027965732659094240,1004692902384679659,10401914018357873442,217032621774901392,8432255565942904078,5489312233054163715,229686939765405024,11963155248320633691,11964443943818243574,12682808210560386566,25614635302257925,10419359626826156294,3311603690168004105,6930582867804554556,2622783909129493268,16169659066154041824,6559039884349804131,770601636412850203,17297693263595045302,6574704258564765229,17582165568038438400,459373784932305965,9802226986490791976,6927099614981694128,612630836797800462,12719256510006821560,16150163350659565958,9811124818270904450,7124835382356639968,10376774800603029510,5044061683156930587,15854448917569997386,3316062954174209792,7277856581868346118,434600389357097104,10040212788792527168,434085023135957685,28805349326718470]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_29 : List (List Nat) := [[w3,w0,w4,w1,w2,w122],[w3,w0,w4,w1,w2,w216],[w3,w78,w0,w4,w1,w2,w5],[w3,w0,w92,w4,w1,w2,w5],[w3,w0,w4,w1,w217,w2,w5],[w3,w0,w4,w1,w366,w2,w5],[w3,w0,w4,w1,w2,w5,w8,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 468 [12262038183545779640,17910191653507196715,7522843955890247213,14305235802474965083,3342436967272068738,6929819553460388384,7124414080418213894,10655692670328905734,8100395595871158416,3501830716337957744,8133557003105273594,1009694387738802103,3653443368643661459,249869724889986608,17512074385973710320,3500191926625290285,247701771477975856,1653733663033254003,145168533908893919,13970226203176665136,217064693111468080,3459612297466348291,3472278623638913840,4263513569967999776,16168123193749093131,17295195717626802352,9570402644821549,12684828193953022475,3115263555121045648,505450679320838411,75277728057701984,16153157918337663582,13249711110046617632,10232394821532974594,6620470537252514562,3815986228560075589,17601970459714122837,12971494906039139373,3311537905210166863,4677907728088358659,1394135393376]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_30 : List (List Nat) := [[w27,w3,w0,w4,w1,w2,w5,w8],[w27,w3,w0,w4,w1,w2,w5],[w3,w121,w0,w4,w1,w2,w5,w8],[w3,w0,w4,w1,w2,w5,w8,w119],[w221,w3,w0,w4,w1,w2,w5,w8],[w61,w3,w0,w4,w1,w2,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 342 [5788538509582250053,6125652942655607216,1949584967634892113,16104324649568646389,16508818911397633122,3815024857408295349,1946964279300916508,5859279127944739161,13081637847614972336,8138481447104262226,5891191612860993307,16297948387491965723,17359090539000306715,3313948796564526637,1953248110334756201,13741825451999944533,6108547220357469390,12406838294103645998,158434135449460485,16163512385048161781,919542816685687382,1964725141384332670,919542809233146907,4632167738276926034,4630331553839066612,5675343972255663536,121627005862207262,4773913658912678478,18171449786894664112,13046134227058312160,10089560506329531473,16077293561005006933,6728623567731512114,18171449461824415010,17658056709357440496,983642942765]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_31 : List (List Nat) := [[w61,w3,w0,w4,w1,w2,w5],[w3,w0,w4,w1,w14,w2,w8],[w19,w3,w0,w4,w1,w2,w8],[w3,w0,w4,w1,w2,w5,w8,w114],[w115,w3,w0,w4,w1,w2,w5,w8],[w3,w70,w0,w4,w1,w2,w5],[w3,w0,w207,w4,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 611 [63633295886119445,3122877045614088736,13052872107567079541,10326925035585015298,2450058643787615736,8731899281362911744,7927753370608221701,25614360408753499,8097111281097048098,506503031655027423,11743350292862102262,53495572638594539,32334782084834015,5805180610738496223,8073794005609416448,16095868046021775504,3312212197562667970,12710689206267437165,7113119069935316465,4639880827045111302,124130583662078134,1946036671048486683,1004492030232249588,661448669167288542,12885606699451157168,16169615928119068933,12805032461253764210,8277406882582344769,4629770924199707648,5175444483302687552,16088040210737165573,369325263022851266,6392103503410824592,6551424552726824709,7279418329531281967,7300581493550942471,12913878852045712885,17417620671306052273,1962209458337318157,1953237445887339323,16069320348490216159,121805194972048082,3106079362057691359,13167401266941377083,9014829981430205281,8277351055729274907,14683058291088798386,12876834434866001083,12804495370315019186,12804781247581893809,338246836780839352,16078147680259211490,13310585170288118994,63807004817971970,12694242177959457458,2306408424523608098,3110580021621237424,135703950533058594,12203952048188174,3015346]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_32 : List (List Nat) := [[w3,w0,w4,w1,w218,w5],[w3,w0,w4,w1,w162,w5],[w3,w38,w0,w4,w1,w2,w5],[w38,w0,w4,w1,w2,w5],[w3,w0,w149,w4,w1,w2,w5],[w3,w0,w4,w1,w2,w11,w5],[w0,w4,w1,w2,w11,w5],[w3,w0,w4,w1,w2,w170,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 482 [12262038183545779640,17910191653510343211,7522843955890239277,14305235802474965083,3342436967272068738,3101168188644127472,17295916071188663179,626005239618604813,12234130869116971,147249268779038903,17933246511325092126,821345064298810150,12835787187694542342,17368977009473085472,12380007193959725,16145605922499464038,2307376686203604464,8072252496792707104,689053079567364103,6988183842390728699,16068895207366029318,16181599350498002546,6775384645563319910,12037553971389137154,3316546945914232877,1944995047768514572,12684682577727064866,1135434502511590048,8121972882722744240,608794092067746016,9585585327972384,504579118934655499,8100395596418910608,16094209202953595659,16100401850510127330,1202468225866036434,17356606886558872544,504968309778542596,661468402899627504,651059319039455241,3327587306385045038,424146841797649119,3316344802863033847,17411443388359041143,72706309419401997,55415845869716158,8972525449708174]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_33 : List (List Nat) := [[w3,w0,w1,w2,w49,w5],[w3,w0,w4,w1,w2,w52,w5],[w3,w88,w0,w4,w1,w2,w5],[w3,w0,w171,w4,w1,w2,w5],[w3,w0,w4,w1,w71,w2,w5],[w3,w0,w367,w4,w1,w2,w5],[w3,w0,w4,w1,w219,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 495) (nx := stop_x_7) (decHints stop_P 470 [2098110862719648288,8073142619542249312,3315214504999338719,6949055053431505003,9779088361885702,16275833538401489049,6493617692003889259,7218697390987891179,12046548490887563015,2666168629125456384,671046875206423264,28743455872144958,1991681936981221477,8863261887354222848,7353821956215463963,12803743754751967771,8863196827507340898,1010525272801284534,16069044878386393311,651172625709466258,124080845425239662,4467859237507040774,2159811232062320863,12713627178109755437,16168169377530392070,18064106331685777791,3311853156386422134,6946594477398450334,17297326570936929776,171143795406027053,12540713008135473518,16149451829495783526,2657230296962834017,18306512223778103312,1009419847288777480,10376893187089621035,734384299748270857,16069085365012988835,2522053188415327602,43069178599310128,7161620622664216723,3474023743154769971,15484907051235152]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8 : List (List Nat) := (((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3)) ++ ((stop_d_8_4 ++ stop_d_8_5) ++ (stop_d_8_6 ++ stop_d_8_7))) ++ (((stop_d_8_8 ++ stop_d_8_9) ++ (stop_d_8_10 ++ stop_d_8_11)) ++ ((stop_d_8_12 ++ stop_d_8_13) ++ (stop_d_8_14 ++ (stop_d_8_15 ++ stop_d_8_16))))) ++ ((((stop_d_8_17 ++ stop_d_8_18) ++ (stop_d_8_19 ++ stop_d_8_20)) ++ ((stop_d_8_21 ++ stop_d_8_22) ++ (stop_d_8_23 ++ stop_d_8_24))) ++ (((stop_d_8_25 ++ stop_d_8_26) ++ (stop_d_8_27 ++ stop_d_8_28)) ++ ((stop_d_8_29 ++ stop_d_8_30) ++ (stop_d_8_31 ++ (stop_d_8_32 ++ stop_d_8_33))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3)) (LevelN_append (LevelN_append stop_l_8_4 stop_l_8_5) (LevelN_append stop_l_8_6 stop_l_8_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_8 stop_l_8_9) (LevelN_append stop_l_8_10 stop_l_8_11)) (LevelN_append (LevelN_append stop_l_8_12 stop_l_8_13) (LevelN_append stop_l_8_14 (LevelN_append stop_l_8_15 stop_l_8_16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_17 stop_l_8_18) (LevelN_append stop_l_8_19 stop_l_8_20)) (LevelN_append (LevelN_append stop_l_8_21 stop_l_8_22) (LevelN_append stop_l_8_23 stop_l_8_24))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_25 stop_l_8_26) (LevelN_append stop_l_8_27 stop_l_8_28)) (LevelN_append (LevelN_append stop_l_8_29 stop_l_8_30) (LevelN_append stop_l_8_31 (LevelN_append stop_l_8_32 stop_l_8_33))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 231 = stop_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_9_0 : List (List Nat) := [[w3,w0,w23,w4,w1,w2,w5],[w42,w3,w0,w4,w1,w2,w5],[w3,w0,w4,w1,w7,w2,w5],[w12,w3,w0,w4,w1,w2,w5],[w3,w0,w4,w1,w2,w13,w5],[w76,w3,w0,w4,w1,w2,w5],[w3,w0,w4,w1,w2,w5,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 231) (nx := stop_x_8) (decHints stop_P 702 [1255214666366413729,1563166987139465484,2049383135919045658,2387237458109602257,13951144248363524385,10022393540300054288,1884502125668537074,1669444657377384234,2381296725614706956,13906220663862312751,12251979775354034978,13308254575353595568,722555846058320886,11560857947290928906,13942036211745560241,12684018920957417479,7928225061901086726,15284936246280237163,4369558700219313679,12088481835448437674,10032984165071142012,7059025245790859535,2254042952352526639,2248126413472529065,3416891311008184506,12266693516552552652,1057271950540524591,1120077961434737291,8444095640789009151,8466594634249925951,3133532872645782559,13166476588420664203,13164787738366621874,3132458237542185634,8982301411661576375,13310999115077957578,8983924226451356328,3110760222720732028,5747713162861054859,13415708250212398334,3137586965443742450,9797777495686689466,3183068962603334394,9198090392210710184,6595706340256541353,11991828681199683000,14424051615403866278,9973897268925212290,11556085626180912652,4591408945157285515,7451784392594859631,11560917159306714986,12065319807314075760,506381209873459056,8799593998774239402,972496229452744560,4470386061892184048,551460086986311945,14590720571462416135,17855220547429481639,12284262310909814740,13997714368116277991,8169331759330369011,7777874018331228074,2448904725223185911,212734332160619615,211721373493505852,13889153388425443132,2159329404227090099,6852499082184875781,6884803142608484533,1044482685108997110,48920490]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_9_1 : List (List Nat) := [[w99,w3,w0,w4,w1,w2,w5],[w6,w3,w0,w1,w2,w5],[w3,w222,w0,w4,w1,w2,w5],[w3,w0,w4,w1,w15,w2,w5],[w37,w3,w0,w4,w1,w2,w5],[w66,w3,w0,w4,w1,w2,w5],[w3,w79,w0,w4,w1,w2,w5],[w3,w0,w4,w1,w2,w26,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 231) (nx := stop_x_8) (decHints stop_P 752 [12713860888259492983,13796503338336651014,8102099357866358543,561398132764582407,558691577667977318,17295843480098049264,558691811326492789,8102101690024878192,14317179274588260096,7052473284221647305,17776498738561152690,15470104236197374780,984019863755117040,12740416319626730879,4104670840894479606,17969199261345140587,10364467605467647909,504226587710842357,1192057622670999919,108133776105738241,10017897487206194672,628448645733877424,10018414631431309831,10046276254619316336,193702535569258672,2788537596916041838,11172318636297073389,1365335918508052363,9177029118489366434,2371725312791920430,13310028857997643675,6567858734998693558,12738635714817274594,11199080918610409145,890406073267818252,6583008174375809218,9358298781066406799,18054075186013134705,7502418940798333596,10311557011740144242,12712263962513730316,11560917199982979846,506286453919084704,2165967611101191121,13164023136464765067,10017888394749480438,483820899398282091,16180282203891490955,12157663709502350002,903864026950334642,14319391521566917087,11725785128096019129,8253738179772987227,3110593214037041771,17705251508903971723,16080982563607671339,12876557015108495808,2716334179620719400,3137649029281426222,12876401615867489115,17704251261814616757,1226960554142663254,17873448923277859072,12713845366895084003,13187471388017624838,12713785376292407477,8552435772362764294,9833293747954151536,2337614978371027103,28712552204779522,61925225189239402,8115617027346924431,45039020671895408,11583434853280296972,12008438290260560847,765623137423353584,7715087320878]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_9_2 : List (List Nat) := [[w28,w3,w0,w4,w1,w2,w5],[w56,w3,w0,w4,w1,w2,w5],[w3,w73,w0,w4,w1,w2,w5],[w3,w0,w4,w1,w2,w5,w24],[w40,w3,w0,w4,w1,w2,w5],[w53,w3,w0,w4,w1,w2,w5],[w3,w0,w4,w123,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 231) (nx := stop_x_8) (decHints stop_P 693 [7712985492154786208,10063870403363123360,721313824250464928,1157706652402704250,7710191192337943066,722552520215390976,14946887237687445355,11457238762724042349,9732157709000248837,508571460272432906,9728234651512325815,2451936248890617995,9803280459258435840,355796194053617408,3316737328508174848,613299270929352969,507242780578154352,6981971254099640337,8100691981402861569,8141654288583034544,12715639799667951799,8553145070910877702,8072252496792285296,17640612986091617799,6845571880260160816,2157402488198661331,2308199266055483466,8576831370325844000,54044036805951680,481898396358074219,411428978832826124,2625361844284380400,5692698296932233355,11560916813736800262,8005718669323074159,482002839827213068,2787964506545238123,1006185564541579403,17380218898841931980,17300225063697612930,16149943476845719669,482002839733186674,8349945281789331566,13897950839534460407,7741811565921765132,628094278408040604,10376892187006142215,6958897120266424073,6845678201650769926,8552459331065356297,459490310580375696,788956797606037360,3130185393680419216,16068974314338302603,107812615445545184,14916045295982768235,650496024364137997,3106928489749409801,10049508820264644775,809427128054455]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_9_3 : List (List Nat) := [[w3,w0,w4,w1,w2,w20,w5],[w176,w3,w0,w4,w1,w2,w5],[w21,w3,w0,w4,w1,w2,w5],[w3,w0,w4,w223,w1,w2,w5],[w3,w0,w4,w1,w2,w5,w8],[w25,w3,w0,w4,w1,w2,w5],[w60,w3,w0,w4,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 231) (nx := stop_x_8) (decHints stop_P 675 [8208517043935622584,12277070326825383590,6594880094878620806,12817115254114256488,9685039938879904617,8539605600612017848,7389186488438253451,17773023412902033066,17917024273913247271,13305335937681106633,18275508841488020150,13094229239428196073,7434222713759254661,9851053047779337846,6586697388952565851,7910689741115406440,10045150851706349612,8575348331008681515,8100576063179917066,8103957562489503936,689061755022766192,506380041663955194,55714469860278391,8566005468945386383,508351506517822238,8341193687070998562,28713440020444938,60218078077583479,12691267354873683719,650496024364150274,506381217116675593,516639309745387271,13962318953316097543,17837381883226800584,1521636483553238199,2259714073084622620,10312834175591227851,2267771934692915397,2159448487622031870,13969962607640013708,14464649269885138618,10127601107585251528,14467453991115995335,10055263322434609008,9133827225171129319,11588289021343817486,3106672272067989131,3251027978187606923,876947571057855275,13198774161304685355,8698600098493343928,9061514960721981871,13308896351534132221,9051099970349789880,12876563600081875639,8031969799325268152,13198813500915840759,3130767768692693746,17358846482223511735,8980431673453665565,506286005307699312,506383135885258764,10018697184871384839,1798907014390800143,30663197201467143,28831432716452354,7698468352487]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_9_4 : List (List Nat) := [[w3,w0,w4,w1,w14,w2,w5],[w3,w0,w4,w1,w2,w5,w224],[w19,w3,w0,w4,w1,w2,w5],[w225,w3,w0,w4,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 231) (nx := stop_x_8) (decHints stop_P 408 [9798357218944352800,14386640286684739440,15850145139259737863,29537305884559111,8100580251262190082,8072824438076145776,851707479907668112,26755447348905835,8109712794849848839,9061769599261581152,506381662717177968,459400837102328667,990915779080750960,535371660702840304,722667250301471242,7667097401729353482,8576947643575895818,17325530770170574448,8073835957279845661,10045014887943833264,689061823742674800,13794532672233169146,31244474268020862,7274404487139696112,17798338350152222464,8103953781240622109,8074424100441256103,8576736535658301104,2339346711399826351,506274535277432834,2314851784735850615,45045931573903472,504534030325526023,30471]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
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
theorem stop_n_9 : 33 = stop_d_9.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_10 : List (List Nat) := [[w3,w0,w4,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 33) (nx := stop_x_9) (decHints stop_P 50 [11276059627403124092,8994523814641319292,16844060177563369775,1138570675344945393,4752177014083884028,18307025403420942333,2254042952461852448,729357684181906425]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18432365489215105745
def wit : Circuit := ⟨[⟨.and, [4,5]⟩, ⟨.or, [3,5]⟩, ⟨.or, [0,6]⟩, ⟨.or, [7,8]⟩, ⟨.or, [2,6]⟩, ⟨.not, [1]⟩, ⟨.or, [4,11]⟩, ⟨.not, [9]⟩, ⟨.and, [1,10]⟩, ⟨.and, [3,8]⟩, ⟨.and, [12,13]⟩, ⟨.or, [14,16]⟩, ⟨.or, [15,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 18) (p3 := 19) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127302__k13

theorem PEqualNP.Outside.V_meta_127302__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432365489215105745 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432365489215105745 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127302__k13.upper, PEqualNP.Outside.V_meta_127302__k13.lower⟩
