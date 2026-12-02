import PEqualNP.Defs
/- SPDX-License-Identifier: Apache-2.0
   Checker and bridge adapted from open-goat/pequalnp-proofs pull request #141322
   (V_meta_126997__k12.lean) by MiguelTorresPerez. Namespace and row payload changed. -/
namespace PEqualNP.Outside.V_meta_128019__k12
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
def w1 : Nat := 18446462603027742720
def w2 : Nat := 14757395258967641292
def w3 : Nat := 12297829382473034410
def w4 : Nat := 18446744069414584320
def w5 : Nat := 17361641481138401520
def w6 : Nat := 18229723555195321596
def w7 : Nat := 4244438268
def w8 : Nat := 18229723550950883328
def w9 : Nat := 18446744072277895850
def w10 : Nat := 3689348813882916864
def w11 : Nat := 2863311530
def w12 : Nat := 3472328296227680304
def w13 : Nat := 18422818335611355050
def w14 : Nat := 18446650250148948650
def w15 : Nat := 18446744072850558156
def w16 : Nat := 47851476196393130
def w17 : Nat := 187647121205930
def w18 : Nat := 18446742978492890880
def w19 : Nat := 18446744073456906480
def w20 : Nat := 18446744069987246626
def w21 : Nat := 2459565876494606882
def w22 : Nat := 281105609588650
def w23 : Nat := 71776849222369450
def w24 : Nat := 18446744073692839680
def w25 : Nat := 18446744073709486080
def w26 : Nat := 18085043209519168250
def w27 : Nat := 18432388630850633676
def w28 : Nat := 18446687779573189836
def w29 : Nat := 723401728380766730
def w30 : Nat := 18442521884633399280
def w31 : Nat := 17216961135462248174
def w32 : Nat := 18446727516610621680
def w33 : Nat := 225176545447116
def w34 : Nat := 6076574518398440532
def w35 : Nat := 71777214277877760
def w36 : Nat := 281470681743360
def w37 : Nat := 1085102592318504960
def w38 : Nat := 12297829379609722880
def w39 : Nat := 6148914689804861440
def w40 : Nat := 12153149036796881064
def w41 : Nat := 18374403899456662186
def w42 : Nat := 3689348814455579170
def w43 : Nat := 144680348505778858
def w44 : Nat := 278159262022908
def w45 : Nat := 3617008641903833650
def w46 : Nat := 18446648042535757992
def w47 : Nat := 4289396650
def w48 : Nat := 18422255377067868072
def w49 : Nat := 4294945450
def w50 : Nat := 18398892597507587840
def w51 : Nat := 18446556426588323840
def w52 : Nat := 18445899635877805824
def w53 : Nat := 18446740762289700864
def w54 : Nat := 3684563667122271010
def w55 : Nat := 3689330050029789730
def w56 : Nat := 18446463685359501564
def w57 : Nat := 18374967941746720764
def w58 : Nat := 3689348814738567936
def w59 : Nat := 3689348814741897216
def w60 : Nat := 18374403900871474942
def w61 : Nat := 70932776479359228
def w62 : Nat := 14902075604643794638
def w63 : Nat := 14757395259540303598
def w64 : Nat := 4278124286
def w65 : Nat := 14974415777431342284
def w66 : Nat := 12321755120565660330
def w67 : Nat := 12297923206033615530
def w68 : Nat := 1012762419733073422
def w69 : Nat := 57421771435671756
def w70 : Nat := 12659530246579202730
def w71 : Nat := 144680345676153346
def w72 : Nat := 1083695196212432650
def w73 : Nat := 1085097073538173450
def w74 : Nat := 71495735022846206
def w75 : Nat := 280366875213566
def w76 : Nat := 18446744069448270338
def w77 : Nat := 4294770684
def w78 : Nat := 4294966524
def w79 : Nat := 15987178193492639744
def w80 : Nat := 13527612320434006698
def w81 : Nat := 18446744069414628010
def w82 : Nat := 18446744069425725610
def w83 : Nat := 4293984240
def w84 : Nat := 4294963440
def w85 : Nat := 6148914690950186052
def w86 : Nat := 6148914691152302160
def w87 : Nat := 6148914691230946560
def w88 : Nat := 6148914691236495360
def w89 : Nat := 3689348814691381296
def w90 : Nat := 18446744073659022588
def w91 : Nat := 66992066674950382
def w92 : Nat := 262705969688302
def w93 : Nat := 281251638476748
def w94 : Nat := 17940362863843014904
def w95 : Nat := 18413248040372076424
def w96 : Nat := 17365019232399323388
def w97 : Nat := 9838263505978427528
def w98 : Nat := 280375465148160
def w99 : Nat := 14757395259809791742
def w100 : Nat := 3689348813916602882
def w101 : Nat := 18206079296368868520
def w102 : Nat := 18229630835441313960
def w103 : Nat := 18229723553780508840
def w104 : Nat := 18229723552365696084
def w105 : Nat := 14757395259826438140
def w106 : Nat := 14757395259826633980
def w107 : Nat := 3617008641634345506
def w108 : Nat := 18229722472863562752
def w109 : Nat := 18229723555178806272
def w110 : Nat := 18229723555195256832
def w111 : Nat := 3688504376926679856
def w112 : Nat := 3689345503322124336
def w113 : Nat := 4210752250
def w114 : Nat := 1414812756
def w115 : Nat := 4291624908
def w116 : Nat := 4294954188
def w117 : Nat := 12297829383887847166
def w118 : Nat := 6148914326164296960
def w119 : Nat := 4294967040
def w120 : Nat := 18446744073423220462
def w121 : Nat := 71776995251257548
def w122 : Nat := 4919131752989213764
def w123 : Nat := 18374967589559402410
def w124 : Nat := 18378344610675883788
def w125 : Nat := 868082074056920076
def w126 : Nat := 11574427654092267680
def w127 : Nat := 264913582878960
def w128 : Nat := 14757395259825520622
def w129 : Nat := 3689348813885145122
def w130 : Nat := 14757395259826630382
def w131 : Nat := 3689348813882925602
def w132 : Nat := 18374966859425972136
def w133 : Nat := 18446462603027785896
def w134 : Nat := 47851476201898238
def w135 : Nat := 187647121227518
def w136 : Nat := 18446462603027742972
def w137 : Nat := 18374966859414962172
def w138 : Nat := 14902075605182770926
def w139 : Nat := 3688504376923534080
def w140 : Nat := 3689345503322112000
def w141 : Nat := 14757395259826634700
def w142 : Nat := 17506321826814554866
def w143 : Nat := 18446744069583014410
def w144 : Nat := 14766965554206919918
def w145 : Nat := 17364456273855836410
def w146 : Nat := 18182435037542415444
def w147 : Nat := 14757432788391882478
def w148 : Nat := 17361652519204354810
def w149 : Nat := 18229538115687306324
def w150 : Nat := 6076574521228066044
def w151 : Nat := 15987178196928613580
def w152 : Nat := 12153149038211693820
def w153 : Nat := 18446744070829397076
def w154 : Nat := 6147507294877799760
def w155 : Nat := 6148909172203540560
def w156 : Nat := 216176084926922496
def w157 : Nat := 217017211338817536
def w158 : Nat := 2829625512
def w159 : Nat := 12297829379643408898
def w160 : Nat := 18374966859431477244
def w161 : Nat := 16515324
def w162 : Nat := 18446462603027807484
def w163 : Nat := 64764
def w164 : Nat := 18158790778732477692
def w165 : Nat := 18229445395933363452
def w166 : Nat := 18445899635894321148
def w167 : Nat := 18446740762289765628
def w168 : Nat := 14757395259776105724
def w169 : Nat := 12297829381900372104
def w170 : Nat := 572662306
def w171 : Nat := 3689348595698578176
def w172 : Nat := 4008636142
def w173 : Nat := 1085102592486935050
def w174 : Nat := 1085102592520621068
def w175 : Nat := 18446612720724707464
def w176 : Nat := 17651002172490708212
def w177 : Nat := 18446463333172183210
def w178 : Nat := 17361654726817545468
def w179 : Nat := 18446500132451983906
def w180 : Nat := 18446639212082995360
def w181 : Nat := 18374779942438196480
def w182 : Nat := 9982943851654580874
def w183 : Nat := 18446515585744318512
def w184 : Nat := 12297652773417781770
def w185 : Nat := 12249977906276641280
def w186 : Nat := 3689348814740796194
def w187 : Nat := 1085102592570298114
def w188 : Nat := 281470681808674
def w189 : Nat := 3689348814741905954
def w190 : Nat := 1085102592571146754
def w191 : Nat := 71777214294589474
def w192 : Nat := 3689348813933380354
def w193 : Nat := 3689348813933445634
def w194 : Nat := 3689348818127355132
def w195 : Nat := 6148914691522848358
def w196 : Nat := 3722239452
def w197 : Nat := 3722304732
def w198 : Nat := 3689348813933445888
def w199 : Nat := 18446744069650386446
def w200 : Nat := 17213020425657839328
def w201 : Nat := 17216945682169913568
def w202 : Nat := 17216961135226446048
def w203 : Nat := 16204198715964976878
def w204 : Nat := 17216960113260031488
def w205 : Nat := 17216961135446650368
def w206 : Nat := 17149969068802895598
def w207 : Nat := 17216961135462187008
def w208 : Nat := 17216698429492621038
def w209 : Nat := 4076008178
def w210 : Nat := 18446744073490592498
def w211 : Nat := 1085102592352190978
def w212 : Nat := 18446744073695067938
def w213 : Nat := 71777214280106018
def w214 : Nat := 18446744073709494818
def w215 : Nat := 281470681752098
def w216 : Nat := 15987178195783288968
def w217 : Nat := 15983518966682279376
def w218 : Nat := 15987163847729205456
def w219 : Nat := 15987178196995985616
def w220 : Nat := 3399988123170644514
def w221 : Nat := 15987177248027172096
def w222 : Nat := 15987178197200461056
def w223 : Nat := 2521772795535434274
def w224 : Nat := 15987178197214887936
def w225 : Nat := 2459809817752117794
def w226 : Nat := 18446744070256734770
def w227 : Nat := 842150450
def w228 : Nat := 18070969245931993800
def w229 : Nat := 18084988019189401800
def w230 : Nat := 18085043208677017800
def w231 : Nat := 14468034568457485050
def w232 : Nat := 3689348814725067314
def w233 : Nat := 18085042135777344000
def w234 : Nat := 18085043209502784000
def w235 : Nat := 18014673391599680250
def w236 : Nat := 18085043209519104000
def w237 : Nat := 18084767257870400250
def w238 : Nat := 18446744072884244174
def w239 : Nat := 3469659854
def w240 : Nat := 17723342343897129120
def w241 : Nat := 17709549861013353924
def w242 : Nat := 17723288258805613764
def w243 : Nat := 17723342344503477444
def w244 : Nat := 4268070196621216266
def w245 : Nat := 17723341293061797120
def w246 : Nat := 17723342345312728320
def w247 : Nat := 792364149941864970
def w248 : Nat := 17723342345328721920
def w249 : Nat := 723672160996559370
def w250 : Nat := 18446744070272463650
def w251 : Nat := 857879330
def w252 : Nat := 18422762114489437320
def w253 : Nat := 18422818334753475720
def w254 : Nat := 14738254669346963370
def w255 : Nat := 14974134298210127822
def w256 : Nat := 18446744069666901770
def w257 : Nat := 18422801799987261600
def w258 : Nat := 18422818335359037600
def w259 : Nat := 17339123139651239850
def w260 : Nat := 18422818335611289600
def w261 : Nat := 18422537230001831850
def w262 : Nat := 18446744072852786414
def w263 : Nat := 3438202094
def w264 : Nat := 3472891254771167282
def w265 : Nat := 4042977530
def w266 : Nat := 18398892596081502720
def w267 : Nat := 18398836449405684804
def w268 : Nat := 18398892596656393284
def w269 : Nat := 3727629994842259626
def w270 : Nat := 18398876083363901520
def w271 : Nat := 18398892597261168720
def w272 : Nat := 1130139275798118570
def w273 : Nat := 18398892597513093120
def w274 : Nat := 48132216733696170
def w275 : Nat := 18432294880304474760
def w276 : Nat := 18446744070273573410
def w277 : Nat := 858989090
def w278 : Nat := 18446650249289959560
def w279 : Nat := 14757320200978148010
def w280 : Nat := 18442428082547632800
def w281 : Nat := 14974414673675275982
def w282 : Nat := 18446744069667228170
def w283 : Nat := 18446650249896304800
def w284 : Nat := 17361553176863419050
def w285 : Nat := 18446650250132236800
def w286 : Nat := 18374873400943291050
def w287 : Nat := 18446744072850566894
def w288 : Nat := 3435982574
def w289 : Nat := 3472330503840870962
def w290 : Nat := 4042324730
def w291 : Nat := 18446556425156689920
def w292 : Nat := 18432201129758315844
def w293 : Nat := 18446556425729360964
def w294 : Nat := 3689498931579890346
def w295 : Nat := 18442334280461866320
def w296 : Nat := 18446556426335703120
def w297 : Nat := 1085279201373760170
def w298 : Nat := 18446556426571633920
def w299 : Nat := 71964131254643370
def w300 : Nat := 3617008641870147632
def w301 : Nat := 6144129546477961164
def w302 : Nat := 6148895929387699404
def w303 : Nat := 6147507297740455920
def w304 : Nat := 6148909175066849520
def w305 : Nat := 6148914329027608320
def w306 : Nat := 18432388629420092040
def w307 : Nat := 18446687778141538440
def w308 : Nat := 18442521883202071200
def w309 : Nat := 18446727515178967200
def w310 : Nat := 14974415777465028302
def w311 : Nat := 18446742977061235200
def w312 : Nat := 3472328296261366322
def w313 : Nat := 18432388627989550404
def w314 : Nat := 18446687776709887044
def w315 : Nat := 18442521881770743120
def w316 : Nat := 18446727513747312720
def w317 : Nat := 18446742975629579520
def w318 : Nat := 3544668469048913968
def w319 : Nat := 12288259088664297420
def w320 : Nat := 12297791854480444620
def w321 : Nat := 12295014591186927600
def w322 : Nat := 12297818345838735600
def w323 : Nat := 12297828653760249600
def w324 : Nat := 18446744072244209832
def w325 : Nat := 18374403896593350656
def w326 : Nat := 18302063723772116992
def w327 : Nat := 6148633211964773716
def w328 : Nat := 18445899631599550464
def w329 : Nat := 12321473641299487486
def w330 : Nat := 18446744069431099644
def w331 : Nat := 6148913587429921876
def w332 : Nat := 18446740757994799104
def w333 : Nat := 12297922102227042046
def w334 : Nat := 18446744069414649084
def w335 : Nat := 6148914691219674196
def w336 : Nat := 12370169555294268074
def w337 : Nat := 18446744070845125956
def w338 : Nat := 18446744069667032844
def w339 : Nat := 18432372086636605632
def w340 : Nat := 18432388630598185152
def w341 : Nat := 17348130476347162572
def w342 : Nat := 18432388630850568192
def w343 : Nat := 18432107379212222412
def w344 : Nat := 18446744070846235716
def w345 : Nat := 18442465603381939392
def w346 : Nat := 18446744069667228684
def w347 : Nat := 18446687779320545472
def w348 : Nat := 17361588498674470092
def w349 : Nat := 18446687779556477952
def w350 : Nat := 18374910784338644172
def w351 : Nat := 18442521883774602432
def w352 : Nat := 858796848
def w353 : Nat := 18446727515751628992
def w354 : Nat := 858992688
def w355 : Nat := 18446742977633897472
def w356 : Nat := 858993408
def w357 : Nat := 14754017508565516272
def w358 : Nat := 14757382014147490032
def w359 : Nat := 14757394383653306112
def w360 : Nat := 15986896717943201244
def w361 : Nat := 18446744070845912400
def w362 : Nat := 18446744070273381168
def w363 : Nat := 18442521884633333760
def w364 : Nat := 18442240478376165360
def w365 : Nat := 15987177093408349404
def w366 : Nat := 18446744070846238800
def w367 : Nat := 18446744070273577008
def w368 : Nat := 18446727516593909760
def w369 : Nat := 18374950366757253360
def w370 : Nat := 15987178197198101724
def w371 : Nat := 18446742978240245760
def w372 : Nat := 2531906049315840546
def w373 : Nat := 17361640450598895360
def w374 : Nat := 15987178124200500684
def w375 : Nat := 18446744070846240000
def w376 : Nat := 18446744070273577728
def w377 : Nat := 14974415764596969420
def w378 : Nat := 18446744069667229440
def w379 : Nat := 15987178197213830604
def w380 : Nat := 14974415777481674700
def w381 : Nat := 2464351024113132066
def w382 : Nat := 3473172734042714160
def w383 : Nat := 15987178197214940364
def w384 : Nat := 14974415777481870540
def w385 : Nat := 2459584641206723106
def w386 : Nat := 3472331607647465520
def w387 : Nat := 17216961131453612032
def w388 : Nat := 70369817935872250
def w389 : Nat := 275951648832250
def w390 : Nat := 18085043205308416000
def w391 : Nat := 18446744073625336570
def w392 : Nat := 17216961134889585868
def w393 : Nat := 18085043209350738160
def w394 : Nat := 71777214289019050
def w395 : Nat := 281470681787050
def w396 : Nat := 17361641481306831610
def w397 : Nat := 17723342345244569840
def w398 : Nat := 217020518463700992
def w399 : Nat := 6144129543616877892
def w400 : Nat := 1084258154755919628
def w401 : Nat := 6148895926524396612
def w402 : Nat := 1085099281151364108
def w403 : Nat := 18446744073706209228
def w404 : Nat := 71777214291247308
def w405 : Nat := 18446744073709538508
def w406 : Nat := 281470681795788
def w407 : Nat := 17578661999602102512
def w408 : Nat := 12297829382304604320
def w409 : Nat := 71777214293606640
def w410 : Nat := 281470681805040
def w411 : Nat := 1085102528146640640
def w412 : Nat := 1085102592570167040
def w413 : Nat := 14771750701823216844
def w414 : Nat := 17365863670213570800
def w415 : Nat := 1085102592571146240
def w416 : Nat := 14757451553103989964
def w417 : Nat := 17361658038237327600

def s0_T : Nat := 12145267617188063372
def s0_R : List Nat := [0,1,2,3]
def s0_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,2,10)]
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
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,7,11,13],[0,5,6,9,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [4,128,2048,8192]
def s0_QM : List Nat := [1,32,64,512,1024,4096]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 4 6 64 266305 16777215 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_d_4 : List (List Nat) := [[w3,w2,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_x_4 := toC16 s0_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_4 : 1 = s0_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 12172289627275438316
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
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
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[6,11,13],[4,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [64,2048,8192]
def s1_QM : List Nat := [16,512,1024,4096,16384]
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
def s1_d_3 : List (List Nat) := [[w3,w2,w5,w0]]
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

def s2_T : Nat := 12297264516964067564
def s2_R : List Nat := [0,1,2,3,4]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s2_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_2 : SliceProp true s2_R s2_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s2_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_Z : List SliceD := [(1085102592571150095,5,[0,1,3,4],false),(71777214294589695,4,[0,1,2,4],false),(281470681808895,4,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_Z_ok : ∀ p ∈ s2_Z, SliceProp true s2_R s2_T p := by
  intro p hp
  simp only [s2_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s2_s_0
  · exact s2_s_1
  · exact s2_s_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[5,6,11,13,19,21,25,31],[0,1,4,9,10,12,14,17,18,20,22,24,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [32,64,2048,8192,524288,2097152,33554432,2147483648]
def s2_QM : List Nat := [1,2,16,512,1024,4096,16384,131072,262144,1048576,4194304,16777216,268435456,1073741824]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 3 3 16383 8 14 16384 (ofL [72061992352890881,274894685184]) (ofL [1152921504606846975,4503599627370495]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_P : List (List Nat) := [[0,1,2,6,3,4,5,10,12,7,8,9,11,13,14,15],[16,17,19,20,21,22,18,23,24,25,26]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_d_3 : List (List Nat) := [[w91,w3,w6,w1],[w92,w3,w6,w0],[w93,w3,w6,w0],[w121,w3,w6,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 4 = s2_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_d_4_0 : List (List Nat) := [[w3,w2,w94,w0,w1],[w3,w2,w5,w95,w1],[w3,w2,w5,w0,w175],[w3,w31,w6,w0,w1],[w68,w3,w2,w0,w1],[w91,w3,w2,w5,w1],[w92,w3,w2,w5,w0],[w71,w3,w2,w0,w1],[w3,w2,w176,w0,w1],[w122,w3,w6,w0,w1],[w3,w2,w62,w0,w1],[w72,w3,w2,w0,w1],[w3,w2,w5,w0,w177],[w73,w3,w2,w0,w1],[w3,w2,w5,w123,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4_0 : LevelN true s2_T 4 s2_d_4_0 := levelStep_fast (nl := 4) (nx := s2_x_3) (decHints s2_P 5 [345408]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_d_4_1 : List (List Nat) := [[w40,w3,w2,w0,w1],[w3,w6,w0,w27,w1],[w69,w3,w6,w0,w1],[w3,w6,w0,w1,w28],[w33,w3,w6,w0,w1],[w93,w3,w2,w5,w0],[w3,w2,w96,w0,w1],[w121,w3,w2,w5,w1],[w3,w2,w178,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4_1 : LevelN true s2_T 4 s2_d_4_1 := levelStep_fast (nl := 4) (nx := s2_x_3) (decHints s2_P 5 [222048]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_d_4 : List (List Nat) := (s2_d_4_0 ++ s2_d_4_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := (LevelN_append s2_l_4_0 s2_l_4_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_x_4 := toC16 s2_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_4 : 24 = s2_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_d_5_0 : List (List Nat) := [[w97,w3,w2,w5,w0,w1],[w3,w2,w31,w5,w0,w1],[w21,w3,w2,w5,w0,w1],[w122,w3,w2,w5,w0,w1],[w29,w3,w2,w0,w1],[w3,w2,w5,w0,w13,w1],[w16,w3,w2,w5,w0,w1],[w3,w2,w5,w0,w1,w14],[w17,w3,w2,w5,w0,w1],[w3,w2,w6,w0,w1],[w3,w2,w5,w0,w27,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_5_0 : LevelN true s2_T 5 s2_d_5_0 := levelStep_fast (nl := 24) (nx := s2_x_4) (decHints s2_P 43 [8073593043907122436,165290713301418011,10050627524778617691,54534056859]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_d_5_1 : List (List Nat) := [[w69,w3,w2,w5,w0,w1],[w3,w2,w5,w0,w1,w28],[w33,w3,w2,w5,w0,w1],[w3,w2,w5,w0,w1,w18]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_5_1 : LevelN true s2_T 5 s2_d_5_1 := levelStep_fast (nl := 24) (nx := s2_x_4) (decHints s2_P 10 [1923314028054622427]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_d_5 : List (List Nat) := (s2_d_5_0 ++ s2_d_5_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := (LevelN_append s2_l_5_0 s2_l_5_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_x_5 := toC16 s2_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_5 : 15 = s2_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_d_6 : List (List Nat) := [[w3,w2,w5,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_6 : LevelN true s2_T 6 s2_d_6 := levelStep_fast (nl := 15) (nx := s2_x_5) (decHints s2_P 35 [8219273900280788564,2394554978363507227,587900995656523]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_x_6 := toC16 s2_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_6 : 1 = s2_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 7 := lowSearch s2_B s2_l_6 (by decide +kernel)

def s3_T : Nat := 182961526633267850
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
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
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[7,9],[5,6,8,11,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [128,512]
def s3_QM : List Nat := [32,64,256,2048,8192,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 63 2 6 64 65 4095 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_d_3 : List (List Nat) := [[w3,w2,w5,w0]]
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

def s4_T : Nat := 12442509728149187756
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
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
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,5],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,32]
def s4_QM : List Nat := [1,2,16,64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 2 4 16 17 255 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_d_2 : List (List Nat) := [[w3,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_x_2 := toC16 s4_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_2 : 1 = s4_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 12320910682756000508
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_Z_ok : ∀ p ∈ s5_Z, SliceProp true s5_R s5_T p := by
  intro p hp
  simp only [s5_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s5_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[5,6,9,15],[0,1,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [32,64,512,32768]
def s5_QM : List Nat := [1,2,1024,4096,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 31 4 5 32 33825 1048575 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_d_3 : List (List Nat) := [[w3,w2,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 1 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 1 = s5_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 783444984645770
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (281470681808895,5,[1,0,2,3],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (12297829382473034410,4,[4,2,3,1],true) := mkSlice (w := 1) s6_B s5_B s5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_Z : List SliceD := [(281470681808895,5,[1,0,2,3],false),(1085102592571150095,4,[0,1,3,4],false),(71777214294589695,4,[0,1,2,4],false),(12297829382473034410,4,[4,2,3,1],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_Z_ok : ∀ p ∈ s6_Z, SliceProp true s6_R s6_T p := by
  intro p hp
  simp only [s6_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact s6_s_0
  · exact s6_s_1
  · exact s6_s_2
  · exact s6_s_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,7,11,14,17],[2,6,8,10,12,13,16,19,21,25,27,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,128,2048,16384,131072]
def s6_QM : List Nat := [4,64,256,1024,4096,8192,65536,524288,2097152,33554432,134217728,1073741824]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 4 4 4095 5 12 4096 281543712968705 1152921504606846975 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_P : List (List Nat) := [[0,1,2,6,4,5,7,3,8,9,12,13,10,11,16,14],[15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_d_3 : List (List Nat) := [[w33,w3,w94,w0],[w33,w3,w5,w95],[w33,w3,w5,w124],[w33,w3,w96,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 4 = s6_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_d_4 : List (List Nat) := [[w3,w2,w94,w0,w1],[w3,w2,w5,w95,w1],[w33,w97,w3,w5,w0],[w3,w2,w5,w0,w179],[w33,w21,w3,w5,w0],[w33,w3,w5,w6,w0],[w44,w3,w2,w5,w0],[w3,w2,w5,w124,w1],[w33,w125,w3,w5,w0],[w33,w3,w5,w0,w27],[w93,w3,w2,w5,w0],[w3,w2,w96,w0,w1],[w33,w69,w3,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 4) (nx := s6_x_3) (decHints s6_P 8 [1714639956]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 13 = s6_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_d_5 : List (List Nat) := [[w97,w3,w2,w5,w0,w1],[w21,w3,w2,w5,w0,w1],[w29,w3,w2,w5,w0,w1],[w16,w3,w2,w5,w0,w1],[w3,w2,w5,w6,w0,w1],[w125,w3,w2,w5,w0,w1],[w3,w2,w5,w0,w27,w1],[w69,w3,w2,w5,w0,w1],[w33,w3,w2,w5,w0],[w3,w2,w5,w0,w30,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 13) (nx := s6_x_4) (decHints s6_P 29 [11685463385765520660,12214606868126150667,80651]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_5 : 10 = s6_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_d_6 : List (List Nat) := [[w3,w2,w5,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 10) (nx := s6_x_5) (decHints s6_P 32 [1288071764822291828,12757041889142317464,6160912]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_x_6 := toC16 s6_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_6 : 1 = s6_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_l_6 (by decide +kernel)

def s7_T : Nat := 3327647950551526958
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ p ∈ s7_Z, SliceProp true s7_R s7_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,32]
def s7_QM : List Nat := [1,16,64,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 2 4 16 17 255 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_2 : List (List Nat) := [[w3,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_x_2 := toC16 s7_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_2 : 1 = s7_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 776882790012029640
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,3,[1,3,2],false) := mkSlice (w := 1) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s8_B s7_B s7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_Z : List SliceD := [(12297829382473034410,3,[1,3,2],false),(14757395258967641292,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_Z_ok : ∀ p ∈ s8_Z, SliceProp true s8_R s8_T p := by
  intro p hp
  simp only [s8_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact s8_s_0
  · exact s8_s_1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,6,9],[1,2,4,8,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,64,512]
def s8_QM : List Nat := [2,4,16,256,8192,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 2 63 3 6 64 4161 262143 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_P : List (List Nat) := [[0,2,1,3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_d_3 : List (List Nat) := [[w29,w2,w5,w0],[w69,w3,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 2 = s8_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_d_4 : List (List Nat) := [[w3,w2,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (decHints s8_P 4 [12816]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 1 = s8_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 786453085251308266
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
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
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[5,6,11],[4,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [32,64,2048]
def s9_QM : List Nat := [16,1024,8192,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 31 3 5 32 1057 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_d_3 : List (List Nat) := [[w3,w2,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 1 = s9_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 9851774511022115000
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s10_B s7_B s7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_Z : List SliceD := [(17361641481138401520,3,[3,1,0],true)]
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
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[5,11],[0,1,6,9,10,12,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [32,2048]
def s10_QM : List Nat := [1,2,64,512,1024,4096,8192]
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
def s10_d_3 : List (List Nat) := [[w3,w2,w5,w0]]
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

def s11_T : Nat := 48077838152814218
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,2,10),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (3689348814741910323,4,[0,4,2,3],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (281470681808895,4,[1,0,3,2],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (12297829382473034410,4,[3,4,2,1],true) := mkSlice (w := 1) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SliceProp true s11_R s11_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s11_B s7_B s7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_Z : List SliceD := [(17361641481138401520,5,[0,1,3,4],false),(3689348814741910323,4,[0,4,2,3],false),(1085102592571150095,4,[0,1,3,4],false),(281470681808895,4,[1,0,3,2],false),(12297829382473034410,4,[3,4,2,1],true),(868082074056920076,3,[0,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_Z_ok : ∀ p ∈ s11_Z, SliceProp true s11_R s11_T p := by
  intro p hp
  simp only [s11_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s11_s_0
  · exact s11_s_1
  · exact s11_s_2
  · exact s11_s_3
  · exact s11_s_4
  · exact s11_s_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(2,0,2)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,7,9,10,14,15,19,21],[5,6,8,13,20,22,26,27,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,128,512,1024,16384,32768,524288,2097152]
def s11_QM : List Nat := [32,64,256,8192,1048576,4194304,67108864,134217728,536870912,2147483648]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 9 9 1023 8 10 1024 (ofL [1127000493261825,1025]) (ofL [1152921504606846975,1048575]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_P : List (List Nat) := [[0,8,6,4,5,7,10,13,16,18,9,11,12,14,15,17],[1,2,3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_d_4 : List (List Nat) := [[w3,w2,w0,w1,w180],[w33,w126,w3,w0,w1],[w3,w2,w5,w123,w1],[w3,w2,w5,w181,w1],[w17,w33,w3,w5,w0],[w182,w3,w2,w0,w1],[w3,w2,w0,w1,w183],[w98,w3,w5,w0,w28],[w184,w3,w2,w0,w1],[w127,w98,w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 3 [272]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 10 = s11_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_d_5 : List (List Nat) := [[w126,w3,w2,w0,w1],[w185,w3,w2,w5,w0,w1],[w16,w3,w2,w5,w0,w1],[w17,w3,w2,w5,w0,w1],[w12,w3,w2,w0,w1],[w3,w5,w0,w1,w28],[w33,w3,w5,w0,w1],[w127,w3,w2,w0,w1],[w3,w2,w5,w0,w1,w18],[w98,w3,w2,w5,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 10) (nx := s11_x_4) (decHints s11_P 56 [1948656054288662784,1373935523306941255,13124301928447156843,10439907166633731879,152]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_5 : 10 = s11_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_d_6 : List (List Nat) := [[w3,w2,w5,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 10) (nx := s11_x_5) (decHints s11_P 37 [5931440141231993171,3652754860223103515,726442318889531]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_x_6 := toC16 s11_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_6 : 1 = s11_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 7 := lowSearch s11_B s11_l_6 (by decide +kernel)

def s12_T : Nat := 16927599447677528578
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,3,11),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (71777214294589695,5,[4,0,1,2],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_Z : List SliceD := [(71777214294589695,5,[4,0,1,2],false)]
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
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,11,13,14,19,21,22],[3,5,6,10,12,18,20])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,2048,8192,16384,524288,2097152,4194304]
def s12_QM : List Nat := [8,32,64,1024,4096,262144,1048576]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 127 7 7 128 4432676798593 562949953421311 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_d_5 : List (List Nat) := [[w3,w2,w5,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [736]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 1 = s12_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 38545029388103808
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,4,12),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s13_B s8_B s8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false)]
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
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[7,13,14,19],[3,5,6,9,10,17,18,27,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [128,8192,16384,524288]
def s13_QM : List Nat := [8,32,64,512,1024,131072,262144,134217728,536870912,1073741824]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 1023 4 10 1024 1074791425 1099511627775 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_d_5 : List (List Nat) := [[w3,w2,w5,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [2272]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 1 = s13_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 48128544536722600
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s14_B s8_B s8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_Z : List SliceD := [(3689348814741910323,5,[0,2,3,4],false)]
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
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,5,10,12,17],[1,2,4,8,16,25,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,32,1024,4096,131072]
def s14_QM : List Nat := [2,4,16,256,65536,33554432,67108864,268435456]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 255 5 8 256 4311810305 1099511627775 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_d_5 : List (List Nat) := [[w3,w2,w5,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [2272]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 1 = s14_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 9838319787229887416
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (67555025218437360,3,[4,1,0],true) := mkSlice (w := 4) s15_B s7_B s7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_Z : List SliceD := [(67555025218437360,3,[4,1,0],true)]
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
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[5,9,19],[0,1,10,17,18,21,24,25])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [32,512,524288]
def s15_QM : List Nat := [1,2,1024,131072,262144,2097152,16777216,33554432]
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
def s15_d_4 : List (List Nat) := [[w3,w2,w5,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [0]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_4 : 1 = s15_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 66146525053124586
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s16_B s7_B s7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_Z : List SliceD := [(217020518514230019,3,[0,3,4],false)]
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
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[12,19,21,22],[18,20,24,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4096,524288,2097152,4194304]
def s16_QM : List Nat := [262144,1048576,16777216,268435456,536870912,1073741824,2147483648]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 127 4 7 128 2113665 268435455 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_d_4 : List (List Nat) := [[w3,w2,w5,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [0]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 1 = s16_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def stop_T : Nat := 3472328308248062122
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,9,13),(3,1,9),(4,1,17),(5,3,35)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,7,[2,0,5,3,4],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (1085102592571150095,7,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (71777214294589695,7,[0,2,4,5,1],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (281470681808895,7,[0,2,3,5,1],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (4294967295,6,[0,3,4,1,2],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (6148914691236517205,6,[3,4,2,5,1],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (18374966859414961920,6,[2,0,4,1,5],false) := mkSlice (w := 8) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (18446462603027742720,6,[2,0,3,1,5],false) := mkSlice (w := 16) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (12297829382473034410,5,[5,1,3,4,2],true) := mkSlice (w := 1) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (17361641481138401520,5,[0,3,4,5,1],false) := mkSlice (w := 4) stop_B s16_B s16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List SliceD := [(3689348814741910323,7,[2,0,5,3,4],false),(1085102592571150095,7,[0,1,3,4,5],false),(71777214294589695,7,[0,2,4,5,1],false),(281470681808895,7,[0,2,3,5,1],false),(4294967295,6,[0,3,4,1,2],false),(6148914691236517205,6,[3,4,2,5,1],false),(18374966859414961920,6,[2,0,4,1,5],false),(18446462603027742720,6,[2,0,3,1,5],false),(12297829382473034410,5,[5,1,3,4,2],true),(17361641481138401520,5,[0,3,4,5,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_Z_ok : ∀ p ∈ stop_Z, SliceProp true stop_R stop_T p := by
  intro p hp
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,1,2)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(1,0,1)]),(0,[(1,0,1),(3,2,5)]),(0,[(3,0,1)]),(0,[(3,1,2)]),(0,[(1,0,1),(1,1,2)]),(0,[(3,0,1),(1,2,5)]),(0,[(3,0,1),(1,1,2)]),(0,[(0,3,4),(1,1,5)]),(0,[(1,1,3),(1,1,2)]),(0,[(1,1,3),(3,4,5),(1,1,2)]),(0,[(0,2,3),(1,1,5)]),(0,[(1,1,3)]),(0,[(3,1,3)]),(0,[(0,0,1),(1,3,5)]),(0,[(2,1,3)]),(0,[(1,1,3),(3,4,5)]),(0,[(2,1,3),(1,2,5)]),(0,[(2,1,3),(1,1,2)]),(0,[(0,1,3)]),(0,[(1,1,4),(1,1,2)]),(0,[(1,1,4),(3,3,5),(1,1,2)]),(0,[(0,2,4),(1,1,5)]),(0,[(1,1,4)]),(0,[(3,1,4)]),(0,[(0,0,1),(1,4,5)]),(0,[(1,1,4),(3,3,5)]),(0,[(2,1,4)]),(0,[(2,1,4),(1,2,5)]),(0,[(2,1,4),(1,1,2)]),(0,[(0,1,4)]),(0,[(2,0,2)]),(0,[(1,0,1),(3,3,5),(1,1,2)]),(0,[(1,0,1),(3,4,5),(1,1,2)]),(0,[(0,0,2),(1,1,5)]),(0,[(1,1,2),(0,0,5)]),(0,[(2,0,1),(3,2,5)]),(0,[(0,0,2),(2,1,5)]),(0,[(3,1,2),(1,3,5)]),(0,[(3,1,2),(1,4,5)]),(0,[(3,1,2),(2,0,5)]),(0,[(2,0,1)]),(0,[(1,0,3)]),(0,[(1,0,4)]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(0,0,2)]),(0,[(2,0,2),(0,0,2)]),(0,[(0,0,1),(1,2,5)]),(0,[(0,0,1)]),(0,[(1,0,1),(3,3,5)]),(0,[(1,0,1),(3,4,5)]),(0,[(1,0,1),(0,2,5)]),(0,[(3,0,1),(2,2,5)]),(0,[(2,0,3)]),(0,[(1,0,3),(0,2,5)]),(0,[(1,0,3),(3,2,5)]),(0,[(0,0,3)]),(0,[(2,0,3),(1,4,5)]),(0,[(2,0,4)]),(0,[(1,0,4),(0,2,5)]),(0,[(1,0,4),(3,2,5)]),(0,[(0,0,4)]),(0,[(2,0,4),(1,3,5)]),(0,[(0,0,2),(1,3,5)]),(0,[(0,0,2),(1,4,5)]),(0,[(0,0,2),(2,3,5)]),(0,[(0,0,2),(2,4,5)]),(0,[(2,0,2),(1,1,5)]),(0,[(1,3,4)]),(0,[(3,3,4)]),(0,[(2,3,4)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(0,[(0,2,3)]),(0,[(1,2,4)]),(0,[(2,2,4)]),(0,[(3,2,4)]),(0,[(0,2,4)]),(0,[(3,0,3)]),(0,[(3,0,4)]),(0,[(3,1,2),(1,1,2)]),(1,[]),(1,[(1,0,1)]),(1,[(1,0,1),(3,4,5)]),(1,[(2,0,1),(1,4,5)]),(1,[(2,0,1),(2,4,5)]),(1,[(2,0,1)]),(1,[(1,0,4)]),(1,[(0,0,4)]),(1,[(2,0,4)]),(1,[(1,0,2)]),(1,[(1,0,2),(0,1,5)]),(1,[(0,1,4)]),(1,[(1,0,2),(3,3,5)]),(1,[(1,0,2),(3,1,5)]),(1,[(1,0,2),(3,4,5)]),(1,[(2,0,2)]),(1,[(1,0,3)]),(1,[(1,0,3),(0,1,5)]),(1,[(1,0,3),(3,2,5)]),(1,[(1,0,3),(3,1,5)]),(1,[(1,0,3),(3,4,5)]),(1,[(2,0,3)]),(1,[(2,1,4)]),(1,[(3,0,4),(1,1,5)]),(1,[(3,0,4)]),(1,[(3,0,4),(1,2,5)]),(1,[(3,0,4),(1,3,5)]),(1,[(3,0,4),(2,1,5)]),(1,[(0,0,1),(1,2,5)]),(1,[(2,1,4),(0,0,1),(1,2,6)]),(1,[(0,0,1),(1,3,5)]),(1,[(2,1,4),(0,0,1),(1,3,6)]),(1,[(0,0,1)]),(1,[(2,1,4),(0,0,1)]),(1,[(3,0,1)]),(1,[(3,1,4)]),(1,[(2,1,2),(1,3,5)]),(1,[(2,1,4),(2,1,2),(1,3,6)]),(1,[(2,1,2)]),(1,[(2,1,4),(2,1,2)]),(1,[(2,1,3),(1,2,5)]),(1,[(2,1,4),(2,1,3),(1,2,6)]),(1,[(2,1,3)]),(1,[(2,1,4),(2,1,3)]),(1,[(0,1,4),(1,0,5)]),(1,[(0,1,4),(2,0,5)]),(1,[(2,1,4),(0,1,4),(2,0,6)]),(1,[(0,1,4),(1,2,5)]),(1,[(2,1,4),(0,1,4),(1,2,6)]),(1,[(0,1,4),(1,3,5)]),(1,[(2,1,4),(0,1,4),(1,3,6)]),(1,[(2,1,4),(0,1,4)]),(1,[(0,1,4),(2,2,5)]),(1,[(0,1,4),(2,3,5)]),(1,[(1,1,4)]),(1,[(1,2,3)]),(1,[(1,2,4)]),(1,[(3,2,4)]),(1,[(1,3,4)]),(1,[(3,3,4)]),(1,[(1,1,2)]),(1,[(1,1,2),(3,4,5)]),(1,[(1,1,3)]),(1,[(1,1,3),(3,4,5)]),(1,[(3,0,2)]),(1,[(2,2,4)]),(1,[(3,0,3)]),(1,[(2,3,4)]),(2,[]),(2,[(1,0,4)]),(2,[(1,0,4),(0,2,5)]),(2,[(2,0,4),(1,3,5)]),(2,[(2,0,4),(2,3,5)]),(2,[(2,0,4)]),(2,[(1,1,4)]),(2,[(1,0,1),(3,4,5)]),(2,[(1,0,1)]),(2,[(1,0,1),(3,3,5)]),(2,[(1,0,1),(0,2,5)]),(2,[(2,0,1)]),(2,[(1,0,2)]),(2,[(0,0,2)]),(2,[(2,0,2),(1,1,4)]),(2,[(2,0,2),(2,1,4)]),(2,[(2,0,2)]),(2,[(2,0,3),(2,0,2)]),(2,[(1,0,3)]),(2,[(0,0,3)]),(2,[(2,0,3)]),(2,[(2,1,4)]),(2,[(1,2,4)]),(2,[(1,2,4),(0,0,5)]),(2,[(1,1,2)]),(2,[(1,1,2),(0,0,5)]),(2,[(1,1,4),(0,3,5)]),(2,[(1,1,4),(3,3,5)]),(2,[(2,3,4),(1,1,4)]),(2,[(1,3,4)]),(2,[(2,3,4)]),(2,[(1,1,3)]),(2,[(3,1,3)]),(2,[(2,0,2),(1,4,5)]),(2,[(2,0,2),(1,1,5)]),(2,[(2,0,2),(1,0,3)]),(2,[(1,0,3),(3,4,5)]),(2,[(1,0,3),(0,2,5)]),(2,[(3,0,3),(1,2,5)]),(2,[(3,0,3)]),(2,[(3,0,3),(2,2,5)]),(2,[(2,1,4),(1,1,4)]),(2,[(1,1,2),(3,4,5),(1,1,4)]),(2,[(1,1,4),(1,1,2)]),(2,[(3,1,4)]),(2,[(1,2,4),(3,1,5)]),(2,[(2,2,4),(2,3,4)]),(2,[(1,1,2),(3,4,5)]),(2,[(2,2,4)]),(2,[(3,1,2),(1,4,5)]),(2,[(3,1,2)]),(2,[(1,2,3)]),(2,[(1,2,3),(3,4,5)]),(2,[(3,2,3)]),(3,[]),(3,[(1,0,4)]),(3,[(2,0,4),(1,3,5)]),(3,[(2,0,4),(2,3,5)]),(3,[(2,0,4)]),(3,[(1,1,4)]),(3,[(1,0,1),(3,4,5)]),(3,[(1,0,1)]),(3,[(1,0,1),(3,3,5)]),(3,[(2,0,1)]),(3,[(1,0,2)]),(3,[(2,1,4)]),(3,[(1,1,4),(0,3,5)]),(3,[(1,1,4),(3,3,5)]),(3,[(2,3,4),(1,1,4)]),(3,[(1,3,4)]),(3,[(2,3,4)]),(3,[(1,1,3)]),(3,[(3,1,3)]),(3,[(0,0,2)]),(3,[(2,0,2),(1,1,4)]),(3,[(2,0,2),(2,1,4)]),(3,[(2,0,2)]),(3,[(2,0,3),(2,0,2)]),(3,[(2,0,2),(1,0,3)]),(3,[(1,0,3)]),(3,[(0,0,3)]),(3,[(2,0,3)]),(3,[(1,2,4)]),(3,[(1,2,4),(0,0,5)]),(3,[(1,1,2)]),(3,[(1,1,2),(0,0,5)]),(3,[(1,0,3),(3,4,5)]),(3,[(3,0,3),(1,2,5)]),(3,[(3,0,3)]),(3,[(1,1,2),(3,4,5),(1,1,4)]),(3,[(1,1,4),(1,1,2)]),(3,[(2,1,4),(1,1,4)]),(3,[(3,1,4)]),(3,[(2,2,4)]),(3,[(3,1,2)]),(3,[(1,2,3)]),(3,[(1,2,3),(3,4,5)]),(3,[(3,2,3)]),(4,[]),(4,[(1,3,4)]),(4,[(3,3,4)]),(4,[(2,3,4)]),(5,[]),(5,[(2,2,4)]),(5,[(1,2,4)]),(5,[(2,0,1)]),(5,[(1,1,3)]),(5,[(3,0,1)]),(5,[(1,0,3)]),(6,[]),(6,[(1,1,4)]),(6,[(2,1,4)]),(6,[(1,0,3)]),(6,[(1,0,3),(1,1,2)]),(6,[(2,0,3),(1,1,2)]),(6,[(1,1,2)]),(6,[(1,1,2),(3,4,5)]),(6,[(2,1,2)]),(6,[(2,0,3)]),(6,[(1,2,4)]),(7,[]),(7,[(1,1,4)]),(7,[(2,1,4)]),(7,[(1,0,3)]),(7,[(1,1,2)]),(7,[(2,0,3)]),(7,[(2,1,2)]),(8,[]),(9,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,3,7,11,13,19,21,26,28,30,33,36,44,45,52,53],[0,4,6,8,9,10,12,14,16,17,18,20,22,24,25,32,35,38,39,40,41,42,43,46,47,48,49,50,51,54,55,58,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,8,128,2048,8192,524288,2097152,67108864,268435456,1073741824,8589934592,68719476736,17592186044416,35184372088832,4503599627370496,9007199254740992]
def stop_QM : List Nat := [1,16,64,256,512,1024,4096,16384,65536,131072,262144,1048576,4194304,16777216,33554432,4294967296,34359738368,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,70368744177664,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,18014398509481984,36028797018963968,288230376151711744,4611686018427387904,9223372036854775808]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 283 283 17179869183 16 34 17179869184 (ofL [17179869185,4398046511360,1125899906908160,288230376168488960,4294967296,1099511627840,281474976727040,72057594042122240,1073741824]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,15]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_P : List (List Nat) := [[252,0,256,282,86,263,154,274,208,281,253,160,213,1,34,258],[266,277,254,7,37,219,108,257,181,49,3,169,221,97,180,75],[79,272,220,92,15,175,26,121,47,4,265,2,94,279,48,276],[264,275,18,30,142,144,76,80,182,72,6,45,46,222,166,95],[102,110,269,174,140,141,93,170,172,101,183,107,235,143,145,89],[41,42,218,176,223,178,157,291,278,40,67,68,155,162,230,233],[185,44,284,298,19,29,340,358,360,91,392,393,271,280,236,238],[193,210,285,289,290,292,293,294,295,296,297,299,300,301,259,98],[302,305,306,307,310,315,316,317,261,104,325,329,336,341,111,344],[112,352,353,50,380,387,394,398,409,411,225,184,186,77,81,87],[5,283,9,303,304,308,309,313,314,318,322,324,333,335,337,338],[339,342,343,345,359,375,378,379,381,382,383,384,385,386,388,389],[390,395,396,407,408,410,413,159,165,173,209,215,52,242,146,148],[8,168,312,319,320,323,326,331,332,334,109,346,347,348,349,350],[351,354,355,356,357,130,131,133,135,361,362,365,366,368,371,372],[373,374,376,59,64,397,399,400,403,405,406,414,416,419,420,421],[16,224,226,443,447,454,260,468,469,27,514]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_0 : List (List Nat) := [[w186,w3,w5,w0,w1,w20],[w187,w3,w2,w0,w1,w20],[w188,w3,w2,w5,w0,w20],[w189,w3,w5,w0,w1,w20],[w190,w3,w2,w0,w1,w20],[w191,w3,w2,w5,w1,w20],[w45,w6,w0,w1,w4,w9],[w11,w45,w6,w0,w1,w4],[w3,w99,w6,w0,w1,w4],[w62,w6,w0,w1,w4,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 1 [10]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_1 : List (List Nat) := [[w100,w3,w6,w0,w1,w4],[w22,w2,w6,w0,w4,w9],[w12,w54,w0,w1,w4,w9],[w22,w12,w2,w0,w4,w9],[w11,w22,w2,w6,w0,w4],[w11,w12,w54,w0,w1,w4],[w11,w22,w12,w2,w0,w4],[w22,w3,w2,w5,w8,w0],[w7,w22,w3,w2,w5,w0],[w2,w6,w0,w13,w46,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 1 [852191]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_2 : List (List Nat) := [[w22,w40,w2,w6,w0,w4],[w22,w34,w2,w6,w0,w4],[w22,w10,w3,w6,w0,w4],[w47,w10,w3,w6,w0,w1],[w3,w2,w101,w8,w0,w1],[w22,w3,w2,w8,w6,w0],[w7,w22,w3,w2,w6,w0],[w3,w128,w6,w0,w1,w4],[w192,w3,w5,w0,w1,w4],[w129,w3,w6,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_3 : List (List Nat) := [[w23,w2,w6,w1,w4,w9],[w12,w55,w0,w1,w4,w9],[w23,w12,w2,w1,w4,w9],[w11,w23,w2,w6,w1,w4],[w11,w12,w55,w0,w1,w4],[w11,w23,w12,w2,w1,w4],[w23,w3,w2,w5,w8,w1],[w7,w23,w3,w2,w5,w1],[w2,w6,w48,w1,w14,w4],[w23,w40,w2,w6,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 1 [528607]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_4 : List (List Nat) := [[w23,w34,w2,w6,w1,w4],[w23,w10,w3,w6,w1,w4],[w49,w10,w3,w6,w0,w1],[w3,w2,w102,w8,w0,w1],[w23,w3,w2,w8,w6,w1],[w7,w23,w3,w2,w6,w1],[w3,w130,w6,w0,w1,w4],[w193,w3,w5,w0,w1,w4],[w131,w3,w6,w0,w1,w4],[w7,w42,w3,w5,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_5 : List (List Nat) := [[w74,w2,w6,w1,w4,w9],[w75,w2,w6,w0,w4,w9],[w42,w3,w8,w6,w0,w1],[w7,w42,w3,w6,w0,w1],[w7,w3,w2,w103,w0,w1],[w3,w63,w8,w6,w0,w1],[w7,w3,w63,w6,w0,w1],[w7,w3,w2,w104,w0,w1],[w11,w74,w2,w6,w1,w4],[w11,w75,w2,w6,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [283701879007]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_6 : List (List Nat) := [[w11,w2,w6,w41,w0,w1],[w7,w3,w2,w5,w50,w1],[w7,w3,w2,w6,w50,w1],[w7,w3,w2,w5,w0,w51],[w7,w3,w2,w6,w0,w51],[w3,w2,w5,w8,w48,w1],[w7,w3,w2,w5,w48,w1],[w3,w2,w5,w8,w0,w46],[w7,w3,w2,w5,w0,w46],[w3,w105,w6,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 3 [95717430452123]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_7 : List (List Nat) := [[w3,w106,w6,w0,w1,w4],[w3,w2,w5,w8,w0,w56],[w7,w3,w2,w5,w0,w56],[w3,w2,w5,w8,w57,w1],[w7,w3,w2,w5,w57,w1],[w7,w2,w5,w41,w0,w1],[w7,w43,w2,w5,w0,w1],[w7,w3,w2,w5,w52,w1],[w7,w3,w2,w5,w0,w53],[w7,w3,w2,w5,w132,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 5 [17618327994457878751,36521863181]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_8 : List (List Nat) := [[w7,w3,w2,w5,w0,w133],[w7,w134,w3,w2,w5,w1],[w7,w135,w3,w2,w5,w0],[w7,w3,w2,w5,w0,w136],[w7,w3,w2,w5,w137,w1],[w10,w3,w6,w48,w1,w4],[w3,w2,w8,w6,w48,w1],[w7,w3,w2,w6,w48,w1],[w10,w3,w6,w0,w46,w4],[w3,w2,w8,w6,w0,w46]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 1 [225503]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_9 : List (List Nat) := [[w7,w3,w2,w6,w0,w46],[w74,w10,w3,w6,w1,w4],[w75,w10,w3,w6,w0,w4],[w64,w10,w3,w6,w0,w1],[w64,w3,w99,w6,w0,w1],[w10,w3,w6,w0,w1,w76],[w100,w3,w6,w0,w1,w76],[w77,w10,w3,w6,w0,w1],[w10,w3,w6,w0,w56,w4],[w78,w10,w3,w6,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 1 [356575]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_10 : List (List Nat) := [[w10,w3,w6,w57,w1,w4],[w7,w194,w3,w6,w0,w1],[w77,w3,w105,w6,w0,w1],[w3,w2,w8,w6,w0,w56],[w7,w3,w2,w6,w0,w56],[w78,w3,w106,w6,w0,w1],[w3,w2,w8,w6,w57,w1],[w7,w3,w2,w6,w57,w1],[w107,w6,w41,w0,w1,w4],[w7,w2,w6,w41,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 4 [2738845044666591]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_11 : List (List Nat) := [[w7,w43,w2,w6,w0,w1],[w7,w3,w2,w6,w52,w1],[w7,w3,w2,w6,w0,w53],[w58,w3,w8,w6,w0,w1],[w59,w3,w8,w6,w0,w1],[w43,w2,w6,w41,w0,w1],[w107,w3,w8,w6,w0,w1],[w107,w8,w6,w41,w0,w1],[w3,w138,w8,w6,w0,w1],[w43,w138,w8,w6,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 5 [13294871738001424607,2489]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_12 : List (List Nat) := [[w139,w3,w8,w6,w0,w1],[w139,w3,w8,w6,w52,w1],[w140,w3,w8,w6,w0,w1],[w140,w3,w8,w6,w0,w53],[w3,w2,w108,w8,w0,w1],[w7,w58,w3,w6,w0,w1],[w7,w3,w2,w109,w0,w1],[w7,w59,w3,w6,w0,w1],[w7,w3,w2,w110,w0,w1],[w7,w3,w2,w6,w132,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_13 : List (List Nat) := [[w7,w3,w2,w6,w0,w133],[w7,w134,w3,w2,w6,w1],[w7,w135,w3,w2,w6,w0],[w7,w3,w2,w6,w0,w136],[w7,w3,w2,w6,w137,w1],[w3,w141,w6,w0,w1,w4],[w195,w2,w5,w0,w1,w4],[w196,w3,w2,w5,w0,w1],[w197,w3,w2,w5,w0,w1],[w198,w3,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5 : List (List Nat) := (((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ ((stop_d_5_3 ++ stop_d_5_4) ++ (stop_d_5_5 ++ stop_d_5_6))) ++ ((stop_d_5_7 ++ (stop_d_5_8 ++ stop_d_5_9)) ++ ((stop_d_5_10 ++ stop_d_5_11) ++ (stop_d_5_12 ++ stop_d_5_13))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append (LevelN_append stop_l_5_3 stop_l_5_4) (LevelN_append stop_l_5_5 stop_l_5_6))) (LevelN_append (LevelN_append stop_l_5_7 (LevelN_append stop_l_5_8 stop_l_5_9)) (LevelN_append (LevelN_append stop_l_5_10 stop_l_5_11) (LevelN_append stop_l_5_12 stop_l_5_13))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 140 = stop_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_0 : List (List Nat) := [[w68,w2,w5,w0,w1,w4,w9],[w11,w2,w5,w60,w0,w1,w4],[w11,w68,w2,w5,w0,w1,w4],[w64,w3,w2,w5,w0,w1,w4],[w64,w3,w2,w5,w0,w1],[w3,w2,w5,w0,w1,w4,w199],[w3,w2,w200,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 6 [92059749884]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_1 : List (List Nat) := [[w3,w2,w201,w5,w0,w1,w4],[w3,w2,w202,w5,w0,w1,w4],[w3,w2,w203,w5,w0,w1,w4],[w3,w2,w204,w5,w0,w1,w4],[w3,w2,w205,w5,w0,w1,w4],[w3,w2,w206,w5,w0,w1,w4],[w3,w2,w207,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 1 [823519]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_2 : List (List Nat) := [[w3,w2,w208,w5,w0,w1,w4],[w2,w5,w142,w0,w1,w4,w9],[w209,w3,w2,w5,w0,w1,w4],[w3,w2,w5,w0,w1,w20,w19],[w37,w3,w2,w5,w0,w1,w20],[w3,w2,w5,w0,w1,w20,w24],[w35,w3,w2,w5,w0,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 4 [404289]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_3 : List (List Nat) := [[w3,w2,w5,w0,w1,w20,w25],[w36,w3,w2,w5,w0,w1,w20],[w3,w2,w5,w0,w30,w1,w20],[w3,w2,w5,w0,w1,w32,w20],[w3,w2,w5,w0,w1,w20,w210],[w211,w3,w2,w5,w0,w1,w20],[w3,w2,w5,w0,w1,w18,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 3 [11663403]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_4 : List (List Nat) := [[w3,w2,w5,w0,w1,w20,w212],[w213,w3,w2,w5,w0,w1,w20],[w3,w2,w5,w0,w1,w20,w214],[w215,w3,w2,w5,w0,w1,w20],[w3,w2,w79,w5,w0,w30,w1],[w3,w2,w79,w5,w0,w1,w32],[w3,w2,w79,w5,w0,w1,w18]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 13 [4567766229426007851,17374311355223241399,4099937161575199]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_5 : List (List Nat) := [[w2,w216,w5,w0,w1,w4,w9],[w3,w2,w217,w5,w0,w1,w4],[w21,w111,w3,w5,w0,w1,w4],[w3,w2,w218,w5,w0,w1,w4],[w21,w112,w3,w5,w0,w1,w4],[w3,w2,w219,w5,w0,w1,w4],[w220,w3,w2,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 7 [8712645981]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_6 : List (List Nat) := [[w21,w70,w2,w5,w0,w1,w4],[w21,w3,w65,w5,w0,w1,w4],[w3,w2,w221,w5,w0,w1,w4],[w3,w2,w222,w5,w0,w1,w4],[w21,w58,w3,w5,w0,w1,w4],[w223,w3,w2,w5,w0,w1,w4],[w21,w66,w2,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 5 [152032]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_7 : List (List Nat) := [[w3,w2,w224,w5,w0,w1,w4],[w21,w59,w3,w5,w0,w1,w4],[w225,w3,w2,w5,w0,w1,w4],[w21,w67,w2,w5,w0,w1,w4],[w2,w26,w6,w0,w1,w4,w9],[w45,w2,w5,w0,w1,w4,w9],[w11,w2,w26,w6,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 12 [9507175364794787584,9696671]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_8 : List (List Nat) := [[w11,w45,w2,w5,w0,w1,w4],[w45,w3,w6,w0,w1,w4],[w10,w3,w26,w6,w0,w1,w4],[w113,w3,w2,w6,w0,w1,w4],[w3,w2,w5,w0,w1,w4,w226],[w227,w3,w2,w5,w0,w1,w4],[w45,w3,w5,w0,w1,w4,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 16 [4125160864378591551,18620323]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_9 : List (List Nat) := [[w3,w2,w5,w228,w0,w1,w4],[w3,w2,w5,w229,w0,w1,w4],[w3,w2,w5,w230,w0,w1,w4],[w3,w231,w2,w5,w0,w1,w4],[w232,w3,w2,w5,w0,w1,w4],[w3,w2,w99,w5,w0,w1,w4],[w3,w2,w5,w233,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 5 [5088992829233]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_10 : List (List Nat) := [[w3,w2,w5,w234,w0,w1,w4],[w3,w2,w5,w235,w0,w1,w4],[w3,w2,w5,w236,w0,w1,w4],[w3,w2,w5,w237,w0,w1,w4],[w2,w62,w5,w0,w1,w4,w9],[w3,w62,w6,w0,w1,w4],[w3,w2,w62,w60,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 13 [3722807058545982015,459]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_11 : List (List Nat) := [[w3,w2,w5,w0,w1,w4,w238],[w239,w3,w2,w5,w0,w1,w4],[w3,w2,w6,w0,w1,w4,w143],[w100,w3,w2,w5,w0,w1,w4],[w2,w5,w240,w0,w1,w4,w9],[w29,w2,w6,w0,w1,w4,w9],[w29,w10,w3,w6,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 11 [7880652777950639857,45634943551]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_12 : List (List Nat) := [[w3,w2,w5,w241,w0,w1,w4],[w3,w2,w5,w242,w0,w1,w4],[w3,w2,w5,w243,w0,w1,w4],[w244,w3,w2,w5,w0,w1,w4],[w29,w80,w2,w5,w0,w1,w4],[w3,w2,w5,w245,w0,w1,w4],[w3,w2,w5,w246,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 1 [0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_13 : List (List Nat) := [[w247,w3,w2,w5,w0,w1,w4],[w29,w66,w2,w5,w0,w1,w4],[w3,w2,w5,w248,w0,w1,w4],[w249,w3,w2,w5,w0,w1,w4],[w29,w67,w2,w5,w0,w1,w4],[w2,w6,w0,w13,w1,w14,w4],[w12,w2,w0,w13,w1,w14,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 5 [13843496810778205680,721119]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_14 : List (List Nat) := [[w47,w2,w5,w0,w1,w14,w4],[w49,w2,w5,w0,w13,w1,w4],[w2,w5,w0,w13,w1,w4,w81],[w17,w2,w6,w0,w13,w1,w4],[w17,w12,w2,w0,w13,w1,w4],[w47,w17,w2,w5,w0,w1,w4],[w2,w6,w0,w13,w1,w4,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 11 [12736662018956588815,18176457787379343242,57357]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_15 : List (List Nat) := [[w12,w2,w0,w13,w1,w4,w9],[w54,w2,w5,w0,w1,w4,w9],[w72,w2,w5,w0,w1,w4,w9],[w22,w2,w5,w0,w4,w9],[w11,w2,w6,w0,w13,w1,w4],[w11,w12,w2,w0,w13,w1,w4],[w11,w54,w2,w5,w0,w1,w4],[w11,w72,w2,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 15 [18248319612047588671,18230817376276725699,3388105704529836557,8]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_16 : List (List Nat) := [[w11,w22,w2,w5,w0,w4],[w3,w2,w5,w101,w0,w1,w4],[w3,w2,w5,w8,w0,w13,w1],[w7,w3,w2,w5,w0,w13,w1],[w22,w3,w2,w5,w6,w0,w4],[w40,w2,w6,w0,w13,w1,w4],[w34,w2,w6,w0,w13,w1,w4],[w10,w3,w6,w0,w13,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 27 [13983783353963200409,10614743467484478514,8022301484875314255,526822540211482424]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_17 : List (List Nat) := [[w3,w2,w101,w6,w0,w1,w4],[w3,w2,w8,w6,w0,w13,w1],[w7,w3,w2,w6,w0,w13,w1],[w22,w3,w2,w6,w0,w4],[w47,w3,w2,w6,w0,w1,w4],[w12,w54,w3,w0,w1,w4],[w22,w12,w3,w2,w0,w4],[w47,w12,w3,w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 32 [9581495141897625823,8036387039729874883,10589176116621067257,8426680185417823823,3895036850132443359,18320523387170127167,4]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_18 : List (List Nat) := [[w3,w2,w5,w0,w1,w4,w250],[w251,w3,w2,w5,w0,w1,w4],[w54,w10,w3,w5,w0,w1,w4],[w3,w2,w5,w0,w252,w1,w4],[w22,w3,w2,w5,w0,w4,w15],[w47,w3,w2,w5,w0,w1,w15],[w3,w2,w5,w0,w253,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 8 [26504477168453]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_19 : List (List Nat) := [[w3,w254,w2,w5,w0,w1,w4],[w22,w10,w3,w2,w5,w0,w4],[w47,w10,w3,w2,w5,w0,w1],[w3,w2,w255,w5,w0,w1,w4],[w3,w2,w5,w0,w1,w4,w256],[w3,w2,w5,w0,w257,w1,w4],[w22,w3,w2,w5,w0,w4,w19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 12 [2157527089556698361,565608129907]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_20 : List (List Nat) := [[w3,w2,w5,w0,w258,w1,w4],[w3,w2,w259,w5,w0,w1,w4],[w22,w37,w3,w2,w5,w0,w4],[w3,w2,w128,w5,w0,w1,w4],[w3,w2,w5,w0,w260,w1,w4],[w3,w2,w5,w0,w261,w1,w4],[w2,w144,w5,w0,w1,w4,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 8 [1233420184321996025,136]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_21 : List (List Nat) := [[w3,w2,w5,w0,w1,w4,w262],[w263,w3,w2,w5,w0,w1,w4],[w2,w5,w145,w0,w1,w4,w9],[w264,w3,w2,w5,w0,w1,w4],[w265,w3,w2,w5,w0,w1,w4],[w2,w5,w0,w1,w14,w4,w82],[w3,w2,w6,w0,w1,w4,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 5 [8379817844529]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_22 : List (List Nat) := [[w12,w3,w2,w0,w1,w4,w82],[w129,w3,w2,w5,w0,w1,w4],[w16,w2,w6,w0,w1,w14,w4],[w16,w12,w2,w0,w1,w14,w4],[w49,w16,w2,w5,w0,w1,w4],[w2,w5,w0,w266,w1,w4,w9],[w16,w2,w6,w0,w1,w4,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 11 [6777337673919986162,5840595667097875980]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_23 : List (List Nat) := [[w16,w12,w2,w0,w1,w4,w9],[w3,w2,w5,w146,w0,w1,w4],[w16,w34,w2,w5,w0,w1,w4],[w16,w3,w2,w5,w8,w0,w1],[w7,w16,w3,w2,w5,w0,w1],[w3,w2,w146,w6,w0,w1,w4],[w16,w34,w2,w6,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 1 [1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_24 : List (List Nat) := [[w16,w10,w3,w6,w0,w1,w4],[w16,w3,w2,w8,w6,w0,w1],[w7,w16,w3,w2,w6,w0,w1],[w3,w2,w5,w0,w267,w1,w4],[w3,w2,w5,w0,w268,w1,w4],[w269,w3,w2,w5,w0,w1,w4],[w16,w80,w2,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 0 []) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_25 : List (List Nat) := [[w3,w2,w5,w0,w270,w1,w4],[w3,w2,w5,w0,w271,w1,w4],[w272,w3,w2,w5,w0,w1,w4],[w16,w70,w2,w5,w0,w1,w4],[w3,w2,w5,w0,w273,w1,w4],[w274,w3,w2,w5,w0,w1,w4],[w16,w67,w2,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 2 [6]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_26 : List (List Nat) := [[w2,w6,w0,w1,w14,w4,w9],[w12,w2,w0,w1,w14,w4,w9],[w55,w2,w5,w0,w1,w4,w9],[w73,w2,w5,w0,w1,w4,w9],[w23,w2,w5,w1,w4,w9],[w11,w2,w6,w0,w1,w14,w4],[w11,w12,w2,w0,w1,w14,w4],[w11,w55,w2,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 18 [15490430946619363551,18189993748686830159,16203811881298747300,55448851434917783]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_27 : List (List Nat) := [[w11,w73,w2,w5,w0,w1,w4],[w11,w23,w2,w5,w1,w4],[w3,w2,w5,w102,w0,w1,w4],[w3,w2,w5,w8,w0,w1,w14],[w7,w3,w2,w5,w0,w1,w14],[w23,w3,w2,w5,w6,w1,w4],[w40,w2,w6,w0,w1,w14,w4],[w34,w2,w6,w0,w1,w14,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 23 [13985753682591567769,11335448102118046770,1951217496518950479,178208623]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_28 : List (List Nat) := [[w10,w3,w6,w0,w1,w14,w4],[w3,w2,w102,w6,w0,w1,w4],[w3,w2,w8,w6,w0,w1,w14],[w7,w3,w2,w6,w0,w1,w14],[w23,w3,w2,w6,w1,w4],[w49,w3,w2,w6,w0,w1,w4],[w12,w55,w3,w0,w1,w4],[w23,w12,w3,w2,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 36 [16102072907913527261,4746578759052295184,8046243063697112503,574824562939639036,5697158549666742751,6980462934112996863,11887866826929985273,3695]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_29 : List (List Nat) := [[w49,w12,w3,w2,w0,w1,w4],[w3,w2,w5,w0,w275,w1,w4],[w3,w2,w5,w0,w1,w4,w276],[w277,w3,w2,w5,w0,w1,w4],[w55,w10,w3,w5,w0,w1,w4],[w23,w3,w2,w5,w1,w4,w15],[w49,w3,w2,w5,w0,w1,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 8 [25514032893430]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_30 : List (List Nat) := [[w3,w2,w5,w0,w1,w278,w4],[w3,w279,w2,w5,w0,w1,w4],[w23,w10,w3,w2,w5,w1,w4],[w49,w10,w3,w2,w5,w0,w1],[w3,w2,w5,w0,w280,w1,w4],[w3,w2,w281,w5,w0,w1,w4],[w3,w2,w5,w0,w1,w4,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 12 [18306559592198296825,525091148082]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_31 : List (List Nat) := [[w23,w3,w2,w5,w1,w4,w19],[w3,w2,w5,w0,w1,w283,w4],[w3,w2,w284,w5,w0,w1,w4],[w23,w37,w3,w2,w5,w1,w4],[w3,w2,w5,w0,w1,w285,w4],[w3,w2,w5,w286,w0,w1,w4],[w3,w2,w130,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31 : LevelN true stop_T 6 stop_d_6_31 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 8 [429644130848593145]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_32 : List (List Nat) := [[w2,w147,w5,w0,w1,w4,w9],[w3,w2,w5,w0,w1,w4,w287],[w288,w3,w2,w5,w0,w1,w4],[w2,w5,w148,w0,w1,w4,w9],[w289,w3,w2,w5,w0,w1,w4],[w290,w3,w2,w5,w0,w1,w4],[w3,w2,w6,w0,w1,w4,w81]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_32 : LevelN true stop_T 6 stop_d_6_32 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 5 [13877560532785]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_33 : List (List Nat) := [[w12,w3,w2,w0,w1,w4,w81],[w131,w3,w2,w5,w0,w1,w4],[w2,w5,w0,w1,w291,w4,w9],[w17,w2,w6,w0,w1,w4,w9],[w17,w12,w2,w0,w1,w4,w9],[w3,w2,w5,w149,w0,w1,w4],[w17,w34,w2,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_33 : LevelN true stop_T 6 stop_d_6_33 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 6 [283733867219442]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_34 : List (List Nat) := [[w17,w3,w2,w5,w8,w0,w1],[w7,w17,w3,w2,w5,w0,w1],[w3,w2,w149,w6,w0,w1,w4],[w17,w34,w2,w6,w0,w1,w4],[w17,w10,w3,w6,w0,w1,w4],[w17,w3,w2,w8,w6,w0,w1],[w7,w17,w3,w2,w6,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_34 : LevelN true stop_T 6 stop_d_6_34 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 0 []) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_35 : List (List Nat) := [[w3,w2,w5,w0,w292,w1,w4],[w3,w2,w5,w0,w1,w293,w4],[w294,w3,w2,w5,w0,w1,w4],[w17,w80,w2,w5,w0,w1,w4],[w3,w2,w5,w0,w295,w1,w4],[w3,w2,w5,w0,w1,w296,w4],[w297,w3,w2,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_35 : LevelN true stop_T 6 stop_d_6_35 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 0 []) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_36 : List (List Nat) := [[w17,w70,w2,w5,w0,w1,w4],[w3,w2,w5,w0,w1,w298,w4],[w299,w3,w2,w5,w0,w1,w4],[w17,w66,w2,w5,w0,w1,w4],[w300,w3,w2,w5,w0,w1,w4],[w150,w3,w2,w5,w0,w1,w4],[w7,w38,w3,w2,w5,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_36 : LevelN true stop_T 6 stop_d_6_36 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 6 [3223816]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_37 : List (List Nat) := [[w150,w3,w2,w6,w0,w1,w4],[w7,w38,w3,w2,w6,w0,w1],[w301,w3,w2,w5,w0,w1,w4],[w302,w3,w2,w5,w0,w1,w4],[w303,w3,w2,w5,w0,w1,w4],[w83,w38,w3,w2,w5,w0,w1],[w304,w3,w2,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_37 : LevelN true stop_T 6 stop_d_6_37 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 2 [163]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_38 : List (List Nat) := [[w84,w38,w3,w2,w5,w0,w1],[w305,w3,w2,w5,w0,w1,w4],[w42,w3,w5,w6,w0,w1,w4],[w7,w3,w2,w5,w0,w1,w9],[w3,w2,w5,w103,w0,w1,w4],[w2,w6,w60,w0,w1,w4,w9],[w71,w2,w6,w0,w1,w4,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_38 : LevelN true stop_T 6 stop_d_6_38 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 22 [5839969833406275396,16857394904618174582,10998868754331]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_39 : List (List Nat) := [[w42,w3,w6,w0,w1,w4,w9],[w42,w3,w6,w0,w1,w4],[w3,w2,w8,w6,w0,w1,w9],[w7,w3,w2,w6,w0,w1,w9],[w3,w2,w103,w6,w0,w1,w4],[w114,w3,w2,w6,w0,w1,w4],[w115,w3,w2,w5,w0,w1,w9],[w3,w2,w5,w0,w306,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_39 : LevelN true stop_T 6 stop_d_6_39 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 37 [6856714125403504939,17560426822740653233,6584840947223461653,2368634159554587403,8851495]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_40 : List (List Nat) := [[w116,w3,w2,w5,w0,w1,w9],[w3,w2,w5,w0,w1,w307,w4],[w42,w3,w5,w0,w1,w4,w15],[w3,w2,w5,w0,w308,w1,w4],[w3,w2,w5,w0,w1,w309,w4],[w3,w2,w310,w5,w0,w1,w4],[w3,w2,w5,w0,w1,w311,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_40 : LevelN true stop_T 6 stop_d_6_40 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 20 [1388886076916065538,1761283568]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_41 : List (List Nat) := [[w3,w63,w5,w6,w0,w1,w4],[w3,w63,w6,w0,w1,w4],[w3,w63,w5,w0,w1,w4,w15],[w312,w3,w2,w5,w0,w1,w4],[w3,w2,w5,w104,w0,w1,w4],[w11,w7,w3,w2,w5,w0,w1],[w3,w2,w104,w6,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_41 : LevelN true stop_T 6 stop_d_6_41 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 20 [1166737414877680100,805920162308635536]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_42 : List (List Nat) := [[w11,w2,w6,w60,w0,w1,w4],[w11,w3,w2,w8,w6,w0,w1],[w11,w7,w3,w2,w6,w0,w1],[w3,w2,w5,w0,w313,w1,w4],[w3,w2,w5,w0,w1,w314,w4],[w11,w85,w2,w5,w0,w1,w4],[w3,w2,w5,w0,w315,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_42 : LevelN true stop_T 6 stop_d_6_42 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 13 [17993146764326467903,3952947160937335]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_43 : List (List Nat) := [[w11,w83,w3,w2,w5,w0,w1],[w3,w2,w5,w0,w1,w316,w4],[w11,w84,w3,w2,w5,w0,w1],[w11,w86,w2,w5,w0,w1,w4],[w3,w2,w5,w0,w1,w317,w4],[w11,w87,w2,w5,w0,w1,w4],[w11,w88,w2,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_43 : LevelN true stop_T 6 stop_d_6_43 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 5 [919301]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_44 : List (List Nat) := [[w12,w3,w151,w0,w1,w4],[w318,w3,w2,w5,w0,w1,w4],[w3,w2,w5,w6,w50,w1,w4],[w3,w2,w6,w50,w1,w4],[w12,w3,w2,w50,w1,w4],[w3,w2,w5,w50,w1,w28,w4],[w3,w2,w5,w50,w1,w32,w4],[w3,w2,w5,w6,w0,w51,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_44 : LevelN true stop_T 6 stop_d_6_44 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 27 [3570100492083067379,17536825610945364831,13237520996388285009,183522807]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_45 : List (List Nat) := [[w3,w2,w6,w0,w51,w4],[w12,w3,w2,w0,w51,w4],[w3,w2,w5,w0,w27,w51,w4],[w3,w2,w5,w0,w30,w51,w4],[w152,w3,w2,w5,w0,w1,w4],[w7,w39,w3,w2,w5,w0,w1],[w152,w3,w2,w6,w0,w1,w4],[w7,w39,w3,w2,w6,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_45 : LevelN true stop_T 6 stop_d_6_45 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 29 [1944048842680180650,8133273858475160927,2020706333970533873,9190627622249762291,471530936]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_46 : List (List Nat) := [[w319,w3,w2,w5,w0,w1,w4],[w115,w39,w3,w2,w5,w0,w1],[w320,w3,w2,w5,w0,w1,w4],[w116,w39,w3,w2,w5,w0,w1],[w321,w3,w2,w5,w0,w1,w4],[w322,w3,w2,w5,w0,w1,w4],[w323,w3,w2,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_46 : LevelN true stop_T 6 stop_d_6_46 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 9 [775016220620886]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_47 : List (List Nat) := [[w3,w2,w5,w6,w48,w1,w4],[w3,w2,w5,w6,w0,w46,w4],[w40,w3,w2,w5,w8,w0,w1],[w7,w40,w3,w2,w5,w0,w1],[w34,w3,w2,w5,w8,w0,w1],[w7,w34,w3,w2,w5,w0,w1],[w3,w2,w5,w0,w1,w4,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_47 : LevelN true stop_T 6 stop_d_6_47 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 19 [5120016285055480031,14172612707527357615,8133250629183450935,823]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_48 : List (List Nat) := [[w10,w3,w6,w0,w30,w1,w4],[w10,w3,w6,w0,w1,w32,w4],[w7,w10,w3,w5,w6,w0,w1],[w154,w3,w2,w6,w0,w1,w4],[w111,w3,w6,w0,w1,w4],[w83,w3,w2,w6,w0,w1,w4],[w155,w3,w2,w6,w0,w1,w4],[w112,w3,w6,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_48 : LevelN true stop_T 6 stop_d_6_48 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 29 [13897927761080335274,6574989321548275251,17778699368937013471,13897910597865135885,1594750644]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_49 : List (List Nat) := [[w84,w3,w2,w6,w0,w1,w4],[w86,w3,w2,w6,w0,w1,w4],[w89,w3,w6,w0,w1,w4],[w3,w70,w2,w6,w0,w1,w4],[w3,w65,w6,w0,w1,w4],[w3,w2,w5,w6,w0,w56,w4],[w61,w3,w2,w5,w8,w0,w1],[w7,w61,w3,w2,w5,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_49 : LevelN true stop_T 6 stop_d_6_49 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 21 [16083273534933964639,4019092371175832176,923651917743]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_50 : List (List Nat) := [[w3,w2,w5,w6,w57,w1,w4],[w44,w3,w2,w5,w8,w0,w1],[w7,w44,w3,w2,w5,w0,w1],[w2,w5,w6,w41,w0,w1,w4],[w43,w2,w5,w6,w0,w1,w4],[w3,w2,w5,w6,w52,w1,w4],[w3,w2,w5,w6,w0,w53,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_50 : LevelN true stop_T 6 stop_d_6_50 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 23 [14460840354623942879,13451997060349407027,914116309564534537,1009063230767]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_51 : List (List Nat) := [[w7,w3,w2,w5,w8,w0,w1],[w2,w5,w8,w6,w41,w0,w1],[w43,w2,w5,w8,w6,w0,w1],[w3,w2,w5,w8,w6,w52,w1],[w156,w3,w2,w5,w8,w6,w1],[w3,w2,w5,w8,w6,w0,w53],[w157,w3,w2,w5,w8,w6,w0],[w3,w2,w5,w8,w0,w1,w18]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_51 : LevelN true stop_T 6 stop_d_6_51 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 29 [13366929537899638828,17424057367014901235,14625861705934019498,16932883531935120687,66188697370847]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_52 : List (List Nat) := [[w7,w3,w2,w5,w0,w1,w24],[w7,w35,w3,w2,w5,w0,w1],[w7,w3,w2,w5,w0,w1,w25],[w7,w36,w3,w2,w5,w0,w1],[w158,w7,w3,w2,w5,w0,w1],[w7,w3,w117,w2,w5,w0,w1],[w114,w7,w3,w2,w5,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_52 : LevelN true stop_T 6 stop_d_6_52 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 22 [12915122769247318966,18280615983701555963,13489331676699739677]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_53 : List (List Nat) := [[w7,w159,w3,w2,w5,w0,w1],[w7,w3,w2,w5,w0,w160,w1],[w161,w7,w3,w2,w5,w0,w1],[w7,w3,w2,w5,w0,w1,w162],[w163,w7,w3,w2,w5,w0,w1],[w7,w3,w2,w5,w0,w1,w18],[w3,w2,w5,w108,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_53 : LevelN true stop_T 6 stop_d_6_53 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 14 [4304064775395163067,523212750191539]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_54 : List (List Nat) := [[w58,w3,w5,w6,w0,w1,w4],[w3,w2,w5,w109,w0,w1,w4],[w3,w2,w5,w164,w0,w1,w4],[w59,w3,w5,w6,w0,w1,w4],[w3,w2,w5,w110,w0,w1,w4],[w3,w2,w5,w165,w0,w1,w4],[w3,w2,w6,w48,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_54 : LevelN true stop_T 6 stop_d_6_54 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 22 [16082635831341220164,17469708218911732033,8205302463486431501,2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_55 : List (List Nat) := [[w3,w2,w6,w0,w46,w4],[w3,w2,w6,w0,w1,w4,w324],[w10,w40,w3,w6,w0,w1,w4],[w40,w3,w2,w8,w6,w0,w1],[w7,w40,w3,w2,w6,w0,w1],[w10,w3,w6,w60,w0,w1,w4],[w74,w3,w2,w6,w1,w4],[w75,w3,w2,w6,w0,w4],[w3,w2,w6,w325,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_55 : LevelN true stop_T 6 stop_d_6_55 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 58 [17613824162901833039,1005920424720056589,2374452385201045811,8205413711746265567,2280915839842254258,8933637468925459932,16083815379196018483,17762172680484418864,11761853440244015885,232624834519174650]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_56 : List (List Nat) := [[w64,w3,w2,w6,w0,w1,w4],[w64,w3,w2,w6,w0,w1],[w3,w2,w6,w0,w1,w4,w76],[w3,w2,w6,w0,w1,w76],[w3,w2,w6,w326,w0,w1],[w71,w10,w3,w6,w0,w1,w4],[w3,w2,w6,w0,w1,w4,w153],[w10,w34,w3,w6,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_56 : LevelN true stop_T 6 stop_d_6_56 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 36 [17974393311304031263,17417662140888593238,12264366075796746163,16876017156544278751,224415127876593]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_57 : List (List Nat) := [[w34,w3,w2,w8,w6,w0,w1],[w7,w34,w3,w2,w6,w0,w1],[w10,w3,w6,w0,w166,w1,w4],[w61,w10,w3,w6,w0,w1,w4],[w10,w3,w6,w0,w1,w167,w4],[w44,w10,w3,w6,w0,w1,w4],[w7,w10,w3,w6,w0,w1],[w10,w3,w6,w0,w1,w18,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_57 : LevelN true stop_T 6 stop_d_6_57 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 19 [18023684433155614202,15855201624523274869,59386871482]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_58 : List (List Nat) := [[w327,w3,w2,w6,w0,w1,w4],[w3,w2,w6,w0,w328,w1],[w77,w3,w2,w6,w0,w1,w4],[w77,w3,w2,w6,w0,w1],[w3,w329,w2,w6,w0,w1,w4],[w3,w2,w6,w0,w56,w4],[w3,w2,w6,w0,w1,w4,w330],[w61,w3,w2,w8,w6,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_58 : LevelN true stop_T 6 stop_d_6_58 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 33 [3722841777287258026,17969234907145872330,3521590109801070360,10365031453769010685,136515481085426]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_59 : List (List Nat) := [[w7,w61,w3,w2,w6,w0,w1],[w331,w3,w2,w6,w0,w1,w4],[w3,w2,w6,w0,w1,w332],[w78,w3,w2,w6,w0,w1,w4],[w78,w3,w2,w6,w0,w1],[w3,w333,w2,w6,w0,w1,w4],[w3,w2,w6,w57,w1,w4],[w3,w2,w6,w0,w1,w4,w334]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_59 : LevelN true stop_T 6 stop_d_6_59 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 33 [3521721274255657567,17852526430600093503,4161107246427402613,16649229757895121907,13932154346447978719,12]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_60 : List (List Nat) := [[w44,w3,w2,w8,w6,w0,w1],[w7,w44,w3,w2,w6,w0,w1],[w3,w2,w6,w41,w0,w1,w4],[w2,w6,w41,w0,w1,w4],[w43,w2,w6,w0,w1,w4],[w3,w2,w6,w52,w1,w4],[w3,w2,w6,w0,w53,w4],[w7,w3,w2,w8,w6,w0,w1],[w7,w3,w2,w8,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_60 : LevelN true stop_T 6 stop_d_6_60 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 76 [17402155093342798991,11217052371729445239,12623479400255947231,12673686030217688959,12678178583189578235,13114235476932030972,3416828030876840906,17992663133456445344,6888271004765798386,6858003641843383739,1004558214478661112,125592]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_61 : List (List Nat) := [[w3,w2,w8,w6,w0,w1,w24],[w3,w2,w8,w6,w0,w1,w25],[w3,w2,w8,w6,w41,w0,w1],[w2,w8,w6,w41,w0,w1],[w43,w3,w2,w8,w6,w0,w1],[w43,w2,w8,w6,w0,w1],[w3,w2,w8,w6,w0,w52,w1],[w3,w2,w8,w6,w52,w1],[w156,w3,w2,w8,w6,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_61 : LevelN true stop_T 6 stop_d_6_61 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 69 [6853260346874367899,13452004266201430460,16284787196590533369,14265628534744460383,16283253047733424607,2206833824034323375,18208037877274492827,6891793720807305201,4347114881047315403,18050672858605727519,48092271393854477]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_62 : List (List Nat) := [[w3,w2,w8,w6,w0,w1,w53],[w3,w2,w8,w6,w0,w53],[w157,w3,w2,w8,w6,w0],[w3,w2,w8,w6,w0,w1,w18],[w335,w3,w2,w6,w0,w1,w4],[w3,w117,w2,w6,w0,w1,w4],[w7,w3,w168,w6,w0,w1,w4],[w7,w3,w2,w6,w0,w1,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_62 : LevelN true stop_T 6 stop_d_6_62 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 48 [18279832688100556699,12002004766889455362,11542581139146336202,7209695109412294138,4339376201759686879,13939782085743696651,963657017738900402]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_63 : List (List Nat) := [[w7,w35,w3,w2,w6,w0,w1],[w7,w3,w2,w6,w0,w1,w25],[w7,w36,w3,w2,w6,w0,w1],[w158,w7,w3,w2,w6,w0,w1],[w7,w3,w117,w2,w6,w0,w1],[w114,w7,w3,w2,w6,w0,w1],[w7,w159,w3,w2,w6,w0,w1],[w7,w3,w168,w6,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_63 : LevelN true stop_T 6 stop_d_6_63 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 27 [12894856584414950323,4674486519090418143,13528692193078607287,3216612157984552947,12303148]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_64 : List (List Nat) := [[w7,w3,w2,w6,w0,w160,w1],[w161,w7,w3,w2,w6,w0,w1],[w7,w3,w2,w6,w0,w1,w162],[w163,w7,w3,w2,w6,w0,w1],[w7,w3,w2,w6,w0,w1,w18],[w3,w336,w2,w6,w0,w1,w4],[w118,w3,w2,w6,w0,w1,w4],[w3,w2,w108,w6,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_64 : LevelN true stop_T 6 stop_d_6_64 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 12 [4304064779718179771,616953408055541343]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_65 : List (List Nat) := [[w119,w3,w2,w6,w0,w1,w4],[w87,w3,w2,w6,w0,w1,w4],[w58,w3,w6,w0,w1,w4],[w3,w2,w109,w6,w0,w1,w4],[w3,w66,w2,w6,w0,w1,w4],[w3,w2,w164,w6,w0,w1,w4],[w88,w3,w2,w6,w0,w1,w4],[w59,w3,w6,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_65 : LevelN true stop_T 6 stop_d_6_65 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 23 [8714769041045234143,2279901080092678543,11612181304390]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_66 : List (List Nat) := [[w3,w2,w110,w6,w0,w1,w4],[w3,w67,w2,w6,w0,w1,w4],[w3,w2,w165,w6,w0,w1,w4],[w12,w118,w3,w2,w0,w1,w4],[w119,w12,w3,w2,w0,w1,w4],[w12,w87,w3,w2,w0,w1,w4],[w12,w3,w66,w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_66 : LevelN true stop_T 6 stop_d_6_66 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 8 [23074618905472833]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_67 : List (List Nat) := [[w12,w88,w3,w2,w0,w1,w4],[w12,w3,w67,w2,w0,w1,w4],[w3,w2,w5,w0,w1,w4,w337],[w3,w2,w5,w0,w1,w4,w338],[w3,w2,w5,w0,w339,w1,w4],[w3,w2,w5,w0,w340,w1,w4],[w3,w65,w5,w0,w27,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_67 : LevelN true stop_T 6 stop_d_6_67 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 3 [398879]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_68 : List (List Nat) := [[w3,w2,w341,w5,w0,w1,w4],[w3,w2,w5,w0,w342,w1,w4],[w3,w2,w5,w0,w343,w1,w4],[w3,w2,w5,w0,w1,w4,w344],[w3,w2,w5,w0,w345,w1,w4],[w3,w2,w5,w0,w1,w4,w346],[w3,w2,w5,w0,w1,w347,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_68 : LevelN true stop_T 6 stop_d_6_68 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 2 [16]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_69 : List (List Nat) := [[w3,w65,w5,w0,w1,w28,w4],[w3,w2,w348,w5,w0,w1,w4],[w3,w2,w5,w0,w1,w349,w4],[w3,w2,w5,w350,w0,w1,w4],[w169,w2,w5,w0,w1,w4,w120],[w170,w85,w2,w5,w0,w1,w4],[w3,w2,w5,w0,w351,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_69 : LevelN true stop_T 6 stop_d_6_69 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 5 [1496294345592584]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_70 : List (List Nat) := [[w352,w3,w2,w5,w0,w1,w4],[w3,w2,w5,w0,w1,w353,w4],[w354,w3,w2,w5,w0,w1,w4],[w89,w3,w5,w0,w1,w4,w15],[w3,w2,w5,w0,w1,w355,w4],[w356,w3,w2,w5,w0,w1,w4],[w58,w3,w5,w0,w1,w4,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_70 : LevelN true stop_T 6 stop_d_6_70 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 2 [17]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_71 : List (List Nat) := [[w59,w3,w5,w0,w1,w4,w15],[w3,w357,w2,w5,w0,w1,w4],[w3,w358,w2,w5,w0,w1,w4],[w3,w359,w2,w5,w0,w1,w4],[w171,w10,w3,w5,w0,w1,w4],[w3,w2,w360,w5,w0,w1,w4],[w3,w2,w5,w0,w1,w4,w361]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_71 : LevelN true stop_T 6 stop_d_6_71 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 5 [4187739971409]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_72 : List (List Nat) := [[w3,w2,w5,w0,w1,w4,w362],[w3,w2,w105,w5,w0,w1,w4],[w3,w2,w5,w0,w363,w1,w4],[w3,w2,w5,w0,w364,w1,w4],[w3,w2,w365,w5,w0,w1,w4],[w3,w2,w5,w0,w1,w4,w366],[w3,w2,w5,w0,w1,w4,w367]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_72 : LevelN true stop_T 6 stop_d_6_72 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 7 [1429956027889]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_73 : List (List Nat) := [[w3,w2,w5,w0,w1,w368,w4],[w3,w2,w5,w369,w0,w1,w4],[w3,w2,w106,w5,w0,w1,w4],[w3,w2,w370,w5,w0,w1,w4],[w3,w2,w5,w0,w1,w371,w4],[w372,w3,w2,w5,w0,w1,w4],[w3,w2,w65,w0,w1,w4,w90]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_73 : LevelN true stop_T 6 stop_d_6_73 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 10 [176218664057927152,379]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_74 : List (List Nat) := [[w3,w2,w373,w5,w0,w1,w4],[w3,w2,w374,w5,w0,w1,w4],[w3,w2,w5,w0,w1,w4,w375],[w3,w2,w5,w0,w1,w4,w376],[w3,w2,w377,w5,w0,w1,w4],[w3,w2,w5,w0,w1,w4,w378],[w3,w2,w141,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_74 : LevelN true stop_T 6 stop_d_6_74 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 10 [7646533532335027013,2760181]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_75 : List (List Nat) := [[w3,w2,w379,w5,w0,w1,w4],[w3,w2,w380,w5,w0,w1,w4],[w381,w3,w2,w5,w0,w1,w4],[w382,w3,w2,w5,w0,w1,w4],[w3,w2,w383,w5,w0,w1,w4],[w3,w2,w384,w5,w0,w1,w4],[w385,w3,w2,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_75 : LevelN true stop_T 6 stop_d_6_75 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 10 [142542446896]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_76 : List (List Nat) := [[w386,w3,w2,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_76 : LevelN true stop_T 6 stop_d_6_76 := levelStep_fast (nl := 140) (nx := stop_x_5) (decHints stop_P 2 [49]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6 : List (List Nat) := ((((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)))) ++ (((stop_d_6_9 ++ stop_d_6_10) ++ (stop_d_6_11 ++ (stop_d_6_12 ++ stop_d_6_13))) ++ ((stop_d_6_14 ++ stop_d_6_15) ++ (stop_d_6_16 ++ (stop_d_6_17 ++ stop_d_6_18))))) ++ ((((stop_d_6_19 ++ stop_d_6_20) ++ (stop_d_6_21 ++ stop_d_6_22)) ++ ((stop_d_6_23 ++ stop_d_6_24) ++ (stop_d_6_25 ++ (stop_d_6_26 ++ stop_d_6_27)))) ++ (((stop_d_6_28 ++ stop_d_6_29) ++ (stop_d_6_30 ++ (stop_d_6_31 ++ stop_d_6_32))) ++ ((stop_d_6_33 ++ stop_d_6_34) ++ (stop_d_6_35 ++ (stop_d_6_36 ++ stop_d_6_37)))))) ++ (((((stop_d_6_38 ++ stop_d_6_39) ++ (stop_d_6_40 ++ stop_d_6_41)) ++ ((stop_d_6_42 ++ stop_d_6_43) ++ (stop_d_6_44 ++ (stop_d_6_45 ++ stop_d_6_46)))) ++ (((stop_d_6_47 ++ stop_d_6_48) ++ (stop_d_6_49 ++ (stop_d_6_50 ++ stop_d_6_51))) ++ ((stop_d_6_52 ++ stop_d_6_53) ++ (stop_d_6_54 ++ (stop_d_6_55 ++ stop_d_6_56))))) ++ ((((stop_d_6_57 ++ stop_d_6_58) ++ (stop_d_6_59 ++ (stop_d_6_60 ++ stop_d_6_61))) ++ ((stop_d_6_62 ++ stop_d_6_63) ++ (stop_d_6_64 ++ (stop_d_6_65 ++ stop_d_6_66)))) ++ (((stop_d_6_67 ++ stop_d_6_68) ++ (stop_d_6_69 ++ (stop_d_6_70 ++ stop_d_6_71))) ++ ((stop_d_6_72 ++ stop_d_6_73) ++ (stop_d_6_74 ++ (stop_d_6_75 ++ stop_d_6_76)))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_9 stop_l_6_10) (LevelN_append stop_l_6_11 (LevelN_append stop_l_6_12 stop_l_6_13))) (LevelN_append (LevelN_append stop_l_6_14 stop_l_6_15) (LevelN_append stop_l_6_16 (LevelN_append stop_l_6_17 stop_l_6_18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_19 stop_l_6_20) (LevelN_append stop_l_6_21 stop_l_6_22)) (LevelN_append (LevelN_append stop_l_6_23 stop_l_6_24) (LevelN_append stop_l_6_25 (LevelN_append stop_l_6_26 stop_l_6_27)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_28 stop_l_6_29) (LevelN_append stop_l_6_30 (LevelN_append stop_l_6_31 stop_l_6_32))) (LevelN_append (LevelN_append stop_l_6_33 stop_l_6_34) (LevelN_append stop_l_6_35 (LevelN_append stop_l_6_36 stop_l_6_37)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_38 stop_l_6_39) (LevelN_append stop_l_6_40 stop_l_6_41)) (LevelN_append (LevelN_append stop_l_6_42 stop_l_6_43) (LevelN_append stop_l_6_44 (LevelN_append stop_l_6_45 stop_l_6_46)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_47 stop_l_6_48) (LevelN_append stop_l_6_49 (LevelN_append stop_l_6_50 stop_l_6_51))) (LevelN_append (LevelN_append stop_l_6_52 stop_l_6_53) (LevelN_append stop_l_6_54 (LevelN_append stop_l_6_55 stop_l_6_56))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_57 stop_l_6_58) (LevelN_append stop_l_6_59 (LevelN_append stop_l_6_60 stop_l_6_61))) (LevelN_append (LevelN_append stop_l_6_62 stop_l_6_63) (LevelN_append stop_l_6_64 (LevelN_append stop_l_6_65 stop_l_6_66)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_67 stop_l_6_68) (LevelN_append stop_l_6_69 (LevelN_append stop_l_6_70 stop_l_6_71))) (LevelN_append (LevelN_append stop_l_6_72 stop_l_6_73) (LevelN_append stop_l_6_74 (LevelN_append stop_l_6_75 stop_l_6_76)))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 559 = stop_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_0 : List (List Nat) := [[w2,w31,w5,w0,w1,w4,w9],[w11,w2,w31,w5,w0,w1,w4],[w3,w2,w5,w60,w0,w1,w4],[w68,w3,w2,w31,w5,w0,w1,w4],[w68,w3,w2,w5,w0,w1,w4],[w91,w3,w2,w31,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 110 [15665482757455096610,1306062588081696149,17811732107308961057,17503521758773050483,6437448800118162290,17982883789553568101,1245689564389957917,610103975933452820,3981013817670771167,612093]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_1 : List (List Nat) := [[w92,w3,w2,w31,w5,w0,w1,w4],[w3,w2,w387,w31,w5,w0,w1,w4],[w3,w2,w5,w0,w1,w4,w120],[w172,w3,w2,w31,w5,w0,w1,w4],[w172,w3,w2,w5,w0,w1,w4],[w3,w2,w31,w5,w0,w30,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 63 [3326921017897654648,11508816379769997641,3752097728001118226,17271842813992326723,6162041741404081649,9]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_2 : List (List Nat) := [[w3,w2,w31,w5,w0,w1,w32,w4],[w3,w2,w31,w5,w0,w1,w4,w19],[w37,w3,w2,w31,w5,w0,w1,w4],[w3,w2,w31,w5,w0,w1,w18,w4],[w3,w2,w31,w5,w0,w1,w4,w24],[w35,w3,w2,w31,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 31 [10387996314260961599,17681465930560807920,3728482628097475]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_3 : List (List Nat) := [[w3,w2,w31,w5,w0,w1,w4,w25],[w36,w3,w2,w31,w5,w0,w1,w4],[w3,w2,w5,w142,w0,w1,w4],[w3,w2,w5,w0,w1,w4,w20],[w3,w2,w5,w0,w1,w20],[w3,w2,w79,w5,w0,w1],[w21,w2,w5,w0,w1,w4,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 149 [17577707853936738168,1810098677608431906,5706209679044387564,1807037121317429760,3757396403466542891,6234946846129332020,8675329535198510934,4751315073170924152,17892592391383283535,8016964167451164481,12823507022608577019,8026531226161983967,11395197902393402364,18037162652394369504,5827632689084161956,16086028812787102970,4399452309193817744,153165072278499218,599310655713056]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_4 : List (List Nat) := [[w21,w3,w2,w5,w0,w30,w1,w4],[w21,w3,w2,w5,w0,w1,w32,w4],[w21,w3,w2,w5,w0,w1,w4,w19],[w37,w21,w3,w2,w5,w0,w1,w4],[w21,w3,w2,w5,w0,w1,w18,w4],[w21,w3,w2,w5,w0,w1,w4,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 57 [17412313980310016613,17892541963420469145,12245905317991739828,5700324778907273200,5725233952898639106,2675231591723156729,1595425247]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_5 : List (List Nat) := [[w35,w21,w3,w2,w5,w0,w1,w4],[w21,w3,w2,w5,w0,w1,w4,w25],[w36,w21,w3,w2,w5,w0,w1,w4],[w2,w5,w26,w0,w1,w4,w9],[w11,w2,w5,w26,w0,w1,w4],[w3,w2,w26,w6,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 110 [607753536677354992,1725399767578144632,6847247293043763696,4766390989327669441,4629859394503153993,15312118546759426564,15339207288606913265,1476923336811626500,2737841450682073395,3581306393379090706,976701596523]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_6 : List (List Nat) := [[w45,w3,w2,w5,w26,w0,w1,w4],[w45,w3,w2,w5,w0,w1,w4],[w3,w2,w5,w26,w0,w27,w1,w4],[w3,w2,w5,w26,w0,w1,w28,w4],[w3,w2,w5,w26,w0,w1,w4,w15],[w10,w3,w2,w5,w26,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 70 [17048680137208967460,610103975792652817,9208703424584349567,18360827904200038387,17043862691777354253,9795777179040436399,4247052956867728047,607]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_7 : List (List Nat) := [[w388,w3,w2,w5,w26,w0,w1,w4],[w389,w3,w2,w5,w26,w0,w1,w4],[w3,w2,w5,w390,w26,w0,w1,w4],[w3,w2,w5,w0,w1,w4,w391],[w113,w3,w2,w5,w26,w0,w1,w4],[w113,w3,w2,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 69 [4147975618616068438,8671213323165995404,1172062803820354936,9679753072389518767,8022865689765124215,1005324022445896501,147906445]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_8 : List (List Nat) := [[w3,w2,w5,w26,w0,w1,w18,w4],[w3,w2,w5,w26,w0,w1,w4,w24],[w35,w3,w2,w5,w26,w0,w1,w4],[w3,w2,w5,w26,w0,w1,w4,w25],[w36,w3,w2,w5,w26,w0,w1,w4],[w3,w2,w62,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 66 [8499807828240129844,8860698878203304277,4702365693163772279,4336755132568629793,7302043625118495229,16148321044344]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_9 : List (List Nat) := [[w3,w2,w5,w0,w1,w4,w143],[w29,w2,w5,w0,w1,w4,w9],[w29,w3,w2,w6,w0,w1,w4],[w29,w3,w2,w5,w0,w27,w1,w4],[w29,w3,w2,w5,w0,w1,w28,w4],[w29,w3,w2,w5,w0,w1,w4,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 105 [8031880556340053026,5279128479749451543,2493571595294303587,18186062098871428569,4944967758260440075,10453765336866047010,12928480702184362211,5407683617021210417,16079300183355030852,3255859260003221345,94687]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_10 : List (List Nat) := [[w29,w10,w3,w2,w5,w0,w1,w4],[w29,w3,w2,w5,w0,w1,w18,w4],[w29,w3,w2,w5,w0,w1,w4,w24],[w35,w29,w3,w2,w5,w0,w1,w4],[w29,w3,w2,w5,w0,w1,w4,w25],[w36,w29,w3,w2,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 44 [5890466140905741808,5933168104797710454,3062201919598779378,10889123582260179576,2850592]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_11 : List (List Nat) := [[w2,w5,w0,w13,w1,w14,w4],[w17,w2,w5,w0,w13,w1,w4],[w2,w5,w0,w13,w1,w4,w9],[w11,w2,w5,w0,w13,w1,w4],[w3,w2,w5,w6,w0,w13,w1,w4],[w3,w2,w6,w0,w13,w1,w4],[w12,w3,w2,w0,w13,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 241 [18239350853550341247,2482043180065165169,7137977772079706895,15562617770345011561,8794952151704533282,17383640508146876306,8211925942171418560,1119269834811569823,6877556416244170636,1005586521540868346,6411385298915221440,17785253042473360674,2274429987929552925,17952141955905774125,14654709343463686130,9295361626796228863,4681808504469393148,3844595673302567771,1809880523007065183,6697051316871664095,11309376900360339211,17999130261954610191,17535667375214123995,13092163904549666795,13410462908617699761,4680383076524267765,921844482691055860,4555656622083458511,7826158571801397696,13454163892002872671,7817030320348645066,507487]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_12 : List (List Nat) := [[w54,w3,w2,w5,w0,w1,w4],[w3,w2,w5,w0,w13,w1,w28,w4],[w3,w2,w5,w0,w13,w1,w4,w15],[w10,w3,w2,w5,w0,w13,w1,w4],[w72,w3,w2,w5,w0,w1,w4],[w3,w2,w5,w0,w13,w1,w32,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 107 [8652014406656661089,10347314331042836615,15416772460558464500,9680522385581644885,130483397649309175,10788642468605829599,14919565592545395970,2157583093088664822,17331953916431373162,17539538745890667037,7323412779540370752,375149158264]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_13 : List (List Nat) := [[w3,w2,w5,w0,w13,w1,w4,w19],[w37,w3,w2,w5,w0,w13,w1,w4],[w22,w3,w2,w5,w0,w4],[w47,w3,w2,w5,w0,w1,w4],[w3,w2,w5,w0,w13,w1,w4,w25],[w36,w3,w2,w5,w0,w13,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 118 [6006291034787413855,17856549021518155817,10588498316468144669,2186837339273770233,10921005859037221711,17604451064676612399,14957283186276689320,17604458921858113107,11664059590217419293,8612609151144671485,17983594419743421784,14923273266492497816,6080104988925235028,9300460076205955087,16070253686293143031,495521]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_14 : List (List Nat) := [[w3,w2,w144,w5,w0,w1,w4],[w3,w2,w5,w145,w0,w1,w4],[w3,w2,w5,w0,w1,w4,w82],[w16,w2,w5,w0,w1,w14,w4],[w16,w2,w5,w0,w1,w4,w9],[w16,w3,w2,w5,w6,w0,w1,w4],[w16,w3,w2,w6,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 219 [1018009087693428258,8652911608144952701,3387465441526804615,16078490886699414865,5412747523698926513,9761628420446311714,2519009928496144176,12816969687596708319,4687671140469644791,3761802141662649841,9408268628619843157,16079735091949859458,17455726696741010097,7147016955443220274,2463740640823239439,16078046244456231487,12816998259320038321,16091658310157803005,15057179389522408720,4842533037113579158,1088778135339397682,17344419754195940718,16083281260047327501,11652139010356458689,13096994707349156319,16090142238791742640,13461116216417762993,17345827130421671344,190533133]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_15 : List (List Nat) := [[w16,w12,w3,w2,w0,w1,w4],[w16,w3,w2,w5,w0,w1,w28,w4],[w16,w3,w2,w5,w0,w1,w4,w15],[w16,w10,w3,w2,w5,w0,w1,w4],[w16,w3,w2,w5,w0,w1,w32,w4],[w16,w3,w2,w5,w0,w1,w4,w19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 71 [1590015912404050164,13597170716522937725,16001144115213236154,14973216351945797831,9776308042331770041,6233529714273546866,2157413466126360050,8849403035711898300,7646870265084716840,63382168357]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_16 : List (List Nat) := [[w16,w37,w3,w2,w5,w0,w1,w4],[w16,w3,w2,w5,w0,w1,w4,w25],[w36,w16,w3,w2,w5,w0,w1,w4],[w2,w5,w0,w1,w14,w4,w9],[w11,w2,w5,w0,w1,w14,w4],[w3,w2,w5,w6,w0,w1,w14,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 114 [7287054952843451888,2592893734445281912,16077900276322153202,3417630670613455825,1215814729202786196,3417525259933513431,2814636319296575892,2452351286773385602,16110130191984502543,17640915633864309201,14780238731110366493,2158596204870573901,4735171136705274589,2158200506734375747,8477168898269181]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_17 : List (List Nat) := [[w3,w2,w6,w0,w1,w14,w4],[w12,w3,w2,w0,w1,w14,w4],[w3,w2,w5,w0,w27,w1,w14,w4],[w55,w3,w2,w5,w0,w1,w4],[w3,w2,w5,w0,w1,w14,w4,w15],[w10,w3,w2,w5,w0,w1,w14,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 155 [2160741825998152159,17419588124846791595,13599834017105043404,13165395961771203521,17789745429120687601,6560454977644101149,11869475282562538251,5835474413253943147,14958131183312913679,14964314748520938168,13554640519865114109,912873575322672065,16275777520428428333,8921100840706291931,6764933887647020815,7302097738443293015,1144441994126299681,1061931548545245081,16121892355790430431,17428651221302964465,186897314214780402,2157591587057688327,8006820003849465615]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_18 : List (List Nat) := [[w3,w2,w5,w0,w30,w1,w14,w4],[w73,w3,w2,w5,w0,w1,w4],[w3,w2,w5,w0,w1,w14,w4,w19],[w37,w3,w2,w5,w0,w1,w14,w4],[w23,w3,w2,w5,w1,w4],[w3,w2,w5,w0,w1,w14,w4,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 106 [6337091923047872271,8580359073835811927,260960221149816150,5833231470970396569,16118134530278494071,14924349104698129393,17307304639450935092,8778916335491283362,16128789745804070686,16275760692440571345,17431109918790755064,8498819862761693090,2161252484725493534,17683119132556519391,123072285]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_19 : List (List Nat) := [[w35,w3,w2,w5,w0,w1,w14,w4],[w49,w3,w2,w5,w0,w1,w4],[w3,w2,w147,w5,w0,w1,w4],[w3,w2,w5,w148,w0,w1,w4],[w3,w2,w5,w0,w1,w4,w81],[w17,w2,w5,w0,w1,w4,w9],[w17,w3,w2,w5,w6,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 197 [612585203041333289,4842530554299559409,2161305022445938006,2160005846769147851,8006822833178146766,17844965942520386039,206921594761803537,6215869598782000673,216982009520025957,5208451421753290975,17379674580792303394,7302154894392315949,12744912079885977460,578728149274720124,18379435820918964959,3787577803972669709,16078546078459647540,658190904797896962,207077819396841248,15784536292974530044,4825274119622602975,3310763940289616024,3312256925347738320,1236976]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_20 : List (List Nat) := [[w17,w3,w2,w6,w0,w1,w4],[w17,w12,w3,w2,w0,w1,w4],[w17,w3,w2,w5,w0,w27,w1,w4],[w17,w3,w2,w5,w0,w1,w4,w15],[w17,w10,w3,w2,w5,w0,w1,w4],[w17,w3,w2,w5,w0,w30,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 109 [3796971597867310875,5407498631988194803,3311476459191532220,17415899909352099617,3312626359864111149,5849599852919069489,2234335288755877535,13946958725741783872,3312322538768217792,14634720561905519488,14752669639040027563,1359846459149832384,16082300563123803126,10461281564357494546,3310799270641006706,518633111457]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_21 : List (List Nat) := [[w17,w3,w2,w5,w0,w1,w4,w19],[w17,w37,w3,w2,w5,w0,w1,w4],[w17,w3,w2,w5,w0,w1,w4,w24],[w17,w35,w3,w2,w5,w0,w1,w4],[w3,w2,w392,w5,w0,w1,w4],[w3,w2,w5,w393,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 86 [198490370368991794,3310799207659279071,8701220647625416673,9736820735597424112,4611915618253410530,2310637393265648691,16074221247059469326,4649817516915163426,4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_22 : List (List Nat) := [[w38,w3,w2,w5,w6,w0,w1,w4],[w38,w3,w2,w6,w0,w1,w4],[w12,w38,w3,w2,w0,w1,w4],[w38,w3,w2,w5,w0,w27,w1,w4],[w38,w3,w2,w5,w0,w1,w28,w4],[w38,w3,w2,w5,w0,w30,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 85 [796893239766434612,4184073654115705567,12803938640807996915,1084539185902787494,17631861174951387355,940442770996924336,13236882707595051201,362065776283793338,6278826051807617759,658333721587287302]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_23 : List (List Nat) := [[w38,w3,w2,w5,w0,w1,w32,w4],[w38,w3,w2,w5,w0,w1,w18,w4],[w3,w2,w5,w6,w0,w1,w4,w9],[w3,w2,w6,w0,w1,w4,w9],[w12,w3,w2,w0,w1,w4,w9],[w3,w2,w5,w0,w27,w1,w4,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 126 [12839182692049252487,18343093309864445797,2512747701843574549,17450883556854416205,3665652117583082393,207109502160315889,3137931044050412731,3665695980984670750,5993715178430213618,6560397973828023007,5475087537504213771,10108545471559175820,3314033173822647083,3133251329577438144,7785716655334797611,2980762808052559275,6438233077862756453]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_24 : List (List Nat) := [[w3,w2,w5,w0,w1,w28,w4,w9],[w3,w2,w5,w0,w1,w4,w9,w15],[w42,w3,w2,w5,w0,w1,w4,w9],[w42,w3,w2,w5,w0,w1,w4],[w3,w2,w5,w0,w30,w1,w4,w9],[w3,w2,w5,w0,w1,w32,w4,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 86 [3665828039407118701,10460669161591961979,10570567211183899154,9679753145543098393,3141562765985650807,16072831618946769631,3665695965361389232,15217089550516138684,10944642064538064277,7]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_25 : List (List Nat) := [[w3,w2,w5,w0,w1,w4,w9,w19],[w173,w3,w2,w5,w0,w1,w4,w9],[w173,w3,w2,w5,w0,w1,w4],[w3,w2,w5,w0,w1,w18,w4,w9],[w3,w2,w5,w0,w1,w4,w9,w24],[w394,w3,w2,w5,w0,w1,w4,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 73 [292333763253515410,7302192156791140672,4091735324473198456,6705623919875601292,7576696784117692534,10279469852005]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_26 : List (List Nat) := [[w3,w2,w5,w0,w1,w4,w9,w25],[w395,w3,w2,w5,w0,w1,w4,w9],[w3,w2,w63,w5,w0,w1,w4],[w3,w2,w5,w396,w0,w1,w4],[w3,w2,w5,w0,w1,w4,w9],[w11,w3,w2,w5,w6,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 126 [10923483655577309805,17384703781304799266,5743007479600194605,2285885187501155379,4818591093589295138,10702655416101057060,16149911092298159133,5278976950281614000,1454084368862897507,5185124072121709377,28198006975573835]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_27 : List (List Nat) := [[w11,w3,w2,w6,w0,w1,w4],[w11,w12,w3,w2,w0,w1,w4],[w11,w3,w2,w5,w0,w27,w1,w4],[w11,w3,w2,w5,w0,w1,w28,w4],[w11,w3,w2,w5,w0,w1,w4,w15],[w11,w3,w2,w5,w0,w30,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 111 [13813176536859873498,6560465022897926431,3119617177617632075,5472705569441709051,16121280604384383455,15322422380813332401,873627619889463761,14676047207720602476,18208122627033013547,7312662494781877533,2914670071147000402,4818610622956756775,5937384977557786899,4818573411907546610,15]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_28 : List (List Nat) := [[w11,w3,w2,w5,w0,w1,w32,w4],[w11,w3,w2,w5,w0,w1,w4,w19],[w11,w3,w2,w5,w0,w1,w18,w4],[w11,w3,w2,w5,w0,w1,w4,w24],[w11,w3,w2,w5,w0,w1,w4,w25],[w3,w2,w151,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 84 [165873445923615367,5971531390572909279,16123822209271101010,2158954192865013700,14952646235200025184,2164288693598347051,10016116819508530827,1011189535186629440,6321]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_29 : List (List Nat) := [[w3,w2,w5,w397,w0,w1,w4],[w3,w2,w5,w50,w1,w4],[w3,w2,w5,w0,w51,w4],[w39,w3,w2,w5,w6,w0,w1,w4],[w39,w3,w2,w6,w0,w1,w4],[w12,w39,w3,w2,w0,w1,w4],[w39,w3,w2,w5,w0,w27,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 219 [17379779033802511513,610103975804433709,3889245435064348740,10516150451351592441,5971581738803397087,5971550957829697016,17663035472560987738,3311094734874746637,2184773718234062789,17966540878497576416,2195994071154948540,16514133941014361056,16096427274598217247,16149469287480946786,13897921470322922993,3694605490691513968,830120225383842564,3310298974606152415,16083376314975959606,13450372881387140194,13451780256539193520,6987539656003658161,5048329998267195019,8890376211052688911,10055241841155485995,13238985174160182289,17667043921609015495,8897720313612827515,3310234123180407755,8515726576294485862]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_30 : List (List Nat) := [[w39,w3,w2,w5,w0,w1,w28,w4],[w39,w3,w2,w5,w0,w30,w1,w4],[w39,w3,w2,w5,w0,w1,w32,w4],[w39,w3,w2,w5,w0,w1,w18,w4],[w40,w3,w2,w5,w6,w0,w1,w4],[w34,w3,w2,w5,w6,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 62 [3310269453420942047,3310234123358826630,18181840128553705382,9756404476191737761,10669385132427571280,16364926755967689439,8277605317398814496,17902053955561853248,10517157677]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_31 : List (List Nat) := [[w34,w3,w2,w5,w0,w1,w4],[w10,w3,w5,w6,w0,w1,w4],[w3,w2,w6,w0,w30,w1,w4],[w3,w2,w6,w0,w1,w32,w4],[w3,w2,w6,w0,w1,w4,w19],[w37,w3,w2,w6,w0,w1,w4],[w61,w3,w2,w5,w6,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 240 [6153202289421336985,3427401438006376326,207044369748004502,5533415741827539710,2013777313455721636,14833947270311580108,14748376252840095228,3796734298072936682,3463007740794187251,3905873078956618463,16072014682697963030,17555993633582593264,3311048088926525229,8277388580946527399,1736199458562969851,6633228034913829651,16085199166629425931,14145088307604438130,4499904434023772589,6571608389096312880,12967884174884811547,16361915031437431572,4734245490208223505,16097009977892945182,16083818574249046402,942535298]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_32 : List (List Nat) := [[w44,w3,w2,w5,w6,w0,w1,w4],[w3,w2,w5,w8,w6,w0,w1,w4],[w3,w2,w5,w8,w6,w0,w1],[w3,w2,w5,w8,w0,w1],[w3,w2,w5,w0,w1,w4,w90],[w7,w3,w2,w5,w6,w0,w1,w4],[w7,w3,w2,w5,w6,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 218 [9286153361298047252,17763005450123703088,12588707510805821485,9430321233958474772,13271530977041969337,9430476244409070272,4157230234014723581,4518213429339373235,3184822481101841196,16134196189770296819,3729423453068853122,12923129654523626207,4468348403205455545,16103812527749357372,4518125812090535889,13743225442660314091,3657815967401623225,2967295777882424108,15901592099176479804,13224685501260468467,17562824965417614131,4288235208361862957,13271540424015854515,17523632455342603011,3727770183423174445,15797417734674037518,3927947229842124275]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_33 : List (List Nat) := [[w7,w3,w2,w5,w0,w1,w4],[w7,w3,w2,w5,w0,w1],[w3,w2,w5,w6,w0,w1,w18,w4],[w3,w2,w5,w6,w0,w1,w4,w24],[w35,w3,w2,w5,w6,w0,w1,w4],[w3,w2,w5,w6,w0,w1,w4,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 162 [4269758854309423506,3713068794425094369,17744991644319687391,4265168032797242925,5273149686425836451,16098448859437653788,3312840489684563858,3725354558658657193,14496519383815011259,2083246869749636315,18140459421144915515,3310394074495400989,13510301025394433025,10583418698808900531,8671175533191613887,3310870163440575199,818276541927328761,11736162023420277812,4192270918228391250,11736128654250279455,10583186940486596276,14887300597]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_34 : List (List Nat) := [[w36,w3,w2,w5,w6,w0,w1,w4],[w40,w3,w2,w6,w0,w1,w4],[w3,w2,w6,w60,w0,w1,w4],[w71,w3,w2,w6,w0,w1,w4],[w34,w3,w2,w6,w0,w1,w4],[w10,w3,w6,w0,w1,w4],[w3,w2,w6,w0,w166,w1,w4],[w61,w3,w2,w6,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 291 [225015251927581492,7130519015972573919,13021234332794833675,5443213637247414448,18035678654995569483,1809871675793186585,8133247990818266955,16121248370623715830,3665708197432573090,14640989924812402160,12912014414044605950,7724547589519584757,17523702823684907743,15211456615495441197,3941506424108204799,3696098443888898843,1382028164982320634,1288991763667877195,818347860536111428,16103515444818438939,3797461799212656434,17573572807708807647,17739545951270281517,16909659776363760429,1143257747675565249,16116744729091177122,18291566559210896802,17645630147805237211,12889263782195310893,15793545618217709051,18099388465350095583,12525090955737300442,12733288172258130653,3463039479926616884,809437228906869471,13093565776962384867,3687372747537330608,3311468765793993439,3521545615249726300,6587690892569719612,13428463250846718811,1007804522171332016,17344260176946859667,199809443007533]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_35 : List (List Nat) := [[w3,w2,w6,w0,w1,w167,w4],[w44,w3,w2,w6,w0,w1,w4],[w3,w2,w8,w6,w0,w1,w4],[w3,w2,w8,w6,w0,w1],[w3,w2,w6,w0,w1,w4,w90],[w7,w3,w2,w6,w0,w1,w4],[w7,w3,w2,w6,w0,w1],[w398,w3,w2,w6,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_35 : LevelN true stop_T 7 stop_d_7_35 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 351 [1223504512678566763,3310444480518361331,3678151285429875675,16114754039080607579,4450365449832709058,12773357218246614859,14042042678469987825,15195043097289864639,1008297102710384304,2011752171362639624,7722879452658473779,5426043678842812955,3311327562241486330,14894578526411496084,4255530810472315314,795917145060260363,1953342318014020123,4166638521456500963,15195000710695673660,3313131913456887755,15195124449559109581,4367134786366660527,16275864177562484415,11235332748442938870,11235244312644758763,17929639269541583851,3310395174533438765,16347921710159481374,4349964832360771059,3590177283564645875,17524834101488705340,3311232789920906797,3581966100367385575,17934142180351522483,12746486765524316973,1948751710368014611,3311591443031354219,13491471864190656339,12165031813382291003,13466571970220511967,17423550506277416445,16140388687293701677,17500771802097250546,13390010439580050354,14822739314234752446,16407113663919369713,18283122308980289009,9087685488973832187,16409907251617534687,3311021185455570357,17518117989843317549,3495601714763108141,16947524145731820302,176899566550507]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_36 : List (List Nat) := [[w3,w2,w6,w0,w1,w18,w4],[w3,w2,w6,w0,w1,w4,w24],[w35,w3,w2,w6,w0,w1,w4],[w3,w2,w6,w0,w1,w4,w25],[w36,w3,w2,w6,w0,w1,w4],[w12,w3,w2,w0,w1,w18,w4],[w12,w3,w2,w0,w1,w4,w24],[w35,w12,w3,w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_36 : LevelN true stop_T 7 stop_d_7_36 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 275 [16090054471851903835,17144393242167400946,3312029969889149663,9164252271036707759,13092449280014884363,17706495031531277808,17633198608486154029,5483711218496360237,13095890332586611905,17234707201338977776,1993927082615977395,17500883365218949979,4463975546980748207,16071970097961683456,16347972901673885248,7731390949205188795,11593895835150311243,2323284243286595009,16126877875258202987,13092159515018343171,1961030448840816048,11659200499239894522,14558912398775017267,12453332360559980981,11597245928345316858,3291124866255746285,17083846496202050475,1007311851702243025,15044908834599250836,11347787097525697202,7830806792515722572,1496540895158955211,12739206473121579340,2806545996425182167,279077225840636940,13026575875672160185,2297977037710144218,11823100251090]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_37 : List (List Nat) := [[w12,w3,w2,w0,w1,w4,w25],[w36,w12,w3,w2,w0,w1,w4],[w399,w3,w2,w5,w0,w1,w4],[w400,w3,w2,w5,w0,w1,w4],[w3,w2,w5,w0,w27,w1,w32,w4],[w3,w2,w5,w0,w27,w1,w4,w19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_37 : LevelN true stop_T 7 stop_d_7_37 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 132 [12370626028763962541,14252208230488722221,14321669684477385749,3960842031867803328,279077230136652971,13168738400084998075,2244215359756808391,7355885324372458707,16071226687972741953,14942087412611849219,9516463703517731109,13897915198076815479,6155310138024582966,279074015400083679,91667551967070]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_38 : List (List Nat) := [[w37,w3,w2,w5,w0,w27,w1,w4],[w115,w3,w2,w5,w0,w1,w4],[w3,w2,w5,w0,w27,w1,w4,w25],[w36,w3,w2,w5,w0,w27,w1,w4],[w401,w3,w2,w5,w0,w1,w4],[w3,w2,w5,w0,w30,w1,w28,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_38 : LevelN true stop_T 7 stop_d_7_38 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 90 [1242413300307727327,6995852962159470994,8515735367806453624,6021558137934439023,6292113480159212533,1765823582282207333,4463209172503513396,17077314951019301185,393309869052356639]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_39 : List (List Nat) := [[w402,w3,w2,w5,w0,w1,w4],[w3,w2,w5,w0,w1,w28,w4,w19],[w37,w3,w2,w5,w0,w1,w28,w4],[w3,w2,w5,w0,w1,w28,w4,w24],[w35,w3,w2,w5,w0,w1,w28,w4],[w116,w3,w2,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_39 : LevelN true stop_T 7 stop_d_7_39 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 89 [1469675922918549906,8002323706795651137,17831933315608022515,1431990161798819597,6349953694828627736,506786167740299142,3693382782881043423,11758326297196385636,17694888256803005151,7821581]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_40 : List (List Nat) := [[w169,w3,w2,w5,w0,w1,w4,w15],[w3,w2,w5,w0,w1,w4,w15,w120],[w170,w3,w2,w5,w0,w1,w4,w15],[w85,w3,w2,w5,w0,w1,w4,w15],[w85,w3,w2,w5,w0,w1,w4],[w3,w2,w5,w0,w30,w1,w4,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_40 : LevelN true stop_T 7 stop_d_7_40 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 50 [3312891472717626873,2966522151508323267,11064166973669446623,9761663613595291649,16770634115504996624,1672623304031729]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_41 : List (List Nat) := [[w3,w2,w5,w0,w1,w32,w4,w15],[w3,w2,w5,w0,w1,w4,w15,w19],[w3,w2,w5,w0,w1,w4,w15,w90],[w174,w3,w2,w5,w0,w1,w4,w15],[w174,w3,w2,w5,w0,w1,w4],[w3,w2,w5,w0,w1,w18,w4,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_41 : LevelN true stop_T 7 stop_d_7_41 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 55 [4463473104587334623,1090502204821943330,2958653783976196921,8612665221904863897,4607427872912838984,2584876124680026383,84]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_42 : List (List Nat) := [[w3,w2,w5,w0,w1,w4,w15,w24],[w3,w2,w5,w0,w1,w4,w15,w403],[w404,w3,w2,w5,w0,w1,w4,w15],[w3,w2,w5,w0,w1,w4,w15,w25],[w3,w2,w5,w0,w1,w4,w15,w405],[w406,w3,w2,w5,w0,w1,w4,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_42 : LevelN true stop_T 7 stop_d_7_42 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 32 [2584891713102429681,17433703976640311541,17736265504562635325,160492328253329]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_43 : List (List Nat) := [[w3,w80,w2,w5,w0,w1,w4],[w3,w2,w5,w407,w0,w1,w4],[w10,w3,w2,w5,w0,w30,w1,w4],[w10,w3,w2,w5,w0,w1,w32,w4],[w10,w3,w2,w5,w0,w1,w18,w4],[w154,w3,w2,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_43 : LevelN true stop_T 7 stop_d_7_43 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 114 [11295555166089165056,4869537683141628639,3110597566383285590,991128214919783088,7283518547461232158,609238153621794896,9756300022716292871,16073561335572328528,1851610503525628451,4463216181872313956,1006399345273670082,105]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_44 : List (List Nat) := [[w111,w3,w2,w5,w0,w1,w4],[w83,w3,w2,w5,w0,w1,w4],[w3,w2,w5,w0,w30,w1,w4,w25],[w36,w3,w2,w5,w0,w30,w1,w4],[w155,w3,w2,w5,w0,w1,w4],[w112,w3,w2,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_44 : LevelN true stop_T 7 stop_d_7_44 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 155 [1588751490159552914,16128021318841406529,70586009125850899,6539759926167154163,4467047321394817733,6374711425866547697,10893643736362921461,17677535357697495263,7302409928483231299,1386529753757773904,17331056866105000985,18046732359978001213,9300231709969778957,4463089501829732523,13256047599957565235,16650075790464192762,736446123505]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_45 : List (List Nat) := [[w3,w2,w5,w0,w1,w32,w4,w24],[w35,w3,w2,w5,w0,w1,w32,w4],[w84,w3,w2,w5,w0,w1,w4],[w408,w3,w2,w5,w0,w1,w4,w19],[w86,w3,w2,w5,w0,w1,w4,w19],[w86,w3,w2,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_45 : LevelN true stop_T 7 stop_d_7_45 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 81 [8598852996958673439,16074078405101815560,6153192803955242547,5971687541411693702,13806903483259366897,16076042600747332409,8612665225382041395,3310799796277625864,397271]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_46 : List (List Nat) := [[w89,w3,w2,w5,w0,w1,w4,w19],[w89,w3,w2,w5,w0,w1,w4],[w3,w2,w5,w0,w1,w18,w4,w19],[w3,w2,w5,w0,w1,w4,w19,w24],[w409,w3,w2,w5,w0,w1,w4,w19],[w3,w2,w5,w0,w1,w4,w19,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_46 : LevelN true stop_T 7 stop_d_7_46 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 64 [15867071621262881028,1763025480397074449,16130836628426834244,3737797439718801955,4852175961924588376,138889091]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_47 : List (List Nat) := [[w410,w3,w2,w5,w0,w1,w4,w19],[w3,w70,w2,w5,w0,w1,w4],[w3,w2,w65,w5,w0,w1,w4],[w37,w3,w2,w5,w0,w1,w18,w4],[w118,w3,w2,w5,w0,w1,w4],[w171,w3,w2,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_47 : LevelN true stop_T 7 stop_d_7_47 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 158 [15122968386177336184,10609910144488890256,20397617165121857,2966639866260434420,16086066782685876233,17365947788440096787,8675434889240355645,17316489435105268871,3737729655243060029,605319120288956828,11470095909218235359,1455583325629842399,4467064913292300680,15560182430879928386,8476405613410475742,16103395481867698399,2032]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_48 : List (List Nat) := [[w411,w3,w2,w5,w0,w1,w4],[w119,w3,w2,w5,w0,w1,w4],[w87,w3,w2,w5,w0,w1,w4],[w58,w3,w2,w5,w0,w1,w4],[w412,w3,w2,w5,w0,w1,w4],[w3,w2,w5,w0,w1,w4,w24,w25],[w3,w66,w2,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_48 : LevelN true stop_T 7 stop_d_7_48 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 219 [9535549721464088978,17510844440217281608,17550261630817662368,13897955867316671904,2950103482832457308,4702389067363324569,3311650298367861811,16074850606451515327,7569993953181798979,3312694776429578104,6049882678167265093,3770965971443209205,5482676830832951619,14840169025672364127,2584977185609962692,5851094966253200581,4167068016653369413,1233416558573083091,17999191166412027990,16109657351442224551,9761663613500920899,40600566147014662]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_49 : List (List Nat) := [[w3,w2,w413,w5,w0,w1,w4],[w3,w2,w5,w414,w0,w1,w4],[w88,w3,w2,w5,w0,w1,w4],[w59,w3,w2,w5,w0,w1,w4],[w415,w3,w2,w5,w0,w1,w4],[w3,w67,w2,w5,w0,w1,w4],[w3,w2,w416,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_49 : LevelN true stop_T 7 stop_d_7_49 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 227 [3747089163380363922,27327843831992643,6070273066090599058,5082162943668278528,3754141981596909668,9802243882738865737,1170361214473136016,11489420914026218463,1609302613259622690,16094765512596656384,13897842763929351330,17377581562668644222,4612923340373587005,3995728253815703684,2159959777046233261,10671353944543885117,16104881645410408003,14771967936494957571,8171031945568876493,8460311]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_50 : List (List Nat) := [[w3,w2,w5,w417,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_50 : LevelN true stop_T 7 stop_d_7_50 := levelStep_fast (nl := 559) (nx := stop_x_6) (decHints stop_P 30 [10681959084786422418,5208259472660657920,132]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7 : List (List Nat) := (((((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5))) ++ ((stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8)) ++ (stop_d_7_9 ++ (stop_d_7_10 ++ stop_d_7_11)))) ++ (((stop_d_7_12 ++ (stop_d_7_13 ++ stop_d_7_14)) ++ (stop_d_7_15 ++ (stop_d_7_16 ++ stop_d_7_17))) ++ ((stop_d_7_18 ++ (stop_d_7_19 ++ stop_d_7_20)) ++ ((stop_d_7_21 ++ stop_d_7_22) ++ (stop_d_7_23 ++ stop_d_7_24))))) ++ ((((stop_d_7_25 ++ (stop_d_7_26 ++ stop_d_7_27)) ++ (stop_d_7_28 ++ (stop_d_7_29 ++ stop_d_7_30))) ++ ((stop_d_7_31 ++ (stop_d_7_32 ++ stop_d_7_33)) ++ ((stop_d_7_34 ++ stop_d_7_35) ++ (stop_d_7_36 ++ stop_d_7_37)))) ++ (((stop_d_7_38 ++ (stop_d_7_39 ++ stop_d_7_40)) ++ (stop_d_7_41 ++ (stop_d_7_42 ++ stop_d_7_43))) ++ ((stop_d_7_44 ++ (stop_d_7_45 ++ stop_d_7_46)) ++ ((stop_d_7_47 ++ stop_d_7_48) ++ (stop_d_7_49 ++ stop_d_7_50))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 stop_l_7_5))) (LevelN_append (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8)) (LevelN_append stop_l_7_9 (LevelN_append stop_l_7_10 stop_l_7_11)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_12 (LevelN_append stop_l_7_13 stop_l_7_14)) (LevelN_append stop_l_7_15 (LevelN_append stop_l_7_16 stop_l_7_17))) (LevelN_append (LevelN_append stop_l_7_18 (LevelN_append stop_l_7_19 stop_l_7_20)) (LevelN_append (LevelN_append stop_l_7_21 stop_l_7_22) (LevelN_append stop_l_7_23 stop_l_7_24))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_25 (LevelN_append stop_l_7_26 stop_l_7_27)) (LevelN_append stop_l_7_28 (LevelN_append stop_l_7_29 stop_l_7_30))) (LevelN_append (LevelN_append stop_l_7_31 (LevelN_append stop_l_7_32 stop_l_7_33)) (LevelN_append (LevelN_append stop_l_7_34 stop_l_7_35) (LevelN_append stop_l_7_36 stop_l_7_37)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_38 (LevelN_append stop_l_7_39 stop_l_7_40)) (LevelN_append stop_l_7_41 (LevelN_append stop_l_7_42 stop_l_7_43))) (LevelN_append (LevelN_append stop_l_7_44 (LevelN_append stop_l_7_45 stop_l_7_46)) (LevelN_append (LevelN_append stop_l_7_47 stop_l_7_48) (LevelN_append stop_l_7_49 stop_l_7_50))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 316 = stop_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_0 : List (List Nat) := [[w3,w2,w31,w5,w0,w1,w4],[w21,w3,w2,w5,w0,w1,w4],[w3,w2,w5,w26,w0,w1,w4],[w29,w3,w2,w5,w0,w1,w4],[w3,w2,w5,w0,w13,w1,w4],[w16,w3,w2,w5,w0,w1,w4],[w3,w2,w5,w0,w1,w14,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 316) (nx := stop_x_7) (decHints stop_P 610 [2965947086255759841,2385063863104645417,2159264452425289697,17696352627649011681,9509237333272363549,4585786058093099159,17379187536253350043,4559612663595614022,1366894245545199358,17388137509628870543,1305504375207251960,16308205231479910978,8007965839996387936,1301002970458121465,71513209164259854,18316079203585818159,10736070569691590582,10338572112647552559,18198983407265713660,17640845639985192918,2964182338983072436,5325210537219926313,1834083383750461940,18361017265553275295,9217753527246384162,7075047547084275392,16103043364795686745,430384318406817601,15704666569684173279,17451193410022666799,16435306981519040489,7080293093160722720,180392966536356434,4759814295110436850,12895002973951222286,18437050766951698660,18264348124801662311,18270971736371381343,1944867891460414733,4249657380318073055,2514734716118274706,17466640685841140473,4681992843856300405,5840695174649768111,17998389193955985839,6075609156196211863,4683654831174276110,16087134266743387935,9823844359591062625,13767029451160252901,13795087929438236753,1216560266726215266,2748955962619327042,1018868085547738920,5472472669975109152,9181704741847823074,16104061273496418266,17860008922970577265,3450031504756958919,3345752177485275379,3674795677724333669,5402394484768579727,10345382430416391154,13562865566918807329,3529631954104808719,2159213131057760136,17658337043990690936,5120178845373501365,1114910354308546791,6298115916002012149,1133766980285192039,17358851116343282675,465181]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_1 : List (List Nat) := [[w17,w3,w2,w5,w0,w1,w4],[w38,w3,w2,w5,w0,w1,w4],[w3,w2,w5,w0,w1,w4,w9],[w11,w3,w2,w5,w0,w1,w4],[w39,w3,w2,w5,w0,w1,w4],[w3,w2,w5,w6,w0,w1,w4],[w3,w2,w6,w0,w1,w4],[w12,w3,w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 316) (nx := stop_x_7) (decHints stop_P 639 [2381879262834663656,1019262826967842596,63693737699738246,1045414010219591650,9871819520768655138,17932594353020084109,18329524765289736384,2201150819084132097,8207824546346627103,9353907154968363256,1881924171357808760,4674782721283723488,9286546128321400928,3238319992145322208,2157458210002359247,971121590015036778,9952386793905774815,1124244021123283727,11664297685467139579,8039591685625211130,10772377553967009574,2418312696775991186,16080997481120308927,11664195679615318945,17491153209062716093,12817010361490995741,17409824967859810992,4259834337653889821,3426196008622428044,6887283699460726532,15057699452269491344,12816967667935654367,2159077546353807609,10971595812660774315,2368908968071133335,16079012914399403809,2742170068859104945,3396449632858810152,3325731501788573223,18424261405974602383,2157751651042003997,18122766048055786284,6637725385909125599,17426695378240131323,15619010178607578141,1294802056061128449,13555254370868403696,13969885710766702879,1012678654817275404,7358335067008009732,613018397738205312,10561665234359194126,16072535599099338898,17920616624595448273,10073699923859815709,18288943198017290911,6987002629246500704,4574845735641416351,9939695195473848821,8355066615561499380,12613365525638143779,2016480544560999414,2157437388154860239,2160286640906756365,1030429170708046269,4733534846707622923,13822073983921676046,4042934289533195104,16081824271300435447,17717687827273024481,16108845867634486813,1948842707383237089,2003571804007948043,17429473845277745631,16077602115423305245,17415624815727915761,18204076621654691640,18077801924033190941,6853903527594114845,1981335307523398411,18082479853364900319,855435426450620189,18383113899961414111,1950109154714771211,13970621522182557647,10324777825868942074,3178975783671364281,14052039719828771295,207073499531627194,505212035364944565]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_2 : List (List Nat) := [[w3,w2,w5,w0,w27,w1,w4],[w3,w2,w5,w0,w1,w28,w4],[w3,w2,w5,w0,w1,w4,w15],[w10,w3,w2,w5,w0,w1,w4],[w3,w2,w5,w0,w30,w1,w4],[w3,w2,w5,w0,w1,w32,w4],[w3,w2,w5,w0,w1,w4,w19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 316) (nx := stop_x_7) (decHints stop_P 568 [7178498110064816609,206974329346385494,2158138834620986360,15122872173257154410,4980530256589266451,3311165592642601189,12695070789724250016,7290871369467556767,5789473040107628118,206941215327969038,17626840585092412414,16123722429208362921,16656297722126662001,2159372525517010720,1264915340756901882,17626826355626679832,1359933217921165441,1359886920831683058,2258387363246317188,16240312274975272440,1359821488582588544,17833981815692333175,2301615935015817104,801060818506478329,1359849674005397983,18091768024898978297,10443866228373176621,16109656309426361055,18379998259529711122,16275729974740185232,17447753175560130805,16071411864980086768,5921660599756977186,2512733036332118261,17834868019964187127,17356888458285414545,16069970474722959917,436291737297488674,18397147638614853384,503417802312371269,1288149333199550159,928092396226469646,13866526912064307425,8006844677075643900,17717280714000575984,7358389277140205312,17450873652762709605,16087979997351244863,4962116657412438177,1031695838168797663,17371191907844284241,71233918110809856,7558276327490200287,6273048435458729262,4895502073884201048,1221375858446578399,18023157498545372479,2814335838055915514,17987903866321445095,4930630116987325213,11542146466987233759,8146573510007976207,1224436897962865375,9359751372474229471,18023220335119664926,9287674972851888941,8661230286495869048,3395236696108039616,18401517851181981173,16094490614094860152,2523690524483717313,15122881610094621407,5980159093424000590,3310416196365639644,1395585864544869617,4903264214983652063,1107695285085098736,3834343324890641119,17722019534308912630,5126272819956086256,14]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_3 : List (List Nat) := [[w37,w3,w2,w5,w0,w1,w4],[w3,w2,w5,w0,w1,w18,w4],[w3,w2,w5,w0,w1,w4,w24],[w35,w3,w2,w5,w0,w1,w4],[w3,w2,w5,w0,w1,w4,w25],[w36,w3,w2,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 316) (nx := stop_x_7) (decHints stop_P 510 [17298362316050264288,361981235559416877,4399533111072261646,1653353490797166399,13798168821292098015,15122880969504132346,1653907393068469839,4746931393925406525,8022087351227269262,15537281270473063665,6226806511543230718,5912753868235112678,17920350314024026847,12546464339816586269,7134510642272072159,4818659248245434398,7936151703222353623,4818662546830649374,4818747139945373944,9817395728730312293,401996779400531591,17401800438263598924,13807770334128413962,12816973994674167291,16091940165251767801,14984003442877712962,5480429286394296788,3310320608407261919,4818659248245328962,11340958837623903851,4974752672990752991,7954877309590520037,716318443148674656,16072785109945738629,1099686454454259266,7209700409395642638,18145256339871400032,1945167057378963220,14973338398077379103,14852304024975117809,7278625284835771103,13766936532799700254,2266205555424911840,1035914096584625650,18074575120792666592,7052597494086283047,17331855285133768703,17807487081509937036,1165867025115649325,16153837669248380252,16069099074929876828,3312134635664033570,15856605643744980261,8119167890752440200,16751283205964041844,8534563246508793600,65311541494642293,16069127204659977998,455671720608400722,2197904012928746510,1581642862501908429,10316620575265649583,16126578834236247536,8083384224125353697,16788308890654793677,17518777347939966465,2162264511693257741,15204584]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 28 = stop_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_9 : List (List Nat) := [[w3,w2,w5,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 28) (nx := stop_x_8) (decHints stop_P 62 [1287875510649448177,17897342164877047374,18104369330308857731,17434546993238372803,17371775199110848898,17619356026393654308,9580993094185448598,163795942549238]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 1 = stop_d_9.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := lowSearch stop_B stop_l_9 (by decide +kernel)

def T_raw : Nat := 14974415765461489493
def wit : Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [6,3]⟩, ⟨.or, [7,4]⟩, ⟨.or, [0,5]⟩, ⟨.or, [1,2]⟩, ⟨.and, [1,5]⟩, ⟨.and, [3,4]⟩, ⟨.or, [12,9]⟩, ⟨.and, [10,13]⟩, ⟨.not, [14]⟩, ⟨.and, [8,15]⟩, ⟨.or, [11,16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 12) (p0 := 0) (p1 := 1) (p2 := 9) (p3 := 11) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128019__k12

theorem PEqualNP.Outside.V_meta_128019__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974415765461489493 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974415765461489493 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128019__k12.upper, PEqualNP.Outside.V_meta_128019__k12.lower⟩
