import PEqualNP.Defs
/- SPDX-License-Identifier: Apache-2.0
   Checker and bridge adapted from open-goat/pequalnp-proofs pull request #141322
   (V_meta_126997__k12.lean) by MiguelTorresPerez. Namespace and row payload changed. -/
namespace PEqualNP.Outside.V_meta_127728__k13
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
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17361641481138401520
def w3 : Nat := 12297829382473034410
def w4 : Nat := 18446462603027742720
def w5 : Nat := 18422818335611355050
def w6 : Nat := 47851476196393130
def w7 : Nat := 3674993371882992384
def w8 : Nat := 18432388630850633676
def w9 : Nat := 1085086035472220160
def w10 : Nat := 57421771435671756
def w11 : Nat := 18229723555195321596
def w12 : Nat := 17361376567555522560
def w13 : Nat := 3472328296227680304
def w14 : Nat := 9847833801217706154
def w15 : Nat := 187647121205930
def w16 : Nat := 18446744069414584320
def w17 : Nat := 17339123139398922400
def w18 : Nat := 12297641735351828480
def w19 : Nat := 71776119077928960
def w20 : Nat := 17348130476094714048
def w21 : Nat := 2459565876494606882
def w22 : Nat := 17216961135462248174
def w23 : Nat := 14699973487531969536
def w24 : Nat := 868082074056920076
def w25 : Nat := 1084258154755919628
def w26 : Nat := 14766965554206919918
def w27 : Nat := 14771525306237779968
def w28 : Nat := 13889313184910721216
def w29 : Nat := 3684563667122271010
def w30 : Nat := 13522827173100698538
def w31 : Nat := 9838263505978427528
def w32 : Nat := 11574427654092267680
def w33 : Nat := 67555025218437360
def w34 : Nat := 18216212550151634124
def w35 : Nat := 4919131752989213764
def w36 : Nat := 3746769490960921344
def w37 : Nat := 1083695196212432650
def w38 : Nat := 18442521884633399280
def w39 : Nat := 18374686483949813760
def w40 : Nat := 14719114078010526788
def w41 : Nat := 5787213827046133840
def w42 : Nat := 66992066674950382
def w43 : Nat := 18388477864458649392
def w44 : Nat := 18384537154654240546
def w45 : Nat := 12249977906276641280
def w46 : Nat := 1080880403494997760
def w47 : Nat := 723401728380766730
def w48 : Nat := 18446518678120772352
def w49 : Nat := 18420003542893920160
def w50 : Nat := 17294086455919964160
def w51 : Nat := 70932776479359228
def w52 : Nat := 18226291996584102912
def w53 : Nat := 48038393173158570
def w54 : Nat := 17361652519204354810
def w55 : Nat := 17361464872083148880
def w56 : Nat := 18420566501437407138
def w57 : Nat := 3688504376926679856
def w58 : Nat := 18429010879589711808
def w59 : Nat := 18413248040372076424
def w60 : Nat := 14738254668489084040
def w61 : Nat := 18398611856975790080
def w62 : Nat := 18446742978492890880
def w63 : Nat := 3689292520605548544
def w64 : Nat := 18446744072277895850
def w65 : Nat := 12731870419501494448
def w66 : Nat := 18397485201154441040
def w67 : Nat := 17555862178641408930
def w68 : Nat := 11719107999768421026
def w69 : Nat := 6124988953138320640
def w70 : Nat := 18085043209519168250
def w71 : Nat := 12727378888731179946
def w72 : Nat := 18374779942438196480
def w73 : Nat := 5497853135693827148
def w74 : Nat := 14754017507706719424
def w75 : Nat := 3732415143318664140
def w76 : Nat := 922126094231669964
def w77 : Nat := 18377781652132396810
def w78 : Nat := 18378344610675883788
def w79 : Nat := 14770906264011328764
def w80 : Nat := 18374967589559402410
def w81 : Nat := 18446687779573189836
def w82 : Nat := 2863311530
def w83 : Nat := 14178673876263027908
def w84 : Nat := 913681716079365294
def w85 : Nat := 17072280789786094828
def w86 : Nat := 15914838024376868060
def w87 : Nat := 17316604797659443280
def w88 : Nat := 8598779065535889408
def w89 : Nat := 9838301035402668714
def w90 : Nat := 3689348595698578176
def w91 : Nat := 14771750482783227084
def w92 : Nat := 280375465148160
def w93 : Nat := 66429108131463404
def w94 : Nat := 18394107449893519172
def w95 : Nat := 10127624197330734220
def w96 : Nat := 886096747448503372
def w97 : Nat := 18227471721021373684
def w98 : Nat := 18226345803934399728
def w99 : Nat := 17651002172490708212
def w100 : Nat := 14902075604643794638
def w101 : Nat := 14703351238792891404
def w102 : Nat := 12288259087233755784
def w103 : Nat := 18441958926089912302
def w104 : Nat := 9570295239278626
def w105 : Nat := 6144129543616877892
def w106 : Nat := 18446612866753595562
def w107 : Nat := 12297791853048793224
def w108 : Nat := 12249978636421081770
def w109 : Nat := 9847683537491853312
def w110 : Nat := 12297828652328593920
def w111 : Nat := 12297642465496268970
def w112 : Nat := 18446744073451663520
def w113 : Nat := 1102272828147502924
def w114 : Nat := 18430136796676685764
def w115 : Nat := 13901135314323947754
def w116 : Nat := 18182435037542415444
def w117 : Nat := 14954993707731570570
def w118 : Nat := 4340410370284600380
def w119 : Nat := 17339686097942409378
def w120 : Nat := 18225219886847425772
def w121 : Nat := 14974134298210127822
def w122 : Nat := 3508357643010846896
def w123 : Nat := 18172301783759649840
def w124 : Nat := 18162168529976884236
def w125 : Nat := 12659248767391674286
def w126 : Nat := 11574990612635754658
def w127 : Nat := 3526372316402430192
def w128 : Nat := 14973571339666640844
def w129 : Nat := 14468034567615334600
def w130 : Nat := 3617008641903833650
def w131 : Nat := 17207390840222969548
def w132 : Nat := 17364456273855836410
def w133 : Nat := 15982393049595305420
def w134 : Nat := 17197820544983690922
def w135 : Nat := 2497847057451721386
def w136 : Nat := 12587190073825341102
def w137 : Nat := 12727366751153598624
def w138 : Nat := 13522676909374845696
def w139 : Nat := 3674993517911880482
def w140 : Nat := 3675143635608845226
def w141 : Nat := 15986934255957377024
def w142 : Nat := 6196671613727866880
def w143 : Nat := 18422817605466914560
def w144 : Nat := 6125175870115086080
def w145 : Nat := 14757432788391882478
def w146 : Nat := 150263725852842
def w147 : Nat := 18422818331574275850
def w148 : Nat := 4289396650
def w149 : Nat := 7378697629483820646
def w150 : Nat := 17637491167447020740
def w151 : Nat := 18389040823002136370
def w152 : Nat := 17349256393181688004
def w153 : Nat := 904111420840086668
def w154 : Nat := 70369817935872250
def w155 : Nat := 4957412933946328268
def w156 : Nat := 4551519824092217130
def w157 : Nat := 18206079296368868520
def w158 : Nat := 13890439101997695172
def w159 : Nat := 3511172435728281786
def w160 : Nat := 9857404096456984780
def w161 : Nat := 17564306556793713600
def w162 : Nat := 18445899635894321148
def w163 : Nat := 13511005043687472
def w164 : Nat := 17940362863843014904
def w165 : Nat := 14916149568230969088
def w166 : Nat := 206338818882474
def w167 : Nat := 3526371285610278912
def w168 : Nat := 220398205350642432
def w169 : Nat := 10353644334484523178
def w170 : Nat := 18446727516610621680
def w171 : Nat := 1085366410937368320
def w172 : Nat := 18446463333172183210
def w173 : Nat := 12249790989299875840
def w174 : Nat := 47850746051952640
def w175 : Nat := 12297679118747181568
def w176 : Nat := 2450145844981181098
def w177 : Nat := 18446744072109465760
def w178 : Nat := 18374966859426103210
def w179 : Nat := 12297829383820475130
def w180 : Nat := 4042322160
def w181 : Nat := 28710885717835878
def w182 : Nat := 18403677745132797798
def w183 : Nat := 5714029216392826700
def w184 : Nat := 12944105790396085154
def w185 : Nat := 10137194492570012846
def w186 : Nat := 1092702532908224298
def w187 : Nat := 3720593013905437602
def w188 : Nat := 14748950880815336622
def w189 : Nat := 18351885559131995822
def w190 : Nat := 189717029155111586
def w191 : Nat := 3512861311358742720
def w192 : Nat := 219553831959921420
def w193 : Nat := 6153699838856156518
def w194 : Nat := 1093828449995198254
def w195 : Nat := 17357700771333992674
def w196 : Nat := 1097769159799607100
def w197 : Nat := 17330115802703130752
def w198 : Nat := 1083132237668945672
def w199 : Nat := 8391460049216894068
def w200 : Nat := 13310591802206107832
def w201 : Nat := 8594125124872206148
def w202 : Nat := 13513256877861419912
def w203 : Nat := 17908837185407744136
def w204 : Nat := 8606510212828919664
def w205 : Nat := 9869789184413698296
def w206 : Nat := 10342674360942759816
def w207 : Nat := 3327647950551526958
def w208 : Nat := 16348879061405328098
def w209 : Nat := 2516987647930278638
def w210 : Nat := 17159539364026576418
def w211 : Nat := 1075813776603614958
def w212 : Nat := 17213020425657839328
def w213 : Nat := 17153909778591706638
def w214 : Nat := 16208139425533583598
def w215 : Nat := 17447774138291909154
def w216 : Nat := 15983518966682279376
def w217 : Nat := 2518113565017252594
def w218 : Nat := 3396328892856938274
def w219 : Nat := 17601461820663854148
def w220 : Nat := 13524516048731159472
def w221 : Nat := 4968672104816067828
def w222 : Nat := 5711777382218878788
def w223 : Nat := 18441395967546425324
def w224 : Nat := 18396359284067467084
def w225 : Nat := 3684000708578784032
def w226 : Nat := 17050888365133589664
def w227 : Nat := 6866968313454157644
def w228 : Nat := 11595820078744772844
def w229 : Nat := 12943542831852598176
def w230 : Nat := 18431262713763659720
def w231 : Nat := 14073963587174450
def w232 : Nat := 3673304496252531450
def w233 : Nat := 18070969245931993800
def w234 : Nat := 18028747355170470450
def w235 : Nat := 14482108531202509050
def w236 : Nat := 14771469222554815742
def w237 : Nat := 18432951589394120654
def w238 : Nat := 57984729979158734
def w239 : Nat := 3675556330426479362
def w240 : Nat := 14846905667382070794
def w241 : Nat := 17709549861013353924
def w242 : Nat := 778571665642490574
def w243 : Nat := 4254277713131092746
def w244 : Nat := 18436892299198529500
def w245 : Nat := 61925439783567580
def w246 : Nat := 18414373957459050380
def w247 : Nat := 3679497040230888208
def w248 : Nat := 15875430926332779600
def w249 : Nat := 12649678472152395660
def w250 : Nat := 5826620925090222300
def w251 : Nat := 8309268101867795280
def w252 : Nat := 16915778314696714944
def w253 : Nat := 6123863036051346684
def w254 : Nat := 12541590431802895884
def w255 : Nat := 13416428008381659696
def w256 : Nat := 13891565019084669128
def w257 : Nat := 3472891254771167282
def w258 : Nat := 18220716218499529948
def w259 : Nat := 15402545749803718080
def w260 : Nat := 12176793295623334140
def w261 : Nat := 6704836252929907980
def w262 : Nat := 8444378152304670000
def w263 : Nat := 4543075445939912460
def w264 : Nat := 14970193588405718976
def w265 : Nat := 3529750067663352060
def w266 : Nat := 48977393283367086
def w267 : Nat := 18423944252698329006
def w268 : Nat := 45599642022445218
def w269 : Nat := 17357137812790505696
def w270 : Nat := 1084821113299406606
def w271 : Nat := 17362204439681888498
def w272 : Nat := 17352634144442609872
def w273 : Nat := 12144141700101089416
def w274 : Nat := 18369900232523579118
def w275 : Nat := 153687682371944994
def w276 : Nat := 6072070850050544708
def w277 : Nat := 12605204747216924398
def w278 : Nat := 11683078652985254434
def w279 : Nat := 12316969972951591662
def w280 : Nat := 12259548201515919906
def w281 : Nat := 17365019232399323388
def w282 : Nat := 17307597460963651632
def w283 : Nat := 18062524867779689130
def w284 : Nat := 768438411859724970
def w285 : Nat := 12658122850304700330
def w286 : Nat := 11577242446809702570
def w287 : Nat := 13892690936171643084
def w288 : Nat := 13474975696904305408
def w289 : Nat := 3038287259199220266
def w290 : Nat := 14745010213960600746
def w291 : Nat := 13303836342633937066
def w292 : Nat := 12371106704290414592
def w293 : Nat := 220433020355551914
def w294 : Nat := 18420003585843593130
def w295 : Nat := 795460421947099914
def w296 : Nat := 13522620834281816064
def w297 : Nat := 1085094874514917386
def w298 : Nat := 9268558299012303018
def w299 : Nat := 6173026616167038720
def w300 : Nat := 18226309932367535184
def w301 : Nat := 12150861331056068608
def w302 : Nat := 18373260048001068714
def w303 : Nat := 146968051416965802
def w304 : Nat := 6075430665528034304
def w305 : Nat := 18446650250148948650
def w306 : Nat := 6148820867675914240
def w307 : Nat := 13902824189954408688
def w308 : Nat := 217073282187473664
def w309 : Nat := 15987177248027172096
def w310 : Nat := 2521771846362145314
def w311 : Nat := 18398836449405684804
def w312 : Nat := 3727573847591551146
def w313 : Nat := 18384537008625352448
def w314 : Nat := 15925008661554986752
def w315 : Nat := 3684563521093382912
def w316 : Nat := 14766965408178031820
def w317 : Nat := 17361429344113668096
def w318 : Nat := 1085089334007104256
def w319 : Nat := 17361656943020670720
def w320 : Nat := 72056494543077120
def w321 : Nat := 18446500132451983906
def w322 : Nat := 18446649520004508160
def w323 : Nat := 17216923606038006988
def w324 : Nat := 2459528347070365696
def w325 : Nat := 13455272147882261178
def w326 : Nat := 8102099357864587376
def w327 : Nat := 8574984534393648896
def w328 : Nat := 16204198715729174752
def w329 : Nat := 1012762419733073422
def w330 : Nat := 17149969068787297792
def w331 : Nat := 6845575888801652480
def w332 : Nat := 18014673391583296000
def w333 : Nat := 17510262536618963712
def w334 : Nat := 8608480567607980064
def w335 : Nat := 281105861902250
def w336 : Nat := 1107620934221171210
def w337 : Nat := 14757395258761330816
def w338 : Nat := 1107604033614315520
def w339 : Nat := 18446462602769858560
def w340 : Nat := 18422537225964748800
def w341 : Nat := 23925377062993920
def w342 : Nat := 12297829379778152970

def s0_T : Nat := 16782920098433788136
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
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
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[3,5,6],[1,2,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [8,32,64]
def s0_QM : List Nat := [2,4,16]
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
def s0_d_3 : List (List Nat) := [[w3,w1,w2]]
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
def s1_d_2 : List (List Nat) := [[w3,w1]]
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

def s2_T : Nat := 1880844493789993498
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s2_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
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
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,16]
def s2_QM : List Nat := [1,4,32,64,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 31 2 5 32 33 1023 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_d_3 : List (List Nat) := [[w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [480]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 1 = s2_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 4485090715960753726
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s3_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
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
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,4,5],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,16,32]
def s3_QM : List Nat := [1,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 3 5 2 4 341 1023 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_d_3 : List (List Nat) := [[w3,w1,w2]]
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
def s4_d_3 : List (List Nat) := [[w3,w1,w2]]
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

def s5_T : Nat := 7957419012188434030
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (17361641481138401520,3,[0,1],false) := mkSlice (w := 4) s5_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_Z : List SliceD := [(17361641481138401520,3,[0,1],false)]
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
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32,64]
def s5_QM : List Nat := [1,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 3 5 2 4 341 1023 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_d_3 : List (List Nat) := [[w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [480]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 1 = s5_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 3327647950551526958
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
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
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,32]
def s6_QM : List Nat := [1,16,64,128]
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
def s6_d_2 : List (List Nat) := [[w3,w1,w2]]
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

def s7_T : Nat := 247138800590783342
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (12297829382473034410,4,[1,2,3],true) := mkSlice (w := 1) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SliceProp true s7_R s7_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_Z : List SliceD := [(12297829382473034410,4,[1,2,3],true),(6148914691236517205,4,[1,2,3],false),(1085102592571150095,4,[0,1,3],false),(17361641481138401520,4,[0,1,3],false),(71777214294589695,4,[0,1,2],false),(3689348814741910323,3,[0,3,2],false)]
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
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(0,1,2)]),(1,[(3,1,2)]),(1,[(0,1,2),(1,0,3)]),(1,[(3,0,1)]),(1,[(1,0,1)]),(2,[]),(2,[(1,0,1)]),(2,[(1,0,2)]),(2,[(2,0,2)]),(2,[(2,0,1)]),(2,[(2,0,2),(1,1,3)]),(2,[(2,0,1),(1,2,3)]),(3,[]),(3,[(1,0,2)]),(3,[(2,0,2)]),(3,[(1,1,2)]),(3,[(1,0,2),(1,1,2)]),(3,[(2,1,2)]),(3,[(2,0,2),(2,1,2)]),(4,[]),(4,[(2,1,2)]),(4,[(0,1,2)]),(4,[(0,0,2)]),(4,[(2,0,2)]),(4,[(2,1,2),(2,0,3)]),(4,[(2,0,2),(2,1,3)]),(5,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,5,6,8,9],[0,4,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,32,64,256,512]
def s7_QM : List Nat := [1,16,128,1024,2048,4096,8192,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 29 29 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_P : List (List Nat) := [[0,1,7,21,14,28,9,15,10,16,17,22,23,2,5,24],[4,25,3,6,11,19,30,8,13,18,29,31,32,55,80,126],[33,36,41,44,52,60,61,62,63,74,107,108,35,37,39,42],[43,46,47,48,51,59,78,87,127,131,26,38,40,45,53,54],[57,64,65,66,69,79,92,97,105,109,132,142,160,180,199,200],[203,204,207,208,209,210,34,49,50,56,58,70,71,72,81,88],[89,90,96,104,106,111,116,117,118,120,123,124,128,129,133,221],[222,249,12,67,68,73,75,76,77,82,86,91,93,94,95,98],[99,101,102,103,110,112,114,115,119,122,125,130,145,175,201,202],[206,337,368,20,83,84,85,100,121,134,140,141,154,156,158,159],[161,162,163,165,170,171,172,173,174,179,181,182,184,189,190,191],[197,198,205,213,218,223,224,229,231,232,233,238,241,242,243,247],[252,264,275,297,430,432,433,113,136,137,139,143,144,148,149,151],[152,153,157,168,169,176,178,185,186,187,188,192,193,194,196,211],[216,217,219,220,225,226,227,230,234,235,236,237,239,240,244,245],[248,250,251,253,254,255,256,261,286,321,323,324,325,330,331,332],[336,342,358,364,369,370,374,391,394,395,396]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_2 : List (List Nat) := [[w40,w20,w5],[w113,w29,w0],[w93,w29,w17],[w1,w34,w56],[w34,w56]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [91]) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_x_2 := toC16 s7_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_2 : 5 = s7_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_3_0 : List (List Nat) := [[w42,w1,w2,w59],[w181,w1,w2,w0],[w1,w2,w0,w182],[w149,w2,w11,w0],[w42,w7,w31,w2],[w42,w1,w2,w49],[w42,w46,w32,w1],[w42,w25,w3,w1],[w42,w57,w3,w2],[w65,w1,w0,w44],[w1,w2,w44,w94],[w1,w2,w44,w66],[w1,w17,w0,w44],[w3,w1,w20,w44],[w3,w2,w34,w44],[w3,w1,w150,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3_0 : LevelN true s7_T 3 s7_d_3_0 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 1 [91]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_3_1 : List (List Nat) := [[w65,w1,w26,w0],[w183,w3,w1,w0],[w93,w1,w2,w5],[w184,w1,w2,w0],[w29,w73,w2,w0],[w3,w11,w49,w8],[w6,w1,w2,w151],[w1,w2,w5,w114],[w3,w83,w34,w0],[w3,w150,w34,w0],[w185,w1,w2,w0],[w95,w26,w2,w0],[w60,w26,w2,w0],[w1,w26,w17,w0],[w40,w2,w5,w8],[w6,w1,w20,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3_1 : LevelN true s7_T 3 s7_d_3_1 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 6 [17316213338699]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_3_2 : List (List Nat) := [[w6,w25,w1,w5],[w6,w10,w29,w2],[w6,w10,w37,w1],[w115,w1,w2,w5],[w1,w2,w116,w5],[w6,w1,w117,w2],[w113,w3,w1,w0],[w3,w1,w152,w0],[w1,w11,w5,w58],[w37,w1,w5,w58],[w118,w1,w0,w5],[w10,w33,w11,w5],[w51,w1,w17,w5],[w1,w17,w67,w0],[w13,w1,w67,w0],[w2,w67,w0,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3_2 : LevelN true s7_T 3 s7_d_3_2 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 4 [3945466651]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_3_3 : List (List Nat) := [[w10,w2,w67,w0],[w10,w1,w20,w5],[w29,w17,w0,w8],[w74,w2,w5,w8],[w113,w1,w0,w5],[w1,w152,w0,w5],[w186,w1,w0,w5],[w1,w119,w0,w8],[w1,w119,w0,w5],[w1,w119,w0],[w10,w29,w17,w0],[w96,w29,w2,w0],[w29,w17,w120,w0],[w96,w29,w17,w0],[w187,w1,w2,w0],[w1,w121,w17,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3_3 : LevelN true s7_T 3 s7_d_3_3 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 8 [18280407737159629821,12]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_3_4 : List (List Nat) := [[w93,w1,w17,w5],[w37,w1,w5,w114],[w3,w26,w20,w0],[w3,w40,w20,w0],[w122,w1,w26,w0],[w153,w26,w2,w0],[w6,w26,w2,w43],[w6,w26,w20,w0],[w6,w97,w0,w8],[w6,w10,w97,w0],[w6,w40,w2,w43],[w6,w40,w20,w0],[w6,w118,w1,w0],[w84,w2,w0,w8],[w10,w84,w2,w0],[w6,w10,w25,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3_4 : LevelN true s7_T 3 s7_d_3_4 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 11 [6871344436784860203,1945485240]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_3_5 : List (List Nat) := [[w6,w10,w57,w2],[w188,w1,w2,w0],[w3,w2,w123,w8],[w51,w30,w1,w2],[w1,w124,w189,w0],[w190,w1,w124,w0],[w13,w1,w0,w56],[w1,w2,w56,w8],[w7,w1,w2,w56],[w1,w50,w56],[w1,w17,w0,w56],[w68,w1,w34,w0],[w68,w34,w0],[w14,w1,w2,w43],[w75,w3,w1,w20],[w25,w75,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3_5 : LevelN true s7_T 3 s7_d_3_5 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 19 [14821854063485629879,14976071585754049973,374197]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_3_6 : List (List Nat) := [[w191,w75,w3,w1],[w192,w75,w3,w1],[w193,w1,w2,w0],[w194,w3,w1,w0],[w3,w1,w195,w0],[w196,w3,w1,w0],[w125,w1,w20,w0],[w126,w1,w20,w0],[w25,w1,w56,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3_6 : LevelN true s7_T 3 s7_d_3_6 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 4 [3689634779]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_3 : List (List Nat) := ((s7_d_3_0 ++ (s7_d_3_1 ++ s7_d_3_2)) ++ ((s7_d_3_3 ++ s7_d_3_4) ++ (s7_d_3_5 ++ s7_d_3_6)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := (LevelN_append (LevelN_append s7_l_3_0 (LevelN_append s7_l_3_1 s7_l_3_2)) (LevelN_append (LevelN_append s7_l_3_3 s7_l_3_4) (LevelN_append s7_l_3_5 s7_l_3_6)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 105 = s7_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_0 : List (List Nat) := [[w1,w22,w2,w0,w59],[w1,w2,w0,w59,w5],[w3,w1,w2,w59,w38],[w46,w3,w1,w2,w59],[w3,w1,w197,w0,w59],[w198,w3,w1,w0,w59],[w149,w1,w2,w0],[w31,w22,w2,w11,w0],[w7,w31,w22,w2,w0],[w42,w31,w1,w2,w0],[w29,w31,w1,w2,w0],[w199,w3,w1,w2,w0],[w3,w200,w1,w2,w0],[w201,w3,w1,w2,w0],[w31,w3,w1,w20,w0],[w25,w31,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_0 : LevelN true s7_T 4 s7_d_4_0 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 32 [3107731643226127109,14203432987041874614,1216074132961476945]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_1 : List (List Nat) := [[w3,w202,w1,w2,w0],[w3,w1,w2,w203,w0],[w31,w3,w2,w34,w0],[w204,w3,w1,w2,w0],[w205,w3,w1,w2,w0],[w206,w3,w1,w2,w0],[w1,w22,w2,w0,w49],[w32,w1,w22,w11,w0],[w42,w32,w1,w2,w0],[w46,w32,w1,w22,w0],[w6,w42,w1,w2,w0],[w207,w3,w1,w2,w0],[w3,w28,w22,w11,w0],[w3,w1,w208,w2,w0],[w209,w3,w1,w2,w0],[w3,w1,w22,w98,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_1 : LevelN true s7_T 4 s7_d_4_1 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 24 [13483588192789726240,1247499090144654604,5]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_2 : List (List Nat) := [[w127,w3,w1,w22,w0],[w3,w23,w22,w2,w8],[w42,w3,w1,w2,w8],[w3,w1,w22,w20,w0],[w25,w3,w1,w22,w0],[w3,w1,w210,w2,w0],[w42,w7,w3,w1,w2],[w42,w3,w1,w2,w38],[w42,w46,w3,w1,w2],[w3,w22,w2,w34,w0],[w76,w3,w22,w2,w0],[w211,w3,w1,w2,w0],[w3,w74,w22,w2,w0],[w57,w3,w22,w2,w0],[w3,w1,w212,w2,w0],[w3,w1,w213,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_2 : LevelN true s7_T 4 s7_d_4_2 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 20 [15000652256146142912,3097226783921]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_3 : List (List Nat) := [[w3,w1,w214,w2,w0],[w35,w1,w2,w0,w44],[w41,w1,w2,w0,w44],[w1,w2,w0,w44,w5],[w3,w1,w2,w44,w8],[w7,w3,w1,w2,w44],[w3,w1,w50,w2,w44],[w33,w3,w1,w2,w44],[w21,w65,w1,w0],[w21,w1,w2,w0,w94],[w21,w35,w2,w11,w0],[w21,w1,w2,w0,w66],[w21,w1,w17,w0],[w21,w3,w1,w98,w0],[w21,w127,w3,w1,w0],[w21,w3,w1,w20,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_3 : LevelN true s7_T 4 s7_d_4_3 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 36 [5555120935758790897,4251661935689511184,4778141465957787,1967399702982568859]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_4 : List (List Nat) := [[w25,w21,w3,w1,w0],[w10,w21,w7,w3,w2],[w3,w1,w2,w215,w0],[w21,w3,w2,w34,w0],[w76,w21,w3,w2,w0],[w3,w1,w216,w2,w0],[w217,w3,w1,w2,w0],[w218,w3,w1,w2,w0],[w6,w1,w99,w0],[w3,w1,w99,w0,w8],[w7,w3,w1,w99,w0],[w6,w65,w1,w0],[w3,w65,w1,w0,w8],[w7,w3,w65,w1,w0],[w6,w1,w2,w0,w94],[w35,w1,w26,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_4 : LevelN true s7_T 4 s7_d_4_4 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 34 [34622913391897120,612493612622218380,148356020267569723]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_5 : List (List Nat) := [[w35,w3,w1,w20,w0],[w25,w35,w3,w1,w0],[w3,w1,w2,w219,w0],[w35,w3,w2,w34,w0],[w3,w220,w1,w2,w0],[w57,w35,w3,w2,w0],[w221,w3,w1,w2,w0],[w222,w3,w1,w2,w0],[w1,w85,w2,w0,w5],[w3,w85,w2,w0,w8],[w10,w3,w85,w2,w0],[w3,w1,w2,w0,w223],[w93,w3,w1,w2,w0],[w3,w1,w2,w0,w224],[w73,w1,w2,w0,w5],[w73,w3,w2,w0,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_5 : LevelN true s7_T 4 s7_d_4_5 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 27 [73186380721083020,13977150423237140861,33]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_6 : List (List Nat) := [[w46,w73,w3,w1,w0],[w1,w2,w0,w49,w5],[w3,w1,w11,w0,w49],[w3,w1,w2,w49,w8],[w7,w3,w1,w2,w49],[w225,w3,w1,w2,w0],[w32,w1,w11,w0,w5],[w29,w32,w1,w2,w0],[w32,w3,w11,w0,w8],[w10,w32,w3,w11,w0],[w3,w1,w226,w2,w0],[w227,w3,w1,w2,w0],[w228,w3,w1,w2,w0],[w3,w229,w1,w2,w0],[w32,w3,w1,w128,w0],[w6,w129,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_6 : LevelN true s7_T 4 s7_d_4_6 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 34 [5463421263955866733,10179454713860321611,18366400022168052,109]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_7 : List (List Nat) := [[w6,w130,w1,w2,w0],[w6,w154,w1,w2,w0],[w3,w1,w2,w0,w230],[w3,w1,w2,w0,w151],[w231,w3,w1,w2,w0],[w232,w3,w1,w2,w0],[w3,w1,w2,w233,w0],[w3,w1,w2,w234,w0],[w3,w235,w1,w2,w0],[w3,w1,w236,w2,w0],[w1,w100,w2,w0,w5],[w3,w23,w100,w2,w0],[w7,w3,w100,w2,w0],[w3,w1,w2,w0,w237],[w238,w3,w1,w2,w0],[w83,w1,w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_7 : LevelN true s7_T 4 s7_d_4_7 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 22 [14632514125441540253,522913325377]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_8 : List (List Nat) := [[w3,w1,w2,w0,w114],[w7,w3,w83,w2,w0],[w3,w83,w1,w50,w0],[w1,w2,w0,w77,w5],[w13,w3,w1,w0,w77],[w3,w23,w1,w2,w77],[w10,w3,w1,w2,w77],[w239,w3,w1,w2,w0],[w47,w13,w1,w0,w5],[w3,w1,w240,w2,w0],[w3,w1,w2,w241,w0],[w242,w3,w1,w2,w0],[w243,w3,w1,w2,w0],[w47,w3,w1,w34,w0],[w47,w3,w34,w0],[w6,w1,w86,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_8 : LevelN true s7_T 4 s7_d_4_8 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 36 [12781269587477011100,11857204983632822,7728447106104627035,5991259]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_9 : List (List Nat) := [[w3,w86,w2,w0,w8],[w10,w3,w86,w2,w0],[w3,w1,w2,w0,w244],[w245,w3,w1,w2,w0],[w3,w1,w2,w0,w246],[w6,w95,w1,w2,w0],[w95,w3,w2,w0,w8],[w6,w1,w2,w0,w66],[w3,w23,w1,w2,w66],[w10,w3,w1,w2,w66],[w247,w3,w1,w2,w0],[w41,w1,w26,w2,w0],[w3,w1,w248,w2,w0],[w3,w249,w1,w2,w0],[w250,w3,w1,w2,w0],[w251,w3,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_9 : LevelN true s7_T 4 s7_d_4_9 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 24 [9255632043524355,5633978348273922]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_10 : List (List Nat) := [[w3,w131,w2,w11,w0],[w24,w3,w131,w2,w0],[w155,w3,w2,w11,w0],[w3,w1,w252,w2,w0],[w253,w3,w1,w2,w0],[w3,w254,w1,w2,w0],[w3,w255,w1,w2,w0],[w45,w3,w1,w2,w43],[w1,w26,w2,w0,w5],[w40,w1,w2,w0,w5],[w6,w1,w2,w5,w8],[w6,w10,w1,w2,w5],[w6,w60,w1,w2,w0],[w6,w29,w1,w2,w0],[w6,w1,w2,w5,w38],[w6,w33,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_10 : LevelN true s7_T 4 s7_d_4_10 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 34 [468127178647146513,14754075764094327507,72346542577880893]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_11 : List (List Nat) := [[w6,w1,w17,w0],[w6,w37,w1,w0],[w6,w28,w1,w2,w5],[w6,w1,w2,w11,w5],[w6,w24,w1,w2,w5],[w6,w13,w1,w2,w5],[w3,w1,w2,w5,w58],[w156,w3,w1,w2,w0],[w51,w3,w1,w2,w5],[w3,w1,w2,w157,w0],[w3,w1,w2,w67,w0],[w3,w1,w117,w2,w0],[w3,w60,w2,w0,w8],[w29,w3,w2,w0,w8],[w3,w1,w17,w0,w8],[w37,w3,w1,w0,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_11 : LevelN true s7_T 4 s7_d_4_11 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 45 [8905915542855139103,1085755628250036992,1154963366437457671,17459095788416098528,9696387]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_12 : List (List Nat) := [[w3,w1,w20,w0,w5],[w25,w3,w1,w0,w5],[w10,w29,w3,w2,w0],[w10,w3,w1,w17,w0],[w10,w37,w3,w1,w0],[w1,w2,w0,w5,w58],[w1,w2,w5,w58],[w156,w1,w2,w0,w5],[w28,w1,w11,w0,w5],[w37,w28,w1,w0,w5],[w2,w11,w0,w5,w8],[w10,w2,w11,w0,w5],[w33,w1,w11,w0,w5],[w1,w17,w11,w0,w5],[w51,w1,w2,w0,w5],[w51,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_12 : LevelN true s7_T 4 s7_d_4_12 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 45 [14028937947811132076,13115311037433125741,17417969607944372497,3389858322842348290,34409291456662322]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_13 : List (List Nat) := [[w1,w2,w157,w0,w5],[w1,w2,w0,w78,w5],[w1,w2,w67,w0,w5],[w1,w2,w67,w0],[w24,w13,w1,w0,w5],[w24,w2,w0,w5,w8],[w10,w24,w2,w0,w5],[w24,w1,w17,w0,w5],[w1,w2,w0,w43,w5],[w1,w117,w2,w0,w5],[w13,w1,w0,w5,w38],[w37,w13,w1,w0,w5],[w10,w1,w2,w5,w8],[w60,w2,w0,w5,w8],[w29,w2,w0,w5,w8],[w1,w2,w5,w8,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_13 : LevelN true s7_T 4 s7_d_4_13 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 49 [18104320882565911408,1364898539591516099,852292411433368383,13619759625688616640,1798589396222723]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_14 : List (List Nat) := [[w1,w17,w0,w5,w8],[w37,w1,w0,w5,w8],[w1,w20,w0,w5,w8],[w1,w20,w0,w5],[w25,w1,w0,w5,w8],[w25,w1,w0,w5],[w10,w60,w2,w0,w5],[w10,w29,w2,w0,w5],[w10,w33,w1,w2,w5],[w10,w1,w17,w0,w5],[w10,w37,w1,w0,w5],[w29,w60,w1,w2,w0],[w29,w1,w17,w2,w0],[w29,w1,w17,w0],[w74,w1,w2,w0,w5],[w57,w1,w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_14 : LevelN true s7_T 4 s7_d_4_14 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 59 [16426645458537549643,1039154720462543723,17358855840222447967,17855872025665421237,4825448730324353058,17739488659654568960,116977290656]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_15 : List (List Nat) := [[w1,w17,w0,w5,w38],[w1,w79,w2,w0,w5],[w101,w1,w2,w0,w5],[w33,w37,w1,w0,w5],[w1,w2,w120,w0,w5],[w96,w1,w2,w0,w5],[w37,w1,w17,w0],[w1,w17,w120,w0,w5],[w96,w1,w17,w0,w5],[w1,w17,w0,w49,w5],[w1,w121,w2,w0,w5],[w158,w1,w2,w0,w5],[w37,w1,w121,w0,w5],[w37,w158,w1,w0,w5],[w37,w1,w0,w77,w5],[w3,w28,w26,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_15 : LevelN true s7_T 4 s7_d_4_15 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 49 [9020824060560634547,13198748719089201008,18356795316469313383,4161520601253246562,1709035154908360951]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_16 : List (List Nat) := [[w13,w3,w26,w2,w0],[w3,w26,w2,w0,w8],[w10,w3,w26,w2,w0],[w13,w3,w40,w2,w0],[w3,w40,w2,w0,w8],[w3,w115,w1,w2,w0],[w3,w1,w2,w116,w0],[w84,w3,w1,w2,w0],[w159,w3,w1,w2,w0],[w6,w3,w1,w2,w43],[w6,w3,w1,w20,w0],[w6,w25,w3,w1,w0],[w40,w1,w26,w2,w0],[w1,w26,w87,w2,w0],[w6,w28,w26,w2,w0],[w6,w13,w26,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_16 : LevelN true s7_T 4 s7_d_4_16 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 38 [3434790845218372369,9290078938861335,18162737732067193679,5698093065086385988,5]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_17 : List (List Nat) := [[w6,w26,w2,w0,w8],[w6,w10,w26,w2,w0],[w6,w40,w1,w97,w0],[w6,w1,w97,w0],[w6,w122,w40,w1,w0],[w6,w122,w1,w0],[w6,w28,w40,w2,w0],[w6,w13,w40,w2,w0],[w6,w40,w2,w0,w8],[w6,w10,w40,w2,w0],[w6,w28,w1,w132,w0],[w6,w256,w1,w2,w0],[w6,w257,w1,w2,w0],[w6,w33,w1,w132,w0],[w6,w1,w2,w258,w0],[w6,w153,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_17 : LevelN true s7_T 4 s7_d_4_17 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 38 [17981598650406297345,12951243721323007844,17748595526163597411,1347593421454635138,17657]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_18 : List (List Nat) := [[w6,w24,w1,w87,w0],[w6,w1,w87,w0,w38],[w6,w115,w1,w2,w0],[w6,w1,w2,w0,w58],[w6,w28,w1,w11,w0],[w6,w1,w2,w116,w0],[w6,w2,w11,w0,w8],[w6,w10,w2,w11,w0],[w6,w33,w1,w11,w0],[w6,w51,w1,w2,w0],[w6,w84,w1,w2,w0],[w84,w1,w2,w0],[w6,w1,w2,w0,w78],[w6,w24,w13,w1,w0],[w6,w24,w2,w0,w8],[w6,w10,w24,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_18 : LevelN true s7_T 4 s7_d_4_18 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 34 [1139683822954834097,4539752340738226359,1097630431180714999,37703627176079549]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_19 : List (List Nat) := [[w6,w159,w1,w2,w0],[w6,w1,w2,w0,w43],[w6,w1,w2,w43],[w6,w13,w1,w0,w38],[w6,w10,w1,w2,w8],[w6,w1,w20,w0,w8],[w6,w1,w20,w0],[w6,w25,w1,w0,w8],[w6,w25,w1,w0],[w6,w10,w1,w2,w38],[w6,w74,w1,w2,w0],[w6,w57,w1,w2,w0],[w6,w1,w79,w2,w0],[w6,w101,w1,w2,w0],[w3,w133,w2,w11,w0],[w24,w3,w133,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_19 : LevelN true s7_T 4 s7_d_4_19 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 40 [12936590500673040443,9704275317523272449,6881729718183857422,3472720606582268152,0]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_20 : List (List Nat) := [[w160,w3,w2,w11,w0],[w3,w1,w259,w2,w0],[w69,w3,w1,w2,w58],[w260,w3,w1,w2,w0],[w51,w69,w3,w1,w2],[w261,w3,w1,w2,w0],[w262,w3,w1,w2,w0],[w3,w1,w11,w0,w58],[w118,w3,w1,w0],[w3,w28,w11,w0,w8],[w263,w3,w1,w2,w0],[w30,w28,w1,w2,w0],[w14,w28,w1,w2,w0],[w3,w1,w2,w161,w0],[w3,w1,w264,w0],[w3,w28,w1,w128,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_20 : LevelN true s7_T 4 s7_d_4_20 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 19 [17379139291318259830,18491252639144912]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_21 : List (List Nat) := [[w1,w134,w2,w11,w0],[w135,w1,w2,w11,w0],[w265,w3,w1,w2,w0],[w10,w3,w2,w11,w8],[w51,w3,w1,w2,w8],[w33,w3,w11,w0,w8],[w3,w20,w11,w0,w8],[w3,w1,w2,w123,w0],[w10,w3,w2,w123,w0],[w10,w33,w3,w11,w0],[w30,w1,w2,w11,w0],[w14,w1,w2,w11,w0],[w51,w7,w3,w1,w2],[w3,w1,w124,w0],[w266,w1,w2,w0],[w136,w1,w2,w0,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_21 : LevelN true s7_T 4 s7_d_4_21 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 29 [5345528331916845810,11887901243354069551,795767189997419663,314112]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_22 : List (List Nat) := [[w7,w136,w1,w2,w0],[w1,w2,w0,w56],[w13,w68,w1,w0],[w68,w1,w2,w0,w8],[w7,w68,w1,w2,w0],[w68,w1,w50,w0],[w1,w2,w0,w78,w267],[w268,w1,w2,w0,w78],[w13,w3,w1,w0,w78],[w3,w2,w161,w0,w8],[w24,w3,w20,w0,w8],[w24,w30,w1,w2,w0],[w24,w14,w1,w2,w0],[w24,w3,w1,w34,w0],[w24,w3,w34,w0],[w3,w1,w2,w43,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_22 : LevelN true s7_T 4 s7_d_4_22 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 74 [15977698023787426496,12988689003772105471,15320026776785453017,18242722663585061656,13645796794992606511,12734256730858604985,12839251345404896176,12734503140589943461,0]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_23 : List (List Nat) := [[w7,w3,w1,w2,w43],[w13,w1,w134,w2,w0],[w135,w13,w1,w2,w0],[w13,w3,w23,w2,w8],[w13,w30,w1,w2,w0],[w13,w14,w1,w2,w0],[w75,w3,w1,w2,w8],[w75,w3,w1,w2],[w3,w23,w1,w20,w8],[w25,w3,w23,w1,w8],[w102,w1,w2,w0,w103],[w102,w3,w1,w20,w0],[w25,w102,w3,w1,w0],[w3,w1,w20,w0,w103],[w25,w3,w1,w0,w103],[w3,w1,w269,w0,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_23 : LevelN true s7_T 4 s7_d_4_23 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 16 [288000845845560911,1440536428906073935,69648959]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_24 : List (List Nat) := [[w270,w3,w1,w0,w8],[w3,w1,w271,w0,w8],[w3,w1,w272,w0,w8],[w104,w105,w1,w2,w0],[w104,w3,w1,w20,w0],[w104,w25,w3,w1,w0],[w105,w3,w1,w20,w0],[w25,w105,w3,w1,w0],[w10,w3,w1,w20,w0],[w10,w25,w3,w1,w0],[w10,w3,w1,w20,w8],[w10,w25,w3,w1,w8],[w3,w74,w2,w0,w8],[w57,w3,w2,w0,w8],[w3,w79,w2,w0,w8],[w3,w101,w2,w0,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_24 : LevelN true s7_T 4 s7_d_4_24 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 21 [5558553889445397028,2307025826578420031]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_25 : List (List Nat) := [[w3,w1,w20,w0,w162],[w25,w3,w1,w20,w0],[w3,w20,w34,w0,w8],[w25,w3,w1,w0,w8],[w3,w1,w20,w0,w8],[w163,w25,w3,w1,w0],[w125,w1,w2,w0,w8],[w126,w1,w2,w0,w8],[w25,w125,w1,w0,w8],[w25,w126,w1,w0,w8],[w10,w57,w3,w2,w0],[w10,w3,w79,w2,w0],[w273,w3,w2,w34,w0],[w3,w2,w34,w274,w0],[w275,w3,w2,w34,w0],[w276,w3,w2,w34,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_25 : LevelN true s7_T 4 s7_d_4_25 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 33 [17591546828476567647,12597959017197006085,11730569907798277903,11369930026]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_26 : List (List Nat) := [[w76,w3,w277,w2,w0],[w76,w278,w3,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_26 : LevelN true s7_T 4 s7_d_4_26 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 0 []) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4 : List (List Nat) := ((((s7_d_4_0 ++ (s7_d_4_1 ++ s7_d_4_2)) ++ (s7_d_4_3 ++ (s7_d_4_4 ++ s7_d_4_5))) ++ ((s7_d_4_6 ++ (s7_d_4_7 ++ s7_d_4_8)) ++ ((s7_d_4_9 ++ s7_d_4_10) ++ (s7_d_4_11 ++ s7_d_4_12)))) ++ (((s7_d_4_13 ++ (s7_d_4_14 ++ s7_d_4_15)) ++ ((s7_d_4_16 ++ s7_d_4_17) ++ (s7_d_4_18 ++ s7_d_4_19))) ++ ((s7_d_4_20 ++ (s7_d_4_21 ++ s7_d_4_22)) ++ ((s7_d_4_23 ++ s7_d_4_24) ++ (s7_d_4_25 ++ s7_d_4_26)))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s7_l_4_0 (LevelN_append s7_l_4_1 s7_l_4_2)) (LevelN_append s7_l_4_3 (LevelN_append s7_l_4_4 s7_l_4_5))) (LevelN_append (LevelN_append s7_l_4_6 (LevelN_append s7_l_4_7 s7_l_4_8)) (LevelN_append (LevelN_append s7_l_4_9 s7_l_4_10) (LevelN_append s7_l_4_11 s7_l_4_12)))) (LevelN_append (LevelN_append (LevelN_append s7_l_4_13 (LevelN_append s7_l_4_14 s7_l_4_15)) (LevelN_append (LevelN_append s7_l_4_16 s7_l_4_17) (LevelN_append s7_l_4_18 s7_l_4_19))) (LevelN_append (LevelN_append s7_l_4_20 (LevelN_append s7_l_4_21 s7_l_4_22)) (LevelN_append (LevelN_append s7_l_4_23 s7_l_4_24) (LevelN_append s7_l_4_25 s7_l_4_26)))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 418 = s7_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_0 : List (List Nat) := [[w3,w1,w2,w0,w59],[w31,w1,w22,w2,w0],[w31,w1,w2,w0,w5],[w31,w3,w1,w2,w11,w0],[w13,w31,w3,w1,w2,w0],[w31,w3,w1,w2,w0,w8],[w7,w31,w3,w1,w2,w0],[w31,w3,w1,w50,w2,w0],[w31,w3,w1,w2,w0,w38],[w33,w31,w3,w1,w2,w0],[w46,w31,w3,w1,w2,w0],[w32,w1,w22,w2,w0],[w6,w1,w22,w2,w0],[w3,w28,w1,w22,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_0 : LevelN true s7_T 5 s7_d_5_0 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 157 [76766810421793275,2604701385223057493,14632705431459639796,4225239957377531,274720890373412624,5567148892966101008,15083347908798209296,1372511946028622358,15127912286296050964,15051053126494851092,3526322909693608217,72280863971479499,1144459732577356040,5]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_1 : List (List Nat) := [[w3,w1,w22,w2,w11,w0],[w24,w3,w1,w22,w2,w0],[w13,w3,w1,w22,w2,w0],[w3,w23,w1,w22,w2,w0],[w3,w1,w22,w2,w0,w8],[w10,w3,w1,w22,w2,w0],[w7,w3,w1,w22,w2,w0],[w42,w3,w1,w2,w0],[w3,w1,w22,w50,w2,w0],[w3,w1,w22,w2,w0,w38],[w33,w3,w1,w22,w2,w0],[w46,w3,w1,w22,w2,w0],[w3,w1,w2,w0,w44]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_1 : LevelN true s7_T 5 s7_d_5_1 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 146 [4525749025479788,300809888970699249,14108653711495310673,9290951386083627037,1165451484038430992,67556486079918560,17888258149339640048,2391133211482197907,17576603697245332208,14118787035192573843,1095540259756704784,13843524026933296409,17307401809143271683,1186017730453]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_2 : List (List Nat) := [[w21,w35,w1,w2,w0],[w21,w41,w1,w2,w0],[w21,w1,w2,w0,w5],[w21,w3,w28,w1,w2,w0],[w21,w3,w1,w2,w11,w0],[w24,w21,w3,w1,w2,w0],[w21,w13,w3,w1,w2,w0],[w21,w3,w23,w1,w2,w0],[w21,w3,w1,w2,w0,w8],[w10,w21,w3,w1,w2,w0],[w21,w7,w3,w1,w2,w0],[w21,w3,w1,w50,w2,w0],[w21,w3,w1,w2,w0,w38],[w33,w21,w3,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_2 : LevelN true s7_T 5 s7_d_5_2 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 131 [11172868832530275585,1445094028586777439,8146453376143464975,3389434052536942945,72378659787247621,72428190106225613,5720399493631512612,5742353476677219056,4485304858310613713,10804771106713653008,5698210281209114883,262880109702090772]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_3 : List (List Nat) := [[w46,w21,w3,w1,w2,w0],[w3,w1,w99,w0],[w3,w65,w1,w0],[w3,w1,w2,w0,w94],[w6,w35,w1,w2,w0],[w35,w3,w1,w2,w11,w0],[w13,w35,w3,w1,w2,w0],[w35,w3,w1,w2,w0,w8],[w7,w35,w3,w1,w2,w0],[w35,w3,w1,w50,w2,w0],[w35,w3,w1,w2,w0,w38],[w33,w35,w3,w1,w2,w0],[w46,w35,w3,w1,w2,w0],[w3,w1,w85,w2,w0],[w73,w3,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_3 : LevelN true s7_T 5 s7_d_5_3 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 178 [18005526705046078961,16466556020250787940,16287319927191199233,1013097749863534421,2527387249759412476,4749962442179620,4832292593930888441,1113781369111893954,349398273700667645,162703733672609009,5718602874234447089,21162309966384907,2369389215290888769,18315911132349453042,63701503504094165,2247030222763216688,269321565577810]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_4 : List (List Nat) := [[w3,w1,w2,w0,w49],[w32,w1,w2,w0,w5],[w32,w3,w1,w11,w0],[w32,w3,w23,w1,w2,w0],[w32,w3,w1,w2,w0,w8],[w10,w32,w3,w1,w2,w0],[w7,w32,w3,w1,w2,w0],[w46,w32,w3,w1,w0],[w6,w1,w2,w70,w0],[w3,w129,w1,w2,w0],[w130,w3,w1,w2,w0],[w3,w23,w1,w2,w70,w0],[w3,w1,w2,w70,w0,w8],[w10,w3,w1,w2,w70,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_4 : LevelN true s7_T 5 s7_d_5_4 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 206 [1174315669992317341,6786733594341727489,5413362075170644063,1495477594701885665,4613013064276430867,13385504319416172864,6860092914229330952,2598631376692528318,17429758701690158383,98673558502183128,12109600943043310145,1009972014666092563,2647922122191862004,17356892856911377423,16141446628697374965,3821853082162099701,1581219981568499780,4684940358092852739,4111210464155729970,2881928304112]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_5 : List (List Nat) := [[w7,w3,w1,w2,w70,w0],[w154,w3,w1,w2,w0],[w3,w1,w100,w2,w0],[w3,w83,w1,w2,w0],[w3,w1,w2,w0,w77],[w47,w1,w2,w0,w5],[w47,w13,w3,w1,w0],[w47,w3,w23,w1,w2,w0],[w47,w3,w1,w2,w0,w8],[w10,w47,w3,w1,w2,w0],[w47,w7,w3,w1,w2,w0],[w47,w3,w1,w50,w0],[w3,w1,w86,w2,w0],[w95,w3,w1,w2,w0],[w3,w1,w2,w0,w66]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_5 : LevelN true s7_T 5 s7_d_5_5 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 270 [2162009430230565648,9308814933822965,72305276213992964,7635183857919369025,88823905500995586,5827730546023665921,17541332662098566962,1292566151940019270,17687595544604836112,7719420910768092438,175381583859040288,8554710019337166608,6265985797037490690,16074394283693842436,4684701241357571744,17384641820982603538,11092835611766429065,17591695731871620913,3128596573826262086,8029359644536154479,3540424622982963211,2381846948113674847,22764516828640018,145292790378671007,17793742052866006798,1308208689980592255,530]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_6 : List (List Nat) := [[w6,w41,w1,w2,w0],[w41,w3,w23,w1,w2,w0],[w41,w3,w1,w2,w0,w8],[w10,w41,w3,w1,w2,w0],[w7,w41,w3,w1,w2,w0],[w6,w1,w2,w0],[w3,w1,w131,w2,w0],[w155,w3,w1,w2,w0],[w45,w3,w28,w1,w2,w0],[w45,w3,w1,w2,w11,w0],[w24,w45,w3,w1,w2,w0],[w13,w45,w3,w1,w2,w0],[w6,w1,w2,w0,w5],[w6,w1,w2,w5],[w3,w28,w1,w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_6 : LevelN true s7_T 5 s7_d_5_6 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 187 [17345315860064075521,3515605073657860281,17358839368022769519,426135806304448549,286524142400663312,16239479538287930896,3690685047164305664,4759759452711691330,3698720913844547620,2614324738437197592,17946866689737683265,9456135503479772471,17537423115202064676,17529681021882343217,17334363207929044817,2270367399704650069,12642149580916433401,72898713748020]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_7 : List (List Nat) := [[w3,w1,w2,w11,w0,w5],[w24,w3,w1,w2,w0,w5],[w13,w3,w1,w2,w0,w5],[w3,w1,w2,w0,w5,w8],[w10,w3,w1,w2,w0,w5],[w3,w60,w1,w2,w0],[w29,w3,w1,w2,w0],[w3,w1,w2,w0,w5,w38],[w33,w3,w1,w2,w0,w5],[w3,w1,w17,w0],[w37,w3,w1,w0],[w28,w1,w2,w0,w5],[w1,w2,w11,w0,w5],[w24,w1,w2,w0,w5],[w13,w1,w2,w0,w5],[w1,w2,w0,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_7 : LevelN true s7_T 5 s7_d_5_7 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 293 [9796246740306761709,17294966066564747487,9288760820727053,1377893274423879087,10013665363695185936,76562297494172735,697978753771642640,4755860511497520430,275529190134059812,17356940244869726734,5907174151866482928,1224996759888134401,16164247958074814720,12631222704690880546,496572444544055287,7753783140770209630,3703853329405929078,1954118582351556614,1037917533760965366,9056729989720309119,53831745345647415,3965687166046173552,10337498311974510711,10897575350925168481,27976795108632863,7370411377265406175,1023038223143634367,3859360013193524799,8537628263908636863,17524054944342147551,1096547]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_8 : List (List Nat) := [[w10,w1,w2,w0,w5],[w60,w1,w2,w0,w5],[w29,w1,w2,w0,w5],[w1,w2,w0,w5,w38],[w33,w1,w2,w0,w5],[w1,w17,w2,w0,w5],[w1,w17,w0,w5],[w37,w1,w2,w0,w5],[w37,w1,w0,w5],[w3,w1,w26,w2,w0],[w3,w40,w1,w2,w0],[w6,w3,w28,w1,w2,w0],[w6,w3,w1,w2,w11,w0],[w6,w24,w3,w1,w2,w0],[w6,w13,w3,w1,w2,w0],[w6,w3,w1,w2,w0,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_8 : LevelN true s7_T 5 s7_d_5_8 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 334 [17564039879248541235,3467194702459277287,16095898039598973407,13490100988104619777,16154444808982007601,7455161640799987953,134962786327532483,2157382679780157684,3859383631447261344,6981635082293019103,14282355939201785331,17302256785863082244,17541378788649154099,7057986269215941579,15777906173435518454,1496040120194720703,6980662353979203683,1287819615388858608,16162117369592761189,339565603232685554,8579884439259056015,17321707417444553183,8075481307800369098,10456785528086302470,484050227232316919,7741720717945407375,63346292534145760,16072807755738582273,17374321937754225681,1156885249125459010,2670147636600238357,1305463495278657586,5026331584645685013,2157577450122383378,16075632959080336178,17406959017372423201,152556215600239133,4268064590967865666,17298345005917403679,9375921724102607153]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_9 : List (List Nat) := [[w6,w10,w3,w1,w2,w0],[w6,w3,w1,w2,w0,w38],[w6,w33,w3,w1,w2,w0],[w6,w1,w26,w2,w0],[w6,w40,w1,w2,w0],[w6,w1,w2,w132,w0],[w6,w1,w87,w2,w0],[w1,w2,w0,w5],[w6,w28,w1,w2,w0],[w6,w1,w2,w11,w0],[w6,w24,w1,w2,w0],[w6,w13,w1,w2,w0],[w6,w1,w2,w0,w8],[w6,w10,w1,w2,w0],[w6,w1,w2,w0,w38],[w6,w33,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_9 : LevelN true s7_T 5 s7_d_5_9 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 332 [2238290522636484865,1157448327139238964,17429319720616738832,6337024400177033608,2440882957081239313,1381483075206258173,9301761778898638991,3593749571544490463,3593644887396966273,7142134178627395059,16111401027693019361,2159776819861624881,9302785222755943331,3593787968967467393,3468320445933942924,2162259329624715743,9363860971179606499,9741812879618417119,4036384097836754719,17406847464335380159,1047525341345555485,16110252113062068159,9520039464444966465,9833926252941644177,9425919918175286169,2108211399242871759,17560577498348133880,16133052717085591201,6699153891578646337,1383156155136744952,3917906537917447184,10994221134183790606,13935812168868188639,4753041294377218066,14919567284859666659,2159817759225438004,6699423239681417187,9592097209677999347,2157241947245131827,16107495562691082403,231997077805283921]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_10 : List (List Nat) := [[w3,w1,w133,w2,w0],[w160,w3,w1,w2,w0],[w69,w3,w28,w1,w2,w0],[w69,w3,w1,w2,w11,w0],[w24,w69,w3,w1,w2,w0],[w13,w69,w3,w1,w2,w0],[w3,w1,w2,w0,w58],[w3,w28,w1,w11,w0],[w3,w28,w1,w2,w0,w8],[w7,w3,w28,w1,w2,w0],[w46,w3,w28,w1,w0],[w3,w23,w1,w2,w11,w0],[w3,w1,w2,w11,w0,w8],[w3,w2,w11,w0,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_10 : LevelN true s7_T 5 s7_d_5_10 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 176 [14203785128848667872,4910014391797432883,3879039583798768402,4562673229878915171,288878340146011639,7052357061353431519,2157325728221298754,13473273971659375158,16069127097715540447,12745807294781858913,17676901976020565537,16093083252871315399,16115035430588392545,16106594051775330145,2157820443067545953,2427923644467957686,12386620799235072436,4789009193545883428,18266498105727950067,11688844285984172795,531331512879260474]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_11 : List (List Nat) := [[w10,w3,w1,w2,w11,w0],[w10,w3,w2,w11,w0],[w7,w3,w1,w2,w11,w0],[w33,w3,w1,w11,w0],[w51,w3,w1,w2,w0],[w136,w1,w2,w0],[w68,w1,w2,w0],[w3,w1,w2,w0,w78],[w24,w13,w3,w1,w0],[w24,w3,w1,w2,w0,w8],[w24,w3,w2,w0,w8],[w10,w24,w3,w2,w0],[w24,w7,w3,w1,w2,w0],[w24,w3,w1,w50,w0],[w3,w1,w2,w0,w43],[w13,w3,w23,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_11 : LevelN true s7_T 5 s7_d_5_11 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 248 [2676675250085814082,12386581734776730079,17526830709615689343,2612691039711885085,17592483087350439411,14925523998736557853,4769913506986441978,2161639769887425572,5292256902294658916,16091893681377746436,17861590915099876465,6877523495721494301,9358270576752361951,16069287801745514050,2158351530668917633,801891470409880920,4255414984569512996,2604303370167480799,2160727124576669451,3683562026914930440,3029582186822508026,6134762662332083407,17550304906354514514,15500817492215532364,12214289440116408799,17456553046831734338,15920418961910114077,17559326087339764978,4746763349606391627,4432069785796218911,16725793361039860788,10024223998431]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_12 : List (List Nat) := [[w13,w3,w1,w2,w0,w8],[w10,w13,w3,w1,w2,w0],[w13,w7,w3,w1,w2,w0],[w13,w3,w1,w0,w38],[w1,w134,w2,w0],[w135,w1,w2,w0],[w10,w3,w1,w2,w0],[w3,w1,w98,w0],[w127,w3,w1,w0],[w3,w23,w1,w2,w8],[w102,w3,w1,w2,w0,w8],[w3,w1,w2,w0,w8,w103],[w104,w3,w1,w2,w0,w8],[w105,w3,w1,w2,w0,w8],[w10,w3,w1,w2,w0,w8],[w10,w3,w1,w2,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_12 : LevelN true s7_T 5 s7_d_5_12 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 163 [4758367415709203706,2158389887247540703,2468695933137581016,6698136558156129060,15428757407674946619,16357458683797970421,17718882722275950097,4909821895200995357,18069905512990827346,4891786897176544610,14547559524729479710,10511182856064291676,16093927673714302804,17911342485353727633,2159897166789712157,10511341185917902761,10511376370326511053,1881924797333517055,11664052683610956255,1024110848161488371,6846002953488540127,38876496195957591]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_13 : List (List Nat) := [[w3,w1,w2,w0,w8,w38],[w33,w3,w1,w2,w0,w8],[w3,w1,w20,w2,w0,w8],[w3,w1,w20,w0,w8],[w3,w1,w20,w0],[w3,w1,w2,w0,w8,w162],[w163,w3,w1,w2,w0,w8],[w25,w3,w1,w2,w0,w8],[w25,w3,w1,w0,w8],[w25,w3,w1,w0],[w10,w3,w279,w1,w2,w0],[w10,w280,w3,w1,w2,w0],[w10,w3,w1,w2,w281,w0],[w10,w3,w1,w282,w2,w0],[w3,w1,w2,w0,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_13 : LevelN true s7_T 5 s7_d_5_13 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 165 [4803684910543906191,4812692118388548674,17542047915868606274,18068328398842623180,16116445694958445853,14771703282923336097,1016540409930027487,11664140644618140047,12818054858349278679,5899559509981873137,6493622829794075059,5593998133910692379,18126911662976727695,16085483422287340796,12817043945903334577,11023306320829423090,16088298164806691727,2157965153719417233,831510000895647562,14692019745685888782,17671856197156696312,816591858994978845,73477519318880011,6029002976756122961,17441936902864306483,91579696169656]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_14 : List (List Nat) := [[w10,w7,w3,w1,w2],[w10,w3,w1,w2,w0,w38],[w10,w33,w3,w1,w2,w0],[w30,w1,w2,w0],[w14,w1,w2,w0],[w1,w2,w283,w0],[w284,w1,w2,w0],[w3,w1,w2,w34,w0],[w3,w2,w34,w0],[w76,w3,w1,w2,w0],[w76,w3,w2,w0],[w3,w74,w1,w2,w0],[w57,w3,w1,w2,w0],[w3,w1,w79,w2,w0],[w3,w101,w1,w2,w0],[w285,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_14 : LevelN true s7_T 5 s7_d_5_14 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 259 [4778131386602217269,8871516957605774370,18212372939085718594,8205424509232865468,16239471808934845943,17902335829614846215,135774510063261725,80503914553795358,2171266213909432289,1832730094082207613,3372965013510893584,3693582604707160846,2159953068348612132,2586133940678025131,80555591401918254,13902945563353276944,6751422859200832309,16365555355258630623,134925740490694179,2532463635430972923,1448850256900973618,18357554105379209472,16088130132702781364,134827619716561569,16121230740851858942,5838073815931693233,5828402416021790465,14564063011305435874,4747671692873042725,30]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_15 : List (List Nat) := [[w286,w1,w2,w0],[w3,w1,w128,w2,w0],[w3,w287,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_15 : LevelN true s7_T 5 s7_d_5_15 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 57 [2180273413701044193,5246487078078710017,2536126803983938318,3613085661738893620,3359779]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5 : List (List Nat) := ((((s7_d_5_0 ++ s7_d_5_1) ++ (s7_d_5_2 ++ s7_d_5_3)) ++ ((s7_d_5_4 ++ s7_d_5_5) ++ (s7_d_5_6 ++ s7_d_5_7))) ++ (((s7_d_5_8 ++ s7_d_5_9) ++ (s7_d_5_10 ++ s7_d_5_11)) ++ ((s7_d_5_12 ++ s7_d_5_13) ++ (s7_d_5_14 ++ s7_d_5_15))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s7_l_5_0 s7_l_5_1) (LevelN_append s7_l_5_2 s7_l_5_3)) (LevelN_append (LevelN_append s7_l_5_4 s7_l_5_5) (LevelN_append s7_l_5_6 s7_l_5_7))) (LevelN_append (LevelN_append (LevelN_append s7_l_5_8 s7_l_5_9) (LevelN_append s7_l_5_10 s7_l_5_11)) (LevelN_append (LevelN_append s7_l_5_12 s7_l_5_13) (LevelN_append s7_l_5_14 s7_l_5_15))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 228 = s7_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_6_0 : List (List Nat) := [[w31,w3,w1,w2,w0],[w3,w1,w22,w2,w0],[w21,w3,w1,w2,w0],[w35,w3,w1,w2,w0],[w32,w3,w1,w2,w0],[w3,w1,w2,w70,w0],[w47,w3,w1,w2,w0],[w41,w3,w1,w2,w0],[w45,w3,w1,w2,w0],[w3,w1,w2,w0,w5],[w1,w2,w0,w5],[w6,w3,w1,w2,w0],[w6,w1,w2,w0],[w69,w3,w1,w2,w0],[w3,w28,w1,w2,w0],[w3,w1,w2,w11,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6_0 : LevelN true s7_T 6 s7_d_6_0 := levelStep_fast (nl := 228) (nx := s7_x_5) (decHints s7_P 622 [16222213526558474465,1153233422363008944,6652314732969594896,4395780240502534645,560100092126739200,9037916280045490192,220117889998135181,1094649354625294094,1300999393001868820,16281040492360182798,80817408829296657,8139710817520889005,13388724092270607,3396241966023704878,2251240222568156674,6647131902520876558,4553970222398004543,1011725580457950750,1229202532752290017,1293641469513567745,3410056350811345440,16150999739274495222,3315299146849588472,382600342731420495,55715416084988417,1216100477312496609,76578867692195598,2370054563487027742,5705514330671480079,5696501776690463305,16154659017017266186,2356774450015260913,16344403279477493534,1017302303500078609,76000503201144159,16496686616409080065,54146821530058543,3390664332949790478,4552591480723807752,3746730177453827057,10319858767181537027,3317605770811664637,2235755048540802820,10439116745795111408,3719737941842325506,7635183566866256095,1013713703714770764,1009384745783234783,1508725580497403921,62289533033836561,2248544395838039795,16074322295815100145,16075212799993648288,10878901789908060064,17527288225078901359,17357024631532986149,16159162552220130061,17446917415995768864,149184015569551350,17383864814209258709,16303644657893666805,16291756468808125939,14888669666592202578,4759826324023592401,500532821236990017,4909344853346154399,17617861781965370082,4805099193553235722,75024722617396]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_6_1 : List (List Nat) := [[w24,w3,w1,w2,w0],[w13,w3,w1,w2,w0],[w3,w23,w1,w2,w0],[w3,w1,w2,w0,w8],[w10,w3,w1,w2,w0],[w7,w3,w1,w2,w0],[w3,w1,w50,w2,w0],[w3,w1,w2,w0,w38],[w33,w3,w1,w2,w0],[w46,w3,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6_1 : LevelN true s7_T 6 s7_d_6_1 := levelStep_fast (nl := 228) (nx := s7_x_5) (decHints s7_P 468 [6336920935646381076,10111441284322181346,139716059002578364,2243991285841458031,5905449823074645283,1297601920112026098,17709013722552214562,5705232925214100512,2341791492207148767,17879134344361221934,17510860727703773841,14327361419030500170,16412516924232314717,4858554915483781109,6890314892886012467,17859903305475372383,12898252224001294176,12627089578098946291,11459601768099970838,8211011282489255932,9168824437212142323,18135902183402747898,15561285756557479437,9157317744079928959,16929682885624923407,861664464783209556,17353582550608574677,4426852553412834242,3711516258142734325,17419697997227488319,1382659575906382635,2540948432570495631,359118157496045795,18275394245409961295,16359592705643585306,2315177929572210370,5701029516200190863,17356631891903767337,2746982629560848166,14038250218473791971,11518223384055682041,293864360476894962,3584768493246090818,4765690677720015860,17357455713673273902,17298118233675588219,18342934654890872624,16297104436582903609,4702670756687609648,1029564083529629444,15051608623116339903,16478938097349771507,2175817300813538080,52577314]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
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
theorem s7_n_6 : 26 = s7_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_7 : List (List Nat) := [[w3,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelN true s7_T 7 s7_d_7 := levelStep_fast (nl := 26) (nx := s7_x_6) (decHints s7_P 26 [13968793149687774203,15336939327225656022,18167394991677176005,71412683152849]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_x_7 := toC16 s7_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_7 : 1 = s7_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 8 := lowSearch s7_B s7_l_7 (by decide +kernel)

def s8_T : Nat := 4339677906561770
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (14757395258967641292,8,[0,2,3,4],false) := mkSlice (w := 2) s8_B s7_B s7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_Z : List SliceD := [(14757395258967641292,8,[0,2,3,4],false)]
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
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[5,6,7,11,13,17,18],[4,10,15,21,22,25,26,27])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [32,64,128,2048,8192,131072,262144]
def s8_QM : List Nat := [16,1024,32768,2097152,4194304,33554432,67108864,134217728]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 255 7 8 256 282578800148737 72057594037927935 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_d_8 : List (List Nat) := [[w3,w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_8 : LevelN true s8_T 8 s8_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [118752]) s8_cfg (LevelN_nil true s8_T 7) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_x_8 := toC16 s8_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_8 : 1 = s8_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 9 := lowSearch s8_B s8_l_8 (by decide +kernel)

def s9_T : Nat := 16765436351719590792
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (18374966859414961920,8,[4,2,0,1],true) := mkSlice (w := 8) s9_B s7_B s7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_Z : List SliceD := [(18374966859414961920,8,[4,2,0,1],true)]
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
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[7,8,17,29,30],[0,1,5,6,10,12,13,16,22,24,25,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [128,256,131072,536870912,1073741824]
def s9_QM : List Nat := [1,2,32,64,1024,4096,8192,65536,4194304,16777216,33554432,67108864,268435456]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 8191 5 13 8192 4504149450301441 (ofL [1152921504606846975,31]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_d_8 : List (List Nat) := [[w3,w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_8 : LevelN true s9_T 8 s9_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [110560]) s9_cfg (LevelN_nil true s9_T 7) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_x_8 := toC16 s9_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_8 : 1 = s9_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 9 := lowSearch s9_B s9_l_8 (by decide +kernel)

def s10_T : Nat := 9404222468949967490
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,3,[1,2],true) := mkSlice (w := 1) s10_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_Z : List SliceD := [(12297829382473034410,3,[1,2],true)]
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
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,7],[0,3,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,128]
def s10_QM : List Nat := [1,8,32,64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 15 2 4 16 17 255 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_d_3 : List (List Nat) := [[w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [480]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_x_3 := toC16 s10_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_3 : 1 = s10_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 12442509728149187756
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ p ∈ s11_Z, SliceProp true s11_R s11_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,5],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,32]
def s11_QM : List Nat := [1,2,16,64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 15 2 4 16 17 255 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_d_2 : List (List Nat) := [[w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_x_2 := toC16 s11_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_2 : 1 = s11_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 3 := lowSearch s11_B s11_l_2 (by decide +kernel)

def s12_T : Nat := 12166660041840568536
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (17361641481138401520,4,[3,1,0],true) := mkSlice (w := 4) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (71777214294589695,3,[1,2,0],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_Z : List SliceD := [(3689348814741910323,4,[2,0,3],false),(17361641481138401520,4,[3,1,0],true),(71777214294589695,3,[1,2,0],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_Z_ok : ∀ p ∈ s12_Z, SliceProp true s12_R s12_T p := by
  intro p hp
  simp only [s12_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s12_s_0
  · exact s12_s_1
  · exact s12_s_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(3,1,2)]),(2,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,6,7,11,13,15],[2,5,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,64,128,2048,8192,32768]
def s12_QM : List Nat := [4,32,512,4096,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 4 4 31 6 5 32 34636833 1073741823 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_P : List (List Nat) := [[0,1,2,4,5,3,6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_d_3 : List (List Nat) := [[w29,w3,w2,w0],[w3,w1,w87,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_x_3 := toC16 s12_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_3 : 2 = s12_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_d_4 : List (List Nat) := [[w21,w3,w2,w0],[w3,w1,w2,w0,w5],[w6,w3,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 2) (nx := s12_x_3) (decHints s12_P 8 [1093673472]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 3 = s12_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_d_5 : List (List Nat) := [[w3,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 3) (nx := s12_x_4) (decHints s12_P 14 [1576354724436783584,62]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 1 = s12_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 481329554681366190
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s13_B s11_B s11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,3,[3,2,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_Z_ok : ∀ p ∈ s13_Z, SliceProp true s13_R s13_T p := by
  intro p hp
  simp only [s13_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s13_s_0
  · exact s13_s_1
  · exact s13_s_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,5,7,9],[0,6,8,11,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,32,128,512]
def s13_QM : List Nat := [1,64,256,2048,8192]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 4 4 31 6 5 32 34636833 1073741823 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_P : List (List Nat) := [[0,2,4,5,1,3,6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_d_3 : List (List Nat) := [[w3,w1,w164,w0],[w3,w288,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_x_3 := toC16 s13_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_3 : 2 = s13_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_d_4 : List (List Nat) := [[w31,w3,w1,w2,w0],[w35,w3,w1,w2,w0],[w45,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 2) (nx := s13_x_3) (decHints s13_P 8 [1141977346]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 3 = s13_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_d_5 : List (List Nat) := [[w3,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 3) (nx := s13_x_4) (decHints s13_P 16 [1432177761641837906,122910]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 1 = s13_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 3182967604875373612
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s14_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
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
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,32]
def s14_QM : List Nat := [1,2,16,64,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 31 2 5 32 33 1023 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_d_3 : List (List Nat) := [[w3,w1,w2]]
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

def s15_T : Nat := 3237574583593610478
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,4,[3,1,2],true) := mkSlice (w := 1) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s15_B s6_B s6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_Z : List SliceD := [(12297829382473034410,4,[3,1,2],true),(18374966859414961920,4,[0,1,2],false),(17361641481138401520,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_Z_ok : ∀ p ∈ s15_Z, SliceProp true s15_R s15_T p := by
  intro p hp
  simp only [s15_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s15_s_0
  · exact s15_s_1
  · exact s15_s_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(2,0,1)]),(2,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,6,10,13],[0,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,64,1024,8192]
def s15_QM : List Nat := [1,16,256,512,4096,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 4 4 127 4 7 128 2113665 268435455 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_P : List (List Nat) := [[0,1,2,4,5,3,6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_3 : List (List Nat) := [[w289,w1,w2,w0],[w3,w1,w165,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_x_3 := toC16 s15_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_3 : 2 = s15_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_4 : List (List Nat) := [[w21,w1,w2,w0],[w3,w28,w1,w2,w0],[w13,w3,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 2) (nx := s15_x_3) (decHints s15_P 8 [1093673472]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_4 : 3 = s15_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5 : List (List Nat) := [[w3,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 3) (nx := s15_x_4) (decHints s15_P 11 [35490402582671840]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 1 = s15_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 255583178743088012
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (6148914691236517205,4,[1,3,2],false) := mkSlice (w := 0) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (361700864190383365,3,[1,3],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_Z : List SliceD := [(6148914691236517205,4,[1,3,2],false),(12297829382473034410,4,[1,2,3],false),(361700864190383365,3,[1,3],false)]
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
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,7,9],[0,1,5,6,10,11,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,128,512]
def s16_QM : List Nat := [1,2,32,64,1024,2048,8192,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 3 3 255 3 8 256 65793 16777215 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_P : List (List Nat) := [[0,2,1,5,3,4,6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_d_3 : List (List Nat) := [[w3,w1,w98,w0],[w25,w3,w1,w0],[w10,w7,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_x_3 := toC16 s16_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_3 : 3 = s16_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_d_4 : List (List Nat) := [[w3,w23,w1,w2,w0],[w3,w1,w2,w0,w8],[w10,w3,w1,w2,w0],[w7,w3,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 3) (nx := s16_x_3) (decHints s16_P 14 [13549420589093890]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 4 = s16_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_d_5 : List (List Nat) := [[w3,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 4) (nx := s16_x_4) (decHints s16_P 19 [16216901507816104672,504771905]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_x_5 := toC16 s16_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_5 : 1 = s16_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 552262331160725418
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s17_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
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
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[5,9,10],[2,4,11,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [32,512,1024]
def s17_QM : List Nat := [4,16,2048,8192,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 31 3 5 32 1057 32767 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_d_4 : List (List Nat) := [[w3,w1,w2,w0]]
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

def s18_T : Nat := 254457261656114056
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s18_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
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
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,7,8,9],[0,2,5,6,10,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,128,256,512]
def s18_QM : List Nat := [1,4,32,64,1024,4096,8192,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 255 4 8 256 16843009 4294967295 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_d_4 : List (List Nat) := [[w3,w1,w2,w0]]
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

def s19_T : Nat := 16918030148870662856
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ p ∈ s19_Z, SliceProp true s19_R s19_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,9,14],[1,2,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,512,16384]
def s19_QM : List Nat := [2,4,256,1024,4096]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 31 3 5 32 1057 32767 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_d_3 : List (List Nat) := [[w3,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_x_3 := toC16 s19_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_3 : 1 = s19_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 243063168683706538
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,17,21),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,6,[4,2,3,1],true) := mkSlice (w := 1) s20_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (3689348814741910323,6,[4,0,3,2],false) := mkSlice (w := 0) s20_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (1085102592571150095,6,[0,4,1,3],false) := mkSlice (w := 0) s20_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (17361641481138401520,6,[1,0,3,4],false) := mkSlice (w := 4) s20_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s20_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SliceProp true s20_R s20_T (18446462603027742720,4,[2,3,1,0],true) := mkSlice (w := 16) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_7 : SliceProp true s20_R s20_T (14355442858917939,4,[0,4,2],false) := mkSlice (w := 0) s20_B s5_B s5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_Z : List SliceD := [(12297829382473034410,6,[4,2,3,1],true),(3689348814741910323,6,[4,0,3,2],false),(1085102592571150095,6,[0,4,1,3],false),(17361641481138401520,6,[1,0,3,4],false),(14757395258967641292,5,[0,2,3,4],false),(18374966859414961920,5,[0,1,2,4],false),(18446462603027742720,4,[2,3,1,0],true),(14355442858917939,4,[0,4,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_Z_ok : ∀ p ∈ s20_Z, SliceProp true s20_R s20_T p := by
  intro p hp
  simp only [s20_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s20_s_0
  · exact s20_s_1
  · exact s20_s_2
  · exact s20_s_3
  · exact s20_s_4
  · exact s20_s_5
  · exact s20_s_6
  · exact s20_s_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(3,0,3)]),(0,[(0,0,3)]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(2,2,3)]),(0,[(2,2,3),(0,0,1)]),(0,[(0,0,1),(0,2,3)]),(0,[(2,2,3),(2,0,1)]),(0,[(2,0,1),(0,2,3)]),(0,[(3,0,2)]),(0,[(0,0,2)]),(0,[(0,0,2),(0,0,1)]),(0,[(0,2,3)]),(0,[(2,2,3),(0,0,2)]),(0,[(2,2,3),(2,0,2)]),(0,[(1,2,3)]),(0,[(2,2,3),(0,0,1),(0,0,2)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,2),(0,0,1)]),(0,[(1,0,2),(3,3,4)]),(0,[(2,0,2),(1,3,4)]),(1,[]),(1,[(1,0,1)]),(1,[(2,0,1)]),(1,[(0,0,3)]),(1,[(2,0,3)]),(1,[(2,1,2),(0,0,3)]),(1,[(2,1,2),(2,0,3)]),(1,[(0,0,1)]),(1,[(0,0,1),(1,2,4)]),(1,[(3,0,1)]),(1,[(3,0,1),(1,3,4)]),(1,[(3,0,1),(2,3,4)]),(1,[(2,1,2),(2,0,2),(2,0,3)]),(1,[(2,0,3),(1,0,2)]),(1,[(2,0,2),(2,0,3)]),(1,[(0,0,3),(1,1,2)]),(1,[(2,0,3),(1,1,2)]),(1,[(1,1,2),(1,0,2),(2,0,3)]),(2,[]),(2,[(2,0,2)]),(2,[(0,0,3)]),(2,[(2,0,3),(1,2,4)]),(2,[(2,0,3),(1,1,4)]),(2,[(2,0,3),(2,1,4)]),(2,[(0,1,3),(2,0,4)]),(2,[(2,0,1)]),(2,[(2,0,3)]),(2,[(0,0,1)]),(2,[(0,2,3)]),(2,[(3,2,3)]),(2,[(2,0,1),(0,2,3)]),(2,[(1,2,3)]),(2,[(3,2,3),(2,0,4)]),(2,[(2,0,1),(3,2,3)]),(2,[(3,2,3),(0,1,3)]),(2,[(2,1,3),(3,2,3)]),(2,[(2,1,2)]),(2,[(0,1,3)]),(2,[(2,1,3)]),(2,[(2,1,3),(1,2,4)]),(2,[(0,2,3),(2,0,3)]),(2,[(3,2,3),(1,0,4)]),(2,[(1,1,2)]),(2,[(2,1,2),(2,0,4)]),(2,[(1,1,3)]),(2,[(1,1,3),(3,2,4)]),(2,[(1,1,3),(0,2,3)]),(2,[(3,1,3)]),(2,[(1,0,1)]),(2,[(2,1,3),(2,0,4)]),(3,[]),(3,[(3,0,1)]),(3,[(0,1,2)]),(3,[(2,1,2),(1,0,4)]),(3,[(0,2,3),(2,1,4)]),(3,[(2,1,2)]),(3,[(0,1,3)]),(3,[(0,0,2)]),(3,[(3,0,2),(2,1,4)]),(3,[(2,1,3)]),(3,[(1,0,2)]),(3,[(3,0,2)]),(3,[(3,0,2),(0,2,3)]),(3,[(3,2,3),(3,0,2)]),(3,[(3,0,3)]),(3,[(0,2,3)]),(3,[(3,2,3)]),(3,[(3,2,3),(1,0,4)]),(3,[(0,0,2),(1,3,4)]),(3,[(3,2,3),(3,0,2),(2,1,5)]),(3,[(3,0,2),(1,3,4)]),(3,[(3,0,2),(2,3,4)]),(3,[(1,0,3)]),(3,[(1,2,3)]),(3,[(1,2,3),(3,0,4)]),(3,[(2,2,3)]),(4,[]),(4,[(0,1,3)]),(4,[(3,1,3)]),(4,[(3,2,3)]),(4,[(3,1,3),(2,0,4)]),(5,[]),(5,[(0,2,3)]),(5,[(3,2,3)]),(5,[(2,0,3)]),(5,[(2,0,3),(3,2,3)]),(5,[(0,2,3),(1,1,4)]),(5,[(0,0,1)]),(5,[(3,0,1)]),(6,[]),(7,[]),(7,[(0,1,2)]),(7,[(2,1,2)]),(7,[(2,1,2),(2,0,3)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,5,7,11,15,16,17,18,19,20,22,24,25],[0,2,4,6,8,9,10,13,14,21,23,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,32,128,2048,32768,65536,131072,262144,524288,1048576,4194304,16777216,33554432]
def s20_QM : List Nat := [1,4,16,64,256,512,1024,8192,16384,2097152,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 119 119 131071 13 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,16777344]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2199023255551]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_P : List (List Nat) := [[115,101,106,114,25,0,43,75,28,29,7,4,103,3,116,54],[107,83,117,102,108,10,8,57,32,86,109,53,9,50,34,95],[82,13,11,60,52,49,63,39,136,17,88,96,6,15,62,91],[132,81,121,126,79,51,90,120,122,14,124,125,104,59,64,149],[119,123,127,129,135,150,154,162,163,165,44,56,89,61,128,130],[134,87,92,66,151,76,45,84,85,21,69,131,133,38,139,30],[31,155,158,80,67,97,72,111,137,46,16,144,147,148,160,161],[166,168,170,171,70,172,5,98,48,112,138,140,141,142,143,145],[146,152,153,156,159,164,167,169,77,12,173,174,175,191,192,196],[198,199,200,201,202,20,100,47,110,157,99,2,176,181,182,183],[190,194,203,206,207,208,244,24,18,105,78,177,178,179,180,184],[185,186,187,188,189,195,197,204,205,209,212,213,214,215,216,217],[222,223,251,253,257,258,259,260,23,37,118,33,35,36,94,113],[19,1,26,193,210,211,218,219,220,221,225,228,229,230,233,234],[235,236,241,242,243,246,247,248,254,255,256,262,263,264,265,266],[267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282],[283,284,285,42,65,71,93,40,41,73,27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_2 : List (List Nat) := [[w71,w290,w4],[w36,w71,w4],[w36,w291,w4],[w166,w36,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_2 : LevelN true s20_T 2 s20_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_x_2 := toC16 s20_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_2 : 4 = s20_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_3_0 : List (List Nat) := [[w3,w292,w52,w0],[w293,w3,w0,w4],[w36,w30,w12,w4],[w7,w71,w294,w4],[w19,w7,w71,w4],[w9,w36,w30,w4],[w167,w36,w30,w4],[w168,w36,w30,w4],[w36,w137,w30,w4],[w295,w36,w30,w4],[w36,w296,w30,w2],[w166,w36,w30,w2],[w297,w14,w27,w0],[w19,w9,w14,w27],[w169,w27,w2,w0],[w9,w169,w27,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3_0 : LevelN true s20_T 3 s20_d_3_0 := levelStep_fast (nl := 4) (nx := s20_x_2) (decHints s20_P 7 [15987072296726353167]) s20_cfg s20_l_2 s20_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_3_1 : List (List Nat) := [[w9,w298,w27,w0],[w9,w36,w3,w27],[w36,w3,w137,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3_1 : LevelN true s20_T 3 s20_d_3_1 := levelStep_fast (nl := 4) (nx := s20_x_2) (decHints s20_P 0 []) s20_cfg s20_l_2 s20_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_3 : List (List Nat) := (s20_d_3_0 ++ s20_d_3_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := (LevelN_append s20_l_3_0 s20_l_3_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_x_3 := toC16 s20_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_3 : 19 = s20_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_4_0 : List (List Nat) := [[w3,w26,w12,w39,w4],[w9,w3,w26,w39,w4],[w53,w1,w12,w0,w61],[w15,w9,w1,w0,w61],[w299,w3,w1,w2,w4],[w18,w3,w52,w0,w4],[w14,w138,w2,w0,w4],[w19,w9,w7,w18,w3],[w7,w3,w54,w80,w4],[w139,w3,w54,w0,w4],[w7,w3,w54,w72,w4],[w7,w3,w55,w80,w4],[w139,w3,w55,w0,w4],[w7,w3,w55,w72,w4],[w15,w3,w300,w0,w4],[w15,w3,w52,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4_0 : LevelN true s20_T 4 s20_d_4_0 := levelStep_fast (nl := 19) (nx := s20_x_3) (decHints s20_P 4 [28785258477]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_4_1 : List (List Nat) := [[w140,w14,w2,w0,w4],[w15,w19,w9,w7,w3],[w301,w3,w52,w0,w4],[w3,w52,w302,w0,w4],[w303,w3,w52,w0,w4],[w304,w3,w52,w0,w4],[w3,w52,w0,w4,w305],[w306,w3,w52,w0,w4],[w19,w14,w1,w12,w4],[w19,w9,w14,w1,w4],[w19,w7,w30,w12,w4],[w7,w71,w2,w0,w4],[w9,w7,w71,w0,w4],[w7,w71,w0,w4],[w19,w9,w7,w30,w4],[w36,w30,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4_1 : LevelN true s20_T 4 s20_d_4_1 := levelStep_fast (nl := 19) (nx := s20_x_3) (decHints s20_P 30 [14809260034239445772,17856332159141031739,6989463446276173798,3600363525386932221,1088728201231]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_4_2 : List (List Nat) := [[w9,w14,w3,w27,w0],[w14,w27,w2,w0,w106],[w88,w14,w27,w2,w0],[w19,w14,w27,w2,w4],[w14,w27,w12,w0,w4],[w14,w27,w2,w0,w170],[w9,w14,w27,w2,w0],[w9,w14,w27,w0,w4],[w9,w14,w27,w0],[w19,w7,w14,w12,w4],[w19,w9,w7,w14,w4],[w9,w3,w27,w0,w48],[w19,w9,w7,w3,w48],[w36,w3,w27,w2,w4],[w19,w9,w7,w3,w27],[w7,w36,w3,w12,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4_2 : LevelN true s20_T 4 s20_d_4_2 := levelStep_fast (nl := 19) (nx := s20_x_3) (decHints s20_P 21 [3387185970600214575,6766932284319061937,137842090888285]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_4_3 : List (List Nat) := [[w9,w7,w36,w3,w4],[w36,w3,w30,w2,w4],[w36,w3,w307,w2,w4],[w167,w7,w36,w3,w4],[w168,w7,w36,w3,w4],[w308,w171,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4_3 : LevelN true s20_T 4 s20_d_4_3 := levelStep_fast (nl := 19) (nx := s20_x_3) (decHints s20_P 7 [17928846759513021693,172]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_4 : List (List Nat) := ((s20_d_4_0 ++ s20_d_4_1) ++ (s20_d_4_2 ++ s20_d_4_3))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := (LevelN_append (LevelN_append s20_l_4_0 s20_l_4_1) (LevelN_append s20_l_4_2 s20_l_4_3))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_x_4 := toC16 s20_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_4 : 54 = s20_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_0 : List (List Nat) := [[w3,w1,w141,w12,w0,w4],[w9,w3,w1,w141,w0,w4],[w3,w1,w309,w2,w0,w4],[w310,w3,w1,w2,w0,w4],[w142,w3,w1,w12,w0,w4],[w9,w142,w3,w1,w0,w4],[w19,w45,w3,w1,w12,w4],[w19,w9,w45,w3,w1,w4],[w3,w26,w12,w0,w4],[w9,w3,w26,w0,w4],[w3,w26,w2,w39,w4],[w3,w1,w12,w0,w172]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_0 : LevelN true s20_T 5 s20_d_5_0 := levelStep_fast (nl := 54) (nx := s20_x_4) (decHints s20_P 37 [16356563379194753604,12347551841229191964,12356939613202481007,6855267330350422989,4007029926249980]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_1 : List (List Nat) := [[w53,w1,w2,w0,w61,w4],[w15,w1,w2,w0,w61,w4],[w3,w1,w12,w0,w61,w4],[w3,w1,w12,w0,w61],[w9,w3,w1,w0,w61,w4],[w15,w53,w1,w2,w0,w4],[w15,w6,w1,w54,w0,w4],[w15,w6,w1,w55,w0,w4],[w15,w6,w1,w2,w72,w4],[w15,w6,w1,w12,w0,w4],[w15,w6,w9,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_1 : LevelN true s20_T 5 s20_d_5_1 := levelStep_fast (nl := 54) (nx := s20_x_4) (decHints s20_P 28 [15942722810978049405,15525515114853955550,13459792377876961758,919086479824]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_2 : List (List Nat) := [[w15,w6,w1,w2,w39,w4],[w3,w1,w2,w0,w311,w4],[w6,w107,w1,w2,w0,w4],[w312,w3,w1,w2,w0,w4],[w6,w89,w1,w2,w0,w4],[w6,w3,w1,w12,w39,w4],[w6,w9,w3,w1,w39,w4],[w15,w18,w23,w2,w0,w4],[w15,w7,w18,w2,w0,w4],[w89,w18,w1,w2,w0,w4],[w18,w3,w1,w2,w313,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_2 : LevelN true s20_T 5 s20_d_5_2 := levelStep_fast (nl := 54) (nx := s20_x_4) (decHints s20_P 16 [14783968540707001373,89109515]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_3 : List (List Nat) := [[w18,w3,w1,w314,w2,w4],[w53,w18,w1,w2,w0,w4],[w173,w3,w1,w2,w143,w4],[w18,w3,w23,w2,w143,w4],[w315,w18,w3,w2,w0,w4],[w108,w18,w1,w2,w0,w4],[w18,w3,w316,w2,w0,w4],[w174,w144,w3,w1,w2,w4],[w144,w18,w3,w23,w2,w4],[w18,w3,w23,w12,w0,w4],[w9,w18,w3,w23,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_3 : LevelN true s20_T 5 s20_d_5_3 := levelStep_fast (nl := 54) (nx := s20_x_4) (decHints s20_P 17 [1103658302731957505,2174558378766854]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_4 : List (List Nat) := [[w3,w138,w1,w2,w0,w4],[w109,w3,w1,w2,w0,w4],[w14,w18,w1,w2,w0,w4],[w7,w3,w138,w2,w0,w4],[w7,w109,w3,w2,w0,w4],[w7,w14,w18,w2,w0,w4],[w7,w18,w3,w12,w0,w4],[w9,w7,w18,w3,w0,w4],[w7,w18,w3,w2,w39,w4],[w19,w7,w18,w3,w2,w4],[w9,w18,w3,w1,w0,w62]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_4 : LevelN true s20_T 5 s20_d_5_4 := levelStep_fast (nl := 54) (nx := s20_x_4) (decHints s20_P 18 [716088838000178709,10228511280259839153]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_5 : List (List Nat) := [[w19,w9,w18,w3,w1,w0],[w90,w18,w3,w2,w0,w4],[w18,w3,w91,w2,w0,w4],[w3,w1,w145,w54,w0,w4],[w3,w1,w145,w55,w0,w4],[w3,w1,w54,w0,w80,w4],[w3,w1,w54,w72,w0,w4],[w15,w3,w23,w54,w0,w4],[w15,w7,w3,w54,w0,w4],[w3,w1,w55,w0,w80,w4],[w3,w1,w55,w72,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_5 : LevelN true s20_T 5 s20_d_5_5 := levelStep_fast (nl := 54) (nx := s20_x_4) (decHints s20_P 17 [15212906615189342987,2270085859130507513,6437085325812]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_6 : List (List Nat) := [[w15,w3,w23,w55,w0,w4],[w15,w7,w3,w55,w0,w4],[w15,w7,w3,w2,w80,w4],[w15,w139,w3,w2,w0,w4],[w15,w7,w3,w2,w72,w4],[w15,w3,w23,w12,w0,w4],[w15,w9,w3,w23,w0,w4],[w140,w3,w1,w2,w0,w4],[w15,w14,w1,w2,w0,w4],[w7,w140,w3,w2,w0,w4],[w146,w7,w3,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_6 : LevelN true s20_T 5 s20_d_5_6 := levelStep_fast (nl := 54) (nx := s20_x_4) (decHints s20_P 33 [17802550389979033468,14005492185264418881,13164037196243292663,2645499887385371644,4]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_7 : List (List Nat) := [[w15,w7,w14,w2,w0,w4],[w15,w7,w3,w12,w0,w4],[w15,w9,w7,w3,w0,w4],[w15,w7,w3,w2,w39,w4],[w15,w19,w7,w3,w2,w4],[w15,w19,w9,w3,w1,w0],[w15,w3,w91,w2,w0,w4],[w3,w52,w0,w4],[w88,w3,w1,w2,w0,w4],[w14,w3,w1,w12,w0,w4],[w9,w14,w3,w1,w0,w4],[w19,w14,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_7 : LevelN true s20_T 5 s20_d_5_7 := levelStep_fast (nl := 54) (nx := s20_x_4) (decHints s20_P 56 [13452502761491994895,7061022681230717877,854713047329980943,4599005417161215327,13560271354926674687,1012224651458576339,17562964580457572411,46981501923778]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_8 : List (List Nat) := [[w109,w14,w1,w2,w0,w4],[w14,w1,w2,w0,w4,w106],[w146,w14,w1,w2,w0,w4],[w88,w14,w1,w2,w0,w4],[w14,w1,w12,w0,w4],[w9,w14,w1,w0,w4],[w19,w14,w1,w2,w4],[w175,w3,w1,w2,w0,w4],[w9,w3,w1,w0,w48],[w176,w3,w1,w2,w0,w4],[w3,w1,w27,w12,w0,w4],[w9,w3,w1,w27,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_8 : LevelN true s20_T 5 s20_d_5_8 := levelStep_fast (nl := 54) (nx := s20_x_4) (decHints s20_P 67 [14657811200722276353,17595506275512225343,4274756866555235138,3443964344125535055,12805193253498040756,11457455479828972535,5497773588650979331,2176578027931353647,878085718799]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_9 : List (List Nat) := [[w9,w3,w1,w27,w0],[w19,w7,w3,w1,w12,w4],[w19,w9,w7,w3,w1,w4],[w7,w30,w12,w2,w0,w4],[w7,w30,w12,w0,w4],[w7,w30,w2,w0,w4,w170],[w9,w7,w30,w2,w0,w4],[w9,w7,w30,w0,w4],[w19,w7,w30,w2,w4],[w14,w3,w27,w2,w0,w4],[w7,w3,w2,w0,w4,w106],[w7,w88,w3,w2,w0,w4],[w7,w14,w3,w12,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_9 : LevelN true s20_T 5 s20_d_5_9 := levelStep_fast (nl := 54) (nx := s20_x_4) (decHints s20_P 74 [14707379572820413965,18213405686886829516,9365270316550582657,4299673187441036495,9364478568648324175,13267362586879306667,8870714114133636795,17203997558386062351,12799390646667265266,3138520756]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_10 : List (List Nat) := [[w9,w7,w14,w3,w0,w4],[w19,w7,w14,w3,w2,w4],[w14,w27,w2,w0,w4],[w7,w109,w14,w2,w0,w4],[w7,w14,w2,w0,w4,w106],[w146,w7,w14,w2,w0,w4],[w7,w88,w14,w2,w0,w4],[w7,w14,w12,w0,w4],[w9,w7,w14,w0,w4],[w19,w7,w14,w2,w4],[w3,w27,w2,w0,w4,w48],[w7,w175,w3,w2,w0,w4],[w7,w3,w12,w0,w4,w48],[w9,w7,w3,w0,w4,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_10 : LevelN true s20_T 5 s20_d_5_10 := levelStep_fast (nl := 54) (nx := s20_x_4) (decHints s20_P 93 [13208887259937972139,5720399530704242358,12750218950469477880,1126018429172903951,13507696132842370745,3425905558086732731,14636253709877034166,1016497353922423755,16205064437702653743,4554259690048585409,4259082032505746452,11317400457224698056,252]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_11 : List (List Nat) := [[w9,w7,w3,w0,w48],[w7,w3,w317,w0,w4,w48],[w318,w7,w3,w0,w4,w48],[w19,w7,w3,w2,w4,w48],[w176,w7,w3,w2,w0,w4],[w19,w7,w3,w27,w2,w4],[w7,w3,w27,w12,w0,w4],[w9,w7,w3,w27,w0,w4],[w9,w7,w3,w27,w0],[w7,w3,w12,w39,w4],[w19,w7,w3,w12,w4],[w9,w7,w3,w39,w4],[w19,w9,w7,w3,w4],[w7,w36,w3,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_11 : LevelN true s20_T 5 s20_d_5_11 := levelStep_fast (nl := 54) (nx := s20_x_4) (decHints s20_P 125 [2518126935126257228,7731708389914054413,8897735499021302587,5693390560680755452,15620844150859034698,1115763079908619184,10516153296152027358,13695181264430352719,17429977851593028531,13314248118203948889,14069039567359136757,1090141724472230120,13819772540372367282,14470012577605465337,14474023642540753144,14191089407775146541,17671918796404663536,180]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_12 : List (List Nat) := [[w107,w3,w1,w12,w0,w4],[w9,w107,w3,w1,w0,w4],[w89,w3,w1,w12,w0,w4],[w9,w89,w3,w1,w0,w4],[w53,w3,w1,w12,w0,w4],[w53,w1,w12,w0,w4],[w110,w3,w1,w12,w0,w4],[w90,w3,w12,w0,w4],[w171,w3,w1,w0,w4],[w111,w3,w1,w12,w0,w4],[w3,w1,w319,w0,w4],[w108,w3,w1,w12,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_12 : LevelN true s20_T 5 s20_d_5_12 := levelStep_fast (nl := 54) (nx := s20_x_4) (decHints s20_P 30 [12410578810963824365,4125047375661711261,1023924285367876366,862362523]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_13 : List (List Nat) := [[w3,w91,w12,w0,w4],[w53,w9,w3,w1,w0,w4],[w53,w9,w1,w0,w4],[w9,w110,w3,w1,w0,w4],[w9,w90,w3,w0,w4],[w9,w111,w3,w1,w0,w4],[w9,w108,w3,w1,w0,w4],[w9,w3,w91,w0,w4],[w110,w3,w1,w2,w39,w4],[w90,w3,w2,w39,w4],[w320,w3,w1,w2,w4],[w19,w111,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_13 : LevelN true s20_T 5 s20_d_5_13 := levelStep_fast (nl := 54) (nx := s20_x_4) (decHints s20_P 40 [8210923841932817167,15417993862219747023,14606180741528550751,3528323407339990839,2535540616410415887,818]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5 : List (List Nat) := (((s20_d_5_0 ++ (s20_d_5_1 ++ s20_d_5_2)) ++ ((s20_d_5_3 ++ s20_d_5_4) ++ (s20_d_5_5 ++ s20_d_5_6))) ++ ((s20_d_5_7 ++ (s20_d_5_8 ++ s20_d_5_9)) ++ ((s20_d_5_10 ++ s20_d_5_11) ++ (s20_d_5_12 ++ s20_d_5_13))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := (LevelN_append (LevelN_append (LevelN_append s20_l_5_0 (LevelN_append s20_l_5_1 s20_l_5_2)) (LevelN_append (LevelN_append s20_l_5_3 s20_l_5_4) (LevelN_append s20_l_5_5 s20_l_5_6))) (LevelN_append (LevelN_append s20_l_5_7 (LevelN_append s20_l_5_8 s20_l_5_9)) (LevelN_append (LevelN_append s20_l_5_10 s20_l_5_11) (LevelN_append s20_l_5_12 s20_l_5_13))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_x_5 := toC16 s20_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_5 : 167 = s20_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_0 : List (List Nat) := [[w3,w1,w2,w0,w4,w321],[w3,w1,w141,w2,w0,w4],[w21,w3,w1,w12,w0,w4],[w9,w21,w3,w1,w0,w4],[w21,w3,w1,w2,w0,w4,w62],[w19,w21,w3,w1,w2,w0,w4],[w3,w1,w2,w0,w4,w322],[w142,w3,w1,w2,w0,w4],[w45,w3,w1,w12,w0,w4],[w9,w45,w3,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_0 : LevelN true s20_T 6 s20_d_6_0 := levelStep_fast (nl := 167) (nx := s20_x_5) (decHints s20_P 258 [1702213261578221215,7161626197920845331,4688865352426665831,18227551209894901061,5832460730744922337,13182316550828505293,13281382725974537656,17363831272764403938,11105607996391159563,12803980826525104671,1012074972160963001,17386094826186576313,1089942659098353648,4845878856121577473,519997958548173121,2689227536785952995,2089760547702980884,9418627777777565725,12877675876634364811,3124138231821710258,12734806710585260831,5695880314635092211,10498375665876447741,11172036482740980491,2366536459]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_1 : List (List Nat) := [[w19,w45,w3,w1,w2,w4],[w3,w26,w2,w0,w4],[w3,w1,w2,w0,w4,w172],[w3,w1,w2,w0,w61,w4],[w15,w6,w1,w2,w0,w4],[w6,w3,w1,w2,w0,w4,w81],[w6,w63,w3,w1,w2,w0,w4],[w6,w3,w1,w12,w0,w4],[w6,w9,w3,w1,w0,w4],[w6,w3,w1,w2,w39,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_1 : LevelN true s20_T 6 s20_d_6_1 := levelStep_fast (nl := 167) (nx := s20_x_5) (decHints s20_P 257 [1095219280424883458,1290877374207760592,16353100340772344878,2531013087192348431,2473408848902105103,7161625141210715156,2676586449720522599,15052935409112106242,3446370163253920293,16308187983339540977,17581260201582792129,14037649348992630704,360217282828285266,3814850433955197263,2616329734894473279,13094263586510820369,7699702394083045624,17704567073589111595,6605983693229334290,15399419949823761963,8660284607353319610,11176581814522809243,17345912154113117081,16193168227414289794,2317579469522146545,361695495411892464,9609668261639877]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_2 : List (List Nat) := [[w15,w18,w1,w2,w0,w4],[w18,w3,w1,w323,w2,w0,w4],[w324,w18,w3,w1,w2,w0,w4],[w173,w18,w3,w1,w2,w0,w4],[w18,w3,w1,w2,w0,w143,w4],[w174,w18,w3,w1,w2,w0,w4],[w144,w18,w3,w1,w2,w0,w4],[w18,w3,w23,w2,w0,w4],[w18,w3,w1,w2,w0,w8,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_2 : LevelN true s20_T 6 s20_d_6_2 := levelStep_fast (nl := 167) (nx := s20_x_5) (decHints s20_P 86 [6899429703758852325,2252958369202520309,1093724927997994233,5693221729265185243,5724902429915741624,3742530044635303353,886573283212850239,4895661855542631516,17127686427326159872,76790974681701280,10]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_3 : List (List Nat) := [[w7,w18,w3,w1,w2,w0,w4],[w7,w18,w3,w2,w0,w4],[w18,w3,w1,w2,w0,w4,w81],[w63,w18,w3,w1,w2,w0,w4],[w18,w3,w1,w12,w0,w4],[w9,w18,w3,w1,w0,w4],[w18,w3,w1,w2,w39,w0,w4],[w18,w3,w1,w2,w0,w4,w62],[w92,w18,w3,w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_3 : LevelN true s20_T 6 s20_d_6_3 := levelStep_fast (nl := 167) (nx := s20_x_5) (decHints s20_P 122 [4689465427505554673,15836057496905380315,2327071741042102061,17888143765218126338,4994893980291256227,8541279794581574133,11244972853526477671,8357572173802189611,3142506535744637852,8906883643082914099,6882622896606481931,7832029142317012464,11242657507533191743,248149393261]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_4 : List (List Nat) := [[w19,w18,w3,w1,w2,w0,w4],[w15,w3,w1,w145,w2,w0,w4],[w15,w3,w1,w54,w0,w4],[w15,w3,w1,w55,w0,w4],[w15,w3,w1,w2,w0,w80,w4],[w15,w3,w1,w2,w72,w0,w4],[w15,w3,w23,w2,w0,w4],[w15,w3,w1,w2,w0,w8,w4],[w15,w7,w3,w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_4 : LevelN true s20_T 6 s20_d_6_4 := levelStep_fast (nl := 167) (nx := s20_x_5) (decHints s20_P 152 [17306683004490679634,12909552385737711604,9166562683195064112,3389816072163192627,12746109381745095485,9166844162466807602,17578308776429453108,3999029286475606835,18425909437345511411,3685491675443969159,14136026228262632901,7489738807861593027,4336152922847972364,2035908175078043871,2734744671333657884,11534053035203490655,165484476071381489,3958517]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_5 : List (List Nat) := [[w15,w7,w3,w2,w0,w4],[w15,w63,w3,w1,w2,w0,w4],[w15,w3,w1,w12,w0,w4],[w15,w9,w3,w1,w0,w4],[w15,w3,w1,w2,w39,w0,w4],[w15,w19,w3,w1,w2,w0,w4],[w7,w3,w2,w0,w4],[w3,w23,w12,w0,w4],[w9,w3,w23,w0,w4],[w3,w1,w12,w0,w8,w4],[w9,w3,w1,w0,w8,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_5 : LevelN true s20_T 6 s20_d_6_5 := levelStep_fast (nl := 167) (nx := s20_x_5) (decHints s20_P 260 [8019690543206344689,17315016170968889012,13254350990530896519,11601196405256826172,17897153145215512810,10030276278468154374,14065783265448608643,14034108361942938290,3153068613521319410,3709622161499697331,12912188516163395339,13661092663898606384,14366242008687910205,12954445309957358806,2166482651007911423,3335793080008581610,13889602750551032555,13903110891952521409,10123823743798239004,6574010674612554558,6655331086012013371,10937414735454651369,17855945125452872572,13382360435992919093,16717910166862018999,141302595649767601,10030426058111094815,2292886166486252831,10498146965308275584,1960046170560129819]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_6 : List (List Nat) := [[w14,w3,w1,w2,w0,w4],[w14,w1,w2,w0,w4],[w3,w1,w2,w0,w4,w48],[w3,w1,w27,w2,w0,w4],[w7,w3,w1,w12,w0,w4],[w9,w7,w3,w1,w0,w4],[w19,w7,w3,w1,w2,w4],[w7,w30,w2,w0,w4],[w7,w14,w3,w2,w0,w4],[w7,w14,w2,w0,w4],[w7,w3,w2,w0,w4,w48],[w7,w3,w27,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_6 : LevelN true s20_T 6 s20_d_6_6 := levelStep_fast (nl := 167) (nx := s20_x_5) (decHints s20_P 445 [4995731644508673297,14627975134178393615,1902483131057874618,1904751542010970368,9159772671007567918,1225509028799420926,647588022569676304,17478239263084235627,1387637760777860408,8518075955010539028,1379267191877170038,4675094553183711489,4766048062437986320,1053800466147483409,10342227032904612016,3714212283807074480,5441677365413121183,10716518220711899368,16974329469256175419,1949507899751709035,3580837693964745071,13455042637251425423,1986563425874909873,163271034813190011,18356728302971547422,1081161915817525264,16214051165448394993,1004830614049799841,1006588799381118734,11608610433589620542,5409151842042425626,1006061120073198443,12014138766944132990,12626680173379776992,207564781296922372,16198158595486577377,18306568302112935409,13166185322557534431,5481332589426570940,1007521105266479121,12631555352094440031,13165352054900378363,8714994056797484724,3094783453978436612,17373602102482245295,13165909275094940259,15776413108214580228,9867915627164798221]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_7 : List (List Nat) := [[w7,w3,w12,w0,w4],[w9,w7,w3,w0,w4],[w7,w3,w2,w39,w4],[w19,w7,w3,w2,w4],[w107,w3,w1,w2,w0,w4],[w3,w1,w12,w0,w4,w81],[w9,w3,w1,w0,w4,w81],[w19,w3,w1,w2,w0,w4,w81],[w89,w3,w1,w2,w0,w4],[w63,w3,w1,w12,w0,w4],[w9,w63,w3,w1,w0,w4],[w63,w3,w1,w2,w0,w4,w62]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_7 : LevelN true s20_T 6 s20_d_6_7 := levelStep_fast (nl := 167) (nx := s20_x_5) (decHints s20_P 320 [13235862682791295883,15778566557607560164,13500590173192960843,16951069315442652991,7757720510342467387,16981925941413112811,1949579163197991915,1051783249559334827,18086085687470960411,7348388325609941883,14481808085130116011,17506071460572056032,18388096071423424031,2276835758378528629,2158036455494983926,6552767139269829200,10306363540020922799,6912168903352174792,10375322658349305544,5774184782108905756,15786014168788833604,3512556955184771547,4039228087740854963,3869493375462750511,17551365780173464307,4115041783841260450,17312175184265558286,8525618733191642128,4674473927693705319,16283080377635955188,17488243385179042108,4290623724294910763,4051141281621520616,2274565336817177119,12804635061161499522,10633483721058529721,1233225073411]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_8 : List (List Nat) := [[w19,w63,w3,w1,w2,w0,w4],[w3,w1,w12,w39,w0,w4],[w3,w1,w12,w0,w4,w62],[w92,w3,w1,w12,w0,w4],[w19,w3,w1,w12,w0,w4],[w9,w3,w1,w39,w0,w4],[w9,w3,w1,w0,w4,w62],[w92,w9,w3,w1,w0,w4],[w19,w9,w3,w1,w0,w4],[w53,w3,w1,w2,w0,w4],[w53,w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_8 : LevelN true s20_T 6 s20_d_6_8 := levelStep_fast (nl := 167) (nx := s20_x_5) (decHints s20_P 318 [3115084731230786625,4263602574503914299,13297867270742004031,1026106541854548920,13788671153220039613,9634817121753150262,2251552955935961987,12818295733643427647,13813370753400815410,18099792139929206074,12923939203028040626,14697697188955468469,4421183978657569675,6410229462814011407,6572358040619224923,15266037076059741139,13797863710300092339,8870844115394736318,12914552253569535774,17565151192319771641,13380391579289673643,933119456129000185,10086760373766120347,4310951013332758707,4014875174126990835,14919030952929212851,4150543917430578066,13320464356507113907,11198475049531020793,4612701115640499343,168076111454364689,12750218777164819486,16202813185578556524,7852903406935595713,15402218370891788252,2065543322313]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_9 : List (List Nat) := [[w3,w1,w2,w39,w4,w62],[w110,w3,w1,w2,w0,w4],[w90,w3,w2,w0,w4],[w111,w3,w1,w2,w0,w4],[w92,w19,w3,w1,w2,w4],[w108,w3,w1,w2,w0,w4],[w3,w91,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_9 : LevelN true s20_T 6 s20_d_6_9 := levelStep_fast (nl := 167) (nx := s20_x_5) (decHints s20_P 172 [2537161701676338944,7210615818723205150,2536130442564884087,1472134250114280434,18401665167476528142,2174551644680872664,17441596241249827135,465951111760699996,13763056665272406101,14931349365920374009,1243592607211250439,1004396197442910052,13542924237548952996,17807170198879212239,8031884539266720454,17429526579361623580,14947995885881835312,7715]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6 : List (List Nat) := (((s20_d_6_0 ++ s20_d_6_1) ++ (s20_d_6_2 ++ (s20_d_6_3 ++ s20_d_6_4))) ++ ((s20_d_6_5 ++ s20_d_6_6) ++ (s20_d_6_7 ++ (s20_d_6_8 ++ s20_d_6_9))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := (LevelN_append (LevelN_append (LevelN_append s20_l_6_0 s20_l_6_1) (LevelN_append s20_l_6_2 (LevelN_append s20_l_6_3 s20_l_6_4))) (LevelN_append (LevelN_append s20_l_6_5 s20_l_6_6) (LevelN_append s20_l_6_7 (LevelN_append s20_l_6_8 s20_l_6_9))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_x_6 := toC16 s20_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_6 : 100 = s20_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_7_0 : List (List Nat) := [[w21,w3,w1,w2,w0,w4],[w45,w3,w1,w2,w0,w4],[w6,w3,w1,w2,w0,w4],[w18,w3,w1,w2,w0,w4],[w15,w3,w1,w2,w0,w4],[w3,w23,w2,w0,w4],[w3,w1,w2,w0,w8,w4],[w7,w3,w1,w2,w0,w4],[w7,w3,w2,w0,w4],[w3,w1,w2,w0,w4,w81],[w63,w3,w1,w2,w0,w4],[w3,w1,w12,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7_0 : LevelN true s20_T 7 s20_d_7_0 := levelStep_fast (nl := 100) (nx := s20_x_6) (decHints s20_P 668 [1015024153940583749,14775770581853802002,1361237056710174021,11671042215124115952,6904124816385769231,8102081557903196242,10164061473681237344,2657161429897259493,5742649517513842434,2676687330445636093,2748394382710215204,16285844056218937127,5850015741294695888,17316886192013214448,3435546117294645904,5994099664250655480,11262852946624574683,5693200194685728470,17302800100050878243,5754365415150802226,1142578339666138101,11271837436970401210,18090806831735035471,17597027150726713186,10735490122943377778,4895472594841269111,17718617092552454706,14708541077677102354,16209521927993410243,14708524063701321023,5747142013815144946,3246002727074100220,15056331039567785308,13844630286005298221,144220037024904432,15491573301236407874,8004010403599225314,4545329934644520189,17804443560412585546,8057485227799437057,1156879823273070145,1447890233764959550,17357170133060490772,4905564466490433831,1126532135166851659,16434448751425283246,12857577933666051091,5112150726964851902,2211663196112322465,11869376556827731019,744213520259877611,8064623032975798306,3395225244924010245,2280493381990721017,5875492883934088965,4701266934099103969,7420013577570021396,7021500366105227059,2513291466993856881,4704993964242899172,63368022134452577,2238849899446932708,18311515072322477838,1027117864203460532,2257977003189670384,17327019462005563889,13190795242931140741,7112942117088050626,10948936245542451262,17969208471353583352,3623649142]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_7_1 : List (List Nat) := [[w9,w3,w1,w0,w4],[w3,w1,w2,w39,w0,w4],[w3,w1,w2,w0,w4,w62],[w92,w3,w1,w2,w0,w4],[w19,w3,w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7_1 : LevelN true s20_T 7 s20_d_7_1 := levelStep_fast (nl := 100) (nx := s20_x_6) (decHints s20_P 312 [3598584806424603623,13569076799173635851,10767885677525753744,12031770504946752127,16171508634560106111,22704848976760912,7814861130409393954,144678207823561440,506099731248865038,8051659593282211874,17303393783242690056,18176444529409134515,10316408861358154419,3395446108867929376,4760940609298182206,3994677415683617298,2749208042878780403,14080221216122663,3747330259046827317,16288963911753363462,16499887096873295360,2585317919383552544,9201681017494244866,10312715425920971580,1307209989066395171,2821265628741053343,15121892367172382246,17428472191096136148,5112679299158121859,13970876261068715506,4480658651128649723,911]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_7 : List (List Nat) := (s20_d_7_0 ++ s20_d_7_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := (LevelN_append s20_l_7_0 s20_l_7_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_x_7 := toC16 s20_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_7 : 17 = s20_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_8 : List (List Nat) := [[w3,w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_8 : LevelN true s20_T 8 s20_d_8 := levelStep_fast (nl := 17) (nx := s20_x_7) (decHints s20_P 44 [6329190626333364052,1152154351597319645,7498285706210413888,17712709520249022311,2431983378]) s20_cfg s20_l_7 s20_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_x_8 := toC16 s20_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_8 : 1 = s20_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 9 := lowSearch s20_B s20_l_8 (by decide +kernel)

def s21_T : Nat := 2170205185142300190
def s21_R : List Nat := [0,1,2]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s21_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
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
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,4],[0,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,16]
def s21_QM : List Nat := [1,32,64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 7 3 3 8 73 511 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_3 : List (List Nat) := [[w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [736]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_x_3 := toC16 s21_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_n_3 : 1 = s21_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 13744632839234567870
def s22_R : List Nat := [0,1,2]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s22_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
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
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,4,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,16,128]
def s22_QM : List Nat := [1,64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 3 4 2 4 85 255 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_d_3 : List (List Nat) := [[w3,w1,w2]]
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

def s23_T : Nat := 11140386617063807642
def s23_R : List Nat := [0,1,2]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s23_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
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
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,4,7],[0,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,16,128]
def s23_QM : List Nat := [1,32,64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 7 3 3 8 73 511 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_3 : List (List Nat) := [[w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [736]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_x_3 := toC16 s23_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_n_3 : 1 = s23_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 259523888547496858
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,4,[2,3,1],false) := mkSlice (w := 0) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s24_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (17361641481138401520,4,[3,0,1],true) := mkSlice (w := 4) s24_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s24_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s24_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s24_B s6_B s6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_Z : List SliceD := [(6148914691236517205,4,[2,3,1],false),(3689348814741910323,4,[0,3,2],false),(17361641481138401520,4,[3,0,1],true),(71777214294589695,4,[0,1,2],false),(12297829382473034410,3,[3,2,1],true),(1085102592571150095,3,[0,3,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_Z_ok : ∀ p ∈ s24_Z, SliceProp true s24_R s24_T p := by
  intro p hp
  simp only [s24_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s24_s_0
  · exact s24_s_1
  · exact s24_s_2
  · exact s24_s_3
  · exact s24_s_4
  · exact s24_s_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(2,0,2),(2,1,2)]),(0,[(2,1,2)]),(0,[(1,1,2)]),(0,[(1,0,2),(1,1,2)]),(1,[]),(1,[(1,0,1)]),(1,[(2,0,1)]),(2,[]),(2,[(1,0,1)]),(2,[(3,0,2),(1,0,1)]),(2,[(3,0,1)]),(2,[(3,0,1),(1,0,2)]),(2,[(1,0,2)]),(2,[(3,0,2)]),(3,[]),(3,[(1,1,2)]),(3,[(3,1,2)]),(4,[]),(5,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,4,7,8,9],[0,2,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,16,128,256,512]
def s24_QM : List Nat := [1,4,32,64,1024,2048,4096,8192,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 22 22 1023 6 10 1024 1127000493261825 1152921504606846975 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_P : List (List Nat) := [[7,0,17,10,20,8,21,9,2,19,1,11,26,18,25,22],[23,24,13,5,15,28,29,30,3,12,4,6,16,27,31,33],[34,35,36,37,14,32,38,39,40,41]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_d_3 : List (List Nat) := [[w13,w29,w3,w0],[w1,w2,w43,w5],[w13,w1,w43,w5],[w13,w29,w0,w5],[w6,w11,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 6 [942039362523]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_x_3 := toC16 s24_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_n_3 : 5 = s24_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_d_4_0 : List (List Nat) := [[w42,w3,w1,w2,w0],[w3,w1,w86,w2,w0],[w3,w1,w2,w0,w66],[w3,w1,w11,w0,w5],[w13,w3,w1,w0,w5],[w29,w3,w1,w2,w0],[w1,w11,w0,w5],[w13,w1,w2,w0,w5],[w13,w1,w0,w5],[w29,w1,w2,w0,w5],[w1,w17,w2,w0,w5],[w6,w1,w11,w0],[w6,w13,w1,w2,w0],[w6,w13,w1,w0],[w6,w1,w2,w8],[w3,w11,w0,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4_0 : LevelN true s24_T 4 s24_d_4_0 := levelStep_fast (nl := 5) (nx := s24_x_3) (decHints s24_P 87 [12764521137389700673,795745507548550335,16543609341395229610,6555925706948457873,1047504139827509176,10036474876734711733,12736937044089092551,1625928114]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_d_4_1 : List (List Nat) := [[w3,w1,w2,w0,w43],[w13,w3,w325,w1,w0],[w13,w3,w1,w0,w43],[w3,w1,w79,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4_1 : LevelN true s24_T 4 s24_d_4_1 := levelStep_fast (nl := 5) (nx := s24_x_3) (decHints s24_P 11 [27876378330471515]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_d_4 : List (List Nat) := (s24_d_4_0 ++ s24_d_4_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := (LevelN_append s24_l_4_0 s24_l_4_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_x_4 := toC16 s24_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_n_4 : 20 = s24_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_d_5 : List (List Nat) := [[w3,w1,w22,w2,w0],[w41,w3,w1,w2,w0],[w3,w1,w2,w0,w5],[w1,w2,w0,w5],[w6,w1,w2,w0],[w3,w1,w11,w0],[w13,w3,w1,w2,w0],[w13,w3,w1,w0],[w3,w1,w2,w0,w8],[w33,w3,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 20) (nx := s24_x_4) (decHints s24_P 210 [4843058509748699361,12831041602263862082,1446805781093749318,369774221811651604,6534922144809626628,16301979871526177723,5511124660948060865,3593958435309667783,216220390395197982,16154768181969160384,26101732642044960,607077985934172211,10138086675334415875,4718691255237609836,7161288754211696705,1022887676069810179,238183202]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_x_5 := toC16 s24_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_n_5 : 10 = s24_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_d_6 : List (List Nat) := [[w3,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 10) (nx := s24_x_5) (decHints s24_P 28 [1420517737201931441,914437067516346907,3392290]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_x_6 := toC16 s24_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_n_6 : 1 = s24_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 7 := lowSearch s24_B s24_l_6 (by decide +kernel)

def s25_T : Nat := 4331852476146636
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,8,12),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (6148914691236517205,7,[1,2,3,4],false) := mkSlice (w := 0) s25_B s24_B s24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_Z : List SliceD := [(6148914691236517205,7,[1,2,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_Z_ok : ∀ p ∈ s25_Z, SliceProp true s25_R s25_T p := by
  intro p hp
  simp only [s25_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s25_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[7,9,13,14,17,18],[5,10,11,12,15,21,23,25,26,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [128,512,8192,16384,131072,262144]
def s25_QM : List Nat := [32,1024,2048,4096,32768,2097152,8388608,33554432,67108864,1073741824]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_d_7 : List (List Nat) := [[w3,w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [126944]) s25_cfg (LevelN_nil true s25_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_x_7 := toC16 s25_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_n_7 : 1 = s25_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 259801102916714426
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (18446462603027742720,7,[0,1,2,3],false) := mkSlice (w := 16) s26_B s24_B s24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_Z : List SliceD := [(18446462603027742720,7,[0,1,2,3],false)]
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
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[4,5,7,11,14,19,20,25],[0,6,18,21,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [16,32,128,2048,16384,524288,1048576,33554432]
def s26_QM : List Nat := [1,64,262144,2097152,134217728,268435456,536870912,1073741824]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_d_7 : List (List Nat) := [[w3,w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [110560]) s26_cfg (LevelN_nil true s26_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_x_7 := toC16 s26_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_n_7 : 1 = s26_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T : Nat := 16765468383585691818
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s27_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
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
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,7,11,13,14],[0,2,4,6,8,9,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,128,2048,8192,16384]
def s27_QM : List Nat := [1,4,16,64,256,512,1024,4096]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 255 5 8 256 4311810305 1099511627775 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_d_3 : List (List Nat) := [[w3,w1,w164,w0],[w326,w3,w1,w0],[w327,w3,w1,w2],[w3,w1,w328,w0],[w329,w3,w1,w0],[w3,w1,w330,w2],[w3,w85,w2,w0],[w73,w3,w2,w0],[w331,w3,w1,w2],[w3,w129,w2,w0],[w130,w3,w2,w0],[w3,w1,w2,w332],[w3,w28,w11,w0],[w3,w1,w2,w333],[w3,w1,w165,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_x_3 := toC16 s27_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_n_3 : 15 = s27_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_d_4 : List (List Nat) := [[w31,w3,w1,w2,w0],[w3,w1,w22,w2,w0],[w21,w3,w1,w2,w0],[w35,w3,w1,w2,w0],[w32,w3,w1,w2,w0],[w3,w1,w2,w70,w0],[w47,w3,w1,w2,w0],[w41,w3,w1,w2,w0],[w3,w28,w1,w2,w0],[w3,w1,w2,w11,w0],[w24,w3,w1,w2,w0],[w13,w3,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 15) (nx := s27_x_3) (decHints s27_P 22 [12734649805944664097,82479212604161]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_x_4 := toC16 s27_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_n_4 : 12 = s27_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_d_5 : List (List Nat) := [[w3,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 12) (nx := s27_x_4) (decHints s27_P 16 [12734651289873761057,40449]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_x_5 := toC16 s27_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_n_5 : 1 = s27_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 16764873917162114048
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,18,19),(1,8,10),(2,17,21),(3,2,10),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (18374966859414961920,6,[1,0,2,4],false) := mkSlice (w := 8) s28_B s27_B s27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_Z : List SliceD := [(18374966859414961920,6,[1,0,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_Z_ok : ∀ p ∈ s28_Z, SliceProp true s28_R s28_T p := by
  intro p hp
  simp only [s28_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s28_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[10,15,19,21,29,30],[2,5,7,13,17,18,22,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [1024,32768,524288,2097152,536870912,1073741824]
def s28_QM : List Nat := [4,32,128,8192,131072,262144,4194304,67108864,268435456]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 511 6 9 512 35253226045953 18014398509481983 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_6 : List (List Nat) := [[w3,w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [118752]) s28_cfg (LevelN_nil true s28_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_x_6 := toC16 s28_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_n_6 : 1 = s28_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T : Nat := 1079455427835133694
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,18,26),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s29_B s15_B s15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_Z_ok : ∀ p ∈ s29_Z, SliceProp true s29_R s29_T p := by
  intro p hp
  simp only [s29_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s29_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[2,9,12,15,19,21,22,26,27],[0,8,18,24,28,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [4,512,4096,32768,524288,2097152,4194304,67108864,134217728]
def s29_QM : List Nat := [1,256,262144,16777216,268435456,536870912,2147483648]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_6 : List (List Nat) := [[w3,w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [126944]) s29_cfg (LevelN_nil true s29_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_x_6 := toC16 s29_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_n_6 : 1 = s29_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_l_6 (by decide +kernel)

def s30_T : Nat := 241509215155913562
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s30_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s30_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s30_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (14355442858917939,3,[0,2],false) := mkSlice (w := 0) s30_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false),(3689348814741910323,4,[0,3,2],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,3,[0,3,1],false),(14355442858917939,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_Z_ok : ∀ p ∈ s30_Z, SliceProp true s30_R s30_T p := by
  intro p hp
  simp only [s30_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact s30_s_0
  · exact s30_s_1
  · exact s30_s_2
  · exact s30_s_3
  · exact s30_s_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[3,4,8,9],[2,5,7,10,11,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [8,16,256,512]
def s30_QM : List Nat := [4,32,128,1024,2048,4096]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 5 5 63 4 6 64 266305 16777215 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_P : List (List Nat) := [[0,1,4,2,3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_d_5 : List (List Nat) := [[w3,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 15 [2609239159983843296,36]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_x_5 := toC16 s30_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_n_5 : 1 = s30_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_l_5 (by decide +kernel)

def s31_T : Nat := 17854342262386286
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (17361641481138401520,6,[0,3,1,4],false) := mkSlice (w := 4) s31_B s30_B s30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_Z : List SliceD := [(17361641481138401520,6,[0,3,1,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_Z_ok : ∀ p ∈ s31_Z, SliceProp true s31_R s31_T p := by
  intro p hp
  simp only [s31_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s31_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[6,9,10,11,18,21],[7,8,15,22,23,25,26,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [64,512,1024,2048,262144,2097152]
def s31_QM : List Nat := [128,256,32768,4194304,8388608,33554432,67108864,536870912]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 255 6 8 256 1103823438081 281474976710655 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_d_6 : List (List Nat) := [[w3,w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [118752]) s31_cfg (LevelN_nil true s31_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_x_6 := toC16 s31_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_n_6 : 1 = s31_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 7 := lowSearch s31_B s31_l_6 (by decide +kernel)

def s32_T : Nat := 3310196235703430640
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (1229782938247303441,3,[2,3],false) := mkSlice (w := 0) s32_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_Z : List SliceD := [(1229782938247303441,3,[2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_Z_ok : ∀ p ∈ s32_Z, SliceProp true s32_R s32_T p := by
  intro p hp
  simp only [s32_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s32_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[7,8,11,13],[0,3,9,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [128,256,2048,8192]
def s32_QM : List Nat := [1,8,512,4096,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 31 4 5 32 33825 1048575 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_d_4 : List (List Nat) := [[w3,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [1760]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_x_4 := toC16 s32_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_n_4 : 1 = s32_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 3310424934122061296
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,0,4),(3,0,8),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s33_B s32_B s32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_Z : List SliceD := [(18446462603027742720,5,[0,1,2,3],false)]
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
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[8,11,12,13,15,23,26,29],[0,9,19,28,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [256,2048,4096,8192,32768,8388608,67108864,536870912]
def s33_QM : List Nat := [1,512,524288,268435456,1073741824,2147483648]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 63 8 6 64 4467856773185 281474976710655 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_d_5 : List (List Nat) := [[w3,w1,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [2784]) s33_cfg (LevelN_nil true s33_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_x_5 := toC16 s33_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_n_5 : 1 = s33_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 6 := lowSearch s33_B s33_l_5 (by decide +kernel)

def s34_T : Nat := 2233256542012841726
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s34_B s5_B s5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_Z_ok : ∀ p ∈ s34_Z, SliceProp true s34_R s34_T p := by
  intro p hp
  simp only [s34_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s34_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,2,4,5,6,11,12],[0,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [2,4,16,32,64,2048,4096]
def s34_QM : List Nat := [1,8192,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 15 7 4 16 17895697 268435455 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_4 : List (List Nat) := [[w3,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [1248]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_x_4 := toC16 s34_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_n_4 : 1 = s34_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def stop_T : Nat := 529022470479118122
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8),(4,0,16),(5,3,35)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (14757395258967641292,9,[3,4,5,2,0],false) := mkSlice (w := 2) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18446462603027742720,9,[2,0,5,1,3],true) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (71777214294589695,9,[4,5,2,1,0],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (17361641481138401520,8,[5,3,1,4,0],false) := mkSlice (w := 4) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (4294967295,8,[3,1,4,0,2],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18374966859414961920,7,[0,2,5,4,1],true) := mkSlice (w := 8) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (1085102592571150095,7,[3,4,0,5,1],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (18446744069414584320,7,[3,4,2,1,0],false) := mkSlice (w := 32) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (6148914691236517205,6,[1,5,3,4,2],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (858993459,5,[0,3,4,2],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (47851476196393130,4,[1,2,4,5],true) := mkSlice (w := 1) stop_B s19_B s19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List SliceD := [(14757395258967641292,9,[3,4,5,2,0],false),(18446462603027742720,9,[2,0,5,1,3],true),(71777214294589695,9,[4,5,2,1,0],false),(17361641481138401520,8,[5,3,1,4,0],false),(4294967295,8,[3,1,4,0,2],false),(18374966859414961920,7,[0,2,5,4,1],true),(1085102592571150095,7,[3,4,0,5,1],false),(18446744069414584320,7,[3,4,2,1,0],false),(6148914691236517205,6,[1,5,3,4,2],false),(858993459,5,[0,3,4,2],false),(47851476196393130,4,[1,2,4,5],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_Z_ok : ∀ p ∈ stop_Z, SliceProp true stop_R stop_T p := by
  intro p hp
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,3,4)]),(0,[(0,3,4),(1,0,5)]),(0,[(0,3,4),(1,0,5),(1,2,4)]),(0,[(0,3,4),(1,2,5)]),(0,[(1,0,4),(0,3,4),(1,2,6)]),(0,[(1,0,4),(0,3,4)]),(0,[(1,0,4),(2,3,4)]),(0,[(0,3,4),(1,2,4)]),(0,[(2,3,4)]),(0,[(1,0,4),(1,3,4)]),(0,[(2,3,4),(2,0,4)]),(0,[(2,3,4),(1,2,4)]),(0,[(2,3,4),(3,2,4)]),(0,[(3,2,4),(1,0,5),(2,3,4)]),(0,[(1,0,4)]),(0,[(1,0,4),(1,2,4)]),(0,[(1,2,4),(2,0,4)]),(0,[(1,0,4),(2,2,4)]),(0,[(1,0,4),(0,3,5),(1,2,4)]),(0,[(1,0,4),(0,3,5),(3,2,4)]),(0,[(1,0,4),(3,3,5),(1,2,4)]),(0,[(1,0,4),(3,3,5),(3,2,4)]),(0,[(1,0,4),(3,2,4)]),(0,[(1,0,4),(0,3,5),(0,2,4)]),(0,[(1,0,4),(3,3,5),(0,2,4)]),(0,[(1,0,4),(0,3,5)]),(0,[(1,0,4),(0,3,5),(1,2,3),(0,4,7)]),(0,[(1,0,4),(3,3,5)]),(0,[(3,2,3),(1,4,5),(1,0,4)]),(0,[(1,0,4),(2,2,4),(2,3,6)]),(0,[(1,0,4),(1,3,4),(3,2,6)]),(0,[(1,0,4),(3,2,3)]),(0,[(1,0,4),(0,2,3)]),(0,[(1,0,4),(1,2,3)]),(0,[(3,2,3),(2,0,4)]),(0,[(1,0,4),(3,2,5)]),(0,[(1,2,4)]),(0,[(3,2,4)]),(0,[(3,2,4),(1,0,5)]),(0,[(3,2,3),(1,4,5)]),(0,[(3,2,3),(2,4,5)]),(0,[(3,2,3)]),(1,[]),(1,[(0,0,1),(1,4,5)]),(1,[(0,0,1),(1,4,5),(1,1,2)]),(1,[(0,0,1)]),(1,[(1,1,4),(0,0,1),(1,2,6)]),(1,[(0,0,1),(1,2,5)]),(1,[(1,1,4),(0,0,1)]),(1,[(1,1,2),(0,0,1)]),(1,[(2,0,1)]),(1,[(1,1,4),(2,0,1)]),(1,[(1,1,2),(2,0,1)]),(1,[(2,1,2),(1,4,5),(2,0,1)]),(1,[(2,0,1),(2,1,2)]),(1,[(1,1,4)]),(1,[(1,1,4),(0,0,5),(1,1,2)]),(1,[(1,1,4),(3,0,5),(1,1,2)]),(1,[(1,1,4),(1,1,2)]),(1,[(1,1,4),(2,1,2)]),(1,[(1,1,4),(0,0,5),(2,1,2)]),(1,[(1,1,4),(3,0,5),(2,1,2)]),(1,[(1,1,4),(0,0,5)]),(1,[(1,1,4),(0,0,5),(1,0,2),(0,1,7)]),(1,[(1,1,4),(3,0,5)]),(1,[(1,1,4),(2,0,2),(1,1,6)]),(1,[(1,1,4),(2,0,2)]),(1,[(1,1,4),(3,2,5)]),(1,[(1,1,2)]),(1,[(2,1,2),(1,4,5)]),(1,[(2,1,2)]),(1,[(2,0,2),(1,1,5)]),(1,[(2,0,2),(2,1,5)]),(1,[(2,0,2)]),(2,[]),(2,[(1,1,4),(0,2,4)]),(2,[(0,2,4),(1,1,5)]),(2,[(0,2,4)]),(2,[(3,2,4)]),(2,[(2,1,2),(2,4,5)]),(2,[(1,1,2),(2,4,5)]),(2,[(3,1,4),(3,2,4)]),(2,[(2,2,4)]),(2,[(2,2,4),(3,1,4)]),(2,[(0,1,4)]),(2,[(0,1,2),(0,4,5)]),(2,[(0,2,4),(0,1,4)]),(2,[(3,1,4),(0,2,4)]),(2,[(3,2,4),(0,1,4)]),(2,[(3,1,4)]),(2,[(0,2,4),(2,1,4)]),(2,[(3,1,2),(2,4,5),(3,3,4)]),(2,[(0,1,4),(2,2,5)]),(2,[(3,1,2),(0,4,5)]),(2,[(3,2,4),(1,1,5)]),(2,[(1,1,4)]),(2,[(3,1,2),(1,4,5)]),(2,[(3,1,2)]),(3,[]),(3,[(1,1,4),(1,0,4)]),(3,[(1,1,4)]),(3,[(2,0,4)]),(3,[(1,1,4),(0,0,4)]),(3,[(0,0,4)]),(3,[(3,0,4),(1,1,5)]),(3,[(3,0,4),(1,1,4)]),(3,[(2,0,4),(1,1,4)]),(3,[(1,1,4),(0,0,5)]),(3,[(1,1,4),(3,0,5)]),(3,[(1,0,4)]),(3,[(3,0,4)]),(4,[]),(4,[(0,3,4),(1,0,5)]),(4,[(0,3,4),(1,0,3)]),(4,[(1,0,3)]),(4,[(2,3,4)]),(4,[(0,3,4)]),(4,[(3,3,4),(1,0,3)]),(4,[(3,3,4)]),(4,[(1,0,3),(2,3,4)]),(4,[(1,0,3),(0,4,5)]),(4,[(1,0,3),(3,4,5)]),(4,[(1,3,4),(1,0,3)]),(5,[]),(5,[(0,0,1),(1,2,5)]),(5,[(0,0,1)]),(5,[(2,0,2)]),(5,[(1,1,2)]),(5,[(2,1,2)]),(6,[]),(6,[(1,0,2)]),(6,[(0,2,4),(1,0,2)]),(6,[(3,2,4),(1,0,2)]),(7,[]),(7,[(1,0,4)]),(7,[(1,0,4),(0,2,5)]),(7,[(1,0,4),(3,2,5)]),(7,[(0,3,4),(1,0,4),(0,2,6)]),(7,[(0,3,4),(1,0,4)]),(8,[]),(9,[]),(9,[(1,0,1),(0,3,4)]),(9,[(1,0,1)]),(10,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,11,13,14,16,20,24,26,27,30,33,40,42,45,46,49,50,54,58],[2,4,6,15,18,21,22,28,29,31,32,34,35,43,47,53,59,61,62])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,2048,8192,16384,65536,1048576,16777216,67108864,134217728,1073741824,8589934592,1099511627776,4398046511104,35184372088832,70368744177664,562949953421312,1125899906842624,18014398509481984,288230376151711744]
def stop_QM : List Nat := [4,16,64,32768,262144,2097152,4194304,268435456,536870912,2147483648,4294967296,17179869184,34359738368,8796093022208,140737488355328,9007199254740992,576460752303423488,2305843009213693952,4611686018427387904]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 145 145 524287 19 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,35184439197824,4398054899728]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_P : List (List Nat) := [[140,130,144,124,134,99,112,100,75,5,101,47,114,0,131,7],[19,26,43,57,76,121,32,36,16,29,6,1,63,67,68,135],[115,21,20,49,44,51,60,2,82,66,52,15,106,78,8,13],[23,14,58,122,4,50,83,9,136,55,28,54,41,37,77,22],[141,59,90,38,118,79,56,69,42,145,146,3,147,148,149,150],[108,65,109,39,40,73,46,71,113,105,62,151,152,94,153,72],[96,74,45,61,154,48,157,27,142,92,87,107,129,12,84,155],[70,98,80,81,86,88,89,128,143,53,104,85,156,158,119,110],[138,64,139,132,133,125,103,120,24,25,137,91,123,30,31,93],[95,126,116,102,10,11,17,18,127,33,34,35,97,117,159,111],[160,161]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5 : List (List Nat) := [[w334,w1,w17,w5,w4,w16],[w335,w3,w1,w17,w4,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 2 = stop_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_0 : List (List Nat) := [[w336,w3,w1,w17,w5,w4,w16],[w31,w1,w17,w5,w4,w16,w112],[w35,w1,w17,w5,w4,w16,w112],[w3,w337,w1,w17,w5,w4,w16],[w338,w3,w1,w5,w4,w16,w112],[w3,w1,w17,w5,w339,w4,w16],[w31,w1,w2,w147,w5,w4,w16],[w35,w1,w2,w147,w5,w4,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 2) (nx := stop_x_5) (decHints stop_P 24 [15203078279396391983,17923717100521402203,8429946433963094884,39982747500]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_1 : List (List Nat) := [[w3,w1,w2,w340,w5,w4,w16],[w341,w3,w1,w2,w5,w4,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 2) (nx := stop_x_5) (decHints stop_P 1 [3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 10 = stop_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_0 : List (List Nat) := [[w3,w1,w2,w49,w4,w16,w64],[w3,w1,w2,w5,w4,w177],[w148,w32,w3,w1,w2,w5,w4,w16],[w148,w41,w3,w1,w2,w5,w4,w16],[w41,w3,w1,w2,w178,w4,w16],[w3,w1,w17,w2,w5,w4,w16,w64],[w3,w1,w17,w5,w4,w16,w64]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 10) (nx := stop_x_6) (decHints stop_P 135 [13898143436614267616,13193039414412706300,704584215696743225,16797140194628077902,4470700534620286991,1967128508385767911,13878695745293393419,157005104366597325,14068611925375246834,16280542632271020285,11176610933123379936,2717678537182826370,8480877219196087070,3522625189243960786,2733933497138]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_1 : List (List Nat) := [[w37,w3,w1,w5,w4,w16,w64],[w82,w3,w1,w17,w2,w5,w4,w16],[w82,w3,w1,w17,w5,w4,w16],[w82,w37,w3,w1,w5,w4,w16],[w3,w1,w17,w5,w4,w16,w112],[w3,w179,w1,w2,w5,w4,w16],[w3,w1,w2,w147,w5,w4,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 10) (nx := stop_x_6) (decHints stop_P 228 [2794240168438496551,2792830894390545694,162402068568679182,17506537884176287551,13242190080381004573,9439316064678950819,11815131784141573003,17426616956519889471,10192158155261620032,17650749797918899791,17435641835697732415,4679488361260129570,4681722885613405199,17374870865961939983,2822311841899941680,15950379879442178013,12370035724408273755,15759066704730041147,2466753838121173501,10586579477687694059,805801506895832562,284341123012751874,16354830847972667455,17638587445049294383,5905153641705344403,5905262682536390975,12732572398670651277,10199870575740162800]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ stop_d_7_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 stop_l_7_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 14 = stop_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_0 : List (List Nat) := [[w3,w1,w2,w49,w4,w16],[w3,w1,w2,w0,w4,w177],[w32,w3,w1,w2,w5,w4,w16],[w32,w3,w1,w2,w0,w4,w16,w64],[w41,w3,w1,w2,w5,w4,w16],[w41,w3,w1,w2,w0,w4,w16,w64],[w82,w41,w3,w1,w2,w0,w4,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 14) (nx := stop_x_7) (decHints stop_P 426 [590960226380549312,2169924740704747676,6788579670673375715,1081393450136379036,17296922157627011315,5319981088738763938,838498432048357662,12745349537322381067,1011638250194120719,1085169727099166731,16172443522830179102,18131415112965032371,13401581779609690041,10127653998508744639,832174697919286027,10095682739536366603,5832163651507424267,17337486435256303648,6847265897789968498,15127821998005192183,12514696375491628605,12510064211894817143,2975554619875393692,9381616507928491193,12897460557606539202,5404804502889218993,11957743136526348802,10444413307352785085,8224622464817311307,17508921985867050954,5832761781036118672,2823526206443298847,5000709046643355199,1081469750156268565,8596001757894599177,2514118971348832545,5408276969868550316,224955612299334864,1017568243268762912,4601553266970776847,17077913738194727923,5589236384267265094,15592781]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_1 : List (List Nat) := [[w3,w1,w2,w5,w4,w16,w64],[w82,w3,w1,w2,w5,w4,w16],[w3,w1,w17,w2,w5,w4,w16],[w3,w1,w17,w5,w4,w16],[w37,w3,w1,w5,w4,w16],[w180,w3,w1,w2,w5,w4,w16],[w148,w3,w1,w2,w5,w4,w16],[w3,w1,w2,w178,w4,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 14) (nx := stop_x_7) (decHints stop_P 606 [13110576790716296624,2428003265072341147,3093324382159879263,8223624879989840681,8193753664060453167,8591503748449662407,5502314358594283023,1120095529798412322,6985658230099736758,1010443354437061515,16142291186499653127,15195385938949570736,15548063876248256005,15548070533295101893,17853911420494010309,14141054159689428786,12820553888064188907,7740349362201490881,541223798732184411,12915103799304181915,17590966808621030457,13165914362959604530,6587476920079444885,13165629977257960283,2033126972828595638,12329760715736582940,16364861941867100955,2025527515230806899,12809895022525315770,13165628882041745864,10023950314192949974,7758456343365360779,13165629960827399003,4194459523814438581,12948218000003795740,16865852084235034170,2269096933979506592,14978931105231665110,15429114685565163206,10179244769325217751,14978927073808077283,17858495861891260374,1025610099860405601,12374688822762126256,1437514643474898715,17008948092158145459,13527616322479598603,8008238479307423422,6636947871946777328,16986429611904277340,13527665098083789755,14590101189476203499,16653083004709552834,6655224229114162337,1082851742446267419,13387878206619049095,2267315276956289948,4344931516849802359,17055381636696980491,15866779011517452787,1977349366611043267,4483312202834430812,16389150754547113532,2235703230752240050,590960231703256840,17787000943171010575,15573286441346887041,1104492291403816774,2181399313681154288]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_2 : List (List Nat) := [[w3,w179,w1,w2,w0,w4,w16],[w342,w3,w1,w2,w0,w4,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 14) (nx := stop_x_7) (decHints stop_P 151 [17448036972044087521,16442292882350482098,17450299751715017203,3617096805219656016,2863945981495619458,12834720474823279663,5672600302276219390,4824177824071829791,17305928951797781988,3675078451398795600,17328452447500763184,4472602626471781537,17608530224117336032,2242258386770060304,6177258]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 17 = stop_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_9 : List (List Nat) := [[w32,w3,w1,w2,w0,w4,w16],[w41,w3,w1,w2,w0,w4,w16],[w3,w1,w2,w5,w4,w16],[w3,w1,w2,w0,w4,w16,w64],[w82,w3,w1,w2,w0,w4,w16],[w180,w3,w1,w2,w0,w4,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 17) (nx := stop_x_8) (decHints stop_P 494 [1516607726657868005,1765713548730767381,4689965882308393742,16504567560752996111,11241786970108776467,13971616231790260720,14636521016739847136,2246622409315711433,3102435771667315147,1374468790117274289,4711235902968106520,16507325732474413281,2210157722882268114,15124553129783325519,15329361139150410940,12438472390979402972,18090129703605026078,16731429660575731195,1366221329619792112,3521727908418011951,12740929296591282099,11760094427558760671,11946659532860617039,5707683109815692079,15136471564331716402,17604365275109585875,17993339644698139457,4748695040754978642,2374472391446295270,15136384084354404157,1027581718626049635,15857063593597967147,6058483223103601370,16627565642153677844,13903771361362528321,16433182481635493812,6076504341314486960,9819030498188755988,452262068381790436,17294649706529484877,17360539903280230256,1102679255919158977,9292289491408581848,1142898487148941133,13978855330413310199,6803848243806597606,16241933956775207268,1735405179494929072,3393375986322510611,16560012613590650454,2519271079428432625,2190490135532074559,15058837654316577253,1361604544168791995,3399140622251418341,24166]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 6 = stop_d_9.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_10 : List (List Nat) := [[w3,w1,w2,w0,w4,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 6) (nx := stop_x_9) (decHints stop_P 33 [2272330948644118059,7142464874989948545,17681668363320884779,8579620260001089]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 529022470479118122
def wit : Circuit := ⟨[⟨.and, [0,1]⟩, ⟨.and, [6,5]⟩, ⟨.or, [7,2]⟩, ⟨.or, [0,3]⟩, ⟨.not, [1]⟩, ⟨.or, [10,5]⟩, ⟨.and, [4,11]⟩, ⟨.or, [6,12]⟩, ⟨.and, [8,9]⟩, ⟨.and, [14,13]⟩, ⟨.or, [9,12]⟩, ⟨.not, [15]⟩, ⟨.and, [16,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 8) (p1 := 28) (p2 := 30) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127728__k13

theorem PEqualNP.Outside.V_meta_127728__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (529022470479118122 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (529022470479118122 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127728__k13.upper, PEqualNP.Outside.V_meta_127728__k13.lower⟩
