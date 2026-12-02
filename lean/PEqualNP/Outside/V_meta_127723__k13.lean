import PEqualNP.Defs
/- SPDX-License-Identifier: Apache-2.0
   Checker and bridge adapted from open-goat/pequalnp-proofs pull request #141322
   (V_meta_126997__k12.lean) by MiguelTorresPerez. Namespace and row payload changed. -/
namespace PEqualNP.Outside.V_meta_127723__k13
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
def w0 : Nat := 17361641481138401520
def w1 : Nat := 12297829382473034410
def w2 : Nat := 14757395258967641292
def w3 : Nat := 18374966859414961920
def w4 : Nat := 18446462603027742720
def w5 : Nat := 18446744069414584320
def w6 : Nat := 18432388630850633676
def w7 : Nat := 18229723555195321596
def w8 : Nat := 18374686483949813760
def w9 : Nat := 14699973487531969536
def w10 : Nat := 57421771435671756
def w11 : Nat := 13889313184910721216
def w12 : Nat := 868082074056920076
def w13 : Nat := 18446744073456906480
def w14 : Nat := 18441958926089912302
def w15 : Nat := 4919131752989213764
def w16 : Nat := 17216961135462248174
def w17 : Nat := 3674993371882992384
def w18 : Nat := 18422724877122972330
def w19 : Nat := 48038393173158570
def w20 : Nat := 11574427654092267680
def w21 : Nat := 18085043209519168250
def w22 : Nat := 13527593556008217258
def w23 : Nat := 12302614457078229674
def w24 : Nat := 1080880403494997760
def w25 : Nat := 18442505391958978800
def w26 : Nat := 3435973836
def w27 : Nat := 723401728380766730
def w28 : Nat := 17361658025352429564
def w29 : Nat := 5787213827046133840
def w30 : Nat := 12249977906276641280
def w31 : Nat := 16927600444109941482
def w32 : Nat := 4042322160
def w33 : Nat := 17294086455919964160
def w34 : Nat := 3038287259199220266
def w35 : Nat := 17577817561837401072
def w36 : Nat := 17197820544983690922
def w37 : Nat := 3472328296227680304
def w38 : Nat := 67555025218437360
def w39 : Nat := 795740797412248074
def w40 : Nat := 281251638476748
def w41 : Nat := 18446743854666219468
def w42 : Nat := 2459565876494606882
def w43 : Nat := 18442521884633399280
def w44 : Nat := 6144129543616877892
def w45 : Nat := 17307597460963651632
def w46 : Nat := 18394107449893519172
def w47 : Nat := 18432107379212156928
def w48 : Nat := 216176080698999552
def w49 : Nat := 280375465148160
def w50 : Nat := 16204198715729174752
def w51 : Nat := 3526372316402430192
def w52 : Nat := 18422818335611355050
def w53 : Nat := 9838263505978427528
def w54 : Nat := 12153149036796881064
def w55 : Nat := 18446744072277895850
def w56 : Nat := 2497847057451721386
def w57 : Nat := 18082228416801733360
def w58 : Nat := 3689292520605548544
def w59 : Nat := 17365019232399323388
def w60 : Nat := 47851476196393130
def w61 : Nat := 18446744072850558156
def w62 : Nat := 1012762419733073422
def w63 : Nat := 6124988953138320640
def w64 : Nat := 6076574518398440532
def w65 : Nat := 1085086035472220160
def w66 : Nat := 922126094231669964
def w67 : Nat := 14703351238792891404
def w68 : Nat := 71209853409623292
def w69 : Nat := 18374967735588290508
def w70 : Nat := 18229445395933298688
def w71 : Nat := 18432332555757604044
def w72 : Nat := 14355223815585792
def w73 : Nat := 18432387754677305088
def w74 : Nat := 10127624197330734220
def w75 : Nat := 18158790778715962368
def w76 : Nat := 6148820867675914240
def w77 : Nat := 14355369844473890
def w78 : Nat := 4291624908
def w79 : Nat := 5497853135693827148
def w80 : Nat := 5859272520612467024
def w81 : Nat := 12297641735351828480
def w82 : Nat := 17578658688232845552
def w83 : Nat := 3684563667122271010
def w84 : Nat := 18441958925837332704
def w85 : Nat := 18446462602775101440
def w86 : Nat := 18446650250148948650
def w87 : Nat := 14702225321705917448
def w88 : Nat := 8102099357864587376
def w89 : Nat := 14468034567615334600
def w90 : Nat := 14738254668489084040
def w91 : Nat := 12658122850304700330
def w92 : Nat := 17506321826814554866
def w93 : Nat := 14973571339666640844
def w94 : Nat := 217017207094444032
def w95 : Nat := 18226345803934399728
def w96 : Nat := 14754017507706719424
def w97 : Nat := 18445896337359437052
def w98 : Nat := 281470681805040
def w99 : Nat := 18446744070559908932
def w100 : Nat := 18377781652132396810
def w101 : Nat := 14846905667382070794
def w102 : Nat := 1084258154755919628
def w103 : Nat := 11577242446809702570
def w104 : Nat := 17207390840222969548
def w105 : Nat := 12659524727630441130
def w106 : Nat := 6148914618222073156
def w107 : Nat := 17940362863843014904
def w108 : Nat := 14916149568230969088
def w109 : Nat := 18388477864458649392
def w110 : Nat := 9857404096456984780
def w111 : Nat := 17721934948970067440
def w112 : Nat := 4340410370284600380
def w113 : Nat := 17651002172490708212
def w114 : Nat := 14719114078010526788
def w115 : Nat := 14178673876263027908
def w116 : Nat := 11718545041224934048
def w117 : Nat := 1083689698654292490
def w118 : Nat := 1084254856221035532
def w119 : Nat := 6125175870115086080
def w120 : Nat := 12250071364765024000
def w121 : Nat := 12370168451504515754
def w122 : Nat := 18374403900871474942
def w123 : Nat := 144680345676153346
def w124 : Nat := 11574438692158220970
def w125 : Nat := 18446462821818433584
def w126 : Nat := 185272842
def w127 : Nat := 14636475454062540
def w128 : Nat := 18432294880304474760
def w129 : Nat := 12288352837779914700
def w130 : Nat := 4293853166
def w131 : Nat := 18441865175543753386
def w132 : Nat := 12297923133019193326
def w133 : Nat := 3689330050029789730
def w134 : Nat := 18446687779573189836
def w135 : Nat := 17364456273855836410
def w136 : Nat := 778571665642490574
def w137 : Nat := 1083695196212432650
def w138 : Nat := 12731870419501494448
def w139 : Nat := 17149969068787297792
def w140 : Nat := 18085032171453214960
def w141 : Nat := 12153151244410071722
def w142 : Nat := 12249790989299875840
def w143 : Nat := 18158513701785698304
def w144 : Nat := 17364467268972116730
def w145 : Nat := 17216698429492559872
def w146 : Nat := 15987159432502824140
def w147 : Nat := 14974412466062085324
def w148 : Nat := 4042326012
def w149 : Nat := 18446744073709486080
def w150 : Nat := 18437173705455828940
def w151 : Nat := 18441958634032136106
def w152 : Nat := 18422818627669131246
def w153 : Nat := 886096747448503372
def w154 : Nat := 11576679488266215592
def w155 : Nat := 1011636502646099466
def w156 : Nat := 13892690936171643084
def w157 : Nat := 12316969972951591662
def w158 : Nat := 17348130476094714048
def w159 : Nat := 17654379923751630080
def w160 : Nat := 17339123139398922400
def w161 : Nat := 17316604797659443280
def w162 : Nat := 11596945995831746800
def w163 : Nat := 13835269164735971328
def w164 : Nat := 18429010879589711808
def w165 : Nat := 54044020174749888
def w166 : Nat := 4539697694678990592
def w167 : Nat := 13522827173100698538
def w168 : Nat := 1012199461189586444
def w169 : Nat := 70644695842880250
def w170 : Nat := 18373840942327987964
def w171 : Nat := 17577814263302516976
def w172 : Nat := 14700029562624999168
def w173 : Nat := 3674937296789962752
def w174 : Nat := 1080863910820577280
def w175 : Nat := 18446743853234563720
def w176 : Nat := 4294967244
def w177 : Nat := 13527612101677005704
def w178 : Nat := 4933486976804799556
def w179 : Nat := 18446744069599857162
def w180 : Nat := 18432388626559008768
def w181 : Nat := 18446744070845125956
def w182 : Nat := 3326522033464553002
def w183 : Nat := 16493559407081481444
def w184 : Nat := 6510615555426900570
def w185 : Nat := 12442509728149187756
def w186 : Nat := 11595820078744772844
def w187 : Nat := 18028747355170470450
def w188 : Nat := 15875430926332779600
def w189 : Nat := 13891565019084669128
def w190 : Nat := 18386788988828188458
def w191 : Nat := 15348501729628968192
def w192 : Nat := 17161791198200524330
def w193 : Nat := 15010726603536781392
def w194 : Nat := 16186184042337591456
def w195 : Nat := 5788339744133107796
def w196 : Nat := 16208139425533583598
def w197 : Nat := 15046755950319947984
def w198 : Nat := 12259548201515919906
def w199 : Nat := 70932776479359228
def w200 : Nat := 13902824189954408688
def w201 : Nat := 14482108531202509050
def w202 : Nat := 6123863036051346684
def w203 : Nat := 12176793295623334140
def w204 : Nat := 15924971278159633664
def w205 : Nat := 18374873400926579200
def w206 : Nat := 3617008641903833650
def w207 : Nat := 14902075604643794638
def w208 : Nat := 6196671613727866880
def w209 : Nat := 12321567108377804800
def w210 : Nat := 17216923606038006988
def w211 : Nat := 18301784464964780032
def w212 : Nat := 6124895494649937920
def w213 : Nat := 9847833801217706154
def w214 : Nat := 4933487122833687654
def w215 : Nat := 4008636142
def w216 : Nat := 2863311530
def w217 : Nat := 18446744069414649804
def w218 : Nat := 18446744069417926656
def w219 : Nat := 18393826782370594816
def w220 : Nat := 18446743270550667076
def w221 : Nat := 280667522924356
def w222 : Nat := 52635820657147904
def w223 : Nat := 6148895926524396612
def w224 : Nat := 6144129251559101696
def w225 : Nat := 6124989245196096836
def w226 : Nat := 262705969688302
def w227 : Nat := 16207013508446609642
def w228 : Nat := 1148435428713435120
def w229 : Nat := 10091594850547567628
def w230 : Nat := 16351130895579276010
def w231 : Nat := 724527645467740686
def w232 : Nat := 3396328892856938274
def w233 : Nat := 4957412933946328268
def w234 : Nat := 17050888365133589664
def w235 : Nat := 14612714913291487946
def w236 : Nat := 3673304496252531450
def w237 : Nat := 4254277713131092746
def w238 : Nat := 5826620925090222300
def w239 : Nat := 5832250510525092080
def w240 : Nat := 9259542123273814144
def w241 : Nat := 4629771061636907072
def w242 : Nat := 17508573660988502778
def w243 : Nat := 18375251641516556802
def w244 : Nat := 18442516387075259120
def w245 : Nat := 192153581282568874
def w246 : Nat := 18370463191067066096
def w247 : Nat := 18360329937284300492
def w248 : Nat := 3616445683360346672
def w249 : Nat := 940140767623253260
def w250 : Nat := 1012760212119882764
def w251 : Nat := 15982430432990658508
def w252 : Nat := 17721945944086347760
def w253 : Nat := 940421143088401420
def w254 : Nat := 17207409531920646092
def w255 : Nat := 18082233914359873520
def w256 : Nat := 6221254864074593878
def w257 : Nat := 13522808481403021994
def w258 : Nat := 9847871184613059242
def w259 : Nat := 6269106340270987008
def w260 : Nat := 18302908165848628736
def w261 : Nat := 12322036599842974464
def w262 : Nat := 216453157629263616
def w263 : Nat := 18158794077250846464
def w264 : Nat := 18082217421685453040
def w265 : Nat := 17721929451411927280
def w266 : Nat := 18226349102469283824
def w267 : Nat := 18216215848686518220
def w268 : Nat := 67253750442421998
def w269 : Nat := 15986934255957377024
def w270 : Nat := 18384294162584445474
def w271 : Nat := 18014673391583296000
def w272 : Nat := 18377512271783528970
def w273 : Nat := 15982393049595305420
def w274 : Nat := 18301782248761654780
def w275 : Nat := 18374401693258284284
def w276 : Nat := 6076759957906455804
def w277 : Nat := 18302062624226802940
def w278 : Nat := 17723336826295808240
def w279 : Nat := 12153241756550888700
def w280 : Nat := 14771525306237779968
def w281 : Nat := 216172782164115456
def w282 : Nat := 14973568041131756748
def w283 : Nat := 17294102948594384640
def w284 : Nat := 3688501078391795760
def w285 : Nat := 3684544975424594466
def w286 : Nat := 14767002937602273006
def w287 : Nat := 18446743850657583360
def w288 : Nat := 14355373280447726
def w289 : Nat := 18437173702019855104
def w290 : Nat := 9570296669820262
def w291 : Nat := 3486502606
def w292 : Nat := 18441958924659370666
def w293 : Nat := 12288259087233755784
def w294 : Nat := 18446744073697230848
def w295 : Nat := 4294967108
def w296 : Nat := 18446744069426839552
def w297 : Nat := 17357154365594468334
def w298 : Nat := 18441958921796124654
def w299 : Nat := 9570295239278626
def w300 : Nat := 18446744070273573410
def w301 : Nat := 18432388629420092040
def w302 : Nat := 18446744070272463650
def w303 : Nat := 18441958922653938466
def w304 : Nat := 4785147619573776
def w305 : Nat := 18441958926089846784
def w306 : Nat := 14974414673675275982
def w307 : Nat := 13513238186163743368
def w308 : Nat := 6148914690950186052
def w309 : Nat := 1085102592318504960
def w310 : Nat := 4289396718
def w311 : Nat := 1426085188
def w312 : Nat := 9852618875822901418
def w313 : Nat := 18446744069414645486
def w314 : Nat := 18446727516610621680
def w315 : Nat := 4294901760
def w316 : Nat := 1084821113299406606
def w317 : Nat := 18441677528422547456
def w318 : Nat := 281397667364846
def w319 : Nat := 3689348813882916864
def w320 : Nat := 1085097073538173450
def w321 : Nat := 16429382133123965952
def w322 : Nat := 64177273957515492
def w323 : Nat := 3398580727030886186
def w324 : Nat := 3527498233489404148
def w325 : Nat := 17595832235228984368
def w326 : Nat := 14918964360948403978
def w327 : Nat := 17667890928795317552
def w328 : Nat := 7668058320836127338
def w329 : Nat := 3092331279373970154
def w330 : Nat := 16873556423935191594
def w331 : Nat := 2515861730843304682
def w332 : Nat := 4593741714853740480
def w333 : Nat := 2893606913523066920
def w334 : Nat := 1446803456761533460
def w335 : Nat := 918748342970748096
def w336 : Nat := 13838646915996893196
def w337 : Nat := 15625477333024561368
def w338 : Nat := 17908837185407744136
def w339 : Nat := 8606510212828919664
def w340 : Nat := 9869789184413698296
def w341 : Nat := 10342674360942759816
def w342 : Nat := 16141147358858633216
def w343 : Nat := 18438018216285503456
def w344 : Nat := 63051356870541536
def w345 : Nat := 2233819500556328704
def w346 : Nat := 18378907569219370766
def w347 : Nat := 17366145149486297344
def w348 : Nat := 1075813776603614958
def w349 : Nat := 17213020425657839328
def w350 : Nat := 17153909778591706638
def w351 : Nat := 17447774138291909154
def w352 : Nat := 15983518966682279376
def w353 : Nat := 2518113565017252594
def w354 : Nat := 17601461820663854148
def w355 : Nat := 13524516048731159472
def w356 : Nat := 4968672104816067828
def w357 : Nat := 5711777382218878788
def w358 : Nat := 6655295901103053916
def w359 : Nat := 6866968313454157644
def w360 : Nat := 12943542831852598176
def w361 : Nat := 6868094230541131600
def w362 : Nat := 12655308057587265440
def w363 : Nat := 4195730024608447034
def w364 : Nat := 18070969245931993800
def w365 : Nat := 790956753599204090
def w366 : Nat := 18017488184300730890
def w367 : Nat := 14123503939001304064
def w368 : Nat := 55169937261723844
def w369 : Nat := 633891319966337228
def w370 : Nat := 17709549861013353924
def w371 : Nat := 12649678472152395660
def w372 : Nat := 8309268101867795280
def w373 : Nat := 4665800408420073664
def w374 : Nat := 12695841072718327856
def w375 : Nat := 14465782733441386688
def w376 : Nat := 16915778314696714944
def w377 : Nat := 12541590431802895884
def w378 : Nat := 13416428008381659696
def w379 : Nat := 13871298511519137920
def w380 : Nat := 4551519824092217130
def w381 : Nat := 18206079296368868520
def w382 : Nat := 17555862178641408930
def w383 : Nat := 14954993707731570570
def w384 : Nat := 3490342969619263600
def w385 : Nat := 13890439101997695172
def w386 : Nat := 13853283838127554624
def w387 : Nat := 3508357643010846896
def w388 : Nat := 904111420840086668
def w389 : Nat := 13901135314323947754
def w390 : Nat := 18182435037542415444
def w391 : Nat := 913681716079365294
def w392 : Nat := 3511172435728281786
def w393 : Nat := 9277556796665397440
def w394 : Nat := 8084084684473004080
def w395 : Nat := 14177547959176053952
def w396 : Nat := 5479838462302243852
def w397 : Nat := 15402545749803718080
def w398 : Nat := 6704836252929907980
def w399 : Nat := 8444378152304670000
def w400 : Nat := 16909585770718358186
def w401 : Nat := 3074316605982386858
def w402 : Nat := 12315844055864617706
def w403 : Nat := 12261800035689867818
def w404 : Nat := 4553208699722678064
def w405 : Nat := 14970193588405718976
def w406 : Nat := 935637099275357436
def w407 : Nat := 18162168529976884236
def w408 : Nat := 11592442327483850976
def w409 : Nat := 18082791375345220338
def w410 : Nat := 5823243173829300432
def w411 : Nat := 17215835218375274218
def w412 : Nat := 2461817710668554794
def w413 : Nat := 66992066674950382
def w414 : Nat := 18384537154654240546
def w415 : Nat := 12587190073825341102
def w416 : Nat := 11719107999768421026
def w417 : Nat := 18378344610675883788
def w418 : Nat := 17510262536618963712
def w419 : Nat := 18397857944186278482
def w420 : Nat := 17555210159656051360
def w421 : Nat := 18301502989988003840
def w422 : Nat := 18230571295840403456
def w423 : Nat := 144395563574558464
def w424 : Nat := 144958522118045442
def w425 : Nat := 18350667283068267178
def w426 : Nat := 12369886976527739562
def w427 : Nat := 12153714194363624106
def w428 : Nat := 14747750196937656490
def w429 : Nat := 48043890731298730
def w430 : Nat := 17341849971186114730
def w431 : Nat := 18432369939152957132
def w432 : Nat := 1128902303993735850
def w433 : Nat := 18374388447579140336
def w434 : Nat := 16204214169021509358
def w435 : Nat := 18298404497500732912
def w436 : Nat := 18302049378547658992
def w437 : Nat := 3399973773903864354
def w438 : Nat := 14468089757945101050
def w439 : Nat := 18374348710541708492
def w440 : Nat := 18288271243717967308
def w441 : Nat := 18302009641510227148
def w442 : Nat := 4268016110923352586
def w443 : Nat := 15996729581713214668
def w444 : Nat := 17726151576063570160
def w445 : Nat := 3544386989794013488
def w446 : Nat := 17221708680643202252
def w447 : Nat := 18086439546337095920
def w448 : Nat := 3617006434290642992
def w449 : Nat := 3544667365259161648
def w450 : Nat := 6293499005738876928
def w451 : Nat := 18374123533996261376
def w452 : Nat := 18230849472282295552
def w453 : Nat := 12369980804383309824
def w454 : Nat := 287948901242044416
def w455 : Nat := 18230289820863627264
def w456 : Nat := 18230554734446506224
def w457 : Nat := 18230514997409074380
def w458 : Nat := 49258851080274090
def w459 : Nat := 17207353456827616460
def w460 : Nat := 15982374357897628876
def w461 : Nat := 12658117352746560170
def w462 : Nat := 11577253441925982890
def w463 : Nat := 18084767257870336000
def w464 : Nat := 17723071912712929280
def w465 : Nat := 9838301035402668714
def w466 : Nat := 17365598692207165440
def w467 : Nat := 14355227251559628
def w468 : Nat := 4928702048228492390
def w469 : Nat := 4785151055547612
def w470 : Nat := 18446744073456910332
def w471 : Nat := 14771750482783227084
def w472 : Nat := 18446743851802907972
def w473 : Nat := 18446744073423220462
def w474 : Nat := 4042326004
def w475 : Nat := 18446463405933985968
def w476 : Nat := 280671565185012
def w477 : Nat := 18446744073524278516
def w478 : Nat := 2964369584
def w479 : Nat := 14762180406587215068
def w480 : Nat := 12297829236730477448
def w481 : Nat := 18436892453817352192
def w482 : Nat := 17216961134889585868
def w483 : Nat := 5787219344479027196
def w484 : Nat := 14757395259540303598
def w485 : Nat := 15987178196928613580
def w486 : Nat := 11574438684915728380
def w487 : Nat := 12297829383618359022
def w488 : Nat := 13889326431398330364
def w489 : Nat := 9570298100361898
def w490 : Nat := 18446744072110514336
def w491 : Nat := 6867812818389827584
def w492 : Nat := 18085324684327448816
def w493 : Nat := 5782710230113644784
def w494 : Nat := 18445899635641872624
def w495 : Nat := 13511009082863856
def w496 : Nat := 14974414670188773376
def w497 : Nat := 14757395255531667456
def w498 : Nat := 4268070196638059018
def w499 : Nat := 18378063123015469578
def w500 : Nat := 52636553938971306
def w501 : Nat := 18432388629994982604
def w502 : Nat := 864421743996635658
def w503 : Nat := 17361657990992691188
def w504 : Nat := 18446744069414649668
def w505 : Nat := 3149638314
def w506 : Nat := 18441942373285949664
def w507 : Nat := 18085042994770803400
def w508 : Nat := 12297829379609722880
def w509 : Nat := 6148914689804861440
def w510 : Nat := 18446744073706209228
def w511 : Nat := 14355442855575552
def w512 : Nat := 11578931253720686752
def w513 : Nat := 723683203357542922
def w514 : Nat := 12302614454213804032
def w515 : Nat := 2864425642
def w516 : Nat := 17361641477096079360
def w517 : Nat := 4293853098
def w518 : Nat := 18446744070845125888
def w519 : Nat := 1430541568
def w520 : Nat := 18446744070840669508
def w521 : Nat := 18378063127109173002
def w522 : Nat := 17582322329696924928
def w523 : Nat := 17651003272187609088
def w524 : Nat := 18374966855136706560
def w525 : Nat := 18446744073692839680
def w526 : Nat := 4278255360
def w527 : Nat := 71777214277877760
def w528 : Nat := 18446744073708437486
def w529 : Nat := 18446556353573901636
def w530 : Nat := 12302426809957023744
def w531 : Nat := 17216886076613765802
def w532 : Nat := 12297904441321516782
def w533 : Nat := 17361654726817545468
def w534 : Nat := 14757170082422194176
def w535 : Nat := 225176545447116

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
def s0_d_3 : List (List Nat) := [[w1,w2,w0]]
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
def s1_d_2 : List (List Nat) := [[w1,w2]]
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

def s2_T : Nat := 2893606913523066920
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s2_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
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
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,5],[1,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,32]
def s2_QM : List Nat := [2,4,16,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 15 2 4 16 17 255 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_d_3 : List (List Nat) := [[w1,w2,w0]]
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

def s3_T : Nat := 7957419012188434030
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (17361641481138401520,3,[0,1],false) := mkSlice (w := 4) s3_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_Z : List SliceD := [(17361641481138401520,3,[0,1],false)]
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
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32,64]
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
def s3_d_3 : List (List Nat) := [[w1,w2,w0]]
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

def s4_T : Nat := 4485090715960753726
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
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
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,4,5],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,16,32]
def s4_QM : List Nat := [1,128]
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
def s4_d_3 : List (List Nat) := [[w1,w2,w0]]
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

def s5_T : Nat := 3182967604875373612
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s5_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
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
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,32]
def s5_QM : List Nat := [1,2,16,64,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 31 2 5 32 33 1023 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_d_3 : List (List Nat) := [[w1,w2,w0]]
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
def s6_d_2 : List (List Nat) := [[w1,w2,w0]]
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

def s7_T : Nat := 3235885707963149544
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SliceProp true s7_R s7_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s7_B s6_B s6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_Z : List SliceD := [(71777214294589695,4,[0,1,2],false),(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(18374966859414961920,4,[0,1,2],false),(17361641481138401520,3,[0,1,3],false)]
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
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(0,0,1)]),(1,[(0,0,1),(0,0,2)]),(1,[(2,0,1)]),(1,[(2,0,2),(2,0,1)]),(1,[(0,0,2)]),(1,[(2,0,2)]),(2,[]),(2,[(0,0,2)]),(2,[(2,0,2)]),(2,[(2,1,2)]),(2,[(2,1,2),(2,0,3)]),(2,[(0,1,2)]),(2,[(2,0,2),(2,1,3)]),(3,[]),(3,[(1,0,1)]),(3,[(1,0,2)]),(3,[(2,0,1)]),(3,[(2,0,1),(1,2,3)]),(3,[(2,0,2)]),(3,[(2,0,2),(1,1,3)]),(4,[]),(4,[(3,0,2)]),(4,[(1,0,1)]),(4,[(2,0,1)]),(4,[(1,0,1),(0,2,3)]),(4,[(0,0,2)]),(5,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,5,6,7,10,11,13],[0,1,2,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,32,64,128,1024,2048,8192]
def s7_QM : List Nat := [1,2,4,16,256,512,4096,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 29 29 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_P : List (List Nat) := [[0,1,15,8,22,28,6,7,9,10,2,18,16,17,20,11],[23,4,3,19,13,31,24,45,27,12,41,99,129,29,30,33],[38,40,42,47,52,89,102,25,32,44,50,58,59,62,68,81],[95,96,101,104,112,113,114,128,131,34,35,36,37,43,48,51],[53,79,82,83,92,97,111,115,117,119,120,121,122,126,132,143],[168,225,5,39,46,49,54,56,57,60,63,70,71,72,73,75],[76,80,84,85,86,87,91,93,100,107,109,116,118,123,124,125],[127,130,133,181,204,226,231,14,55,61,64,65,66,67,69,74],[77,78,88,90,94,98,103,105,138,182,193,194,196,199,200,347],[348,365,368,372,389,390,396,106,110,134,135,136,139,145,147,148],[153,154,156,159,160,161,162,163,169,172,188,190,191,197,198,209],[213,216,217,218,219,220,224,227,228,233,240,242,252,303,305,316],[412,425,434,21,108,137,140,141,142,144,146,149,150,151,152,155],[157,158,164,165,166,167,170,171,174,175,176,179,180,183,184,185],[186,187,189,192,195,201,202,205,207,208,210,211,212,214,215,221],[222,223,229,236,237,239,241,244,245,247,250,253,254,255,256,270],[285,306,307,330,331,351,352,356,357,361,385]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_2 : List (List Nat) := [[w87,w50,w0],[w87,w50],[w9,w31,w59],[w182,w51,w2],[w153,w51,w36]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [123]) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_x_2 := toC16 s7_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_2 : 5 = s7_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_3_0 : List (List Nat) := [[w1,w11,w9,w107],[w10,w12,w88,w1],[w66,w88,w1,w3],[w2,w321,w183,w0],[w322,w2,w183,w0],[w87,w16,w0],[w2,w50,w0,w100],[w2,w50,w100],[w2,w50,w135,w3],[w2,w227,w0,w3],[w2,w50,w227,w3],[w1,w67,w50,w3],[w323,w2,w0,w3],[w66,w42,w0,w52],[w324,w1,w2,w0],[w1,w2,w0,w325]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3_0 : LevelN true s7_T 3 s7_d_3_0 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 17 [13741541081140185954,10055197255456568014,235]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_3_1 : List (List Nat) := [[w12,w15,w20,w9],[w79,w1,w108,w0],[w79,w9,w36,w0],[w184,w9,w2,w0],[w10,w184,w2,w0],[w20,w89,w9,w0],[w20,w11,w90,w3],[w1,w185,w11,w3],[w186,w1,w9,w0],[w228,w20,w1,w2],[w56,w89,w9,w0],[w1,w9,w0,w187],[w29,w87,w2,w0],[w1,w11,w87,w0],[w1,w2,w326,w0],[w37,w1,w87,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3_1 : LevelN true s7_T 3 s7_d_3_1 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 9 [16968415416322995723]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_3_2 : List (List Nat) := [[w87,w2,w36,w0],[w1,w2,w0,w327],[w29,w2,w101,w0],[w1,w11,w2,w101],[w136,w1,w11,w2],[w12,w1,w2,w101],[w136,w12,w1,w2],[w2,w101,w36,w0],[w74,w1,w0,w109],[w10,w74,w1,w59],[w10,w74,w1,w45],[w10,w1,w188,w0],[w10,w229,w1,w0],[w137,w51,w1,w2],[w153,w1,w9,w0],[w66,w1,w90,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3_2 : LevelN true s7_T 3 s7_d_3_2 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 5 [7832070256566]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_3_3 : List (List Nat) := [[w1,w189,w9,w0],[w110,w1,w67,w0],[w1,w2,w45,w111],[w328,w2,w0,w3],[w2,w31,w0,w190],[w2,w191,w31,w0],[w12,w9,w31,w0],[w329,w2,w0,w3],[w67,w31,w0,w3],[w2,w330,w0,w3],[w2,w31,w45,w3],[w112,w31,w0,w3],[w10,w9,w31,w0],[w331,w9,w2,w0],[w2,w31,w59,w3],[w10,w2,w31,w59]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3_3 : LevelN true s7_T 3 s7_d_3_3 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 8 [616900423738649467]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_3_4 : List (List Nat) := [[w10,w2,w31,w45],[w34,w11,w87,w0],[w10,w12,w34,w0],[w66,w34,w0,w3],[w34,w112,w0,w3],[w11,w2,w192,w0],[w10,w34,w9,w0],[w9,w2,w192,w0],[w2,w192,w0],[w332,w1,w2,w0],[w333,w112,w0,w3],[w334,w112,w0,w3],[w182,w2,w0,w3],[w2,w230,w0,w3],[w1,w11,w9,w59],[w182,w9,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3_4 : LevelN true s7_T 3 s7_d_3_4 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 7 [3877409158560747]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_3_5 : List (List Nat) := [[w51,w11,w2,w36],[w9,w2,w230,w0],[w10,w154,w11,w2],[w10,w12,w56,w0],[w10,w12,w51,w1],[w67,w2,w36,w0],[w12,w51,w2,w36],[w10,w12,w154,w2],[w66,w37,w1,w43],[w2,w36,w45,w0],[w1,w2,w45,w95],[w2,w193,w36,w0],[w155,w51,w1,w2],[w51,w2,w194,w36],[w155,w51,w2,w36],[w153,w9,w36,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3_5 : LevelN true s7_T 3 s7_d_3_5 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 7 [344046572695752668]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_3_6 : List (List Nat) := [[w56,w189,w9,w0],[w91,w2,w45,w0],[w231,w1,w2,w45],[w195,w2,w45,w0],[w335,w1,w2,w0],[w66,w1,w96,w0],[w1,w336,w2,w0],[w91,w67,w2,w0],[w1,w156,w67,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3_6 : LevelN true s7_T 3 s7_d_3_6 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 1 [123]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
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
def s7_d_4_0 : List (List Nat) := [[w1,w11,w2,w107,w3],[w1,w9,w2,w0,w107],[w10,w1,w2,w0,w107],[w1,w2,w33,w107,w3],[w88,w1,w11,w2,w3],[w12,w88,w1,w2,w3],[w88,w1,w9,w2,w0],[w10,w88,w1,w2,w0],[w88,w1,w2,w33,w3],[w24,w88,w1,w2,w3],[w2,w337,w0,w3],[w29,w53,w9,w2,w0],[w10,w29,w53,w2,w0],[w53,w1,w11,w9,w0],[w10,w12,w53,w1,w0],[w10,w53,w1,w9,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_0 : LevelN true s7_T 4 s7_d_4_0 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 30 [14500467660851719201,3207155712680635155,79195426035640]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_1 : List (List Nat) := [[w1,w9,w90,w2,w0],[w53,w9,w2,w36,w0],[w10,w110,w1,w2,w0],[w10,w53,w157,w2,w0],[w1,w2,w0,w338,w3],[w66,w53,w1,w0,w3],[w339,w1,w2,w0,w3],[w53,w1,w96,w0,w3],[w340,w1,w2,w0,w3],[w341,w1,w2,w0,w3],[w2,w183,w0,w3],[w2,w16,w0,w100],[w27,w2,w50,w0,w3],[w27,w2,w50,w3],[w2,w16,w0,w135,w3],[w60,w2,w50,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_1 : LevelN true s7_T 4 s7_d_4_1 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 50 [12698655800204609542,15832599192930562528,2182839543176673470,18019148001099578675,17709773380058327552,2576]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_2 : List (List Nat) := [[w60,w2,w50,w3],[w1,w2,w50,w33,w3],[w1,w2,w50,w3,w43],[w38,w1,w2,w50,w3],[w24,w1,w2,w50,w3],[w1,w2,w342,w50,w3],[w1,w2,w50,w3,w343],[w344,w1,w2,w50,w3],[w345,w1,w2,w50,w3],[w62,w1,w2,w33,w3],[w38,w62,w1,w2,w3],[w62,w1,w2,w3,w346],[w62,w1,w2,w347,w3],[w348,w1,w2,w0,w3],[w1,w2,w349,w0,w3],[w1,w67,w16,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_2 : LevelN true s7_T 4 s7_d_4_2 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 40 [13417265297228952506,11791350741793481529,2178111329341252507,4640432]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_3 : List (List Nat) := [[w1,w2,w350,w0,w3],[w1,w2,w196,w0,w3],[w2,w197,w0,w21,w3],[w2,w197,w0,w3,w52],[w42,w2,w33,w0,w52],[w137,w42,w2,w0,w3],[w1,w2,w0,w351,w3],[w66,w42,w1,w0,w3],[w1,w2,w352,w0,w3],[w42,w1,w96,w0,w3],[w353,w1,w2,w0,w3],[w232,w1,w2,w0,w3],[w1,w11,w2,w113,w3],[w1,w9,w2,w0,w113],[w10,w1,w2,w0,w113],[w1,w138,w11,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_3 : LevelN true s7_T 4 s7_d_4_3 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 32 [13977902275294867459,2526743705287114780,784605424]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_4 : List (List Nat) := [[w12,w1,w138,w2,w3],[w1,w138,w9,w2,w0],[w10,w1,w138,w2,w0],[w15,w20,w11,w2,w3],[w12,w15,w20,w2,w3],[w15,w20,w9,w2,w0],[w10,w15,w20,w2,w0],[w12,w15,w1,w9,w0],[w10,w15,w1,w9,w0],[w1,w9,w114,w2,w0],[w56,w15,w9,w2,w0],[w10,w233,w1,w2,w0],[w10,w15,w198,w2,w0],[w1,w2,w0,w354,w3],[w1,w355,w2,w0,w3],[w356,w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_4 : LevelN true s7_T 4 s7_d_4_4 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 22 [849808949479878838,18079300842687670]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_5 : List (List Nat) := [[w15,w1,w67,w0,w3],[w357,w1,w2,w0,w3],[w79,w1,w11,w0,w3],[w37,w79,w1,w0,w3],[w79,w1,w9,w2,w0],[w79,w1,w9,w0,w3],[w79,w1,w9,w0],[w10,w79,w1,w2,w0],[w17,w79,w1,w0,w3],[w184,w2,w0,w3],[w20,w11,w2,w21,w3],[w20,w89,w2,w0,w3],[w20,w9,w2,w0,w21],[w10,w20,w2,w0,w21],[w20,w2,w33,w21,w3],[w20,w11,w2,w3,w52]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_5 : LevelN true s7_T 4 s7_d_4_5 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 28 [16612727978574413889,13818466541758263536,4680000162456416497]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_6 : List (List Nat) := [[w12,w20,w2,w3,w52],[w20,w9,w2,w0,w52],[w20,w90,w2,w0,w3],[w20,w2,w33,w0,w52],[w12,w20,w1,w11,w3],[w20,w11,w2,w31,w3],[w20,w1,w11,w9,w2],[w10,w20,w1,w11,w2],[w358,w1,w2,w0,w3],[w20,w1,w2,w0,w75],[w199,w20,w1,w2,w0],[w1,w185,w2,w0,w3],[w12,w1,w185,w2,w3],[w12,w20,w1,w9,w2],[w10,w12,w20,w1,w2],[w20,w1,w2,w0,w109]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_6 : LevelN true s7_T 4 s7_d_4_6 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 23 [1961816658174599857,14637433933057391394,29170]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_7 : List (List Nat) := [[w20,w1,w2,w108,w0],[w1,w2,w234,w0,w3],[w10,w20,w1,w9,w0],[w1,w9,w2,w234,w0],[w20,w9,w2,w36,w0],[w359,w1,w2,w0,w3],[w20,w1,w2,w158,w3],[w102,w20,w1,w2,w3],[w186,w1,w2,w0,w3],[w10,w186,w1,w2,w0],[w1,w360,w2,w0,w3],[w20,w1,w2,w35,w3],[w20,w1,w200,w2,w3],[w20,w1,w2,w33,w43],[w361,w1,w2,w0,w3],[w38,w24,w20,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_7 : LevelN true s7_T 4 s7_d_4_7 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 27 [7214876901840556530,2338792421822008363,325107888629]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_8 : List (List Nat) := [[w1,w362,w2,w0,w3],[w363,w1,w2,w0,w3],[w1,w235,w2,w0,w3],[w1,w2,w0,w21,w109],[w1,w2,w108,w0,w21],[w1,w89,w9,w2,w0],[w1,w89,w9,w0,w3],[w1,w89,w9,w0],[w10,w1,w89,w2,w0],[w17,w1,w89,w0,w3],[w236,w1,w2,w0,w3],[w10,w1,w9,w0,w21],[w56,w9,w2,w0,w21],[w236,w1,w9,w2,w0],[w1,w2,w0,w364,w3],[w1,w2,w45,w21,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_8 : LevelN true s7_T 4 s7_d_4_8 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 34 [17878028494861173776,38707518662015955,20305796801741300]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_9 : List (List Nat) := [[w1,w2,w0,w187,w3],[w10,w198,w2,w0,w21],[w10,w1,w2,w59,w21],[w10,w1,w2,w45,w21],[w10,w1,w2,w0,w187],[w1,w201,w2,w0,w3],[w365,w1,w2,w0,w3],[w1,w2,w0,w366,w3],[w29,w115,w2,w0,w3],[w1,w367,w115,w2,w0],[w368,w1,w115,w2,w0],[w1,w115,w9,w2,w0],[w10,w1,w115,w2,w0],[w29,w2,w0,w100],[w1,w11,w2,w0,w100],[w37,w1,w2,w0,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_9 : LevelN true s7_T 4 s7_d_4_9 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 41 [873500687346641951,7461163260707909809,6616334398884611136,1017564221674463563]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_10 : List (List Nat) := [[w1,w87,w2,w0],[w1,w11,w2,w0,w159],[w37,w1,w2,w0,w159],[w369,w1,w2,w0],[w27,w29,w9,w2,w0],[w10,w27,w29,w2,w0],[w1,w11,w235,w2,w3],[w27,w11,w2,w31,w3],[w27,w1,w11,w9,w2],[w10,w27,w1,w11,w2],[w27,w12,w1,w9,w2],[w10,w27,w12,w1,w2],[w27,w1,w2,w0,w109],[w27,w1,w2,w108,w0],[w1,w2,w101,w0,w3],[w10,w27,w1,w9,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_10 : LevelN true s7_T 4 s7_d_4_10 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 42 [5557176334443507263,1084807659529564372,3404616564565864947,2661822333324687288,4750015545679650]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_11 : List (List Nat) := [[w1,w9,w2,w101,w0],[w1,w2,w101,w0],[w27,w9,w2,w36,w0],[w1,w2,w0,w370,w3],[w27,w1,w2,w158,w3],[w136,w1,w2,w0,w3],[w10,w136,w1,w2,w0],[w136,w1,w2,w0],[w10,w27,w157,w2,w0],[w237,w1,w2,w0,w3],[w27,w1,w200,w2,w3],[w74,w1,w11,w0,w3],[w37,w74,w1,w0,w3],[w74,w1,w9,w2,w0],[w74,w1,w0,w3,w6],[w10,w74,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_11 : LevelN true s7_T 4 s7_d_4_11 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 33 [4968022772627998269,1009444034299887423,17356905623436939127,39220]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_12 : List (List Nat) := [[w10,w74,w1,w0,w3],[w10,w74,w1,w0],[w29,w114,w2,w0,w3],[w60,w29,w9,w2,w0],[w29,w1,w11,w7,w3],[w29,w1,w2,w0,w75],[w199,w29,w1,w2,w0],[w29,w1,w2,w0,w109],[w29,w1,w2,w108,w0],[w1,w2,w188,w0,w3],[w10,w29,w1,w9,w0],[w1,w9,w2,w188,w0],[w56,w29,w9,w2,w0],[w1,w371,w2,w0,w3],[w238,w1,w2,w0,w3],[w29,w1,w2,w59,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_12 : LevelN true s7_T 4 s7_d_4_12 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 23 [13195390713908621792,17303665411407594931,1250421669922]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_13 : List (List Nat) := [[w29,w1,w2,w45,w3],[w10,w238,w1,w2,w0],[w10,w29,w1,w2,w59],[w10,w29,w1,w2,w45],[w372,w1,w2,w0,w3],[w373,w1,w2,w0,w3],[w1,w374,w2,w0,w3],[w1,w375,w2,w0,w3],[w10,w1,w2,w0,w57],[w229,w1,w2,w0,w3],[w10,w239,w1,w2,w0],[w1,w2,w376,w0,w3],[w202,w1,w2,w0,w3],[w1,w377,w2,w0,w3],[w1,w378,w2,w0,w3],[w1,w379,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_13 : LevelN true s7_T 4 s7_d_4_13 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 25 [14120034078922915649,3688222631348355375,66083]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_14 : List (List Nat) := [[w380,w1,w2,w0,w3],[w1,w11,w90,w0,w3],[w1,w11,w2,w160,w3],[w137,w1,w11,w2,w3],[w1,w2,w0,w381,w3],[w1,w2,w0,w382,w3],[w12,w1,w2,w160,w3],[w1,w2,w383,w0,w3],[w37,w1,w90,w0,w3],[w51,w1,w2,w0,w52],[w1,w9,w2,w160,w0],[w137,w1,w9,w2,w0],[w384,w1,w2,w0,w3],[w1,w90,w2,w33,w0],[w66,w1,w2,w0,w52],[w153,w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_14 : LevelN true s7_T 4 s7_d_4_14 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 29 [1009159136337785617,5700717304387588419,3410060294147911684,4]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_15 : List (List Nat) := [[w1,w385,w2,w0,w3],[w1,w386,w2,w0,w3],[w387,w1,w2,w0,w3],[w1,w114,w0,w7,w3],[w12,w1,w114,w0,w3],[w37,w1,w2,w135,w3],[w1,w189,w2,w0,w3],[w1,w9,w2,w0,w135],[w388,w1,w2,w0,w3],[w1,w2,w161,w7,w3],[w37,w1,w2,w161,w3],[w1,w9,w2,w161,w0],[w1,w389,w2,w0,w3],[w1,w2,w0,w390,w3],[w391,w1,w2,w0,w3],[w392,w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_15 : LevelN true s7_T 4 s7_d_4_15 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 29 [1888159094330688321,11789038514244445519,3587]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_16 : List (List Nat) := [[w393,w1,w2,w0,w3],[w394,w1,w2,w0,w3],[w110,w1,w0,w7,w3],[w12,w110,w1,w0,w3],[w38,w110,w1,w2,w0],[w1,w11,w2,w111,w3],[w1,w395,w2,w0,w3],[w10,w1,w2,w0,w111],[w396,w1,w2,w0,w3],[w162,w1,w11,w2,w3],[w12,w162,w1,w2,w3],[w10,w162,w1,w2,w0],[w1,w2,w397,w0,w3],[w203,w1,w2,w0,w3],[w398,w1,w2,w0,w3],[w399,w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_16 : LevelN true s7_T 4 s7_d_4_16 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 22 [17299174325718556691,2340776062304]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_17 : List (List Nat) := [[w63,w1,w2,w45,w0],[w63,w1,w67,w2,w0],[w34,w11,w2,w0,w3],[w240,w2,w31,w0,w3],[w34,w2,w31,w0,w3],[w12,w11,w31,w0,w3],[w12,w2,w31,w0,w3],[w163,w2,w31,w0,w3],[w2,w31,w0,w3,w164],[w165,w2,w31,w0,w3],[w166,w2,w31,w0,w3],[w11,w31,w0,w7,w3],[w11,w9,w2,w31,w0],[w10,w11,w2,w31,w0],[w11,w2,w50,w31,w3],[w11,w2,w31,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_17 : LevelN true s7_T 4 s7_d_4_17 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 23 [17641552962850787117,10590266694596246128,1992591493884607023,1]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_18 : List (List Nat) := [[w9,w2,w31,w0,w3],[w9,w2,w31,w0],[w10,w2,w31,w0,w3],[w10,w2,w31,w0],[w2,w31,w33,w0,w3],[w2,w31,w0,w3,w43],[w38,w2,w31,w0,w3],[w24,w2,w31,w0,w3],[w1,w11,w2,w0,w190],[w1,w11,w2,w191,w0],[w34,w241,w2,w0,w3],[w34,w11,w2,w0,w190],[w34,w11,w2,w191,w0],[w12,w34,w11,w0,w3],[w12,w34,w2,w0,w3],[w34,w163,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_18 : LevelN true s7_T 4 s7_d_4_18 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 41 [1983981839140441283,10001028228744513551,6645113045775481103,11877732843319566669,30842356939946319]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_19 : List (List Nat) := [[w34,w2,w0,w3,w164],[w165,w34,w2,w0,w3],[w34,w166,w2,w0,w3],[w34,w11,w0,w7,w3],[w34,w11,w9,w2,w0],[w10,w34,w11,w2,w0],[w34,w9,w2,w0,w3],[w34,w9,w2,w0],[w10,w34,w2,w0,w3],[w10,w34,w2,w0],[w34,w2,w33,w0,w3],[w34,w2,w0,w3,w43],[w38,w34,w2,w0,w3],[w24,w34,w2,w0,w3],[w12,w1,w11,w9,w0],[w10,w12,w1,w11,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_19 : LevelN true s7_T 4 s7_d_4_19 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 34 [13103517393985009455,14342951603864472603,18117149370232129392,162411901441]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_20 : List (List Nat) := [[w11,w2,w400,w0,w3],[w401,w11,w2,w0,w3],[w66,w1,w11,w0,w3],[w51,w1,w11,w2,w3],[w1,w163,w2,w0,w164],[w402,w11,w2,w0,w3],[w403,w11,w2,w0,w3],[w1,w11,w67,w0,w3],[w1,w11,w2,w45,w3],[w165,w166,w1,w2,w0],[w112,w1,w11,w0,w3],[w112,w1,w0,w3],[w1,w11,w33,w7,w3],[w11,w2,w36,w0,w3],[w56,w11,w2,w0,w3],[w1,w11,w2,w95,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_20 : LevelN true s7_T 4 s7_d_4_20 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 30 [3392076642629194515,18018749258807258888,14263669337728716212,1]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_21 : List (List Nat) := [[w10,w1,w11,w9,w0],[w11,w9,w2,w36,w0],[w56,w11,w9,w2,w0],[w1,w9,w96,w2,w0],[w1,w11,w9,w2,w95],[w51,w1,w11,w9,w2],[w1,w11,w2,w59,w3],[w10,w1,w156,w2,w0],[w10,w1,w11,w2,w59],[w10,w1,w11,w2,w45],[w404,w1,w2,w0,w3],[w91,w11,w2,w0,w3],[w103,w11,w2,w0,w3],[w1,w2,w405,w0,w3],[w54,w2,w33,w0,w3],[w38,w54,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_21 : LevelN true s7_T 4 s7_d_4_21 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 44 [11022765714056209136,2325691078880182063,16352819813355040544,1131283953101109519,343917577563]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_22 : List (List Nat) := [[w64,w2,w33,w0,w3],[w38,w64,w2,w0,w3],[w406,w1,w2,w0,w3],[w1,w2,w0,w407,w3],[w38,w12,w37,w1,w3],[w12,w2,w36,w0,w3],[w12,w56,w2,w0,w3],[w12,w51,w1,w2,w3],[w10,w12,w1,w9,w0],[w1,w9,w67,w2,w0],[w12,w9,w2,w36,w0],[w12,w56,w9,w2,w0],[w12,w1,w9,w2,w95],[w12,w51,w1,w9,w2],[w12,w1,w2,w45,w3],[w10,w66,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_22 : LevelN true s7_T 4 s7_d_4_22 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 22 [15769868713283599106,15856893490541673803,74]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_23 : List (List Nat) := [[w10,w12,w1,w2,w59],[w10,w12,w1,w2,w45],[w66,w37,w1,w0,w3],[w37,w1,w2,w33,w43],[w37,w1,w67,w0,w3],[w37,w91,w2,w0,w3],[w37,w103,w2,w0,w3],[w10,w2,w36,w0],[w38,w2,w36,w0],[w10,w56,w2,w0],[w10,w1,w2,w0,w95],[w51,w1,w2,w0,w43],[w10,w51,w1,w2,w0],[w1,w9,w2,w0,w59],[w1,w9,w2,w45,w0],[w56,w2,w36,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_23 : LevelN true s7_T 4 s7_d_4_23 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 61 [5552741592428839920,10466290312187588699,8596046778404166585,4756977751007393536,16209039934180460205,8173580716128]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_24 : List (List Nat) := [[w51,w1,w2,w36,w0],[w1,w9,w2,w194,w0],[w155,w1,w9,w2,w0],[w51,w2,w36,w0],[w9,w90,w2,w36,w0],[w9,w2,w194,w36,w0],[w155,w9,w2,w36,w0],[w1,w9,w2,w0,w242],[w1,w9,w2,w193,w0],[w56,w9,w114,w2,w0],[w56,w9,w2,w0,w242],[w56,w9,w2,w193,w0],[w51,w1,w2,w0,w95],[w24,w1,w2,w45,w0],[w10,w91,w2,w0],[w10,w103,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_24 : LevelN true s7_T 4 s7_d_4_24 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 59 [141305038889820006,18163002934878977467,3103532134223200017,2688374253987660607,17362419172855254799,11034370698366820096,0]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_25 : List (List Nat) := [[w1,w157,w2,w45,w0],[w10,w408,w1,w2,w0],[w10,w231,w1,w2,w0],[w10,w1,w2,w0,w409],[w10,w410,w1,w2,w0],[w1,w2,w45,w0,w59],[w10,w154,w2,w0,w59],[w10,w154,w2,w0],[w10,w195,w2,w0,w59],[w10,w195,w2,w0],[w66,w1,w2,w0,w43],[w1,w96,w2,w33,w0],[w228,w1,w2,w0],[w96,w2,w411,w0,w3],[w412,w96,w2,w0,w3],[w24,w1,w67,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_25 : LevelN true s7_T 4 s7_d_4_25 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 50 [3396932340428012607,4589440110152649939,2038332748096830672,14223476053822930191,14284217042448022993,31136231932]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_26 : List (List Nat) := [[w38,w91,w2,w0],[w38,w1,w156,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_26 : LevelN true s7_T 4 s7_d_4_26 := levelStep_fast (nl := 105) (nx := s7_x_3) (decHints s7_P 8 [522379437598252891]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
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
def s7_d_5_0 : List (List Nat) := [[w1,w2,w0,w107,w3],[w88,w1,w2,w0,w3],[w29,w53,w2,w0,w3],[w53,w1,w11,w2,w0,w3],[w12,w53,w1,w2,w0,w3],[w53,w1,w9,w2,w0,w3],[w53,w1,w9,w2,w0],[w10,w53,w1,w2,w0,w3],[w10,w53,w1,w2,w0],[w53,w1,w2,w33,w0,w3],[w53,w1,w2,w0,w3,w43],[w38,w53,w1,w2,w0,w3],[w24,w53,w1,w2,w0,w3],[w27,w2,w16,w0,w3],[w60,w2,w16,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_0 : LevelN true s7_T 5 s7_d_5_0 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 217 [3617846614436208923,16214155329856517058,15330552490807730737,9363324203576655838,2285226457878815026,1383023592396210963,4612020411540886803,2739537683582948100,14294955633386808262,4900250852582502086,16351570855413436096,13218313400115491440,1224345892136554287,3009271031008313860,1373793530766708977,13480150266892981701,995844302986681375,12759560986348425699,3459015082181079987,0]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_1 : List (List Nat) := [[w1,w2,w50,w0,w3],[w1,w2,w50,w3],[w62,w1,w2,w0,w3],[w62,w1,w2,w3],[w1,w2,w139,w0],[w413,w1,w2,w0],[w1,w2,w16,w33,w0,w3],[w1,w2,w16,w0,w3,w43],[w38,w1,w2,w16,w0,w3],[w24,w1,w2,w16,w0,w3],[w1,w2,w0,w92,w3],[w1,w2,w197,w0,w3],[w1,w2,w0,w414],[w1,w2,w204,w0],[w42,w2,w0,w21,w3],[w42,w2,w0,w3,w52]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_1 : LevelN true s7_T 5 s7_d_5_1 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 247 [15128686064099537202,3692425170881819405,3481269314045936704,9089359105294687794,2392277058113040719,17573641888601420305,3409755012263507202,16149402361133215570,3593905625997778483,3594539020966879774,4612515944704706993,1383788363057667859,18392502231434023666,5786955028955873298,77162777086779712,6985893778482663492,77091373858565905,2180272196643852356,16285612195947872737,1738162273621450241,1377190064305156529,15208140481131251247,4681841860]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_2 : List (List Nat) := [[w42,w1,w2,w33,w0,w3],[w42,w1,w2,w0,w3,w43],[w38,w42,w1,w2,w0,w3],[w24,w42,w1,w2,w0,w3],[w1,w2,w0,w113,w3],[w1,w138,w2,w0,w3],[w15,w20,w2,w0,w3],[w15,w1,w11,w2,w0,w3],[w12,w15,w1,w2,w0,w3],[w15,w1,w9,w2,w0,w3],[w15,w1,w9,w2,w0],[w10,w15,w1,w2,w0,w3],[w10,w15,w1,w2,w0],[w15,w1,w2,w33,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_2 : LevelN true s7_T 5 s7_d_5_2 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 196 [8282767408754688240,17377472398033502468,1185837360937637026,3545758850121663507,4264773547363511310,1216837284906926163,18171902383070851362,12913281508236811668,911127968799068733,1380020378841912083,1212306195318379313,5458400668958343171,7732550059900764768,275548780175356130,10396793373192098561,15686874398221392975,4612748080368902773]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_3 : List (List Nat) := [[w15,w1,w2,w0,w3,w43],[w38,w15,w1,w2,w0,w3],[w24,w15,w1,w2,w0,w3],[w79,w1,w2,w0,w3],[w20,w2,w0,w21,w3],[w20,w2,w0,w3,w52],[w20,w1,w11,w2,w0,w3],[w20,w1,w11,w2,w3],[w20,w1,w2,w0,w7,w3],[w12,w20,w1,w2,w0,w3],[w12,w20,w1,w2,w3],[w37,w20,w1,w2,w0,w3],[w20,w1,w9,w2,w0,w3],[w20,w1,w9,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_3 : LevelN true s7_T 5 s7_d_5_3 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 195 [17452742626248946499,2543991939979559154,15769876427970986034,1373909945522569467,17302617628615840755,3536097235315921169,12835052175045492993,1373058291299734525,4224880992918900515,11792182192894521906,17518964527606218605,1184435699893088627,2032589543339836755,17776903589704377690,18126884257871785940,4664920100351627976,10306034883236926212,9710036593878130798,2262498021641445999,223337844]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_4 : List (List Nat) := [[w20,w1,w2,w0,w3,w6],[w10,w20,w1,w2,w0,w3],[w10,w20,w1,w2,w0],[w17,w20,w1,w2,w0,w3],[w20,w1,w2,w33,w0,w3],[w20,w1,w2,w0,w3,w43],[w38,w20,w1,w2,w0,w3],[w24,w20,w1,w2,w0,w3],[w1,w11,w2,w0,w21,w3],[w37,w1,w2,w0,w21,w3],[w1,w89,w2,w0,w3],[w1,w9,w2,w0,w21,w3],[w1,w9,w2,w0,w21],[w1,w2,w0,w21,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_4 : LevelN true s7_T 5 s7_d_5_4 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 168 [1677295570147406113,2269163593420325023,16673486747891507012,8151357853098308128,17379675318946574839,288565525106487097,17380692126606704403,17829710260328399206,7637558594341507929,16364514890207932837,16424895235766819600,8049891109058515233,17307354920006941180,8034496524017495977,10745323204650605453,2893456706832560256,10111370094120]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_5 : List (List Nat) := [[w10,w1,w2,w0,w21,w3],[w10,w1,w2,w0,w21],[w17,w1,w2,w0,w21,w3],[w1,w2,w33,w0,w21,w3],[w38,w1,w2,w0,w21,w3],[w1,w115,w2,w0,w3],[w1,w2,w0,w100],[w1,w2,w0,w159],[w27,w29,w2,w0,w3],[w27,w1,w11,w2,w0,w3],[w27,w1,w11,w2,w3],[w27,w12,w1,w2,w3],[w27,w37,w1,w2,w0,w3],[w27,w1,w9,w2,w0,w3],[w27,w1,w9,w2,w0],[w27,w1,w2,w0,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_5 : LevelN true s7_T 5 s7_d_5_5 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 224 [2295162298314454291,16859315354807059461,17805985740585783199,3492305290493073169,12620197323929751024,12889595776222294080,16497304602245271056,12626674230376461312,17429312045001601300,16239496124622132586,17428956900308753925,3567960397792338058,17649909352898426289,6490540244059222111,11751566714743746794,2531928930170282163,13426694069395221331,18406046696080799408,13897839824204345623,6946402139371733019,17448634248340569263,17650141351400932922,17375173398400825663,122978282]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_6 : List (List Nat) := [[w10,w27,w1,w2,w0,w3],[w10,w27,w1,w2,w0],[w27,w17,w1,w2,w0,w3],[w27,w1,w2,w33,w0,w3],[w38,w27,w1,w2,w0,w3],[w74,w1,w2,w0,w3],[w60,w29,w2,w0,w3],[w29,w1,w11,w2,w0,w3],[w29,w1,w2,w0,w7,w3],[w12,w29,w1,w2,w0,w3],[w37,w29,w1,w2,w0,w3],[w29,w1,w9,w2,w0,w3],[w29,w1,w9,w2,w0],[w29,w1,w2,w0,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_6 : LevelN true s7_T 5 s7_d_5_6 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 166 [5277941961546070769,17822985935759831231,8122651698478872211,1350802120729714462,12632669176322805824,4616789071257227328,9189585691249599236,7778052302463543289,6609014865597772053,8025961244105249555,1675277464024249104,2864245318974781107,3477905047937812351,10236101998008827777,7847513994967525384,4143076035263424616,631811137330]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_7 : List (List Nat) := [[w10,w29,w1,w2,w0,w3],[w10,w29,w1,w2,w0],[w17,w29,w1,w2,w0,w3],[w29,w1,w2,w33,w0,w3],[w29,w1,w2,w0,w3,w43],[w38,w29,w1,w2,w0,w3],[w24,w29,w1,w2,w0,w3],[w233,w1,w2,w0,w3],[w1,w2,w0,w57,w3],[w239,w1,w2,w0,w3],[w30,w1,w11,w2,w0,w3],[w30,w1,w2,w0,w7,w3],[w12,w30,w1,w2,w0,w3],[w37,w30,w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_7 : LevelN true s7_T 5 s7_d_5_7 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 140 [11238943088162246131,17632707141074701298,12391852258274635277,6627750061874782079,846395665028873079,11500806981372903731,5329078053111869749,4543557325432040979,10168565975050932448,16202808126850678288,16172160120490237461,1004550020883549715,11461080647276753039,13766923544433803313,1026]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_8 : List (List Nat) := [[w10,w30,w1,w2,w0],[w1,w11,w2,w0,w3,w52],[w1,w2,w0,w7,w3,w52],[w12,w1,w2,w0,w3,w52],[w37,w1,w2,w0,w3,w52],[w1,w9,w2,w0,w52],[w1,w90,w2,w0,w3],[w1,w2,w33,w0,w52],[w1,w2,w160,w0,w3],[w137,w1,w2,w0,w3],[w1,w114,w2,w0,w3],[w1,w2,w0,w135,w3],[w1,w2,w161,w0,w3],[w60,w1,w11,w2,w0,w3],[w60,w1,w2,w0,w7,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_8 : LevelN true s7_T 5 s7_d_5_8 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 281 [13765481098003886852,3571143621363023629,3547977577900477683,3820199425784012608,1526753208546893299,5773038586235658307,1011095442698539010,16079025721326034692,12755040219413366529,10317242341902050050,90354341820364113,2157757258360811983,701664409182385312,289532326684253966,2157814604226368836,8078880495937319616,1517153509979521844,5828009984073265701,2158698601697972016,1225264632397321344,6146553541934768443,2157281602471657951,16221154743568948993,17442968388217344082,4689444708874858781,17459596903606924036,17803256410179522845,16074543557797773597,80487142552181009,3576172500593221109,64]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_9 : List (List Nat) := [[w60,w12,w1,w2,w0,w3],[w60,w37,w1,w2,w0,w3],[w60,w1,w9,w2,w0],[w110,w1,w2,w0,w3],[w1,w2,w0,w111,w3],[w162,w1,w2,w0,w3],[w63,w1,w11,w2,w0,w3],[w63,w1,w2,w0,w7,w3],[w12,w63,w1,w2,w0,w3],[w37,w63,w1,w2,w0,w3],[w10,w63,w1,w2,w0],[w38,w63,w1,w2,w0],[w240,w1,w11,w2,w0,w3],[w1,w11,w2,w31,w0,w3],[w11,w2,w31,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_9 : LevelN true s7_T 5 s7_d_5_9 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 210 [1373912287914565105,17442968167849521515,13989310800766005533,3474546763133738827,86434857464773376,10092019284908006640,2440934633991516192,1382923802250055168,5922829398622204691,373241514314292994,369821983102284560,8222999119984079678,17334950836098440688,4617141923740770140,3576453971267624434,2157791593973542976,198754252101645570,4670828697346966532,2440674066580422688,292186564467953736,5526184099939688927,17526022046898729439,10339410216173526883,16087735217803049202,17417444919389058353,16110253216025772829,1510538607153]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_10 : List (List Nat) := [[w2,w31,w0,w3],[w34,w1,w11,w2,w0,w3],[w34,w11,w2,w0,w3],[w34,w2,w0,w3],[w241,w1,w11,w2,w0,w3],[w12,w1,w11,w2,w0,w3],[w12,w1,w11,w0,w3],[w12,w1,w2,w0,w3],[w1,w163,w11,w2,w0,w3],[w1,w11,w2,w0,w3,w164],[w165,w1,w11,w2,w0,w3],[w166,w1,w11,w2,w0,w3],[w1,w11,w0,w7,w3],[w1,w11,w9,w2,w0,w3],[w1,w11,w9,w2,w0],[w10,w1,w11,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_10 : LevelN true s7_T 5 s7_d_5_10 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 206 [2157707796631056867,16137274813913882579,2157578124637876289,18024325029092777764,2158225972197807133,2160218504996825716,12734437625751003012,16437572674341051888,13316868249309102559,10357736335843073520,2158158664854991026,821095446542748485,17965386151384011231,17550798773529060637,6849458054408336413,14469903914941699572,306260327059759697,5899668361484326251,18072747675463392766,2158686430264680380,16079572437299224532,17740206547416318817,8295054808112751645,9447978493507748319,7052388690568434143,17448612856925904679,16115601247479780125,14275830568687242081,16110253244741004239,17889738017097084465,9213564184323679773,7345619782253108994,6849449955746586098,16131035635732710436,459090361367527217]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_11 : List (List Nat) := [[w10,w1,w11,w2,w0],[w1,w11,w2,w33,w0,w3],[w1,w11,w2,w0,w3,w43],[w38,w1,w11,w2,w0,w3],[w24,w1,w11,w2,w0,w3],[w54,w2,w0,w3],[w64,w2,w0,w3],[w1,w2,w33,w0,w7,w3],[w38,w1,w2,w0,w7,w3],[w1,w2,w0,w75],[w199,w1,w2,w0],[w12,w1,w415,w2,w0,w3],[w12,w416,w1,w2,w0,w3],[w1,w11,w2,w0,w3],[w12,w1,w2,w0,w3,w417]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_11 : LevelN true s7_T 5 s7_d_5_11 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 152 [17686162567556531700,296668242587903773,17518886353874787831,4746553622998114103,12462027534658510321,17584394763893604047,4746737872059791133,2159601223992679923,5899508932425146263,6589293600220206090,8205415764465578463,2160445650430451549,2158356680335609815,16303284767056584456,135703968135636465,2179792942744338974,3827545658726150626,10318118842159754065,4615668081000771892,296590057988]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_12 : List (List Nat) := [[w12,w1,w2,w0,w418,w3],[w12,w37,w1,w0,w3],[w12,w1,w9,w2,w0,w3],[w12,w1,w9,w2,w0],[w10,w12,w1,w2,w0,w3],[w10,w12,w1,w2,w0],[w12,w1,w2,w33,w0,w3],[w38,w12,w1,w2,w0,w3],[w1,w2,w0,w109],[w1,w2,w108,w0],[w37,w1,w2,w33,w0,w3],[w37,w1,w2,w0,w3,w43],[w38,w37,w1,w2,w0,w3],[w24,w37,w1,w2,w0,w3],[w2,w36,w0,w3],[w56,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_12 : LevelN true s7_T 5 s7_d_5_12 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 184 [2472725261082318084,9358203223694966005,7592866790275292658,17357512812181522056,15347474956172621853,9358365805090566751,9358286787595879930,17315037961089205259,11060420533272048277,6851930106385028599,16086866793672627699,8050450291133517681,16285827822302243577,12032649800909463105,16149380643669408687,10511392862804116034,146681403774201920,2161673962669339140,16358262547302965111,194360529440349681,224619105960976158,16145411128142454574,266699598724472304,197678718750]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_13 : List (List Nat) := [[w1,w2,w0,w95,w3],[w51,w1,w2,w0,w3],[w10,w1,w9,w2,w0],[w10,w1,w9,w0],[w1,w9,w2,w0,w43],[w38,w1,w9,w2,w0],[w1,w9,w2,w36,w0],[w9,w2,w36,w0],[w56,w1,w9,w2,w0],[w56,w9,w2,w0],[w10,w1,w2,w0],[w1,w9,w2,w0,w95],[w51,w1,w9,w2,w0],[w1,w2,w158,w0,w3],[w102,w1,w2,w0,w3],[w1,w2,w0,w59,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_13 : LevelN true s7_T 5 s7_d_5_13 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 345 [17303995647461896497,3530913231275063581,16179496056697005075,324786650727063026,5206170591845519839,651774959299977030,3368808098582270431,17983400010672179154,2179777533985550949,810529138950665184,4650281007948514878,2595309803373078367,16165985255310796274,9880622219314201920,651010905495046187,10511159829883641606,329289441276452750,11664052683657992432,9358246818044098689,592819252648342199,17747030227162382432,7184930637506173469,10306222212720323407,11664154405336495621,16170488853824659303,4879792992039607793,2988545043721150494,16174992455564132382,2157630900839409905,10333656680166285208,977807787993211910,10306929609412747743,1376555431549071366,4629172789406807795,4615661861385356292,1783236619408797444,145583164735296277,2328612043435351538,548]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_14 : List (List Nat) := [[w1,w2,w45,w0,w3],[w10,w1,w2,w33,w0],[w10,w24,w1,w2,w0],[w10,w1,w157,w2,w0],[w10,w198,w1,w2,w0],[w1,w9,w2,w0],[w10,w1,w2,w0,w59],[w10,w1,w2,w45,w0],[w1,w2,w0,w35,w3],[w1,w200,w2,w0,w3],[w66,w1,w2,w0,w3],[w1,w2,w33,w0,w43],[w1,w96,w2,w0,w3],[w1,w67,w2,w0,w3],[w38,w24,w1,w2,w0],[w91,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_14 : LevelN true s7_T 5 s7_d_5_14 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 329 [15140526473115283761,10511322494257799200,4659569684893404747,4973100205187653406,1010002634022586256,52387300963393012,2179889486036082167,3527529765769070407,11430662529609990041,4927189181167280607,12817086973780480544,7053268169858502513,2158383252260259944,18347516398327096489,10922550568607938475,17686162862817784287,11664116464819886109,8715724171341853773,17442300593438290148,17604150789945553589,1576295320828187961,2585099324993499923,297870899255706114,2159247305760005902,6849429133754953904,699278877019725579,10024432854904582623,16082636410539213828,3430671695880469169,64176801261298761,3551283878025453397,4963562677201088305,14767318846362550816,14636121427874517471,1012379588823736068,1058872638861074251,9736203915400410868,838196325652750165,229760814]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_15 : List (List Nat) := [[w103,w2,w0,w3],[w1,w156,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_15 : LevelN true s7_T 5 s7_d_5_15 := levelStep_fast (nl := 418) (nx := s7_x_4) (decHints s7_P 37 [2158729942003484129,1374407994991829049,146471501661741059,1058872580748927061]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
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
def s7_d_6_0 : List (List Nat) := [[w53,w1,w2,w0,w3],[w1,w2,w16,w0,w3],[w42,w1,w2,w0,w3],[w15,w1,w2,w0,w3],[w20,w1,w2,w0,w3],[w1,w2,w0,w21,w3],[w27,w1,w2,w0,w3],[w29,w1,w2,w0,w3],[w30,w1,w2,w0,w3],[w1,w2,w0,w3,w52],[w60,w1,w2,w0,w3],[w63,w1,w2,w0,w3],[w1,w11,w2,w0,w3],[w1,w2,w0,w7,w3],[w12,w1,w2,w0,w3],[w37,w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6_0 : LevelN true s7_T 6 s7_d_6_0 := levelStep_fast (nl := 228) (nx := s7_x_5) (decHints s7_P 694 [88961566348751585,16261211903425044801,17298097327810817473,1302098210742190608,17380256810571738673,4377150532633891616,16370848658084142878,1124845474121654081,4543598894257483285,15127624254469771293,1013823255163773921,16425176352365344738,356035007420239376,1301877915409138435,15142495110378369359,2463208351835836195,2585438869805921071,1014453490146406625,17573438207516683792,9292913181149159776,14361876927835469615,10735507911480411386,1253391660441874781,17555301100747428579,18142712818022146980,3874773280625888692,3390667627225681456,135557637822558494,2169995521912020783,4593948537218784015,143851171893727472,1314785225170293237,3547342273878622990,4545031243889324307,17423535525518917427,17725710134981680483,2368911053353971823,17357076308577153248,15632803617458675912,1121147828054848543,3546038331367436590,17613357084438495491,11470683930210967305,8011919428470058547,1013556267238501942,1014892173913427474,4566106928122500767,8040887340358504451,306245757251401466,1010951523880796942,3544629816203282591,17663023112144302385,8011354664682102742,18347451160536866574,788887356864258041,5576285710339289519,3962480769273368429,2499468073085040751,12629693439559315214,17450973034452034054,17650322659442982778,6273265934637133919,3608001398623576565,5906874736807196658,5935500972103003938,12628624053924680543,10660956810068971563,17316589928717452273,15142439893761059853,10327874164688388339,16499007427428944382,861026406806254050,3608037233203814847,17591626165144130098,17883545795999949371,18117728354983329184,9185078120975426233,176134136]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_6_1 : List (List Nat) := [[w1,w9,w2,w0,w3],[w1,w9,w2,w0],[w1,w2,w0,w3,w6],[w10,w1,w2,w0,w3],[w10,w1,w2,w0],[w17,w1,w2,w0,w3],[w1,w2,w33,w0,w3],[w1,w2,w0,w3,w43],[w38,w1,w2,w0,w3],[w24,w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6_1 : LevelN true s7_T 6 s7_d_6_1 := levelStep_fast (nl := 228) (nx := s7_x_5) (decHints s7_P 392 [25878175664845024,14703985133674767085,296688296377912833,12614032246635413262,4541351359649447719,13766955950239854090,15027964379334053367,17311787464607855151,16203685925676785507,16355651112853888778,2324998550728832242,153157701141078817,3008173828646913086,1009161747645234980,16333413339626336484,1439967436943261936,9208154926110147359,2496102921924558625,17634952778872717344,13809151496510370824,2454733311315918668,17816206020876497455,76001602411688586,10308159970942705696,1120748634247000288,16150717633726047743,220116935977715138,1107606216534716417,44769846342211312,17429062454207709007,17501265168229785847,6179770262669758337,17528365172232814703,4615710776588457221,1134627891385725151,4702676382864564292,13899249749833433614,2289510104408709574,17991852955074078961,64413723031420725,130378852088169486,4391256068490850590,3454811838155195392,6131072415682614741,58333540351085183]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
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
def s7_d_7 : List (List Nat) := [[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelN true s7_T 7 s7_d_7 := levelStep_fast (nl := 26) (nx := s7_x_6) (decHints s7_P 26 [1152337994052221996,17856692018183147760,2247569756763450400,50090518272606154]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_x_7 := toC16 s7_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_7 : 1 = s7_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 8 := lowSearch s7_B s7_l_7 (by decide +kernel)

def s8_T : Nat := 264866492857515692
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (3689348814741910323,8,[0,3,2,4],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_Z : List SliceD := [(3689348814741910323,8,[0,3,2,4],false)]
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
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[9,10,12,15,18,23,25],[4,8,16,22,26,27,28,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [512,1024,4096,32768,262144,8388608,33554432]
def s8_QM : List Nat := [16,256,65536,4194304,67108864,134217728,268435456,536870912,2147483648]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_d_8 : List (List Nat) := [[w1,w2,w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_8 : LevelN true s8_T 8 s8_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [110560]) s8_cfg (LevelN_nil true s8_T 7) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_x_8 := toC16 s8_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_8 : 1 = s8_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 9 := lowSearch s8_B s8_l_8 (by decide +kernel)

def s9_T : Nat := 211384031066913960
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (1085102592571150095,8,[0,1,4,3],false) := mkSlice (w := 0) s9_B s7_B s7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_Z : List SliceD := [(1085102592571150095,8,[0,1,4,3],false)]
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
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[5,7,11,12,19,22,25],[1,4,6,8,9,20,24,27,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [32,128,2048,4096,524288,4194304,33554432]
def s9_QM : List Nat := [2,16,64,256,512,1048576,16777216,134217728,536870912]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_d_8 : List (List Nat) := [[w1,w2,w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_8 : LevelN true s9_T 8 s9_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [102368]) s9_cfg (LevelN_nil true s9_T 7) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_x_8 := toC16 s9_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_8 : 1 = s9_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 9 := lowSearch s9_B s9_l_8 (by decide +kernel)

def s10_T : Nat := 3082760984134691528
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s10_B s6_B s6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_Z : List SliceD := [(12297829382473034410,4,[1,3,2],false),(17361641481138401520,4,[0,1,3],false),(14757395258967641292,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_Z_ok : ∀ p ∈ s10_Z, SliceProp true s10_R s10_T p := by
  intro p hp
  simp only [s10_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s10_s_0
  · exact s10_s_1
  · exact s10_s_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,6,9,11,13],[1,2,4,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,64,512,2048,8192]
def s10_QM : List Nat := [2,4,16,1024,4096,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 4 4 127 5 7 128 270549121 34359738367 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_P : List (List Nat) := [[0,2,3,5,1,4,6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_d_3 : List (List Nat) := [[w34,w11,w2,w3],[w10,w1,w11,w3]]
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
def s10_d_4 : List (List Nat) := [[w1,w11,w2,w3],[w1,w9,w2,w0,w3],[w10,w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 2) (nx := s10_x_3) (decHints s10_P 9 [13724886100]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 3 = s10_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_d_5 : List (List Nat) := [[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 3) (nx := s10_x_4) (decHints s10_P 12 [135431396068235744]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 1 = s10_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 434041037028460038
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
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
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2],[0,3,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4]
def s11_QM : List Nat := [1,8,32,64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 15 2 4 16 17 255 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_d_3 : List (List Nat) := [[w1,w2,w0]]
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

def s12_T : Nat := 265153473982366638
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,4,[1,3,2],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s12_B s6_B s6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_Z : List SliceD := [(6148914691236517205,4,[1,3,2],false),(1085102592571150095,4,[0,1,3],false),(3689348814741910323,3,[0,3,2],false)]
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
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,0,2)]),(2,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,5,7,9],[0,6,10,11,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,32,128,512]
def s12_QM : List Nat := [1,64,1024,2048,8192]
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
def s12_d_3 : List (List Nat) := [[w102,w1,w2,w3],[w167,w2,w0,w3]]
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
def s12_d_4 : List (List Nat) := [[w2,w0,w3,w52],[w1,w2,w0,w3,w6],[w17,w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 2) (nx := s12_x_3) (decHints s12_P 8 [70320162]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 3 = s12_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_d_5 : List (List Nat) := [[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 3) (nx := s12_x_4) (decHints s12_P 13 [16241463764054980576,1]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 1 = s12_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 7668058320836127338
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (14757395258967641292,3,[0,2],false) := mkSlice (w := 2) s13_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_Z : List SliceD := [(14757395258967641292,3,[0,2],false)]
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
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,5,6],[2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,32,64]
def s13_QM : List Nat := [4,16,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 7 3 3 8 73 511 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_d_3 : List (List Nat) := [[w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [736]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_x_3 := toC16 s13_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_3 : 1 = s13_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 4389950722111454444
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (6124988953138320640,3,[1,2],false) := mkSlice (w := 8) s14_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(17361641481138401520,4,[0,1,3],false),(6124988953138320640,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_Z_ok : ∀ p ∈ s14_Z, SliceProp true s14_R s14_T p := by
  intro p hp
  simp only [s14_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact s14_s_0
  · exact s14_s_1
  · exact s14_s_2
  · exact s14_s_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[5,6,7,11,12],[1,4,8,9,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [32,64,128,2048,4096]
def s14_QM : List Nat := [2,16,256,512,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 4 4 31 5 5 32 1082401 33554431 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_P : List (List Nat) := [[0,2,3,1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_d_5 : List (List Nat) := [[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 17 [2166477917584753408,4067810]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 1 = s14_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 2170205185142300190
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s15_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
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
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,4],[0,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,16]
def s15_QM : List Nat := [1,32,64]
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
def s15_d_3 : List (List Nat) := [[w1,w2,w0]]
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

def s16_T : Nat := 12442509728149187756
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ p ∈ s16_Z, SliceProp true s16_R s16_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,5],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,32]
def s16_QM : List Nat := [1,2,16,64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 15 2 4 16 17 255 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_d_2 : List (List Nat) := [[w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_x_2 := toC16 s16_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_2 : 1 = s16_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 3 := lowSearch s16_B s16_l_2 (by decide +kernel)

def s17_T : Nat := 264590515438879660
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,4,[1,3,2],false) := mkSlice (w := 0) s17_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (361700864190383365,3,[1,3],false) := mkSlice (w := 0) s17_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_Z : List SliceD := [(6148914691236517205,4,[1,3,2],false),(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,3,2],false),(71777214294589695,3,[0,1,2],false),(361700864190383365,3,[1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_Z_ok : ∀ p ∈ s17_Z, SliceProp true s17_R s17_T p := by
  intro p hp
  simp only [s17_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact s17_s_0
  · exact s17_s_1
  · exact s17_s_2
  · exact s17_s_3
  · exact s17_s_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,5,7,9],[0,4,6,10,11,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,32,128,512]
def s17_QM : List Nat := [1,16,64,1024,2048,8192]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 5 5 63 4 6 64 266305 16777215 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_P : List (List Nat) := [[0,2,4,1,3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_d_5 : List (List Nat) := [[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 17 [5625577636416730848,16932]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_5 : 1 = s17_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 29836802804809834
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s18_B s11_B s11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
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
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,5,6],[2,4,7,11,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,32,64]
def s18_QM : List Nat := [4,16,128,2048,8192,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 63 3 6 64 4161 262143 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_d_4 : List (List Nat) := [[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [2272]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_x_4 := toC16 s18_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_n_4 : 1 = s18_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 2233256542012841726
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s19_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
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
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,4,5,6,11,12],[0,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,16,32,64,2048,4096]
def s19_QM : List Nat := [1,8192,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 15 7 4 16 17895697 268435455 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_d_4 : List (List Nat) := [[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [1248]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_x_4 := toC16 s19_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_4 : 1 = s19_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 12316407014408104684
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ p ∈ s20_Z, SliceProp true s20_R s20_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[5,6,11,13],[0,1,4,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [32,64,2048,8192]
def s20_QM : List Nat := [1,2,16,4096,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 31 4 5 32 33825 1048575 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_3 : List (List Nat) := [[w1,w2,w0,w3]]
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
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 264778531927273132
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3689348814741910323,6,[0,3,4,2],false) := mkSlice (w := 0) s21_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s21_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s21_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s21_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (6148914691236517205,5,[1,3,4,2],false) := mkSlice (w := 0) s21_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SliceProp true s21_R s21_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s21_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_6 : SliceProp true s21_R s21_T (281470681808895,4,[0,1,3,2],false) := mkSlice (w := 0) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_7 : SliceProp true s21_R s21_T (1095216660735,3,[0,1,2],false) := mkSlice (w := 0) s21_B s16_B s16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_Z : List SliceD := [(3689348814741910323,6,[0,3,4,2],false),(18374966859414961920,6,[0,1,2,4],false),(1085102592571150095,6,[0,1,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(6148914691236517205,5,[1,3,4,2],false),(12297829382473034410,5,[1,2,3,4],false),(281470681808895,4,[0,1,3,2],false),(1095216660735,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_Z_ok : ∀ p ∈ s21_Z, SliceProp true s21_R s21_T p := by
  intro p hp
  simp only [s21_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s21_s_0
  · exact s21_s_1
  · exact s21_s_2
  · exact s21_s_3
  · exact s21_s_4
  · exact s21_s_5
  · exact s21_s_6
  · exact s21_s_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(3,0,3)]),(0,[(2,0,3)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(0,0,1)]),(0,[(0,1,2),(0,0,1)]),(0,[(0,0,2)]),(0,[(1,0,3)]),(0,[(3,0,1)]),(0,[(3,0,2)]),(0,[(2,0,3),(2,2,4)]),(0,[(2,0,1)]),(0,[(1,0,2),(0,1,4)]),(0,[(0,1,2),(2,0,1)]),(0,[(1,0,1)]),(0,[(2,0,2)]),(0,[(1,0,1),(0,2,4)]),(0,[(2,2,3),(1,0,4)]),(0,[(1,0,2)]),(0,[(2,0,1),(2,2,4)]),(0,[(0,0,3)]),(0,[(1,1,3),(3,0,4)]),(0,[(0,1,2),(1,1,3)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(2,1,3),(0,1,2)]),(0,[(0,2,3)]),(0,[(2,2,3),(2,0,4)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(0,1,2),(1,0,4)]),(0,[(0,1,2),(2,0,4)]),(0,[(3,1,2)]),(0,[(1,1,3),(0,0,4)]),(0,[(1,1,3),(0,0,4),(0,1,2)]),(0,[(2,1,2),(1,3,4)]),(0,[(2,1,2),(1,3,4),(0,1,2)]),(0,[(2,1,2),(0,1,2)]),(1,[]),(1,[(1,1,2)]),(1,[(0,0,2),(1,1,4)]),(1,[(1,0,1)]),(1,[(2,0,3)]),(1,[(3,0,2),(1,1,4)]),(1,[(2,0,1)]),(1,[(1,0,3)]),(1,[(1,0,2),(1,1,2)]),(1,[(1,1,2),(3,0,2)]),(1,[(1,0,2)]),(1,[(3,0,2)]),(1,[(2,0,2)]),(1,[(0,0,2)]),(1,[(0,2,3),(1,0,4)]),(1,[(3,0,3)]),(1,[(2,1,2)]),(1,[(3,2,3),(2,0,4)]),(1,[(0,0,3)]),(1,[(2,1,2),(1,1,2)]),(1,[(1,1,2),(1,0,3)]),(1,[(2,0,3),(1,1,2)]),(1,[(2,0,3),(1,1,2),(1,2,3)]),(1,[(2,2,3),(1,1,4)]),(1,[(1,1,2),(1,2,3)]),(1,[(1,1,2),(3,0,2),(1,3,5)]),(1,[(1,1,2),(2,2,3)]),(1,[(2,1,2),(1,0,3)]),(1,[(2,0,3),(2,1,2)]),(1,[(3,1,3)]),(1,[(3,1,2)]),(1,[(1,2,3)]),(1,[(3,2,3)]),(1,[(0,2,3)]),(1,[(3,2,3),(2,0,3)]),(1,[(3,2,3),(1,0,4)]),(1,[(2,0,3),(1,2,3)]),(1,[(1,1,3)]),(1,[(2,0,3),(1,0,3)]),(1,[(2,0,3),(1,1,4)]),(1,[(2,0,3),(1,2,4)]),(1,[(3,0,2),(1,3,4)]),(1,[(1,1,3),(3,2,4)]),(1,[(3,1,3),(1,0,4)]),(1,[(3,1,3),(2,0,4)]),(1,[(2,2,3)]),(2,[]),(2,[(1,0,1)]),(2,[(2,0,1)]),(2,[(1,0,1),(0,2,4)]),(2,[(1,0,1),(0,2,4),(0,2,3)]),(2,[(1,0,1),(0,2,3)]),(2,[(2,2,3),(1,0,1)]),(2,[(2,0,1),(2,2,4)]),(2,[(2,0,1),(2,3,4)]),(2,[(2,0,1),(0,2,3)]),(2,[(2,2,3),(2,0,1)]),(2,[(3,0,1)]),(2,[(0,0,2)]),(2,[(0,0,2),(0,2,3)]),(2,[(0,0,3)]),(2,[(0,2,3)]),(2,[(2,2,3)]),(2,[(3,0,2)]),(2,[(3,0,3)]),(2,[(0,0,2),(1,1,4)]),(2,[(0,0,2),(1,1,4),(0,2,3)]),(2,[(1,0,3),(0,2,4)]),(2,[(3,0,2),(1,1,4)]),(2,[(2,0,3)]),(2,[(1,0,3)]),(2,[(3,1,2)]),(2,[(0,2,3),(3,1,2)]),(2,[(3,1,3)]),(2,[(1,1,3)]),(2,[(1,1,2)]),(2,[(0,2,3),(1,1,2)]),(2,[(0,1,3)]),(2,[(0,0,1)]),(2,[(3,1,3),(2,0,4)]),(2,[(3,1,3),(1,0,4)]),(2,[(0,1,2)]),(2,[(2,1,3),(2,2,4)]),(2,[(2,1,3)]),(2,[(0,2,3),(1,0,4)]),(2,[(0,2,3),(2,0,4)]),(2,[(0,2,3),(1,0,3),(0,2,5)]),(2,[(3,2,3)]),(2,[(0,2,3),(2,0,2)]),(2,[(0,2,3),(1,0,3)]),(2,[(2,0,3),(0,2,3)]),(2,[(2,2,3),(0,2,3)]),(3,[]),(3,[(1,1,2)]),(3,[(1,0,1)]),(3,[(2,0,1)]),(3,[(1,0,2),(1,1,2)]),(3,[(1,0,2)]),(3,[(2,0,2)]),(3,[(1,1,3)]),(3,[(2,1,3)]),(3,[(1,1,2),(1,2,3)]),(3,[(1,1,2),(2,2,3)]),(3,[(1,2,3)]),(3,[(2,2,3)]),(3,[(2,1,2)]),(3,[(0,0,3)]),(3,[(3,0,3)]),(3,[(1,1,2),(3,0,4)]),(3,[(2,1,2),(1,1,2)]),(3,[(1,0,3)]),(3,[(1,1,2),(0,0,4)]),(3,[(3,0,2),(1,1,2)]),(3,[(1,1,2),(1,0,3)]),(3,[(2,0,3),(1,1,2),(1,2,3)]),(3,[(2,0,3),(1,1,2)]),(3,[(2,1,2),(1,0,3)]),(3,[(2,0,3),(2,1,2)]),(3,[(0,0,2),(3,3,4)]),(3,[(3,1,3)]),(3,[(2,0,3)]),(3,[(3,2,3)]),(3,[(2,0,3),(3,2,3)]),(3,[(3,0,2)]),(3,[(0,0,2)]),(3,[(3,1,2)]),(3,[(0,2,3)]),(3,[(2,0,3),(1,0,3)]),(3,[(2,0,3),(1,2,3)]),(4,[]),(4,[(2,0,3)]),(4,[(0,1,2)]),(4,[(2,1,2)]),(4,[(1,0,3)]),(4,[(1,0,3),(0,1,2)]),(4,[(1,0,3),(0,1,2),(1,3,5)]),(4,[(2,0,3),(0,1,2)]),(4,[(0,1,2),(1,3,4)]),(4,[(2,1,3)]),(4,[(2,2,3)]),(5,[]),(5,[(1,0,1)]),(5,[(0,2,3)]),(5,[(2,2,3)]),(5,[(2,0,1)]),(5,[(1,0,1),(0,2,3)]),(5,[(2,2,3),(1,0,1)]),(6,[]),(7,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,5,9,10,11,13,15,18,19,21,23,24,25],[1,4,8,12,14,16,17,20,22,26,27,28,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,8,32,512,1024,2048,8192,32768,262144,524288,2097152,8388608,16777216,33554432]
def s21_QM : List Nat := [2,16,256,4096,16384,65536,131072,1048576,4194304,67108864,134217728,268435456,536870912,2147483648]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 189 189 16383 14 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,65535]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_P : List (List Nat) := [[188,187,40,0,169,86,132,180,41,3,133,171,173,181,4,101],[91,56,125,44,47,99,182,145,32,33,88,87,98,92,102,8],[124,100,103,48,174,6,185,50,60,61,160,5,7,9,10,2],[52,189,23,112,27,170,104,109,113,190,57,193,196,197,198,136],[172,72,191,194,195,203,206,150,43,55,71,192,201,202,208,76],[134,111,26,31,141,49,18,200,204,209,64,332,75,46,137,58],[199,155,205,210,216,228,231,232,237,238,246,29,259,25,30,280],[135,138,110,69,161,62,153,97,215,223,224,225,227,233,234,148],[244,245,252,253,254,264,281,290,294,304,67,68,312,317,323,337],[157,207,1,211,213,217,143,219,220,221,222,14,229,230,235,236],[240,243,247,249,251,255,256,257,260,263,267,271,273,277,278,279],[282,283,284,285,286,291,292,293,298,300,302,309,184,313,314,325],[326,331,335,74,146,117,118,159,154,95,96,168,139,214,226,239],[241,248,250,116,258,261,262,266,268,270,276,289,295,296,297,299],[301,303,306,307,315,316,319,321,330,334,336,338,24,28,90,106],[126,212,218,107,94,11,242,59,265,269,274,275,287,288,305,308],[156,318,320,322,324,327,329,333,78,340,341]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_2 : List (List Nat) := [[w7,w3,w419]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_2 : LevelN true s21_T 2 s21_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_x_2 := toC16 s21_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_n_2 : 1 = s21_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_3_0 : List (List Nat) := [[w168,w1,w7,w8],[w64,w57,w7,w8],[w57,w7,w8,w18],[w17,w80,w7,w8],[w116,w35,w7,w8],[w80,w35,w7,w8],[w35,w7,w8,w18],[w19,w35,w7,w8],[w68,w17,w0,w18],[w19,w17,w7,w25],[w29,w7,w3,w243],[w48,w80,w7,w8],[w68,w48,w0,w18],[w19,w48,w7,w25],[w68,w48,w1,w25],[w7,w8,w18,w244]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3_0 : LevelN true s21_T 3 s21_d_3_0 := levelStep_fast (nl := 1) (nx := s21_x_2) (decHints s21_P 3 [931883179885]) s21_cfg s21_l_2 s21_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_3_1 : List (List Nat) := [[w245,w7,w3,w25],[w19,w12,w117,w3],[w2,w0,w420,w8],[w118,w1,w35,w8],[w19,w2,w93,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3_1 : LevelN true s21_T 3 s21_d_3_1 := levelStep_fast (nl := 1) (nx := s21_x_2) (decHints s21_P 0 []) s21_cfg s21_l_2 s21_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_3 : List (List Nat) := (s21_d_3_0 ++ s21_d_3_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := (LevelN_append s21_l_3_0 s21_l_3_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_x_3 := toC16 s21_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_n_3 : 21 = s21_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_4_0 : List (List Nat) := [[w62,w54,w7,w3,w4],[w62,w1,w7,w8,w3],[w49,w62,w1,w7,w3],[w1,w139,w0,w7,w8],[w62,w24,w1,w2,w8],[w1,w2,w0,w246,w8],[w1,w2,w196,w0,w8],[w64,w92,w7,w3,w4],[w1,w92,w7,w8,w3],[w49,w1,w92,w7,w3],[w17,w1,w21,w7,w8],[w54,w21,w7,w8,w3],[w49,w54,w21,w7,w3],[w48,w1,w21,w7,w8],[w169,w1,w7,w3,w4],[w19,w21,w7,w8,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4_0 : LevelN true s21_T 4 s21_d_4_0 := levelStep_fast (nl := 21) (nx := s21_x_3) (decHints s21_P 10 [11311070354874514323,48284]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_4_1 : List (List Nat) := [[w169,w1,w7,w8,w3],[w1,w201,w2,w0,w8],[w1,w2,w0,w247,w8],[w168,w1,w7,w3,w4],[w1,w104,w0,w7,w8],[w1,w2,w0,w170,w8],[w168,w1,w2,w0,w8],[w2,w104,w0,w8,w18],[w1,w2,w57,w7,w8],[w64,w57,w7,w3,w4],[w1,w57,w7,w8,w4],[w1,w57,w7,w8],[w248,w1,w2,w0,w8],[w2,w0,w57,w8,w18],[w1,w0,w7,w170,w8],[w64,w30,w0,w7,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4_1 : LevelN true s21_T 4 s21_d_4_1 := levelStep_fast (nl := 21) (nx := s21_x_3) (decHints s21_P 23 [14904331383696970684,17951238648848042680,9565473045188962317,249175917]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_4_2 : List (List Nat) := [[w30,w1,w7,w25,w4],[w30,w0,w7,w8,w18],[w30,w1,w7,w8,w25],[w12,w30,w0,w8,w18],[w249,w1,w7,w3,w4],[w1,w0,w7,w421,w3],[w250,w1,w7,w3,w4],[w1,w140,w7,w8,w3],[w1,w2,w251,w0,w8],[w1,w2,w0,w252,w8],[w119,w1,w0,w7,w8],[w12,w119,w1,w0,w8],[w81,w1,w7,w3,w25],[w253,w1,w7,w3,w4],[w1,w2,w254,w0,w8],[w1,w2,w0,w255,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4_2 : LevelN true s21_T 4 s21_d_4_2 := levelStep_fast (nl := 21) (nx := s21_x_3) (decHints s21_P 11 [14961203780194340651,185220283067]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_4_3 : List (List Nat) := [[w120,w1,w0,w7,w8],[w12,w120,w1,w0,w8],[w256,w2,w0,w3,w4],[w17,w80,w7,w3,w4],[w17,w1,w35,w7,w8],[w116,w35,w7,w3,w4],[w80,w35,w7,w3,w4],[w1,w35,w75,w7,w4],[w1,w35,w7,w8,w4],[w1,w35,w7,w8],[w1,w171,w7,w3,w4],[w68,w17,w1,w0,w4],[w17,w0,w7,w8,w18],[w19,w17,w0,w7,w8],[w17,w1,w7,w8,w25],[w17,w1,w0,w8,w97]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4_3 : LevelN true s21_T 4 s21_d_4_3 := levelStep_fast (nl := 21) (nx := s21_x_3) (decHints s21_P 17 [1081134462890274847,17857071112812167416,3526616617499748365,200573]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_4_4 : List (List Nat) := [[w68,w17,w1,w0,w8],[w1,w82,w70,w7,w3],[w1,w82,w7,w8,w3],[w1,w172,w0,w7,w8],[w118,w1,w7,w3,w4],[w68,w2,w0,w3,w18],[w19,w2,w7,w3,w25],[w118,w1,w7,w8,w3],[w257,w0,w7,w8,w3],[w258,w0,w7,w8,w3],[w1,w171,w7,w8,w3],[w259,w1,w0,w7,w8],[w256,w0,w7,w3,w4],[w1,w0,w7,w260,w8],[w1,w0,w7,w422,w3],[w423,w1,w0,w7,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4_4 : LevelN true s21_T 4 s21_d_4_4 := levelStep_fast (nl := 21) (nx := s21_x_3) (decHints s21_P 9 [220575166793691663,245692]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_4_5 : List (List Nat) := [[w1,w0,w7,w3,w243],[w424,w1,w0,w7,w3],[w1,w261,w0,w7,w8],[w48,w80,w7,w3,w4],[w48,w1,w35,w7,w8],[w68,w48,w1,w0,w4],[w48,w0,w7,w8,w18],[w19,w48,w0,w7,w8],[w48,w1,w7,w8,w25],[w48,w1,w0,w8,w97],[w68,w48,w1,w0,w8],[w262,w1,w0,w7,w8],[w121,w0,w70,w7,w3],[w0,w70,w7,w3,w18],[w1,w70,w7,w3,w25],[w1,w0,w70,w3,w97]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4_5 : LevelN true s21_T 4 s21_d_4_5 := levelStep_fast (nl := 21) (nx := s21_x_3) (decHints s21_P 16 [17946776328698963247,9048279341606182835,176957478203935]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_4_6 : List (List Nat) := [[w121,w82,w7,w3,w4],[w121,w0,w7,w8,w3],[w141,w82,w7,w3,w4],[w141,w0,w7,w8,w3],[w1,w0,w263,w7,w8],[w7,w3,w18,w25,w4],[w19,w7,w3,w25,w4],[w1,w264,w7,w8,w3],[w142,w1,w7,w3,w25],[w19,w0,w7,w3,w18],[w7,w8,w3,w18,w25],[w0,w143,w7,w3,w18],[w68,w0,w7,w3,w18],[w0,w7,w8,w205,w18],[w1,w144,w7,w8,w3],[w19,w1,w7,w3,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4_6 : LevelN true s21_T 4 s21_d_4_6 := levelStep_fast (nl := 21) (nx := s21_x_3) (decHints s21_P 14 [4585779530482056591,1006043638899085819,207412554424084]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_4_7 : List (List Nat) := [[w19,w144,w7,w8,w3],[w19,w7,w8,w3,w25],[w19,w7,w3,w25],[w1,w265,w7,w8,w3],[w1,w143,w7,w3,w25],[w68,w1,w7,w3,w25],[w0,w7,w425,w8,w3],[w245,w0,w7,w8,w3],[w1,w0,w143,w3,w97],[w426,w0,w7,w8,w3],[w427,w0,w7,w8,w3],[w19,w12,w0,w3,w18],[w12,w117,w1,w8,w3],[w12,w117,w8,w3,w18],[w12,w0,w8,w205,w18],[w17,w116,w2,w0,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4_7 : LevelN true s21_T 4 s21_d_4_7 := levelStep_fast (nl := 21) (nx := s21_x_3) (decHints s21_P 20 [17851083923585339324,2266152355893485475,12751203133635404025,23074700047]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_4_8 : List (List Nat) := [[w17,w80,w2,w0,w8],[w116,w2,w0,w35,w8],[w80,w2,w0,w35,w8],[w2,w0,w35,w8,w18],[w19,w2,w0,w35,w8],[w1,w0,w35,w8,w71],[w19,w17,w2,w0,w18],[w428,w2,w0,w8,w18],[w19,w17,w2,w0,w25],[w118,w17,w1,w0,w8],[w1,w2,w0,w266,w8],[w429,w24,w1,w2,w0],[w2,w93,w0,w8,w18],[w19,w2,w93,w0,w8],[w1,w2,w93,w8,w25],[w19,w24,w2,w0,w18]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4_8 : LevelN true s21_T 4 s21_d_4_8 := levelStep_fast (nl := 21) (nx := s21_x_3) (decHints s21_P 19 [4759728803217993759,1146462931958953999,16071994615200423681,60664444448]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_4_9 : List (List Nat) := [[w2,w430,w0,w8,w18],[w19,w24,w1,w2,w25],[w19,w24,w2,w25],[w1,w2,w0,w267,w8],[w19,w117,w2,w0,w3],[w2,w0,w8,w18,w431],[w2,w0,w8,w18,w244],[w19,w2,w144,w3,w25],[w19,w432,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4_9 : LevelN true s21_T 4 s21_d_4_9 := levelStep_fast (nl := 21) (nx := s21_x_3) (decHints s21_P 8 [11171738663223561759,0]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_4 : List (List Nat) := (((s21_d_4_0 ++ s21_d_4_1) ++ (s21_d_4_2 ++ (s21_d_4_3 ++ s21_d_4_4))) ++ ((s21_d_4_5 ++ s21_d_4_6) ++ (s21_d_4_7 ++ (s21_d_4_8 ++ s21_d_4_9))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := (LevelN_append (LevelN_append (LevelN_append s21_l_4_0 s21_l_4_1) (LevelN_append s21_l_4_2 (LevelN_append s21_l_4_3 s21_l_4_4))) (LevelN_append (LevelN_append s21_l_4_5 s21_l_4_6) (LevelN_append s21_l_4_7 (LevelN_append s21_l_4_8 s21_l_4_9))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_x_4 := toC16 s21_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_n_4 : 153 = s21_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_0 : List (List Nat) := [[w54,w16,w0,w7,w3,w4],[w62,w1,w7,w3,w4],[w1,w139,w0,w7,w3,w4],[w1,w145,w0,w7,w3,w4],[w1,w16,w0,w7,w8,w3],[w49,w1,w16,w0,w7,w3],[w62,w24,w1,w2,w3,w4],[w62,w65,w1,w2,w3,w4],[w62,w1,w2,w0,w8,w3],[w49,w62,w1,w2,w0,w3],[w1,w2,w0,w246,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_0 : LevelN true s21_T 5 s21_d_5_0 := levelStep_fast (nl := 153) (nx := s21_x_4) (decHints s21_P 36 [7868646229101959007,12691026162165476651,1093389682895355605,15134792953570135543,580725823325798654]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_1 : List (List Nat) := [[w1,w2,w139,w0,w8],[w1,w2,w0,w433,w3,w4],[w1,w2,w196,w0,w3,w4],[w24,w1,w2,w16,w0,w8],[w1,w2,w434,w0,w3,w4],[w268,w1,w2,w0,w3,w4],[w19,w2,w16,w0,w8,w3],[w268,w1,w2,w0,w8,w3],[w1,w92,w7,w3,w4],[w1,w2,w0,w92,w8,w3],[w49,w1,w2,w0,w92,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_1 : LevelN true s21_T 5 s21_d_5_1 := levelStep_fast (nl := 153) (nx := s21_x_4) (decHints s21_P 47 [139800705454292770,1081067386356371372,12853707653339215289,1095237764870657227,3527358685438882034,59]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_2 : List (List Nat) := [[w1,w204,w0,w7,w3,w4],[w1,w2,w0,w435,w3,w4],[w1,w269,w0,w7,w3,w4],[w1,w2,w0,w436,w3,w4],[w42,w64,w0,w7,w3,w4],[w42,w1,w0,w7,w8,w3],[w49,w42,w1,w0,w7,w3],[w232,w1,w2,w0,w3,w4],[w24,w42,w1,w2,w0,w8],[w437,w1,w2,w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_2 : LevelN true s21_T 5 s21_d_5_2 := levelStep_fast (nl := 153) (nx := s21_x_4) (decHints s21_P 21 [17824984491944136927,18343031321416129312,12731949912638303280,112]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_3 : List (List Nat) := [[w1,w2,w0,w3,w270,w4],[w1,w2,w0,w8,w3,w270],[w42,w2,w0,w8,w3,w18],[w54,w2,w21,w7,w3,w4],[w17,w1,w21,w7,w3,w4],[w58,w1,w21,w7,w3,w4],[w1,w2,w21,w7,w8,w3],[w49,w1,w2,w21,w7,w3],[w54,w21,w7,w3,w4],[w1,w21,w75,w7,w3,w4],[w48,w1,w21,w7,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_3 : LevelN true s21_T 5 s21_d_5_3 := levelStep_fast (nl := 153) (nx := s21_x_4) (decHints s21_P 31 [17491903643934306919,12948897119632698194,1295945719210819505,2332623051563]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_4 : List (List Nat) := [[w1,w21,w70,w7,w3,w4],[w94,w1,w21,w7,w3,w4],[w1,w21,w7,w8,w3,w4],[w1,w21,w7,w8,w3],[w49,w1,w21,w7,w3],[w206,w1,w2,w0,w8,w3],[w49,w206,w1,w2,w0,w3],[w1,w201,w2,w0,w3,w4],[w17,w1,w2,w0,w21,w8],[w1,w438,w2,w0,w3,w4],[w1,w2,w0,w247,w3,w4],[w1,w2,w0,w271,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_4 : LevelN true s21_T 5 s21_d_5_4 := levelStep_fast (nl := 153) (nx := s21_x_4) (decHints s21_P 56 [1092997206520830763,13599958235885814010,13579192669745827103,14127664766652484748,4299545598516568568,6868828423722049595,7348391007121750710,6687936]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_5 : List (List Nat) := [[w1,w2,w0,w439,w3,w4],[w169,w1,w2,w0,w3,w4],[w19,w2,w0,w21,w8,w3],[w169,w1,w2,w0,w8,w3],[w1,w2,w207,w0,w8,w3],[w49,w1,w2,w207,w0,w3],[w1,w2,w0,w440,w3,w4],[w1,w2,w0,w441,w3,w4],[w237,w1,w2,w0,w3,w4],[w27,w17,w1,w2,w0,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_5 : LevelN true s21_T 5 s21_d_5_5 := levelStep_fast (nl := 153) (nx := s21_x_4) (decHints s21_P 19 [2745138293610516260,193814996660155]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_6 : List (List Nat) := [[w442,w1,w2,w0,w3,w4],[w1,w2,w0,w3,w272,w4],[w1,w2,w0,w8,w3,w272],[w27,w2,w0,w8,w3,w18],[w1,w104,w0,w7,w3,w4],[w1,w2,w0,w170,w3,w4],[w168,w1,w2,w0,w3,w4],[w1,w2,w104,w0,w8,w4],[w1,w2,w104,w0,w8],[w1,w2,w57,w7,w3,w4],[w1,w57,w7,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_6 : LevelN true s21_T 5 s21_d_5_6 := levelStep_fast (nl := 153) (nx := s21_x_4) (decHints s21_P 56 [10812572815334617703,3599282302487581471,17635852099338111071,48662116914609995,3731247622691092527,3686743515801897311,154535389380492]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_7 : List (List Nat) := [[w248,w1,w2,w0,w3,w4],[w1,w2,w0,w57,w8,w4],[w1,w2,w0,w57,w8],[w1,w2,w443,w0,w3,w4],[w1,w2,w0,w444,w3,w4],[w208,w1,w0,w7,w3,w4],[w12,w208,w1,w0,w3,w4],[w202,w1,w2,w0,w3,w4],[w30,w1,w2,w0,w7,w8],[w1,w0,w7,w170,w3,w4],[w202,w1,w0,w7,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_7 : LevelN true s21_T 5 s21_d_5_7 := levelStep_fast (nl := 153) (nx := s21_x_4) (decHints s21_P 44 [840954184462183007,6848703975008289451,11959361224846801593,14852678679249940960,12446554824373147129,15135821762486495]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_8 : List (List Nat) := [[w64,w30,w0,w7,w3,w4],[w30,w1,w0,w7,w8,w4],[w30,w1,w0,w7,w8],[w12,w30,w1,w0,w8,w4],[w12,w30,w1,w0,w8],[w30,w1,w2,w0,w25,w4],[w30,w2,w0,w8,w18],[w30,w1,w2,w0,w8,w71],[w30,w1,w2,w0,w8,w25],[w1,w273,w0,w7,w3,w4],[w1,w2,w0,w274,w3,w4],[w249,w1,w2,w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_8 : LevelN true s21_T 5 s21_d_5_8 := levelStep_fast (nl := 153) (nx := s21_x_4) (decHints s21_P 78 [12159670604100401695,12363219602926100395,16913772778628079531,18071478347280808384,9433577481616468963,13455837296858263403,13776053247781368826,17581876727545052934,17777385695387626411,14271342343881431821,5442630733903]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_9 : List (List Nat) := [[w445,w1,w2,w0,w3,w4],[w1,w2,w446,w0,w3,w4],[w1,w2,w0,w447,w3,w4],[w1,w209,w0,w7,w3,w4],[w12,w1,w209,w0,w3,w4],[w203,w1,w2,w0,w3,w4],[w1,w0,w7,w274,w3,w4],[w203,w1,w0,w7,w3,w4],[w63,w54,w0,w7,w3,w4],[w1,w210,w0,w7,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_9 : LevelN true s21_T 5 s21_d_5_9 := levelStep_fast (nl := 153) (nx := s21_x_4) (decHints s21_P 9 [2279840680082017781,333050]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_10 : List (List Nat) := [[w1,w2,w0,w275,w3,w4],[w250,w1,w2,w0,w3,w4],[w1,w2,w210,w0,w8,w3],[w1,w2,w140,w7,w3,w4],[w1,w140,w7,w3,w4],[w448,w1,w2,w0,w3,w4],[w1,w2,w0,w140,w8,w3],[w1,w2,w251,w0,w3,w4],[w1,w2,w0,w252,w3,w4],[w119,w1,w0,w7,w3,w4],[w12,w119,w1,w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_10 : LevelN true s21_T 5 s21_d_5_10 := levelStep_fast (nl := 153) (nx := s21_x_4) (decHints s21_P 25 [11741787284890252099,8008035032962888719,13397004579762]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_11 : List (List Nat) := [[w119,w1,w2,w0,w8],[w276,w1,w2,w0,w3,w4],[w1,w0,w7,w275,w3,w4],[w276,w1,w0,w7,w3,w4],[w81,w1,w0,w7,w8,w3],[w12,w81,w1,w0,w8,w3],[w81,w1,w2,w0,w3,w25],[w1,w146,w0,w7,w3,w4],[w1,w2,w0,w277,w3,w4],[w253,w1,w2,w0,w3,w4],[w1,w2,w146,w0,w8,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_11 : LevelN true s21_T 5 s21_d_5_11 := levelStep_fast (nl := 153) (nx := s21_x_4) (decHints s21_P 33 [3391529388234338150,9636066257744020219,5747421129243687727,621169162401010]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_12 : List (List Nat) := [[w449,w1,w2,w0,w3,w4],[w1,w2,w0,w278,w8,w3],[w1,w2,w254,w0,w3,w4],[w1,w2,w0,w255,w3,w4],[w120,w1,w0,w7,w3,w4],[w12,w120,w1,w0,w3,w4],[w120,w1,w2,w0,w8],[w279,w1,w2,w0,w3,w4],[w1,w0,w7,w277,w3,w4],[w279,w1,w0,w7,w3,w4],[w76,w1,w0,w70,w7,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_12 : LevelN true s21_T 5 s21_d_5_12 := levelStep_fast (nl := 153) (nx := s21_x_4) (decHints s21_P 28 [3403391950520775170,319477874428146621,13777907515292324130,39929]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_13 : List (List Nat) := [[w76,w1,w0,w7,w8,w3],[w12,w76,w1,w0,w8,w3],[w54,w2,w0,w122,w3,w4],[w1,w2,w0,w7,w211,w3],[w123,w64,w2,w0,w3,w4],[w17,w1,w35,w7,w3,w4],[w1,w35,w7,w3,w4],[w173,w1,w0,w7,w3,w4],[w1,w280,w0,w7,w3,w4],[w17,w1,w0,w75,w7,w4],[w17,w1,w0,w7,w8,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_13 : LevelN true s21_T 5 s21_d_5_13 := levelStep_fast (nl := 153) (nx := s21_x_4) (decHints s21_P 37 [18315976136690839432,11481632921408421705,17524269688633932789,13831388228193402708,6121895403188898812,28448089331]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_14 : List (List Nat) := [[w17,w1,w0,w7,w8],[w58,w1,w82,w7,w3,w4],[w1,w82,w7,w3,w4],[w1,w172,w0,w7,w3,w4],[w58,w1,w0,w70,w7,w3],[w58,w1,w0,w7,w8,w3],[w48,w1,w2,w0,w7,w8],[w48,w1,w2,w0,w8],[w121,w2,w0,w7,w3,w4],[w141,w2,w0,w7,w3,w4],[w2,w0,w7,w3,w18,w4],[w19,w2,w0,w7,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_14 : LevelN true s21_T 5 s21_d_5_14 := levelStep_fast (nl := 153) (nx := s21_x_4) (decHints s21_P 65 [2943369507036437660,8788897325586748040,12878130498275733401,16115838319167075122,7669411704969868688,49712390364706547,17429103731112661149,13551082446594044337,14]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_15 : List (List Nat) := [[w1,w0,w7,w3,w71,w4],[w1,w2,w7,w3,w25,w4],[w1,w2,w0,w3,w97,w4],[w68,w1,w2,w0,w3,w4],[w2,w0,w7,w8,w3,w18],[w19,w2,w0,w7,w8,w3],[w1,w0,w7,w8,w3,w71],[w173,w1,w0,w7,w8,w3],[w1,w2,w7,w8,w3,w25],[w1,w2,w0,w8,w3,w97],[w68,w1,w2,w0,w8,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_15 : LevelN true s21_T 5 s21_d_5_15 := levelStep_fast (nl := 153) (nx := s21_x_4) (decHints s21_P 50 [13159278770694216815,14893575053198687693,1161206362055604734,1005919478858031017,691020101792264179,11094106619026502897,2127]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_16 : List (List Nat) := [[w259,w1,w0,w7,w3,w4],[w450,w1,w0,w7,w3,w4],[w54,w0,w7,w122,w3,w4],[w54,w1,w0,w7,w8,w3],[w49,w54,w1,w0,w7,w3],[w1,w0,w7,w260,w3,w4],[w1,w0,w7,w451,w3,w4],[w1,w0,w7,w122,w8,w3],[w49,w1,w0,w7,w122,w3],[w1,w0,w7,w452,w3,w4],[w1,w0,w7,w211,w3,w4],[w1,w0,w7,w211,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_16 : LevelN true s21_T 5 s21_d_5_16 := levelStep_fast (nl := 153) (nx := s21_x_4) (decHints s21_P 31 [10871055135800162895,2250564795743832607,17103486082510426618,8058362463012031647,17796747622858300335,3487]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_17 : List (List Nat) := [[w123,w64,w0,w7,w3,w4],[w123,w1,w0,w7,w8,w3],[w49,w123,w1,w0,w7,w3],[w1,w261,w0,w7,w3,w4],[w1,w453,w0,w7,w3,w4],[w64,w1,w0,w7,w8,w3],[w49,w64,w1,w0,w7,w3],[w48,w1,w0,w75,w7,w4],[w1,w0,w143,w7,w3,w4],[w454,w1,w0,w7,w3,w4],[w48,w1,w35,w7,w3,w4],[w281,w1,w0,w7,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_17 : LevelN true s21_T 5 s21_d_5_17 := levelStep_fast (nl := 153) (nx := s21_x_4) (decHints s21_P 42 [13772288810384686527,1130016379468838654,9731698799448946931,6898397493543785279,12922228868399211005,9151628857226637746,1995551409]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_18 : List (List Nat) := [[w1,w0,w7,w455,w3,w4],[w48,w1,w0,w7,w8,w4],[w48,w1,w0,w7,w8],[w262,w1,w0,w7,w3,w4],[w94,w1,w0,w70,w7,w3],[w1,w0,w70,w7,w8,w3],[w94,w121,w0,w7,w3,w4],[w121,w0,w7,w3,w4],[w94,w141,w0,w7,w3,w4],[w141,w0,w7,w3,w4],[w94,w1,w82,w7,w3,w4],[w1,w0,w263,w7,w3,w4],[w94,w1,w0,w7,w8,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_18 : LevelN true s21_T 5 s21_d_5_18 := levelStep_fast (nl := 153) (nx := s21_x_4) (decHints s21_P 64 [11285171820246726223,15141007977411563903,10171372997594516728,5743483977218913151,8643603439923068729,1005071617114992863,9170731060940185479,16076475148200264953,10439111871629096816,789178109509208055,193009105566079]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_19 : List (List Nat) := [[w0,w7,w8,w3,w18,w4],[w0,w7,w3,w18,w4],[w19,w0,w7,w8,w3,w4],[w19,w0,w7,w3,w4],[w1,w7,w8,w3,w25,w4],[w1,w7,w3,w25,w4],[w1,w0,w7,w3,w97,w4],[w68,w1,w0,w7,w3,w4],[w142,w1,w0,w7,w8,w3],[w1,w0,w7,w8,w3,w18],[w0,w7,w8,w3,w18],[w19,w1,w0,w7,w8,w3],[w19,w0,w7,w8,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_19 : LevelN true s21_T 5 s21_d_5_19 := levelStep_fast (nl := 153) (nx := s21_x_4) (decHints s21_P 115 [3160361129650539599,17432813207083646812,8870792707161709747,13900288570075039279,16571310777437585102,17526073668440080159,18189857539720028007,17076515808482646135,17711474808399969151,13670858894913527764,12636181761514806013,17067714534688176882,17916925359980805455,12675379818943970257,13744641021652039605,13747158382835922878,16244371226311]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_20 : List (List Nat) := [[w212,w1,w0,w7,w8,w3],[w1,w7,w8,w3,w25],[w1,w0,w143,w7,w8,w3],[w1,w0,w7,w8,w3,w97],[w68,w1,w0,w7,w8,w3],[w281,w1,w0,w7,w8,w3],[w12,w0,w8,w3,w18,w4],[w12,w0,w3,w18,w4],[w19,w12,w0,w8,w3,w4],[w19,w12,w0,w3,w4],[w12,w142,w1,w0,w8,w3],[w12,w1,w0,w8,w3,w18],[w12,w0,w8,w3,w18],[w19,w12,w1,w0,w8,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_20 : LevelN true s21_T 5 s21_d_5_20 := levelStep_fast (nl := 153) (nx := s21_x_4) (decHints s21_P 104 [1944569683159961564,14924898338782838399,10556422097678957515,2259439280589869561,16110131562182316543,18261824859136651840,18053000223747440392,2158967906425614138,14822982356968566643,17651242020658593213,6196308567104901083,6912157938930936811,18172001432443611056,18208773868527501077,14253698339607206662,17392879723256690933,1004688675495169946,24331]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_21 : List (List Nat) := [[w19,w12,w0,w8,w3],[w12,w212,w1,w0,w8,w3],[w17,w1,w167,w2,w0,w8],[w17,w213,w1,w2,w0,w8],[w17,w116,w2,w0,w3,w4],[w17,w80,w2,w0,w3,w4],[w17,w1,w2,w0,w35,w8],[w116,w2,w0,w35,w3,w4],[w80,w2,w0,w35,w3,w4],[w1,w2,w0,w35,w8,w4],[w1,w2,w0,w35,w8],[w1,w2,w0,w171,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_21 : LevelN true s21_T 5 s21_d_5_21 := levelStep_fast (nl := 153) (nx := s21_x_4) (decHints s21_P 68 [12708971221553769451,8864763810099936974,17295790900454487391,18063657090604691370,3606815676383469349,13524134918613845711,795849540262454512,17507980894239783855,565429523247693181,975200524926238]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_22 : List (List Nat) := [[w1,w2,w0,w456,w3,w4],[w17,w1,w2,w0,w8,w18],[w17,w2,w0,w8,w18],[w19,w17,w1,w2,w0,w8],[w19,w17,w2,w0,w8],[w17,w1,w0,w8,w71],[w17,w1,w2,w0,w8,w25],[w1,w2,w0,w82,w8,w3],[w1,w2,w0,w266,w3,w4],[w1,w172,w2,w0,w8],[w24,w1,w91,w2,w0,w8],[w24,w103,w1,w2,w0,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_22 : LevelN true s21_T 5 s21_d_5_22 := levelStep_fast (nl := 153) (nx := s21_x_4) (decHints s21_P 81 [9006548575524421808,6849427169074803168,6916406834475593571,16967857919364083715,9585580203872000,17622418012396648271,1006344073781923734,12463255743105921618,16069150375394341408,35464873264]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_23 : List (List Nat) := [[w24,w1,w2,w93,w0,w8],[w1,w2,w93,w0,w8,w4],[w1,w2,w93,w0,w8],[w1,w2,w282,w0,w3,w4],[w1,w2,w0,w457,w3,w4],[w19,w24,w2,w0,w4],[w24,w1,w2,w0,w8,w18],[w24,w2,w0,w8,w18],[w19,w24,w1,w2,w0,w8],[w19,w24,w2,w0,w8],[w24,w1,w2,w0,w8,w71],[w24,w1,w2,w8,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_23 : LevelN true s21_T 5 s21_d_5_23 := levelStep_fast (nl := 153) (nx := s21_x_4) (decHints s21_P 78 [11457398227075795808,7565063171656002008,8863236899486955679,17307060748962955278,6655419684279222460,17343371021058765024,986007049509711618,16174942006686910640,17294421667261876720,24435552490]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_24 : List (List Nat) := [[w124,w105,w2,w0,w3,w4],[w105,w2,w147,w0,w3,w4],[w458,w65,w105,w2,w0,w4],[w105,w2,w0,w8,w3],[w124,w2,w147,w0,w3,w4],[w124,w2,w0,w8,w3],[w1,w2,w147,w0,w8,w3],[w1,w2,w0,w267,w3,w4],[w1,w2,w283,w0,w8],[w19,w65,w2,w0,w3],[w19,w2,w0,w3,w18,w4],[w2,w0,w3,w18,w71,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_24 : LevelN true s21_T 5 s21_d_5_24 := levelStep_fast (nl := 153) (nx := s21_x_4) (decHints s21_P 67 [124712694787996935,1365013857739600175,9286419137667535600,2306141874465279474,9286158201240883119,12744924309923302899,9869559075285442067,353467452364656]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_25 : List (List Nat) := [[w2,w0,w3,w18,w25,w4],[w19,w2,w0,w3,w71,w4],[w19,w2,w0,w3,w25,w4],[w118,w1,w2,w0,w3,w4],[w284,w1,w2,w0,w3,w4],[w1,w2,w459,w0,w8,w3],[w1,w2,w0,w264,w8,w3],[w142,w1,w2,w0,w3,w25],[w19,w2,w0,w8,w3,w18],[w19,w2,w0,w3,w18],[w285,w1,w2,w0,w8,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_25 : LevelN true s21_T 5 s21_d_5_25 := levelStep_fast (nl := 153) (nx := s21_x_4) (decHints s21_P 51 [718518799205014607,13254129742208516593,1007029559415140384,1215110406494269562,15921174510231868657,14920355953822642223,8221]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_26 : List (List Nat) := [[w117,w1,w2,w0,w8,w3],[w2,w0,w8,w3,w18,w71],[w285,w2,w0,w8,w3,w18],[w2,w0,w8,w3,w18,w25],[w117,w2,w0,w8,w3,w18],[w2,w0,w8,w205,w18],[w1,w2,w286,w0,w8,w3],[w1,w2,w0,w144,w8,w3],[w19,w1,w2,w0,w3,w25],[w19,w174,w1,w2,w0,w3],[w19,w2,w286,w0,w8,w3],[w19,w2,w0,w144,w8,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_26 : LevelN true s21_T 5 s21_d_5_26 := levelStep_fast (nl := 153) (nx := s21_x_4) (decHints s21_P 61 [11169167879918973441,4105506091048042927,2157237388535395423,18161625340149755957,17631330922900953520,1949479543364388109,10307541834888098847,18360994229979975160,597029487885]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_27 : List (List Nat) := [[w19,w2,w0,w8,w3,w71],[w19,w2,w0,w8,w3,w25],[w19,w2,w0,w3,w25],[w19,w174,w2,w0,w3],[w1,w2,w460,w0,w8,w3],[w1,w2,w0,w265,w8,w3],[w118,w1,w2,w0,w8,w3],[w257,w2,w0,w8,w3],[w258,w2,w0,w8,w3],[w1,w2,w0,w171,w8,w3],[w284,w1,w2,w0,w8,w3],[w461,w2,w0,w8,w3],[w462,w2,w0,w8,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_27 : LevelN true s21_T 5 s21_d_5_27 := levelStep_fast (nl := 153) (nx := s21_x_4) (decHints s21_P 120 [626175179008043777,17851059593417309903,10322804189325916947,2234092793229483780,2240698053318188804,38545067894878228,17305375940969123586,1004321567749279702,238936030361329461,13743753806786597121,2350438105692036878,6655215171812790304,13821565952412549423,72965150647]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_28 : List (List Nat) := [[w1,w2,w282,w0,w8,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_28 : LevelN true s21_T 5 s21_d_5_28 := levelStep_fast (nl := 153) (nx := s21_x_4) (decHints s21_P 3 [32]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5 : List (List Nat) := ((((s21_d_5_0 ++ (s21_d_5_1 ++ s21_d_5_2)) ++ ((s21_d_5_3 ++ s21_d_5_4) ++ (s21_d_5_5 ++ s21_d_5_6))) ++ ((s21_d_5_7 ++ (s21_d_5_8 ++ s21_d_5_9)) ++ ((s21_d_5_10 ++ s21_d_5_11) ++ (s21_d_5_12 ++ s21_d_5_13)))) ++ (((s21_d_5_14 ++ (s21_d_5_15 ++ s21_d_5_16)) ++ ((s21_d_5_17 ++ s21_d_5_18) ++ (s21_d_5_19 ++ s21_d_5_20))) ++ (((s21_d_5_21 ++ s21_d_5_22) ++ (s21_d_5_23 ++ s21_d_5_24)) ++ ((s21_d_5_25 ++ s21_d_5_26) ++ (s21_d_5_27 ++ s21_d_5_28)))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s21_l_5_0 (LevelN_append s21_l_5_1 s21_l_5_2)) (LevelN_append (LevelN_append s21_l_5_3 s21_l_5_4) (LevelN_append s21_l_5_5 s21_l_5_6))) (LevelN_append (LevelN_append s21_l_5_7 (LevelN_append s21_l_5_8 s21_l_5_9)) (LevelN_append (LevelN_append s21_l_5_10 s21_l_5_11) (LevelN_append s21_l_5_12 s21_l_5_13)))) (LevelN_append (LevelN_append (LevelN_append s21_l_5_14 (LevelN_append s21_l_5_15 s21_l_5_16)) (LevelN_append (LevelN_append s21_l_5_17 s21_l_5_18) (LevelN_append s21_l_5_19 s21_l_5_20))) (LevelN_append (LevelN_append (LevelN_append s21_l_5_21 s21_l_5_22) (LevelN_append s21_l_5_23 s21_l_5_24)) (LevelN_append (LevelN_append s21_l_5_25 s21_l_5_26) (LevelN_append s21_l_5_27 s21_l_5_28)))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_x_5 := toC16 s21_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_n_5 : 325 = s21_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_0 : List (List Nat) := [[w1,w16,w0,w7,w3,w4],[w62,w1,w2,w0,w3,w4],[w1,w2,w139,w0,w3,w4],[w1,w2,w145,w0,w3,w4],[w24,w1,w2,w16,w0,w3,w4],[w65,w1,w2,w16,w0,w3,w4],[w1,w2,w16,w0,w8,w3,w4],[w1,w2,w16,w0,w8,w3],[w49,w1,w2,w16,w0,w3],[w1,w2,w0,w92,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_0 : LevelN true s21_T 6 s21_d_6_0 := levelStep_fast (nl := 325) (nx := s21_x_5) (decHints s21_P 265 [3118412948799425587,14219094174228071692,11537988635357215552,1024384261713769146,2339396450203784460,14182089267313271042,1084400974058282704,10740508018586099953,5768281476516032743,16199713280434177327,4846848698698744304,2400719820628807711,17829828994734716674,8580617395437106465,8284112536896232735,16792684212802425351,11317277243370485168,12830679863162572555,17492527114008640277,4274472467188163280,5905661005545059615,3182934684568105913,12744954104560029499,4589981668024791287,5490450572785300788,2325110078716212044,144027954864386]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_1 : List (List Nat) := [[w1,w2,w204,w0,w3,w4],[w1,w2,w269,w0,w3,w4],[w42,w1,w0,w7,w3,w4],[w24,w42,w1,w2,w0,w3,w4],[w65,w42,w1,w2,w0,w3,w4],[w42,w1,w2,w0,w8,w3,w4],[w42,w1,w2,w0,w8,w3],[w49,w42,w1,w2,w0,w3],[w1,w2,w21,w7,w3,w4],[w1,w21,w7,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_1 : LevelN true s21_T 6 s21_d_6_1 := levelStep_fast (nl := 325) (nx := s21_x_5) (decHints s21_P 259 [8319068618536264483,4922553092774484063,8319068130336839265,2400746208941562207,12805197197502137346,18089957936317805055,6893352441857815895,15273801665999912889,5134239865889173299,5647307723245571167,835791515193577985,861860277054993849,833203464548581553,17343571346704994201,4595345278723764002,13354286972714050485,5834465184278705075,17560578449066827820,1957742282094383096,3119924394629289292,5714096286700614851,3761424465242682560,3104934735187734863,1957812996401736475,13957415193165231119,17586322535946660660,3437083006776322880,3959595517520855292,602485821324]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_2 : List (List Nat) := [[w206,w1,w2,w0,w3,w4],[w17,w1,w2,w0,w21,w3,w4],[w58,w1,w2,w0,w21,w3,w4],[w1,w2,w0,w271,w3,w4],[w1,w2,w0,w463,w3,w4],[w1,w2,w0,w21,w8,w3,w4],[w1,w2,w0,w21,w8,w3],[w49,w1,w2,w0,w21,w3],[w1,w2,w207,w0,w3,w4],[w1,w2,w0,w159,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_2 : LevelN true s21_T 6 s21_d_6_2 := levelStep_fast (nl := 325) (nx := s21_x_5) (decHints s21_P 231 [6990184980474705235,3446085837873968918,8580886732098991886,14372434635730318751,919899944750363073,7304845669407547767,6075695986637195125,5712536262991222468,3670827398903166739,13092862277559475019,3959984928649376507,6268110385752656715,12787684930864548701,14714086964817456907,3671330224280421167,3678863398808599756,4268352822275878700,364613324173193439,4903309776623255586,1612572478967860492,14141956316809590431,420848109508048839,1466692]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_3 : List (List Nat) := [[w1,w2,w0,w464,w3,w4],[w27,w17,w1,w2,w0,w3,w4],[w27,w58,w1,w2,w0,w3,w4],[w27,w1,w2,w0,w8,w3,w4],[w27,w1,w2,w0,w8,w3],[w49,w27,w1,w2,w0,w3],[w1,w2,w104,w0,w3,w4],[w1,w2,w0,w57,w3,w4],[w208,w1,w2,w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_3 : LevelN true s21_T 6 s21_d_6_3 := levelStep_fast (nl := 325) (nx := s21_x_5) (decHints s21_P 201 [1411583529476973925,4621275673052687345,10733349979454128148,5122388416593851412,822462542083634751,12685251172628218041,17704970329490873632,5718809888886033350,17754305036994000344,4274775807657131875,2453552566220421231,4916871053869904576,15681327838797247026,8302207169738382848,15058805331487299169,2040784025044274447,1437523615413292655,7356386388822252531,7362484682149723329,2482924576646733618,76014770722905671]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_4 : List (List Nat) := [[w30,w1,w2,w0,w7,w3,w4],[w30,w1,w0,w7,w3,w4],[w12,w30,w1,w0,w3,w4],[w24,w30,w1,w2,w0,w4],[w30,w1,w2,w0,w8,w4],[w30,w1,w2,w0,w8],[w1,w2,w273,w0,w3,w4],[w1,w2,w0,w111,w3,w4],[w1,w209,w2,w0,w3,w4],[w63,w1,w2,w0,w7,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_4 : LevelN true s21_T 6 s21_d_6_4 := levelStep_fast (nl := 325) (nx := s21_x_5) (decHints s21_P 292 [4701553394221554163,9806571520934285791,1969511321396429237,18059918407053197247,10349020216135720169,17473827775433218830,17777992571047610423,12478820709168431117,15052914250248866763,13165217189024876218,2449995612634437462,765367974390419461,459472745414462623,688937426450099115,13038110694103839359,11460256846640156416,12731947660193041163,13456950002720989194,9154422464505232058,12409652828891558069,8642419532575192127,16701051602025803947,5895097515777034224,8944978093964084020,14395600569248796903,2467980785483349815,2193924158001341972,4766024212033899251,77564909134184311,14735630094079592435,186183]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_5 : List (List Nat) := [[w63,w1,w0,w7,w3,w4],[w12,w63,w1,w0,w3,w4],[w1,w2,w210,w0,w3,w4],[w1,w2,w0,w140,w3,w4],[w119,w1,w2,w0,w3,w4],[w81,w1,w2,w0,w7,w3,w4],[w81,w1,w0,w7,w3,w4],[w12,w81,w1,w0,w3,w4],[w65,w81,w1,w2,w0,w3],[w81,w1,w2,w0,w8,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_5 : LevelN true s21_T 6 s21_d_6_5 := levelStep_fast (nl := 325) (nx := s21_x_5) (decHints s21_P 267 [17491223575351772552,3133564135656659738,3246674985882685052,17777992708520118317,10308085714646331405,7758994608133815473,1284563026232886318,3706499899454226257,6554256314038478839,12627388803457187692,16498749699990295622,12633445568205710127,17430181940249773319,644296466737975178,9170836216390284048,13958288715071741773,3593621081370195958,15112021548746535351,7790414932467958203,7790696505238785900,13462785873549516747,12470127883996427958,8167092504920812652,7782590783420458519,12818636048367183468,10304554866312095509,17550291302112235888,1794690497835074]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_6 : List (List Nat) := [[w1,w2,w146,w0,w3,w4],[w1,w2,w0,w278,w3,w4],[w120,w1,w2,w0,w3,w4],[w76,w1,w2,w0,w7,w3,w4],[w76,w1,w0,w7,w3,w4],[w12,w76,w1,w0,w3,w4],[w76,w1,w2,w0,w8,w3],[w54,w1,w2,w0,w7,w3,w4],[w1,w2,w0,w7,w122,w3,w4],[w123,w1,w2,w0,w7,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_6 : LevelN true s21_T 6 s21_d_6_6 := levelStep_fast (nl := 325) (nx := s21_x_5) (decHints s21_P 212 [5842253588786799479,17596478683930751583,15841260327505575866,2450265475610992443,3631632204950689088,2596172367547009231,16209738863049392672,8298914699288310016,6286926209038119519,14928170654010555837,13631107563020387003,7564599264887761435,1007886926768979258,17777591808371184945,12695382142526270792,6565314879172843116,10304532956781273665,17307167333390827845,8445187418291761376,5840593453062232941,13890312892432830220,21806566800554612]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_7 : List (List Nat) := [[w64,w1,w2,w0,w7,w3,w4],[w17,w1,w0,w7,w3,w4],[w58,w1,w0,w7,w3,w4],[w1,w2,w0,w75,w7,w3,w4],[w1,w2,w0,w75,w3,w4],[w48,w1,w2,w0,w7,w3,w4],[w48,w1,w2,w0,w3,w4],[w1,w2,w0,w70,w7,w3,w4],[w1,w2,w0,w70,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_7 : LevelN true s21_T 6 s21_d_6_7 := levelStep_fast (nl := 325) (nx := s21_x_5) (decHints s21_P 192 [17810562190725690707,12633074910306459512,9810342056661311999,17533040745767973458,14952657667027771140,1957705860275052031,15985616899286572533,13787046584868889949,4455079500293470336,18065378425461612019,5134247529492468507,125907503240298375,6299162382578190,16104997552276074719,161855941408934993,5899467052820817424,11897941026367336461,3656827178295181734,3833986131457815829,966403365519]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_8 : List (List Nat) := [[w94,w1,w2,w0,w7,w3,w4],[w94,w1,w2,w0,w3,w4],[w1,w2,w0,w7,w8,w3,w4],[w1,w2,w0,w7,w8,w3],[w49,w1,w2,w0,w7,w3],[w54,w1,w0,w7,w3,w4],[w1,w0,w7,w122,w3,w4],[w123,w1,w0,w7,w3,w4],[w64,w1,w0,w7,w3,w4],[w1,w0,w75,w7,w3,w4],[w48,w1,w0,w7,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_8 : LevelN true s21_T 6 s21_d_6_8 := levelStep_fast (nl := 325) (nx := s21_x_5) (decHints s21_P 322 [17469709198433341919,4904674070001481267,15929515698614796785,7052362267136759839,18228332630726538129,17389350199651858857,1612572432434939421,813767219815124890,8511229771025943483,2159858194810765695,17913499186072779142,5441679179296367901,16321076256281337329,12950898003027500528,9291974597775964835,1005726844893510239,3183547386298699643,2322515469757262907,6597507585790384898,13646434121583686069,1656074637976402593,16266827989956230031,16102917299578546928,2157349425461982480,7052385288633125911,886166977539912127,13295314253012266283,17614104996255047154,3602793646037620509,12805547795349703707,9736210037891337889,8205292555470576635,13506822666315945177,13056909432653607106,11726372734642141425,14119554761264406010,11499693097436167231,17825095542318101183,8133262330623420189,2014045072998445497,584896795815936447,1045540861134773752,17416179185369514463,9358348384762542109,3411509680072155008,9259927989420777979,38412666917740318]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_9 : List (List Nat) := [[w1,w0,w70,w7,w3,w4],[w94,w1,w0,w7,w3,w4],[w1,w0,w7,w8,w3,w4],[w1,w0,w7,w8,w3],[w49,w1,w0,w7,w3],[w12,w1,w0,w8,w3,w4],[w12,w1,w0,w8,w3],[w49,w12,w1,w0,w3],[w17,w1,w167,w2,w0,w3,w4],[w17,w213,w1,w2,w0,w3,w4],[w17,w1,w2,w0,w35,w3,w4],[w1,w2,w0,w35,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_9 : LevelN true s21_T 6 s21_d_6_9 := levelStep_fast (nl := 325) (nx := s21_x_5) (decHints s21_P 321 [18026531805442145327,18054697752741623258,17906736391250639528,16072975269830297629,13267025861290097025,2006386562375474987,5899678094603485663,16107203360749313960,15935136876183023761,16072970495397591071,2157982561124458897,16089424067694812969,10352131739751724433,8727402759290837398,13093289804463559861,11033247967524429300,12114109610357719519,6596264823775944618,512834993848020811,18334681466857091551,16125452907098122525,9191725755361262993,729007775898214019,1881929268549339995,9557165324960440799,14033755794562998062,17564822121092400067,2157630900088355910,12819768047454773079,5662031338415227107,15465888173509414829,9158343216380648954,5426890103315822260,13021512590125610165,14631750033380651964,13021516111213587403,2160216953013007796,11664281382240247738,6578451866911504062,3331480011053886283,4335907384836497099,3179043833207442283,2158473672244608060,17654228234783442938,16083193139566680861,2159272906714989489,17455747604098053979,4569784884212212515,16098985899674779138,118109371233969]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_10 : List (List Nat) := [[w173,w1,w2,w0,w3,w4],[w1,w2,w280,w0,w3,w4],[w17,w1,w2,w0,w8,w4],[w17,w1,w2,w0,w8],[w58,w1,w22,w2,w0,w3,w4],[w58,w465,w1,w2,w0,w3,w4],[w58,w1,w2,w0,w82,w3,w4],[w1,w2,w0,w82,w3,w4],[w1,w172,w2,w0,w3,w4],[w58,w1,w2,w0,w8,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_10 : LevelN true s21_T 6 s21_d_6_10 := levelStep_fast (nl := 325) (nx := s21_x_5) (decHints s21_P 245 [10024438349857613588,8359122434243232081,2453884904948310900,2544985817409003743,7718591558588621106,17429042733883209264,10377141951300145096,16071942034042712073,17297799162047172513,15947772979637599005,17685509424117997576,18136523100432403844,5899602320976497437,17296530330690260630,2067512074485758749,3744539970003656529,13128906831157125085,135446624279412540,8415833651447935010,1247528011775239028,4268169027729359408,13479558191390931712,3556454755596656817,3178960872645145138,1374613087222755345,1711816457]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_11 : List (List Nat) := [[w24,w1,w91,w2,w0,w3,w4],[w24,w103,w1,w2,w0,w3,w4],[w24,w1,w2,w93,w0,w3,w4],[w1,w2,w93,w0,w3,w4],[w174,w1,w2,w0,w3,w4],[w1,w2,w0,w466,w3,w4],[w24,w1,w2,w0,w8,w4],[w24,w1,w2,w0,w8],[w65,w1,w105,w2,w0,w3,w4],[w65,w105,w2,w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_11 : LevelN true s21_T 6 s21_d_6_11 := levelStep_fast (nl := 325) (nx := s21_x_5) (decHints s21_P 228 [8341193811349013616,2158068973360391428,8211030648714196060,16075142929948222208,1006486207076365888,3765306643131195236,76595343270658527,97694583353185807,18406457504045233268,2676567114779981581,12682384293601702111,24301758728379888,2157271560386274822,17315015695449452716,2331539696813907347,13024936804562701058,2157360689629486848,18000993676047850965,411152158597865376,18285142029870285279,13022673670195178525,2158543677872529157,1449347602050669325,15122830632608309471,8354654433151152449,1004651390671323393,79023075159916346]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_12 : List (List Nat) := [[w105,w2,w0,w3,w4],[w65,w124,w1,w2,w0,w3,w4],[w65,w124,w2,w0,w3,w4],[w124,w2,w0,w3,w4],[w65,w1,w2,w147,w0,w3,w4],[w1,w2,w147,w0,w3,w4],[w1,w2,w283,w0,w3,w4],[w65,w1,w2,w0,w8,w3],[w1,w2,w0,w8,w3,w18,w4],[w2,w0,w8,w3,w18,w4],[w2,w0,w3,w18,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_12 : LevelN true s21_T 6 s21_d_6_12 := levelStep_fast (nl := 325) (nx := s21_x_5) (decHints s21_P 292 [2266426890437799911,1203007759797154811,1364923846397300959,347303912739913488,5844860827105627632,15122831487557291286,15051312536895897365,287636644651143404,4610855736023436749,16127408132292735232,30713693870018831,6709786003056664799,2244778268396307217,17668553870120726808,16070892159672220957,2577114762057823904,436657986891485798,13478729001764717248,17396593855202382303,16235725495911677213,12744924836991603232,17632918616784625427,16075141889427329120,7213657861966035921,2157947559071629554,17368608995528274266,11175064351664102336,13627313034455944976,12762092005733630228,10511126781186130169,989015504148364723,700784858788467175,11174529181240201703,1047632640]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_13 : List (List Nat) := [[w19,w1,w2,w0,w8,w3,w4],[w19,w2,w0,w8,w3,w4],[w19,w2,w0,w3,w4],[w1,w2,w0,w8,w3,w71,w4],[w1,w2,w0,w3,w71,w4],[w1,w2,w0,w8,w3,w25,w4],[w1,w2,w0,w3,w25,w4],[w142,w1,w2,w0,w8,w3],[w1,w2,w0,w8,w3,w18],[w2,w0,w8,w3,w18],[w19,w1,w2,w0,w8,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_13 : LevelN true s21_T 6 s21_d_6_13 := levelStep_fast (nl := 325) (nx := s21_x_5) (decHints s21_P 363 [12689967131868406375,8195739881185213464,16089424067030685872,1192080331283306401,10022690403847891964,13907398292821244944,16075068899658294303,13308272732018750865,17297916059137011982,2157642020409158685,18217587264815935917,2422763087411146013,1155496689541792358,16275820357675487633,10602209374738015072,10511398360560295715,2765973189947359510,13112704704778926927,5425563345664303583,1225012212629118451,2373132185169670491,16275754759865326418,63432010711898386,10511193654101586063,1504728959589948922,14825357099415962671,2157418883869768629,11193679329271865182,13448275948469293086,13250117438628634105,16275828438596328953,7091962198928113912,14492010076176066994,13394232051480256475,13524836406013833245,13699371371660688317,6686752463612739932,17995274759069195451,16275735145528122909,17158144009371847101,818260943350118667,1147118457027230875,12788828705015115963,797338215275961840,2161043783203467440,16073098566261771210,39403044088623601]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_14 : List (List Nat) := [[w19,w2,w0,w8,w3],[w212,w1,w2,w0,w8,w3],[w1,w2,w0,w8,w3,w71],[w173,w1,w2,w0,w8,w3],[w1,w2,w0,w8,w3,w25],[w174,w1,w2,w0,w8,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_14 : LevelN true s21_T 6 s21_d_6_14 := levelStep_fast (nl := 325) (nx := s21_x_5) (decHints s21_P 230 [2159404212473159659,7934768468962511679,7052613930622894235,1710701416578358775,1060800778814681567,8006826131713798623,16069099315202486651,16076084517084597953,16238601408035231985,16132157819722239744,1013043902696783761,17762002445537500929,7052561200542635021,2211794124180887960,2158842435798830577,4674483503824329654,12759368031475493277,2085693341084622331,16069091251918593817,1843694049500926657,5628919063006712209,17722191264700162527,845282484634480413,5407167239547903931,13122919746162855755,17361400415009054201,17364577315096227915,6873320905199931615,797699113263108715,1087919489016660703,17428668449456918047,17632918616736390929,288136834912352]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6 : List (List Nat) := (((s21_d_6_0 ++ (s21_d_6_1 ++ s21_d_6_2)) ++ ((s21_d_6_3 ++ s21_d_6_4) ++ (s21_d_6_5 ++ s21_d_6_6))) ++ (((s21_d_6_7 ++ s21_d_6_8) ++ (s21_d_6_9 ++ s21_d_6_10)) ++ ((s21_d_6_11 ++ s21_d_6_12) ++ (s21_d_6_13 ++ s21_d_6_14))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := (LevelN_append (LevelN_append (LevelN_append s21_l_6_0 (LevelN_append s21_l_6_1 s21_l_6_2)) (LevelN_append (LevelN_append s21_l_6_3 s21_l_6_4) (LevelN_append s21_l_6_5 s21_l_6_6))) (LevelN_append (LevelN_append (LevelN_append s21_l_6_7 s21_l_6_8) (LevelN_append s21_l_6_9 s21_l_6_10)) (LevelN_append (LevelN_append s21_l_6_11 s21_l_6_12) (LevelN_append s21_l_6_13 s21_l_6_14))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_x_6 := toC16 s21_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_n_6 : 149 = s21_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7_0 : List (List Nat) := [[w1,w2,w16,w0,w3,w4],[w42,w1,w2,w0,w3,w4],[w1,w2,w0,w21,w3,w4],[w27,w1,w2,w0,w3,w4],[w30,w1,w2,w0,w3,w4],[w63,w1,w2,w0,w3,w4],[w81,w1,w2,w0,w3,w4],[w76,w1,w2,w0,w3,w4],[w1,w2,w0,w7,w3,w4],[w1,w0,w7,w3,w4],[w12,w1,w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7_0 : LevelN true s21_T 7 s21_d_7_0 := levelStep_fast (nl := 149) (nx := s21_x_6) (decHints s21_P 600 [8392254548615578083,10247610223283172468,8248078239865562967,17349966340527427186,17349307275931357136,1103941624833576832,4832157080362406130,1028280051546604814,16433129326064387654,18126479560288391090,18110099667078541871,17671881907879672335,3338326583994888112,2258097083803530356,5539980806052060755,6866919558745115852,8246784432357590360,4551440986600464142,3751037558796254413,4759818019652543988,5503194536371273538,15268713744486688030,17642358193805120980,7202907545339815397,16430525844967251775,4774467496121226288,16293018778701547022,8002077376694267459,3323671475514122690,18171780412535147311,8290690749112377892,6982589488836079477,8392392435074266983,18243850593689805863,1004335873054944738,8951201059324308793,1028350424566349344,4759817783777117507,15293777814255025986,17324332856416102129,301533299126312258,8319527810283795174,1042705863968454303,8386942340588244597,15196911458592257140,17347167522525255411,1013275763088047584,17540691731162657510,5363521445350945553,9957311026228591471,6188956316215530232,1022667920692360499,12246946611026923066,15851069691813596063,17004923651069750431,16515251066984107679,17352364903918280176,3985591477264680982,4031424842735936782,6339532598036168618,7721124578603654712,6363528872930353003,13294568287455575902,6]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7_1 : List (List Nat) := [[w17,w1,w2,w0,w3,w4],[w58,w1,w2,w0,w3,w4],[w24,w1,w2,w0,w3,w4],[w65,w1,w2,w0,w3,w4],[w1,w2,w0,w8,w3,w4],[w1,w2,w0,w8,w3],[w49,w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7_1 : LevelN true s21_T 7 s21_d_7_1 := levelStep_fast (nl := 149) (nx := s21_x_6) (decHints s21_P 382 [226096765499703104,3846630773971954933,16404344464451366926,2172458874105192945,4481432592696985840,2333423773096758834,9029507444472002546,12622170369277669233,2387124343447330579,16023673324452435952,8012781561902022413,594338742890036797,569692166881473254,5694432258325502711,6981969364541207034,17446664542837600352,10660053488809141617,2275426248994130239,17847521361927492103,16100526228524688010,10322636768938497585,9366817732663243538,12317381406021998163,6349970986888196325,16641634078975651870,5901413292578979409,1121930832908277326,1495018235114410489,17639183362117037300,17734660963662258060,10682516298324436598,1410910487529698943,12623142715982228559,16497060071354201364,2476749330170180322,10893944685842558502,17888824711932886859,17495622738843119548,8645139965406208548,14407827167128516939,10012313711684857675,1090139057307935330,2171807317278049211,2578450679524785979,94]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7 : List (List Nat) := (s21_d_7_0 ++ s21_d_7_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := (LevelN_append s21_l_7_0 s21_l_7_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_x_7 := toC16 s21_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_n_7 : 18 = s21_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_8 : List (List Nat) := [[w1,w2,w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_8 : LevelN true s21_T 8 s21_d_8 := levelStep_fast (nl := 18) (nx := s21_x_7) (decHints s21_P 44 [1103416478717105875,17514769881935966752,13975552917431848736,17682576835827856227,12120339508961184]) s21_cfg s21_l_7 s21_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_x_8 := toC16 s21_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_n_8 : 1 = s21_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 9 := lowSearch s21_B s21_l_8 (by decide +kernel)

def s22_T : Nat := 480766596137879212
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s22_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (1085102592571150095,4,[1,0,3],false) := mkSlice (w := 0) s22_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s22_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s22_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s22_B s16_B s16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false),(1085102592571150095,4,[1,0,3],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,3,[3,2,0],true),(71777214294589695,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_Z_ok : ∀ p ∈ s22_Z, SliceProp true s22_R s22_T p := by
  intro p hp
  simp only [s22_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s22_s_0
  · exact s22_s_1
  · exact s22_s_2
  · exact s22_s_3
  · exact s22_s_4
  · exact s22_s_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(2,0,1)]),(0,[(1,0,1)]),(1,[]),(1,[(2,0,2),(2,0,1)]),(1,[(2,0,1)]),(1,[(0,0,2)]),(1,[(0,0,1),(0,0,2)]),(1,[(2,0,2)]),(1,[(0,0,1)]),(2,[]),(2,[(2,1,2)]),(2,[(0,1,2)]),(3,[]),(3,[(2,0,2)]),(3,[(2,0,2),(2,1,2)]),(3,[(1,0,2)]),(3,[(1,0,2),(1,1,2)]),(3,[(1,1,2)]),(3,[(2,1,2)]),(4,[]),(5,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,5,7,9,10],[0,1,4,6,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,32,128,512,1024]
def s22_QM : List Nat := [1,2,16,64,256,2048,4096,8192,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 22 22 1023 6 10 1024 1127000493261825 1152921504606846975 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_P : List (List Nat) := [[0,3,10,13,20,2,21,1,12,11,6,18,22,23,24,26],[8,19,25,27,30,31,17,7,14,4,5,16,9,28,29,32],[33,34,35,15,36,37,38,39,40,41]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_d_3 : List (List Nat) := [[w60,w27,w12],[w1,w57,w7,w3],[w30,w1,w57,w7],[w54,w30,w2,w0],[w54,w30,w0,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 6 [873433775035]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_x_3 := toC16 s22_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_n_3 : 5 = s22_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_d_4_0 : List (List Nat) := [[w1,w2,w0,w92,w3],[w60,w27,w2,w0],[w27,w12,w1,w3],[w1,w2,w0,w57,w3],[w30,w1,w0,w7,w3],[w12,w30,w1,w0,w3],[w30,w1,w2,w104,w0],[w30,w1,w2,w0,w57],[w30,w1,w2,w0,w7],[w30,w1,w0,w7],[w12,w30,w1,w0],[w60,w1,w2,w0,w7],[w60,w1,w0,w7],[w60,w12,w1,w0],[w54,w1,w2,w0,w3],[w54,w1,w0,w7,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4_0 : LevelN true s22_T 4 s22_d_4_0 := levelStep_fast (nl := 5) (nx := s22_x_3) (decHints s22_P 93 [13396975995460479252,3582825606161769585,894950466422582028,9490504573644943416,8553930510190714456,16541920491713558663,10441408507350316432,127425843289592347]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_d_4_1 : List (List Nat) := [[w1,w0,w75,w7,w3],[w213,w1,w2,w0,w3],[w1,w2,w0,w35,w3],[w103,w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4_1 : LevelN true s22_T 4 s22_d_4_1 := levelStep_fast (nl := 5) (nx := s22_x_3) (decHints s22_P 6 [6296672]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_d_4 : List (List Nat) := (s22_d_4_0 ++ s22_d_4_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := (LevelN_append s22_l_4_0 s22_l_4_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_x_4 := toC16 s22_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_n_4 : 20 = s22_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_d_5 : List (List Nat) := [[w42,w1,w2,w0,w3],[w27,w1,w2,w0,w3],[w30,w1,w2,w0,w3],[w30,w1,w2,w0],[w60,w1,w2,w0],[w1,w2,w0,w7,w3],[w1,w0,w7,w3],[w12,w1,w0,w3],[w17,w1,w2,w0,w3],[w24,w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 20) (nx := s22_x_4) (decHints s22_P 208 [16147149873646538241,2752649355806646594,232832247873254368,3594013250459669569,3486690336259656451,589417825859677280,16357927396914608670,14246791924088004101,14533187036905750935,3702262445110341141,12343051883779346980,13023317349016977589,12842891893237080384,13836217110128981192,3536511054653432124,6981196541021128209,35851811]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_x_5 := toC16 s22_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_n_5 : 10 = s22_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_d_6 : List (List Nat) := [[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 10) (nx := s22_x_5) (decHints s22_P 28 [3493450818686819073,12768025731155038283,11215657]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_x_6 := toC16 s22_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_n_6 : 1 = s22_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_l_6 (by decide +kernel)

def s23_T : Nat := 8632197072202480
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,16,18),(2,0,4),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (3689348814741910323,7,[0,2,3,4],false) := mkSlice (w := 0) s23_B s22_B s22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_Z : List SliceD := [(3689348814741910323,7,[0,2,3,4],false)]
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
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[7,11,17,18,20],[1,2,3,10,16,21,22,23,27,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [128,2048,131072,262144,1048576]
def s23_QM : List Nat := [2,4,8,1024,65536,2097152,4194304,8388608,134217728,268435456]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 1023 5 10 1024 1100586419201 1125899906842623 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_7 : List (List Nat) := [[w1,w2,w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [126944]) s23_cfg (LevelN_nil true s23_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_x_7 := toC16 s23_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_n_7 : 1 = s23_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 17219775928179683064
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s24_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s24_B s16_B s16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(6148914691236517205,3,[1,2,3],false),(3689348814741910323,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_Z_ok : ∀ p ∈ s24_Z, SliceProp true s24_R s24_T p := by
  intro p hp
  simp only [s24_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s24_s_0
  · exact s24_s_1
  · exact s24_s_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[3,4,5,6,9,10,13,14],[0,1,2,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [8,16,32,64,512,1024,8192,16384]
def s24_QM : List Nat := [1,2,4,4096]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 3 3 15 8 4 16 286331153 4294967295 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_P : List (List Nat) := [[0,1,4,3,2,6,8,5,7,10,9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_d_2 : List (List Nat) := [[w83,w1,w43],[w44,w2,w43]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_2 : LevelN true s24_T 2 s24_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_x_2 := toC16 s24_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_n_2 : 2 = s24_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_d_3 : List (List Nat) := [[w83,w1,w0,w3],[w1,w2,w52,w43],[w1,w2,w111,w3],[w63,w1,w2,w43],[w44,w2,w0,w3],[w1,w2,w6,w43],[w1,w2,w35,w3],[w17,w1,w2,w43]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 2) (nx := s24_x_2) (decHints s24_P 4 [8755]) s24_cfg s24_l_2 s24_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_x_3 := toC16 s24_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_n_3 : 8 = s24_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_d_4 : List (List Nat) := [[w1,w2,w16,w0,w3],[w1,w2,w0,w3,w52],[w63,w1,w2,w0,w3],[w1,w2,w0,w3,w6],[w17,w1,w2,w0,w3],[w1,w2,w3,w43]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 8) (nx := s24_x_3) (decHints s24_P 19 [7289368914021524289,9]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_x_4 := toC16 s24_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_n_4 : 6 = s24_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_d_5 : List (List Nat) := [[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 6) (nx := s24_x_4) (decHints s24_P 21 [6061289922677981489,235274372]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_x_5 := toC16 s24_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_n_5 : 1 = s24_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 17216974372551457528
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s25_B s24_B s24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_Z : List SliceD := [(71777214294589695,6,[0,1,2,4],false)]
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
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,5,9,12,14,17,26,29,30],[1,2,10,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,32,512,4096,16384,131072,67108864,536870912,1073741824]
def s25_QM : List Nat := [2,4,1024,268435456]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 15 9 4 16 4581298449 68719476735 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_d_6 : List (List Nat) := [[w1,w2,w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [135136]) s25_cfg (LevelN_nil true s25_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_x_6 := toC16 s25_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_n_6 : 1 = s25_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 7 := lowSearch s25_B s25_l_6 (by decide +kernel)

def s26_T : Nat := 4484882160938746
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s26_B s12_B s12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false)]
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
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,4,10,13,14,19],[0,2,8,12,20,23,26,27,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,16,1024,8192,16384,524288]
def s26_QM : List Nat := [1,4,256,4096,1048576,8388608,67108864,134217728,536870912]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 511 6 9 512 35253226045953 18014398509481983 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_d_6 : List (List Nat) := [[w1,w2,w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [135136]) s26_cfg (LevelN_nil true s26_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_x_6 := toC16 s26_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_n_6 : 1 = s26_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 287385573331369896
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (3689348814741910323,6,[0,3,2,4],false) := mkSlice (w := 0) s27_B s14_B s14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_Z : List SliceD := [(3689348814741910323,6,[0,3,2,4],false)]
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
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[3,5,14,15,18,20,25],[1,2,4,6,16,17,27,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [8,32,16384,32768,262144,1048576,33554432]
def s27_QM : List Nat := [2,4,16,64,65536,131072,134217728,536870912,2147483648]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_d_6 : List (List Nat) := [[w1,w2,w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [131040]) s27_cfg (LevelN_nil true s27_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_x_6 := toC16 s27_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_n_6 : 1 = s27_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 7 := lowSearch s27_B s27_l_6 (by decide +kernel)

def s28_T : Nat := 2871082558829372
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (1085102592571150095,6,[0,1,4,3],false) := mkSlice (w := 0) s28_B s17_B s17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_Z : List SliceD := [(1085102592571150095,6,[0,1,4,3],false)]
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
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[2,13,17,19],[0,6,10,15,16,18,21,25,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [4,8192,131072,524288]
def s28_QM : List Nat := [1,64,1024,32768,65536,262144,2097152,33554432,536870912]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 511 4 9 512 134480385 68719476735 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_6 : List (List Nat) := [[w1,w2,w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [147424]) s28_cfg (LevelN_nil true s28_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_x_6 := toC16 s28_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_n_6 : 1 = s28_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T : Nat := 240661096553709566
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s29_B s19_B s19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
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
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,2,4,7,8,11,13,14,22,25],[0,23,27,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,4,16,128,256,2048,8192,16384,4194304,33554432]
def s29_QM : List Nat := [1,8388608,134217728,536870912,1073741824]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 31 10 5 32 36319351833633 1125899906842623 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_5 : List (List Nat) := [[w1,w2,w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [2016]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_x_5 := toC16 s29_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_n_5 : 1 = s29_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 211109453807616750
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_Z : List SliceD := []
theorem s30_Z_ok : ∀ p ∈ s30_Z, SliceProp true s30_R s30_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[5,6,9],[4,10,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [32,64,512]
def s30_QM : List Nat := [16,1024,4096,8192,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 0 0 31 3 5 32 1057 32767 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_d_3 : List (List Nat) := [[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_x_3 := toC16 s30_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_n_3 : 1 = s30_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T : Nat := 12153156733378277288
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (18374966859414961920,4,[4,2,1,0],true) := mkSlice (w := 8) s31_B s30_B s30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_Z : List SliceD := [(18374966859414961920,4,[4,2,1,0],true)]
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
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[10,19,29],[0,6,12,17,18,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [1024,524288,536870912]
def s31_QM : List Nat := [1,64,4096,131072,262144,16777216,33554432,67108864,268435456,1073741824]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 1023 3 10 1024 1049601 1073741823 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_d_4 : List (List Nat) := [[w1,w2,w0,w3,w4]]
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
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 287671815721845758
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s32_B s15_B s15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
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
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,2,4,7,9],[0,10,11,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,4,16,128,512]
def s32_QM : List Nat := [1,1024,2048,4096,8192,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 63 5 6 64 17043521 1073741823 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_d_4 : List (List Nat) := [[w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [2272]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_x_4 := toC16 s32_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_n_4 : 1 = s32_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def stop_T : Nat := 14636621667810216
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,4,20),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (1085102592571150095,9,[0,3,1,5,4],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (71777214294589695,9,[0,5,2,4,1],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (4294967295,9,[0,3,1,2,4],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (6148914691236517205,8,[5,2,3,1,4],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (281470681808895,7,[0,5,3,2,1],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (17361641481138401520,7,[0,5,3,1,4],false) := mkSlice (w := 4) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (3689348814741910323,7,[0,2,5,3,4],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (18446462603027742720,7,[0,3,2,5,1],false) := mkSlice (w := 16) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (12297829382473034410,6,[1,2,5,3,4],false) := mkSlice (w := 1) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (18374966859414961920,5,[4,2,5,1,0],true) := mkSlice (w := 8) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (1085102592318504960,5,[0,1,3,4],false) := mkSlice (w := 32) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (57421771435671756,4,[0,5,2,4],false) := mkSlice (w := 2) stop_B s30_B s30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List SliceD := [(1085102592571150095,9,[0,3,1,5,4],false),(71777214294589695,9,[0,5,2,4,1],false),(4294967295,9,[0,3,1,2,4],false),(6148914691236517205,8,[5,2,3,1,4],false),(281470681808895,7,[0,5,3,2,1],false),(17361641481138401520,7,[0,5,3,1,4],false),(3689348814741910323,7,[0,2,5,3,4],false),(18446462603027742720,7,[0,3,2,5,1],false),(12297829382473034410,6,[1,2,5,3,4],false),(18374966859414961920,5,[4,2,5,1,0],true),(1085102592318504960,5,[0,1,3,4],false),(57421771435671756,4,[0,5,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_Z_ok : ∀ p ∈ stop_Z, SliceProp true stop_R stop_T p := by
  intro p hp
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(1,0,2),(1,1,2)]),(0,[(1,1,2),(3,0,5)]),(0,[(1,1,2),(3,0,5),(1,0,2)]),(0,[(1,1,2),(1,2,4),(1,0,2)]),(0,[(1,1,2),(0,0,4),(1,2,6)]),(0,[(1,1,2),(2,0,4),(1,2,6)]),(0,[(1,0,2),(1,1,2),(3,2,4)]),(0,[(1,1,2),(1,0,2),(3,4,6)]),(0,[(1,1,2),(1,0,2),(0,4,6)]),(0,[(1,0,2),(1,1,2),(0,0,4)]),(0,[(1,0,2),(1,1,2),(2,0,4)]),(0,[(1,1,2),(0,4,5),(3,0,2)]),(0,[(1,0,2),(1,1,2),(0,4,6)]),(0,[(1,1,2),(3,4,5),(3,0,2)]),(0,[(1,1,2),(3,4,5),(1,0,2)]),(0,[(1,1,2),(2,4,5),(3,0,2)]),(0,[(1,1,2),(2,4,5),(1,0,2)]),(0,[(1,2,4),(1,0,2)]),(0,[(1,0,2),(3,2,4)]),(0,[(1,0,2),(0,4,5)]),(0,[(1,0,2),(3,4,5)]),(0,[(1,0,4),(3,0,2)]),(0,[(3,0,2),(2,0,4)]),(0,[(3,0,2),(1,1,5)]),(0,[(3,0,2),(1,1,5),(3,1,4),(2,0,7)]),(0,[(3,0,2),(1,1,2),(1,0,4)]),(0,[(3,0,2),(1,1,2),(0,4,6),(1,0,4)]),(0,[(3,0,2),(1,1,2),(2,0,4)]),(0,[(3,0,2),(1,1,2)]),(0,[(3,0,2),(1,1,2),(1,0,1),(1,2,7)]),(0,[(3,0,2),(1,1,2),(2,0,1),(3,2,7)]),(0,[(1,1,2),(2,1,2),(1,0,6)]),(0,[(1,1,2),(0,3,4),(2,1,2),(1,0,7)]),(0,[(2,3,4),(1,1,2),(2,1,2),(1,0,7)]),(0,[(1,1,2),(3,3,5),(2,1,2),(1,0,7)]),(0,[(1,1,2),(1,3,4),(2,1,2),(1,0,7)]),(0,[(3,0,2),(1,1,2),(2,1,2),(1,0,7)]),(0,[(1,1,2),(0,4,5),(2,1,2),(1,0,7)]),(0,[(1,1,2),(3,4,5),(2,1,2),(1,0,7)]),(0,[(3,3,4),(1,1,2),(2,1,2),(1,0,7)]),(0,[(1,1,2),(3,0,2),(3,3,6)]),(0,[(3,0,2)]),(0,[(1,0,4)]),(0,[(1,1,2),(1,0,4)]),(0,[(1,1,2),(1,0,4),(0,0,2)]),(0,[(1,1,2),(1,0,4),(2,0,3),(2,2,7)]),(0,[(1,1,2),(3,0,5),(1,0,4)]),(0,[(1,1,2),(3,0,5),(2,0,4)]),(0,[(1,1,2),(3,0,4)]),(0,[(1,0,4),(2,1,2)]),(0,[(1,1,2),(3,2,4),(1,0,6)]),(0,[(1,1,2),(1,0,4),(3,2,6)]),(0,[(1,1,2),(2,0,2),(1,4,6)]),(0,[(1,1,2),(0,4,5),(1,0,4)]),(0,[(1,1,2),(0,4,5),(3,0,4)]),(0,[(1,1,2),(1,1,2),(0,0,6)]),(0,[(1,1,2),(2,0,4)]),(0,[(1,0,4),(3,2,5)]),(0,[(3,0,4),(1,2,5)]),(0,[(1,1,2),(1,2,4),(3,0,6)]),(0,[(3,0,4),(1,2,5),(1,1,2)]),(0,[(1,1,2),(2,0,2),(2,4,6)]),(0,[(3,0,4)]),(0,[(1,1,2),(0,0,4)]),(0,[(3,0,4),(2,1,2)]),(0,[(1,1,2),(3,4,5),(3,0,4)]),(0,[(1,1,2),(3,4,5),(1,0,4)]),(0,[(1,1,2)]),(0,[(1,1,2),(1,0,1),(1,2,6)]),(0,[(2,2,3),(1,1,2)]),(0,[(1,1,2),(3,0,5),(1,0,1),(3,2,7)]),(0,[(1,1,2),(1,0,3),(1,0,1),(3,2,7)]),(0,[(1,0,1),(3,2,5),(1,1,2),(2,0,3)]),(0,[(1,1,2),(1,2,3)]),(0,[(1,1,2),(2,0,1),(3,2,6)]),(0,[(1,1,2),(1,0,1),(3,2,6)]),(0,[(1,1,2),(0,3,4),(1,0,1),(3,2,7)]),(0,[(2,3,4),(1,1,2),(1,0,1),(3,2,7)]),(0,[(1,1,2),(0,2,3)]),(0,[(1,1,2),(1,1,2),(3,3,6)]),(0,[(1,1,2),(1,1,2),(0,3,6)]),(0,[(1,0,1),(1,2,5),(2,1,2)]),(0,[(1,1,2),(2,0,3)]),(0,[(1,1,2),(0,0,3)]),(0,[(1,1,2),(1,2,4)]),(0,[(1,2,4),(3,0,5),(2,1,2)]),(0,[(1,1,2),(0,4,5),(1,2,4)]),(0,[(3,2,4),(1,0,5),(2,1,2)]),(0,[(3,2,4),(1,0,5),(1,1,2),(3,0,2)]),(0,[(1,1,2),(3,4,5),(3,2,4),(1,0,7)]),(0,[(1,1,2),(3,2,4)]),(0,[(1,1,2),(3,4,5),(3,2,4)]),(0,[(1,1,2),(0,4,5)]),(0,[(1,1,2),(0,4,5),(1,1,4),(3,2,7)]),(0,[(1,1,2),(1,1,2),(1,4,6)]),(0,[(1,1,2),(1,1,4),(3,2,6)]),(0,[(1,1,2),(1,4,5)]),(0,[(1,1,2),(3,4,5),(2,2,3)]),(0,[(1,1,2),(3,4,5),(1,2,3)]),(0,[(1,1,2),(3,4,5)]),(0,[(1,1,2),(0,3,4)]),(0,[(1,1,2),(3,3,4)]),(0,[(1,1,2),(3,4,5),(3,1,4),(1,2,7)]),(0,[(1,1,2),(1,3,4)]),(0,[(1,1,2),(2,3,4)]),(0,[(1,1,2),(2,4,5)]),(0,[(0,2,4),(1,0,5)]),(0,[(0,2,4)]),(0,[(0,2,4),(1,1,5)]),(0,[(1,2,4)]),(0,[(1,2,4),(3,0,5)]),(0,[(2,2,4),(1,0,5)]),(0,[(2,2,4),(1,1,5)]),(0,[(2,2,4)]),(0,[(3,2,4),(1,0,5)]),(0,[(3,2,4)]),(1,[]),(1,[(1,0,4)]),(1,[(1,0,4),(3,0,4)]),(1,[(2,0,4)]),(1,[(0,3,4)]),(1,[(3,3,4)]),(1,[(1,0,4),(0,0,4)]),(1,[(1,0,4),(0,3,4)]),(1,[(1,0,4),(3,3,4)]),(1,[(1,0,4),(0,3,5)]),(1,[(1,0,4),(3,3,5)]),(1,[(1,3,4),(3,0,4)]),(1,[(0,0,3),(1,4,5)]),(1,[(3,0,3),(3,4,5)]),(1,[(1,1,2),(0,0,3),(1,4,6)]),(1,[(1,1,2),(3,0,3),(3,4,6)]),(1,[(3,1,2),(0,0,3),(1,4,6)]),(1,[(3,1,2),(3,0,3),(3,4,6)]),(1,[(3,3,4),(1,2,5)]),(1,[(1,0,3),(1,4,5)]),(1,[(2,0,3),(1,4,5)]),(1,[(3,0,4),(1,2,5)]),(1,[(3,0,4),(1,2,5),(1,0,3)]),(1,[(3,0,4)]),(1,[(3,0,3),(0,4,5)]),(1,[(3,0,4),(0,0,3)]),(1,[(3,0,4),(1,3,5)]),(1,[(3,0,4),(2,3,4)]),(1,[(1,0,3),(2,4,5)]),(1,[(3,0,4),(2,0,3)]),(1,[(3,0,4),(2,3,5)]),(1,[(3,0,4),(1,1,2),(2,0,3)]),(1,[(3,0,4),(1,0,3)]),(1,[(1,0,3),(0,0,4)]),(1,[(0,3,4),(1,0,3),(0,0,4)]),(1,[(3,0,4),(1,0,3),(3,3,4)]),(1,[(3,0,4),(2,0,4),(1,3,6)]),(1,[(3,0,4),(1,1,5),(2,0,4),(1,3,7)]),(1,[(3,0,4),(1,1,2),(2,0,4),(1,3,7)]),(1,[(3,1,2),(3,0,4),(2,0,4),(1,3,7)]),(1,[(0,0,4)]),(1,[(3,0,4),(1,1,5),(2,0,4)]),(1,[(1,0,4),(2,0,1),(2,4,6)]),(1,[(1,0,4),(2,0,1),(0,4,6)]),(1,[(1,0,4),(1,0,1),(2,4,6)]),(1,[(1,0,4),(1,1,2),(0,0,4)]),(1,[(3,0,4),(1,1,2),(2,0,4)]),(1,[(1,0,4),(1,1,2),(1,0,1),(2,4,7)]),(1,[(3,0,4),(1,0,4),(1,1,2)]),(1,[(3,1,2),(1,0,4),(0,0,4)]),(1,[(3,0,4),(2,0,4)]),(1,[(0,3,4),(0,0,4)]),(1,[(1,3,4),(0,0,4)]),(1,[(2,3,4),(1,0,5)]),(1,[(1,1,2),(2,3,4),(1,0,6)]),(1,[(3,1,2),(2,3,4),(1,0,6)]),(1,[(3,3,4),(1,2,5),(0,0,4)]),(1,[(3,3,4),(0,0,4)]),(1,[(3,3,4),(2,3,4),(0,0,4)]),(1,[(1,3,4),(3,0,5)]),(1,[(2,3,4),(0,0,4)]),(1,[(1,0,3)]),(1,[(1,0,3),(3,2,5)]),(1,[(1,0,3),(3,3,4)]),(1,[(0,3,4),(1,0,5)]),(1,[(1,0,3),(0,4,5)]),(1,[(1,0,3),(0,4,5),(0,1,4)]),(1,[(1,0,3),(0,4,5),(1,1,2),(0,1,4)]),(1,[(0,0,4),(1,3,5)]),(1,[(2,0,3),(0,4,5)]),(1,[(2,0,4),(1,3,5)]),(1,[(1,0,1),(1,0,3),(1,4,6)]),(1,[(1,0,1),(2,0,4),(1,3,6)]),(1,[(1,0,1),(1,1,2),(1,0,3),(1,4,7)]),(1,[(1,0,1),(1,1,2),(2,0,4),(1,3,7)]),(1,[(1,0,3),(3,4,5),(0,1,4)]),(1,[(3,1,4),(2,3,4),(1,0,6)]),(1,[(3,1,4),(2,0,4),(1,3,6)]),(1,[(1,0,3),(3,4,5),(1,1,2),(0,1,4)]),(1,[(3,1,4),(1,1,2),(2,3,4),(1,0,7)]),(1,[(3,1,4),(1,1,2),(2,0,4),(1,3,7)]),(1,[(1,1,2),(1,0,3),(1,4,6)]),(1,[(1,1,2),(2,0,4),(1,3,6)]),(1,[(3,1,2),(1,0,3),(1,4,6)]),(1,[(3,1,2),(2,0,4),(1,3,6)]),(1,[(1,0,3),(3,4,5)]),(1,[(3,0,3),(1,4,5)]),(1,[(3,0,3)]),(1,[(3,1,4),(1,1,2),(2,0,4),(2,3,7)]),(1,[(3,1,4),(2,0,4),(2,3,6)]),(1,[(1,1,2),(2,0,4),(2,3,6)]),(1,[(3,1,2),(2,0,4),(2,3,6)]),(1,[(2,0,4),(2,3,5)]),(1,[(3,3,4),(1,0,5)]),(1,[(0,0,3),(0,4,5)]),(1,[(0,0,4),(2,3,5)]),(1,[(3,0,3),(2,4,5)]),(1,[(3,3,4),(3,0,3)]),(1,[(1,0,1),(2,0,4)]),(1,[(1,1,2),(0,1,4),(1,0,6)]),(1,[(1,0,1),(1,1,2),(2,0,4)]),(1,[(1,0,1),(0,4,5),(1,1,2),(2,0,4)]),(1,[(1,1,2),(0,3,5),(1,0,1),(2,0,4)]),(1,[(1,1,2),(0,3,5),(0,1,4),(1,0,7)]),(1,[(1,1,2),(3,3,5),(1,0,1),(2,0,4)]),(1,[(1,1,2),(3,3,5),(0,1,4),(1,0,7)]),(1,[(1,0,1),(0,4,5),(2,0,4)]),(1,[(0,1,4),(1,0,5)]),(1,[(1,0,4),(2,0,1)]),(1,[(1,0,4),(3,2,5)]),(1,[(2,0,4),(1,1,2),(1,0,1),(2,4,7)]),(1,[(1,0,4),(3,1,5),(1,1,2)]),(1,[(2,0,4),(1,0,1),(2,4,6)]),(1,[(1,1,4),(3,0,4)]),(1,[(0,0,1),(1,4,5)]),(1,[(2,0,1),(3,4,5)]),(1,[(1,0,4),(3,1,4)]),(1,[(1,0,4),(0,1,4)]),(1,[(1,0,4),(0,1,4),(1,0,6)]),(1,[(1,0,4),(1,1,2),(0,1,4),(1,0,7)]),(1,[(3,1,4),(3,0,4)]),(1,[(1,0,4),(1,1,2),(0,1,4)]),(1,[(3,1,4),(1,1,2),(3,0,4)]),(1,[(3,1,4),(1,1,2),(2,0,4)]),(1,[(3,1,4),(2,0,4)]),(1,[(1,1,2),(1,0,4)]),(1,[(1,1,2),(2,0,4)]),(1,[(1,0,4),(1,1,2),(3,1,4)]),(1,[(1,1,2),(1,0,4),(0,1,6)]),(1,[(1,1,2),(3,1,4),(1,0,6)]),(1,[(1,1,2),(1,0,1),(2,4,6)]),(1,[(1,1,2),(1,1,3),(2,0,4)]),(1,[(1,1,2),(0,3,5),(2,0,4)]),(1,[(1,1,2),(3,3,5),(2,0,4)]),(1,[(3,1,2),(1,0,4)]),(1,[(0,3,4),(2,0,4)]),(1,[(3,3,4),(1,2,5),(2,0,4)]),(1,[(3,3,4),(2,0,4)]),(1,[(1,1,4),(3,0,5)]),(1,[(1,0,1),(3,4,5)]),(1,[(1,0,4),(3,1,5)]),(1,[(1,0,4),(0,1,5)]),(1,[(3,1,4),(1,0,5)]),(1,[(1,0,1),(2,4,5)]),(1,[(1,1,3),(2,0,4)]),(1,[(3,1,3),(2,0,4)]),(1,[(3,0,4),(1,1,5)]),(1,[(3,0,4),(2,1,5)]),(1,[(3,0,4),(2,1,4)]),(1,[(2,0,3),(2,4,5)]),(1,[(0,0,3),(2,4,5)]),(1,[(1,3,4),(0,3,4)]),(1,[(1,3,4)]),(1,[(2,3,4)]),(1,[(2,3,4),(1,0,5),(3,3,4)]),(1,[(2,3,4),(3,3,4)]),(1,[(0,3,4),(2,3,4)]),(1,[(0,3,4),(1,1,2),(2,3,4)]),(1,[(1,0,1),(2,3,4)]),(1,[(1,0,1),(1,1,2),(2,3,4)]),(1,[(1,1,4),(3,3,4)]),(1,[(0,1,3),(1,4,5)]),(1,[(3,1,3),(3,4,5)]),(1,[(1,3,4),(3,1,4)]),(1,[(3,3,4),(1,2,5),(1,0,4)]),(1,[(3,3,4),(1,2,5),(0,1,4)]),(1,[(3,3,4),(1,2,5),(2,1,4)]),(1,[(3,3,4),(1,2,5),(1,1,4)]),(1,[(3,3,4),(1,1,5)]),(1,[(3,1,3),(2,4,5)]),(1,[(3,1,3),(0,4,5)]),(1,[(1,1,4),(3,3,5)]),(1,[(1,1,3),(2,4,5)]),(1,[(3,3,4),(1,3,4)]),(1,[(3,3,4),(1,1,2),(1,3,4)]),(1,[(2,3,4),(1,0,5),(0,1,4)]),(1,[(2,3,4),(1,0,5),(1,1,2),(0,1,4)]),(1,[(2,3,4),(1,1,5)]),(1,[(1,1,3),(1,4,5)]),(1,[(3,1,4),(2,3,5)]),(1,[(0,3,4),(2,0,3)]),(1,[(3,3,4),(0,0,3)]),(2,[]),(2,[(1,0,2)]),(2,[(1,1,2),(3,0,5),(1,0,2)]),(2,[(1,0,2),(1,1,2)]),(2,[(1,0,2),(1,1,2),(1,2,4)]),(2,[(1,0,2),(1,1,2),(3,2,4)]),(2,[(1,0,2),(0,4,5),(1,1,2)]),(2,[(1,0,2),(3,4,5),(1,1,2)]),(2,[(1,0,2),(1,1,2),(0,4,6)]),(2,[(1,1,2),(3,4,5),(1,0,2)]),(2,[(1,1,2),(2,4,5),(1,0,2)]),(2,[(1,0,2),(1,2,4)]),(2,[(1,0,2),(3,2,4)]),(2,[(1,0,2),(0,4,5)]),(2,[(1,0,2),(3,4,5)]),(2,[(3,0,2),(1,3,5),(1,0,4)]),(2,[(3,0,2),(1,3,5)]),(2,[(3,0,2),(1,1,5)]),(2,[(3,0,2)]),(2,[(1,0,4),(3,0,2)]),(2,[(3,0,2),(1,1,2),(1,0,4)]),(2,[(1,1,2),(0,4,5),(1,0,4),(3,0,2)]),(2,[(1,1,2),(3,0,2)]),(2,[(3,0,2),(1,1,2),(1,0,1),(1,2,7)]),(2,[(3,0,2),(1,1,2),(2,0,1),(3,2,7)]),(2,[(1,1,2),(0,4,5),(3,0,2)]),(2,[(1,1,2),(3,4,5),(3,0,2)]),(2,[(1,1,2),(2,4,5),(3,0,2)]),(2,[(1,0,4)]),(2,[(1,1,2),(3,0,5),(1,0,4)]),(2,[(1,1,2),(1,0,4)]),(2,[(1,1,2),(1,0,4),(3,2,6)]),(2,[(1,0,4),(3,3,5),(1,1,2)]),(2,[(1,1,2),(0,4,5),(1,0,4)]),(2,[(3,2,4),(1,0,5)]),(2,[(1,0,4),(3,2,5)]),(2,[(1,0,4),(3,3,5)]),(2,[(3,0,4),(1,2,5)]),(2,[(3,0,4),(1,2,5),(1,1,2)]),(2,[(3,0,4)]),(2,[(1,1,2),(3,0,4)]),(2,[(1,1,2),(3,4,5),(3,0,4)]),(2,[(1,1,2),(3,0,5),(1,0,1),(3,2,7)]),(2,[(1,1,2),(1,0,1),(1,2,6)]),(2,[(1,0,1),(1,2,5),(2,1,2)]),(2,[(1,1,2),(1,0,1),(3,2,6)]),(2,[(0,3,4),(1,1,2),(1,0,1),(3,2,7)]),(2,[(2,3,4),(1,1,2),(1,0,1),(3,2,7)]),(2,[(1,1,2),(2,0,1),(3,2,6)]),(2,[(1,1,2),(3,0,5)]),(2,[(1,1,2)]),(2,[(1,1,2),(1,2,4),(3,0,6)]),(2,[(1,1,2),(1,2,4)]),(2,[(1,1,2),(0,4,5),(1,2,4)]),(2,[(3,2,4),(1,0,5),(1,1,2)]),(2,[(1,1,2),(3,4,5),(3,2,4),(1,0,7)]),(2,[(1,1,2),(3,2,4)]),(2,[(1,1,2),(3,4,5),(3,2,4)]),(2,[(1,1,2),(0,4,5)]),(2,[(1,1,2),(0,4,5),(1,1,4),(3,2,7)]),(2,[(1,1,2),(1,1,2),(1,4,6)]),(2,[(1,1,2),(1,4,5)]),(2,[(1,1,2),(3,4,5)]),(2,[(1,1,2),(3,4,5),(3,1,4),(1,2,7)]),(2,[(1,1,2),(2,4,5)]),(2,[(0,2,4),(1,0,5)]),(2,[(0,2,4)]),(2,[(0,2,4),(1,1,5)]),(2,[(1,2,4),(3,0,5)]),(2,[(1,2,4)]),(2,[(2,2,4),(1,0,5)]),(2,[(2,2,4),(1,3,5)]),(2,[(2,2,4),(1,1,5)]),(2,[(2,2,4)]),(2,[(3,2,4)]),(3,[]),(3,[(1,2,3)]),(3,[(1,2,3),(1,3,4)]),(3,[(1,2,3),(3,3,4)]),(3,[(1,2,3),(2,3,4)]),(3,[(1,2,3),(0,3,4)]),(3,[(1,2,3),(0,4,5)]),(3,[(1,2,3),(1,0,1),(3,0,3)]),(3,[(3,0,1),(1,2,3)]),(3,[(1,2,3),(3,4,5)]),(3,[(0,3,4)]),(3,[(2,3,4)]),(3,[(1,1,3)]),(3,[(2,2,3)]),(3,[(1,2,3),(1,0,3)]),(3,[(1,2,4),(3,3,5),(1,2,3)]),(3,[(3,2,4),(1,3,5),(1,2,3)]),(3,[(1,2,3),(2,4,5)]),(3,[(1,2,3),(3,1,4)]),(3,[(3,3,4)]),(3,[(1,2,3),(1,4,5)]),(3,[(1,2,3),(3,0,5)]),(3,[(2,2,3),(1,2,3)]),(3,[(3,0,3),(1,2,3)]),(3,[(1,2,3),(1,0,1)]),(3,[(1,2,3),(3,0,5),(1,0,1)]),(3,[(1,1,3),(2,4,5),(1,2,3)]),(3,[(0,3,4),(1,2,5)]),(3,[(1,3,4)]),(3,[(2,3,4),(1,2,5)]),(3,[(1,1,3),(2,4,5)]),(3,[(1,1,3),(2,4,5),(2,2,3)]),(4,[]),(4,[(1,2,4)]),(4,[(1,2,4),(1,0,4)]),(4,[(1,0,4)]),(4,[(3,0,4),(1,3,5)]),(4,[(3,0,4),(1,2,5)]),(4,[(3,0,4),(1,2,4)]),(4,[(3,0,4)]),(4,[(2,0,3),(1,2,4)]),(4,[(2,0,4)]),(4,[(1,2,4),(1,1,4)]),(4,[(3,1,4),(1,2,4),(1,1,3)]),(4,[(3,1,4),(1,2,4)]),(4,[(1,2,4),(1,1,3)]),(4,[(3,1,3),(1,2,4)]),(4,[(3,0,2)]),(4,[(2,0,3)]),(4,[(2,0,3),(1,1,5)]),(4,[(2,0,1),(3,3,5)]),(4,[(1,1,3),(0,0,5)]),(4,[(2,0,3),(2,2,4)]),(5,[]),(5,[(1,0,3),(1,2,3)]),(5,[(1,0,3),(1,2,3),(1,0,1)]),(5,[(1,0,3),(3,1,5),(1,2,3)]),(5,[(1,0,3)]),(5,[(1,0,4)]),(5,[(3,0,3),(1,2,5)]),(5,[(2,2,3)]),(5,[(3,0,3),(1,2,3)]),(5,[(1,2,3),(1,0,4)]),(5,[(1,2,3)]),(5,[(3,3,4),(1,0,5)]),(5,[(1,2,3),(1,1,3)]),(5,[(3,1,3),(1,2,3)]),(5,[(1,2,3),(2,2,3),(1,0,6)]),(5,[(1,2,3),(1,0,1)]),(5,[(3,0,1),(1,2,3)]),(5,[(3,1,3),(1,0,5),(1,2,3)]),(5,[(1,2,3),(0,1,5)]),(5,[(1,2,3),(3,1,5)]),(5,[(0,3,4),(1,2,5)]),(5,[(2,3,4),(1,2,5)]),(6,[]),(6,[(3,0,3)]),(6,[(0,0,4)]),(6,[(2,0,4)]),(6,[(0,3,4)]),(6,[(2,3,4),(1,1,5)]),(6,[(2,3,4)]),(6,[(1,0,3),(1,4,5)]),(6,[(1,1,2),(1,0,3),(1,4,6)]),(6,[(1,0,4)]),(6,[(0,3,4),(1,0,4)]),(6,[(1,0,4),(3,3,5)]),(6,[(1,0,4),(3,3,5),(1,1,2)]),(6,[(1,0,3)]),(6,[(1,0,3),(2,1,2)]),(6,[(1,0,3),(1,1,2)]),(6,[(1,0,3),(1,1,2),(0,4,6)]),(6,[(1,1,2),(3,4,5),(1,0,3)]),(6,[(1,3,4)]),(6,[(1,3,4),(1,1,2)]),(6,[(3,3,4)]),(6,[(1,0,4),(3,1,5)]),(6,[(2,3,4),(1,0,4)]),(6,[(0,3,4),(1,0,5)]),(6,[(0,3,4),(1,0,5),(1,1,2)]),(6,[(2,3,4),(1,0,5)]),(6,[(2,3,4),(1,0,5),(1,1,2)]),(6,[(3,3,4),(1,0,5)]),(6,[(3,3,4),(1,0,5),(1,1,2)]),(7,[]),(7,[(1,1,4),(3,0,5)]),(7,[(1,1,4)]),(7,[(1,0,4),(1,1,4)]),(7,[(1,0,4)]),(7,[(3,0,4),(1,1,5)]),(7,[(3,0,4),(1,1,5),(1,2,3)]),(7,[(3,0,4),(1,1,4)]),(7,[(1,1,4),(3,0,4),(1,3,6)]),(7,[(3,0,4),(1,1,4),(1,2,3)]),(7,[(2,2,3),(3,0,4),(1,1,4)]),(7,[(1,1,4),(1,0,3),(1,2,3)]),(7,[(1,1,4),(1,0,3)]),(7,[(1,1,4),(1,3,4)]),(7,[(3,3,4),(1,1,4),(1,2,3)]),(7,[(3,3,4),(1,1,4)]),(7,[(1,1,4),(1,2,3)]),(7,[(2,2,3),(1,1,4)]),(7,[(3,0,4),(1,2,5),(1,1,4)]),(8,[]),(8,[(1,0,3)]),(8,[(1,0,3),(1,1,2)]),(8,[(2,1,2),(1,0,3)]),(8,[(1,1,2)]),(8,[(2,1,2)]),(8,[(1,0,3),(1,1,2),(0,4,6)]),(8,[(1,0,3),(3,4,5)]),(8,[(3,0,3)]),(9,[]),(10,[]),(10,[(1,0,1),(1,1,2)]),(10,[(1,1,2)]),(11,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,5,7,8,9,12,13,15,19,20,21,24,25,27,33,37,38,42,43,44,45,48,49],[0,1,2,4,6,10,14,16,17,18,22,23,26,28,29,32,36,50,51,56,57,58,59,61,62])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,32,128,256,512,4096,8192,32768,524288,1048576,2097152,16777216,33554432,134217728,8589934592,137438953472,274877906944,4398046511104,8796093022208,17592186044416,35184372088832,281474976710656,562949953421312]
def stop_QM : List Nat := [1,2,4,16,64,1024,16384,65536,131072,262144,4194304,8388608,67108864,268435456,536870912,4294967296,68719476736,1125899906842624,2251799813685248,72057594037927936,144115188075855872,288230376151711744,576460752303423488,2305843009213693952,4611686018427387904]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 512 512 33554431 23 25 33554432 (ofL [1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057,1099511660544,36028798092705824,35184373137408,1024]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,34359738367]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_P : List (List Nat) := [[511,450,498,407,507,479,376,375,408,302,2,499,428,118,343,500],[429,480,0,320,52,481,13,300,27,413,381,486,50,384,3,171],[23,392,303,119,15,120,459,309,362,510,332,509,123,140,382,25],[122,45,354,1,4,455,317,323,315,136,310,101,116,301,334,378],[409,308,17,393,438,349,364,330,94,372,177,415,439,463,70,110],[114,108,512,31,129,395,340,358,113,513,141,514,367,180,338,60],[271,457,465,127,128,377,304,5,305,61,86,515,517,71,522,441],[307,477,8,456,142,145,146,150,361,402,270,92,98,521,526,471],[412,360,404,19,20,139,352,356,69,350,518,519,342,520,529,383],[549,454,131,137,508,468,182,211,30,337,96,107,516,524,525,530],[533,501,434,539,548,327,588,9,306,53,331,423,311,312,319,322],[44,111,117,458,229,523,532,461,162,540,545,326,561,586,594,379],[380,394,351,59,112,43,64,109,115,165,172,173,197,527,531,534],[537,538,33,541,542,543,488,544,551,553,565,569,576,587,595,597],[633,420,425,10,57,77,316,203,335,204,179,205,528,478,535,536],[389,163,546,547,550,552,16,562,575,577,345,578,579,580,581,582],[584,89,589,590,593,596,598,601,618,453,126]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_3 : List (List Nat) := [[w26,w23,w6,w125],[w467,w1,w6,w125]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_3 := toC16 stop_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_3 : 2 = stop_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_4_0 : List (List Nat) := [[w16,w6,w4,w175,w13],[w1,w6,w4,w287,w13],[w468,w28,w6,w4,w5],[w214,w6,w4,w5,w13],[w32,w214,w6,w4,w5],[w15,w6,w84,w85,w5],[w288,w1,w6,w4,w13],[w1,w6,w289,w4,w13],[w290,w2,w6,w4,w13],[w2,w6,w84,w85,w55],[w26,w1,w6,w84,w85],[w469,w1,w6,w4,w13],[w291,w39,w22,w6,w4],[w126,w26,w22,w6,w4],[w26,w127,w1,w6,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 2) (nx := stop_x_3) (decHints stop_P 7 [2159616273984028477,20282728335]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_4_1 : List (List Nat) := [[w148,w167,w6,w4,w5],[w2,w6,w292,w4,w470],[w26,w40,w23,w6,w13],[w23,w2,w6,w125,w5],[w26,w72,w1,w6,w125],[w1,w471,w6,w125,w5],[w26,w98,w23,w6,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 2) (nx := stop_x_3) (decHints stop_P 4 [125336263194399]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ stop_d_4_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 stop_l_4_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 22 = stop_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_0 : List (List Nat) := [[w44,w16,w28,w6,w4,w5],[w16,w6,w4,w41,w55,w13],[w16,w0,w6,w4,w175,w5],[w16,w0,w6,w4,w472,w5],[w1,w0,w6,w4,w287,w5],[w215,w1,w6,w4,w41,w13],[w176,w1,w16,w6,w4,w13],[w293,w16,w28,w6,w4,w5],[w16,w28,w6,w4,w5,w55],[w216,w16,w28,w6,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 22) (nx := stop_x_4) (decHints stop_P 12 [16282253669273220895,11664044806182412093,14]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_1 : List (List Nat) := [[w1,w28,w6,w4,w5,w473],[w215,w1,w28,w6,w4,w5],[w148,w1,w16,w6,w4,w5],[w1,w2,w46,w4,w13,w294],[w295,w1,w2,w46,w4,w13],[w474,w1,w2,w46,w4,w5],[w1,w2,w46,w4,w475,w5],[w476,w1,w2,w46,w4,w5],[w1,w2,w46,w4,w296,w13],[w214,w0,w6,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 22) (nx := stop_x_4) (decHints stop_P 6 [403537760592351]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_2 : List (List Nat) := [[w77,w0,w6,w4,w5,w99],[w77,w15,w6,w4,w5,w13],[w32,w77,w15,w6,w4,w5],[w6,w14,w4,w5,w99,w477],[w478,w6,w14,w4,w5,w99],[w78,w0,w6,w14,w4,w99],[w0,w6,w14,w4,w99,w149],[w15,w297,w0,w6,w4,w5],[w15,w0,w6,w84,w4,w5],[w15,w0,w6,w14,w85,w5],[w98,w15,w0,w6,w14,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 22) (nx := stop_x_4) (decHints stop_P 12 [2160761208749920479,2159616591542710252,17447190440086810381,12813]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_3 : List (List Nat) := [[w78,w15,w6,w14,w4,w13],[w15,w6,w84,w4,w5,w13],[w15,w6,w14,w4,w13,w149],[w15,w6,w14,w85,w5,w13],[w98,w15,w6,w14,w5,w13],[w15,w28,w6,w14,w4,w5],[w15,w0,w6,w298,w4,w5],[w1,w177,w0,w47,w6,w5],[w127,w15,w1,w0,w6,w5],[w1,w177,w6,w4,w5,w13],[w32,w1,w177,w6,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 22) (nx := stop_x_4) (decHints stop_P 16 [17632754584354946703,15122843517075906323,16086046374103028722,10930147493920]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_4 : List (List Nat) := [[w176,w15,w1,w6,w4,w13],[w1,w28,w6,w4,w5,w99],[w299,w15,w28,w6,w4,w5],[w148,w15,w1,w6,w4,w5],[w40,w178,w1,w0,w6,w5],[w178,w1,w6,w4,w5,w13],[w32,w178,w1,w6,w4,w5],[w26,w1,w128,w6,w4,w13],[w77,w2,w6,w4,w55,w13],[w288,w1,w0,w6,w4,w5],[w26,w77,w1,w6,w4,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 22) (nx := stop_x_4) (decHints stop_P 17 [940129655597965535,13898103012530904845,13970153946521279984,30414628895591934]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_5 : List (List Nat) := [[w22,w2,w3,w4,w300,w13],[w1,w0,w6,w289,w4,w5],[w26,w1,w6,w150,w4,w13],[w26,w129,w1,w6,w4,w13],[w26,w44,w6,w14,w4,w13],[w2,w301,w6,w14,w4,w13],[w2,w6,w84,w4,w55,w13],[w2,w6,w14,w85,w55,w13],[w98,w2,w6,w14,w55,w13],[w290,w2,w0,w6,w4,w5],[w1,w6,w14,w4,w302,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 22) (nx := stop_x_4) (decHints stop_P 23 [10370679367964948015,18145249090265355774,15123031533516966693,16135568374311489010,16788436309953606609,2355551]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_6 : List (List Nat) := [[w130,w83,w1,w6,w4,w13],[w1,w6,w303,w14,w4,w13],[w26,w1,w6,w84,w4,w13],[w26,w304,w1,w6,w4,w13],[w26,w1,w6,w14,w85,w13],[w26,w98,w1,w6,w14,w13],[w1,w2,w6,w84,w85,w5],[w1,w479,w6,w4,w5,w13],[w1,w2,w6,w305,w4,w13],[w39,w22,w306,w6,w4,w5],[w22,w2,w6,w4,w5,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 22) (nx := stop_x_4) (decHints stop_P 23 [16000719376282939967,5451593327124410719,4896327198286467551,2661978901876822495,2806375112031204159]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_7 : List (List Nat) := [[w126,w22,w2,w6,w4,w5],[w39,w17,w22,w6,w4,w5],[w39,w22,w6,w4,w5,w61],[w40,w39,w22,w2,w6,w5],[w40,w307,w22,w2,w0,w5],[w26,w1,w6,w131,w4,w13],[w26,w1,w47,w6,w41,w13],[w26,w127,w1,w0,w6,w5],[w127,w1,w2,w6,w5,w13],[w78,w1,w2,w47,w41,w13],[w32,w127,w1,w2,w6,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 22) (nx := stop_x_4) (decHints stop_P 7 [16117571558580286319,238352225]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_8 : List (List Nat) := [[w26,w106,w1,w6,w4,w13],[w1,w2,w6,w4,w175,w13],[w480,w1,w0,w6,w4,w5],[w26,w1,w132,w6,w4,w13],[w1,w2,w28,w6,w481,w5],[w1,w482,w28,w6,w4,w5],[w483,w1,w2,w6,w4,w5],[w1,w484,w28,w6,w4,w5],[w1,w485,w28,w6,w4,w5],[w486,w1,w2,w6,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 22) (nx := stop_x_4) (decHints stop_P 8 [1006961287512072415,3441291426]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_9 : List (List Nat) := [[w308,w1,w28,w6,w4,w5],[w1,w28,w180,w6,w4,w61],[w78,w1,w28,w6,w4,w61],[w1,w487,w28,w6,w4,w5],[w1,w488,w2,w6,w4,w5],[w148,w17,w1,w6,w4,w5],[w2,w28,w6,w292,w4,w5],[w489,w2,w28,w6,w4,w5],[w26,w40,w23,w0,w6,w5],[w40,w23,w2,w6,w5,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 22) (nx := stop_x_4) (decHints stop_P 6 [8013576915321205215,13812]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_10 : List (List Nat) := [[w32,w40,w23,w2,w6,w5],[w26,w40,w72,w1,w6,w13],[w72,w1,w2,w6,w125,w5],[w26,w1,w23,w6,w4,w13],[w23,w2,w0,w6,w4,w490],[w491,w23,w2,w0,w6,w4],[w23,w2,w492,w6,w4,w5],[w493,w23,w2,w6,w4,w5],[w23,w6,w4,w5,w61,w13],[w32,w23,w6,w4,w5,w61],[w26,w23,w0,w6,w4,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 22) (nx := stop_x_4) (decHints stop_P 12 [8013578977089905119,16090002423696832500,1702432]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_11 : List (List Nat) := [[w26,w23,w6,w4,w5,w13],[w26,w23,w6,w4,w13],[w26,w32,w23,w6,w4,w5],[w26,w309,w23,w0,w6,w4],[w32,w23,w2,w6,w4,w13],[w23,w2,w180,w6,w4,w13],[w78,w23,w2,w6,w4,w13],[w98,w23,w2,w6,w5,w13],[w23,w2,w6,w494,w4,w5],[w495,w23,w2,w6,w4,w5],[w2,w73,w151,w4,w55,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 22) (nx := stop_x_4) (decHints stop_P 14 [2158950313769484107,1870523446924107562,24472513634677151]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_12 : List (List Nat) := [[w2,w69,w152,w4,w55,w13],[w310,w1,w2,w69,w4,w13],[w311,w1,w2,w69,w4,w13],[w39,w22,w2,w496,w3,w4],[w291,w39,w22,w2,w3,w4],[w17,w22,w2,w4,w5,w179],[w126,w17,w22,w2,w4,w5],[w126,w22,w497,w2,w3,w4],[w126,w26,w22,w2,w3,w4],[w40,w39,w22,w2,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 22) (nx := stop_x_4) (decHints stop_P 4 [3776537099791]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_13 : List (List Nat) := [[w39,w312,w2,w3,w4,w5],[w39,w17,w312,w2,w4,w5],[w498,w22,w2,w3,w4,w5],[w22,w2,w3,w499,w4,w5],[w500,w39,w2,w3,w4,w5],[w39,w22,w3,w501,w4,w5],[w502,w22,w2,w3,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 22) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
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
theorem stop_n_5 : 145 = stop_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_0 : List (List Nat) := [[w2,w16,w0,w6,w4,w5,w181],[w1,w2,w16,w28,w6,w4,w5],[w44,w16,w0,w47,w6,w4,w5],[w40,w44,w16,w0,w6,w4,w5],[w1,w16,w0,w6,w4,w5,w313],[w16,w0,w6,w4,w41,w5,w55],[w216,w16,w0,w6,w4,w41,w5],[w215,w1,w0,w6,w4,w41,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 145) (nx := stop_x_5) (decHints stop_P 18 [18311360380694297297,1653895118668040962,889151]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_1 : List (List Nat) := [[w1,w16,w6,w4,w41,w5,w13],[w32,w1,w16,w6,w4,w41,w5],[w176,w1,w16,w0,w6,w4,w5],[w1,w16,w28,w6,w4,w5],[w1,w16,w0,w6,w4,w5,w217],[w1,w16,w0,w6,w4,w5,w218],[w1,w2,w219,w46,w4,w5,w13],[w32,w1,w2,w219,w46,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 145) (nx := stop_x_5) (decHints stop_P 41 [9286220181596490557,16097822611051451381,937822629540001408,17806958026600435469,13438516982849883941,15262805489387054837,12400383]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_2 : List (List Nat) := [[w1,w2,w0,w46,w4,w5,w294],[w1,w2,w46,w4,w220,w5,w13],[w32,w1,w2,w46,w4,w220,w5],[w295,w1,w2,w0,w46,w4,w5],[w1,w2,w503,w46,w4,w5],[w1,w2,w0,w46,w4,w5,w504],[w221,w1,w2,w46,w4,w5,w13],[w32,w221,w1,w2,w46,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 145) (nx := stop_x_5) (decHints stop_P 16 [2158828749166728047,18146365671027994427,347726169957686813]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_3 : List (List Nat) := [[w1,w2,w0,w46,w4,w5,w296],[w222,w1,w2,w46,w4,w5,w13],[w32,w222,w1,w2,w46,w4,w5],[w15,w0,w47,w6,w86,w5],[w77,w15,w0,w6,w4,w5],[w0,w6,w14,w4,w5,w99],[w102,w15,w0,w6,w14,w4,w5],[w15,w0,w6,w14,w4,w314,w5],[w65,w15,w0,w6,w14,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 145) (nx := stop_x_5) (decHints stop_P 71 [5113152241265407087,13970061650493038525,2161372412053097980,17384422237180846028,1449579414330217501,931006033369501919,10439077869996470496,9151574473032928762,15042269363672434683,13833103075276750044,1877421193416015061,14775128944071401951,7132997905047134431,17901535425347985631,121]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_4 : List (List Nat) := [[w15,w0,w6,w14,w4,w5,w13],[w15,w6,w14,w4,w5,w13],[w32,w15,w6,w14,w4,w5],[w15,w0,w47,w6,w14,w4,w5],[w40,w15,w0,w6,w14,w4,w5],[w78,w15,w0,w6,w14,w4,w5],[w15,w0,w6,w14,w4,w5,w149],[w315,w15,w0,w6,w14,w4,w5],[w15,w1,w0,w47,w6,w41,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 145) (nx := stop_x_5) (decHints stop_P 72 [9939699430472218527,13788067087596583327,8285735457880111606,11505004709830254350,17867113014043195899,16105426556829548493,16098695177320919249,1006027710961414353,6846049763244613498,8218499643535662580,9371427565896921132,16088016692497602544,11480253770187273248,11239050488671434742,55792]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_5 : List (List Nat) := [[w1,w177,w0,w6,w4,w5],[w1,w0,w6,w4,w41,w5,w99],[w15,w1,w6,w4,w41,w5,w13],[w32,w15,w1,w6,w4,w41,w5],[w176,w15,w1,w0,w6,w4,w5],[w15,w1,w28,w6,w4,w5],[w15,w1,w0,w6,w4,w5,w217],[w40,w72,w15,w1,w0,w6,w5],[w178,w1,w0,w6,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 145) (nx := stop_x_5) (decHints stop_P 73 [7502417269751549004,14537595385331649809,15614218183206903280,10033380010290555888,5042309609637421791,18075798395802398929,16865411997350617019,14709565172492215007,647712263844524224,2161203216014618767,9358463464293588895,8655354090757345559,2512985515985150687,14]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_6 : List (List Nat) := [[w15,w1,w0,w6,w4,w5,w218],[w2,w0,w6,w4,w86,w5,w181],[w44,w2,w0,w47,w6,w86,w5],[w1,w0,w128,w6,w4,w5,w61],[w26,w1,w0,w128,w6,w4,w5],[w1,w2,w128,w6,w4,w5,w13],[w32,w1,w2,w128,w6,w4,w5],[w77,w2,w0,w6,w4,w5,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 145) (nx := stop_x_5) (decHints stop_P 16 [18383939587038181999,1797375553694908685,14411150333131487724,3263]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_7 : List (List Nat) := [[w26,w77,w1,w0,w6,w4,w5],[w77,w1,w2,w6,w4,w5,w13],[w32,w77,w1,w2,w6,w4,w5],[w22,w2,w0,w3,w4,w5,w300],[w505,w133,w2,w0,w3,w4,w5],[w133,w22,w2,w3,w4,w5,w13],[w32,w133,w22,w2,w3,w4,w5],[w26,w1,w0,w6,w150,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 145) (nx := stop_x_5) (decHints stop_P 26 [1004796259245175519,18415011265983340332,17685528846773746701,17996629344817176523,18010756901010123789,3311890511200908047,264298355]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_8 : List (List Nat) := [[w1,w2,w6,w150,w4,w5,w13],[w32,w1,w2,w6,w150,w4,w5],[w129,w1,w0,w6,w4,w5,w61],[w26,w129,w1,w0,w6,w4,w5],[w129,w1,w2,w6,w4,w5,w13],[w32,w129,w1,w2,w6,w4,w5],[w2,w0,w6,w14,w4,w5,w181],[w26,w44,w0,w6,w14,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 145) (nx := stop_x_5) (decHints stop_P 19 [10435086022402736351,17354934584873115628,10439206694839485229,788435588268822015]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_9 : List (List Nat) := [[w44,w2,w6,w14,w4,w5,w13],[w32,w44,w2,w6,w14,w4,w5],[w2,w0,w6,w14,w4,w55,w13],[w2,w6,w14,w4,w55,w13],[w2,w0,w301,w6,w14,w4,w5],[w1,w0,w6,w14,w4,w5,w302],[w316,w83,w1,w0,w6,w4,w5],[w83,w1,w6,w14,w4,w5,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 145) (nx := stop_x_5) (decHints stop_P 55 [789432715604041951,3428380576227239967,15051004659724258807,9796657947941401786,3665716435175812939,13466290299734123706,13489089663793684371,16129638985395023348,15563933298335805664,16203689084241444287,17632895324391107571,110357]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_10 : List (List Nat) := [[w32,w83,w1,w6,w14,w4,w5],[w83,w1,w0,w6,w317,w4,w5],[w318,w83,w1,w0,w6,w4,w5],[w130,w83,w1,w0,w6,w4,w5],[w1,w0,w6,w303,w14,w4,w5],[w26,w1,w0,w6,w14,w4,w13],[w26,w1,w6,w14,w4,w13],[w1,w2,w0,w6,w506,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 145) (nx := stop_x_5) (decHints stop_P 50 [3423571624268898527,10950186795132645641,17392846845212822285,17599825450122801643,3404026374662668067,13833932021686410743,1084787719915043838,17483500682035982511,14927776891126406685,4391800309903475696]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_11 : List (List Nat) := [[w1,w2,w297,w0,w6,w4,w5],[w1,w2,w0,w6,w84,w4,w5],[w1,w2,w0,w6,w14,w85,w5],[w98,w1,w2,w0,w6,w14,w5],[w78,w1,w2,w6,w14,w4,w13],[w130,w1,w2,w6,w14,w4,w13],[w130,w1,w2,w6,w4,w13],[w1,w2,w6,w84,w4,w5,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 145) (nx := stop_x_5) (decHints stop_P 46 [18320889067839420527,11096528984875934221,5899538550424027359,6849399653387971068,17866025028646531295,16072542168505093901,13398860760441811024,10948411083651197855,18100775911011830143,5289905544972]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_12 : List (List Nat) := [[w304,w1,w2,w6,w4,w5,w13],[w1,w2,w6,w14,w4,w13,w149],[w1,w2,w6,w14,w85,w5,w13],[w98,w1,w2,w6,w14,w5,w13],[w1,w2,w28,w6,w14,w4,w5],[w1,w2,w0,w6,w305,w4,w5],[w1,w2,w0,w6,w298,w4,w5],[w44,w1,w2,w28,w6,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 145) (nx := stop_x_5) (decHints stop_P 31 [17632919586723021535,13399844548352376604,3241167725689436095,17924145428208177631,5899501089654297389,6871647441957355211,1912527301]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_13 : List (List Nat) := [[w223,w1,w2,w0,w47,w6,w5],[w40,w1,w22,w2,w0,w6,w5],[w39,w22,w2,w6,w4,w5],[w307,w22,w2,w0,w6,w4,w5],[w40,w22,w2,w0,w6,w5],[w1,w0,w6,w131,w4,w5,w61],[w26,w1,w0,w6,w131,w4,w5],[w1,w2,w6,w131,w4,w5,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 145) (nx := stop_x_5) (decHints stop_P 49 [10677464867630341888,2253190363825632335,17302749464533474800,17333493082933939969,5031314439841037,17929356784968982284,17429199036208887053,843595844172068381,16090036579329495519,9744466]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_14 : List (List Nat) := [[w32,w1,w2,w6,w131,w4,w5],[w106,w1,w2,w0,w47,w6,w5],[w26,w1,w0,w47,w6,w41,w5],[w102,w1,w2,w0,w47,w41,w5],[w1,w2,w47,w6,w41,w5,w13],[w32,w1,w2,w47,w6,w41,w5],[w127,w1,w2,w0,w6,w5],[w78,w1,w2,w0,w47,w41,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 145) (nx := stop_x_5) (decHints stop_P 22 [4105540641540277871,16117525102030164447,4102850565318049616,742765818799]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_15 : List (List Nat) := [[w1,w2,w0,w507,w6,w4,w5],[w106,w1,w0,w6,w4,w5,w61],[w26,w106,w1,w0,w6,w4,w5],[w106,w1,w2,w6,w4,w5,w13],[w32,w106,w1,w2,w6,w4,w5],[w1,w2,w6,w4,w41,w55,w13],[w1,w2,w0,w6,w4,w175,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 145) (nx := stop_x_5) (decHints stop_P 27 [1007605439565336715,9286347376894982488,16086204887878035191,17633653985285895441,503281944834]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_16 : List (List Nat) := [[w308,w1,w0,w6,w4,w41,w5],[w1,w132,w0,w6,w4,w5,w61],[w26,w1,w132,w0,w6,w4,w5],[w1,w132,w2,w6,w4,w5,w13],[w32,w1,w132,w2,w6,w4,w5],[w42,w1,w2,w28,w6,w4,w5],[w293,w1,w2,w28,w6,w4,w5],[w299,w1,w2,w28,w6,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 145) (nx := stop_x_5) (decHints stop_P 24 [16072661730883461003,14771465153053260753,17320735236526175855,13992114851152634141]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_17 : List (List Nat) := [[w508,w1,w2,w28,w6,w4,w5],[w1,w2,w28,w6,w4,w5,w55],[w216,w1,w2,w28,w6,w4,w5],[w509,w1,w2,w28,w6,w4,w5],[w1,w2,w28,w6,w4,w5,w61],[w1,w28,w6,w4,w5,w61],[w26,w1,w28,w6,w4,w5],[w319,w1,w2,w28,w6,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 145) (nx := stop_x_5) (decHints stop_P 40 [6900972537440326367,15361210645411083250,16094648893168570285,3311060166717079378,16075086432396500742,16117598075167363682,16117733383749686114,1005497942116922464,18838674246]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_18 : List (List Nat) := [[w148,w1,w2,w6,w4,w5],[w1,w2,w28,w180,w6,w4,w5],[w1,w2,w28,w6,w4,w5,w510],[w78,w1,w2,w28,w6,w4,w5],[w511,w1,w2,w28,w6,w4,w5],[w40,w1,w23,w2,w0,w6,w5],[w40,w23,w2,w0,w6,w5],[w26,w40,w72,w1,w0,w6,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 145) (nx := stop_x_5) (decHints stop_P 43 [12817194159302466395,17753997928199237107,1598201040185685549,16123201120706227291,18424752905622836064,12726923991224930589,16069980304798156470,13122923957247146082,3204936912204687]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_19 : List (List Nat) := [[w40,w72,w1,w2,w6,w5,w13],[w32,w40,w72,w1,w2,w6,w5],[w1,w23,w0,w6,w4,w5,w61],[w26,w1,w23,w0,w6,w4,w5],[w1,w23,w2,w6,w4,w5,w13],[w32,w1,w23,w2,w6,w4,w5],[w512,w23,w2,w0,w6,w4,w5],[w513,w23,w2,w0,w6,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 145) (nx := stop_x_5) (decHints stop_P 34 [2159866209542992815,1008189812552949570,1204219269177454726,13509688314780541663,16097824878277556555,3314195087521200576,442614]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_20 : List (List Nat) := [[w514,w23,w2,w0,w6,w4,w5],[w515,w23,w2,w0,w6,w4,w5],[w23,w0,w6,w4,w5,w61],[w26,w23,w0,w6,w4,w5],[w23,w2,w158,w0,w6,w4,w5],[w102,w23,w2,w0,w6,w4,w5],[w23,w2,w516,w0,w6,w4,w5],[w23,w2,w0,w6,w4,w5,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 145) (nx := stop_x_5) (decHints stop_P 35 [7782627933296654016,248506288826265611,7203013970549071678,8277412902756229599,9740713641818664437,11485287933812122079,118221915500016]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_21 : List (List Nat) := [[w23,w2,w6,w4,w5,w13],[w32,w23,w2,w0,w6,w4,w5],[w32,w23,w2,w6,w4,w5],[w309,w23,w2,w0,w6,w4,w5],[w23,w2,w0,w180,w6,w4,w5],[w78,w23,w2,w0,w6,w4,w5],[w2,w0,w73,w151,w4,w5,w55],[w1,w2,w73,w151,w4,w5,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 145) (nx := stop_x_5) (decHints stop_P 47 [3310919752231099979,17758501846201319207,8277518456029634410,12612889801726520059,17338690299026272485,11664172599154499337,9740722560394386677,15505313164109573131,198404292728484575,16074190888883400176,3954]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_22 : List (List Nat) := [[w32,w1,w2,w73,w151,w4,w5],[w517,w1,w2,w0,w73,w4,w5],[w1,w2,w0,w73,w4,w5,w518],[w519,w1,w2,w0,w73,w4,w5],[w224,w1,w2,w73,w4,w5,w13],[w32,w224,w1,w2,w73,w4,w5],[w2,w0,w69,w152,w4,w5,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 145) (nx := stop_x_5) (decHints stop_P 2 [3773858527]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_23 : List (List Nat) := [[w1,w2,w69,w152,w4,w5,w13],[w32,w1,w2,w69,w152,w4,w5],[w310,w1,w2,w0,w69,w4,w5],[w1,w2,w0,w69,w4,w5,w520],[w311,w1,w2,w0,w69,w4,w5],[w225,w1,w2,w69,w4,w5,w13],[w32,w225,w1,w2,w69,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 145) (nx := stop_x_5) (decHints stop_P 7 [3310571099157201631,180953092282572568]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_24 : List (List Nat) := [[w39,w22,w2,w306,w3,w4,w5],[w39,w22,w2,w3,w521,w4,w5],[w39,w22,w2,w522,w3,w4,w5],[w39,w22,w2,w3,w4,w5,w179],[w22,w2,w3,w4,w5,w179],[w126,w22,w2,w3,w4,w5],[w39,w22,w2,w523,w3,w4,w5],[w39,w22,w2,w3,w6,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 145) (nx := stop_x_5) (decHints stop_P 35 [17618890124609274591,17428800944277151505,3310866574562237943,12258218876520083288,12648955424875933983,7506922988592921335,8860743791296348895,16069401399896089055,2434]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_25 : List (List Nat) := [[w39,w17,w22,w2,w3,w4,w5],[w39,w17,w22,w2,w4,w5],[w39,w22,w2,w3,w4,w5,w61],[w39,w319,w22,w2,w3,w4,w5],[w39,w22,w2,w524,w3,w4,w5],[w39,w22,w2,w3,w4,w5,w525],[w526,w39,w22,w2,w3,w4,w5],[w527,w39,w22,w2,w3,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 145) (nx := stop_x_5) (decHints stop_P 24 [17784553280675261938,16118134535977130029,2160498428016524162,3310462145719160681,17883229533400801240,1232809620559]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6 : List (List Nat) := ((((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5))) ++ ((stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)) ++ ((stop_d_6_9 ++ stop_d_6_10) ++ (stop_d_6_11 ++ stop_d_6_12)))) ++ (((stop_d_6_13 ++ (stop_d_6_14 ++ stop_d_6_15)) ++ (stop_d_6_16 ++ (stop_d_6_17 ++ stop_d_6_18))) ++ ((stop_d_6_19 ++ (stop_d_6_20 ++ stop_d_6_21)) ++ ((stop_d_6_22 ++ stop_d_6_23) ++ (stop_d_6_24 ++ stop_d_6_25)))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5))) (LevelN_append (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)) (LevelN_append (LevelN_append stop_l_6_9 stop_l_6_10) (LevelN_append stop_l_6_11 stop_l_6_12)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_13 (LevelN_append stop_l_6_14 stop_l_6_15)) (LevelN_append stop_l_6_16 (LevelN_append stop_l_6_17 stop_l_6_18))) (LevelN_append (LevelN_append stop_l_6_19 (LevelN_append stop_l_6_20 stop_l_6_21)) (LevelN_append (LevelN_append stop_l_6_22 stop_l_6_23) (LevelN_append stop_l_6_24 stop_l_6_25)))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 208 = stop_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_0 : List (List Nat) := [[w44,w2,w16,w0,w6,w4,w5],[w1,w16,w0,w6,w4,w134,w5],[w58,w1,w16,w0,w6,w4,w5],[w1,w2,w145,w16,w0,w6,w4,w5],[w226,w1,w2,w16,w0,w6,w4,w5],[w1,w2,w16,w0,w47,w6,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 208) (nx := stop_x_6) (decHints stop_P 142 [7111531536834367916,1011568964050579952,651055752336884191,432364932763238464,17344201294424452878,16167937994764902594,14049875976809788146,4679487071982785504,4541599708044722187,1265743423812274695,17316607614665961216,1495721744302682066,12614583659114061840,1159218536796646648,2974516891872]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_1 : List (List Nat) := [[w40,w1,w2,w16,w0,w6,w4,w5],[w44,w16,w0,w6,w4,w5],[w1,w145,w16,w0,w6,w4,w5],[w226,w1,w16,w0,w6,w4,w5],[w1,w16,w0,w47,w6,w4,w5],[w1,w16,w0,w6,w4,w41,w5],[w40,w1,w16,w0,w6,w4,w5],[w72,w1,w16,w0,w6,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 208) (nx := stop_x_6) (decHints stop_P 299 [12546844886237515777,11320307843973646399,4508631801926739486,49645195188883613,10730336327759335435,651051891717770909,17419938690361061865,17694373937653342040,18070400003250941784,18226082470408269706,9437345372387604736,10011763032726655216,17658526237869211871,17298273033270000266,10346245086852994829,17622316275064630516,3442716520251473736,16519010950025548537,5833862901625767664,17730496909529853947,17295465034539915021,17730479294190587744,6987617383285252109,657249633959974415,17383625184254494222,8498820434462105844,166393448386659824,233915669150565647,10304514081689563318,13788799357834878885,8038940731765750443,3171645504473570498,1066227336833977388,12731681708564347839,16072793324482093056,16144825086746757760,18301799884192233200,17356909307897041120,80]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_2 : List (List Nat) := [[w1,w2,w16,w0,w3,w4,w5,w313],[w2,w113,w3,w4,w86,w5],[w1,w2,w0,w219,w46,w4,w5],[w1,w2,w0,w46,w4,w220,w5],[w221,w1,w2,w0,w46,w4,w5],[w222,w1,w2,w0,w46,w4,w5],[w15,w0,w6,w4,w86,w5],[w15,w0,w6,w14,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 208) (nx := stop_x_6) (decHints stop_P 268 [14641857669046203711,14038518024141495388,16121968269336830683,16077337330341260177,2157701268277951377,2171265895225352889,2444841624458632749,4588071537332104222,5716463033162503161,2016438641421658611,1005522029384553807,4545276138330669816,17602023784967324890,14139601598812382292,2158580660969325098,5628927168482864974,6267836745225555277,5330924626179842527,1019015622443725759,5268951601988046324,13785431478999936833,7635183879392116036,1070656988894261476,13613107399501143996,4506747241058069262,1070603112819764955,17501215411042545643,16768820120454597607,9364724298006102517,10136666832236503583,14781366134300356395,2291525126644691487,9363177174239670280,18410576723721714335,9947871917538549627,702294155827648246,49764999017578507,883353821133]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_3 : List (List Nat) := [[w15,w1,w0,w47,w6,w4,w5],[w15,w1,w0,w6,w4,w41,w5],[w40,w15,w1,w0,w6,w4,w5],[w72,w15,w1,w0,w6,w4,w5],[w44,w2,w0,w6,w4,w86,w5],[w133,w1,w2,w0,w6,w4,w5],[w320,w1,w2,w6,w4,w5],[w1,w2,w0,w47,w6,w86,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 208) (nx := stop_x_6) (decHints stop_P 328 [6853271780871501407,13141391622449130262,17004296151661551102,13816966072406881803,4746546325007075070,16108092731562048437,17203363047362393409,11960048640319680512,747511973706653452,819761510139084992,16089987060616781755,12740329989513018402,16072374056467001598,892139303429783074,11244568417139428140,13743785094480339679,644070682414674123,9509852264231616395,10306760698918576351,3182932283064342000,16999708640979566735,12731885838891667935,13526296983764362958,17524314891298247166,16100640049099475878,47000201504618193,10370641437421169899,2368662351328313009,10439174275899006462,16090377081552857991,10672950586855437362,4746630193135305183,12990271109319560697,1155658945332973046,17378058541312962784,1081023300832879373,13898380027004763140,15478887793320488715,10445458386372493558,1111665152395644763,1111701367529917880,3678862754828812536,18159063794469433903,6844347692834889534,3521681853769518843,18014319824447147511,15284651169730277599,4746513120916705503,2160240391819107837,7819850802091057108,68]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_4 : List (List Nat) := [[w1,w2,w0,w128,w6,w4,w5],[w77,w1,w2,w0,w6,w4,w5],[w133,w22,w2,w0,w3,w4,w5],[w1,w2,w146,w0,w6,w4,w5],[w1,w2,w0,w6,w150,w4,w5],[w129,w1,w2,w0,w6,w4,w5],[w40,w76,w1,w2,w0,w6,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 208) (nx := stop_x_6) (decHints stop_P 230 [18128101987511696379,1006467514287436283,11941984003167543163,13492620703483223899,14900524065170853371,12629303145502829470,16077369383001124937,5675867334532529328,16088762560245317641,3313297884287781426,1017931224954625987,3488305221735551472,13780487304372235760,1062597657892949517,3521548887708932655,16360997604965777422,10381345857297728176,1012800701395383024,4679508610154361867,14941611646190575424,3246515770609642737,17648561620932284639,11613423432023957402,14144977368804645723,2174287331091877369,4392928144572412616,18066337031250638031,3521677748280714913,17492759681888739208,1032764639749831949,213215]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_5 : List (List Nat) := [[w44,w2,w0,w6,w14,w4,w5],[w2,w0,w6,w14,w4,w5,w55],[w83,w1,w0,w6,w14,w4,w5],[w1,w0,w6,w14,w4,w5,w61],[w26,w1,w0,w6,w14,w4,w5],[w102,w1,w2,w0,w6,w14,w4,w5],[w316,w1,w2,w0,w6,w14,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 208) (nx := stop_x_6) (decHints stop_P 182 [16081021405160456364,17332681457579112770,15561820058793717544,13317389338838695295,2445654910832931763,15050813606649378767,13699370489603088232,16110423751408738783,14465670721077031392,373221199064600072,17620911820323167728,9515540321938409997,12462660488695238468,6626128708295215860,17294864564643295456,12816963837847711835,16069302925624849336,1012962127047036129,16071623993866117343,3452042093317262048,16106312568115043830,70922154471586784,16203715012177551165,4558753601219668222,4309086916476617714,16085201952160407355,4292952852958936801,13450837701679774011,4496624]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_6 : List (List Nat) := [[w1,w2,w0,w6,w14,w4,w314,w5],[w65,w1,w2,w0,w6,w14,w4,w5],[w1,w2,w0,w6,w14,w4,w5,w13],[w1,w2,w6,w14,w4,w5,w13],[w32,w1,w2,w6,w14,w4,w5],[w1,w2,w0,w47,w6,w14,w4,w5],[w40,w1,w2,w0,w6,w14,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 208) (nx := stop_x_6) (decHints stop_P 130 [9537298355687455391,6605285085532053316,13440199217666391935,5499704302146378661,2161255992492160091,17811727858803990520,4335545732579671419,12950328584976593583,17550333194279021555,14768349016563076877,12679090850648879327,4281515741359775222,1598201381684984729,17537825482398379513,7362810770821432877,2247852781592507167,6903752097003408883,8002410522543463924,17532758794851251147,12950856346306050573,16094209153777798643,4293515799171035377,17600856728144378171,17356686045619385901,1103]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_7 : List (List Nat) := [[w78,w1,w2,w0,w6,w14,w4,w5],[w1,w2,w0,w6,w317,w14,w4,w5],[w318,w1,w2,w0,w6,w14,w4,w5],[w1,w2,w0,w6,w4,w5,w528],[w130,w1,w2,w0,w6,w14,w4,w5],[w130,w1,w2,w0,w6,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 208) (nx := stop_x_6) (decHints stop_P 103 [13818483951205740726,14919287768246849017,5401699108190982906,4252528346693414980,6576561348031930176,1005463929875613764,12898836045581191982,16087990563256463536,1005712150152213584,1864735440315169621,1005500432415831482,17438464717566162981,9194085155258484765,3311199883895782153,259739291958038]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_8 : List (List Nat) := [[w1,w2,w0,w6,w14,w4,w5,w149],[w315,w1,w2,w0,w6,w14,w4,w5],[w44,w1,w2,w0,w6,w4,w529,w5],[w44,w1,w530,w2,w0,w6,w4,w5],[w44,w1,w2,w0,w6,w4,w5,w181],[w44,w1,w2,w0,w6,w4,w134,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 208) (nx := stop_x_6) (decHints stop_P 54 [3311380337553964447,13805272234958697606,16071392133200748026,7713339111124283536,17334600861050146292,16071952359195887885,16114150573400437040,135003509330147329,12730552033878871961,919234]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_9 : List (List Nat) := [[w58,w44,w1,w2,w0,w6,w4,w5],[w44,w1,w2,w0,w47,w6,w4,w5],[w44,w1,w2,w0,w6,w4,w41,w5],[w40,w44,w1,w2,w0,w6,w4,w5],[w72,w44,w1,w2,w0,w6,w4,w5],[w223,w1,w2,w0,w6,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 208) (nx := stop_x_6) (decHints stop_P 92 [13474794324479319851,1007468967297105757,2304143211531643725,2160390419664366601,15921926262825738176,2263907603167681596,11741412479352135866,14619526820917063697,62787735102813258,49718788261121942,16356563273626159663,16685814543023558879,11799934001904]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_10 : List (List Nat) := [[w1,w2,w0,w47,w6,w134,w5],[w1,w22,w2,w0,w6,w4,w5],[w22,w2,w0,w6,w4,w5],[w40,w58,w1,w2,w0,w6,w5],[w1,w2,w0,w6,w131,w4,w5],[w1,w2,w0,w47,w6,w41,w5],[w1,w2,w0,w21,w6,w4,w41,w5],[w106,w1,w2,w0,w6,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 208) (nx := stop_x_6) (decHints stop_P 273 [9587583846987097584,17393428693292948977,18155721470187037,4679252124901634052,17343366627988323516,3397387183781952,17992084722707141647,18280581773870889616,5507050761740185613,1136646501734186376,3310684193880542212,17906505694259944406,14916092431792855104,1043999278797718726,9289157831509936560,15023172526042642440,12326370948567183847,3313632135764332767,17357018031779406070,18146425621119456797,13816956454874242830,18113472253381874672,1670255412982645173,3976100621225534906,18282414687541244127,5665257765666582541,17303144177210782431,17830559508958828333,16072860739266185005,12991603852553615986,1684065541869925445,17422649341069604282,13747624950691203341,7729480912824049552,16124907564330711583,3314494156749798770,43847]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_11 : List (List Nat) := [[w1,w2,w0,w6,w4,w41,w5,w55],[w1,w0,w6,w4,w41,w5,w61],[w1,w132,w2,w0,w6,w4,w5],[w1,w2,w28,w6,w4,w5],[w1,w2,w0,w6,w4,w5,w217],[w40,w72,w1,w2,w0,w6,w5],[w1,w23,w2,w0,w6,w4,w5],[w23,w2,w0,w6,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 208) (nx := stop_x_6) (decHints stop_P 332 [17312151388177690943,4662378099823009701,2895234873728959935,17748557617187995871,27336014617112676,2157471422485561497,10456778347167932529,13533843607192843248,5278423650972352,4558888629608078241,13887162343464373753,3311134048658415518,2282595132748521288,17450879934651148286,17907120882069125391,7758537747276461613,16120685420133460843,17705260987779513474,12514357036299775376,10583368930779103967,6601152223518469616,17706199906685770652,7758395015498895248,17623393728531705871,13454146230126860589,16077530492182265030,14761898858935877137,11596147596493652444,17649921390541654748,17610778772313997853,15862273759044924941,3311351528175629483,3611306420358799225,16111959651785437252,12712654890580441746,13168726249238916096,13170896436259473088,1639457530387150528,16085807401476512673,835768956357555344,10583398848561203692,10583335510328552957,11736111677807724231,811892627773190320,11736111429738589320,5497769674347376819,7202560782838466568,3311349291364491999,17988185646240491642,16125751974546090541,3311422456556195234,33556481832170]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_12 : List (List Nat) := [[w1,w2,w0,w6,w4,w5,w218],[w1,w2,w0,w73,w151,w4,w5],[w224,w1,w2,w0,w73,w4,w5],[w1,w2,w0,w69,w152,w4,w5],[w225,w1,w2,w0,w69,w4,w5],[w39,w22,w2,w3,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 208) (nx := stop_x_6) (decHints stop_P 214 [8222993159314632701,76520580404683231,12749725529777502991,1129013379635810301,15282136252796499019,16111080080630853887,7133208423877701665,17344170642115546687,2296569664822965475,3310623872144766020,4697036853524775979,2239931483550888671,4558189013337120244,3310479109361230846,4561652823236992843,10662623841104289614,7131255925435183839,17920631364622632783,2305576864078754932,3312875672226886725,5624790717321659563,2238801185598059231,5715615217084014069,3314102994447725815,5712622480090390475,3314283049658302279,2237213628529488635,17374636871063127281,139751260518558765,1293873257005314335,2160006450556289759,3312330315144553049,17997192854085324758,16088248815734259457,9151872732181625538,14042166660838655984,9151877130239094269,8323568]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5))) ++ ((stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8)) ++ ((stop_d_7_9 ++ stop_d_7_10) ++ (stop_d_7_11 ++ stop_d_7_12))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 stop_l_7_5))) (LevelN_append (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8)) (LevelN_append (LevelN_append stop_l_7_9 stop_l_7_10) (LevelN_append stop_l_7_11 stop_l_7_12))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 91 = stop_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_0 : List (List Nat) := [[w1,w2,w16,w0,w6,w4,w5],[w1,w16,w0,w6,w4,w5],[w1,w2,w16,w0,w3,w4,w134,w5],[w58,w1,w2,w16,w0,w3,w4,w5],[w1,w2,w145,w16,w0,w3,w4,w5],[w226,w1,w2,w16,w0,w3,w4,w5],[w1,w2,w113,w3,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 91) (nx := stop_x_7) (decHints stop_P 435 [17726280415131558369,16240289350004369009,16280760644651770272,12181700159259996385,16071306561355573770,1655829877874166128,47570266432831659,1103101804069504234,16865445677005569033,8976208445609395809,13314483467029752094,2196789813754668530,18050202941343432361,8970213317760216870,17438626534387679513,207695479013736215,374711399408742145,17524198246806942549,9188733060384288946,1724914877042033905,2699680409646407792,16180599271244247605,16213259989186183441,211687874494408688,670762836935377121,2878032104435036990,8223997190025979888,17804727353820979569,17883554393182433880,2159710400136806530,9437344734228111115,10600903090492207648,9435693289640227343,17524255046129320690,16110253219721900758,12186161660524852496,10163249903705230642,3815128473193648880,16296308177412284895,2634503656025812209,661909239661523311,17479299602438080240,4543610111018267282,1007172301226106661,11885743725364765025,17546550994462580210,2169375676897048605,16883744017905466337,15237197266389]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_1 : List (List Nat) := [[w1,w2,w0,w46,w4,w5],[w15,w2,w0,w3,w4,w86,w5],[w15,w1,w0,w6,w4,w5],[w1,w2,w0,w6,w4,w86,w5],[w133,w1,w2,w0,w3,w4,w5],[w320,w1,w2,w3,w4,w5],[w1,w2,w146,w0,w3,w4,w5],[w76,w1,w2,w0,w6,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 91) (nx := stop_x_7) (decHints stop_P 571 [3395479658066924001,1347668291849365030,1030688239899251377,6826676332164149695,2562023305859965159,2557800716582462254,14122105628262292494,16123998118693043071,14115100497120317073,6799552769800789291,3246633776797041634,3297746407929338943,4034610535037328447,16095330779091817343,6898122735444958864,17435234536550815229,5184909306229391206,6898342531438721931,13495033396054064061,17635880587645812063,9190592605740567385,15832399838144317428,9504400555588132461,15976715305528033734,9652112162968942294,2002613858808350392,15819771930224390059,15811535131647007597,13174958395887560410,15482737868423292922,11505442190402297734,10063850522172634809,13160377888664517647,17009982236798206200,1094994601853360305,1984107971383617780,913952206395732400,12697183870704618671,14697208620544678652,16644110291149845519,8006928219108444402,616727544429653807,17794819212444200718,2184499774500166384,17910788220321857135,2187815988005823880,17357348304542826011,5918559092229599872,3396543172781997086,16139808497330022386,2518046537257185361,11741482511643043102,162958905933497639,3341440434595621618,17866026299882139875,1035562241547480832,8863563656051799087,8298742883388687024,16571380812224623331,16358251711070669151,3522993473201324785,15591993983137148958,2063142372593598854,7547767476685015598,17432061499678133750,16610654342646491442,16267898720461206256,17431312041068426737,2269282267373969202,17523375785468027339,2283873870097883057,13051]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_2 : List (List Nat) := [[w1,w2,w0,w6,w14,w4,w5],[w44,w1,w2,w0,w6,w4,w5],[w1,w2,w0,w6,w4,w134,w5],[w58,w1,w2,w0,w6,w4,w5],[w1,w2,w0,w47,w6,w4,w5],[w1,w2,w0,w6,w4,w41,w5],[w40,w1,w2,w0,w6,w4,w5],[w72,w1,w2,w0,w6,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 91) (nx := stop_x_7) (decHints stop_P 810 [2258258479842639974,7304669549544207971,7393773947032264508,632966862988320571,2448111979189596383,11466721824569565680,11754291870715551502,2274593939021664500,2292945682518126067,16082916269566864883,4724110467637948466,3311327898488229055,10644339906168178755,9452482990788783604,17742954574663072660,13771745916587314261,4369548693129054914,3312410621520538158,11064274320771230643,17358730101855695583,16415374290869837681,1037691785773518433,1057253258156810489,17564566188543164895,11598989818257799643,2085395239751585340,11101268600383578361,3455101143177109265,3450652248482235135,6965668545684502202,3437648735313776555,9503037161087365403,54870997675874321,18388130204850781999,18388182959387511490,3455101145976876994,17305926729336082319,13038117687363023091,12896989596632419856,9827012779762031407,7387046333173855439,17316059431648756097,12705482429262662259,14191059013790076434,17815974113572920623,15848171553132924676,5747997404952495119,16249235549840331516,17316059590225413362,5725183775356243827,612576432069002480,15199865280985586936,4545257636962303055,1139687458911682483,9726530745399229373,11497603743090278328,1135465792775163832,6707508825098877878,4393294822008231979,13502057679297769704,15059209959282561274,13623313904070102971,1133713023848665339,6986542658592755965,16728894139250164217,6986789197744922866,12101350276942920735,11669583055361648112,7755760130752380767,18065709093978343967,6873893944421666742,17332419352569995023,454673324122767525,17604393978924628175,6851381716976623380,6851366257494914223,1509075268080178431,9596968816680118520,5740714496708527695,17624361486925157366,17594994979545288403,2101805613543369579,16109651547005917227,12250065589728505938,13388098859305865096,17650391771334352122,70303596032475759,13893372629924560911,14829449153797076658,16274249899153411277,15910193804312537984,11241259273207729182,14825867136009355279,10343280397748470009,15914820363471342723,7819565015644005580,1119794593449641576,1119167564034930761,7827215536016558413,8139587192544573168,2086370348143931503,18280386933593393260,9961861151961581327,5120312310913552512,501886406064277236,17325190515108804367,1103338172928264198,278936568200523]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_3 : List (List Nat) := [[w1,w2,w531,w0,w3,w4,w5],[w1,w2,w0,w73,w4,w5],[w223,w1,w2,w0,w3,w4,w5],[w1,w532,w2,w0,w3,w4,w5],[w1,w2,w533,w3,w4,w5],[w1,w2,w0,w69,w4,w5],[w1,w22,w2,w0,w3,w4,w5],[w22,w2,w0,w3,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 91) (nx := stop_x_7) (decHints stop_P 465 [3666600738140599265,1661286023380984382,2860381775513655054,6849450233242432027,3220693254431517483,2175773119223521038,1036387986073318943,2242249331647574499,5971742301580685796,1237150769156660791,2175770917296268075,16361087000419365919,3634983594106950385,8872568570596454962,1546189386990690994,14631677728121845013,5976548157001953762,3429765512625775166,5831896728400294142,17325874463131537182,16544252711529230200,18315866034861499121,2184790142464135064,8205310185613174497,1956728488542155042,3197289802642432434,6849461228220544299,16509864112975629097,17086418521021207025,12817559351679983184,16389125840294564321,8205450888082481585,2166764816731886003,8428577822317077791,3115947706340498639,17430371270173731601,2184497744355598161,2778475654949236239,1220724654602620686,2730063509166801122,2677124047234278159,1955155045631797029,3108821720411648539,6849461227156107491,5520024395807705897,16361329166605668172,11177425268276001201,16361842495567491343,3215331055094588609,14025667127879471003,2526276463816231972,16090319797575815067,12818105586770298690,1124525728023122169,13971029096568402161,1978852]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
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
theorem stop_n_8 : 31 = stop_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_9_0 : List (List Nat) := [[w1,w2,w16,w0,w3,w4,w5],[w15,w1,w2,w0,w3,w4,w5],[w1,w2,w0,w3,w4,w86,w5],[w76,w1,w2,w0,w3,w4,w5],[w1,w2,w0,w6,w4,w5],[w1,w534,w2,w0,w3,w4,w5],[w1,w2,w0,w3,w4,w134,w5],[w535,w1,w2,w0,w3,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 31) (nx := stop_x_8) (decHints stop_P 652 [4499676288318378983,2273317225128335569,17366989583007255582,13317621816829735200,3107739663537568545,12830529187937923439,1116485661204025132,1665805152717695186,1954367740978074087,6913571965579787025,3522185655199931920,16702459165882129585,16655985874910504720,17710934558626500116,10330317418899922088,12174863881267115466,18072698657315670671,18316667153729694961,17830418527961473821,9520037262624745303,9652838527065768167,4589033878516400047,4033676402372989781,17709138365166141919,13077137568435231831,6640264198388783959,6338112085924115839,18083407219293238611,3524061178109818975,13079612138275427637,12903062757525648252,861079471948766007,5899500776617849059,17421303507348819507,3814759397671538616,18329402203140649151,10312370079984989469,16120900681224221131,6853981171373687633,2238820130314193911,15347510663678714359,5720485640745951082,2111932925131159491,5698301557520523962,18074346618868589822,5752498416707238612,8050170726746771374,8970296338721556981,8303498015329812047,2290358103271661875,2160991007119893974,3545412755980935142,15218423431938814843,14636191582070721525,1404591679849504243,17735114817017877219,16581687095801799624,2187938239431112223,9579500683140207075,18392579898874525311,6273047346397388787,1665752908573439391,18392446131163304319,16361913068932952373,9188734667798470418,13077137568452019446,2159053280338344785,6004765599001497367,4580722943447852331,13065878264050848255,17397910386172169820,1950475426093654377,1346993532058671215,5841928143721984465,16270113564073598129,16275199645214298609,17686162570759853361,1239472940141991709,18239535597534188307,8205515627754247128,2104680592297677301,5460766]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_9_1 : List (List Nat) := [[w58,w1,w2,w0,w3,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 31) (nx := stop_x_8) (decHints stop_P 91 [3995224594895025011,3114152156810687315,17567167974553637619,7561613166814390045,11815562474055242993,17473718314740151599,8642733099326596893,18032153901380244721,9157632095216132946,2177349222641145074,9193243708310944079,11814401578660755447,1979695]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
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
theorem stop_n_9 : 9 = stop_d_9.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_10 : List (List Nat) := [[w1,w2,w0,w3,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 9) (nx := stop_x_9) (decHints stop_P 36 [2173864762557297143,2196383100566962935,5698162809983937323,13251756058723943935,541740913190844]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 14636621667810216
def wit : Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [6,0]⟩, ⟨.or, [7,5]⟩, ⟨.or, [0,4]⟩, ⟨.or, [1,3]⟩, ⟨.and, [10,8]⟩, ⟨.or, [2,5]⟩, ⟨.and, [10,4]⟩, ⟨.and, [13,12]⟩, ⟨.and, [9,12]⟩, ⟨.or, [11,15]⟩, ⟨.not, [14]⟩, ⟨.and, [16,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 8) (p1 := 10) (p2 := 11) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127723__k13

theorem PEqualNP.Outside.V_meta_127723__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14636621667810216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14636621667810216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127723__k13.upper, PEqualNP.Outside.V_meta_127723__k13.lower⟩
