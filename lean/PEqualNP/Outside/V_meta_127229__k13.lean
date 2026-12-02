import PEqualNP.Defs
/- SPDX-License-Identifier: Apache-2.0
   Checker and bridge adapted from open-goat/pequalnp-proofs pull request #141322
   (V_meta_126997__k12.lean) by MiguelTorresPerez. Namespace and row payload changed. -/
namespace PEqualNP.Outside.V_meta_127229__k13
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
def w2 : Nat := 12297829382473034410
def w3 : Nat := 17361641481138401520
def w4 : Nat := 18446462603027742720
def w5 : Nat := 12297641735351828480
def w6 : Nat := 14699973487531969536
def w7 : Nat := 12249977906276641280
def w8 : Nat := 17361376567555522560
def w9 : Nat := 9838263505978427528
def w10 : Nat := 18374686483949813760
def w11 : Nat := 1085086035472220160
def w12 : Nat := 2459565876494606882
def w13 : Nat := 2497847057451721386
def w14 : Nat := 47851476196393130
def w15 : Nat := 4957412933946328268
def w16 : Nat := 6125175870115086080
def w17 : Nat := 14757170082422194176
def w18 : Nat := 9799982325021313024
def w19 : Nat := 9838113388281462784
def w20 : Nat := 12249790989299875840
def w21 : Nat := 57421771435671756
def w22 : Nat := 71776119077928960
def w23 : Nat := 17149969068787297792
def w24 : Nat := 18422817605466914560
def w25 : Nat := 6196671613727866880
def w26 : Nat := 67555025218437360
def w27 : Nat := 13889313184910721216
def w28 : Nat := 3674993371882992384
def w29 : Nat := 47850746051952640
def w30 : Nat := 3746713415867891712
def w31 : Nat := 6124988953138320640
def w32 : Nat := 12259548201515919906
def w33 : Nat := 17207390840222969548
def w34 : Nat := 8646629811587842048
def w35 : Nat := 15924971278159633664
def w36 : Nat := 17197820544983690922
def w37 : Nat := 17216961135462248174
def w38 : Nat := 4919281870686178508
def w39 : Nat := 14719114078010526788
def w40 : Nat := 14700029562624999168
def w41 : Nat := 17294086455919964160
def w42 : Nat := 4919131752989213764
def w43 : Nat := 723401728380766730
def w44 : Nat := 13474975696904305408
def w45 : Nat := 868082074056920076
def w46 : Nat := 17940362863843014904
def w47 : Nat := 14738254084373531648
def w48 : Nat := 18442521884633399280
def w49 : Nat := 4957562467527740620
def w50 : Nat := 8575134067975061248
def w51 : Nat := 12249978636421081770
def w52 : Nat := 17197558131071778816
def w53 : Nat := 2497808943911927808
def w54 : Nat := 2459528347070365696
def w55 : Nat := 11574427654092267680
def w56 : Nat := 9800020438561106602
def w57 : Nat := 3689292520605548544
def w58 : Nat := 1080880403494997760
def w59 : Nat := 17940089119807373312
def w60 : Nat := 7378847747180785390
def w61 : Nat := 17149707385019826176
def w62 : Nat := 15925008661554986752
def w63 : Nat := 280375465148160
def w64 : Nat := 13527405908887011328
def w65 : Nat := 6148820867675914240
def w66 : Nat := 4899991162510656512
def w67 : Nat := 9799832791439900672
def w68 : Nat := 9800019708416666112
def w69 : Nat := 14699749187159851008
def w70 : Nat := 768438411859724970
def w71 : Nat := 922126094231669964
def w72 : Nat := 8102099357864587376
def w73 : Nat := 18422537230001766400
def w74 : Nat := 17940354033390252272
def w75 : Nat := 13474826163322893056
def w76 : Nat := 2449995581255328256
def w77 : Nat := 3038287259199220266
def w78 : Nat := 17938111029669066992
def w79 : Nat := 12295014589755599520
def w80 : Nat := 14754017507706719424
def w81 : Nat := 4957412349830775876
def w82 : Nat := 18389322083230547712
def w83 : Nat := 18432388630850633676
def w84 : Nat := 12321567108377804800
def w85 : Nat := 17216698429492559872
def w86 : Nat := 1083959036053487360
def w87 : Nat := 13489125312045449216
def w88 : Nat := 14771525306237779968
def w89 : Nat := 17216923606038006988
def w90 : Nat := 9857404096456984780
def w91 : Nat := 18446742978492890880
def w92 : Nat := 17207128280282169344
def w93 : Nat := 9857254562875572428
def w94 : Nat := 9847833801217706154
def w95 : Nat := 3675217672255110912
def w96 : Nat := 14738254668489084040
def w97 : Nat := 14699974363705298124
def w98 : Nat := 18422818335611355050
def w99 : Nat := 5497853135693827148
def w100 : Nat := 8574984534393648896
def w101 : Nat := 17937986853574576128
def w102 : Nat := 14719114662126079180
def w103 : Nat := 17197782431443897344
def w104 : Nat := 1296755218007916544
def w105 : Nat := 18389041707765399552
def w106 : Nat := 3732415143318664140
def w107 : Nat := 2497809674056368298
def w108 : Nat := 12250071364765024000
def w109 : Nat := 38281180957114504
def w110 : Nat := 12297828652328593920
def w111 : Nat := 1013009672410427118
def w112 : Nat := 8102240645108789488
def w113 : Nat := 17159539364026576418
def w114 : Nat := 4900196771185098496
def w115 : Nat := 7407408515201656524
def w116 : Nat := 13489312229022214656
def w117 : Nat := 15986934255957377024
def w118 : Nat := 13474770088229863424
def w119 : Nat := 2497996591033133738
def w120 : Nat := 6172840429334713770
def w121 : Nat := 9800057967985347788
def w122 : Nat := 4957337290982293504
def w123 : Nat := 2497846473336168994
def w124 : Nat := 18085043209519168250
def w125 : Nat := 17365019232399323388
def w126 : Nat := 10344486871501832192
def w127 : Nat := 17149931685391944704
def w128 : Nat := 18398611856975790080
def w129 : Nat := 12259361138510266368
def w130 : Nat := 12288259087233755784
def w131 : Nat := 4539697694678990592
def w132 : Nat := 13892690936171643084
def w133 : Nat := 864704322795998208
def w134 : Nat := 1148435428713435120
def w135 : Nat := 17307597460963651632
def w136 : Nat := 17937837319993163776
def w137 : Nat := 17169110243381407436
def w138 : Nat := 17207315197258934784
def w139 : Nat := 17364755143450165452
def w140 : Nat := 7378810217756544204
def w141 : Nat := 12259548055487031808
def w142 : Nat := 18413247456256524032
def w143 : Nat := 10308607608055891968
def w144 : Nat := 8138128704647753968
def w145 : Nat := 17149970090989514478
def w146 : Nat := 4971692514797879296
def w147 : Nat := 9847683537491853312
def w148 : Nat := 15996504405167767552
def w149 : Nat := 3674937296789962752
def w150 : Nat := 14771750482783227084
def w151 : Nat := 9799982909136865416
def w152 : Nat := 66992066674950382
def w153 : Nat := 2459715994191571626
def w154 : Nat := 9259542123273814144
def w155 : Nat := 11529390970613309440
def w156 : Nat := 6845575888801652480
def w157 : Nat := 5832250510525092080
def w158 : Nat := 13835269164735971328
def w159 : Nat := 14178673876263027908
def w160 : Nat := 720586935663331840
def w161 : Nat := 18226345803934399728
def w162 : Nat := 11577242446809702570
def w163 : Nat := 18062524867779689130
def w164 : Nat := 18216212550151634124
def w165 : Nat := 3688504376926679856
def w166 : Nat := 6147507294877799760
def w167 : Nat := 18408182006186180608
def w168 : Nat := 4967170146162372334
def w169 : Nat := 17169110389410295534
def w170 : Nat := 6173026616167038720
def w171 : Nat := 1081144286285725440
def w172 : Nat := 17938113228692323056
def w173 : Nat := 8608349214746279936
def w174 : Nat := 1139130107186577612
def w175 : Nat := 2521734316937904128
def w176 : Nat := 4971767573646361668
def w177 : Nat := 9847871184613059242
def w178 : Nat := 13522676909374845696
def w179 : Nat := 9847684267636293802
def w180 : Nat := 3727573117447110656
def w181 : Nat := 15924728286089838592
def w182 : Nat := 57646071807790284
def w183 : Nat := 13546546207307792384
def w184 : Nat := 9838301035402668714
def w185 : Nat := 48038393173158570
def w186 : Nat := 14738029784001413120
def w187 : Nat := 3684563667122271010
def w188 : Nat := 18432107379212156928
def w189 : Nat := 3526372316402430192
def w190 : Nat := 1011636502646099466
def w191 : Nat := 14468034567615334600
def w192 : Nat := 578721382704613384
def w193 : Nat := 17654379923751630080
def w194 : Nat := 18082228416801733360
def w195 : Nat := 11719107999768421026
def w196 : Nat := 17510262536618963712
def w197 : Nat := 5495601301519879236
def w198 : Nat := 3036035425025272354
def w199 : Nat := 17364456273855836410
def w200 : Nat := 18413248040372076424
def w201 : Nat := 14766965554206919918
def w202 : Nat := 12316969972951591662
def w203 : Nat := 434297120158576366
def w204 : Nat := 17941215895887806668
def w205 : Nat := 8622984814027013888
def w206 : Nat := 18446612136609155072
def w207 : Nat := 10308458074474479616
def w208 : Nat := 13513106760164455168
def w209 : Nat := 17197819814839250432
def w210 : Nat := 15963251875001195776
def w211 : Nat := 6172839699190273280
def w212 : Nat := 1011621066533634048
def w213 : Nat := 8584704217185451776
def w214 : Nat := 15963289258396548864
def w215 : Nat := 723578337436019370
def w216 : Nat := 2459566460610159274
def w217 : Nat := 7397838219962377898
def w218 : Nat := 17938113271641996026
def w219 : Nat := 9871608910517829632
def w220 : Nat := 9800113166905048832
def w221 : Nat := 10344636989198796936
def w222 : Nat := 66991044472733696
def w223 : Nat := 52635820657147904
def w224 : Nat := 15948653659115814912
def w225 : Nat := 2450145114836740608
def w226 : Nat := 8632406305829320652
def w227 : Nat := 17207353456827616460
def w228 : Nat := 2449958197859975168
def w229 : Nat := 18229723555195321596
def w230 : Nat := 15996729581713214668
def w231 : Nat := 1239334322745573376
def w232 : Nat := 15948877959487933440
def w233 : Nat := 15982430432990658508
def w234 : Nat := 2488276762212442760
def w235 : Nat := 13546733854428998314
def w236 : Nat := 1248904471955963904
def w237 : Nat := 9809552620260591650
def w238 : Nat := 3472328296227680304
def w239 : Nat := 14718964544429114436
def w240 : Nat := 9847833655188818056
def w241 : Nat := 17207390986251857646
def w242 : Nat := 2449995727284216354
def w243 : Nat := 18384537154654240546
def w244 : Nat := 2521771846362145314
def w245 : Nat := 18394107449893519172
def w246 : Nat := 6182410724573992396
def w247 : Nat := 9857253686702243840
def w248 : Nat := 12288071586141437952
def w249 : Nat := 9800057091812019200
def w250 : Nat := 9838338564826909900
def w251 : Nat := 18398892232440938240
def w252 : Nat := 4957338167155622092
def w253 : Nat := 57420895262343168
def w254 : Nat := 12898506148373639936
def w255 : Nat := 913681716079365294
def w256 : Nat := 15010726603536781392
def w257 : Nat := 17941488780929988860
def w258 : Nat := 17651002172490708212
def w259 : Nat := 18014673391583296000
def w260 : Nat := 17721934948970067440
def w261 : Nat := 765623619142290080
def w262 : Nat := 918748342970748096
def w263 : Nat := 17870556004450629632
def w264 : Nat := 69806859392385272
def w265 : Nat := 17866052336102733808
def w266 : Nat := 9291067801709084912
def w267 : Nat := 5533882482476993740
def w268 : Nat := 14721365912184474700
def w269 : Nat := 14755143424793693380
def w270 : Nat := 633891319966337228
def w271 : Nat := 14465782733441386688
def w272 : Nat := 3074316605982386858
def w273 : Nat := 12261800035689867818
def w274 : Nat := 12295577548299086498
def w275 : Nat := 624321024727058602
def w276 : Nat := 12150897202622933152
def w277 : Nat := 17072280789786094828
def w278 : Nat := 18420003542893920160
def w279 : Nat := 45036683478958240
def w280 : Nat := 18377781652132396810
def w281 : Nat := 2814792717434890
def w282 : Nat := 17316604797659443280
def w283 : Nat := 16927600444109941482
def w284 : Nat := 18429010879589711808
def w285 : Nat := 54044020174749888
def w286 : Nat := 18378344610675883788
def w287 : Nat := 3377751260921868
def w288 : Nat := 12252792698994076170
def w289 : Nat := 14703351238792891404
def w290 : Nat := 18012428188838854656
def w291 : Nat := 17901808522965811200
def w292 : Nat := 544654080061931520
def w293 : Nat := 6944797879699562720
def w294 : Nat := 434049867481222670
def w295 : Nat := 7407558048783068876
def w296 : Nat := 7407520665387715788
def w297 : Nat := 11039392290730921164
def w298 : Nat := 434047659868032012
def w299 : Nat := 11048924910517070506
def w300 : Nat := 7407408077114992230
def w301 : Nat := 17902081682885900400
def w302 : Nat := 289581452671372492
def w303 : Nat := 8138004528553263104
def w304 : Nat := 508625283034578944
def w305 : Nat := 1121115416615125128
def w306 : Nat := 17938118726250463216
def w307 : Nat := 17159277534230216704
def w308 : Nat := 8622836010590042026
def w309 : Nat := 15948803192697227264
def w310 : Nat := 2507417352691000012
def w311 : Nat := 8646705454551876812
def w312 : Nat := 12307212760735547596
def w313 : Nat := 4938272343467771016
def w314 : Nat := 9819122915499870276
def w315 : Nat := 4947842638707049642
def w316 : Nat := 13546733124284557824
def w317 : Nat := 4967132762767019246
def w318 : Nat := 15963102341419783424
def w319 : Nat := 4967132616738131148
def w320 : Nat := 17169072859986054348
def w321 : Nat := 18084767257870336000
def w322 : Nat := 18084954904991541930
def w323 : Nat := 18442520853841248000
def w324 : Nat := 723390690314813440
def w325 : Nat := 3722844117934945024
def w326 : Nat := 6182597641550757836
def w327 : Nat := 13272310621248993328
def w328 : Nat := 13489274845626861568
def w329 : Nat := 8646760653471577856
def w330 : Nat := 1225259474395135744
def w331 : Nat := 16186199478450056874
def w332 : Nat := 12297642465496268970
def w333 : Nat := 17197558861216219306
def w334 : Nat := 13546751815982234368
def w335 : Nat := 8138092833080889424
def w336 : Nat := 17940239237504338056
def w337 : Nat := 8574853692509913088
def w338 : Nat := 9871759028214794376
def w339 : Nat := 16203951463051821056
def w340 : Nat := 1012746966440738816
def w341 : Nat := 16204214169021509358
def w342 : Nat := 12321754025354570240
def w343 : Nat := 3722844848079385514
def w344 : Nat := 1083959766197927850
def w345 : Nat := 17339139675023015850
def w346 : Nat := 17338858569413427200
def w347 : Nat := 1083678660588339200
def w348 : Nat := 14718889485580632064
def w349 : Nat := 3727573847591551146
def w350 : Nat := 4900141572265397452
def w351 : Nat := 18384537008625352448
def w352 : Nat := 4900140696092068864
def w353 : Nat := 18394108034009071564
def w354 : Nat := 3684563521093382912
def w355 : Nat := 6144317044709195724
def w356 : Nat := 12316782909945938124
def w357 : Nat := 14719113785952750592
def w358 : Nat := 6187102340690804940
def w359 : Nat := 6187101464517476352
def w360 : Nat := 12259548785631472298
def w361 : Nat := 15924821744578221312
def w362 : Nat := 13475050463695011584
def w363 : Nat := 12288258503118203392
def w364 : Nat := 17307597254805221376
def w365 : Nat := 1081724828425326336
def w366 : Nat := 9857478863247690956
def w367 : Nat := 12259398667934507554
def w368 : Nat := 9857403804399208584
def w369 : Nat := 4919056694140731392
def w370 : Nat := 18432387754677305088
def w371 : Nat := 6124895494649937920
def w372 : Nat := 12321754755499010730
def w373 : Nat := 18446744069414584320

def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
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
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_d_2 : List (List Nat) := [[w2,w0]]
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

def s1_T : Nat := 7957419012188434030
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (17361641481138401520,3,[0,1],false) := mkSlice (w := 4) s1_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_Z : List SliceD := [(17361641481138401520,3,[0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_Z_ok : ∀ p ∈ s1_Z, SliceProp true s1_R s1_T p := by
  intro p hp
  simp only [s1_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s1_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,32,64]
def s1_QM : List Nat := [1,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 3 5 2 4 341 1023 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_d_3 : List (List Nat) := [[w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [480]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 1 = s1_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 7668058320836127338
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (14757395258967641292,3,[0,2],false) := mkSlice (w := 2) s2_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_Z : List SliceD := [(14757395258967641292,3,[0,2],false)]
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
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,5,6],[2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,32,64]
def s2_QM : List Nat := [4,16,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 7 3 3 8 73 511 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_d_3 : List (List Nat) := [[w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [736]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 1 = s2_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 7694517372380015304
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (17361641481138401520,4,[1,0,3],false) := mkSlice (w := 4) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_3 : SliceProp true s3_R s3_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s3_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_Z : List SliceD := [(12297829382473034410,4,[1,3,2],false),(14757395258967641292,4,[0,2,3],false),(17361641481138401520,4,[1,0,3],false),(18374966859414961920,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_Z_ok : ∀ p ∈ s3_Z, SliceProp true s3_R s3_T p := by
  intro p hp
  simp only [s3_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact s3_s_0
  · exact s3_s_1
  · exact s3_s_2
  · exact s3_s_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(0,1,2)]),(0,[(2,0,2)]),(1,[]),(1,[(0,0,2)]),(1,[(2,0,2)]),(1,[(0,1,2)]),(2,[]),(2,[(0,1,2)]),(2,[(2,1,2)]),(3,[]),(3,[(0,1,2)]),(3,[(2,1,2)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,6,7,9,11,13,14],[1,2,4,5,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,64,128,512,2048,8192,16384]
def s3_QM : List Nat := [2,4,16,32,256,1024,4096,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 14 14 255 7 8 256 282578800148737 72057594037927935 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_P : List (List Nat) := [[0,4,8,11,1,12,9,5,3,14,16,23,10,20,17,18],[21,13,22,28,15,19,25,2,24,26,6,7,29,43,27,30],[31,36,37,38,39,40,41,45,32,33,34,35,42,44,46,47],[48,49,50,51,52,53]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_d_3 : List (List Nat) := [[w9,w7,w27,w1],[w15,w9,w7,w3],[w9,w7,w27,w3],[w9,w7,w27],[w77,w9,w27,w1],[w2,w254,w0,w3],[w99,w2,w27,w1],[w15,w2,w27,w1],[w13,w7,w0,w3],[w70,w7,w0,w3],[w15,w7,w2,w27],[w77,w7,w0,w3],[w77,w7,w27,w0],[w255,w2,w0],[w71,w2,w27,w1],[w2,w0,w256,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 12 [111486149550161]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 16 = s3_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_d_4_0 : List (List Nat) := [[w154,w2,w0,w3,w1],[w72,w2,w0,w3,w1],[w18,w2,w0,w3,w1],[w100,w2,w0,w3,w1],[w9,w7,w0,w3,w1],[w9,w7,w0,w3],[w9,w2,w27,w3,w1],[w9,w2,w27,w1],[w99,w2,w0,w3,w1],[w155,w2,w0,w3,w1],[w156,w2,w0,w3,w1],[w55,w2,w27,w0,w1],[w15,w2,w0,w3,w1],[w157,w2,w0,w3,w1],[w7,w2,w27,w0,w1],[w45,w7,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4_0 : LevelN true s3_T 4 s3_d_4_0 := levelStep_fast (nl := 16) (nx := s3_x_3) (decHints s3_P 50 [4298575302067697969,10685710759911628919,12682893202230953019,118022905466933]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_d_4_1 : List (List Nat) := [[w7,w2,w6,w0,w3],[w7,w2,w0,w41,w3],[w18,w7,w2,w0,w3],[w15,w7,w2,w0,w3],[w155,w7,w2,w0,w3],[w157,w7,w2,w0,w3],[w7,w2,w27,w0,w3],[w7,w2,w27,w0],[w45,w7,w2,w0],[w14,w2,w27,w0,w3],[w14,w2,w27,w0],[w14,w45,w2,w0],[w77,w2,w0,w3,w1],[w2,w158,w0,w3,w1],[w131,w2,w0,w3,w1],[w2,w27,w0,w41,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4_1 : LevelN true s3_T 4 s3_d_4_1 := levelStep_fast (nl := 16) (nx := s3_x_3) (decHints s3_P 72 [12697753786387561232,7254085564271476153,7224819775902020694,4979722825610301032,4331173671466938597,16225256978357361435,51376]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_d_4_2 : List (List Nat) := [[w154,w2,w27,w0,w1],[w77,w2,w27,w0,w1],[w2,w158,w27,w0,w1],[w131,w2,w27,w0,w1],[w13,w2,w0,w3,w1],[w189,w2,w0,w3,w1],[w70,w2,w0,w3,w1],[w71,w2,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4_2 : LevelN true s3_T 4 s3_d_4_2 := levelStep_fast (nl := 16) (nx := s3_x_3) (decHints s3_P 21 [5913447032138310699,39161352949531074]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_d_4 : List (List Nat) := (s3_d_4_0 ++ (s3_d_4_1 ++ s3_d_4_2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := (LevelN_append s3_l_4_0 (LevelN_append s3_l_4_1 s3_l_4_2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_x_4 := toC16 s3_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_4 : 40 = s3_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_d_5 : List (List Nat) := [[w9,w2,w0,w3,w1],[w55,w2,w0,w3,w1],[w7,w2,w0,w3,w1],[w7,w2,w0,w3],[w14,w2,w0,w3],[w2,w27,w0,w3,w1],[w2,w27,w0,w1],[w45,w2,w0,w1],[w2,w6,w0,w3,w1],[w2,w0,w41,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 40) (nx := s3_x_4) (decHints s3_P 220 [16663827557453313,1250640669424529409,987186275925694722,13740792539004330016,3521920481852899872,7148839006654728963,60358578916933680,8702775025455194283,13815576658624524336,3148344901303778241,3256995394472406082,4887059583137358049,14215551415133869133,1521678829621420362,10095977535403856354,5478576865411843768,798049835300340019,1932374324697762256,38681063469772]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_x_5 := toC16 s3_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_5 : 10 = s3_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_d_6 : List (List Nat) := [[w2,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelN true s3_T 6 s3_d_6 := levelStep_fast (nl := 10) (nx := s3_x_5) (decHints s3_P 28 [5417895910654542089,12768121751684168368,8992]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_x_6 := toC16 s3_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_6 : 1 = s3_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)

def s4_T : Nat := 1880844493789993498
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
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
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,16]
def s4_QM : List Nat := [1,4,32,64,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 31 2 5 32 33 1023 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_d_3 : List (List Nat) := [[w2,w0,w3]]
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

def s5_T : Nat := 434041037028460038
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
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
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2],[0,3,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4]
def s5_QM : List Nat := [1,8,32,64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 15 2 4 16 17 255 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_d_3 : List (List Nat) := [[w2,w0,w3]]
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
def s6_d_2 : List (List Nat) := [[w2,w0,w3]]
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

def s7_T : Nat := 471196300898600586
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s7_B s6_B s6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false),(12297829382473034410,3,[3,2,1],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_Z_ok : ∀ p ∈ s7_Z, SliceProp true s7_R s7_T p := by
  intro p hp
  simp only [s7_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact s7_s_0
  · exact s7_s_1
  · exact s7_s_2
  · exact s7_s_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(3,0,1)]),(0,[(1,0,1)]),(0,[(3,1,2)]),(1,[]),(1,[(0,1,2)]),(1,[(2,1,2)]),(2,[]),(2,[(1,0,2)]),(2,[(2,0,2)]),(2,[(2,1,2)]),(2,[(1,1,2)]),(3,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,7,9,10],[0,2,5,6,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,128,512,1024]
def s7_QM : List Nat := [1,4,32,64,256,2048,4096,8192,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 13 13 1023 5 10 1024 1100586419201 1125899906842623 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_P : List (List Nat) := [[0,7,4,12,5,2,16,18,13,23,17,20,21,22,24,10],[6,14,19,26,27,28,15,9,3,29,30,31,33,47,25,11],[35,36,37,38,41,42,45,49,52,1,8,32,34,39,40,43],[44,46,48,50,51,53,54,55,56,57,58,59,60]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_2 : List (List Nat) := [[w190,w9,w6]]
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
def s7_d_3_0 : List (List Nat) := [[w9,w2,w6,w46],[w72,w9,w2,w6],[w2,w0,w78,w1],[w9,w6,w3,w124],[w43,w45,w9,w1],[w43,w9,w6,w3],[w9,w6,w36,w3],[w13,w9,w6,w3],[w2,w191,w6,w3],[w2,w159,w6,w3],[w21,w43,w45,w2],[w15,w2,w6,w3],[w2,w0,w257,w1],[w90,w2,w6,w3],[w13,w31,w0,w3],[w2,w132,w6,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3_0 : LevelN true s7_T 3 s7_d_3_0 := levelStep_fast (nl := 1) (nx := s7_x_2) (decHints s7_P 5 [4719852]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_3_1 : List (List Nat) := [[w2,w6,w0,w78],[w190,w2,w6,w0],[w13,w66,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3_1 : LevelN true s7_T 3 s7_d_3_1 := levelStep_fast (nl := 1) (nx := s7_x_2) (decHints s7_P 1 [8]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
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
theorem s7_n_3 : 19 = s7_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_0 : List (List Nat) := [[w9,w2,w0,w46,w1],[w2,w0,w3,w46,w1],[w2,w0,w46,w1],[w192,w2,w0,w3,w1],[w72,w9,w2,w0,w1],[w18,w2,w0,w3,w1],[w100,w2,w0,w3,w1],[w9,w0,w3,w124,w1],[w43,w9,w0,w3,w1],[w45,w9,w2,w3,w1],[w9,w2,w6,w3,w1],[w9,w2,w6,w3],[w2,w0,w3,w258,w1],[w2,w44,w0,w3,w1],[w43,w42,w0,w3,w1],[w2,w191,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_0 : LevelN true s7_T 4 s7_d_4_0 := levelStep_fast (nl := 19) (nx := s7_x_3) (decHints s7_P 34 [8792805670189655426,4930179425639678370,7339379579]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_1 : List (List Nat) := [[w2,w6,w0,w3,w124],[w21,w2,w0,w3,w124],[w2,w0,w3,w259,w1],[w2,w159,w0,w3,w1],[w160,w2,w0,w3,w1],[w2,w0,w3,w193,w1],[w43,w45,w2,w0,w1],[w43,w2,w6,w0,w3],[w21,w43,w2,w0,w3],[w43,w58,w2,w0,w1],[w15,w2,w0,w3,w1],[w2,w0,w3,w194,w1],[w7,w2,w6,w0,w3],[w58,w7,w2,w0,w3],[w90,w2,w0,w3,w1],[w2,w0,w3,w260,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_1 : LevelN true s7_T 4 s7_d_4_1 := levelStep_fast (nl := 19) (nx := s7_x_3) (decHints s7_P 27 [3101185889302223702,2576686823846385991,2224]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_2 : List (List Nat) := [[w31,w2,w6,w0,w3],[w195,w2,w0,w3,w1],[w133,w2,w0,w3,w1],[w2,w0,w3,w196,w1],[w21,w45,w2,w3],[w13,w2,w0,w3,w1],[w2,w0,w3,w161,w1],[w58,w2,w6,w0,w3],[w18,w2,w6,w0,w3],[w2,w6,w0,w36,w3],[w13,w2,w6,w0,w3],[w66,w2,w6,w0,w3],[w2,w6,w0,w3,w161],[w133,w2,w6,w0,w3],[w162,w2,w0,w3,w1],[w2,w132,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_2 : LevelN true s7_T 4 s7_d_4_2 := levelStep_fast (nl := 19) (nx := s7_x_3) (decHints s7_P 46 [13021232200012237568,12745270618678996997,2284452540096691642,12322205650253820096,2869025611]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4 : List (List Nat) := (s7_d_4_0 ++ (s7_d_4_1 ++ s7_d_4_2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := (LevelN_append s7_l_4_0 (LevelN_append s7_l_4_1 s7_l_4_2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 48 = s7_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5 : List (List Nat) := [[w9,w2,w0,w3,w1],[w42,w2,w0,w3,w1],[w2,w0,w3,w124,w1],[w43,w2,w0,w3,w1],[w7,w2,w0,w3,w1],[w31,w2,w0,w3,w1],[w45,w2,w0,w3,w1],[w2,w6,w0,w3,w1],[w2,w6,w0,w3],[w21,w2,w0,w3],[w58,w2,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 48) (nx := s7_x_4) (decHints s7_P 239 [1667078135973282560,10388398823890094001,12759580910415896635,3612743423312846904,13740535974742208738,3517318052898194223,12836149206105264578,8149477365376625852,14059696122437446912,3878246892338594073,2797639286355210546,2720740113395138784,11243580425689674720,288268626358811665,14825196709067362590,1172852025969586397,135422466410278208,6592420323327729921,198175095792648672,3292602520385425648,35725788]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 11 = s7_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_6 : List (List Nat) := [[w2,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 11) (nx := s7_x_5) (decHints s7_P 26 [175950614095114248,10525478238379094139]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_x_6 := toC16 s7_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_6 : 1 = s7_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 3182967604875373612
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s8_B s0_B s0_L (by decide +kernel)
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
def s8_d_3 : List (List Nat) := [[w2,w0,w3]]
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

def s9_T : Nat := 639520905401207008
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s9_B s8_B s8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_Z_ok : ∀ p ∈ s9_Z, SliceProp true s9_R s9_T p := by
  intro p hp
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact s9_s_0
  · exact s9_s_1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(2,0,1)]),(0,[(1,0,1)]),(0,[(1,0,1),(0,2,3)]),(0,[(0,0,2)]),(0,[(3,0,2),(1,1,3)]),(0,[(3,0,2)]),(1,[]),(1,[(2,0,1)]),(1,[(0,0,2)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[5,6,7,11],[1,2,3,4,8,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [32,64,128,2048]
def s9_QM : List Nat := [2,4,8,16,256,512,1024,8192,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 10 10 1023 4 10 1024 1074791425 1099511627775 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_P : List (List Nat) := [[0,7,1,4,18,20,39,8,9,12,14,22,40,64,10,16],[45,68,71,13,15,25,29,37,43,46,60,62,69,74,77,11],[17,19,21,23,27,28,31,32,33,34,35,42,44,48,51,52],[53,61,63,73,79,85,106,108,120,121,24,36,41,49,50,54],[55,56,57,58,59,65,66,67,70,72,75,78,26,30,38,47],[76,80,81,82,83,88,89,96,97,107,109,110,111,124,125,126],[127,128,3,5,2,6,84,86,87,90,91,92,93,94,95,98],[99,100,101,102,103,104,105,112,113,114,115,116,117,118,119,122],[123,129,130]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_d_2 : List (List Nat) := [[w26,w261,w0],[w26,w262,w2],[w26,w197,w2],[w26,w198,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_x_2 := toC16 s9_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_2 : 4 = s9_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_d_3_0 : List (List Nat) := [[w2,w0,w3,w263],[w264,w2,w0,w3],[w2,w0,w265,w1],[w266,w2,w0,w1],[w9,w55,w27,w1],[w14,w21,w9,w3],[w99,w2,w1,w48],[w26,w99,w2,w1],[w70,w0,w3,w1],[w267,w2,w3,w1],[w79,w0,w3,w1],[w2,w268,w3,w1],[w26,w156,w2,w0],[w26,w55,w7,w0],[w55,w2,w80,w1],[w26,w160,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3_0 : LevelN true s9_T 3 s9_d_3_0 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [8582959]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_d_3_1 : List (List Nat) := [[w2,w269,w3,w1],[w270,w2,w3,w1],[w14,w26,w43,w0],[w43,w2,w80,w1],[w2,w271,w3,w1],[w71,w7,w2,w3],[w2,w39,w41,w3],[w26,w2,w39,w3],[w26,w2,w0,w199],[w14,w71,w2,w3],[w77,w0,w1,w48],[w26,w77,w0,w1],[w272,w0,w3,w1],[w71,w2,w3,w1],[w2,w80,w3,w1],[w273,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3_1 : LevelN true s9_T 3 s9_d_3_1 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 0 []) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_d_3_2 : List (List Nat) := [[w26,w131,w2,w0],[w26,w2,w27,w6],[w79,w27,w0,w1],[w26,w133,w2,w0],[w274,w0,w3,w1],[w275,w0,w3,w1],[w21,w26,w45,w2],[w45,w79,w0,w1],[w276,w0,w3,w1],[w70,w6,w0,w3],[w32,w0,w41,w3],[w26,w32,w0,w3],[w26,w2,w0,w125],[w21,w70,w0,w3],[w3,w163,w164,w1],[w71,w3,w163,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3_2 : LevelN true s9_T 3 s9_d_3_2 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 0 []) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_d_3_3 : List (List Nat) := [[w70,w3,w164,w1],[w70,w71,w3,w1],[w26,w70,w0,w1],[w70,w0,w1,w48],[w26,w71,w2,w1],[w71,w2,w1,w48],[w26,w58,w2,w0],[w79,w0,w41,w3],[w2,w80,w41,w3],[w134,w2,w0,w3],[w134,w2,w0,w1],[w79,w80,w3,w1],[w165,w79,w3,w1],[w26,w79,w0,w3],[w166,w80,w3,w1],[w165,w166,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3_3 : LevelN true s9_T 3 s9_d_3_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 0 []) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_d_3_4 : List (List Nat) := [[w26,w2,w80,w3],[w26,w134,w2,w0],[w58,w134,w2,w0],[w26,w162,w2,w0],[w26,w2,w132,w0],[w197,w2,w3,w1],[w198,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3_4 : LevelN true s9_T 3 s9_d_3_4 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 6 [599562734651]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_d_3 : List (List Nat) := ((s9_d_3_0 ++ s9_d_3_1) ++ (s9_d_3_2 ++ (s9_d_3_3 ++ s9_d_3_4)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := (LevelN_append (LevelN_append s9_l_3_0 s9_l_3_1) (LevelN_append s9_l_3_2 (LevelN_append s9_l_3_3 s9_l_3_4)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 71 = s9_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_d_4_0 : List (List Nat) := [[w154,w2,w0,w3,w1],[w2,w0,w3,w46,w1],[w192,w2,w0,w3,w1],[w72,w2,w0,w3,w1],[w18,w2,w0,w3,w1],[w2,w0,w3,w1,w200],[w109,w2,w0,w3,w1],[w100,w2,w0,w3,w1],[w9,w55,w0,w3,w1],[w14,w9,w0,w3,w1],[w9,w2,w27,w3,w1],[w21,w9,w2,w3,w1],[w43,w55,w0,w3,w1],[w55,w2,w277,w3,w1],[w99,w55,w2,w3,w1],[w99,w2,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4_0 : LevelN true s9_T 4 s9_d_4_0 := levelStep_fast (nl := 71) (nx := s9_x_3) (decHints s9_P 33 [1406007931561389863,43648005016882064,79306534922]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_d_4_1 : List (List Nat) := [[w99,w2,w3,w1],[w155,w2,w0,w3,w1],[w2,w0,w3,w1,w278],[w279,w2,w0,w3,w1],[w156,w2,w0,w3,w1],[w55,w7,w0,w3,w1],[w55,w2,w27,w0,w1],[w45,w55,w2,w0,w1],[w55,w2,w0,w1,w48],[w26,w55,w2,w0,w1],[w2,w159,w0,w3,w1],[w160,w2,w0,w3,w1],[w2,w0,w3,w1,w280],[w281,w2,w0,w3,w1],[w2,w0,w3,w193,w1],[w14,w43,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4_1 : LevelN true s9_T 4 s9_d_4_1 := levelStep_fast (nl := 71) (nx := s9_x_3) (decHints s9_P 36 [5814283550384741451,13096745913003149512,702914618609858752,44148]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_d_4_2 : List (List Nat) := [[w43,w2,w27,w0,w1],[w43,w45,w2,w0,w1],[w43,w2,w0,w1,w48],[w26,w43,w2,w0,w1],[w14,w7,w0,w3,w1],[w15,w2,w0,w3,w1],[w2,w0,w3,w194,w1],[w157,w2,w0,w3,w1],[w7,w2,w6,w0,w3],[w21,w7,w2,w0,w3],[w7,w2,w0,w41,w3],[w26,w7,w2,w0,w3],[w14,w2,w201,w3,w1],[w14,w2,w39,w3,w1],[w2,w39,w0,w3,w1],[w2,w39,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4_2 : LevelN true s9_T 4 s9_d_4_2 := levelStep_fast (nl := 71) (nx := s9_x_3) (decHints s9_P 28 [17692403001973547120,9856897169912496417,14470163]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_d_4_3 : List (List Nat) := [[w2,w0,w3,w199,w1],[w2,w0,w282,w3,w1],[w14,w2,w6,w0,w3],[w14,w21,w2,w0,w3],[w14,w2,w0,w41,w3],[w14,w26,w2,w0,w3],[w27,w0,w283,w3,w1],[w77,w2,w0,w3,w1],[w77,w27,w0,w3,w1],[w77,w0,w3,w1],[w45,w2,w27,w3,w1],[w2,w158,w0,w3,w1],[w2,w0,w3,w1,w284],[w285,w2,w0,w3,w1],[w131,w2,w0,w3,w1],[w2,w27,w6,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4_3 : LevelN true s9_T 4 s9_d_4_3 := levelStep_fast (nl := 71) (nx := s9_x_3) (decHints s9_P 32 [13906003809797226732,147686466387627725,1959295708584174367,219]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_d_4_4 : List (List Nat) := [[w2,w27,w0,w1,w48],[w26,w2,w27,w0,w1],[w195,w2,w0,w3,w1],[w133,w2,w0,w3,w1],[w2,w0,w3,w1,w286],[w287,w2,w0,w3,w1],[w2,w0,w3,w196,w1],[w21,w45,w2,w3,w1],[w45,w2,w0,w1,w48],[w26,w45,w2,w0,w1],[w13,w2,w0,w3,w1],[w21,w2,w6,w3,w1],[w2,w0,w3,w161,w1],[w189,w2,w0,w3,w1],[w2,w6,w0,w41,w3],[w26,w2,w6,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4_4 : LevelN true s9_T 4 s9_d_4_4 := levelStep_fast (nl := 71) (nx := s9_x_3) (decHints s9_P 34 [6570101893313449999,1356253520436772528,1946415970366370319,3680179153]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_d_4_5 : List (List Nat) := [[w21,w202,w0,w3,w1],[w21,w32,w0,w3,w1],[w32,w2,w0,w3,w1],[w32,w0,w3,w1],[w2,w0,w3,w125,w1],[w2,w0,w135,w3,w1],[w21,w2,w0,w41,w3],[w21,w26,w2,w0,w3],[w0,w41,w3,w163,w1],[w70,w2,w0,w3,w1],[w70,w0,w41,w3,w1],[w70,w0,w3,w1],[w2,w41,w3,w164,w1],[w71,w2,w0,w3,w1],[w71,w2,w41,w3,w1],[w71,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4_5 : LevelN true s9_T 4 s9_d_4_5 := levelStep_fast (nl := 71) (nx := s9_x_3) (decHints s9_P 37 [1102644415405805624,8139710063556546837,15352557805407571716,1112654537197420470,858453164233]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_d_4_6 : List (List Nat) := [[w26,w2,w0,w41,w1],[w26,w2,w0,w3,w1],[w58,w2,w0,w41,w3],[w58,w2,w0,w3,w1],[w2,w0,w41,w3,w48],[w2,w0,w41,w1,w48],[w79,w2,w0,w3,w1],[w79,w0,w3,w1,w48],[w79,w0,w3,w1],[w166,w0,w3,w1,w48],[w2,w80,w0,w3,w1],[w2,w80,w3,w1,w48],[w2,w80,w3,w1],[w165,w2,w3,w1,w48],[w26,w2,w0,w3,w48],[w58,w2,w0,w1,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4_6 : LevelN true s9_T 4 s9_d_4_6 := levelStep_fast (nl := 71) (nx := s9_x_3) (decHints s9_P 42 [1093014625155338160,2019503616365146362,6321381661138730255,13822323378226781711,8865578923428983035,45099820]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_d_4_7 : List (List Nat) := [[w288,w2,w0,w3,w1],[w2,w289,w0,w3,w1],[w2,w0,w41,w3,w1],[w2,w0,w3,w1,w48],[w26,w58,w2,w0,w3],[w26,w58,w2,w0,w1],[w26,w58,w2,w0],[w162,w2,w0,w3,w1],[w2,w132,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4_7 : LevelN true s9_T 4 s9_d_4_7 := levelStep_fast (nl := 71) (nx := s9_x_3) (decHints s9_P 22 [1111193874849947968,11317580340302402047,526512188]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_d_4 : List (List Nat) := (((s9_d_4_0 ++ s9_d_4_1) ++ (s9_d_4_2 ++ s9_d_4_3)) ++ ((s9_d_4_4 ++ s9_d_4_5) ++ (s9_d_4_6 ++ s9_d_4_7)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := (LevelN_append (LevelN_append (LevelN_append s9_l_4_0 s9_l_4_1) (LevelN_append s9_l_4_2 s9_l_4_3)) (LevelN_append (LevelN_append s9_l_4_4 s9_l_4_5) (LevelN_append s9_l_4_6 s9_l_4_7)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 121 = s9_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_d_5 : List (List Nat) := [[w9,w2,w0,w3,w1],[w55,w2,w0,w3,w1],[w43,w2,w0,w3,w1],[w7,w2,w0,w3,w1],[w14,w2,w0,w3,w1],[w2,w27,w0,w3,w1],[w45,w2,w0,w3,w1],[w2,w6,w0,w3,w1],[w21,w2,w0,w3,w1],[w2,w0,w41,w3,w1],[w2,w0,w3,w1,w48],[w26,w2,w0,w3,w1],[w58,w2,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 121) (nx := s9_x_4) (decHints s9_P 314 [5448133688036101633,13913145372161663068,18068389897172615351,16159513303874011153,13821210585737199792,7142650734909135104,15784290900035465243,15691701162240334621,12745394207160597682,5408460128210063118,13190868439227307023,1080982660256792827,4286596086829551281,1516604427300962992,8921896672538856908,17362152325181939215,140668087779323913,2168128893328170909,1203288659630094111,4378327601907446003,11669298385551170863,4608010217424468767,4583859542477837296,12498035892408533267,305974076290232545,2021075026306135359,17416539334943802353,18383638574426496929,14119311278225829634,17492249166450261311,17410091865347215233,17437618697731764532,8882488298302218221,14064703303625035537,12824316533724796351,7130657549784440095,17110565951521095883,17595543734470890287,405330]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_x_5 := toC16 s9_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_5 : 13 = s9_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_d_6 : List (List Nat) := [[w2,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 13) (nx := s9_x_5) (decHints s9_P 24 [12727325417799684155,13242109112872946457,0]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_x_6 := toC16 s9_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_6 : 1 = s9_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 7 := lowSearch s9_B s9_l_6 (by decide +kernel)

def s10_T : Nat := 1941081057943100144
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (2459565876494606882,3,[2,3],false) := mkSlice (w := 1) s10_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_Z : List SliceD := [(3689348814741910323,4,[2,0,3],false),(14757395258967641292,4,[0,2,3],false),(18374966859414961920,4,[0,1,2],false),(2459565876494606882,3,[2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_Z_ok : ∀ p ∈ s10_Z, SliceProp true s10_R s10_T p := by
  intro p hp
  simp only [s10_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact s10_s_0
  · exact s10_s_1
  · exact s10_s_2
  · exact s10_s_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[6,9,11,12],[1,2,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [64,512,2048,4096]
def s10_QM : List Nat := [2,4,1024,8192,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 4 4 31 4 5 32 33825 1048575 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_P : List (List Nat) := [[0,2,3,1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_d_5 : List (List Nat) := [[w2,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 17 [3665998343207518976,31535840]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 1 = s10_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 3327647950551526958
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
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
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,32]
def s11_QM : List Nat := [1,16,64,128]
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
def s11_d_2 : List (List Nat) := [[w2,w0,w3]]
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

def s12_T : Nat := 2013139751509433328
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,4,[2,3,0],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (6148914691236517205,3,[2,3,1],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (2459565876494606882,3,[2,3],false) := mkSlice (w := 1) s12_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_Z : List SliceD := [(3689348814741910323,4,[2,3,0],false),(14757395258967641292,4,[0,2,3],false),(6148914691236517205,3,[2,3,1],false),(18374966859414961920,3,[2,1,0],true),(2459565876494606882,3,[2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_Z_ok : ∀ p ∈ s12_Z, SliceProp true s12_R s12_T p := by
  intro p hp
  simp only [s12_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact s12_s_0
  · exact s12_s_1
  · exact s12_s_2
  · exact s12_s_3
  · exact s12_s_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[6,7,8,9,11,12],[0,2,3,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [64,128,256,512,2048,4096]
def s12_QM : List Nat := [1,4,8,1024,8192,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 5 5 127 6 7 128 34630287489 4398046511103 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_P : List (List Nat) := [[0,2,3,4,1,5,6,7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_d_4 : List (List Nat) := [[w7,w0,w3,w1],[w2,w0,w41,w3,w1],[w58,w2,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 4 [925921]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 3 = s12_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_d_5 : List (List Nat) := [[w2,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 3) (nx := s12_x_4) (decHints s12_P 22 [3680093117233366016,1915111136]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 1 = s12_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 499344228072949486
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s13_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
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
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,5,6,9,10],[4,11,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,32,64,512,1024]
def s13_QM : List Nat := [16,2048,8192,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 15 5 4 16 69905 1048575 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_d_4 : List (List Nat) := [[w2,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 1 = s13_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 623758066183571624
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ p ∈ s14_Z, SliceProp true s14_R s14_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[5,11],[1,4,9,10,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [32,2048]
def s14_QM : List Nat := [2,16,512,1024,8192,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 63 2 6 64 65 4095 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_d_3 : List (List Nat) := [[w2,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_x_3 := toC16 s14_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_3 : 1 = s14_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 471450794890817024
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,17,21),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (1085102592571150095,7,[0,3,1,4],false) := mkSlice (w := 0) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (18446462603027742720,7,[0,1,2,3],false) := mkSlice (w := 16) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (17361641481138401520,7,[0,1,3,4],false) := mkSlice (w := 4) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SliceProp true s15_R s15_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SliceProp true s15_R s15_T (3689348814741910323,4,[0,3,4,2],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_7 : SliceProp true s15_R s15_T (723401728380766730,4,[3,4,1],false) := mkSlice (w := 1) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_8 : SliceProp true s15_R s15_T (868082074056920076,4,[3,0,4],false) := mkSlice (w := 2) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_9 : SliceProp true s15_R s15_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_10 : SliceProp true s15_R s15_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_11 : SliceProp true s15_R s15_T (18374686483949813760,4,[0,1,2],false) := mkSlice (w := 24) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_12 : SliceProp true s15_R s15_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_13 : SliceProp true s15_R s15_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_14 : SliceProp true s15_R s15_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_15 : SliceProp true s15_R s15_T (578721382704613384,3,[3,4],false) := mkSlice (w := 3) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_16 : SliceProp true s15_R s15_T (2459565876494606882,3,[3,4,2],false) := mkSlice (w := 1) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_17 : SliceProp true s15_R s15_T (12297641735351828480,3,[3,2,1],true) := mkSlice (w := 17) s15_B s6_B s6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_Z : List SliceD := [(1085102592571150095,7,[0,3,1,4],false),(18446462603027742720,7,[0,1,2,3],false),(17361641481138401520,7,[0,1,3,4],false),(14757395258967641292,6,[0,2,3,4],false),(12297829382473034410,6,[1,2,3,4],false),(18374966859414961920,5,[0,1,2,4],false),(3689348814741910323,4,[0,3,4,2],false),(723401728380766730,4,[3,4,1],false),(868082074056920076,4,[3,0,4],false),(1080880403494997760,4,[0,1,4],false),(13889313184910721216,4,[0,3,4],false),(18374686483949813760,4,[0,1,2],false),(1085086035472220160,4,[0,1,3],false),(11574427654092267680,4,[1,3,4],false),(14757170082422194176,4,[0,2,3],false),(578721382704613384,3,[3,4],false),(2459565876494606882,3,[3,4,2],false),(12297641735351828480,3,[3,2,1],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_Z_ok : ∀ p ∈ s15_Z, SliceProp true s15_R s15_T p := by
  intro p hp
  simp only [s15_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s15_s_0
  · exact s15_s_1
  · exact s15_s_2
  · exact s15_s_3
  · exact s15_s_4
  · exact s15_s_5
  · exact s15_s_6
  · exact s15_s_7
  · exact s15_s_8
  · exact s15_s_9
  · exact s15_s_10
  · exact s15_s_11
  · exact s15_s_12
  · exact s15_s_13
  · exact s15_s_14
  · exact s15_s_15
  · exact s15_s_16
  · exact s15_s_17
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(0,0,1),(0,3,4)]),(0,[(0,0,1),(2,3,4)]),(0,[(0,0,1),(0,0,3)]),(0,[(0,0,1),(0,0,3),(0,1,2)]),(0,[(0,0,1),(0,1,2)]),(0,[(0,0,3)]),(0,[(0,0,3),(2,1,4)]),(0,[(0,0,3),(2,1,4),(0,1,2)]),(0,[(0,0,3),(0,1,2)]),(0,[(0,0,3),(0,1,3)]),(0,[(0,1,2)]),(0,[(0,1,2),(2,3,4)]),(0,[(2,1,2)]),(0,[(0,2,3)]),(0,[(0,1,3)]),(0,[(0,1,3),(2,0,4)]),(0,[(0,0,3),(2,1,4),(0,0,1)]),(0,[(0,1,2),(2,0,4),(0,0,1)]),(0,[(0,0,3),(0,1,3),(2,0,5)]),(0,[(0,0,3),(1,1,4)]),(0,[(2,1,3),(0,1,2)]),(0,[(0,1,2),(2,0,4)]),(0,[(0,1,2),(0,3,4)]),(0,[(0,1,2),(0,2,3)]),(0,[(0,2,3),(2,1,4)]),(0,[(0,1,3),(2,2,4)]),(1,[]),(1,[(0,0,1),(1,2,4)]),(1,[(0,0,1),(2,2,4)]),(1,[(0,0,1),(2,2,4),(0,1,3)]),(1,[(0,1,3),(2,0,4)]),(1,[(0,0,3),(2,1,4)]),(1,[(0,0,1),(2,3,4)]),(1,[(0,0,1),(0,3,4)]),(1,[(3,0,3),(0,1,3),(2,0,5)]),(1,[(0,0,1)]),(1,[(3,0,1)]),(1,[(0,0,1),(0,1,3)]),(1,[(0,1,3),(2,0,4),(0,0,1)]),(1,[(3,0,1),(2,3,4)]),(1,[(0,0,3),(2,1,4),(0,1,3)]),(1,[(0,0,3)]),(1,[(3,0,3)]),(1,[(0,1,3),(3,0,3)]),(1,[(0,0,3),(0,1,3)]),(1,[(0,1,3)]),(1,[(3,0,3),(2,1,4)]),(1,[(3,0,3),(2,1,4),(0,1,3)]),(1,[(2,1,3)]),(1,[(0,1,3),(1,0,4)]),(2,[]),(2,[(0,1,2),(2,0,4)]),(2,[(0,0,2),(2,1,4)]),(2,[(0,0,1)]),(2,[(0,0,1),(0,2,4)]),(2,[(0,2,3)]),(2,[(3,2,3)]),(2,[(0,0,1),(0,3,4)]),(2,[(0,0,2)]),(2,[(2,0,2),(0,0,2)]),(2,[(0,0,2),(0,3,4)]),(2,[(0,0,2),(2,3,4)]),(2,[(0,0,2),(0,0,3)]),(2,[(2,0,2),(0,3,4)]),(2,[(2,0,2),(2,3,4)]),(2,[(2,0,2)]),(2,[(0,0,3)]),(2,[(0,0,3),(1,2,4)]),(2,[(0,0,3),(2,2,4)]),(2,[(0,0,3),(0,2,3)]),(2,[(0,1,2)]),(2,[(0,1,2),(2,3,4)]),(2,[(0,0,1),(0,1,2)]),(2,[(2,1,2),(2,3,4)]),(2,[(2,1,2)]),(2,[(0,1,3)]),(2,[(0,2,3),(2,0,4)]),(2,[(3,2,3),(0,2,3)]),(2,[(3,2,3),(2,0,4)]),(2,[(0,0,1),(0,3,4),(1,0,1)]),(2,[(0,0,1),(0,3,4),(1,0,1),(0,2,6)]),(2,[(0,0,3),(0,1,3),(1,0,1)]),(2,[(0,0,3),(0,1,3),(1,0,1),(0,2,6)]),(2,[(2,0,1),(0,0,3)]),(2,[(3,0,1),(0,1,3)]),(2,[(2,0,2),(0,0,2),(1,1,5)]),(2,[(0,0,3),(0,0,2),(1,1,5)]),(2,[(0,0,2),(0,1,2)]),(2,[(2,1,2),(0,0,2)]),(2,[(2,0,2),(2,1,4)]),(2,[(2,0,2),(0,1,2)]),(2,[(0,0,3),(2,1,4)]),(2,[(2,0,3),(0,0,3)]),(2,[(0,0,3),(0,1,3)]),(2,[(0,2,3),(2,1,4),(0,0,3)]),(2,[(0,1,2),(1,2,3)]),(2,[(1,2,3),(0,0,4),(0,1,2)]),(2,[(2,2,3),(0,1,2)]),(2,[(2,2,3),(0,1,2),(2,3,5)]),(2,[(0,1,2),(0,3,4)]),(2,[(0,1,2),(0,1,3)]),(2,[(2,1,2),(2,0,4)]),(2,[(0,1,3),(2,0,4)]),(2,[(0,1,3),(2,2,4)]),(2,[(0,2,3),(2,1,4)]),(2,[(3,2,3),(2,1,4)]),(3,[]),(4,[]),(4,[(0,0,3)]),(4,[(3,2,3)]),(4,[(0,2,3)]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(9,[(0,0,2)]),(10,[]),(10,[(2,0,1)]),(11,[]),(12,[]),(12,[(0,1,2)]),(13,[]),(14,[]),(14,[(1,0,1)]),(14,[(3,0,1)]),(15,[]),(16,[]),(17,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[9,10,11,13,14,15,17,19,23,25,26],[0,1,2,3,4,5,6,7,8,12,16,18,20,21,22,24,27,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [512,1024,2048,8192,16384,32768,131072,524288,8388608,33554432,67108864]
def s15_QM : List Nat := [1,2,4,8,16,32,64,128,256,4096,65536,262144,1048576,2097152,4194304,16777216,134217728,536870912,1073741824,2147483648]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 131 131 1048575 11 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1048577]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_P : List (List Nat) := [[121,128,113,125,108,114,109,115,117,28,116,119,129,0,124,52],[130,43,47,112,122,111,35,37,32,38,41,110,33,46,12,44],[57,39,54,164,4,1,53,29,72,34,154,157,62,7,118,2],[45,36,42,13,229,58,60,143,68,149,151,187,190,192,218,8],[137,138,144,148,158,64,217,237,3,73,388,132,133,142,145,166],[172,186,193,194,232,233,63,134,135,139,140,141,152,153,162,170],[175,178,184,189,209,210,216,221,71,11,311,413,77,15,131,159],[165,167,168,169,173,177,185,188,196,199,201,205,206,208,211,212],[215,220,223,234,235,238,239,240,56,283,306,396,89,55,147,150],[155,156,160,163,191,197,200,207,213,222,225,226,236,243,70,248],[249,274,296,297,300,305,314,531,587,136,146,161,171,174,176,180],[183,195,198,202,203,204,214,219,227,228,231,242,74,80,251,252],[253,284,291,295,304,313,316,317,319,320,337,339,387,438,578,76],[16,179,181,182,65,224,241,30,78,244,254,256,259,260,266,277],[278,279,282,288,289,290,292,294,303,307,308,309,312,318,328,333],[348,350,372,377,380,381,390,391,393,403,454,463,464,478,490,491],[510,532,555,650,660,67,24,230,245,246,247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_3 : List (List Nat) := [[w9,w110,w6,w59],[w60,w5,w59,w1],[w203,w19,w5,w1],[w60,w5,w290,w1],[w29,w60,w8,w1],[w203,w60,w5,w1],[w19,w5,w23,w59],[w29,w19,w23,w8],[w29,w111,w19,w1],[w86,w5,w0,w35],[w86,w12,w5,w6],[w7,w5,w0,w204],[w205,w2,w0,w8],[w86,w19,w2,w6],[w86,w13,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_x_3 := toC16 s15_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_3 : 15 = s15_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_4_0 : List (List Nat) := [[w34,w2,w0,w59,w1],[w2,w0,w291,w1,w4],[w292,w2,w0,w1,w4],[w2,w0,w59,w1,w167],[w9,w2,w6,w59,w91],[w9,w110,w6,w46,w4],[w34,w126,w2,w0,w1],[w13,w0,w101,w1,w4],[w15,w2,w101,w1,w4],[w2,w0,w136,w1,w206],[w34,w2,w0,w136,w1],[w34,w207,w2,w0,w1],[w16,w34,w2,w0,w3],[w2,w208,w74,w1,w4],[w9,w6,w209,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4_0 : LevelN true s15_T 4 s15_d_4_0 := levelStep_fast (nl := 15) (nx := s15_x_3) (decHints s15_P 4 [871904241]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_4_1 : List (List Nat) := [[w60,w5,w74,w1,w4],[w60,w112,w5,w1,w4],[w60,w19,w5,w8,w1],[w293,w60,w5,w1,w4],[w294,w60,w5,w1,w4],[w29,w60,w3,w1,w4],[w60,w5,w8,w1],[w60,w5,w3,w10,w1],[w19,w5,w23,w74,w4],[w19,w5,w37,w59,w1],[w112,w19,w5,w23,w4],[w29,w19,w23,w3,w4],[w29,w19,w37,w8,w1],[w19,w5,w23,w8,w1],[w19,w5,w23,w3,w10],[w19,w5,w61,w23,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4_1 : LevelN true s15_T 4 s15_d_4_1 := levelStep_fast (nl := 15) (nx := s15_x_3) (decHints s15_P 27 [18167258121873854495,5832475012944556497,2261072085689430047,388083414458877]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_4_2 : List (List Nat) := [[w19,w5,w23,w8],[w111,w19,w5,w1],[w168,w5,w17,w3,w1],[w168,w5,w0,w8,w1],[w20,w5,w17,w23,w3],[w20,w5,w0,w23,w8],[w111,w20,w5,w0,w1],[w5,w17,w169,w3,w1],[w5,w0,w169,w8,w1],[w29,w5,w17,w23,w3],[w29,w5,w0,w23,w8],[w29,w111,w5,w0,w1],[w5,w0,w35,w8,w24],[w16,w5,w0,w35,w8],[w12,w5,w75,w8,w1],[w29,w12,w38,w8,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4_2 : LevelN true s15_T 4 s15_d_4_2 := levelStep_fast (nl := 15) (nx := s15_x_3) (decHints s15_P 23 [2237750320058142515,17730517672307929361,901740884961]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_4_3 : List (List Nat) := [[w12,w49,w5,w8,w1],[w5,w0,w210,w8,w1],[w12,w5,w6,w8,w24],[w12,w5,w47,w8,w1],[w86,w12,w5,w0,w1],[w12,w5,w102,w8,w1],[w12,w16,w5,w6,w8],[w5,w6,w113,w8,w1],[w13,w114,w0,w3,w4],[w115,w2,w78,w1,w4],[w295,w2,w3,w1,w4],[w34,w5,w33,w3,w1],[w11,w115,w2,w1,w4],[w7,w5,w0,w101,w1],[w7,w5,w6,w92,w3],[w11,w7,w2,w6,w92]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4_3 : LevelN true s15_T 4 s15_d_4_3 := levelStep_fast (nl := 15) (nx := s15_x_3) (decHints s15_P 5 [205922501363]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_4_4 : List (List Nat) := [[w15,w7,w5,w6,w8],[w296,w2,w3,w1,w4],[w49,w2,w62,w3,w4],[w25,w7,w5,w47,w3],[w297,w2,w3,w1,w4],[w50,w7,w5,w0,w8],[w19,w7,w5,w6,w8],[w7,w5,w17,w127,w3],[w5,w17,w137,w3,w1],[w5,w0,w137,w8,w1],[w211,w7,w5,w0,w8],[w7,w5,w47,w0,w8],[w7,w5,w47,w8],[w86,w7,w5,w0],[w93,w7,w5,w0,w8],[w7,w0,w103,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4_4 : LevelN true s15_T 4 s15_d_4_4 := levelStep_fast (nl := 15) (nx := s15_x_3) (decHints s15_P 9 [37345602253584]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_4_5 : List (List Nat) := [[w7,w5,w6,w138,w3],[w7,w5,w0,w139],[w11,w7,w6,w0,w52],[w212,w7,w6,w0,w52],[w13,w116,w6,w3,w4],[w140,w2,w74,w1,w4],[w205,w2,w0,w3,w4],[w67,w2,w0,w8,w24],[w29,w50,w2,w0,w8],[w298,w140,w2,w1,w4],[w213,w2,w6,w3,w4],[w19,w2,w6,w8,w24],[w86,w19,w2,w0,w1],[w2,w6,w214,w3,w4],[w2,w47,w62,w3,w4],[w49,w2,w0,w8,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4_5 : LevelN true s15_T 4 s15_d_4_5 := levelStep_fast (nl := 15) (nx := s15_x_3) (decHints s15_P 6 [1987210248392397]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_4_6 : List (List Nat) := [[w170,w20,w2,w0,w8],[w215,w171,w20,w5,w0],[w13,w5,w0,w8,w24],[w86,w5,w2,w6,w0],[w216,w5,w47,w8,w1],[w5,w2,w0,w204,w1],[w53,w16,w2,w0,w8],[w13,w16,w5,w0,w8],[w16,w32,w5,w0,w8],[w11,w217,w0,w1,w4],[w56,w0,w52,w3,w1],[w110,w6,w0,w52,w3],[w13,w141,w6,w3,w4],[w299,w0,w3,w1,w4],[w81,w2,w218,w1,w4],[w56,w2,w0,w136,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4_6 : LevelN true s15_T 4 s15_d_4_6 := levelStep_fast (nl := 15) (nx := s15_x_3) (decHints s15_P 8 [17307106830189721015,52513]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_4_7 : List (List Nat) := [[w15,w2,w40,w172,w4],[w300,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4_7 : LevelN true s15_T 4 s15_d_4_7 := levelStep_fast (nl := 15) (nx := s15_x_3) (decHints s15_P 0 []) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_4 : List (List Nat) := (((s15_d_4_0 ++ s15_d_4_1) ++ (s15_d_4_2 ++ s15_d_4_3)) ++ ((s15_d_4_4 ++ s15_d_4_5) ++ (s15_d_4_6 ++ s15_d_4_7)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := (LevelN_append (LevelN_append (LevelN_append s15_l_4_0 s15_l_4_1) (LevelN_append s15_l_4_2 s15_l_4_3)) (LevelN_append (LevelN_append s15_l_4_4 s15_l_4_5) (LevelN_append s15_l_4_6 s15_l_4_7)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_4 : 113 = s15_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_0 : List (List Nat) := [[w34,w2,w0,w46,w1,w4],[w18,w2,w0,w59,w1,w4],[w2,w0,w301,w1,w4],[w2,w0,w46,w1,w167,w4],[w109,w2,w0,w59,w1,w4],[w2,w0,w46,w1,w142,w4],[w50,w2,w0,w46,w1,w4],[w9,w2,w6,w59,w1,w4],[w9,w2,w6,w46,w4,w91],[w63,w9,w2,w6,w46,w4],[w302,w9,w2,w59,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_0 : LevelN true s15_T 5 s15_d_5_0 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 36 [18215033529005503672,12690881997964661043,13097027093467546100,15131653950403752355,62023209912]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_1 : List (List Nat) := [[w22,w9,w2,w0,w59,w1],[w18,w126,w2,w0,w1,w4],[w9,w126,w2,w6,w1,w4],[w9,w126,w2,w0,w10,w1],[w72,w34,w2,w0,w1,w4],[w72,w50,w2,w0,w1,w4],[w11,w13,w9,w0,w1,w4],[w11,w15,w9,w2,w1,w4],[w9,w143,w2,w0,w1,w4],[w13,w34,w0,w3,w1,w4],[w13,w18,w0,w8,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_1 : LevelN true s15_T 5 s15_d_5_1 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 29 [8165300663557491473,1293290789993935073,14173024501336745231,6353595]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_2 : List (List Nat) := [[w11,w13,w18,w0,w1,w4],[w13,w7,w0,w3,w1,w4],[w15,w34,w2,w3,w1,w4],[w15,w18,w2,w8,w1,w4],[w11,w15,w18,w2,w1,w4],[w2,w0,w78,w1,w4,w206],[w34,w2,w0,w78,w1,w4],[w18,w2,w0,w136,w1,w4],[w18,w207,w2,w0,w1,w4],[w144,w34,w2,w0,w1,w4],[w303,w34,w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_2 : LevelN true s15_T 5 s15_d_5_2 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 29 [13244557825770466236,13547659677456790002,13022633517487665532,2446776345043870201]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_3 : List (List Nat) := [[w304,w34,w2,w0,w1,w4],[w34,w5,w2,w0,w3,w1],[w34,w2,w0,w3,w10,w1],[w18,w2,w0,w3,w24,w4],[w16,w18,w2,w0,w3,w4],[w18,w2,w0,w101,w1,w4],[w2,w0,w101,w1,w4],[w18,w143,w2,w0,w1,w4],[w11,w9,w32,w0,w1,w4],[w11,w9,w2,w39,w1,w4],[w305,w9,w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_3 : LevelN true s15_T 5 s15_d_5_3 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 21 [15480045980571676459,12746507539422601468,1259023122]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_4 : List (List Nat) := [[w219,w2,w0,w3,w10,w1],[w9,w2,w75,w3,w1,w4],[w19,w2,w75,w3,w1,w4],[w2,w0,w74,w1,w142,w4],[w50,w2,w0,w74,w1,w4],[w28,w19,w2,w74,w1,w4],[w112,w50,w2,w0,w1,w4],[w50,w7,w2,w0,w3,w4],[w14,w50,w2,w0,w3,w4],[w19,w2,w208,w3,w1,w4],[w220,w2,w0,w306,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_4 : LevelN true s15_T 5 s15_d_5_4 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 10 [13190817589421471019,2]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_5 : List (List Nat) := [[w13,w173,w6,w3,w1,w4],[w14,w9,w7,w6,w3,w4],[w9,w7,w5,w6,w3,w4],[w11,w9,w7,w2,w6,w4],[w14,w11,w9,w2,w6,w4],[w9,w2,w6,w3,w24,w4],[w16,w9,w2,w6,w3,w4],[w30,w9,w36,w3,w1,w4],[w11,w9,w6,w36,w1,w4],[w9,w6,w36,w3,w4,w91],[w63,w9,w6,w36,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_5 : LevelN true s15_T 5 s15_d_5_5 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 25 [1564492140459230753,1265526833029781361,4895]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_6 : List (List Nat) := [[w13,w9,w6,w8,w1,w4],[w11,w13,w9,w6,w1,w4],[w221,w2,w6,w1,w4],[w174,w9,w2,w0,w1,w4],[w60,w19,w5,w3,w1,w4],[w60,w5,w3,w1,w4],[w19,w5,w37,w74,w1,w4],[w112,w19,w5,w37,w1,w4],[w29,w19,w37,w3,w1,w4],[w19,w5,w23,w3,w1,w4],[w19,w5,w23,w3,w4],[w19,w5,w37,w8,w1],[w19,w5,w37,w3,w10,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_6 : LevelN true s15_T 5 s15_d_5_6 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 92 [1215702566582096247,3890950904881417727,2293936485305254129,2265084315892380435,16129183652278263804,3989982496529944816,6561000369686576142,3671299046100848863,6563256566961730019,4061983958487118099,531163274984748095]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_7 : List (List Nat) := [[w168,w5,w0,w3,w1,w4],[w20,w5,w17,w37,w3,w1],[w20,w5,w0,w23,w3,w4],[w20,w5,w0,w37,w8,w1],[w5,w0,w169,w3,w1,w4],[w29,w5,w17,w37,w3,w1],[w29,w5,w0,w23,w3,w4],[w29,w5,w0,w37,w8,w1],[w5,w17,w23,w3,w1],[w5,w17,w23,w3],[w5,w0,w61,w23,w3,w1],[w5,w0,w23,w8,w1],[w5,w0,w23,w3,w10,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_7 : LevelN true s15_T 5 s15_d_5_7 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 69 [4754310404234279113,7511832617047815743,9155126552579490553,5906822278077698545,16382714413546691419,2176453438975565589,1005905096589292575,5827452369027084613,13132315485712365844,16147925501170165]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_8 : List (List Nat) := [[w5,w0,w23,w3,w10],[w5,w0,w61,w23,w3],[w5,w0,w23,w8],[w111,w5,w0,w1],[w104,w2,w0,w61,w3,w1],[w22,w2,w0,w61,w23,w3],[w22,w2,w0,w61,w3,w1],[w104,w2,w0,w23,w3,w10],[w104,w2,w0,w3,w10,w1],[w22,w2,w0,w23,w3,w10],[w104,w2,w0,w61,w23,w3],[w222,w2,w0,w61,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_8 : LevelN true s15_T 5 s15_d_5_8 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 53 [10633248748980615007,8206503394113781623,5905826868572139319,6859034902175803227,16382850753040948792,979974898353]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_9 : List (List Nat) := [[w2,w0,w145,w3,w10,w1],[w2,w0,w61,w145,w3,w1],[w14,w7,w0,w35,w3,w4],[w7,w5,w0,w35,w3,w4],[w11,w7,w2,w0,w35,w4],[w14,w11,w2,w0,w35,w4],[w2,w0,w35,w3,w24,w4],[w16,w2,w0,w35,w3,w4],[w5,w0,w35,w3,w24,w4],[w16,w5,w0,w35,w3,w4],[w5,w0,w35,w8,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_9 : LevelN true s15_T 5 s15_d_5_9 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 28 [3638687309226513305,3708524019629183731,1127185]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_10 : List (List Nat) := [[w5,w0,w35,w3,w10,w1],[w175,w2,w0,w3,w10,w1],[w7,w5,w0,w117,w3,w1],[w14,w12,w7,w6,w3,w4],[w11,w12,w15,w2,w1,w4],[w12,w25,w5,w0,w3,w1],[w12,w7,w5,w6,w3,w4],[w11,w12,w7,w2,w6,w4],[w12,w5,w39,w3,w1,w4],[w11,w12,w2,w39,w1,w4],[w12,w5,w0,w3,w1,w128]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_10 : LevelN true s15_T 5 s15_d_5_10 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 11 [6498327161680563]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_11 : List (List Nat) := [[w14,w12,w38,w3,w1,w4],[w14,w12,w16,w0,w3,w4],[w14,w12,w5,w6,w3,w4],[w14,w11,w12,w2,w6,w4],[w12,w2,w75,w3,w1,w4],[w12,w2,w6,w3,w24,w4],[w12,w16,w2,w6,w3,w4],[w12,w5,w75,w3,w1,w4],[w29,w12,w38,w3,w1,w4],[w12,w38,w5,w8,w1],[w12,w38,w5,w3,w10,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_11 : LevelN true s15_T 5 s15_d_5_11 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 27 [16375399626413251340,3544151737503660016,2520396602480636179,1]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_12 : List (List Nat) := [[w12,w49,w5,w3,w1,w4],[w12,w20,w5,w0,w8,w1],[w5,w0,w210,w3,w1,w4],[w12,w5,w6,w3,w24,w4],[w12,w5,w47,w3,w1,w4],[w12,w5,w0,w8,w1,w24],[w12,w5,w0,w3,w10,w24],[w12,w5,w102,w3,w1,w4],[w29,w12,w16,w0,w3,w4],[w29,w12,w5,w0,w8,w1],[w12,w16,w5,w6,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_12 : LevelN true s15_T 5 s15_d_5_12 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 31 [5184604102108120623,17705514024282070867,13174576515477118791,32356032782529341]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_13 : List (List Nat) := [[w12,w16,w5,w0,w8,w1],[w12,w16,w5,w0,w3,w10],[w5,w6,w113,w3,w1,w4],[w12,w5,w6,w8,w1],[w12,w5,w6,w3,w10,w1],[w30,w2,w113,w3,w1,w4],[w2,w6,w307,w3,w1,w4],[w2,w6,w113,w8,w1,w4],[w11,w2,w6,w113,w1,w4],[w13,w44,w0,w3,w1,w4],[w146,w2,w118,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_13 : LevelN true s15_T 5 s15_d_5_13 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 33 [12966346215568781065,3406961803873959731,12966789340151886103,733416954]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_14 : List (List Nat) := [[w146,w2,w0,w3,w10,w1],[w11,w2,w44,w6,w0,w4],[w21,w11,w2,w44,w0,w4],[w2,w118,w64,w0,w8,w1],[w223,w2,w64,w0,w8,w1],[w114,w2,w6,w0,w3,w4],[w21,w114,w2,w0,w3,w4],[w13,w64,w0,w3,w1,w4],[w32,w64,w0,w3,w1,w4],[w2,w64,w0,w3,w1,w105]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_14 : LevelN true s15_T 5 s15_d_5_14 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 11 [2384127558311160619,118]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_15 : List (List Nat) := [[w11,w13,w42,w0,w1,w4],[w11,w42,w32,w0,w1,w4],[w174,w42,w2,w0,w1,w4],[w176,w2,w0,w3,w10,w1],[w14,w18,w33,w3,w1,w4],[w14,w7,w6,w33,w3,w4],[w14,w15,w7,w6,w3,w4],[w13,w15,w7,w3,w1,w4],[w13,w7,w0,w78,w1,w4],[w13,w144,w7,w0,w1,w4],[w13,w18,w33,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_15 : LevelN true s15_T 5 s15_d_5_15 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 6 [17489853257239301620,34573]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_16 : List (List Nat) := [[w53,w7,w0,w3,w1,w4],[w7,w0,w224,w3,w1,w4],[w13,w7,w33,w3,w1,w4],[w13,w20,w0,w3,w1,w4],[w13,w25,w0,w3,w1,w4],[w13,w7,w0,w8,w1,w4],[w11,w13,w7,w0,w1,w4],[w18,w2,w33,w78,w1,w4],[w119,w7,w0,w3,w1,w4],[w67,w2,w33,w3,w1,w4],[w34,w2,w33,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_16 : LevelN true s15_T 5 s15_d_5_16 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 14 [1118878368456431001,36856388835562160]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_17 : List (List Nat) := [[w34,w20,w2,w0,w3,w1],[w34,w7,w5,w0,w3,w1],[w115,w7,w2,w3,w1,w4],[w7,w2,w33,w78,w1,w4],[w115,w18,w2,w3,w1,w4],[w115,w2,w3,w1,w4],[w18,w5,w33,w3,w1,w4],[w11,w18,w2,w33,w1,w4],[w308,w7,w0,w3,w1,w4],[w120,w18,w0,w3,w1,w4],[w18,w7,w0,w3,w1,w73]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_17 : LevelN true s15_T 5 s15_d_5_17 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 23 [1105441154447953195,12791058917909131536,4912305411592432]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_18 : List (List Nat) := [[w18,w7,w5,w0,w8,w1],[w7,w0,w309,w3,w1,w4],[w7,w2,w0,w101,w1,w4],[w143,w7,w2,w0,w1,w4],[w121,w2,w33,w3,w1,w4],[w25,w5,w0,w33,w3,w1],[w25,w2,w0,w92,w3,w1],[w7,w5,w6,w33,w3,w4],[w7,w5,w17,w33,w3,w1],[w7,w5,w0,w92,w3,w1],[w13,w7,w6,w33,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_18 : LevelN true s15_T 5 s15_d_5_18 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 16 [834852715280963059,148390918766115504]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_19 : List (List Nat) := [[w310,w7,w2,w6,w3,w4],[w7,w2,w6,w92,w3,w4],[w11,w7,w2,w6,w33,w4],[w11,w7,w2,w0,w92,w1],[w147,w7,w0,w3,w1,w4],[w15,w94,w7,w3,w1,w4],[w11,w94,w7,w0,w1,w4],[w15,w2,w148,w3,w1,w4],[w20,w2,w0,w148,w3,w1],[w7,w5,w0,w148,w3,w1],[w15,w115,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_19 : LevelN true s15_T 5 s15_d_5_19 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 13 [11724017243026039028,12977]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_20 : List (List Nat) := [[w11,w76,w15,w2,w1,w4],[w76,w49,w2,w3,w1,w4],[w76,w25,w5,w0,w3,w1],[w122,w7,w5,w0,w3,w1],[w25,w2,w87,w0,w3,w1],[w7,w2,w87,w6,w3,w4],[w15,w16,w2,w0,w3,w4],[w15,w120,w0,w3,w1,w4],[w15,w7,w0,w3,w1,w73],[w15,w7,w5,w6,w3,w4],[w15,w7,w5,w17,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_20 : LevelN true s15_T 5 s15_d_5_20 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 11 [15111777057744613647,1278455]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_21 : List (List Nat) := [[w15,w7,w5,w0,w8,w1],[w15,w7,w2,w6,w8,w4],[w11,w15,w7,w2,w6,w4],[w225,w15,w2,w3,w1,w4],[w15,w68,w2,w3,w1,w4],[w15,w7,w2,w40,w3,w4],[w28,w122,w2,w3,w1,w4],[w114,w15,w2,w0,w3,w4],[w2,w87,w0,w3,w82,w4],[w114,w2,w87,w0,w3,w4],[w2,w87,w6,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_21 : LevelN true s15_T 5 s15_d_5_21 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 10 [5172881117459640435,4]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_22 : List (List Nat) := [[w28,w2,w87,w3,w1,w4],[w15,w2,w0,w3,w24,w4],[w30,w15,w2,w3,w1,w4],[w15,w2,w6,w8,w1,w4],[w11,w15,w2,w6,w1,w4],[w15,w226,w2,w3,w1,w4],[w15,w2,w88,w3,w1,w4],[w11,w28,w15,w2,w1,w4],[w95,w15,w2,w3,w1,w4],[w15,w311,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_22 : LevelN true s15_T 5 s15_d_5_22 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 5 [2081600177]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_23 : List (List Nat) := [[w15,w2,w40,w3,w1,w4],[w15,w2,w40,w3,w4],[w16,w25,w7,w2,w0,w3],[w16,w25,w20,w2,w0,w3],[w16,w25,w2,w0,w3,w1],[w7,w2,w312,w0,w3,w4],[w119,w20,w0,w3,w1,w4],[w50,w20,w2,w0,w3,w4],[w67,w2,w227,w3,w1,w4],[w16,w67,w2,w0,w3,w4],[w177,w20,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_23 : LevelN true s15_T 5 s15_d_5_23 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 13 [4663054288683186129,69979501]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_24 : List (List Nat) := [[w20,w2,w0,w62,w3,w4],[w228,w49,w2,w3,w1,w4],[w49,w16,w2,w0,w3,w4],[w49,w2,w3,w229,w1,w4],[w28,w49,w2,w3,w1,w4],[w20,w2,w0,w88,w3,w1],[w123,w7,w0,w3,w1,w4],[w121,w7,w5,w0,w3,w1],[w25,w7,w5,w0,w3,w24],[w16,w25,w7,w5,w0,w3],[w25,w7,w5,w6,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_24 : LevelN true s15_T 5 s15_d_5_24 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 12 [17800843936880835903,2870696869]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_25 : List (List Nat) := [[w21,w25,w7,w5,w0,w3],[w122,w2,w230,w3,w1,w4],[w231,w121,w2,w3,w1,w4],[w123,w25,w0,w3,w1,w4],[w313,w120,w0,w3,w1,w4],[w120,w314,w0,w3,w1,w4],[w2,w0,w137,w3,w1,w4],[w7,w2,w47,w3,w4],[w50,w7,w5,w0,w3,w4],[w19,w7,w5,w6,w3,w4],[w19,w7,w5,w0,w8,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_25 : LevelN true s15_T 5 s15_d_5_25 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 28 [576498441639163775,6871141821785771583,13110891380637496075]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_26 : List (List Nat) := [[w7,w5,w17,w89,w3,w1],[w7,w5,w0,w127,w3,w4],[w7,w5,w0,w62,w3,w4],[w54,w7,w5,w6,w3,w4],[w5,w0,w137,w3,w1,w4],[w38,w7,w5,w17,w3,w1],[w38,w7,w5,w0,w8,w1],[w211,w7,w5,w0,w3,w4],[w7,w5,w47,w0,w3,w4],[w7,w5,w47,w3,w4],[w7,w5,w17,w0,w3,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_26 : LevelN true s15_T 5 s15_d_5_26 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 43 [3580382728687973363,17417811849556557587,5693036459184205975,274749271505306144,28311887]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_27 : List (List Nat) := [[w7,w5,w0,w8,w24],[w16,w7,w5,w0,w8,w1],[w16,w7,w5,w0,w3,w10],[w93,w7,w5,w0,w3,w4],[w16,w7,w5,w17,w0,w3],[w16,w7,w5,w0,w8],[w7,w0,w103,w3,w1,w4],[w7,w5,w69,w0,w3,w1],[w7,w5,w6,w17,w3,w1],[w7,w5,w6,w0,w8,w1],[w7,w5,w6,w0,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_27 : LevelN true s15_T 5 s15_d_5_27 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 41 [16146794468033104511,12848538872134435793,12831000688212313969,14482095316796853,37619]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_28 : List (List Nat) := [[w7,w6,w0,w103,w3,w4],[w53,w7,w6,w0,w3,w4],[w7,w5,w6,w17,w3],[w7,w5,w6,w0,w8],[w21,w7,w5,w0,w8],[w7,w178,w0,w3,w1,w4],[w7,w5,w0,w88,w3,w1],[w28,w7,w5,w17,w3,w1],[w7,w5,w0,w138,w3,w1],[w95,w7,w5,w0,w3,w1],[w7,w0,w232,w3,w1,w4],[w7,w6,w0,w52,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_28 : LevelN true s15_T 5 s15_d_5_28 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 63 [1216829531799755547,3535573877972482607,6562169013562209136,410111106948489051,3666267775653842960,116293562803]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_29 : List (List Nat) := [[w13,w7,w6,w3,w83,w4],[w106,w7,w2,w6,w3,w4],[w2,w116,w6,w3,w1,w4],[w13,w7,w0,w23,w3,w4],[w315,w7,w6,w0,w3,w4],[w7,w6,w0,w52,w3,w4],[w7,w6,w0,w52,w3],[w11,w7,w6,w0,w36,w4],[w13,w57,w7,w6,w3,w4],[w13,w7,w6,w0,w8,w4],[w11,w13,w7,w6,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_29 : LevelN true s15_T 5 s15_d_5_29 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 20 [1613501501397905636,4971234146437372699,2943]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_30 : List (List Nat) := [[w2,w316,w6,w0,w3,w4],[w7,w2,w6,w138,w3,w4],[w7,w2,w116,w6,w3,w4],[w2,w116,w6,w3,w4],[w7,w2,w0,w139,w4],[w179,w7,w0,w3,w1,w4],[w107,w7,w0,w3,w1,w4],[w107,w68,w0,w3,w1,w4],[w68,w2,w0,w172,w1,w4],[w107,w7,w40,w0,w3,w4],[w16,w2,w39,w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_30 : LevelN true s15_T 5 s15_d_5_30 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 29 [4906631657855528770,12910412984154097617,120133318128306]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_31 : List (List Nat) := [[w180,w2,w40,w0,w3,w4],[w317,w2,w0,w3,w1,w4],[w11,w90,w2,w6,w1,w4],[w20,w2,w84,w0,w8,w1],[w13,w84,w0,w3,w1,w4],[w95,w2,w84,w0,w3,w1],[w5,w0,w318,w3,w1,w4],[w31,w20,w5,w0,w8,w1],[w53,w31,w0,w3,w1,w4],[w95,w31,w5,w0,w3,w1],[w11,w13,w31,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_31 : LevelN true s15_T 5 s15_d_5_31 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 12 [490902329831664404]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_32 : List (List Nat) := [[w31,w179,w0,w3,w1,w4],[w19,w2,w89,w74,w1,w4],[w19,w5,w2,w0,w59,w1],[w67,w2,w0,w3,w24,w4],[w67,w5,w2,w0,w8,w1],[w29,w50,w2,w0,w3,w4],[w50,w5,w2,w0,w8,w1],[w50,w5,w2,w0,w3,w10],[w140,w19,w2,w3,w1,w4],[w140,w2,w3,w1,w4],[w19,w2,w127,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_32 : LevelN true s15_T 5 s15_d_5_32 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 25 [3410904864546403663,18099880003332976891,1248902544046371632,5454975]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_33 : List (List Nat) := [[w213,w2,w0,w3,w1,w4],[w19,w2,w6,w3,w24,w4],[w19,w2,w0,w8,w1,w24],[w29,w19,w2,w0,w8,w1],[w2,w0,w214,w3,w1,w4],[w16,w19,w2,w6,w3,w4],[w19,w5,w2,w6,w8,w1],[w319,w2,w0,w3,w1,w4],[w2,w0,w320,w3,w1,w4],[w5,w2,w17,w127,w3,w1],[w2,w0,w62,w3,w24,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_33 : LevelN true s15_T 5 s15_d_5_33 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 40 [3401994006799102644,4336744043713400316,5704107106062253663,17703935527414615879,11865282922342117826,267]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_34 : List (List Nat) := [[w29,w2,w0,w62,w3,w4],[w16,w2,w0,w62,w3,w4],[w5,w2,w0,w62,w3,w10],[w67,w2,w0,w62,w3,w4],[w53,w2,w0,w62,w3,w4],[w68,w5,w0,w62,w3,w4],[w5,w2,w0,w181,w62,w3],[w54,w2,w75,w3,w1,w4],[w54,w49,w2,w3,w1,w4],[w54,w2,w6,w3,w24,w4],[w54,w2,w47,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_34 : LevelN true s15_T 5 s15_d_5_34 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 13 [5752206213962781681,11137591]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_35 : List (List Nat) := [[w54,w2,w0,w3,w10,w24],[w54,w2,w102,w3,w1,w4],[w54,w16,w2,w6,w3,w4],[w5,w2,w75,w17,w3,w1],[w5,w2,w75,w0,w8,w1],[w29,w38,w2,w0,w8,w1],[w49,w2,w0,w3,w24,w4],[w49,w5,w2,w0,w8,w1],[w25,w20,w2,w0,w3,w24],[w170,w20,w2,w0,w3,w4],[w170,w2,w0,w3,w4],[w20,w2,w0,w8,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_35 : LevelN true s15_T 5 s15_d_5_35 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 26 [17309575296675368738,501641141846761379,15339268024715768288,3]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_36 : List (List Nat) := [[w171,w20,w5,w2,w0,w3],[w20,w2,w0,w8,w321,w1],[w20,w5,w0,w8,w322,w1],[w215,w20,w5,w0,w8,w1],[w20,w5,w2,w0,w8,w323],[w171,w20,w5,w2,w0,w8],[w53,w2,w0,w3,w24,w4],[w13,w5,w0,w3,w24,w4],[w5,w2,w69,w0,w3,w24],[w5,w2,w6,w17,w3,w24],[w5,w2,w6,w0,w8,w24],[w5,w2,w47,w0,w8,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_36 : LevelN true s15_T 5 s15_d_5_36 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 33 [17326492216433106694,9152923031951631629,18171937580235320653,8788127583699238887,79]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_37 : List (List Nat) := [[w324,w2,w47,w3,w1,w4],[w216,w5,w47,w3,w1,w4],[w5,w2,w47,w8,w1],[w86,w5,w2,w0,w1],[w13,w2,w0,w3,w24,w4],[w325,w2,w6,w0,w3,w4],[w16,w2,w102,w0,w3,w4],[w5,w2,w102,w0,w8,w1],[w93,w5,w2,w0,w8,w1],[w53,w16,w2,w0,w3,w4],[w13,w16,w5,w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_37 : LevelN true s15_T 5 s15_d_5_37 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 47 [14941603649796502845,12956857566854632892,9941045658920546309,13217291524469289051,17460274883492009981,2717458354]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_38 : List (List Nat) := [[w16,w5,w2,w69,w0,w3],[w16,w5,w2,w6,w17,w3],[w16,w5,w2,w6,w0,w8],[w16,w129,w2,w0,w3,w4],[w16,w32,w5,w0,w3,w4],[w16,w5,w2,w0,w3,w105],[w21,w16,w5,w2,w0,w8],[w182,w16,w5,w2,w0,w3],[w16,w2,w6,w233,w3,w4],[w16,w93,w2,w6,w3,w4],[w28,w93,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_38 : LevelN true s15_T 5 s15_d_5_38 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 13 [9580408725920936704,11613825434866]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_39 : List (List Nat) := [[w13,w16,w0,w3,w1,w4],[w16,w6,w0,w36,w3,w4],[w13,w16,w2,w0,w3,w4],[w13,w16,w6,w0,w3,w4],[w13,w16,w0,w3,w4],[w16,w326,w2,w0,w3,w4],[w16,w32,w2,w0,w3,w4],[w16,w2,w0,w88,w3,w1],[w63,w2,w6,w0,w103,w3],[w2,w0,w103,w3,w10,w1],[w53,w5,w2,w0,w8,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_39 : LevelN true s15_T 5 s15_d_5_39 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 6 [2567616160796269]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_40 : List (List Nat) := [[w53,w56,w0,w3,w1,w4],[w53,w2,w0,w3,w10,w1],[w63,w5,w6,w0,w36,w3],[w13,w5,w6,w0,w8,w1],[w13,w5,w0,w8,w1],[w13,w5,w0,w3,w10,w1],[w129,w5,w2,w0,w8,w1],[w32,w5,w0,w8,w1],[w5,w2,w0,w139,w1],[w2,w178,w0,w3,w10,w1],[w147,w2,w0,w3,w10,w1],[w119,w5,w0,w3,w10,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_40 : LevelN true s15_T 5 s15_d_5_40 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 51 [3679853870415283755,8759747641572491025,75999447628607767,7174237844259278352]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_41 : List (List Nat) := [[w177,w5,w0,w3,w10,w1],[w13,w108,w0,w3,w1,w4],[w34,w0,w36,w3,w1,w4],[w63,w34,w2,w6,w0,w3],[w217,w0,w3,w1,w4],[w11,w18,w0,w36,w1,w4],[w2,w327,w6,w3,w1,w4],[w226,w2,w6,w3,w1,w4],[w106,w18,w2,w3,w1,w4],[w2,w328,w6,w3,w1,w4],[w18,w2,w6,w3,w82,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_41 : LevelN true s15_T 5 s15_d_5_41 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 18 [1823741884994622779,1211370179348]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_42 : List (List Nat) := [[w2,w6,w0,w101,w1,w4],[w143,w2,w6,w0,w1,w4],[w329,w2,w6,w0,w3,w4],[w18,w110,w6,w0,w3,w4],[w56,w0,w36,w3,w1,w4],[w30,w2,w0,w52,w3,w1],[w63,w30,w2,w0,w36,w3],[w11,w2,w6,w0,w52,w1],[w2,w6,w0,w52,w3,w91],[w63,w2,w6,w0,w52,w3],[w53,w2,w0,w52,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_42 : LevelN true s15_T 5 s15_d_5_42 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 20 [17561828588365570289,17609319734425251606,1198046056260]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_43 : List (List Nat) := [[w212,w2,w6,w0,w52,w1],[w2,w6,w0,w52,w3,w24],[w330,w2,w6,w0,w52,w3],[w2,w6,w0,w331,w1,w4],[w110,w6,w0,w36,w3,w4],[w2,w6,w0,w209,w3,w4],[w332,w6,w0,w36,w3,w4],[w2,w6,w0,w333,w3,w4],[w13,w183,w0,w3,w1,w4],[w11,w13,w66,w0,w1,w4],[w13,w66,w0,w3,w4,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_43 : LevelN true s15_T 5 s15_d_5_43 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 18 [2742120642068413791,17393447342599769103,148]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_44 : List (List Nat) := [[w63,w13,w66,w0,w3,w4],[w13,w56,w0,w3,w1,w4],[w234,w2,w6,w3,w1,w4],[w13,w130,w6,w3,w1,w4],[w13,w106,w2,w3,w1,w4],[w13,w184,w6,w3,w1,w4],[w13,w2,w6,w3,w82,w4],[w13,w51,w0,w3,w1,w4],[w63,w2,w183,w6,w0,w3],[w63,w30,w66,w2,w0,w3],[w2,w334,w6,w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_44 : LevelN true s15_T 5 s15_d_5_44 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 11 [3144904801532425759,66]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_45 : List (List Nat) := [[w66,w110,w6,w0,w3,w4],[w43,w119,w0,w3,w1,w4],[w63,w56,w2,w6,w0,w3],[w53,w235,w0,w3,w1,w4],[w236,w56,w0,w3,w1,w4],[w56,w2,w40,w0,w3,w4],[w30,w81,w2,w3,w1,w4],[w81,w56,w2,w3,w1,w4],[w56,w2,w0,w218,w1,w4],[w335,w56,w2,w0,w1,w4],[w56,w2,w0,w3,w10,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_45 : LevelN true s15_T 5 s15_d_5_45 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 20 [18108891570952548575,848076947815126038,11320358517839]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_46 : List (List Nat) := [[w237,w2,w6,w3,w1,w4],[w234,w106,w2,w3,w1,w4],[w106,w237,w2,w3,w1,w4],[w141,w2,w6,w3,w4],[w94,w51,w0,w3,w1,w4],[w28,w81,w2,w3,w1,w4],[w107,w68,w40,w0,w3,w4],[w15,w68,w2,w40,w3,w4],[w68,w2,w40,w0,w172,w4],[w67,w2,w40,w0,w3,w4],[w34,w2,w40,w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_46 : LevelN true s15_T 5 s15_d_5_46 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 25 [3100729051866997268,13247911083719061732,47776]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_47 : List (List Nat) := [[w68,w5,w40,w0,w3,w4],[w11,w68,w2,w40,w0,w4],[w149,w49,w2,w3,w1,w4],[w16,w25,w2,w0,w3,w10],[w238,w2,w239,w3,w1,w4],[w81,w2,w150,w3,w1,w4],[w240,w51,w0,w3,w1,w4],[w123,w51,w0,w3,w1,w4],[w151,w2,w241,w3,w1,w4],[w51,w2,w0,w92,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_47 : LevelN true s15_T 5 s15_d_5_47 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 13 [13247296572784242944,2993630018]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5_48 : List (List Nat) := [[w242,w81,w2,w3,w1,w4],[w81,w2,w3,w229,w1,w4],[w43,w123,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_48 : LevelN true s15_T 5 s15_d_5_48 := levelStep_fast (nl := 113) (nx := s15_x_4) (decHints s15_P 2 [176751]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5 : List (List Nat) := (((((s15_d_5_0 ++ (s15_d_5_1 ++ s15_d_5_2)) ++ (s15_d_5_3 ++ (s15_d_5_4 ++ s15_d_5_5))) ++ ((s15_d_5_6 ++ (s15_d_5_7 ++ s15_d_5_8)) ++ (s15_d_5_9 ++ (s15_d_5_10 ++ s15_d_5_11)))) ++ (((s15_d_5_12 ++ (s15_d_5_13 ++ s15_d_5_14)) ++ (s15_d_5_15 ++ (s15_d_5_16 ++ s15_d_5_17))) ++ ((s15_d_5_18 ++ (s15_d_5_19 ++ s15_d_5_20)) ++ (s15_d_5_21 ++ (s15_d_5_22 ++ s15_d_5_23))))) ++ ((((s15_d_5_24 ++ (s15_d_5_25 ++ s15_d_5_26)) ++ (s15_d_5_27 ++ (s15_d_5_28 ++ s15_d_5_29))) ++ ((s15_d_5_30 ++ (s15_d_5_31 ++ s15_d_5_32)) ++ (s15_d_5_33 ++ (s15_d_5_34 ++ s15_d_5_35)))) ++ (((s15_d_5_36 ++ (s15_d_5_37 ++ s15_d_5_38)) ++ (s15_d_5_39 ++ (s15_d_5_40 ++ s15_d_5_41))) ++ ((s15_d_5_42 ++ (s15_d_5_43 ++ s15_d_5_44)) ++ ((s15_d_5_45 ++ s15_d_5_46) ++ (s15_d_5_47 ++ s15_d_5_48))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_5_0 (LevelN_append s15_l_5_1 s15_l_5_2)) (LevelN_append s15_l_5_3 (LevelN_append s15_l_5_4 s15_l_5_5))) (LevelN_append (LevelN_append s15_l_5_6 (LevelN_append s15_l_5_7 s15_l_5_8)) (LevelN_append s15_l_5_9 (LevelN_append s15_l_5_10 s15_l_5_11)))) (LevelN_append (LevelN_append (LevelN_append s15_l_5_12 (LevelN_append s15_l_5_13 s15_l_5_14)) (LevelN_append s15_l_5_15 (LevelN_append s15_l_5_16 s15_l_5_17))) (LevelN_append (LevelN_append s15_l_5_18 (LevelN_append s15_l_5_19 s15_l_5_20)) (LevelN_append s15_l_5_21 (LevelN_append s15_l_5_22 s15_l_5_23))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_5_24 (LevelN_append s15_l_5_25 s15_l_5_26)) (LevelN_append s15_l_5_27 (LevelN_append s15_l_5_28 s15_l_5_29))) (LevelN_append (LevelN_append s15_l_5_30 (LevelN_append s15_l_5_31 s15_l_5_32)) (LevelN_append s15_l_5_33 (LevelN_append s15_l_5_34 s15_l_5_35)))) (LevelN_append (LevelN_append (LevelN_append s15_l_5_36 (LevelN_append s15_l_5_37 s15_l_5_38)) (LevelN_append s15_l_5_39 (LevelN_append s15_l_5_40 s15_l_5_41))) (LevelN_append (LevelN_append s15_l_5_42 (LevelN_append s15_l_5_43 s15_l_5_44)) (LevelN_append (LevelN_append s15_l_5_45 s15_l_5_46) (LevelN_append s15_l_5_47 s15_l_5_48))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 537 = s15_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_0 : List (List Nat) := [[w18,w2,w0,w46,w1,w4],[w109,w2,w0,w46,w1,w4],[w19,w2,w0,w46,w1,w4],[w9,w2,w6,w46,w1,w4],[w9,w2,w0,w59,w1,w4],[w9,w2,w0,w46,w10,w1,w4],[w22,w9,w2,w0,w46,w1,w4],[w9,w126,w2,w0,w1,w4],[w72,w18,w2,w0,w1,w4],[w72,w19,w2,w0,w1,w4],[w72,w9,w2,w6,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_0 : LevelN true s15_T 6 s15_d_6_0 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 226 [14722645506154413077,2238540893430690805,17374414305936298321,6804756178964402641,815657384760399119,8146538214642236245,2239994405942809525,16270444678557200894,13966208910121598144,12731873718860254748,6985134759738400531,5859561493183455409,11176983343475504401,1769025675398810382,12253855748036697247,1293971938002170103,17795300275059252433,16507322049548588369,1518027882997609856,1538030224184858383,16115305900355440977,4044226320]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_1 : List (List Nat) := [[w72,w9,w2,w0,w10,w1,w4],[w22,w72,w9,w2,w0,w1,w4],[w13,w9,w0,w3,w1,w4],[w15,w9,w2,w3,w1,w4],[w34,w9,w2,w0,w3,w1,w4],[w11,w18,w9,w2,w0,w1,w4],[w13,w18,w0,w3,w1,w4],[w13,w2,w0,w3,w1,w4],[w15,w18,w2,w3,w1,w4],[w15,w2,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_1 : LevelN true s15_T 6 s15_d_6_1 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 160 [14241931582885797836,13551864834311762972,3118040089953112805,16536115113452914004,4542853537592317202,1117192549444220659,13599760723139763928,2689263686141677797,12999150718344671812,1286657032691235229,16536228622171330011,5927899114620974352,11049093926529315509,493771272819996]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_2 : List (List Nat) := [[w18,w2,w0,w78,w1,w4],[w144,w18,w2,w0,w1,w4],[w67,w2,w0,w3,w1,w4],[w34,w18,w2,w0,w3,w1,w4],[w34,w2,w0,w3,w1,w4],[w18,w7,w2,w0,w3,w1,w4],[w14,w18,w2,w0,w3,w1,w4],[w18,w5,w2,w0,w3,w1,w4],[w18,w2,w0,w8,w1,w4],[w11,w18,w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_2 : LevelN true s15_T 6 s15_d_6_2 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 150 [5859941055693832629,13050674663217125647,17697828282618117908,13046447989140337970,15344204747471868594,11364080697208037373,5416470831194266553,4563581908697172876,14175996801520589749,13372620211875836863,8355935788532481469,17403020228823159537,13518041438942335298,5447974535481242337,998430161306434895,805738058012]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_3 : List (List Nat) := [[w18,w2,w0,w3,w10,w1,w4],[w22,w18,w2,w0,w3,w1,w4],[w18,w2,w0,w3,w1,w4],[w9,w32,w0,w3,w1,w4],[w9,w2,w39,w3,w1,w4],[w9,w2,w0,w3,w1,w167,w4],[w109,w11,w9,w2,w0,w1,w4],[w32,w2,w0,w3,w1,w4],[w2,w39,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_3 : LevelN true s15_T 6 s15_d_6_3 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 149 [10006651061929597020,3110668910851740949,4767945016544433429,17371883776158868197,6377349144711009617,17960092411845760290,12862011659330869441,5918153330778045360,451594390909138244,1463812952881975449,7368650628516684116,141090352044372]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_4 : List (List Nat) := [[w219,w2,w0,w3,w1,w4],[w11,w100,w2,w0,w1,w4],[w100,w2,w0,w3,w10,w1,w4],[w22,w100,w2,w0,w3,w1,w4],[w38,w9,w2,w3,w1,w4],[w9,w2,w0,w3,w1,w142,w4],[w50,w9,w2,w0,w3,w1,w4],[w38,w19,w2,w3,w1,w4],[w19,w2,w0,w74,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_4 : LevelN true s15_T 6 s15_d_6_4 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 121 [3119669816353699427,13746446129319299477,12036845962882496948,11037793587813880762,4806570931483127701,1238018565657150549,10688476937968316251,3111516061404779794,6561996675625313589,6210273331570128219,2072921496693593759]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_5 : List (List Nat) := [[w112,w19,w2,w0,w1,w4],[w19,w2,w0,w3,w1,w142,w4],[w50,w19,w2,w0,w3,w1,w4],[w50,w2,w0,w3,w1,w4],[w19,w7,w2,w0,w3,w1,w4],[w14,w19,w2,w0,w3,w1,w4],[w19,w2,w6,w3,w1,w4],[w28,w19,w2,w3,w1,w4],[w220,w2,w0,w3,w1,w4],[w173,w2,w6,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_5 : LevelN true s15_T 6 s15_d_6_5 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 176 [17690391218056416081,14004051829043828089,1033469916907451742,3119669816353699427,17029614291304157525,13058362110406436126,889446030204281633,2474906000396989723,14074225702811799893,11760397360986732230,1842269326769001599,3103231636128094613,1061563202532610347,6129647694561476676,3705357702669660385]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_6 : List (List Nat) := [[w14,w9,w7,w0,w3,w1,w4],[w15,w9,w7,w2,w3,w1,w4],[w9,w20,w2,w0,w3,w1,w4],[w25,w9,w2,w0,w3,w1,w4],[w9,w7,w5,w0,w3,w1,w4],[w9,w7,w2,w6,w3,w1,w4],[w9,w7,w2,w6,w3,w4],[w11,w9,w7,w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_6 : LevelN true s15_T 6 s15_d_6_6 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 99 [6921770019329012289,4958978123321054564,1081722696560345893,9665881758009137610,1590124797121422370,17373585600624559654,1592891303130325248,845334330117047281,9001933410472]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_7 : List (List Nat) := [[w14,w9,w2,w39,w3,w1,w4],[w29,w9,w2,w0,w3,w1,w4],[w9,w2,w0,w3,w1,w128,w4],[w14,w9,w2,w6,w3,w1,w4],[w14,w9,w2,w6,w3,w4],[w14,w11,w9,w2,w0,w1,w4],[w9,w2,w0,w3,w1,w24,w4],[w16,w9,w2,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_7 : LevelN true s15_T 6 s15_d_6_7 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 102 [11480893992890557474,10030929802029935497,17592221294859411778,1757074973701234944,1220864408676317313,1746017039106678968,5936861773699288891,10811863257631273362,17326460537608099073,32]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_8 : List (List Nat) := [[w9,w5,w2,w6,w3,w1,w4],[w9,w5,w2,w0,w3,w10,w1],[w30,w9,w2,w0,w3,w1,w4],[w11,w9,w2,w6,w0,w1,w4],[w2,w6,w96,w3,w1,w4],[w9,w6,w36,w3,w1,w4],[w13,w9,w6,w3,w1,w4],[w30,w9,w2,w6,w3,w1,w4],[w9,w2,w6,w8,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_8 : LevelN true s15_T 6 s15_d_6_8 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 153 [10805643048187290437,3446084310547784207,16001084211281486094,9291965101978094360,9587637234293870091,383055166708196725,1518527904435470856,16245035103457596341,1608142219112317428,8645326980133479707,15006841140931993823,1272134436505022968,8817891327373509002,56539186111969]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_9 : List (List Nat) := [[w11,w9,w2,w6,w1,w4],[w9,w2,w6,w3,w10,w1,w4],[w22,w9,w2,w6,w3,w1,w4],[w9,w2,w6,w3,w1,w4],[w9,w2,w0,w3,w1,w105,w4],[w21,w11,w9,w2,w0,w1,w4],[w11,w28,w9,w2,w1,w4],[w28,w9,w2,w3,w10,w1,w4],[w22,w28,w9,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_9 : LevelN true s15_T 6 s15_d_6_9 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 127 [12758945749144637839,14321877924528238768,1117727752103403382,2465919842540105905,1033055110330810931,4690030989677831562,1514769960418896916,8338427586187850581,799401126282607547,13218359206266736907,2480358058363627200,8]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_10 : List (List Nat) := [[w2,w0,w336,w1,w4],[w221,w2,w0,w1,w4],[w67,w2,w0,w3,w10,w1,w4],[w337,w2,w0,w3,w10,w1,w4],[w185,w9,w2,w0,w3,w1,w4],[w22,w9,w2,w0,w3,w10,w1],[w22,w338,w2,w0,w3,w1,w4],[w22,w151,w2,w0,w3,w1,w4],[w151,w2,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_10 : LevelN true s15_T 6 s15_d_6_10 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 117 [1662234469675924081,16258453845354979697,11212589560050357426,3116098463928617739,4256940345728372379,797346312137323441,9638241622788454833,6072350913610251969,1005581522175893332,5959759522054625524,11047779941381115467,3771]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_11 : List (List Nat) := [[w9,w51,w2,w0,w3,w1,w4],[w22,w9,w2,w150,w3,w1,w4],[w22,w9,w2,w97,w3,w1,w4],[w9,w2,w97,w3,w1,w4],[w19,w5,w37,w3,w1,w4],[w20,w5,w0,w37,w3,w1,w4],[w29,w5,w0,w37,w3,w1,w4],[w5,w17,w37,w3,w1],[w5,w0,w23,w3,w1,w4],[w5,w0,w23,w3,w4],[w5,w0,w37,w8,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_11 : LevelN true s15_T 6 s15_d_6_11 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 213 [2487432115555091013,1033055110079152692,7801471940702839432,17978237719325827948,12776957725685920167,16412789739132880117,13416004689844302609,10067794076546053370,4255632470805164111,5697986873789770542,3526353569581430195,1004642525877517439,17704863288890838837,7364283648321149874,17542566439608882767,6862983695647586242,13212350700183297596,8337208675490231219,3979840060345807075,8591731140163680927,3350316513131180859,3667961288467004767,6900342454129846046,28287]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_12 : List (List Nat) := [[w5,w0,w37,w3,w10,w1],[w2,w17,w23,w3,w1,w4],[w2,w17,w23,w3,w4],[w2,w0,w61,w23,w3,w1,w4],[w2,w0,w61,w3,w1,w4],[w104,w2,w0,w23,w3,w1,w4],[w104,w2,w0,w3,w1,w4],[w2,w0,w23,w8,w1,w4],[w11,w2,w0,w23,w1,w4],[w2,w0,w23,w3,w10,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_12 : LevelN true s15_T 6 s15_d_6_12 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 213 [5635610303689079087,3995598110707613744,17513391472258396355,837874697491571504,13407428348472247523,13433741255469408432,2178065514358939824,9165834933493173050,4991458116446879549,4484880661677296427,2579704795416971677,4806665381899149926,4575391403722684819,11772030627803096846,12891335763893647147,8587813956382039600,12930880421162388283,8121011273999098035,17963051204575729975,153039863]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_13 : List (List Nat) := [[w2,w0,w23,w3,w10,w4],[w22,w2,w0,w23,w3,w1,w4],[w22,w2,w0,w23,w3,w4],[w2,w0,w61,w23,w3,w4],[w104,w2,w0,w23,w3,w4],[w2,w0,w23,w8,w4],[w11,w2,w0,w23,w4],[w152,w2,w0,w8,w4],[w152,w11,w2,w0,w4],[w2,w0,w85,w8,w1],[w11,w2,w0,w85,w1],[w2,w0,w85,w3,w10,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_13 : LevelN true s15_T 6 s15_d_6_13 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 313 [3985466551920276363,10613077304931529742,4116064708668673273,4230686219441904910,12939394831220794180,12937491063664225850,3750999995171900264,2178087938648645172,16376278700174555679,3331172382609705840,3350501367263148575,16365643346722320874,13447942789244434289,13189819805715034848,809367788726991731,2175443179162804410,1145918173466239463,8650149037249863328,13218258972294424583,551421636024901808,10914806273625077511,12747190951011591911,8120525720088415092,13218823435047710903,13203273965187763058,837874089794681715,4846832757216190010,825040764064121059,209079]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_14 : List (List Nat) := [[w22,w2,w0,w85,w3,w1],[w2,w0,w339,w85,w1],[w340,w2,w0,w85,w1],[w2,w0,w61,w85,w3,w1],[w222,w2,w0,w85,w3,w1],[w111,w2,w0,w1,w4],[w2,w0,w341,w1,w4],[w2,w0,w61,w3,w10,w1,w4],[w22,w2,w0,w37,w3,w10,w1],[w22,w2,w0,w145,w3,w1,w4],[w2,w0,w145,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_14 : LevelN true s15_T 6 s15_d_6_14 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 226 [15052171472215434923,1025081164981909305,3595855434795208679,16648587411918883614,4283969136644776112,11581582176680637367,4846779980654883299,9580250905487816783,8324045485655878323,16649306784895798027,17550099450689385659,12818122650637494022,8338198590393121392,11581582154126564251,837874705768692235,16839716435883947822,17890918035774501697,10732995531528598541,4770264604347047315,10683430343436612418,5696553884660987027,3641]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_15 : List (List Nat) := [[w7,w2,w0,w3,w243,w4],[w7,w2,w0,w35,w3,w1,w4],[w7,w2,w0,w35,w3,w4],[w14,w2,w0,w35,w3,w1,w4],[w14,w2,w0,w35,w3,w4],[w5,w2,w0,w35,w3,w1,w4],[w5,w0,w35,w3,w1,w4],[w65,w0,w35,w3,w1,w4],[w2,w0,w181,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_15 : LevelN true s15_T 6 s15_d_6_15 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 132 [3323938438064981026,18162770759155561480,3703132373710541248,1967811429175532310,7364248799907135734,10356573641600463138,17294694598229061040,4114951087845187366,16221471967484375833,1974017244281398834,3119669816102039990,48438067]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_16 : List (List Nat) := [[w175,w2,w0,w35,w3,w1,w4],[w175,w2,w0,w3,w1,w4],[w2,w0,w35,w8,w1,w4],[w11,w2,w0,w35,w1,w4],[w2,w0,w35,w3,w10,w1,w4],[w22,w2,w0,w35,w3,w1,w4],[w7,w2,w0,w117,w3,w1,w4],[w14,w2,w0,w117,w3,w1,w4],[w5,w2,w0,w117,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_16 : LevelN true s15_T 6 s15_d_6_16 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 140 [4912220400851727417,4916122382960472754,1663817158724084507,3146461954946429710,3508561642733054890,8915615299297916083,8692144352441726939,5301841705699979754,17727018172871343353,16364703508684086086,10456858343460942912,1979105234328680755,3]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_17 : List (List Nat) := [[w2,w6,w117,w3,w1,w4],[w7,w32,w2,w0,w3,w1,w4],[w14,w12,w7,w0,w3,w1,w4],[w12,w15,w7,w2,w3,w1,w4],[w12,w15,w2,w3,w1,w4],[w12,w20,w2,w0,w3,w1,w4],[w12,w25,w2,w0,w3,w1,w4],[w12,w7,w5,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_17 : LevelN true s15_T 6 s15_d_6_17 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 77 [12917479537299371281,7071810524691970721,13048458369862794267,1950534595470104129,12994015974770435652,5696494121850772289,5786974295453450]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_18 : List (List Nat) := [[w12,w7,w2,w6,w3,w1,w4],[w12,w7,w2,w6,w3,w4],[w11,w12,w7,w2,w0,w1,w4],[w14,w13,w2,w0,w3,w1,w4],[w14,w12,w2,w39,w3,w1,w4],[w12,w2,w39,w3,w1,w4],[w29,w12,w2,w0,w3,w1,w4],[w12,w2,w0,w3,w1,w128,w4],[w14,w12,w5,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_18 : LevelN true s15_T 6 s15_d_6_18 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 94 [1315530851762840130,16456530109454097166,10309101243881370464,12614013786374512805,1536048676743169423,4754099444648151067,4734481793345969940,18010145439775857472,17438464492470012659,282]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_19 : List (List Nat) := [[w14,w12,w2,w6,w3,w1,w4],[w14,w12,w2,w6,w3,w4],[w14,w11,w12,w2,w0,w1,w4],[w12,w38,w2,w3,w1,w4],[w12,w2,w0,w3,w1,w24,w4],[w12,w16,w2,w0,w3,w1,w4],[w12,w5,w2,w6,w3,w1,w4],[w12,w5,w2,w0,w3,w10,w1],[w12,w38,w5,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_19 : LevelN true s15_T 6 s15_d_6_19 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 121 [6265672707190432036,12804164865372664033,13414799498330117729,3097438123364166285,17416339011786555827,11466695784623329309,8366386414519816779,4734137460250613259,6564933722338099679,5257512888985313051,17704603831342535087,3566883845966091143,3691530107933024091,3867103]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_20 : List (List Nat) := [[w12,w20,w5,w0,w3,w1,w4],[w12,w5,w0,w3,w1,w24,w4],[w29,w12,w5,w0,w3,w1,w4],[w12,w16,w5,w0,w3,w1,w4],[w12,w5,w6,w3,w1,w4],[w12,w5,w0,w8,w1],[w12,w5,w0,w3,w10,w1],[w12,w65,w6,w3,w1,w4],[w2,w6,w113,w3,w1,w4],[w12,w30,w2,w6,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_20 : LevelN true s15_T 6 s15_d_6_20 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 170 [134889168858722528,2158840511642889997,16092784173023092720,1287805035054821649,17587083829929052915,2158177892858595658,3834834733975842625,134926960751612383,8859445898891057919,3595905745498820403,4247707936671101745,12614897003736822039,16391681460663708404,14930277250758701425,1287861226994523966,1959362944213250872,1955154992322109747,4661423808699293467,2182587249393725876,1287995537177252319,14691358943691583]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_21 : List (List Nat) := [[w12,w2,w6,w8,w1,w4],[w11,w12,w2,w6,w1,w4],[w12,w2,w6,w3,w10,w1,w4],[w22,w12,w2,w6,w3,w1,w4],[w2,w0,w181,w3,w10,w1,w4],[w185,w12,w2,w0,w3,w1,w4],[w22,w12,w2,w0,w3,w10,w1],[w22,w244,w2,w0,w3,w1,w4],[w244,w2,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_21 : LevelN true s15_T 6 s15_d_6_21 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 90 [3524771404658375194,814768042158383479,16072058492556282675,17694492512102166289,2611611971084759850,1964785172046885939,3108682581566243979,5636698352858647371]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_22 : List (List Nat) := [[w12,w51,w2,w0,w3,w1,w4],[w22,w12,w2,w97,w3,w1,w4],[w12,w2,w97,w3,w1,w4],[w2,w6,w0,w3,w245,w4],[w18,w2,w44,w0,w3,w1,w4],[w15,w2,w44,w0,w3,w1,w4],[w2,w118,w44,w0,w3,w1,w4],[w2,w118,w0,w3,w1,w4],[w146,w2,w44,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_22 : LevelN true s15_T 6 s15_d_6_22 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 85 [1960564756288132132,7053556428940976776,6062487566775619926,7228686096168657024,4629870839993028949,6582902882715784261,4426288352704943]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_23 : List (List Nat) := [[w146,w2,w0,w3,w1,w4],[w2,w44,w6,w0,w3,w1,w4],[w2,w44,w6,w0,w3,w4],[w21,w2,w44,w0,w3,w1,w4],[w21,w2,w44,w0,w3,w4],[w2,w44,w17,w0,w3,w1,w4],[w2,w44,w17,w3,w1,w4],[w57,w2,w44,w3,w1,w4],[w2,w44,w0,w8,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_23 : LevelN true s15_T 6 s15_d_6_23 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 137 [3119669816353695330,17361300421153352086,1519197713805540266,4906182186561328482,4258029277239201797,19177812025304391,883854878735448817,1268138232781738252,11033278469673974779,3132019459238035377,1040889043553483639,59]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_24 : List (List Nat) := [[w11,w2,w44,w0,w1,w4],[w2,w44,w0,w3,w10,w1,w4],[w22,w2,w44,w0,w3,w1,w4],[w19,w2,w64,w0,w3,w1,w4],[w2,w118,w64,w0,w3,w1,w4],[w223,w2,w64,w0,w3,w1,w4],[w114,w2,w0,w3,w1,w4],[w2,w64,w6,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_24 : LevelN true s15_T 6 s15_d_6_24 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 90 [4285298704451869515,11095593071964550971,10851721251462287355,12832217086360402607,12865653090622485946,5416521475851668213,6582971377515178827,398276227312842895,863002961266000]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_25 : List (List Nat) := [[w21,w2,w64,w0,w3,w1,w4],[w2,w64,w17,w0,w3,w1],[w2,w64,w0,w8,w1],[w2,w64,w0,w3,w10,w1],[w13,w42,w0,w3,w1,w4],[w30,w42,w2,w0,w3,w1,w4],[w11,w42,w2,w6,w0,w1,w4],[w42,w32,w0,w3,w1,w4],[w42,w2,w0,w3,w1,w105,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_25 : LevelN true s15_T 6 s15_d_6_25 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 147 [3979805643948301814,6154612094637122015,6454618326878729526,3668066969398236958,17819464681848510695,3539395810416087581,7089244582764996401,4979630400614376027,8005270764340450644,7834979625701784425,5919227125612116208,7863811689887179231,4663289063148624992]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_26 : List (List Nat) := [[w21,w11,w42,w2,w0,w1,w4],[w2,w118,w0,w3,w10,w1,w4],[w22,w42,w2,w0,w3,w10,w1],[w22,w176,w2,w0,w3,w1,w4],[w176,w2,w0,w3,w1,w4],[w7,w2,w39,w0,w3,w1,w4],[w14,w15,w2,w0,w3,w1,w4],[w14,w7,w2,w6,w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_26 : LevelN true s15_T 6 s15_d_6_26 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 75 [2159326609893368287,3292037824940538066,12877273829657653092,13815248938541954228,4928622285007338170,2748625439036669009,17298156960279044379,86]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_27 : List (List Nat) := [[w14,w18,w7,w0,w3,w1,w4],[w14,w7,w0,w33,w3,w1,w4],[w14,w76,w7,w0,w3,w1,w4],[w14,w15,w7,w0,w3,w1,w4],[w14,w7,w6,w0,w3,w4],[w14,w2,w6,w0,w3,w4],[w13,w18,w7,w0,w3,w1,w4],[w13,w7,w2,w0,w3,w1,w4],[w13,w7,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_27 : LevelN true s15_T 6 s15_d_6_27 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 100 [11021602351305776977,5703347198943717999,5739545667544621359,2603398483067568687,6953567179653931524,7142129617916127989,7112888130626541125,12174667950486939157,2160442568225873583,220982763264947]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_28 : List (List Nat) := [[w15,w18,w7,w2,w3,w1,w4],[w15,w7,w2,w0,w3,w1,w4],[w18,w7,w2,w0,w78,w1,w4],[w144,w18,w7,w2,w0,w1,w4],[w67,w7,w2,w0,w3,w1,w4],[w34,w7,w2,w0,w3,w1,w4],[w18,w7,w2,w33,w3,w1,w4],[w18,w2,w33,w3,w1,w4],[w18,w20,w2,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_28 : LevelN true s15_T 6 s15_d_6_28 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 82 [1951508076245479702,11796383115064094475,9941480505424810175,17561627519886843535,16121519002192122909,4746587427820225345,4746536935728189205,16216911591667523350,4321642621721110768,15811937105029755361,32639081085076689]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_29 : List (List Nat) := [[w25,w18,w2,w0,w3,w1,w4],[w18,w7,w0,w3,w1,w98,w4],[w18,w7,w5,w0,w3,w1,w4],[w65,w18,w7,w0,w3,w1,w4],[w18,w7,w2,w0,w8,w1,w4],[w11,w18,w7,w2,w0,w1,w4],[w20,w2,w0,w33,w3,w1,w4],[w25,w2,w0,w33,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_29 : LevelN true s15_T 6 s15_d_6_29 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 58 [1674161463485472243,14131727466092970463,4746514304499396355,12962518564496735155,1260798849823936883,10350310234312668767,12809619361283301148,12849296422653719608,2554]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_30 : List (List Nat) := [[w7,w5,w0,w33,w3,w1,w4],[w7,w2,w6,w33,w3,w1,w4],[w7,w2,w6,w33,w3,w4],[w7,w2,w17,w33,w3,w1,w4],[w21,w7,w2,w0,w3,w4],[w7,w2,w0,w92,w3,w1,w4],[w11,w7,w2,w0,w33,w1,w4],[w94,w7,w0,w3,w1,w4],[w7,w2,w0,w148,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_30 : LevelN true s15_T 6 s15_d_6_30 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 104 [17605097768877243379,6057629922493879581,1964724402065439375,17385334862144200465,16073792501017838877,2361383599253027409,36556855163561569,5899545216144061843,16076910870196985337,3126636487563786833,16072855681787912518,6868516401664892241,2159014170708537401,278]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_31 : List (List Nat) := [[w76,w15,w7,w2,w3,w1,w4],[w76,w15,w2,w3,w1,w4],[w76,w20,w2,w0,w3,w1,w4],[w76,w25,w2,w0,w3,w1,w4],[w76,w7,w5,w0,w3,w1,w4],[w11,w76,w7,w2,w0,w1,w4],[w122,w7,w2,w0,w3,w1,w4],[w7,w2,w87,w0,w3,w1,w4],[w15,w20,w2,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_31 : LevelN true s15_T 6 s15_d_6_31 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 56 [17384384195963666911,17373530664936089117,17318878472507094301,2158274556265235997,3558370415973494870,12344203832401993203,10448833141949030879,9664150522241610180,2518544723]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_32 : List (List Nat) := [[w15,w25,w2,w0,w3,w1,w4],[w15,w7,w0,w3,w1,w98,w4],[w15,w7,w5,w0,w3,w1,w4],[w15,w65,w7,w0,w3,w1,w4],[w15,w7,w2,w6,w3,w1,w4],[w15,w7,w2,w6,w3,w4],[w28,w15,w7,w2,w3,w1,w4],[w15,w7,w2,w17,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_32 : LevelN true s15_T 6 s15_d_6_32 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 64 [7052445109235763461,13863801421208886778,16581687999855992305,5758680408678051939,7052385812970414367,12805941358554248440,2161553957032697329,5837863298357219591,919625363935]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_33 : List (List Nat) := [[w57,w15,w7,w2,w3,w1,w4],[w15,w7,w2,w0,w8,w1,w4],[w11,w15,w7,w2,w0,w1,w4],[w122,w2,w0,w3,w1,w4],[w15,w2,w87,w0,w3,w1,w4],[w2,w87,w0,w3,w1,w4],[w15,w5,w2,w0,w3,w1,w4],[w15,w2,w6,w3,w1,w4],[w28,w15,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_33 : LevelN true s15_T 6 s15_d_6_33 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 136 [9773166822724935153,8860302295298938463,7359006994622968016,6206631764735210834,6421038487442234140,10754666645887586574,8205553209457716057,2158725842771840582,6940928566831398791,10817077246994780592,4925342887464542491,1953244702710030165,13806905549130913148,6133373216948213722,17852062945441684977,136180107]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_34 : List (List Nat) := [[w15,w2,w17,w3,w1,w4],[w57,w15,w2,w3,w1,w4],[w15,w2,w0,w8,w1,w4],[w11,w15,w2,w0,w1,w4],[w15,w2,w0,w3,w10,w1,w4],[w22,w15,w2,w0,w3,w1,w4],[w49,w7,w2,w0,w3,w1,w4],[w16,w20,w7,w2,w0,w3,w4],[w16,w7,w2,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_34 : LevelN true s15_T 6 s15_d_6_34 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 129 [13067640700488553796,2023550124522193121,1088170032864555292,9761583088459335007,2052136383634151007,2166725771297627289,1260019002187139868,10503441786495371128,2160249729852559817,4693137517792992264,5052463882020623637,11222789230448084507,3421505030]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_35 : List (List Nat) := [[w16,w7,w2,w0,w3,w4],[w25,w20,w7,w2,w0,w3,w1],[w25,w20,w2,w0,w3,w1],[w20,w7,w2,w6,w0,w3,w4],[w21,w20,w7,w2,w0,w3,w4],[w67,w20,w2,w0,w3,w1,w4],[w20,w2,w0,w227,w3,w1,w4],[w228,w20,w2,w0,w3,w1,w4],[w49,w20,w2,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_35 : LevelN true s15_T 6 s15_d_6_35 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 63 [1953255357135858528,16094558393644564224,6349495896184829313,12754418426814933760,13781024213647956753,17456479543814836701,6146148911354853405,4639235279196881375,10511392862859395551,0]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_36 : List (List Nat) := [[w49,w2,w0,w3,w1,w4],[w16,w20,w2,w0,w3,w1,w4],[w16,w20,w2,w0,w3,w4],[w20,w2,w6,w0,w3,w1,w4],[w28,w20,w2,w0,w3,w1,w4],[w121,w7,w2,w0,w3,w1,w4],[w25,w7,w5,w2,w0,w3,w1],[w25,w7,w5,w0,w3,w1],[w25,w7,w2,w6,w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_36 : LevelN true s15_T 6 s15_d_6_36 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 101 [4984160198837208133,1809868385443995572,14695261098917093205,13765566654257834752,17921464785666368955,10511206637640856758,10336804108356587602,16070726824716525407,16097586862092891521,17460982450215155089,2159073461214598685,12763369697971396473,36807093009]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_37 : List (List Nat) := [[w21,w25,w7,w2,w0,w3,w4],[w25,w7,w2,w0,w3,w10,w1],[w122,w25,w2,w0,w3,w1,w4],[w25,w2,w0,w230,w3,w1,w4],[w231,w25,w2,w0,w3,w1,w4],[w25,w121,w2,w0,w3,w1,w4],[w121,w2,w0,w3,w1,w4],[w25,w5,w2,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_37 : LevelN true s15_T 6 s15_d_6_37 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 83 [4613575158066442272,12186166273435460063,5445378893117326676,18095402958227840501,13054621520673461712,13372622797011636452,13342916713961861563,28841405932345606,7726200849325316971,171]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_38 : List (List Nat) := [[w25,w2,w6,w0,w3,w1,w4],[w28,w25,w2,w0,w3,w1,w4],[w25,w2,w0,w3,w10,w1],[w120,w7,w0,w3,w1,w4],[w120,w0,w3,w1,w4],[w7,w0,w3,w1,w73],[w38,w7,w2,w0,w3,w1,w4],[w7,w2,w0,w3,w24,w4],[w7,w5,w2,w6,w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_38 : LevelN true s15_T 6 s15_d_6_38 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 152 [5418357752542352182,10572483955951383739,280962633127530603,9834280347019517424,2157523559392347751,8684943399917750249,2343992153775931874,9779036562280013598,135803460493829752,17950820931227214366,17743916594712934685,12682811788298528541,225751856811466529,5259148151161051958,72465]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_39 : List (List Nat) := [[w21,w7,w5,w2,w0,w3,w4],[w7,w5,w2,w17,w0,w3,w1],[w7,w5,w2,w0,w8,w1],[w7,w5,w2,w0,w3,w10,w1],[w19,w7,w5,w0,w3,w1,w4],[w7,w5,w0,w89,w3,w1,w4],[w54,w7,w5,w0,w3,w1,w4],[w38,w7,w5,w0,w3,w1,w4],[w7,w5,w0,w3,w24,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_39 : LevelN true s15_T 6 s15_d_6_39 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 119 [1959544198713729627,43183435426087142,6582871155578843927,2987875631495016817,705392992808478313,2157965151470461407,18018792476277027642,11664054410729773597,11664067543914727158,2159935476262263560,7574474081058103978,11664055449283833947,16069917559807143949,1970081]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_40 : List (List Nat) := [[w16,w7,w5,w0,w3,w1,w4],[w16,w7,w5,w0,w3,w4],[w7,w5,w6,w0,w3,w1,w4],[w7,w5,w6,w0,w3,w4],[w21,w7,w5,w0,w3,w4],[w28,w7,w5,w0,w3,w1,w4],[w7,w5,w17,w0,w3,w1],[w7,w5,w0,w8,w1],[w7,w5,w0,w3,w10,w1],[w65,w7,w6,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_40 : LevelN true s15_T 6 s15_d_6_40 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 236 [12816975287759692393,6569377422507402673,16094558269090410510,12817063262045975473,3412354073085982132,2159390117918318383,7062544452835991435,14275833799871783779,12330281527880384556,11664087868078010847,16091376800314163479,3178357291527288064,410112072695542465,1009705725667967680,12816964171280781791,199776843748225038,17983185702025740767,6133329167765416989,11664153786705637603,4259840793756966388,16076509394151372544,12808764125683251121,16082689946545067702,4187769203477741153,484027680851877649,5412746973911425503,61675973872939287,3011157298822164959,7088819099088920809,16069581359226691682,7090004876917672369,51]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_41 : List (List Nat) := [[w65,w7,w6,w0,w3,w4],[w21,w65,w7,w0,w3,w4],[w7,w6,w0,w36,w3,w1,w4],[w13,w7,w6,w0,w3,w1,w4],[w7,w2,w69,w0,w3,w1,w4],[w30,w7,w2,w0,w3,w1,w4],[w7,w2,w6,w3,w83,w4],[w21,w7,w2,w6,w3,w4],[w7,w2,w6,w17,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_41 : LevelN true s15_T 6 s15_d_6_41 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 121 [3558797406363523840,1165325211531084211,14223807997159792656,1031997611423439647,18270933496779358143,2158093879125324841,153050996841652919,2387471312994704880,2316540018268705307,3837207627284087874,15563650695365]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_42 : List (List Nat) := [[w57,w7,w2,w6,w3,w1,w4],[w7,w2,w6,w0,w8,w1,w4],[w11,w7,w2,w6,w0,w1,w4],[w7,w2,w6,w0,w3,w10,w4],[w22,w7,w2,w6,w0,w3,w4],[w7,w2,w6,w0,w23,w3,w4],[w7,w6,w0,w36,w3,w4],[w13,w7,w6,w0,w3,w4],[w30,w7,w2,w6,w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_42 : LevelN true s15_T 6 s15_d_6_42 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 96 [8822834330981679583,9838990765013310458,14480122556620344251,15051200507569778912,13969991996527545893,1928067422923919897,2157753203340456219,2144240149310070716,16076649032112517394,1004832369349171649,17424159771633589041,1959384400427818269]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_43 : List (List Nat) := [[w7,w2,w6,w17,w3,w4],[w57,w7,w2,w6,w3,w4],[w7,w2,w6,w0,w8,w4],[w11,w7,w2,w6,w0,w4],[w246,w7,w2,w0,w3,w1,w4],[w246,w2,w0,w3,w1,w4],[w7,w2,w6,w0,w3,w1,w4],[w7,w2,w6,w0,w3,w4],[w21,w7,w2,w0,w125,w4],[w21,w7,w2,w0,w135,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_43 : LevelN true s15_T 6 s15_d_6_43 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 229 [12912613837615926272,17492229103487225857,1765887907204942621,5556865597961323201,1027102306392343009,13912395418759663617,17734606479106406530,17492228827333984273,1237513606498736925,12732714090147962668,32052596375943072,10341099398284566384,12837021192078672581,13021228914240013345,9376496763214906466,16456965562023953488,1252477197289275744,12763976575775547692,2164719463564423715,2893000768714379784,549898422946]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_44 : List (List Nat) := [[w21,w7,w2,w0,w8,w4],[w21,w11,w7,w2,w0,w4],[w7,w2,w0,w88,w3,w1,w4],[w28,w7,w2,w17,w3,w1,w4],[w11,w28,w7,w2,w0,w1,w4],[w7,w2,w0,w138,w3,w1,w4],[w225,w7,w2,w0,w3,w1,w4],[w153,w7,w2,w0,w3,w1,w4],[w95,w7,w2,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_44 : LevelN true s15_T 6 s15_d_6_44 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 95 [2199394751031572248,9227508257881360554,11893429099400650766,16087386365205565663,7331594936098447217,13776987095175315935,13779813590588202487,17492507964553011910,16082829727017282845,1953209504055308657,1737812681214547555,246239]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_45 : List (List Nat) := [[w7,w2,w116,w0,w3,w1,w4],[w2,w116,w0,w3,w1,w4],[w68,w7,w2,w0,w3,w1,w4],[w68,w2,w0,w3,w1,w4],[w7,w2,w0,w3,w82,w4],[w7,w2,w40,w0,w3,w1,w4],[w7,w2,w40,w0,w3,w4],[w7,w2,w342,w0,w3,w1,w4],[w7,w2,w97,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_45 : LevelN true s15_T 6 s15_d_6_45 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 152 [13912784885117837844,1597453279054894353,10096491306634580196,9015630430398108127,15122826354016482224,17488927737512531224,5841928140171746589,1309335699745520537,28743442008416580,6996892207521738273,16240231361796362719,12734755815145993280,7697178524473371808,4852174028482416940,2287369938229]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_46 : List (List Nat) := [[w343,w2,w0,w3,w1,w4],[w2,w6,w0,w3,w1,w73],[w2,w186,w0,w3,w1,w4],[w2,w96,w17,w3,w1,w4],[w11,w2,w96,w0,w1,w4],[w2,w186,w96,w3,w1,w4],[w2,w96,w8,w1,w4],[w11,w2,w96,w1,w4],[w187,w2,w8,w1,w4],[w11,w187,w2,w1,w4],[w2,w17,w0,w3,w1,w73],[w344,w2,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_46 : LevelN true s15_T 6 s15_d_6_46 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 325 [13020665478415275073,9376794148551934644,16288981186267578920,1216684511808948338,6125266455538829312,361697703736593195,72446156793206021,4275492008498665829,5448030697820398965,8338316902784711579,11027776220392830779,1158856764253308928,361697704977043024,16149486669341414661,3331387445169110641,4253433741149931648,593921548594737287,16720461333466340984,9273113327541357473,840098040391823544,9255020896824565946,13186707934511456640,16160681553593136051,12819298145628586048,536690555412084]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_47 : List (List Nat) := [[w2,w0,w8,w1,w73],[w2,w0,w345,w1,w4],[w11,w2,w0,w1,w73],[w2,w186,w0,w3,w1,w73],[w2,w0,w346,w1,w73],[w347,w2,w0,w1,w73],[w5,w2,w39,w0,w3,w1,w4],[w2,w348,w0,w3,w1,w4],[w180,w2,w39,w0,w3,w1,w4],[w180,w2,w0,w3,w1,w4],[w2,w39,w17,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_47 : LevelN true s15_T 6 s15_d_6_47 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 257 [16730443220200687847,16718689428585258497,9729916467024720817,9502744755549177607,9259448173123565320,3106930139556706107,8678444433868794743,7025760419076048640,8337208605967126881,8687003881881797152,12819500630485887166,4255462427378038643,9255020411878405047,17443951756546948616,1277082729853664541,5425477820198820709,5845717456517489963,5416468687026969358,6074460753694567243,16798456414283620382,1010251647543493664]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_48 : List (List Nat) := [[w57,w2,w39,w3,w1,w4],[w2,w39,w0,w8,w1,w4],[w11,w2,w39,w0,w1,w4],[w2,w102,w0,w3,w1,w4],[w5,w2,w0,w3,w1,w128],[w14,w38,w2,w0,w3,w1,w4],[w14,w16,w2,w0,w3,w4],[w14,w5,w2,w6,w0,w3,w4],[w14,w5,w2,w17,w0,w3,w1],[w14,w5,w2,w0,w8,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_48 : LevelN true s15_T 6 s15_d_6_48 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 200 [2181238715648049169,9800263872633962649,16720054140573288491,17993210596950966273,15815437424938431757,12069849929713947639,1969228920243358096,10755198628479576866,6566844226454324489,40533150607223593,5970961601509392825,409927625975210416,17704127007023682015,12805338117645017117,12905969291452151313,704539260763180129,8175634274620174595,31944926983]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_49 : List (List Nat) := [[w14,w30,w2,w6,w0,w3,w4],[w14,w2,w6,w17,w3,w4],[w14,w57,w2,w6,w3,w4],[w14,w2,w6,w0,w8,w4],[w14,w11,w2,w6,w0,w4],[w14,w153,w2,w0,w3,w1,w4],[w349,w2,w0,w3,w1,w4],[w14,w2,w40,w0,w3,w4],[w247,w2,w0,w3,w1,w4],[w90,w2,w6,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_49 : LevelN true s15_T 6 s15_d_6_49 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 216 [158206645089870627,9807434950228250894,1153204087719857665,9331880644941742081,9230269374093888138,198171925083062334,5827593106493180545,2308238497442920588,1950271608928285211,3119669815637316673,16145692293859468804,16186131374019710993,5959761380788807265,1579675307881074251,3118254571910141265,7305213822604731748,17379636346138988901,4877]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_50 : List (List Nat) := [[w11,w90,w2,w0,w1,w4],[w90,w2,w0,w3,w10,w1,w4],[w22,w90,w2,w0,w3,w1,w4],[w247,w2,w84,w0,w3,w1,w4],[w350,w2,w0,w3,w1,w4],[w20,w2,w84,w0,w3,w1,w4],[w2,w84,w6,w0,w3,w1,w4],[w2,w84,w17,w0,w3,w1],[w2,w84,w0,w8,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_50 : LevelN true s15_T 6 s15_d_6_50 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 147 [8769831963188108107,1004736729651310775,13919768501497731331,5236931363224225157,6168056158890301243,11056259660545477419,16094646329830101334,2618055180865728465,1253858171277024093,1979050678359035462,12572211325502087647,18239005969373164001,8568494415633152]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_51 : List (List Nat) := [[w2,w84,w0,w3,w10,w1],[w31,w19,w5,w0,w3,w1,w4],[w31,w20,w5,w0,w3,w1,w4],[w31,w5,w6,w0,w3,w1,w4],[w31,w5,w17,w0,w3,w1],[w31,w5,w0,w8,w1],[w31,w5,w0,w3,w10,w1],[w13,w31,w0,w3,w1,w4],[w30,w31,w2,w0,w3,w1,w4],[w11,w31,w2,w6,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_51 : LevelN true s15_T 6 s15_d_6_51 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 155 [13371302929590388377,4265720144975036853,6574725425507897623,122246030475576163,3680306638025511195,16076574137167275697,14476600483379262945,6557309355784871449,10822994460246282727,13092562673648831382,5628926006208263937,1216498701839717659,16096915406078796255,17346659649596777697,472949140524]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_52 : List (List Nat) := [[w95,w31,w2,w0,w3,w1,w4],[w19,w5,w2,w0,w74,w1,w4],[w112,w19,w5,w2,w0,w1,w4],[w67,w5,w2,w0,w3,w1,w4],[w50,w5,w2,w0,w3,w1,w4],[w19,w2,w89,w3,w1,w4],[w19,w20,w2,w0,w3,w1,w4],[w19,w2,w0,w3,w1,w24,w4],[w29,w19,w2,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_52 : LevelN true s15_T 6 s15_d_6_52 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 99 [16275736245037317830,1722360709987294977,4295904051978625503,13671379605233131425,5544035856710333373,2160181768494460964,16275971798529597390,16073098528886223678,3598902988777789665,12114102786690516270,17428688457147932499,3521554684888167858,11093831819534999035,428368652092432168]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_53 : List (List Nat) := [[w16,w19,w2,w0,w3,w1,w4],[w19,w5,w2,w6,w3,w1,w4],[w28,w19,w5,w2,w3,w1,w4],[w19,w5,w2,w0,w8,w1],[w19,w5,w2,w0,w3,w10,w1],[w20,w2,w0,w89,w3,w1,w4],[w29,w2,w0,w89,w3,w1,w4],[w5,w2,w17,w89,w3,w1],[w5,w2,w0,w127,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_53 : LevelN true s15_T 6 s15_d_6_53 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 113 [428984593192251871,12799245466311007728,16094597459962093397,3761450635600196257,1865017398662148321,16275727908909169629,17650133680279196477,2157471827703717661,18243855106253578554,16110204822064468194,17919574396303104497,16074722676240001945,2158278781773747361,17321789039578907679,13960206843075101]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_54 : List (List Nat) := [[w5,w2,w0,w89,w3,w10,w1],[w5,w2,w0,w3,w351,w4],[w5,w2,w0,w62,w3,w1,w4],[w5,w2,w0,w62,w3,w4],[w54,w38,w2,w3,w1,w4],[w54,w20,w2,w0,w3,w1,w4],[w54,w2,w0,w3,w1,w24,w4],[w29,w54,w2,w0,w3,w1,w4],[w54,w16,w2,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_54 : LevelN true s15_T 6 s15_d_6_54 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 131 [16180258075420341681,1162502696371176496,1157671601017062192,2161307666191897056,2159119079442603983,4747918936250626410,207111835370053428,16072838686361410801,3675745656307388930,3544598848348238129,302656166103827502,17460506285204959316,17726976510362898205,12977125483264372781,18298652128217875501,11542150093258895133]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_55 : List (List Nat) := [[w54,w5,w2,w6,w3,w1,w4],[w54,w5,w2,w0,w3,w10,w1],[w5,w2,w75,w0,w3,w1,w4],[w38,w20,w2,w0,w3,w1,w4],[w29,w38,w2,w0,w3,w1,w4],[w38,w5,w2,w17,w3,w1],[w38,w5,w2,w0,w8,w1],[w38,w5,w2,w0,w3,w10,w1],[w352,w2,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_55 : LevelN true s15_T 6 s15_d_6_55 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 122 [17726976666747209413,12739330371505725485,3474530269853245185,6943243581729161026,3313245110540960223,16071642685511950272,11032432481833711873,13376217826638094107,8168290965530055473,6571807584796653329,3544843277531419411,1182530983878005679,3122570513002201567,1969930592081103691,15054094]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_56 : List (List Nat) := [[w38,w2,w0,w3,w1,w353,w4],[w38,w2,w75,w0,w3,w1,w4],[w2,w75,w0,w3,w1,w4],[w49,w5,w2,w0,w3,w1,w4],[w25,w20,w5,w2,w0,w3,w1],[w20,w2,w0,w3,w24,w4],[w20,w5,w2,w17,w0,w3,w1],[w20,w5,w2,w0,w8,w3,w1],[w20,w5,w2,w0,w8,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_56 : LevelN true s15_T 6 s15_d_6_56 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 115 [289736978465796688,12877273841430116340,13069368739245503668,3311713287717265903,134836538264706896,3311746657731604924,18303437288405450497,5311883178414381,12905965098151984462,8337209042698303665,3805310816932928797,6582982539540966899,895941112212152064,17731480767860399963,9308364156286234925,594655]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_57 : List (List Nat) := [[w20,w5,w2,w0,w3,w10,w1],[w5,w2,w6,w0,w3,w24,w4],[w5,w2,w47,w0,w3,w1,w4],[w5,w2,w47,w3,w1,w4],[w354,w5,w2,w3,w1,w4],[w5,w2,w17,w0,w3,w1,w24],[w5,w2,w0,w8,w1,w24],[w5,w2,w0,w3,w10,w24],[w2,w6,w0,w3,w24,w4],[w2,w47,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_57 : LevelN true s15_T 6 s15_d_6_57 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 237 [16114211466881906178,18091768245239280625,15072971538904117277,16094551451220447967,2157243872516134658,13042689700469117386,9233187770236677621,6562358140277031456,4395990093125000688,63968769925590512,1162502696370963203,16094557877762593760,1359860318258437793,17428650135448007101,14335058017604974004,16094476513712298752,10416843126013801744,17378811387022083991,8102099987340602864,6565688755058184415,8024013423832990431,17743986870626229766,2531973097366438445,2612800268032728862,6212240757609340932,5425477515792947995,16322598700679570475,8409169]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_58 : List (List Nat) := [[w2,w47,w3,w1,w4],[w5,w2,w102,w0,w3,w1,w4],[w29,w16,w2,w0,w3,w4],[w29,w5,w2,w17,w0,w3,w1],[w29,w5,w2,w0,w8,w1],[w93,w5,w2,w0,w3,w1,w4],[w16,w5,w2,w6,w0,w3,w4],[w21,w16,w5,w2,w0,w3,w4],[w16,w5,w2,w17,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_58 : LevelN true s15_T 6 s15_d_6_58 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 141 [2351405817188692405,361728503702478878,6186614508814762466,16130598790316491487,6559249723924001553,27635058059907807,12905969286770712411,3489000012800916145,16077295475789802992,12684844913300207089,15051097288132464389,13068066728467243091,17523550280336743925,207023874592923397,2512864511751499258,2512975804037737980,1806838384354864639,14932561930629618486,12725751]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_59 : List (List Nat) := [[w16,w5,w2,w0,w8,w1],[w16,w5,w2,w0,w3,w10,w1],[w16,w5,w2,w0,w3,w10],[w16,w2,w0,w233,w3,w1,w4],[w16,w93,w2,w0,w3,w1,w4],[w93,w2,w0,w3,w1,w4],[w16,w2,w6,w0,w3,w1,w4],[w16,w2,w6,w0,w3,w4],[w21,w16,w2,w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_59 : LevelN true s15_T 6 s15_d_6_59 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 153 [17525117447269093600,483494137572065837,12635699434521425328,2157419794377274806,1382038986890632011,410304612638744722,9303862549543475982,16092587575154822912,1096333718129013554,6140206481174169076,14142757669867664683,3311582905149528414,6072263030978174803,5030292111977569108,3665723608307621646,9452482990789881892,2157804364989280991,1006836951038099568,3310342736000736656,37676493689027]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_60 : List (List Nat) := [[w28,w16,w2,w0,w3,w1,w4],[w2,w6,w0,w103,w3,w1,w4],[w2,w0,w103,w3,w1,w4],[w53,w5,w2,w0,w3,w1,w4],[w53,w2,w6,w0,w3,w1,w4],[w53,w2,w0,w3,w1,w4],[w5,w6,w0,w36,w3,w1,w4],[w13,w5,w2,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_60 : LevelN true s15_T 6 s15_d_6_60 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 131 [16090572977121611460,4763431661157086514,13095960700136765979,6582955464566675093,12805336509467338162,13021232210331743669,6586826262771409474,17416470160926236507,6558417505413472557,18280359083756175938,5425477610836268077,4684551902244762667,12805107992491045300,3310398455850843569,16073401715409017715,4768733358829974338,18363103]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_61 : List (List Nat) := [[w13,w5,w6,w0,w3,w1,w4],[w13,w5,w0,w3,w1,w4],[w5,w2,w69,w0,w3,w1],[w5,w2,w6,w17,w3,w1],[w5,w2,w6,w0,w8,w1],[w5,w2,w6,w0,w3,w10,w1],[w248,w5,w2,w0,w3,w1,w4],[w248,w2,w0,w3,w1,w4],[w355,w2,w0,w3,w1,w4],[w130,w5,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_61 : LevelN true s15_T 6 s15_d_6_61 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 231 [1016567966426542949,3919555069811639007,13185356382397370803,17740487769814930143,3313999630790927149,13114723338217697620,1974775390231993185,3708432934830814747,18235883324564003584,1959929713697866285,11032442271369245151,3311751902155444531,3310340446812592900,4818595514350231521,16247565869013806580,8070764657021492720,3310448092638295825,16498447812797898739,4789681253888479,153169989714269253,13061662970321318657,3934281448675390642,10405060342970376206,1009651987186926617,503382275]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_62 : List (List Nat) := [[w5,w2,w0,w3,w1,w188],[w2,w356,w0,w3,w1,w4],[w129,w5,w2,w0,w3,w1,w4],[w129,w2,w0,w3,w1,w4],[w32,w5,w2,w0,w3,w1,w4],[w32,w5,w0,w3,w1,w4],[w5,w2,w0,w3,w1,w105],[w21,w5,w2,w0,w8,w1],[w2,w178,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_62 : LevelN true s15_T 6 s15_d_6_62 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 232 [3895127839750177792,1051442697497239555,5425477817033143958,2368923544299257899,523226669254712064,4612447656566146128,121843596744908558,1207859642933352734,6132663551029995809,1160536730498888224,17357441771646496240,27025128867365677,40691237539393542,17366134152275816539,41708809782068269,3680335829492949111,3459063644097020129,16077341821660008704,5416515624746295217,2177096129537846091,4003680432433]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_63 : List (List Nat) := [[w147,w5,w2,w0,w3,w1,w4],[w147,w2,w0,w3,w1,w4],[w5,w2,w0,w88,w3,w1],[w28,w5,w2,w17,w3,w1],[w28,w5,w2,w0,w3,w10,w1],[w95,w5,w2,w0,w3,w1],[w5,w2,w69,w0,w3,w10,w1],[w182,w5,w2,w0,w3,w1],[w149,w5,w2,w0,w3,w10,w1],[w249,w2,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_63 : LevelN true s15_T 6 s15_d_6_63 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 175 [5425477817036116276,1250858179789727019,1028584332722123539,3702870607343123110,6571235064062680566,3765011156793438515,8044605356377906675,3905565370875614013,13969940644676204950,10017025416413191667,64739326298964703,3310392675848450480,12682611955756708643,554432324059256568,1030007878491105621,1518200816569332405,2993]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_64 : List (List Nat) := [[w250,w2,w6,w3,w1,w4],[w2,w6,w0,w3,w251,w4],[w2,w357,w0,w3,w1,w4],[w249,w108,w2,w0,w3,w1,w4],[w252,w108,w2,w0,w3,w1,w4],[w252,w2,w0,w3,w1,w4],[w108,w2,w6,w0,w3,w1,w4],[w108,w2,w6,w0,w3,w4],[w21,w108,w2,w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_64 : LevelN true s15_T 6 s15_d_6_64 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 186 [2704990289359422804,6141535598136399186,16288981517621881939,9224535631542229122,13020665328929493024,5920070329654723252,5843204892746203264,12877289308141211748,1233028993786229940,4818681478778044693,2428637983463837710,12948886875743039840,459651665217262273,1307242505107618561,224]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_65 : List (List Nat) := [[w2,w0,w232,w3,w1,w4],[w13,w65,w0,w3,w1,w4],[w358,w2,w0,w3,w1,w4],[w65,w32,w0,w3,w1,w4],[w34,w2,w6,w0,w3,w1,w4],[w18,w0,w36,w3,w1,w4],[w30,w18,w2,w0,w3,w1,w4],[w238,w18,w2,w6,w3,w1,w4],[w18,w2,w6,w3,w1,w83,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_65 : LevelN true s15_T 6 s15_d_6_65 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 131 [1964205044406391189,10499129067993084593,6454562481659125177,3292653725601959445,7112508391163187865,1307544588148868676,11841381111225196128,16072889532636140043,12949279590635688018,1247883312577449555,2157605911730184533,1876652141295046583,6137827146601701553]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_66 : List (List Nat) := [[w57,w18,w2,w6,w3,w1,w4],[w18,w2,w6,w0,w8,w1,w4],[w11,w18,w2,w6,w0,w1,w4],[w18,w2,w6,w0,w3,w4,w91],[w63,w18,w2,w6,w0,w3,w4],[w30,w2,w0,w36,w3,w1,w4],[w2,w6,w0,w52,w3,w1,w4],[w2,w6,w0,w52,w3,w1],[w11,w2,w6,w0,w36,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_66 : LevelN true s15_T 6 s15_d_6_66 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 117 [1270210211758887647,17379128901688597495,2679063074241746221,11902442163817402927,3895041729784140511,5971597539961868511,10167728413719780124,18325955082041900559,1971199891828227101,1378306071178597087,1252808863996924639,14708182171081643542,2751120710065789713,1275329150872433591,6209888166702624241,9364994829477666571,3310157868220400095,245]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_67 : List (List Nat) := [[w2,w6,w0,w36,w3,w4,w91],[w63,w2,w6,w0,w36,w3,w4],[w13,w66,w0,w3,w1,w4],[w13,w30,w2,w0,w3,w1,w4],[w13,w2,w6,w3,w1,w83,w4],[w13,w57,w2,w6,w3,w1,w4],[w13,w2,w6,w0,w8,w1,w4],[w11,w13,w2,w6,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_67 : LevelN true s15_T 6 s15_d_6_67 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 82 [6980440001178629759,3310856207929322993,4818803198663786902,1006010117536288243,1526145345114922803,17417159141523542357,15845402905258477101,17456504307843794576,3310553507424372525,8277395310574109735,17371220124029951476,723820892021378981,8153427505705519]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_68 : List (List Nat) := [[w53,w13,w2,w0,w3,w1,w4],[w2,w0,w224,w3,w1,w4],[w13,w2,w0,w8,w1,w4],[w11,w13,w2,w0,w1,w4],[w13,w2,w0,w3,w10,w1,w4],[w22,w13,w2,w0,w3,w1,w4],[w2,w183,w6,w0,w3,w1,w4],[w30,w66,w2,w0,w3,w1,w4],[w11,w66,w2,w6,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_68 : LevelN true s15_T 6 s15_d_6_68 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 123 [1953177003414138361,4991411271606279061,15788272718233422635,3103309479069953806,13326681105661405050,5466013241595386641,12839500564972391323,15823919608309524363,15811608312322390031,16076565974650717403,16097398745534244418,1033733500689800034,8587789520972754417,55782586298060731]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_69 : List (List Nat) := [[w66,w2,w6,w0,w3,w4,w91],[w63,w66,w2,w6,w0,w3,w4],[w32,w2,w6,w3,w1,w4],[w30,w2,w69,w0,w3,w1],[w119,w2,w0,w3,w1,w4],[w56,w2,w6,w0,w3,w1,w4],[w30,w2,w6,w17,w3,w1],[w30,w2,w6,w0,w3,w10,w1],[w53,w30,w2,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_69 : LevelN true s15_T 6 s15_d_6_69 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 119 [18258401610997772511,85813655030044461,2842580494530802399,1016406425472771138,122072318583243234,6071104295866675893,11086514707258624811,2006629005269882139,816392906345225179,16266829092310872602,12917537708564753904,5284183498349564343,16124907506937245925,29208898]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_70 : List (List Nat) := [[w30,w2,w235,w0,w3,w1,w4],[w236,w30,w2,w0,w3,w1,w4],[w30,w56,w2,w0,w3,w1,w4],[w56,w2,w0,w3,w1,w4],[w30,w2,w17,w0,w3,w1],[w30,w2,w0,w3,w10,w1],[w130,w2,w6,w3,w1,w4],[w106,w2,w6,w3,w1,w4],[w106,w2,w3,w1,w4],[w153,w2,w6,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_70 : LevelN true s15_T 6 s15_d_6_70 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 188 [16208522892469367519,2122004035079712909,16658249266524073462,3312641686083858459,5801444523841542932,2895235000490450731,12748487220232530731,1998252629817012657,5828600819253743643,13331643217208365886,4903862565359650194,17365895700889939441,595601180131333933,16477057263487447775,17376908201771790337,584909719771184157,12144633891685499615,2162258509614154212,12922267830921503202,12804037490134131505,24113]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_71 : List (List Nat) := [[w184,w2,w6,w3,w1,w4],[w2,w6,w3,w82,w4],[w51,w2,w6,w0,w3,w1,w4],[w11,w130,w2,w0,w1,w4],[w11,w2,w0,w1,w188],[w32,w2,w0,w125,w1,w4],[w32,w2,w0,w135,w1,w4],[w129,w32,w2,w0,w3,w1,w4],[w359,w2,w0,w3,w1,w4],[w28,w32,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_71 : LevelN true s15_T 6 s15_d_6_71 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 237 [2387341085804200260,1202655951060066642,8443672292885796545,9430302911046823409,16144923664861634087,3697985295863135777,13020565327672644934,552266130482312368,49548987393968008,1012052122296536587,612502374282144299,11581581536438258478,9562472807294730368,2449996166228476386,3136804795090862600,2449996166228476386,11034294914370373896,2477741433192531026,11592879049409233334,549791466570]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_72 : List (List Nat) := [[w32,w2,w0,w8,w1,w4],[w11,w32,w2,w0,w1,w4],[w360,w2,w0,w3,w1,w4],[w2,w17,w0,w3,w1,w105],[w2,w0,w139,w1,w4],[w174,w2,w0,w1,w4],[w11,w94,w2,w0,w1,w4],[w94,w2,w0,w3,w10,w1,w4],[w22,w94,w2,w0,w3,w1,w4],[w2,w0,w88,w8,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_72 : LevelN true s15_T 6 s15_d_6_72 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 236 [8838080657576391048,595283298437106064,2200488602640600704,2236477545775933371,4923034590921235957,11026538544997118645,13056868264490181968,401430773260936449,16081933886830974217,9358642950698862033,1045092442397379210,805751938723407947,13294673381280160523,9803810680678888946,9226469017524929760,11579293451170827136,7780711184592255866,7001363426304897201,2175574978373480891,11869883050005369322,32124931]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_73 : List (List Nat) := [[w2,w0,w88,w3,w10,w1],[w28,w51,w2,w0,w3,w1,w4],[w50,w2,w17,w0,w3,w1,w4],[w2,w0,w361,w3,w1,w4],[w2,w362,w17,w0,w3,w1,w4],[w363,w2,w0,w3,w1,w4],[w179,w2,w0,w3,w1,w4],[w141,w2,w0,w3,w1,w4],[w141,w2,w0,w3,w82,w4],[w2,w0,w364,w82,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_73 : LevelN true s15_T 6 s15_d_6_73 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 202 [3140205226355539311,13497204523201564745,173813956136329131,3682567226786731093,10440235963558610245,5917981996224949817,442024241700975940,9287038167419138201,5959586886556341040,17785241655651331174,12877273829082365469,689157456858887348,2847083247279596049,151583763683483778,9430292428904075550,11664356183078608423,2318969675324842526,30]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_74 : List (List Nat) := [[w365,w2,w0,w82,w4],[w68,w2,w40,w0,w3,w1,w4],[w107,w2,w40,w0,w3,w1,w4],[w107,w2,w0,w3,w1,w4],[w68,w2,w40,w0,w3,w4],[w107,w2,w40,w0,w3,w4],[w49,w2,w0,w3,w10,w1,w4],[w16,w20,w2,w0,w3,w10,w4],[w25,w20,w2,w0,w3,w10,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_74 : LevelN true s15_T 6 s15_d_6_74 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 134 [12819508995010765544,810122229435120288,1876622207134900410,10168551815693278705,4909360228558773745,4906215783194210994,15798090733021010395,17417722071499020495,18059731424498285296,10155932182133135405,14918505757542985201,15825843403830070808,13062368828985432832,185455728210927455,11054022800]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_75 : List (List Nat) := [[w20,w2,w69,w0,w3,w1,w4],[w149,w20,w2,w0,w3,w1,w4],[w2,w239,w0,w3,w1,w4],[w366,w2,w0,w3,w10,w1,w4],[w119,w2,w0,w3,w10,w1,w4],[w30,w2,w69,w0,w3,w10,w1],[w367,w2,w0,w3,w1,w4],[w177,w2,w0,w3,w10,w1,w4],[w51,w2,w0,w3,w10,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_75 : LevelN true s15_T 6 s15_d_6_75 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 110 [18108340282013738037,17648466529242549076,3122431964700023085,17656807668782418763,6077708912424925485,2007472086209413457,4676202075189428959,10377489996059454292,18002841569972999433,137679558310746141,131616]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_76 : List (List Nat) := [[w22,w368,w2,w0,w3,w1,w4],[w51,w2,w0,w150,w3,w1,w4],[w51,w2,w97,w0,w3,w1,w4],[w22,w81,w2,w0,w3,w1,w4],[w151,w51,w2,w0,w3,w1,w4],[w51,w2,w0,w241,w3,w1,w4],[w242,w51,w2,w0,w3,w1,w4],[w81,w51,w2,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_76 : LevelN true s15_T 6 s15_d_6_76 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 50 [4925195578558731282,13057698226479751163,5016154907139976698,17688219555336721119,5803220115123370285,3311633996160799455,153]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6_77 : List (List Nat) := [[w81,w2,w0,w3,w1,w4],[w22,w240,w2,w0,w3,w1,w4],[w22,w123,w2,w0,w3,w1,w4],[w123,w2,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6_77 : LevelN true s15_T 6 s15_d_6_77 := levelStep_fast (nl := 537) (nx := s15_x_5) (decHints s15_P 67 [2750374783661450306,6526524118442546530,1540548701592235509,7578979504994226911,2606259595582390869,10583207701693193026,15842286742075416059]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_6 : List (List Nat) := ((((((s15_d_6_0 ++ s15_d_6_1) ++ (s15_d_6_2 ++ s15_d_6_3)) ++ ((s15_d_6_4 ++ s15_d_6_5) ++ (s15_d_6_6 ++ (s15_d_6_7 ++ s15_d_6_8)))) ++ (((s15_d_6_9 ++ s15_d_6_10) ++ (s15_d_6_11 ++ (s15_d_6_12 ++ s15_d_6_13))) ++ ((s15_d_6_14 ++ s15_d_6_15) ++ (s15_d_6_16 ++ (s15_d_6_17 ++ s15_d_6_18))))) ++ ((((s15_d_6_19 ++ s15_d_6_20) ++ (s15_d_6_21 ++ (s15_d_6_22 ++ s15_d_6_23))) ++ ((s15_d_6_24 ++ s15_d_6_25) ++ (s15_d_6_26 ++ (s15_d_6_27 ++ s15_d_6_28)))) ++ (((s15_d_6_29 ++ s15_d_6_30) ++ (s15_d_6_31 ++ (s15_d_6_32 ++ s15_d_6_33))) ++ ((s15_d_6_34 ++ s15_d_6_35) ++ (s15_d_6_36 ++ (s15_d_6_37 ++ s15_d_6_38)))))) ++ (((((s15_d_6_39 ++ s15_d_6_40) ++ (s15_d_6_41 ++ s15_d_6_42)) ++ ((s15_d_6_43 ++ s15_d_6_44) ++ (s15_d_6_45 ++ (s15_d_6_46 ++ s15_d_6_47)))) ++ (((s15_d_6_48 ++ s15_d_6_49) ++ (s15_d_6_50 ++ (s15_d_6_51 ++ s15_d_6_52))) ++ ((s15_d_6_53 ++ s15_d_6_54) ++ (s15_d_6_55 ++ (s15_d_6_56 ++ s15_d_6_57))))) ++ ((((s15_d_6_58 ++ s15_d_6_59) ++ (s15_d_6_60 ++ (s15_d_6_61 ++ s15_d_6_62))) ++ ((s15_d_6_63 ++ s15_d_6_64) ++ (s15_d_6_65 ++ (s15_d_6_66 ++ s15_d_6_67)))) ++ (((s15_d_6_68 ++ s15_d_6_69) ++ (s15_d_6_70 ++ (s15_d_6_71 ++ s15_d_6_72))) ++ ((s15_d_6_73 ++ s15_d_6_74) ++ (s15_d_6_75 ++ (s15_d_6_76 ++ s15_d_6_77)))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_6_0 s15_l_6_1) (LevelN_append s15_l_6_2 s15_l_6_3)) (LevelN_append (LevelN_append s15_l_6_4 s15_l_6_5) (LevelN_append s15_l_6_6 (LevelN_append s15_l_6_7 s15_l_6_8)))) (LevelN_append (LevelN_append (LevelN_append s15_l_6_9 s15_l_6_10) (LevelN_append s15_l_6_11 (LevelN_append s15_l_6_12 s15_l_6_13))) (LevelN_append (LevelN_append s15_l_6_14 s15_l_6_15) (LevelN_append s15_l_6_16 (LevelN_append s15_l_6_17 s15_l_6_18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_6_19 s15_l_6_20) (LevelN_append s15_l_6_21 (LevelN_append s15_l_6_22 s15_l_6_23))) (LevelN_append (LevelN_append s15_l_6_24 s15_l_6_25) (LevelN_append s15_l_6_26 (LevelN_append s15_l_6_27 s15_l_6_28)))) (LevelN_append (LevelN_append (LevelN_append s15_l_6_29 s15_l_6_30) (LevelN_append s15_l_6_31 (LevelN_append s15_l_6_32 s15_l_6_33))) (LevelN_append (LevelN_append s15_l_6_34 s15_l_6_35) (LevelN_append s15_l_6_36 (LevelN_append s15_l_6_37 s15_l_6_38)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_6_39 s15_l_6_40) (LevelN_append s15_l_6_41 s15_l_6_42)) (LevelN_append (LevelN_append s15_l_6_43 s15_l_6_44) (LevelN_append s15_l_6_45 (LevelN_append s15_l_6_46 s15_l_6_47)))) (LevelN_append (LevelN_append (LevelN_append s15_l_6_48 s15_l_6_49) (LevelN_append s15_l_6_50 (LevelN_append s15_l_6_51 s15_l_6_52))) (LevelN_append (LevelN_append s15_l_6_53 s15_l_6_54) (LevelN_append s15_l_6_55 (LevelN_append s15_l_6_56 s15_l_6_57))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_6_58 s15_l_6_59) (LevelN_append s15_l_6_60 (LevelN_append s15_l_6_61 s15_l_6_62))) (LevelN_append (LevelN_append s15_l_6_63 s15_l_6_64) (LevelN_append s15_l_6_65 (LevelN_append s15_l_6_66 s15_l_6_67)))) (LevelN_append (LevelN_append (LevelN_append s15_l_6_68 s15_l_6_69) (LevelN_append s15_l_6_70 (LevelN_append s15_l_6_71 s15_l_6_72))) (LevelN_append (LevelN_append s15_l_6_73 s15_l_6_74) (LevelN_append s15_l_6_75 (LevelN_append s15_l_6_76 s15_l_6_77)))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_x_6 := toC16 s15_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_6 : 717 = s15_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_7_0 : List (List Nat) := [[w9,w2,w0,w46,w1,w4],[w72,w9,w2,w0,w1,w4],[w18,w9,w2,w0,w3,w1,w4],[w18,w2,w0,w3,w1,w4],[w2,w0,w3,w1,w200,w4],[w109,w9,w2,w0,w3,w1,w4],[w109,w2,w0,w3,w1,w4],[w100,w2,w0,w3,w1,w4],[w19,w9,w2,w0,w3,w1,w4],[w19,w2,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_7_0 : LevelN true s15_T 7 s15_d_7_0 := levelStep_fast (nl := 717) (nx := s15_x_6) (decHints s15_P 579 [17666229441073057291,1230033626644943155,4274163108742765765,12770822820259892027,847227633869863699,797331796201377973,14757855146420195825,6315487538989584636,5830579257685251863,17434860797542135159,1680100458126596529,5883284613414459159,6182819950288304730,17344860933929890130,1582721927403230501,1251471922906993125,6850289841802121557,13113714612526707123,17387083921437480178,6466039114325764898,945216136002098681,1519150897470476529,15344279537333900565,3670574248872343025,2387444493438663611,2443235809573610542,16151076100358164001,9561752395468975649,14218472230175514670,17344862033439617368,1541345105826764069,5919234614846493157,2827997912918983953,5413937136462365682,2971850954999378507,2162257916823949353,16725841595477427589,1590920852450435586,12775327519131178004,1260754016088408338,9218002657537366014,816650121054098770,6503008193238880863,6129945915409380177,1014806579470791153,16961388588127293925,6103704192013955765,8790961786850898251,879624787717648978,12966271185364734179,6008352986761477297,17416279513602785523,12912080386232791821,12]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_7_1 : List (List Nat) := [[w173,w2,w0,w3,w1,w4],[w9,w7,w2,w0,w3,w1,w4],[w14,w9,w2,w0,w3,w1,w4],[w9,w5,w2,w0,w3,w1,w4],[w9,w2,w6,w0,w3,w1,w4],[w9,w2,w6,w3,w1,w4],[w21,w9,w2,w0,w3,w1,w4],[w28,w9,w2,w3,w1,w4],[w9,w2,w17,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_7_1 : LevelN true s15_T 7 s15_d_7_1 := levelStep_fast (nl := 717) (nx := s15_x_6) (decHints s15_P 631 [7031125489176646467,1492012078996335377,14632692104713789739,1373056075704447281,1374496398627057427,962841493795582782,8135211853599216780,1301780840874496945,1540529109051837970,8120191553350529252,1612682781172830054,4568885776496004966,4910121121621151261,17358022370409601295,4568462776305055095,14932554340013306686,1013558513420932026,16578020780790516543,13085192093788225296,7161641815770746044,4896212224694268278,1541090963284078848,17801334550045241572,7146755554927083296,1661284345208268831,7549533038911146865,15855860669629998437,5787430228252150357,1526234774687340113,2663093322797241425,17385377864125138245,2696019439129998226,4359536209789289829,17388787341436723477,7297223061121930626,9799620709031866849,16435069856086299889,1797245153253354576,12895300076593526769,7360681851294260844,4995601741448055893,4906483940484010767,11460347432769418549,5787430146648089940,3913365174007176769,5639368124697678915,2161973706416524202,837972102799761697,11581582178712951307,5707158024092360881,7307536356571698247,4586161126761687877,6219810897126314066,816368782628238646,3694374759987230069]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_7_2 : List (List Nat) := [[w9,w2,w0,w8,w1,w4],[w11,w9,w2,w0,w1,w4],[w9,w2,w0,w3,w10,w1,w4],[w22,w9,w2,w0,w3,w1,w4],[w5,w0,w37,w3,w1,w4],[w2,w17,w37,w3,w1,w4],[w2,w0,w23,w3,w1,w4],[w2,w0,w23,w3,w4],[w152,w2,w0,w3,w1,w4],[w152,w2,w0,w3,w4],[w2,w0,w85,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_7_2 : LevelN true s15_T 7 s15_d_7_2 := levelStep_fast (nl := 717) (nx := s15_x_6) (decHints s15_P 586 [1272813219590598890,16249411274086755095,16649428976631626928,8580326059056502545,4193310486002342426,13597278481080742266,12775317918914909360,809252906268829172,16190688213465194286,8354195447324140464,14634791397143944976,13429517738666834699,10589004218272290803,809573759004489039,10284166822387036339,17679434636878794351,17426662266778024966,4088346644519526962,14683413636238604467,824360930198373701,11327621563143146443,17723901017961853522,16466556213546336145,3706656793736615152,12488755457771686813,14638935369006501134,8429348355534736281,16411384484175137739,6603674787404770147,8337208971532548943,18131314403638047971,13203277133789914632,17524552282571487091,13424865718437077993,5706275204604141744,2178065514414485052,10685175283501037796,3511131203419814473,7754921474454217774,3130534853573862430,14919935970530511627,12614007990900705023,4104761729241254775,16427431111563458315,16581768121669324273,2183910941780216054,2158122530554032311,16585333246701270816,3108805678566891077,16581761423551373540,610386745723379277,9376003930900718082,8495018571657773682,5044558297860211167,5278236246226146846,804784473655625998,5112477782243478347,8121973032478778147,12733770375700274999,3330695457646174000,943]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_7_3 : List (List Nat) := [[w2,w0,w85,w3,w1],[w2,w0,w37,w8,w1,w4],[w11,w2,w0,w37,w1,w4],[w2,w0,w37,w3,w10,w1,w4],[w22,w2,w0,w37,w3,w1,w4],[w9,w2,w0,w3,w1,w4],[w2,w0,w3,w1,w243,w4],[w2,w0,w35,w3,w1,w4],[w2,w0,w117,w3,w1,w4],[w12,w7,w2,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_7_3 : LevelN true s15_T 7 s15_d_7_3 := levelStep_fast (nl := 717) (nx := s15_x_6) (decHints s15_P 568 [13475297274688856548,17568575096289620144,16692434475345502237,3668795949015265086,134877584003920362,9360479983899192191,10912254827143954911,8577983109816359287,5407498288400829195,12687166876691427511,8122817226132582880,3726512584744220427,13405985602855990199,3095256134397770288,1012032291683229879,13229617524791844339,13153676066118377008,16376006216699317096,2158215730870722432,17528924557363408657,134842113755946840,17429787561592198041,4876103907911263078,3539253447632237108,8012872066313297395,3713321516115667766,3605975861665770925,17357885859897074466,1203223363221250918,10111340588637178699,4690878604153791777,13213072089231844926,4376567238108842864,16306112206533971123,3333191905950467058,3108243379226566210,12144601966138041522,10561506413104915464,2220756308715496482,16075228725222509478,4489942531452041233,12732443627138486035,2157700190518423732,17374322290184131537,17346189606299345082,877717657396883354,18017507554941811891,2178808946106429882,12097945084412093588,16083122050768243499,11581585073504402705,1446832167107377675,7029007498581636975,1318131997728814862,7525439042338092463,12834680191665103889,2158131797063413943,7935869658038428114,2936856116189937]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_7_4 : List (List Nat) := [[w14,w12,w2,w0,w3,w1,w4],[w12,w5,w2,w0,w3,w1,w4],[w12,w5,w0,w3,w1,w4],[w12,w65,w0,w3,w1,w4],[w12,w2,w6,w3,w1,w4],[w12,w2,w0,w8,w1,w4],[w11,w12,w2,w0,w1,w4],[w12,w2,w0,w3,w10,w1,w4],[w22,w12,w2,w0,w3,w1,w4],[w2,w0,w3,w1,w245,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_7_4 : LevelN true s15_T 7 s15_d_7_4 := levelStep_fast (nl := 717) (nx := s15_x_6) (decHints s15_P 575 [17600385303715312706,9200606300948469382,3593647154136550155,1018120533930206742,16068871035012849137,3390762395707512097,5435578782492389743,16590342606882968387,10608139862755982192,6561255607350801166,17973708542157463027,7002643763716734904,7137764708930674529,15632963212808470286,17790078772368216547,1434666839099630564,1449580002691862751,7224300692212695519,16075567345341489934,4746566637331617104,16588479500142984758,10607823400975678321,4268132058530734995,3979901927108624183,17600928554201364283,17790380593840952349,11578959568203488136,13770476160818937263,12734556803477806578,13448907317583078560,17346189782995831712,12556562556912649245,1054606604964587290,11793142979671035560,17515468106430553722,18046462963425436701,3508561921406841885,4470848134686489118,12443640044314299306,17343566677131528971,12732533329986894490,17562471790910573472,16071996540087122870,4182613359839652929,235111001382701870,4400544550485180480,8014350028480622370,4746580218277388137,13189762703741423159,4913303078562635312,17600950391710831071,16072858012122834443,3966276499637482833,4051788531737295091,1025326356754829090,16577257162049208799,16079971017325340238,292210763654637393,5414085737827197470,2963419273642932359,553]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_7_5 : List (List Nat) := [[w2,w44,w0,w3,w1,w4],[w2,w64,w0,w3,w1,w4],[w42,w2,w6,w0,w3,w1,w4],[w21,w42,w2,w0,w3,w1,w4],[w42,w2,w17,w0,w3,w1,w4],[w42,w2,w17,w3,w1,w4],[w57,w42,w2,w3,w1,w4],[w42,w2,w0,w8,w1,w4],[w11,w42,w2,w0,w1,w4],[w42,w2,w0,w3,w10,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_7_5 : LevelN true s15_T 7 s15_d_7_5 := levelStep_fast (nl := 717) (nx := s15_x_6) (decHints s15_P 639 [2157276887488282854,9212484532077431941,1036592397993851691,11509507078032609759,13795567685701858751,7052362267168677366,2283665988302003985,7052482772299178463,8511229771017581493,7594310768693083131,4375636126835351140,4272573729486518585,13497815462766098251,7809768811500003109,16086121056384038670,8352827066046168673,4253401352911435579,12912226813197630327,7089843757207801534,6171351315747540053,17662544615199546866,16091754431629882629,5815630433375052401,5828875566267454535,18254608966061331540,2157594646692647506,4933505628889236823,5815630653908972853,7052362267220649306,4688498306112770129,4843465127192749141,5029207526279046500,10759770071495233717,3834347100416455950,3851997513084232790,4975990802108204085,6438351643886236430,16072309959048893708,14198824423363138401,869407901587607088,3834029063747454385,5827400979436332085,4966119153274710806,837921231314431553,10633865555740596747,838007278766066593,3741342350634492090,16657458716992530411,8760037107267856256,16691438661719209849,16652687354122342447,11185617107049952179,16191486780107082507,4254506498399450034,16085458206565321531,13741530818373449313,13203159080783016883,2157426254418492275,16999693522425809783,9639331353995766579,2159676158219348150,8511225127555424135,1665767506392509419,16972774753904931723,16936754758896272709,10084472979476919275]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_7_6 : List (List Nat) := [[w22,w42,w2,w0,w3,w1,w4],[w14,w7,w2,w0,w3,w1,w4],[w14,w7,w0,w3,w1,w4],[w14,w2,w0,w3,w1,w4],[w18,w7,w2,w0,w3,w1,w4],[w7,w2,w0,w33,w3,w1,w4],[w76,w7,w2,w0,w3,w1,w4],[w15,w7,w2,w0,w3,w1,w4],[w15,w2,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_7_6 : LevelN true s15_T 7 s15_d_7_6 := levelStep_fast (nl := 717) (nx := s15_x_6) (decHints s15_P 482 [3130529144335365730,4925449711926293163,3741237792178113397,16078602232531569579,12946506144639006817,11237064080752374254,1265775516072702594,1221003326465276607,17727862371336488694,7341477683316057885,584904391165927950,1036364648270627295,2162257897178694112,1019544276476789218,5414648550366585892,16573970729642386098,2174973807510873638,1288601757137379808,2160812735229714241,13534366372141580168,26755630970183155,16109656731656134128,6377623873749196417,2157472526409602143,10511139373527579401,13011427002919886322,2159073459829600689,4753582331508158728,1270209412075470612,6981011659128541663,1842498984562594146,16073832083471064894,2388703801930882193,2157523351250100287,1227826769751495161,6385254620443575,17600314837461737951,11578959400742758941,1250344776946016017,16077312604247261663,9358329351281645473,2428115399070150872,11105296176031686719,6870384029216178655,8940667664722943764,16076756286778171772,11664070292700265377,11664281382047718908,12817238071036069838,2157982743254659504,4694258370821087035,3123462255362906949,4990381097808644988,17967423154907861471,17371262653499931421,1927291872218559005,8959842537784848863,6607307410064400209,8943500006717698527,16103765947015174081,13969915475914522545,1]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_7_7 : List (List Nat) := [[w20,w7,w2,w0,w3,w1,w4],[w20,w2,w0,w3,w1,w4],[w25,w7,w2,w0,w3,w1,w4],[w25,w2,w0,w3,w1,w4],[w7,w0,w3,w1,w98,w4],[w7,w5,w2,w0,w3,w1,w4],[w7,w5,w0,w3,w1,w4],[w65,w7,w0,w3,w1,w4],[w7,w2,w6,w0,w3,w1,w4],[w7,w2,w6,w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_7_7 : LevelN true s15_T 7 s15_d_7_7 := levelStep_fast (nl := 717) (nx := s15_x_6) (decHints s15_P 664 [3178961964609964288,5484807935210271671,10511120519094714847,12258222736848526832,12712407803593825613,39261489898438406,11249420955802102667,16139964409184283499,18285141482864069569,5412564915821866013,16099044980148874061,15616635826228082625,484330502792270292,2098102183430248112,348659563984183040,4469460547354808784,9952382014826357257,2479015246422990609,2157666083457989622,18234998054084272009,13816950936229846961,48249897492422134,7736372680325193643,7740417952214802283,7752587226918736351,5391335600317128555,15933169035031335391,17634723175867792655,7739076458100501456,2440858029016990175,13623303089947736765,7740280577684320262,15123035850720541967,1110982192875302927,13164029119885864973,10511127408321617670,17430751932390961426,9831886018921770525,4495122521634774567,17322566165922871431,11027505582623313437,8769035360743588354,16072949831620311867,17372406177722709201,17463670124739780125,13969968260686442013,7622028037688784485,16072889941147675151,8555117317445253089,10513289183096983403,16085047935052679433,1126174568421996193,7750860643159140810,18294149237714571743,1126174578085719581,16077886892913637834,11599514410134925809,356311307717822991,2159114221321657840,14559856792129175679,7754073273108183497,459484812405502059,3551402726558935014,1037863365845835569,16101410693144678507,2085693296748657393,13188430024718483563,4929406452354647731,17358184809928942657,11578959886074378781,1007994808260747025,14696881365201133046,17502991402516047862,8226653610484560153,16069123974521895739,17445555371071012866,1441960228734181421,206972266135621983,17871091652176653814,206914829542221597,13339082771239355497,6851647438163391508,2158117243068735249,3310631722594409325,3321843506895479216,16074122565588083167,6850044440672844785,2018420890812486065,17417109566916002015,16077290876857077805,331989682147074]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_7_8 : List (List Nat) := [[w7,w2,w0,w3,w1,w83,w4],[w21,w7,w2,w0,w3,w1,w4],[w21,w7,w2,w0,w3,w4],[w28,w7,w2,w0,w3,w1,w4],[w7,w2,w17,w0,w3,w1,w4],[w57,w7,w2,w0,w3,w1,w4],[w7,w2,w0,w8,w1,w4],[w11,w7,w2,w0,w1,w4],[w7,w2,w0,w3,w10,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_7_8 : LevelN true s15_T 7 s15_d_7_8 := levelStep_fast (nl := 717) (nx := s15_x_6) (decHints s15_P 571 [1359842620243984674,6994338839818067745,8219668566121709666,1306079093256652834,13655525876055369249,4923032664718100258,5315168092981413,9809545952727265819,12805464449461912064,5849604336591580657,1949531011147816834,5827557922256404801,1716398253110583178,6853907856928872478,7741767925231872,16115302200536915841,13893963593508014098,8223750899014459672,17294223875530767163,1953982675679351085,16073805225969524209,1306291342685504209,1359842040390021599,18181136152271909146,16083428689554707167,1030358803110910113,795919639116952031,3311960979978760474,11393527614900586209,4282930627469238123,2239097306158593851,17419082091348226481,1446899487866986797,16074495038304821983,13186564315650322978,16073982785140913075,4688254571018843426,841524277054398222,3965636026898955,2162536237832935089,6421553524719489038,12817045656641869663,7714229342551419774,5652423713506758763,17428766992528535784,207008453283459192,7716657237807082997,482143306902958336,15326798173250500616,269041406409161147,17767227256191241168,827006401419271943,7714169161457709535,17562454611855446123,7726834517061680038,3311837734577569899,7760034176427819009,16083254709802003200,10838764317090545857,17359421669252700425,434152191183326493,17428654372386113038,8083381892782354441,144130726734557296]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_7_9 : List (List Nat) := [[w22,w7,w2,w0,w3,w1,w4],[w2,w6,w0,w3,w1,w98,w4],[w2,w96,w0,w3,w1,w4],[w2,w96,w3,w1,w4],[w187,w2,w3,w1,w4],[w2,w17,w0,w3,w1,w98,w4],[w2,w0,w8,w1,w98,w4],[w11,w2,w0,w1,w98,w4],[w2,w0,w3,w1,w73,w4],[w2,w0,w3,w1,w73],[w7,w2,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_7_9 : LevelN true s15_T 7 s15_d_7_9 := levelStep_fast (nl := 717) (nx := s15_x_6) (decHints s15_P 577 [13142173187681955314,1019827993471557926,2198251257519796768,16069031547622720171,16240368387694798850,1954976234708471328,5840650305029680626,2576797876456039154,144943060748190338,1037062094658872031,5428161031011171940,10411466098601120439,6301579569626681749,54656676059294255,16085573740354015493,12949820346093145378,1156900495758602099,16085574679539450407,2484270511736094770,3665661200340017016,1215987387412382210,5774185623224115216,16146252827124071664,1009936978519388240,89791316621521057,9936921619365814078,16713471706393382631,3111549599767984034,4840790050143630007,3665656807515779191,16408710999203871093,5435973050757580802,13203162633389148592,8071496198005174387,3310376820859764848,2534946095322150659,3310392568639947232,16575188398889801587,521075568046827154,16069984780838436898,12694372063996937010,537248091778534146,3310210629247513311,9570297655234675,4284583843697649186,9452476323972642619,13189128919105827072,13895335619726618099,12948614179588412440,483768512606942132,7714211644199844105,2796672658773340646,14376095910305268722,2207725631242]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_7_10 : List (List Nat) := [[w14,w2,w0,w201,w3,w1,w4],[w14,w2,w39,w0,w3,w1,w4],[w2,w39,w0,w3,w1,w4],[w29,w2,w0,w3,w1,w4],[w2,w0,w3,w1,w128,w4],[w14,w31,w0,w3,w1,w4],[w14,w5,w2,w0,w3,w1,w4],[w14,w2,w6,w0,w3,w1,w4],[w14,w2,w6,w0,w3,w4],[w14,w21,w2,w0,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_7_10 : LevelN true s15_T 7 s15_d_7_10 := levelStep_fast (nl := 717) (nx := s15_x_6) (decHints s15_P 574 [2892488615374479890,1307756991453597226,1695728413095526626,17440222552644841714,2893595887905542811,8644365874615033870,2429560542400229039,2429834798683025167,6832440128175603742,17875215708843155284,1018095760332366491,3135830577321472693,10431231693307404869,5874351075635683221,1517487534167172488,90880718288208607,12745752109999525368,3108401693967257126,16424678567575233714,2162820866871705515,209450513515553256,9851116071110964194,153131338276421855,4912847273564597006,586609185586643424,292175476265254946,195989058848172062,7102284986744571979,2585593274746143264,2189451320411350622,9831888080035018887,12725247921103970439,8877403019591157430,3310146726851407931,13210234120552013892,4818576383573783475,3311837763098054246,10677454657609920628,2598050399570234887,10443882781081085252,16653732803820057846,150739130950752754,613096480074532894,1643560969636356128,2893599818138067470,9157526365982962224,8371620036425085208,13266413791136850176,1983854914424401921,4818724345147821423,7074665593496795149,2598049490571248196,1089350105563160100,2198284514766192175,3047904]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_7_11 : List (List Nat) := [[w14,w28,w2,w0,w3,w1,w4],[w14,w2,w17,w0,w3,w1,w4],[w14,w57,w2,w0,w3,w1,w4],[w14,w2,w0,w8,w1,w4],[w14,w11,w2,w0,w1,w4],[w90,w2,w0,w3,w1,w4],[w2,w84,w0,w3,w1,w4],[w31,w5,w0,w3,w1,w4],[w31,w2,w6,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_7_11 : LevelN true s15_T 7 s15_d_7_11 := levelStep_fast (nl := 717) (nx := s15_x_6) (decHints s15_P 566 [4910065029327544082,2406628780738750497,2382933003314104434,7710303303339901458,14064166600323564114,12734758275053052933,4818688044797321376,595283296155077743,1945838852404131598,17367078631131633392,16429149324925076781,16186131373750087936,8337208546196261264,1225283860666835456,16145418145471987968,4818722451863816322,1045089287330605937,9765916046988970377,8574987018630078072,8205592113130211208,9921512642187265928,828855881637579520,12684820460706740720,9261664518863123171,576526409262530318,5622900552636433328,12877214532973651976,5959020371780520723,10458816240217833868,17687108327154520469,8338156415328793901,16088315768625370939,3310199460504401234,3310198393437328997,3311751099300634485,3131325229619656581,7261413422623445727,1155827374046295822,13188532848834043724,14102864750315882355,6946244698169335556,17768504890410591798,16101410692867941677,12949835083468115794,7124496767133081459,17638193695554846721,7124418374166128173,5063196440265015299,5971580752584295700,102734445631179683,3310622232902184432,2379639970820134470,3310147586227911538,7124431943489390678,382422]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_7_12 : List (List Nat) := [[w21,w31,w2,w0,w3,w1,w4],[w31,w2,w17,w0,w3,w1,w4],[w31,w2,w0,w8,w1,w4],[w11,w31,w2,w0,w1,w4],[w31,w2,w0,w3,w10,w1,w4],[w22,w31,w2,w0,w3,w1,w4],[w19,w5,w2,w0,w3,w1,w4],[w5,w2,w0,w89,w3,w1,w4],[w54,w5,w2,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_7_12 : LevelN true s15_T 7 s15_d_7_12 := levelStep_fast (nl := 717) (nx := s15_x_6) (decHints s15_P 526 [9376812621704126226,4981546340647903803,2386345123700574804,6200895970874621966,5847130221873345302,7717493056098014220,1592958012212963601,1252809164142415382,3310745746927218689,16666715012976021878,8587008184744470435,3311490950568732588,8242395787557595077,266810858868867438,13207715870094882824,2194290974211404729,16085463072763000576,10921294477380531282,521075550072818747,3311191393019036592,12835786772386480230,469999200343290680,16180143771476203782,471704979276238480,3310298696355548678,16157631718757171254,6981260755131698721,16317247452948903522,2199536586615104000,576476328817656491,17823940066812297442,8746798874514654765,16264237613284777773,17679791157522314032,16076497032168993122,3314476564546977122,2158829237691945223,1670256238678695886,8277557916986405599,3869503250560437011,13468918154641826527,7434868719523700912,7582200750784196955,3310676862763393503,9066787541573755767,7607589548310688479,14684887734375625009,17308305008624913171,14352404058288989997,3311090499170643763,3314212680590473943,3328468185191210999,2895235178738621937,14499118958448867]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_7_13 : List (List Nat) := [[w38,w5,w2,w0,w3,w1,w4],[w38,w2,w0,w3,w1,w4],[w20,w5,w2,w0,w3,w1,w4],[w5,w2,w0,w3,w1,w24,w4],[w2,w0,w3,w1,w24,w4],[w29,w5,w2,w0,w3,w1,w4],[w16,w5,w2,w0,w3,w1,w4],[w16,w2,w0,w3,w1,w4],[w5,w2,w6,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_7_13 : LevelN true s15_T 7 s15_d_7_13 := levelStep_fast (nl := 717) (nx := s15_x_6) (decHints s15_P 645 [14653474428942521395,1477988820358247351,7130705861383666022,5827476624880121267,6586564988364840733,18311071550993029905,13223377038302458203,16094484643710703025,16941210578311297410,15352193567391151513,9430411129354761547,7338666155350893867,16072842597560456595,16075002793367518001,6004234336434066754,2112433548187396947,3679136553828700383,17526429610017947883,16094558245833140269,18258401031160774530,5573255109743171373,12684720335812893981,16115276639756029173,10016124272054284609,16099006570355069663,16068961792356168594,17706003052193234530,2450119683860878349,2602506297484772784,7595612142395322459,3310243780047724640,10583180949911892073,267685797117373944,3311237168272260573,13438575882815987897,2801765779926399221,9358521983851637070,15649431336034103838,16159549753488125426,2500143355534192161,5629550249967399499,12712372047387464294,8087197824657327798,18402516219626123744,17899607229995116333,3310245927713349529,3315566179744000778,3039349468356075435,3871237897500763104,7735904000649342451,8277335093613782619,17704792919022368176,409859386687314742,6576414276350681823,4040907597935071,11736198307375144795,13094113521795397046,13094676471753616885,10157228336803612933,16121248343652999903,5430016475097578658,7329240946425639951,13587178677671268496,5484810072223334645,6582965428795326943,4680206719581641472,11736100159744746207,292536064961883647,343610598288733936,14242121380500922444,3310905347374183871,17679825015110033211,9430333245061521292,17424954314525922370,5345195278631852333,7223512024817181407,10028944292848251615,16083127437800092383,2158334588636493121,1153209774075207503,16103494800391780096,18014644231424678578,12889156015257526285,8871162038925636027,8467448181471]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_7_14 : List (List Nat) := [[w5,w2,w0,w3,w1,w83,w4],[w21,w5,w2,w0,w3,w1,w4],[w28,w5,w2,w0,w3,w1,w4],[w5,w2,w17,w0,w3,w1],[w5,w2,w0,w8,w1],[w5,w2,w0,w3,w10,w1],[w250,w2,w0,w3,w1,w4],[w2,w0,w3,w1,w251,w4],[w108,w2,w0,w3,w1,w4],[w65,w2,w6,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_7_14 : LevelN true s15_T 7 s15_d_7_14 := levelStep_fast (nl := 717) (nx := s15_x_6) (decHints s15_P 705 [153299068229272320,4630843577764590303,1153818778083984820,3534769380474498544,72404423119220960,144688654571462494,5489307541664096091,7795150474579395295,62270873167971039,10100993425963614935,16285192933472486656,3675493846123949552,85011979353776607,4470318368192311344,12406842698751946975,16414545301188064308,12930876553672680288,17297696007690031927,838588945765967661,1203269388340165131,1225033451958297363,3545437013768417331,7141317662879904561,3780540934360482628,16137820170506596788,16111959657469124432,1216925293716828578,16216357508001874710,4818596453915958769,3581330436072333080,15194918315512164791,3581411934692643600,5827410875041891039,9812764228944072351,17551336390125728471,8176898593582459181,15505064993180553839,10677462485620215666,2067960855729155575,17359456209934598879,16084656618551068461,18316090194411059586,17338003742873641116,11736251083889228077,4746751120381822457,18316090194411059383,2158578169968353436,3450587870501994655,12889052741932929789,3311222007024971786,8072670445198835931,5048145057532804399,12877214533111159142,5959020371780520723,10649694882976027359,4268108315141476757,13047864205090583477,8336571616052983100,16584196438260173627,9831892995877017125,2869601301901270823,2500204650821848612,16575630951013593675,1036436120858927136,1500507423322302825,3133048348646175764,7714211751112952635,8083933205193855083,924046877177363259,4253385994014633456,12712319727208477623,16076467853459131910,4707619367093890770,1876606476565303566,16122092754817965857,3310622232899427538,12618506970745476861,4283169605190152671,13818359639652155,13819253171]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_7_15 : List (List Nat) := [[w21,w65,w2,w0,w3,w1,w4],[w18,w2,w6,w0,w3,w1,w4],[w2,w6,w0,w36,w3,w1,w4],[w13,w2,w6,w0,w3,w1,w4],[w13,w2,w0,w3,w1,w4],[w66,w2,w6,w0,w3,w1,w4],[w21,w2,w6,w0,w3,w1,w4],[w21,w2,w6,w3,w1,w4],[w21,w2,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_7_15 : LevelN true s15_T 7 s15_d_7_15 := levelStep_fast (nl := 717) (nx := s15_x_6) (decHints s15_P 559 [7350439801745639010,508939940558595584,1011498885064964923,1216535539503223877,17428650401533341168,6132586440474759180,6186832450671211862,5849663496376112074,16264002452136911583,17706835769836899920,7939271502970834477,3312646975453524197,16091852048263471006,1031664016890926050,17373201673079353569,4287093809494453037,14856796508437681979,1275047839923842837,1935434106226217243,18294429917367112260,18315560343626116653,13119360781910078175,1876606474170090017,338578452655485508,17500795840763113904,1998502372377055666,12889050464291517903,12803981249849909688,1662073570616799677,17722472791010505439,17419287531490340653,4823834674186652800,4695869833155293873,16109144918583103329,11470089606537524658,13551655763283374321,17434825915862293441,12797873307984545325,1274829985719443229,3310634028483326235,17500916881203256239,10112012586623811004,7779305399413563221,6223678776012657119,12746609804490700054,1585036125679998803,278941967957681429,15889299484008529393,1951468221387491874,5828965808939025493,2343090429724217424,16297135357560827424,1953243022445788292,2162257923952221829,16725841595427227013,9507769935875662338,2644258717287785508,185369835251872434,16149380769465803236,9982406567951216193,2104864]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_7_16 : List (List Nat) := [[w2,w69,w6,w0,w3,w1,w4],[w2,w69,w0,w3,w1,w4],[w30,w2,w6,w0,w3,w1,w4],[w30,w2,w0,w3,w1,w4],[w2,w6,w3,w1,w83,w4],[w2,w6,w17,w0,w3,w1,w4],[w2,w6,w17,w3,w1,w4],[w57,w2,w6,w3,w1,w4],[w2,w6,w0,w8,w1,w4],[w11,w2,w6,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_7_16 : LevelN true s15_T 7 s15_d_7_16 := levelStep_fast (nl := 717) (nx := s15_x_6) (decHints s15_P 702 [3322342725026913045,13056879047358110037,6006622493633089111,13615859683317602224,2016578202665805061,14939343098172273078,1148944688457052603,1980177196370080176,5428162878553935877,12971457071369337807,13615314417231287127,8863220118165970688,17371706333572825211,6073020680805310525,6073018551233458362,4552572849680690677,3313032905508254431,1144187877761146816,361418128478124254,4465236773383802235,4013692696440321392,279041954929696635,4466449188552695658,3138300286033993936,4840117581575929359,4465235775679170864,10175634813425253184,17293825728283999759,16209455043265123885,8863330623342774195,8863219915959568595,17309497417057300603,3064876907870907949,16429481034311074527,1242415036606586369,16466319268416404980,4630230666092120225,13061658498240812318,5951886881101000929,5830284945922937938,2691552466798919155,16451900489626498339,5886417696613000274,16092227742885606668,206914233016891664,17848255082698649075,11059526886454508333,10452280128866428309,279077584345518308,4842022916968495191,16097569242677829390,3472283798216358160,9431668210058341952,16103533359000396004,12734509996833839074,16069089958429908896,5335370969676192834,837874570560043790,217017735519975354,17794530756097794783,4746700239278288685,17306758335745301019,915039394174525320,13411222898436741040,8897864439021899426,8879586536467786378,12746251976160295434,13673137104118364167,13384069930924491952,15852879323640742064,18006199512424307723,16104641317419802375,6122977098840538098,207020431249443595,3314159901336481270,12745381423641295718,49741595612350391,8866181080391813902,197376]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_7_17 : List (List Nat) := [[w2,w6,w0,w3,w10,w1,w4],[w22,w2,w6,w0,w3,w1,w4],[w130,w2,w0,w3,w1,w4],[w2,w0,w8,w1,w83,w4],[w11,w2,w0,w1,w83,w4],[w2,w0,w3,w1,w188,w4],[w21,w2,w202,w0,w3,w1,w4],[w21,w32,w2,w0,w3,w1,w4],[w32,w2,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_7_17 : LevelN true s15_T 7 s15_d_7_17 := levelStep_fast (nl := 717) (nx := s15_x_6) (decHints s15_P 554 [18099839149371077423,505211368061919051,397941605447611103,10439401130602108027,6381323453454343950,837672975321814020,2387470813178495162,6071486587913769951,16117122957903569538,3314158804793998834,9802524544458613376,12169853063858761954,2743459954496834347,1265670903773094174,17370913839545820132,89495728480590893,16072116380092245732,11646845604499425043,16899170591364812455,12150907413948441277,11736585866785628648,838989703653929146,840496437911401658,13405992419586672768,828674473812275376,795062055190896826,11133247855023325312,12734524159700830987,16168198836978852000,4624706298425765984,13439350822467946798,795530795533250738,2956635003878947339,16289029608022616322,4288026251950691937,2401863368272148258,4549102410693672990,2342454692889772608,4463544290204868896,4465357037743120944,9967667887642567329,2162365692566969256,2342454684865928021,18238242865746218528,13279837728543978168,12771634684658874098,13924551399922057951,9302280816440726513,14042061107739109231,17417690808410116103,7829888339947581,1006569995234714241,2207866150774]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_7_18 : List (List Nat) := [[w2,w6,w0,w3,w1,w4],[w21,w2,w0,w125,w1,w4],[w21,w2,w0,w135,w1,w4],[w253,w2,w0,w3,w1,w4],[w2,w0,w3,w1,w105,w4],[w21,w28,w2,w3,w1,w4],[w21,w2,w17,w0,w3,w1,w4],[w21,w2,w0,w8,w1,w4],[w21,w11,w2,w0,w1,w4],[w94,w2,w0,w3,w1,w4],[w2,w0,w88,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_7_18 : LevelN true s15_T 7 s15_d_7_18 := levelStep_fast (nl := 717) (nx := s15_x_6) (decHints s15_P 686 [4832158298251073733,2480635051141806622,12877271556484177679,555365808806253744,1027487329527773529,13405875408631620731,1018853525745174448,16297262809612882911,2443291517729694211,2907163582487925471,16725842028051696430,4463316209475117570,4477906386692088481,16080815664588131872,3326570582465455634,2344836784873383210,2315939988339826718,2644258717287786418,2199220412504781490,5788219009193083362,14407580228134641184,1007470270424932147,433967202146846900,16084639092131694094,650683147867949888,9378779214244677902,337817820944073400,10394381129980315723,17592236763150156832,11881288830954905917,2874425632095076575,2171262915536527844,5916411947607697546,6319772613511125330,6144075349716365493,6076258674717774057,2691552466784333851,2162944861664380174,4361983895386222824,13306028189643866810,11603692188056068786,137484230894062106,9847306033847452383,137545101988626922,2584955136703463912,9489093534343540867,795878949397978880,17344662934514077704,1046135870302587721,3310276696593184335,792648977070721153,12878762524543549616,1592234861466268848,4690843420013301270,16215806331921152574,12799434700278207282,3698086362807733152,7191173227212055519,653830777174909155,16470845815987761936,5407498288937952400,11593448036750799546,11580764408474810891,844984315031738]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_7_19 : List (List Nat) := [[w28,w2,w17,w3,w1,w4],[w28,w2,w0,w8,w1,w4],[w11,w28,w2,w0,w1,w4],[w28,w2,w0,w3,w10,w1,w4],[w22,w28,w2,w0,w3,w1,w4],[w19,w2,w17,w0,w3,w1,w4],[w153,w2,w0,w3,w1,w4],[w369,w2,w17,w0,w3,w1,w4],[w2,w69,w17,w0,w3,w1,w4],[w2,w0,w3,w1,w370,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_7_19 : LevelN true s15_T 7 s15_d_7_19 := levelStep_fast (nl := 717) (nx := s15_x_6) (decHints s15_P 553 [10684706432842206276,11578959280787633300,66478616473113311,3603446680714455603,837867033588375780,12820088402446261763,12218804810306760354,9322066017936947881,16877954192495350552,5408272622088093879,2207855332005503162,4773235821911935755,13378236312766767290,3310340041916484400,837863813539758257,3593885287588081678,5203284994230711179,1009785996847976512,16086399932003528937,4866156727014261457,11581569529767059520,2860667571942842379,2541195732982161185,7079082105867479592,9472460456224483362,6003313836034155064,11912371807290348901,5986227439822459455,1032198792376825139,3842506524422525779,4148717080546626334,3606876097212625707,3763101860138049330,16077308469250821182,1577158436748205890,3854580319786655967,5790029012668894037,7306516578975884255,6030571901094802259,5995790096259044183,2689523447162556849,279000206438781013,3833501373867167326,17501584662308652341,2198284799853122109,162853351163486770,5414085737827197470,10561577614598865640,66]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_7_20 : List (List Nat) := [[w253,w2,w17,w0,w3,w1,w4],[w95,w2,w0,w3,w1,w4],[w184,w2,w0,w3,w1,w4],[w2,w0,w3,w1,w82,w4],[w2,w0,w3,w82,w4],[w2,w40,w0,w3,w1,w4],[w2,w40,w0,w3,w4],[w20,w2,w0,w3,w10,w1,w4],[w185,w2,w0,w3,w1,w4],[w371,w2,w0,w3,w10,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_7_20 : LevelN true s15_T 7 s15_d_7_20 := levelStep_fast (nl := 717) (nx := s15_x_6) (decHints s15_P 528 [13067112232147596565,16070256497423356912,3523224161280545059,5787213838669731205,16302453834303872517,12919475702893592720,4868549816691665716,1006942505290035683,16069108650229161878,26511427906778978,1004313784483840227,16442888737148384150,5409019665500948884,3310474665218739019,1817550655009661234,14640668154974522945,12097866233347838259,14684843794774407691,2512773883416070963,1019554196759850532,7945778966665895430,16330648498905958722,12838395510396203650,2315100934306941732,2180350426208935950,16073945427205992634,16451999027178766896,11687931207952359333,157871227991634143,17731554499920523778,13411233797234443069,1180556583199809712,1027102718584761840,5407498288937322825,8903775323331379898,12734667577250145403,3493394391572904864,8304058696484761648,4698234766367530561,16463809468852910622,499908014255078309,628353700510031667,17339771111718731254,4463239822707793437,130609733003313331,15221586474339167134,6958108723424985776,13726690810141904992,15704351927913750008,17370629632483712798,12713626636943990745,10053659209771119416,15361198385617483440,1153397090865776267,2114172679]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_7_21 : List (List Nat) := [[w2,w69,w0,w3,w10,w1,w4],[w182,w2,w0,w3,w1,w4],[w149,w2,w0,w3,w10,w1,w4],[w22,w2,w0,w3,w10,w1],[w22,w2,w372,w0,w3,w1,w4],[w22,w51,w2,w0,w3,w1,w4],[w51,w2,w0,w3,w1,w4],[w22,w2,w0,w150,w3,w1,w4],[w22,w2,w97,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_7_21 : LevelN true s15_T 7 s15_d_7_21 := levelStep_fast (nl := 717) (nx := s15_x_6) (decHints s15_P 441 [3737860092573823087,6665573864437821451,17295016582950434908,53184478304071741,6919004585634128095,195197420605141093,10748732215913657520,3819216930348221760,1992295217034747731,1005237165106262752,5766015257186006438,4890690061814596864,8864063746614263810,17366094834064154371,11581584802149580077,6783340089581232139,17939648886021992681,137392919477651647,16289117302606127646,2428023402748622433,4890627849734465320,689096450542056244,3076207493374861832,2893074436314095390,4575413354204499496,11025543208669298163,16072819365178769952,4890708276210169923,17489944923380899658,2768354244880714536,7750853749742680361,17918491537486520171,13167032046595510056,17881809018728919046,12684028964254146877,17324058590914814598,4890664152055559229,3037721599005695525,12336437166841589774,187218139830978594,4463660005167497369,2893595896495485540,12386093022339596850,11034355796188985679,1017954262543538434,0]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_7_22 : List (List Nat) := [[w2,w97,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_7_22 : LevelN true s15_T 7 s15_d_7_22 := levelStep_fast (nl := 717) (nx := s15_x_6) (decHints s15_P 84 [7346565000499794421,17417766468492400373,8870721833548690957,13502037059990330112,6068927208841825108,9823341977626054779,2488154477393288741,2522895930982693768]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_7 : List (List Nat) := ((((s15_d_7_0 ++ s15_d_7_1) ++ (s15_d_7_2 ++ (s15_d_7_3 ++ s15_d_7_4))) ++ ((s15_d_7_5 ++ (s15_d_7_6 ++ s15_d_7_7)) ++ (s15_d_7_8 ++ (s15_d_7_9 ++ s15_d_7_10)))) ++ (((s15_d_7_11 ++ (s15_d_7_12 ++ s15_d_7_13)) ++ (s15_d_7_14 ++ (s15_d_7_15 ++ s15_d_7_16))) ++ ((s15_d_7_17 ++ (s15_d_7_18 ++ s15_d_7_19)) ++ (s15_d_7_20 ++ (s15_d_7_21 ++ s15_d_7_22)))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_7_0 s15_l_7_1) (LevelN_append s15_l_7_2 (LevelN_append s15_l_7_3 s15_l_7_4))) (LevelN_append (LevelN_append s15_l_7_5 (LevelN_append s15_l_7_6 s15_l_7_7)) (LevelN_append s15_l_7_8 (LevelN_append s15_l_7_9 s15_l_7_10)))) (LevelN_append (LevelN_append (LevelN_append s15_l_7_11 (LevelN_append s15_l_7_12 s15_l_7_13)) (LevelN_append s15_l_7_14 (LevelN_append s15_l_7_15 s15_l_7_16))) (LevelN_append (LevelN_append s15_l_7_17 (LevelN_append s15_l_7_18 s15_l_7_19)) (LevelN_append s15_l_7_20 (LevelN_append s15_l_7_21 s15_l_7_22)))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_x_7 := toC16 s15_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_7 : 215 = s15_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_8_0 : List (List Nat) := [[w9,w2,w0,w3,w1,w4],[w2,w0,w37,w3,w1,w4],[w12,w2,w0,w3,w1,w4],[w42,w2,w0,w3,w1,w4],[w7,w2,w0,w3,w1,w4],[w2,w0,w3,w1,w98,w4],[w14,w2,w0,w3,w1,w4],[w31,w2,w0,w3,w1,w4],[w5,w2,w0,w3,w1,w4],[w65,w2,w0,w3,w1,w4],[w2,w6,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_8_0 : LevelN true s15_T 8 s15_d_8_0 := levelStep_fast (nl := 215) (nx := s15_x_7) (decHints s15_P 747 [13020820297170706660,17374653351134841620,6985453550756295105,4624943704450399775,14799425828599238214,17518792824747094262,5527303780799214838,17423096485438891505,7215607440357719333,11403649703337026532,12989705322745447775,2179977924301243572,4647563022246869263,3418433376997708873,6049241157727908019,5423657948545294148,5133837795094053556,7657859104224397582,4562698480279287307,6792887488688907113,17346189249817059514,17753440874797608867,16585460786833569345,10849424913742579696,5160672590324730358,2284438210569827387,17814959980826389318,13740780993193130947,7491772554383693310,4573392940232342559,13458088108848495310,10860830672019197538,12422105770678024319,7430694170430172118,12449627685990106358,18027789402803846589,17777602736816410420,13488189339644832852,17777593459066788550,4268138003919529671,7953194417708492023,8142695005939830372,7112955548813453346,500945260222133835,9212102463610847734,15501144685138045294,2303578173317910313,1036593497126742825,17784016672341926386,7430694154020488727,18072811190374453022,5743481688344819884,8036711470592997884,4495157639900887042,5432667348157817956,14945592349031817910,13195106894857879150,17356615055737582515,12938687485272214554,11478633495204412275,4661210220911857311,3250176170955702751,12622232184494480683,16095898006357799922,10384729002716821249,7583870456503007593,1654532935462540845,3305040888579357942,2160603981475083183,15984068829908957648,17575843032315305426,16097100981114306845,7112955557403386129,10850035576982630158,10513308031472103910,1446182643391999638,9120835136297440431,17875314028138591663,4969426555059015965,5709681266062259503,5114488017017344754,18324937005759706031,14176701279527624552,18307659212579390653,11166868342251974941,18063731656199781436,8884387623947636708,4385447053754506740,13217934054848445615,8843751]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_8_1 : List (List Nat) := [[w2,w0,w3,w1,w83,w4],[w21,w2,w0,w3,w1,w4],[w28,w2,w0,w3,w1,w4],[w2,w17,w0,w3,w1,w4],[w57,w2,w0,w3,w1,w4],[w2,w0,w8,w1,w4],[w11,w2,w0,w1,w4],[w2,w0,w3,w10,w1,w4],[w22,w2,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_8_1 : LevelN true s15_T 8 s15_d_8_1 := levelStep_fast (nl := 215) (nx := s15_x_7) (decHints s15_P 487 [4693492956484313572,49572539076846047,13007005464426135105,12834689714224384834,347091582625823243,2614701654294872578,10365868139209422095,5729338106139632889,3110838319762945215,17347594361615884516,17891099960711005237,2158754419341283124,16497892649511878848,356618014572824207,10325056307115598468,4765668155719545354,12982503660160173582,10440653404172995396,11665590723261887636,2157722239443274507,16104395083176031184,837874169970378289,4435812470896707834,17538127392405448947,6193836398103962653,1436999179793576948,17356795974981775935,3653051854641815450,17600594195401228107,17744709559189238045,17592178663315338234,10326524472696828947,4549745302062775963,16806291298131934865,2180503404968946496,2157757090015822303,68368271291834292,16794080332157595834,16810000366406938177,3671664593412426658,17724812565076505471,12820041825812804207,10312111894701994466,13395027906546835100,1117730808279322850,9867924758264219387,13920448957599250799,11483154691254084344,18321169976238492661,16110940472972080157,6482304691238506513,17937908720150270431,16850481920528765407,5430262549837470193,5661200097631798687,17736940177497989279,2161638925278336285,2977406591494792309,11465763021564196907,15606651247890935696,9361288118990244570,2206358245914226093,819178926342696]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_8 : List (List Nat) := (s15_d_8_0 ++ s15_d_8_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_8 : LevelN true s15_T 8 s15_d_8 := (LevelN_append s15_l_8_0 s15_l_8_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_x_8 := toC16 s15_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_8 : 20 = s15_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_9 : List (List Nat) := [[w2,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_9 : LevelN true s15_T 9 s15_d_9 := levelStep_fast (nl := 20) (nx := s15_x_8) (decHints s15_P 42 [5416636218194654015,6986507881698765643,3119669818999545375,11038875808899919919,3887368108002951023,315139744289043129]) s15_cfg s15_l_8 s15_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_x_9 := toC16 s15_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_9 : 1 = s15_d_9.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 10 := lowSearch s15_B s15_l_9 (by decide +kernel)

def stop_T : Nat := 274534352711339008
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,14,15),(1,8,10),(2,11,15),(3,2,10),(4,14,30),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,10,[5,1,2,3,4],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List SliceD := [(6148914691236517205,10,[5,1,2,3,4],false)]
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
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[14,27,39,41,42,44,49,54,56],[12,15,19,22,30,31,36,38,43,45,52,53,58,59,60])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16384,134217728,549755813888,2199023255552,4398046511104,17592186044416,562949953421312,18014398509481984,72057594037927936]
def stop_QM : List Nat := [4096,32768,524288,4194304,1073741824,2147483648,68719476736,274877906944,8796093022208,35184372088832,4503599627370496,9007199254740992,288230376151711744,576460752303423488,1152921504606846976]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 32767 9 15 32768 (ofL [35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,32767]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_10 : List (List Nat) := [[w2,w0,w3,w1,w4,w373]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [196576]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 274534352711339008
def wit : Circuit := ⟨[⟨.or, [0,4]⟩, ⟨.and, [2,6]⟩, ⟨.and, [5,6]⟩, ⟨.or, [3,8]⟩, ⟨.and, [1,8]⟩, ⟨.not, [7]⟩, ⟨.and, [9,11]⟩, ⟨.or, [1,5]⟩, ⟨.and, [3,10]⟩, ⟨.not, [14]⟩, ⟨.and, [13,15]⟩, ⟨.or, [10,12]⟩, ⟨.and, [16,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 33) (p1 := 37) (p2 := 39) (p3 := 47) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127229__k13

theorem PEqualNP.Outside.V_meta_127229__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (274534352711339008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (274534352711339008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127229__k13.upper, PEqualNP.Outside.V_meta_127229__k13.lower⟩
