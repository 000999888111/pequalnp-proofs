import PEqualNP.Defs
/- SPDX-License-Identifier: Apache-2.0
   Checker and bridge adapted from open-goat/pequalnp-proofs pull request #141322
   (V_meta_126997__k12.lean) by MiguelTorresPerez. Namespace and row payload changed. -/
namespace PEqualNP.Outside.V_meta_127730__k13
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
def w0 : Nat := 12297829382473034410
def w1 : Nat := 17361641481138401520
def w2 : Nat := 18374966859414961920
def w3 : Nat := 14757395258967641292
def w4 : Nat := 18446462603027742720
def w5 : Nat := 6148820867675914240
def w6 : Nat := 2459565876494606882
def w7 : Nat := 9838338564826909900
def w8 : Nat := 15987159432502824140
def w9 : Nat := 17723336826295808240
def w10 : Nat := 8608349214746279936
def w11 : Nat := 57421771435671756
def w12 : Nat := 17216961135462248174
def w13 : Nat := 71776119077928960
def w14 : Nat := 17723071912712929280
def w15 : Nat := 9838263505978427528
def w16 : Nat := 3689292520605548544
def w17 : Nat := 18442521884633399280
def w18 : Nat := 12297641735351828480
def w19 : Nat := 62206846040867020
def w20 : Nat := 18422818335611355050
def w21 : Nat := 11574515958619894000
def w22 : Nat := 7378697629483820646
def w23 : Nat := 18384537154654240546
def w24 : Nat := 18432388630850633676
def w25 : Nat := 4919131752989213764
def w26 : Nat := 47851476196393130
def w27 : Nat := 14757170082422194176
def w28 : Nat := 1085086035472220160
def w29 : Nat := 723401728380766730
def w30 : Nat := 12259548201515919906
def w31 : Nat := 18229723555195321596
def w32 : Nat := 868082074056920076
def w33 : Nat := 18085043209519168250
def w34 : Nat := 1012762419733073422
def w35 : Nat := 18389041707765399552
def w36 : Nat := 18398892232440938240
def w37 : Nat := 15924952586461957120
def w38 : Nat := 12316969972951591662
def w39 : Nat := 15924971278159633664
def w40 : Nat := 17216698429492559872
def w41 : Nat := 66992066674950382
def w42 : Nat := 18413248040372076424
def w43 : Nat := 3472328296227680304
def w44 : Nat := 17361376567555522560
def w45 : Nat := 14771750482783227084
def w46 : Nat := 15986934255957377024
def w47 : Nat := 14699974363705298124
def w48 : Nat := 18422537230001766400
def w49 : Nat := 9838301035402668714
def w50 : Nat := 18398611856975790080
def w51 : Nat := 12321754755499010730
def w52 : Nat := 18384256633160204288
def w53 : Nat := 18422817605466914560
def w54 : Nat := 13527405908887011328
def w55 : Nat := 17216923606038006988
def w56 : Nat := 16204198715729174752
def w57 : Nat := 18389322083230547712
def w58 : Nat := 14754017507706719424
def w59 : Nat := 14719114078010526788
def w60 : Nat := 4919281870686178508
def w61 : Nat := 14738254668489084040
def w62 : Nat := 3684563667122271010
def w63 : Nat := 18229445395933298688
def w64 : Nat := 12288259087233755784
def w65 : Nat := 6144129543616877892
def w66 : Nat := 13527593556008217258
def w67 : Nat := 18432107379212156928
def w68 : Nat := 17578393774649966592
def w69 : Nat := 14766965554206919918
def w70 : Nat := 17216886076613765802
def w71 : Nat := 17294086455919964160
def w72 : Nat := 8608386744170521122
def w73 : Nat := 26177224379793420
def w74 : Nat := 68962400102318320
def w75 : Nat := 14974412466062085324
def w76 : Nat := 18442240478376099840
def w77 : Nat := 18432387754677305088
def w78 : Nat := 13889326430589865164
def w79 : Nat := 2459715994191571626
def w80 : Nat := 12249978636421081770
def w81 : Nat := 6124988953138320640
def w82 : Nat := 3674993371882992384
def w83 : Nat := 18302009641510227148
def w84 : Nat := 18408462381651328768
def w85 : Nat := 18084767257870336000
def w86 : Nat := 18394107449893519172
def w87 : Nat := 18413248332429852620
def w88 : Nat := 11719107999768421026
def w89 : Nat := 18446687779573189836
def w90 : Nat := 723578337436019370
def w91 : Nat := 38281473014890700
def w92 : Nat := 18446612720724707464
def w93 : Nat := 14902075604643794638
def w94 : Nat := 14916149568230969088
def w95 : Nat := 13889313184910721216
def w96 : Nat := 14178673876263027908
def w97 : Nat := 71214045297705164
def w98 : Nat := 70932776479359228
def w99 : Nat := 17506321826814554866
def w100 : Nat := 18377781652132396810
def w101 : Nat := 6187102340690804940
def w102 : Nat := 67555025218437360
def w103 : Nat := 6727546665606908940
def w104 : Nat := 33495522236366848
def w105 : Nat := 14178669461036646592
def w106 : Nat := 17868014964358770928
def w107 : Nat := 3688504376926679856
def w108 : Nat := 70369817935872250
def w109 : Nat := 17149970090989514478
def w110 : Nat := 14468034567615334600
def w111 : Nat := 3617008641903833650
def w112 : Nat := 18437173705455828940
def w113 : Nat := 18378344610675883788
def w114 : Nat := 12153149036796881064
def w115 : Nat := 6076574518398440532
def w116 : Nat := 12587190073825341102
def w117 : Nat := 12249977906276641280
def w118 : Nat := 11574427654092267680
def w119 : Nat := 14699973487531969536
def w120 : Nat := 18275885399847009520
def w121 : Nat := 17940362863843014904
def w122 : Nat := 18379188984066604800
def w123 : Nat := 2521771846362145314
def w124 : Nat := 578937728797297868
def w125 : Nat := 12316782909945938124
def w126 : Nat := 12288352837779914700
def w127 : Nat := 17578658688232845552
def w128 : Nat := 13455272147882261178
def w129 : Nat := 18275886499358637552
def w130 : Nat := 18408182006186180608
def w131 : Nat := 4971767573646361668
def w132 : Nat := 9871759028214794376
def w133 : Nat := 17213020425657839328
def w134 : Nat := 15983518966682279376
def w135 : Nat := 18443928228725128960
def w136 : Nat := 4268016110923352586
def w137 : Nat := 1012760212119882764
def w138 : Nat := 3544667365259161648
def w139 : Nat := 12659524727630441130
def w140 : Nat := 724527645467740686
def w141 : Nat := 18085032171453214960
def w142 : Nat := 17365863605790044400
def w143 : Nat := 5787213827046133840
def w144 : Nat := 9836142994724552688
def w145 : Nat := 264913582878960
def w146 : Nat := 506373483220369408
def w147 : Nat := 13524516048731159472
def w148 : Nat := 5714861512335508548
def w149 : Nat := 38281180957114504
def w150 : Nat := 8606510212828919664
def w151 : Nat := 16204214169021509358
def w152 : Nat := 4919319400110419694
def w153 : Nat := 18379471558555009024
def w154 : Nat := 18441957903887695616
def w155 : Nat := 17506054705618485248
def w156 : Nat := 3399973773903864354
def w157 : Nat := 14901859258551110154
def w158 : Nat := 3727573847591551146
def w159 : Nat := 14754073788958179312
def w160 : Nat := 14766740961777025194
def w161 : Nat := 6144317044709195724
def w162 : Nat := 14719113785952750592
def w163 : Nat := 12295108391841366000
def w164 : Nat := 3679778446488187648
def w165 : Nat := 11574438692158220970
def w166 : Nat := 12295014589755599520
def w167 : Nat := 6147507294877799760
def w168 : Nat := 1083695196212432650
def w169 : Nat := 17364456273855836410
def w170 : Nat := 1084258154755919628
def w171 : Nat := 17365019232399323388
def w172 : Nat := 18229710309516177648
def w173 : Nat := 17207390840222969548
def w174 : Nat := 17149969068787297792
def w175 : Nat := 6845575888801652480
def w176 : Nat := 13522827173100698538
def w177 : Nat := 18062524867779689130
def w178 : Nat := 18216212550151634124
def w179 : Nat := 18230795596212521984
def w180 : Nat := 11600693182999687420
def w181 : Nat := 15983500206265126080
def w182 : Nat := 12250071364765024000
def w183 : Nat := 69806859392385272
def w184 : Nat := 10344636989198796936
def w185 : Nat := 1080880403494997760
def w186 : Nat := 66991044472733696
def w187 : Nat := 18378907569219370766
def w188 : Nat := 17433715636587003904
def w189 : Nat := 1081443362038484738
def w190 : Nat := 9570295239278626
def w191 : Nat := 18437172829282500352
def w192 : Nat := 14178457530170343424
def w193 : Nat := 3544614382542585856
def w194 : Nat := 68961369310167040
def w195 : Nat := 17709549861013353924
def w196 : Nat := 792363097690933770
def w197 : Nat := 18182435037542415444
def w198 : Nat := 18441902704967994572
def w199 : Nat := 19365474966228172
def w200 : Nat := 38505773387009228
def w201 : Nat := 18437117630362799308
def w202 : Nat := 6076759957906455804
def w203 : Nat := 12587011257156897804
def w204 : Nat := 6147694899049332720
def w205 : Nat := 12153241756550888700
def w206 : Nat := 18420566501437407138
def w207 : Nat := 18441865175543753386
def w208 : Nat := 12302426809957023744
def w209 : Nat := 9757796331596458
def w210 : Nat := 38468243962768042
def w211 : Nat := 18427509951728167594
def w212 : Nat := 2459528347070365696
def w213 : Nat := 17651002172490708212
def w214 : Nat := 14355223815585792
def w215 : Nat := 57420895262343168
def w216 : Nat := 23925373025976320
def w217 : Nat := 3684788551609941930
def w218 : Nat := 14738310889611001770
def w219 : Nat := 47850746051952640
def w220 : Nat := 15982393049595305420
def w221 : Nat := 17072280789786094828
def w222 : Nat := 11596945995831746800
def w223 : Nat := 18275832417130433728
def w224 : Nat := 13526767882905107384
def w225 : Nat := 18010169723235400176
def w226 : Nat := 6985189607586423024
def w227 : Nat := 18446630828306831616
def w228 : Nat := 7421650712657854464
def w229 : Nat := 18374967890207113200
def w230 : Nat := 18374702976624234240
def w231 : Nat := 17361657973812822000
def w232 : Nat := 17361377598347673840
def w233 : Nat := 17361588498421825728
def w234 : Nat := 14771187532829674700
def w235 : Nat := 15408438049798210756
def w236 : Nat := 15948878251545709636
def w237 : Nat := 3599837285341016304
def w238 : Nat := 17050906300917021936
def w239 : Nat := 2374858186411028720
def w240 : Nat := 6701369441227115520
def w241 : Nat := 71214251456135420
def w242 : Nat := 11600605153349968108
def w243 : Nat := 2497847057451721386
def w244 : Nat := 18420003886491303920
def w245 : Nat := 6845487927871409920
def w246 : Nat := 6944656592455360608
def w247 : Nat := 17795682518166861558
def w248 : Nat := 434041037028460038
def w249 : Nat := 10416984888683040912
def w250 : Nat := 7349986743765984768
def w251 : Nat := 18403677745132797798
def w252 : Nat := 28710885717835878
def w253 : Nat := 11024980115648977152
def w254 : Nat := 7378585041211097088
def w255 : Nat := 18446575191300466278
def w256 : Nat := 112588272723558
def w257 : Nat := 11067877561816645632
def w258 : Nat := 18446727516610621680
def w259 : Nat := 18374686483949813760
def w260 : Nat := 18446742978492890880
def w261 : Nat := 280375465148160
def w262 : Nat := 17303110293880110882
def w263 : Nat := 723108991999737804
def w264 : Nat := 17725324588700467404
def w265 : Nat := 14974134298210127822
def w266 : Nat := 13890439101997695172
def w267 : Nat := 13891565019084669128
def w268 : Nat := 3472891254771167282
def w269 : Nat := 14468025737162571968
def w270 : Nat := 14738254084373531648
def w271 : Nat := 3617006434290642992
def w272 : Nat := 3684563521093382912
def w273 : Nat := 2450014272953004800
def w274 : Nat := 17654374426193489920
def w275 : Nat := 9800057091812019200
def w276 : Nat := 8574909767602942720
def w277 : Nat := 8606435171160306480
def w278 : Nat := 12659248767391674286
def w279 : Nat := 11574990612635754658
def w280 : Nat := 11576679488266215592
def w281 : Nat := 5788339744133107796
def w282 : Nat := 12153140206344118432
def w283 : Nat := 12288258503118203392
def w284 : Nat := 6076570103172059216
def w285 : Nat := 6144129251559101696
def w286 : Nat := 11719105792155230368
def w287 : Nat := 12259548055487031808
def w288 : Nat := 5859552896077615184
def w289 : Nat := 6129774027743515904
def w290 : Nat := 9847833655188818056
def w291 : Nat := 9857403804399208584
def w292 : Nat := 2497846473336168994
def w293 : Nat := 2464350951099802146
def w294 : Nat := 11577242403860029600
def w295 : Nat := 4957412349830775876
def w296 : Nat := 4923916827594409028
def w297 : Nat := 17207390986251857646
def w298 : Nat := 17197820837041467118
def w299 : Nat := 5788621201930014800
def w300 : Nat := 13892690884632035520
def w301 : Nat := 3473172721158008880
def w302 : Nat := 18412967080791375872
def w303 : Nat := 9838113388281462784
def w304 : Nat := 18441958926089912302
def w305 : Nat := 1229764173535182848
def w306 : Nat := 62205969867538432
def w307 : Nat := 18393826782370594816
def w308 : Nat := 19140590478557252
def w309 : Nat := 4919056694140731392
def w310 : Nat := 18427602680072109824
def w311 : Nat := 18070969245931993800
def w312 : Nat := 18028747355170470450
def w313 : Nat := 3617229403222899450
def w314 : Nat := 14468089757945101050
def w315 : Nat := 18014674465325120250
def w316 : Nat := 778571665642490574
def w317 : Nat := 18206079296368868520
def w318 : Nat := 17555862178641408930
def w319 : Nat := 3708432819026329600
def w320 : Nat := 14761955157027389440
def w321 : Nat := 17339139675023015850
def w322 : Nat := 14766740231632584704
def w323 : Nat := 3727573117447110656
def w324 : Nat := 913681716079365294
def w325 : Nat := 1130122761900851370
def w326 : Nat := 940421143088401420
def w327 : Nat := 17940367279069396220
def w328 : Nat := 18158791861047721212
def w329 : Nat := 936480493413534732
def w330 : Nat := 6158391016886304768
def w331 : Nat := 17348147020308742092
def w332 : Nat := 12316782033772609536
def w333 : Nat := 6187101464517476352
def w334 : Nat := 1139130107186577612
def w335 : Nat := 3688729501932519408
def w336 : Nat := 14973571339666640844
def w337 : Nat := 1224997790627664128
def w338 : Nat := 15914838024376868060
def w339 : Nat := 12610271374108307200
def w340 : Nat := 9982943851654580874
def w341 : Nat := 18388477864458649392
def w342 : Nat := 16932104112457837306
def w343 : Nat := 13902824189954408688
def w344 : Nat := 9983054232314113774
def w345 : Nat := 14902110926454845166
def w346 : Nat := 18410996687234465776
def w347 : Nat := 9151330937621974784
def w348 : Nat := 17938118726250463216
def w349 : Nat := 8138005559345414384
def w350 : Nat := 9184826459858341632
def w351 : Nat := 4123552111339883724
def w352 : Nat := 13904231358679859392
def w353 : Nat := 6849692511876611852
def w354 : Nat := 18299810772872985840
def w355 : Nat := 2350932813385052400
def w356 : Nat := 18275867464063577248
def w357 : Nat := 15928611812699655180
def w358 : Nat := 12261800035689867818
def w359 : Nat := 18387915807858294784
def w360 : Nat := 26177499257700428
def w361 : Nat := 12150989905197071600
def w362 : Nat := 17070046599337802992
def w363 : Nat := 18420510280315489408
def w364 : Nat := 17721946837439545536
def w365 : Nat := 17330132329737289608
def w366 : Nat := 18444475716796412144
def w367 : Nat := 36293710610231536
def w368 : Nat := 1121115416615125128
def w369 : Nat := 8606660296166146032
def w370 : Nat := 9259665749612490992
def w371 : Nat := 9800113166905048832
def w372 : Nat := 69525350055870704
def w373 : Nat := 18376937184252395264
def w374 : Nat := 18444642395887274120
def w375 : Nat := 5136148960083657796
def w376 : Nat := 8576954859231082240
def w377 : Nat := 4933486976804799556
def w378 : Nat := 17357154365594468334
def w379 : Nat := 1148137452472303854
def w380 : Nat := 1229764104815706096
def w381 : Nat := 17213039186074992624
def w382 : Nat := 4203355644554990
def w383 : Nat := 17153909718462164480
def w384 : Nat := 17365035742253613056
def w385 : Nat := 1094093380757946402
def w386 : Nat := 15983556487516585968
def w387 : Nat := 2459246803374112752
def w388 : Nat := 17213583384201326306
def w389 : Nat := 18442840957753893410
def w390 : Nat := 16348892307084472046
def w391 : Nat := 15928630452857724160
def w392 : Nat := 17159540240199905006
def w393 : Nat := 17312117639165837124
def w394 : Nat := 1103100726043672644
def w395 : Nat := 13524591090399772656
def w396 : Nat := 4918212200490926064
def w397 : Nat := 18443441437131686980
def w398 : Nat := 13478071921648843520
def w399 : Nat := 14483515691338025160
def w400 : Nat := 3674711012142953010
def w401 : Nat := 361695121819107276
def w402 : Nat := 14349700487641850
def w403 : Nat := 18070969460680358650
def w404 : Nat := 18028748214163929850
def w405 : Nat := 56570947004070650
def w406 : Nat := 18085894033950769356
def w407 : Nat := 18070968386938534400
def w408 : Nat := 14771244905002828026
def w409 : Nat := 18028747140422105600
def w410 : Nat := 3745588589702611194
def w411 : Nat := 14482108316454144200
def w412 : Nat := 3673303637259072050
def w413 : Nat := 14844091759427899086
def w414 : Nat := 14195280899892823236
def w415 : Nat := 3675780665158336266
def w416 : Nat := 14702281405388881674
def w417 : Nat := 18430135954863095552
def w418 : Nat := 18446180904712667084
def w419 : Nat := 12297904441321516782
def w420 : Nat := 11718966712524218914
def w421 : Nat := 18377219535402500044
def w422 : Nat := 2252675987538124
def w423 : Nat := 18388759133276995328
def w424 : Nat := 14755142582980103168
def w425 : Nat := 3688785645745025792
def w426 : Nat := 14702226163519507660
def w427 : Nat := 9983018910503063246
def w428 : Nat := 18432681367231662602
def w429 : Nat := 737194002242800138
def w430 : Nat := 778570823828900362
def w431 : Nat := 18391304545645562378
def w432 : Nat := 17709549019199763712
def w433 : Nat := 17668172197613663488
def w434 : Nat := 14192466150125061316
def w435 : Nat := 14846906509195661006
def w436 : Nat := 217016837727256490
def w437 : Nat := 23922057311223036
def w438 : Nat := 18206079657146121468
def w439 : Nat := 867224034080260010
def w440 : Nat := 18423676375588015116
def w441 : Nat := 890881547175791628
def w442 : Nat := 14956397775490632840
def w443 : Nat := 4552913970476823330
def w444 : Nat := 14954990400606751880
def w445 : Nat := 4551506595592942370
def w446 : Nat := 1084817806174587916
def w447 : Nat := 13898333775875591406
def w448 : Nat := 14938383084919180356
def w449 : Nat := 18182435759096921340
def w450 : Nat := 913681020294663180
def w451 : Nat := 47565955360423164
def w452 : Nat := 18400876902469143564
def w453 : Nat := 9847908860066188526
def w454 : Nat := 18230009076031291562
def w455 : Nat := 17580646304608616618
def w456 : Nat := 14935568335151418436
def w457 : Nat := 13901148525643353326
def w458 : Nat := 6125175870115086080
def w459 : Nat := 17212982904823532736
def w460 : Nat := 13524365965393933104
def w461 : Nat := 18206078574814362624
def w462 : Nat := 17555861482856706816
def w463 : Nat := 12321286715732787452
def w464 : Nat := 6126301821561798412
def w465 : Nat := 11592266268184412352
def w466 : Nat := 724516641761525772
def w467 : Nat := 17215797654591294656
def w468 : Nat := 13527180715161695024
def w469 : Nat := 15408433634571829440
def w470 : Nat := 18378626085652659980
def w471 : Nat := 58547619803168960
def w472 : Nat := 17365300707376099580
def w473 : Nat := 3659226237698060
def w474 : Nat := 17303093861335232560
def w475 : Nat := 8463724059399893040
def w476 : Nat := 69806876572254460
def w477 : Nat := 14178722443753222384
def w478 : Nat := 18182434676765162496
def w479 : Nat := 17533062009737835264
def w480 : Nat := 6196109746106073340
def w481 : Nat := 12252323216118841100
def w482 : Nat := 15984907581149007040
def w483 : Nat := 8607842546044187440
def w484 : Nat := 12177637359776409768
def w485 : Nat := 6124706739427169364
def w486 : Nat := 12176792934846081192
def w487 : Nat := 6123862314496840788
def w488 : Nat := 12538213427866283694
def w489 : Nat := 11745285172608606882
def w490 : Nat := 11741907472887292578
def w491 : Nat := 12541591127587597998
def w492 : Nat := 12650517382344714888
def w493 : Nat := 6867801708908467524
def w494 : Nat := 12649672957414386312
def w495 : Nat := 6866957283978138948
def w496 : Nat := 18446463479201071308
def w497 : Nat := 11592453382729673454
def w498 : Nat := 12623495346487536162
def w499 : Nat := 12620117646766221858
def w500 : Nat := 11595831082450987758
def w501 : Nat := 17212945383989226144
def w502 : Nat := 15983368883345053008
def w503 : Nat := 17216323083710540448
def w504 : Nat := 15986746583066367312
def w505 : Nat := 13524497288314006176
def w506 : Nat := 8606472691994613072
def w507 : Nat := 18420566492847472544
def w508 : Nat := 13525341713244334752
def w509 : Nat := 8607317116924941648
def w510 : Nat := 17940089119807373312
def w511 : Nat := 9799982909136865416
def w512 : Nat := 18441677528422547456
def w513 : Nat := 18374388447579140336
def w514 : Nat := 17221746210067443438
def w515 : Nat := 68117983761924338
def w516 : Nat := 18443084843176886258
def w517 : Nat := 18436892453817352192
def w518 : Nat := 18384537008625352448
def w519 : Nat := 18302049378547658992
def w520 : Nat := 2449995727284216354
def w521 : Nat := 68680942305411316
def w522 : Nat := 17650732843681447936
def w523 : Nat := 52635820657147904
def w524 : Nat := 18427322304606961664
def w525 : Nat := 18157371240484696304
def w526 : Nat := 4899991454568432708
def w527 : Nat := 3978648796731473920
def w528 : Nat := 14829509151453675520
def w529 : Nat := 18376093858833694720
def w530 : Nat := 18374348710541708492
def w531 : Nat := 289581452671372492
def w532 : Nat := 18445335603609009920
def w533 : Nat := 14901848220485156864
def w534 : Nat := 4268005072857399296
def w535 : Nat := 18377501233717575680
def w536 : Nat := 14738029784001413120
def w537 : Nat := 3684507446000353280
def w538 : Nat := 18441958634032136106
def w539 : Nat := 18427603410216550314
def w540 : Nat := 17362783942439403520
def w541 : Nat := 18445320141726740720
def w542 : Nat := 14762180333572836556
def w543 : Nat := 14738254960546860236
def w544 : Nat := 3679722371395158016
def w545 : Nat := 14718889485580632064
def w546 : Nat := 17364191317323284480
def w547 : Nat := 18443912766842859760
def w548 : Nat := 9570879354831018
def w549 : Nat := 38281326986002602
def w550 : Nat := 16204163393918124224
def w551 : Nat := 18441958780061024204
def w552 : Nat := 66991920646062284
def w553 : Nat := 18394108034009071564
def w554 : Nat := 19141174594109644
def w555 : Nat := 70369774986199280
def w556 : Nat := 12288071586141437952
def w557 : Nat := 12259361138510266368
def w558 : Nat := 18302062624226802940
def w559 : Nat := 578725797930994700
def w560 : Nat := 6144035793070718976
def w561 : Nat := 6129680569255133184
def w562 : Nat := 6293499005738876928
def w563 : Nat := 12369980804383309824
def w564 : Nat := 18375530908880142336
def w565 : Nat := 18374311181117467306
def w566 : Nat := 144865785184168618
def w567 : Nat := 18445898553562562304
def w568 : Nat := 12586998011477753856
def w569 : Nat := 6727533419927764992
def w570 : Nat := 18378064183671128064
def w571 : Nat := 18157293974023023274
def w572 : Nat := 578900199373056682
def w573 : Nat := 18443365278771576576
def w574 : Nat := 17362220992485851136
def w575 : Nat := 18445883091680293104
def w576 : Nat := 11592442327483850976
def w577 : Nat := 17364754267276836864
def w578 : Nat := 18443349816889307376
def w579 : Nat := 66991774617174186
def w580 : Nat := 18384537738769792938
def w581 : Nat := 70932724939751664
def w582 : Nat := 52636550801588394
def w583 : Nat := 18413248186400964522
def w584 : Nat := 68399450148765936
def w585 : Nat := 6151635617443676160
def w586 : Nat := 12299049110235709440
def w587 : Nat := 3692670220326862848
def w588 : Nat := 14758014507352522752
def w589 : Nat := 18445242875265067690
def w590 : Nat := 3002396888967850
def w591 : Nat := 18445843354642861260
def w592 : Nat := 3602876266761420
def w593 : Nat := 18446744069414584320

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
def s0_d_2 : List (List Nat) := [[w0,w3]]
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

def s1_T : Nat := 3182967604875373612
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s1_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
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
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,32]
def s1_QM : List Nat := [1,2,16,64,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 31 2 5 32 33 1023 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_d_3 : List (List Nat) := [[w0,w3,w1]]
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

def s2_T : Nat := 11140386617063807642
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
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
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,4,7],[0,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,16,128]
def s2_QM : List Nat := [1,32,64]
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
def s2_d_3 : List (List Nat) := [[w0,w3,w1]]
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

def s3_T : Nat := 3327647950551526958
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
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
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,32]
def s3_QM : List Nat := [1,16,64,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 2 4 16 17 255 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_d_2 : List (List Nat) := [[w0,w3,w1]]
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
def s4_d_2 : List (List Nat) := [[w0,w3,w1]]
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

def s5_T : Nat := 11158964248998877916
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (3689348814741910323,4,[3,2,0],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (17361641481138401520,4,[3,0,1],true) := mkSlice (w := 4) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (6148914691236517205,3,[2,1,3],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_4 : SliceProp true s5_R s5_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_Z : List SliceD := [(3689348814741910323,4,[3,2,0],false),(17361641481138401520,4,[3,0,1],true),(18374966859414961920,4,[0,1,2],false),(6148914691236517205,3,[2,1,3],false),(1085102592571150095,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_Z_ok : ∀ p ∈ s5_Z, SliceProp true s5_R s5_T p := by
  intro p hp
  simp only [s5_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact s5_s_0
  · exact s5_s_1
  · exact s5_s_2
  · exact s5_s_3
  · exact s5_s_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,1)]),(0,[(1,0,1)]),(1,[]),(1,[(2,0,1)]),(1,[(0,0,2)]),(1,[(3,0,2)]),(2,[]),(2,[(3,1,2)]),(2,[(1,1,2)]),(3,[]),(4,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,4,6,7,9,11,12,15],[0,1,5,8,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,16,64,128,512,2048,4096,32768]
def s5_QM : List Nat := [1,2,32,256,1024,8192,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 13 13 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_P : List (List Nat) := [[0,4,12,8,11,9,1,2,13,14,6,15,19,5,16,21],[7,3,17,18,20,22,23,25,28,29,31,32,34,35,36,10],[24,26,27,30,33,37,38,39,40,41,42,43,44,45,46,47]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_d_3 : List (List Nat) := [[w43,w0,w173,w2],[w43,w0,w220,w2],[w0,w128,w3,w94],[w43,w0,w94,w336]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 1 [91]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 4 = s5_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_d_4_0 : List (List Nat) := [[w117,w3,w12,w1,w2],[w81,w3,w12,w1,w2],[w0,w3,w174,w12,w1],[w0,w3,w174,w1,w2],[w0,w3,w174,w1],[w41,w0,w3,w12,w1],[w337,w0,w3,w1,w2],[w0,w3,w39,w1,w2],[w6,w81,w3,w1,w2],[w0,w3,w221,w1,w2],[w175,w0,w3,w1,w2],[w175,w0,w3,w1],[w81,w118,w3,w1,w2],[w0,w3,w338,w1,w2],[w0,w339,w3,w1,w2],[w143,w117,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_0 : LevelN true s5_T 4 s5_d_4_0 := levelStep_fast (nl := 4) (nx := s5_x_3) (decHints s5_P 14 [158236508004705027]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_d_4_1 : List (List Nat) := [[w143,w81,w3,w1,w2],[w0,w3,w173,w1,w2],[w117,w0,w3,w31,w2],[w43,w117,w0,w3,w2],[w0,w3,w220,w1,w2],[w81,w0,w3,w31,w2],[w43,w81,w0,w3,w2],[w82,w81,w0,w3,w1],[w0,w128,w3,w1,w2],[w0,w3,w94,w1,w2],[w0,w3,w94,w1],[w43,w0,w128,w3,w2],[w43,w340,w0,w3,w2],[w43,w0,w3,w341],[w43,w0,w3,w94,w2],[w43,w0,w3,w94]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_1 : LevelN true s5_T 4 s5_d_4_1 := levelStep_fast (nl := 4) (nx := s5_x_3) (decHints s5_P 47 [8142596745965503153,7719744986945301152,2357440982877408850,121328242]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_d_4_2 : List (List Nat) := [[w0,w176,w3,w1,w2],[w0,w3,w1,w177,w2],[w0,w3,w1,w178,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_2 : LevelN true s5_T 4 s5_d_4_2 := levelStep_fast (nl := 4) (nx := s5_x_3) (decHints s5_P 2 [2]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_d_4 : List (List Nat) := (s5_d_4_0 ++ (s5_d_4_1 ++ s5_d_4_2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := (LevelN_append s5_l_4_0 (LevelN_append s5_l_4_1 s5_l_4_2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_4 : 35 = s5_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_d_5 : List (List Nat) := [[w0,w3,w12,w1,w2],[w6,w0,w3,w1,w2],[w118,w0,w3,w1,w2],[w143,w0,w3,w1,w2],[w117,w0,w3,w1,w2],[w81,w0,w3,w1,w2],[w0,w3,w31,w2],[w43,w0,w3,w1,w2],[w43,w0,w3,w2],[w82,w0,w3,w1,w2],[w0,w3,w71,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 35) (nx := s5_x_4) (decHints s5_P 238 [2382967430261376000,4612164549514836747,12970437962151104832,16376236155307364356,1305116182782458688,16233158001731726337,327640382451924400,12974375421015761172,1234016654743265487,2021611470068618050,18094920007316390700,4747108471870868556,13556084613788549804,1298444140582867660,3442192747248599570,5765387423628401933,148935670846275808,1316128613407407152,5398684252523778]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_x_5 := toC16 s5_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_5 : 11 = s5_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_d_6 : List (List Nat) := [[w0,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := levelStep_fast (nl := 11) (nx := s5_x_5) (decHints s5_P 26 [10030496288703449472,13522905624940124944,305]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_x_6 := toC16 s5_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_6 : 1 = s5_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_l_6 (by decide +kernel)

def s6_T : Nat := 2893606913523066920
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s6_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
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
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,5],[1,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,32]
def s6_QM : List Nat := [2,4,16,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 15 2 4 16 17 255 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_d_3 : List (List Nat) := [[w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [480]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 1 = s6_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 1880844493789993498
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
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
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,16]
def s7_QM : List Nat := [1,4,32,64,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 31 2 5 32 33 1023 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_3 : List (List Nat) := [[w0,w3,w1]]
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

def s8_T : Nat := 1930384845616847562
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (3689348814741910323,4,[3,0,2],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (17361641481138401520,4,[1,0,3],false) := mkSlice (w := 4) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_4 : SliceProp true s8_R s8_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_5 : SliceProp true s8_R s8_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s8_B s4_B s4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false),(3689348814741910323,4,[3,0,2],false),(17361641481138401520,4,[1,0,3],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,3,[0,2,3],false),(71777214294589695,3,[1,0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_Z_ok : ∀ p ∈ s8_Z, SliceProp true s8_R s8_T p := by
  intro p hp
  simp only [s8_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s8_s_0
  · exact s8_s_1
  · exact s8_s_2
  · exact s8_s_3
  · exact s8_s_4
  · exact s8_s_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(1,[]),(1,[(1,0,1)]),(1,[(3,0,2),(1,1,3)]),(1,[(3,0,2)]),(1,[(0,0,2)]),(2,[]),(2,[(1,0,1)]),(2,[(3,1,2)]),(3,[]),(3,[(0,1,2)]),(3,[(3,1,2)]),(4,[]),(5,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,6,7,11,12],[0,2,4,5,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,64,128,2048,4096]
def s8_QM : List Nat := [1,4,16,32,256,1024,8192,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 18 18 511 6 9 512 35253226045953 18014398509481983 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_P : List (List Nat) := [[10,5,13,0,16,17,19,18,20,22,23,2,3,8,21,1],[24,25,15,26,27,9,4,7,6,11,12,14,28,29,30,31]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_d_3 : List (List Nat) := [[w0,w3,w56,w71],[w43,w222,w0,w2],[w3,w342,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [203]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 3 = s8_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_d_4 : List (List Nat) := [[w0,w3,w56,w1,w2],[w0,w3,w12,w71,w1],[w102,w0,w3,w12,w1],[w222,w0,w3,w1,w2],[w81,w0,w95,w1,w2],[w43,w81,w0,w1,w2],[w0,w128,w3,w1,w2],[w43,w0,w128,w1,w2],[w43,w0,w94,w1,w2],[w0,w176,w3,w1,w2],[w0,w343,w3,w1,w2],[w0,w3,w1,w177,w2],[w0,w3,w71,w1,w177],[w0,w3,w71,w1,w178]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 3) (nx := s8_x_3) (decHints s8_P 22 [10209766277766411281,86720531]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 14 = s8_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_d_5 : List (List Nat) := [[w0,w3,w12,w1,w2],[w143,w0,w3,w1,w2],[w81,w0,w3,w1,w2],[w0,w95,w1,w2],[w43,w0,w3,w1,w2],[w43,w0,w1,w2],[w82,w0,w3,w1,w2],[w0,w3,w71,w1,w2],[w0,w3,w71,w1],[w102,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 14) (nx := s8_x_4) (decHints s8_P 193 [8161666995789697251,3549983333035430912,4697850360343372371,3684858959018067220,885834753719477673,5022426187239070027,135464321357504771,16216132622189936865,827267180175588160,2017684252878126602,5993220527079112929,167236819191157285,12953948037292499518,166076469537267793,9080026200818190306]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 10 = s8_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_d_6 : List (List Nat) := [[w0,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 10) (nx := s8_x_5) (decHints s8_P 28 [266138040999809907,11178087568339245713,0]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_x_6 := toC16 s8_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_6 : 1 = s8_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 7 := lowSearch s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 13744632839234567870
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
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
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,4,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,16,128]
def s9_QM : List Nat := [1,64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 3 4 2 4 85 255 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_d_3 : List (List Nat) := [[w0,w3,w1]]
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

def s10_T : Nat := 7957419012188434030
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (17361641481138401520,3,[0,1],false) := mkSlice (w := 4) s10_B s0_B s0_L (by decide +kernel)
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
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,32,64]
def s10_QM : List Nat := [1,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 3 5 2 4 341 1023 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_d_3 : List (List Nat) := [[w0,w3,w1]]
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

def s11_T : Nat := 11238904362174028792
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (3689348814741910323,4,[2,3,0],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (17361641481138401520,4,[3,0,1],true) := mkSlice (w := 4) s11_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (18374966859414961920,4,[2,1,0],true) := mkSlice (w := 8) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (6148914691236517205,3,[2,3,1],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SliceProp true s11_R s11_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[2,3,0],false),(17361641481138401520,4,[3,0,1],true),(18374966859414961920,4,[2,1,0],true),(6148914691236517205,3,[2,3,1],false),(1085102592571150095,3,[0,3,1],false)]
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
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(3,0,2)]),(1,[]),(2,[]),(2,[(2,0,2)]),(3,[]),(4,[]),(5,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,4,5,6,8,9,11,12,15],[0,1,2,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,16,32,64,256,512,2048,4096,32768]
def s11_QM : List Nat := [1,2,4,1024,8192,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 8 8 63 9 6 64 285942833483841 18014398509481983 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_P : List (List Nat) := [[0,2,3,5,6,7,9,8,10,11,12,13,14,1,4,15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_d_4 : List (List Nat) := [[w0,w3,w39,w1,w2],[w6,w82,w0,w1,w2],[w0,w3,w221,w1,w2],[w175,w0,w3,w1,w2],[w0,w3,w173,w1,w2],[w0,w3,w94,w1,w2],[w82,w0,w3,w71,w1],[w0,w3,w1,w178,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 14 [1162266739474514]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 8 = s11_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_d_5 : List (List Nat) := [[w6,w0,w3,w1,w2],[w118,w0,w3,w1,w2],[w117,w0,w3,w1,w2],[w43,w0,w3,w1,w2],[w82,w0,w3,w1,w2],[w0,w3,w71,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 8) (nx := s11_x_4) (decHints s11_P 112 [1009214460061289985,329664372676821601,5918878492049670670,1315055502127793152,4981282544800707854,3113691676306125824,12755324656090812731,38681064453396]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_5 : 6 = s11_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_d_6 : List (List Nat) := [[w0,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 6) (nx := s11_x_5) (decHints s11_P 24 [10457643142659573505,9429557553]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_x_6 := toC16 s11_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_6 : 1 = s11_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 7 := lowSearch s11_B s11_l_6 (by decide +kernel)

def s12_T : Nat := 10272304543006887566
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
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
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,7],[0,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,128]
def s12_QM : List Nat := [1,32,64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 7 3 3 8 73 511 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_d_3 : List (List Nat) := [[w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_x_3 := toC16 s12_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_3 : 1 = s12_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 10083150472395262958
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s13_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false),(6148914691236517205,4,[1,2,3],false),(1085102592571150095,4,[0,1,3],false),(3689348814741910323,3,[0,3,2],false),(18374966859414961920,3,[2,1,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_Z_ok : ∀ p ∈ s13_Z, SliceProp true s13_R s13_T p := by
  intro p hp
  simp only [s13_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact s13_s_0
  · exact s13_s_1
  · exact s13_s_2
  · exact s13_s_3
  · exact s13_s_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[5,6,8,9,11,15],[0,4,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [32,64,256,512,2048,32768]
def s13_QM : List Nat := [1,16,1024,4096,8192,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 5 5 63 6 6 64 1090785345 68719476735 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_P : List (List Nat) := [[0,1,2,3,5,4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_d_3 : List (List Nat) := [[w176,w3,w1,w2]]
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
def s13_d_4 : List (List Nat) := [[w82,w0,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 5 [197140]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 1 = s13_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_d_5 : List (List Nat) := [[w0,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 1) (nx := s13_x_4) (decHints s13_P 17 [3833176818452398561,1966596]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 1 = s13_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 10011091778828929774
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s14_B s12_B s12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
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
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,5,9,15],[0,4,8,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,32,512,32768]
def s14_QM : List Nat := [1,16,256,1024,8192,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 63 4 6 64 266305 16777215 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_d_4 : List (List Nat) := [[w0,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [992]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_4 : 1 = s14_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 4485090715960753726
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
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
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,4,5],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,16,32]
def s15_QM : List Nat := [1,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 3 5 2 4 341 1023 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_3 : List (List Nat) := [[w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [480]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_x_3 := toC16 s15_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_3 : 1 = s15_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 790393795055717112
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s16_B s15_B s15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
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
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,6,9],[1,2,8,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,64,512]
def s16_QM : List Nat := [2,4,256,8192,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 31 3 5 32 1057 32767 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_d_4 : List (List Nat) := [[w0,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [1504]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 1 = s16_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 254457261656114056
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s17_B s7_B s7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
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
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,7,8,9],[0,2,5,6,10,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,128,256,512]
def s17_QM : List Nat := [1,4,32,64,1024,4096,8192,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 255 4 8 256 16843009 4294967295 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_d_4 : List (List Nat) := [[w0,w3,w1,w2]]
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

def s18_T : Nat := 1925881177268951738
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s18_B s10_B s10_L (by decide +kernel)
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
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[4,5,7,11,12],[0,6,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [16,32,128,2048,4096]
def s18_QM : List Nat := [1,64,1024,8192,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 63 5 6 64 17043521 1073741823 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_d_4 : List (List Nat) := [[w0,w3,w1,w2]]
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

def s19_T : Nat := 12537086763455000060
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s19_B s15_B s15_L (by decide +kernel)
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
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,5,6,8,10,11,15],[0,1,9,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,32,64,256,1024,2048,32768]
def s19_QM : List Nat := [1,2,512,16384]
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
def s19_d_4 : List (List Nat) := [[w0,w3,w1,w2]]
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

def s20_T : Nat := 17213583384201326306
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s20_B s4_B s4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_Z : List SliceD := [(1085102592571150095,3,[3,0,1],false)]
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
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,11,13,14],[2,3,4,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,2048,8192,16384]
def s20_QM : List Nat := [4,8,16,256,4096]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 31 4 5 32 33825 1048575 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_3 : List (List Nat) := [[w0,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_x_3 := toC16 s20_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_3 : 1 = s20_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 10004727753986272994
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (1085102592571150095,7,[3,0,4,1],false) := mkSlice (w := 0) s21_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (18446462603027742720,7,[3,2,0,1],true) := mkSlice (w := 16) s21_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (71777214294589695,7,[2,1,4,0],false) := mkSlice (w := 0) s21_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (17361641481138401520,6,[1,0,3,4],false) := mkSlice (w := 4) s21_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s21_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SliceProp true s21_R s21_T (6148914691236517205,5,[1,2,4,3],false) := mkSlice (w := 0) s21_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_6 : SliceProp true s21_R s21_T (12297829382473034410,5,[4,2,3,1],true) := mkSlice (w := 1) s21_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_7 : SliceProp true s21_R s21_T (3689348814741910323,5,[0,3,4,2],false) := mkSlice (w := 0) s21_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_8 : SliceProp true s21_R s21_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s21_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_9 : SliceProp true s21_R s21_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s21_B s20_B s20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_Z : List SliceD := [(1085102592571150095,7,[3,0,4,1],false),(18446462603027742720,7,[3,2,0,1],true),(71777214294589695,7,[2,1,4,0],false),(17361641481138401520,6,[1,0,3,4],false),(18374966859414961920,5,[0,1,2,4],false),(6148914691236517205,5,[1,2,4,3],false),(12297829382473034410,5,[4,2,3,1],true),(3689348814741910323,5,[0,3,4,2],false),(14757395258967641292,5,[0,2,3,4],false),(281470681808895,4,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_Z_ok : ∀ p ∈ s21_Z, SliceProp true s21_R s21_T p := by
  intro p hp
  simp only [s21_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s21_s_0
  · exact s21_s_1
  · exact s21_s_2
  · exact s21_s_3
  · exact s21_s_4
  · exact s21_s_5
  · exact s21_s_6
  · exact s21_s_7
  · exact s21_s_8
  · exact s21_s_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(2,1,3),(0,1,3),(2,2,5)]),(0,[(2,1,3),(0,1,3)]),(0,[(2,1,3),(1,0,4)]),(0,[(2,1,3)]),(0,[(3,1,3),(0,1,3)]),(0,[(3,1,3)]),(0,[(0,1,3),(1,2,4)]),(0,[(0,1,3),(2,2,4)]),(0,[(0,1,3)]),(0,[(0,1,3),(1,0,4)]),(0,[(1,0,3),(0,1,4)]),(0,[(1,0,1),(0,3,4)]),(0,[(3,0,1),(0,3,4)]),(0,[(0,1,2),(0,3,4)]),(0,[(0,1,3),(2,2,4),(1,1,3)]),(0,[(2,2,3),(2,1,4)]),(0,[(3,1,2)]),(0,[(3,1,2),(2,3,4)]),(0,[(0,1,3),(2,2,4),(1,2,3)]),(0,[(1,1,3)]),(0,[(0,1,3),(1,1,3)]),(0,[(2,0,3),(2,1,4)]),(0,[(1,2,3),(0,1,4)]),(0,[(3,1,2),(1,3,4)]),(0,[(3,1,2),(0,1,3)]),(0,[(2,0,1),(2,3,4)]),(0,[(1,1,2),(0,3,4)]),(0,[(0,1,3),(2,0,4)]),(0,[(3,0,2)]),(0,[(0,1,3),(1,2,3)]),(0,[(2,1,3),(1,1,3)]),(0,[(3,1,3),(1,1,3)]),(0,[(0,0,3),(1,1,4)]),(0,[(1,1,3),(3,1,2)]),(0,[(3,2,3),(1,1,4)]),(0,[(3,1,2),(3,0,3),(1,1,5)]),(0,[(3,0,3),(1,1,4)]),(0,[(0,2,3),(1,1,4)]),(0,[(3,0,1),(2,2,4)]),(0,[(3,0,1)]),(0,[(0,1,2),(1,0,4)]),(0,[(0,1,2)]),(0,[(0,1,2),(1,1,3)]),(0,[(0,1,2),(2,1,3)]),(0,[(3,1,2),(2,1,3)]),(0,[(1,1,3),(1,0,3)]),(0,[(0,0,1),(1,3,4)]),(0,[(2,1,2),(1,3,4)]),(0,[(3,0,1),(1,3,4)]),(0,[(0,1,2),(1,3,4)]),(0,[(3,0,3),(2,2,4)]),(0,[(3,0,3)]),(0,[(3,0,3),(1,1,3)]),(0,[(3,0,3),(3,0,2)]),(0,[(0,2,3),(1,0,4)]),(0,[(0,2,3)]),(0,[(1,1,3),(3,0,4)]),(0,[(1,1,3),(0,2,4)]),(0,[(1,0,1),(1,3,4)]),(0,[(3,1,2),(3,3,4)]),(0,[(1,1,3),(0,0,4)]),(0,[(0,0,2)]),(0,[(1,1,3),(3,2,4)]),(0,[(1,0,2)]),(0,[(2,1,3),(2,0,4)]),(0,[(3,0,1),(3,3,4)]),(0,[(0,0,3),(2,1,3),(1,0,5)]),(0,[(2,1,3),(1,0,4),(3,2,3)]),(0,[(3,0,3),(2,1,4)]),(0,[(1,0,1),(3,3,4)]),(0,[(3,1,3),(2,1,3),(1,0,5)]),(0,[(3,1,2),(2,1,3),(1,0,5)]),(0,[(0,1,2),(3,3,4)]),(0,[(2,1,3),(2,2,4)]),(0,[(0,2,3),(2,1,4)]),(0,[(2,1,3),(3,1,3)]),(0,[(0,0,3),(2,1,4)]),(0,[(3,2,3),(2,1,4)]),(0,[(2,1,3),(3,1,2),(2,3,5)]),(0,[(2,1,3),(3,1,2),(1,2,3)]),(0,[(2,1,3),(3,1,2),(0,0,3)]),(0,[(2,0,1),(1,3,4)]),(0,[(1,1,2),(3,3,4)]),(0,[(2,1,3),(0,0,3)]),(0,[(2,1,3),(1,2,4)]),(0,[(3,1,3),(1,0,4)]),(0,[(1,0,3),(3,1,4)]),(0,[(3,0,1),(2,3,4)]),(0,[(1,0,1),(2,3,4)]),(0,[(3,1,2),(0,3,4)]),(0,[(3,1,3),(2,2,4)]),(0,[(2,2,3),(1,1,4)]),(0,[(0,1,2),(2,3,4)]),(0,[(2,0,3),(1,1,4)]),(0,[(1,2,3),(3,1,4)]),(0,[(3,1,3),(3,1,2)]),(0,[(0,0,1),(2,3,4)]),(0,[(2,1,2),(2,3,4)]),(0,[(3,1,3),(1,2,4)]),(0,[(0,0,1)]),(0,[(0,0,2),(2,1,4)]),(0,[(2,0,2),(2,1,4)]),(0,[(2,1,2)]),(0,[(1,0,2),(0,1,4)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(0,0,3)]),(0,[(1,2,3),(3,0,4)]),(0,[(3,2,3)]),(0,[(2,2,3)]),(0,[(1,2,3)]),(0,[(3,0,2),(2,1,4)]),(0,[(2,0,2),(1,1,4)]),(0,[(1,0,1),(0,2,4)]),(0,[(3,1,2),(1,0,1)]),(0,[(3,1,2),(1,2,3)]),(0,[(3,1,2),(3,2,3)]),(0,[(3,1,2),(1,0,3)]),(0,[(3,0,3),(3,1,2)]),(0,[(3,1,2),(1,2,3),(3,0,5)]),(0,[(3,1,2),(0,2,3)]),(0,[(2,2,3),(3,1,2)]),(0,[(3,1,2),(1,0,2)]),(0,[(3,1,2),(2,0,2)]),(0,[(3,0,2),(3,1,2)]),(0,[(3,1,2),(1,0,1),(0,3,5)]),(0,[(1,0,1),(3,3,4),(3,1,2)]),(0,[(3,1,2),(3,2,3),(1,1,5)]),(0,[(3,1,2),(2,0,3)]),(0,[(3,1,2),(3,0,3),(2,1,5)]),(0,[(3,1,2),(0,0,3)]),(0,[(2,0,1)]),(0,[(1,0,1)]),(0,[(3,0,3),(2,0,1)]),(0,[(0,0,2),(1,1,4)]),(0,[(1,1,2)]),(0,[(3,2,3),(1,1,4),(2,1,3)]),(0,[(1,0,2),(3,1,4)]),(0,[(3,1,2),(1,0,4)]),(0,[(2,2,3),(1,1,2)]),(0,[(3,0,2),(1,1,4)]),(0,[(3,0,1),(1,0,1)]),(0,[(1,0,1),(0,0,3)]),(0,[(3,0,3),(1,0,1)]),(0,[(0,0,3),(2,0,1)]),(0,[(1,0,1),(3,2,4)]),(0,[(1,0,1),(2,2,4)]),(0,[(3,0,1),(0,2,4)]),(0,[(3,0,1),(3,1,2)]),(0,[(3,0,1),(1,2,4)]),(0,[(3,1,2),(0,1,2)]),(0,[(0,1,2),(2,0,4)]),(0,[(3,1,2),(1,3,4),(3,2,3),(1,1,6)]),(0,[(3,1,2),(2,3,4),(1,2,3)]),(0,[(2,2,3),(3,2,3),(1,1,5)]),(0,[(0,2,3),(1,1,2)]),(0,[(3,0,3),(1,0,3)]),(0,[(3,1,2),(2,2,3),(1,1,5)]),(0,[(3,1,2),(2,0,4)]),(0,[(0,0,2),(1,1,2)]),(0,[(0,0,2),(2,3,4)]),(0,[(2,0,2),(2,3,4)]),(0,[(3,0,2),(0,0,3)]),(0,[(1,0,2),(0,3,4)]),(0,[(0,2,3),(1,0,2)]),(0,[(3,0,2),(0,2,3)]),(0,[(3,0,2),(2,3,4)]),(0,[(2,0,2),(1,3,4)]),(0,[(1,0,3),(0,2,4)]),(0,[(0,0,2),(1,3,4)]),(0,[(1,0,2),(3,3,4)]),(0,[(3,0,2),(1,3,4)]),(0,[(1,0,3),(3,2,4)]),(0,[(3,0,2),(3,3,4)]),(0,[(3,0,3),(0,0,2)]),(0,[(3,0,2),(0,3,4)]),(0,[(3,0,3),(1,2,4)]),(0,[(3,0,3),(1,2,3)]),(0,[(2,2,3),(0,2,3)]),(0,[(0,2,3),(2,0,4)]),(0,[(2,2,3),(1,0,4)]),(0,[(2,2,3),(2,0,4)]),(0,[(0,0,1),(2,2,4)]),(0,[(0,0,3),(0,0,2)]),(0,[(2,0,3),(2,2,4)]),(1,[]),(1,[(2,2,3),(0,2,3)]),(1,[(2,2,3)]),(1,[(3,2,3),(0,2,3)]),(1,[(3,2,3)]),(1,[(0,2,3),(1,1,4)]),(1,[(0,2,3),(1,0,4)]),(1,[(0,2,3)]),(1,[(0,2,3),(2,0,4)]),(1,[(1,0,3),(0,2,4)]),(1,[(1,0,2),(0,3,4)]),(1,[(3,0,2),(0,3,4)]),(1,[(3,1,2),(0,3,4)]),(1,[(0,2,3),(1,2,3)]),(1,[(1,2,3),(3,1,4),(0,2,3)]),(1,[(0,2,3),(1,1,2)]),(1,[(0,2,3),(1,0,2)]),(1,[(0,2,3),(1,1,3)]),(1,[(0,2,3),(1,0,3)]),(1,[(0,2,3),(1,0,1)]),(1,[(2,1,3),(0,2,3)]),(1,[(2,0,3),(0,2,3)]),(1,[(1,2,3)]),(1,[(1,2,3),(3,1,4)]),(1,[(1,2,3),(3,0,4)]),(1,[(1,1,2)]),(1,[(1,1,2),(3,0,4)]),(1,[(1,0,2)]),(1,[(1,0,2),(1,0,1)]),(1,[(3,1,2),(0,2,3)]),(1,[(2,0,3),(2,2,4)]),(1,[(1,1,3)]),(1,[(1,1,3),(3,0,4)]),(1,[(1,0,3)]),(1,[(2,0,2),(2,3,4)]),(1,[(3,0,3)]),(1,[(1,0,1)]),(1,[(3,0,1)]),(1,[(2,2,3),(1,2,3)]),(1,[(3,2,3),(1,2,3)]),(1,[(3,1,2)]),(1,[(3,1,2),(1,2,3)]),(1,[(0,0,3),(1,2,4)]),(1,[(3,0,3),(1,2,4)]),(1,[(1,2,3),(0,1,4)]),(1,[(3,1,3)]),(1,[(0,0,2),(1,3,4)]),(1,[(3,0,2),(1,3,4)]),(1,[(1,0,2),(1,3,4)]),(1,[(1,2,3),(0,0,4)]),(1,[(2,2,3),(1,0,4)]),(1,[(2,2,3),(2,0,4)]),(1,[(2,2,3),(1,1,4)]),(1,[(0,2,3),(2,2,3),(1,0,5)]),(1,[(3,1,2),(0,2,3),(2,2,3),(1,0,6)]),(1,[(3,1,2),(3,0,3),(2,2,5)]),(1,[(3,0,3),(2,2,4)]),(1,[(1,0,2),(3,3,4)]),(1,[(3,0,2),(3,3,4)]),(1,[(0,2,3),(2,2,3),(2,0,5)]),(1,[(0,2,3),(0,1,2),(2,2,3),(2,0,6)]),(1,[(2,2,3),(3,2,3)]),(1,[(2,2,3),(1,1,2)]),(1,[(2,2,3),(1,0,2)]),(1,[(3,1,2),(2,2,3)]),(1,[(0,0,3),(2,2,4)]),(1,[(3,1,2),(2,2,3),(0,2,3)]),(1,[(2,2,3),(0,2,3),(0,1,2)]),(1,[(2,2,3),(0,1,2)]),(1,[(3,0,2),(2,2,3)]),(1,[(3,1,3),(2,2,3)]),(1,[(3,0,3),(2,2,3)]),(1,[(2,2,3),(1,0,1)]),(1,[(2,0,2),(1,3,4)]),(1,[(2,2,3),(2,1,4)]),(1,[(2,2,3),(0,1,3)]),(1,[(2,2,3),(0,0,3)]),(1,[(3,2,3),(1,1,4)]),(1,[(3,2,3),(1,0,4)]),(1,[(3,2,3),(2,0,4)]),(1,[(1,0,3),(3,2,4)]),(1,[(3,0,2),(2,3,4)]),(1,[(1,0,2),(2,3,4)]),(1,[(3,1,2),(3,2,3)]),(1,[(2,0,3),(1,2,4)]),(1,[(0,0,2),(2,3,4)]),(1,[(3,2,3),(2,1,4)]),(1,[(1,1,2),(0,3,4)]),(1,[(1,1,2),(3,3,4)]),(1,[(3,1,2),(1,3,4)]),(1,[(3,1,2),(2,3,4)]),(1,[(3,1,2),(1,0,4)]),(1,[(3,1,2),(3,3,4)]),(1,[(1,0,3),(3,1,2)]),(1,[(3,0,3),(3,1,2)]),(1,[(3,0,3),(1,0,2)]),(1,[(3,1,2),(1,0,2)]),(1,[(3,0,3),(1,0,3)]),(1,[(3,1,2),(3,0,3),(1,2,5)]),(1,[(3,1,2),(2,0,4)]),(1,[(3,0,2),(1,0,2)]),(1,[(2,0,2)]),(1,[(3,0,3),(2,0,2)]),(1,[(1,0,1),(2,0,2)]),(1,[(1,0,2),(0,0,3)]),(1,[(3,0,2)]),(1,[(1,0,2),(0,0,3),(1,1,5)]),(1,[(1,0,2),(3,1,4)]),(1,[(1,0,2),(0,1,4)]),(1,[(3,0,2),(1,1,4)]),(1,[(0,0,2)]),(1,[(3,0,2),(0,2,3)]),(1,[(2,0,3),(2,2,4),(2,2,3)]),(1,[(1,1,3),(3,2,4)]),(1,[(3,1,3),(1,2,4)]),(1,[(1,1,2),(2,3,4)]),(1,[(2,0,3)]),(1,[(0,0,3)]),(1,[(2,0,2),(1,1,4)]),(1,[(1,0,1),(3,2,4)]),(1,[(0,0,3),(1,1,4)]),(1,[(2,2,3),(1,0,4),(2,1,3),(2,2,6)]),(1,[(3,1,2),(2,2,3),(1,0,5)]),(1,[(3,1,2),(2,2,3),(2,0,5)]),(1,[(0,1,2),(2,2,3),(1,0,5)]),(1,[(0,1,2),(2,2,3),(2,0,5)]),(1,[(2,2,3),(0,0,3),(1,1,5)]),(1,[(0,2,3),(0,1,2)]),(1,[(0,1,2),(3,2,3)]),(1,[(3,1,2),(2,0,3)]),(1,[(3,1,2),(0,0,3)]),(1,[(0,1,2)]),(1,[(1,1,3),(0,2,4)]),(1,[(3,1,3),(2,2,4)]),(1,[(1,0,1),(0,2,4)]),(1,[(3,1,3),(1,0,4)]),(1,[(3,1,3),(2,0,4)]),(1,[(1,0,3),(3,1,4)]),(1,[(3,0,3),(1,1,4)]),(1,[(3,0,3),(2,1,4)]),(1,[(2,1,2)]),(1,[(3,0,3),(2,1,3)]),(1,[(2,0,2),(0,0,3)]),(1,[(1,0,1),(3,3,4)]),(1,[(1,0,1),(0,3,4)]),(1,[(2,0,2),(0,0,3),(1,1,5)]),(1,[(2,1,3)]),(1,[(0,1,3)]),(1,[(2,0,1)]),(2,[]),(2,[(3,1,3),(0,1,3),(2,2,5)]),(2,[(3,1,3),(0,1,3)]),(2,[(2,1,3),(0,1,3)]),(2,[(0,1,3),(1,0,4)]),(2,[(0,1,3),(1,2,4)]),(2,[(0,1,3),(2,2,4)]),(2,[(0,1,3)]),(2,[(0,1,2),(0,3,4)]),(2,[(0,1,3),(2,2,4),(1,1,3)]),(2,[(0,1,3),(2,2,4),(1,1,2)]),(2,[(1,1,3)]),(2,[(1,1,3),(3,0,4)]),(2,[(0,1,3),(1,1,3)]),(2,[(1,0,3)]),(2,[(3,1,3)]),(2,[(2,2,3),(1,1,4)]),(2,[(2,2,3),(1,0,4)]),(2,[(1,0,1)]),(2,[(2,1,3)]),(2,[(3,1,2)]),(2,[(3,0,2)]),(2,[(3,1,3),(1,1,3)]),(2,[(2,1,3),(1,1,3)]),(2,[(3,0,3)]),(2,[(1,1,3),(3,0,3),(2,2,5)]),(2,[(0,2,3)]),(2,[(0,2,3),(1,1,3)]),(2,[(0,2,3),(3,1,3)]),(2,[(2,2,3),(1,1,3)]),(2,[(2,2,3),(3,1,3)]),(2,[(3,0,1)]),(2,[(1,1,3),(0,0,4)]),(2,[(1,1,3),(0,2,4)]),(2,[(3,1,2),(3,3,4)]),(2,[(3,1,3),(1,0,4)]),(2,[(3,1,3),(2,2,3),(2,1,5)]),(2,[(3,1,2),(0,3,4)]),(2,[(3,1,3),(2,2,4)]),(2,[(1,0,1),(2,3,4)]),(2,[(3,1,3),(2,1,3)]),(2,[(3,1,3),(1,0,3)]),(2,[(3,1,3),(2,2,3),(1,0,5)]),(2,[(2,1,3),(2,2,4)]),(2,[(1,0,3),(0,2,4)]),(2,[(0,0,1),(0,1,3)]),(2,[(2,2,3)]),(2,[(2,2,3),(2,1,4)]),(2,[(3,0,1),(2,2,4)]),(2,[(0,1,2)]),(2,[(3,1,3),(2,0,4)]),(2,[(3,1,3),(0,0,1)]),(2,[(0,0,2)]),(2,[(3,1,3),(1,2,4)]),(2,[(2,1,2),(3,1,3)]),(2,[(2,1,3),(1,0,4)]),(2,[(0,1,2),(3,3,4)]),(2,[(2,1,3),(2,0,4)]),(2,[(2,1,3),(1,2,4)]),(2,[(1,0,3),(0,1,4)]),(2,[(1,0,3),(3,1,4)]),(2,[(3,0,3),(1,1,4)]),(2,[(3,0,3),(2,1,4)]),(2,[(3,0,1),(0,3,4)]),(2,[(3,0,2),(0,3,4)]),(2,[(3,0,3),(2,2,4)]),(2,[(3,0,3),(1,1,3)]),(2,[(3,0,3),(1,2,4)]),(2,[(1,0,1),(0,3,4)]),(2,[(3,0,1),(2,3,4)]),(2,[(0,1,2),(2,3,4)]),(2,[(0,0,1)]),(2,[(3,0,2),(2,3,4)]),(2,[(1,0,1),(3,3,4)]),(2,[(3,1,2),(1,3,4)]),(2,[(3,0,2),(1,3,4)]),(2,[(0,2,3),(1,1,4)]),(2,[(0,2,3),(2,1,4)]),(2,[(0,2,3),(1,0,4)]),(2,[(2,2,3),(0,2,3)]),(2,[(0,2,3),(2,0,4)]),(2,[(2,2,3),(2,0,4)]),(2,[(3,1,2),(2,2,3),(1,0,5)]),(2,[(3,1,2),(2,2,3)]),(2,[(1,0,1),(0,2,4)]),(2,[(1,2,3)]),(2,[(1,0,1),(3,2,4)]),(2,[(3,0,1),(1,3,4)]),(2,[(3,0,1),(0,2,4)]),(2,[(3,0,1),(1,2,4)]),(2,[(3,0,2),(2,1,4)]),(2,[(3,0,2),(3,1,2)]),(2,[(3,0,2),(1,1,4)]),(2,[(1,0,1),(2,2,4)]),(2,[(0,1,2),(1,3,4)]),(2,[(0,1,2),(1,0,4)]),(2,[(3,1,2),(0,1,2)]),(2,[(3,1,2),(2,3,4)]),(2,[(3,1,2),(1,0,4)]),(2,[(3,1,2),(2,0,4)]),(2,[(0,0,3)]),(2,[(2,0,3)]),(2,[(2,0,1)]),(2,[(3,2,3)]),(2,[(1,1,2)]),(2,[(2,1,2)]),(2,[(1,0,2)]),(3,[]),(3,[(0,0,1),(1,2,4)]),(3,[(0,0,1),(1,3,4)]),(3,[(0,0,1),(2,3,4)]),(3,[(0,0,1)]),(3,[(3,1,3),(2,0,4)]),(3,[(1,0,1)]),(3,[(1,1,2)]),(3,[(3,1,3),(1,0,4)]),(3,[(3,1,3)]),(3,[(1,0,2)]),(3,[(3,0,3)]),(3,[(3,2,3)]),(3,[(2,1,2)]),(3,[(0,1,3)]),(3,[(2,0,2)]),(3,[(0,0,3)]),(3,[(3,0,1),(1,2,4)]),(3,[(3,0,1),(2,2,4)]),(3,[(3,0,1)]),(3,[(2,0,1)]),(3,[(2,0,2),(2,1,4)]),(3,[(1,0,3),(3,2,4)]),(3,[(1,2,3)]),(3,[(1,0,3)]),(3,[(1,0,3),(0,2,4)]),(3,[(2,0,3),(2,1,4)]),(3,[(2,0,3)]),(3,[(2,0,3),(1,2,4)]),(3,[(2,0,2),(1,1,4)]),(3,[(2,0,2),(1,3,4)]),(3,[(1,1,2),(0,3,4)]),(3,[(1,1,2),(2,3,4)]),(3,[(0,1,3),(1,2,4)]),(3,[(3,1,2),(0,3,4)]),(3,[(2,0,2),(2,3,4)]),(3,[(3,2,3),(1,1,4)]),(4,[]),(4,[(2,0,2),(2,3,4)]),(4,[(0,0,2)]),(4,[(2,0,2)]),(5,[]),(5,[(1,1,2)]),(5,[(2,0,2)]),(5,[(2,0,1)]),(5,[(1,0,2)]),(5,[(2,1,2)]),(5,[(1,1,3),(0,0,4)]),(5,[(0,0,1)]),(6,[]),(6,[(2,0,3)]),(6,[(0,0,1)]),(6,[(3,2,3)]),(6,[(1,1,2)]),(6,[(1,0,3)]),(6,[(0,2,3)]),(6,[(0,2,3),(1,1,4)]),(7,[]),(7,[(3,1,2)]),(7,[(1,0,1)]),(7,[(2,0,3)]),(7,[(0,0,3)]),(7,[(3,0,1)]),(7,[(2,0,3),(2,2,4)]),(8,[]),(8,[(3,0,3)]),(8,[(0,0,3)]),(8,[(1,0,3)]),(9,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15,16,17,18,20,22,23,25,27,31],[0,2,3,4,8,12,19,21,24,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768,65536,131072,262144,1048576,4194304,8388608,33554432,134217728,2147483648]
def s21_QM : List Nat := [1,4,8,16,256,4096,524288,2097152,16777216,67108864,268435456,536870912,1073741824]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 511 511 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_P : List (List Nat) := [[479,483,491,442,499,506,510,186,335,0,187,17,18,24,351,236],[507,221,20,29,454,193,198,337,449,199,188,196,3,494,451,12],[197,2,195,208,237,457,450,447,492,8,361,37,189,452,458,346],[355,453,456,11,350,16,38,448,1,445,205,347,231,133,14,461],[13,353,455,371,459,352,446,190,359,5,45,343,356,462,341,226],[382,9,485,338,6,400,4,336,215,201,203,222,105,209,366,56],[360,349,200,42,52,110,486,291,484,501,253,250,65,40,239,213],[219,493,243,342,511,34,508,513,512,514,79,7,39,416,495,242],[70,74,139,192,500,487,43,51,114,122,141,217,381,515,518,542],[229,365,354,516,517,519,623,230,254,541,464,551,471,622,50,58],[373,303,384,535,537,559,562,308,596,60,90,340,220,228,233,266],[267,211,15,575,620,629,478,641,21,223,232,367,663,273,118,296],[497,172,482,326,330,526,540,543,546,547,480,552,556,560,572,574],[578,581,584,587,594,618,619,624,625,626,191,210,41,44,57,368],[69,732,737,742,93,112,119,932,935,1086,420,167,287,302,207,520],[527,528,529,36,536,538,245,548,557,558,569,576,577,580,589,590],[606,607,614,636,642,10,194,502,647,650,49]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_1 : List (List Nat) := [[w72,w223],[w73,w344]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_1 : LevelN true s21_T 1 s21_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 0) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_x_1 := toC16 s21_d_1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_n_1 : 2 = s21_d_1.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_2 : List (List Nat) := [[w72,w129,w89],[w6,w5,w223],[w73,w90,w7],[w73,w5,w345]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_2 : LevelN true s21_T 2 s21_d_2 := levelStep_fast (nl := 2) (nx := s21_x_1) (decHints s21_P 4 [233084646848831]) s21_cfg s21_l_1 s21_n_1 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_x_2 := toC16 s21_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_n_2 : 4 = s21_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_3 : List (List Nat) := [[w72,w3,w129,w4],[w6,w7,w129,w4],[w6,w5,w129,w89],[w19,w90,w7,w1],[w73,w7,w0,w44],[w90,w103,w7,w2],[w73,w90,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 4) (nx := s21_x_2) (decHints s21_P 9 [4554016621732297023,882674724526165500]) s21_cfg s21_l_2 s21_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_x_3 := toC16 s21_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_n_3 : 7 = s21_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_4_0 : List (List Nat) := [[w10,w0,w224,w1,w2],[w13,w144,w0,w3,w1],[w10,w7,w0,w1,w346],[w10,w347,w7,w0,w1],[w10,w7,w0,w348,w2],[w349,w10,w7,w0,w2],[w350,w7,w0,w1,w2],[w104,w144,w0,w3,w1],[w22,w0,w225,w2,w4],[w226,w22,w0,w2,w4],[w22,w0,w1,w2,w227],[w22,w228,w0,w1,w2],[w22,w0,w1,w229,w4],[w22,w0,w1,w230,w4],[w22,w0,w231,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4_0 : LevelN true s21_T 4 s21_d_4_0 := levelStep_fast (nl := 7) (nx := s21_x_3) (decHints s21_P 0 []) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_4_1 : List (List Nat) := [[w22,w0,w232,w2,w4],[w22,w3,w225,w2,w4],[w226,w22,w3,w2,w4],[w22,w3,w1,w2,w227],[w22,w228,w3,w1,w2],[w22,w3,w1,w229,w4],[w22,w3,w1,w230,w4],[w22,w3,w231,w2,w4],[w22,w3,w232,w2,w4],[w72,w3,w9,w23,w4],[w6,w7,w9,w23,w4],[w6,w7,w21,w23,w4],[w6,w5,w9,w23,w89],[w6,w5,w21,w23,w89],[w72,w21,w3,w39,w4],[w6,w7,w39,w9,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4_1 : LevelN true s21_T 4 s21_d_4_1 := levelStep_fast (nl := 7) (nx := s21_x_3) (decHints s21_P 4 [1006905325584969951,111]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_4_2 : List (List Nat) := [[w6,w7,w21,w39,w4],[w6,w5,w39,w9,w89],[w6,w5,w3,w129,w4],[w6,w5,w21,w39,w89],[w6,w10,w7,w9,w2],[w6,w7,w14,w9,w2],[w6,w10,w7,w21,w2],[w6,w5,w9,w83,w2],[w19,w0,w96,w1,w4],[w145,w97,w0,w3,w14],[w351,w0,w3,w1,w2],[w0,w95,w14,w179,w83],[w0,w3,w233,w14,w179],[w97,w0,w95,w14,w83],[w97,w0,w3,w233,w14],[w97,w0,w95,w3,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4_2 : LevelN true s21_T 4 s21_d_4_2 := levelStep_fast (nl := 7) (nx := s21_x_3) (decHints s21_P 7 [17356806981369986367,10208246]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_4_3 : List (List Nat) := [[w0,w95,w234,w14,w2],[w0,w352,w3,w14,w2],[w19,w0,w3,w1,w14],[w19,w0,w235,w1,w4],[w0,w37,w8,w1,w14],[w19,w0,w8,w1,w14],[w19,w0,w236,w1,w4],[w353,w0,w3,w2,w4],[w10,w7,w0,w37,w1],[w19,w10,w7,w0,w1],[w19,w7,w30,w1,w4],[w19,w7,w0,w1,w52],[w19,w7,w0,w44,w1],[w90,w7,w8,w1,w2],[w0,w105,w8,w14,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4_3 : LevelN true s21_T 4 s21_d_4_3 := levelStep_fast (nl := 7) (nx := s21_x_3) (decHints s21_P 4 [64169220340183871]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_4_4 : List (List Nat) := [[w237,w0,w8,w2,w4],[w19,w0,w119,w9,w4],[w30,w8,w9,w2,w4],[w19,w30,w3,w9,w4],[w19,w0,w3,w9,w52],[w19,w0,w3,w14,w9],[w0,w3,w37,w14,w9],[w0,w8,w238,w2,w4],[w19,w21,w0,w119,w4],[w0,w3,w8,w120,w4],[w21,w180,w0,w3,w4],[w73,w21,w0,w3,w4],[w19,w90,w5,w3,w1],[w239,w0,w8,w2,w4],[w19,w0,w37,w9,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4_4 : LevelN true s21_T 4 s21_d_4_4 := levelStep_fast (nl := 7) (nx := s21_x_3) (decHints s21_P 2 [933723]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_4_5 : List (List Nat) := [[w0,w37,w8,w354,w4],[w239,w0,w37,w8,w4],[w0,w37,w8,w14,w9],[w19,w30,w8,w9,w4],[w19,w0,w8,w9,w52],[w19,w0,w8,w14,w9],[w74,w0,w8,w14,w2],[w0,w8,w120,w2,w4],[w19,w21,w0,w37,w4],[w21,w0,w8,w120,w4],[w0,w37,w8,w120,w4],[w0,w8,w120,w4],[w355,w0,w37,w8,w4],[w240,w21,w0,w8,w4],[w21,w180,w0,w8,w4],[w73,w21,w0,w8,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4_5 : LevelN true s21_T 4 s21_d_4_5 := levelStep_fast (nl := 7) (nx := s21_x_3) (decHints s21_P 2 [202365923807]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_4_6 : List (List Nat) := [[w241,w21,w0,w8,w4],[w0,w8,w1,w120,w4],[w90,w5,w37,w8,w1],[w19,w0,w8,w1,w130],[w91,w0,w8,w1,w52],[w180,w0,w8,w1,w4],[w73,w0,w8,w1,w4],[w19,w90,w5,w8,w1],[w242,w0,w3,w1,w4],[w0,w8,w1,w356,w4],[w19,w0,w181,w1,w4],[w19,w0,w357,w1,w4],[w19,w358,w8,w1,w4],[w19,w0,w8,w1,w359],[w242,w0,w8,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4_6 : LevelN true s21_T 4 s21_d_4_6 := levelStep_fast (nl := 7) (nx := s21_x_3) (decHints s21_P 2 [933723]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_4_7 : List (List Nat) := [[w360,w0,w8,w1,w4],[w243,w7,w9,w2,w4],[w237,w7,w0,w2,w4],[w7,w30,w9,w2,w4],[w7,w0,w9,w83,w2],[w7,w0,w238,w2,w4],[w243,w7,w21,w2,w4],[w7,w21,w30,w2,w4],[w73,w7,w0,w1,w4],[w103,w7,w0,w44,w2],[w74,w7,w0,w14,w2],[w7,w361,w0,w2,w4],[w10,w7,w21,w0,w244],[w245,w10,w7,w21,w0],[w90,w7,w1,w2,w36]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4_7 : LevelN true s21_T 4 s21_d_4_7 := levelStep_fast (nl := 7) (nx := s21_x_3) (decHints s21_P 4 [9204751556379]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_4_8 : List (List Nat) := [[w10,w7,w0,w1,w244],[w245,w10,w7,w0,w1],[w74,w182,w0,w3,w14],[w38,w3,w9,w2,w35],[w30,w3,w9,w2,w35],[w0,w3,w362,w2,w4],[w73,w5,w0,w3,w44],[w0,w3,w1,w363,w4],[w0,w3,w364,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4_8 : LevelN true s21_T 4 s21_d_4_8 := levelStep_fast (nl := 7) (nx := s21_x_3) (decHints s21_P 4 [10807181012174164447]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_4 : List (List Nat) := (((s21_d_4_0 ++ s21_d_4_1) ++ (s21_d_4_2 ++ s21_d_4_3)) ++ ((s21_d_4_4 ++ s21_d_4_5) ++ (s21_d_4_6 ++ (s21_d_4_7 ++ s21_d_4_8))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := (LevelN_append (LevelN_append (LevelN_append s21_l_4_0 s21_l_4_1) (LevelN_append s21_l_4_2 s21_l_4_3)) (LevelN_append (LevelN_append s21_l_4_4 s21_l_4_5) (LevelN_append s21_l_4_6 (LevelN_append s21_l_4_7 s21_l_4_8))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_x_4 := toC16 s21_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_n_4 : 132 = s21_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_0 : List (List Nat) := [[w28,w6,w10,w3,w1,w2],[w13,w6,w10,w3,w1,w2],[w6,w10,w3,w1,w106,w2],[w146,w6,w10,w3,w1,w2],[w6,w10,w3,w1,w2,w84],[w104,w6,w10,w3,w1,w2],[w6,w10,w3,w1,w2,w17],[w15,w0,w147,w1,w2,w4],[w148,w15,w0,w1,w2,w4],[w131,w15,w0,w1,w2,w4],[w102,w0,w3,w121,w2,w92]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_0 : LevelN true s21_T 5 s21_d_5_0 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 7 [6271821680219]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_1 : List (List Nat) := [[w183,w0,w3,w1,w2,w92],[w183,w10,w0,w3,w1,w2],[w0,w3,w1,w42,w17,w92],[w10,w0,w3,w1,w84,w42],[w10,w0,w3,w1,w42,w17],[w34,w0,w3,w2,w42,w4],[w0,w8,w1,w2,w42,w4],[w0,w3,w9,w2,w42,w4],[w0,w75,w1,w2,w42,w4],[w0,w3,w365,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_1 : LevelN true s21_T 5 s21_d_5_1 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 3 [3139301601]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_2 : List (List Nat) := [[w0,w3,w1,w2,w130,w366],[w367,w0,w3,w1,w2,w130],[w368,w0,w3,w1,w2,w4],[w149,w0,w75,w1,w2,w4],[w369,w0,w3,w1,w2,w4],[w150,w0,w3,w1,w2,w92],[w107,w15,w0,w1,w2,w92],[w10,w184,w0,w3,w1,w2],[w10,w15,w0,w75,w1,w2],[w10,w132,w0,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_2 : LevelN true s21_T 5 s21_d_5_2 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 9 [7102642156992]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_3 : List (List Nat) := [[w10,w15,w0,w45,w1,w2],[w150,w10,w0,w3,w1,w2],[w107,w10,w15,w0,w1,w2],[w10,w0,w1,w106,w2,w89],[w7,w0,w1,w2,w84,w4],[w10,w0,w1,w2,w84,w89],[w34,w10,w0,w3,w2,w4],[w28,w10,w3,w12,w1,w2],[w13,w10,w3,w12,w1,w2],[w10,w0,w8,w1,w2],[w10,w0,w3,w9,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_3 : LevelN true s21_T 5 s21_d_5_3 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 19 [4928753227081006939,15203519783084186538]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_4 : List (List Nat) := [[w10,w0,w3,w1,w2,w36],[w10,w0,w3,w1,w2,w57],[w144,w0,w3,w1,w2,w4],[w13,w10,w0,w3,w1,w17],[w10,w0,w75,w1,w2],[w10,w0,w3,w1,w2,w122],[w10,w0,w45,w1,w2],[w10,w7,w0,w1,w106,w2],[w10,w370,w7,w0,w1,w2],[w10,w7,w0,w1,w2,w84],[w10,w371,w7,w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_4 : LevelN true s21_T 5 s21_d_5_4 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 22 [17754400567701270936,3534761515227754765,16428075067559239492,8778335]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_5 : List (List Nat) := [[w10,w7,w0,w71,w1,w2],[w10,w7,w0,w1,w2,w17],[w102,w10,w7,w0,w1,w2],[w185,w10,w7,w0,w1,w2],[w10,w3,w12,w1,w106,w2],[w372,w10,w0,w3,w1,w2],[w10,w0,w3,w1,w2,w373],[w146,w10,w3,w12,w1,w2],[w10,w3,w12,w1,w2,w84],[w10,w0,w3,w1,w84,w20],[w104,w10,w3,w12,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_5 : LevelN true s21_T 5 s21_d_5_5 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 3 [92511]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_6 : List (List Nat) := [[w104,w10,w0,w3,w1,w17],[w34,w10,w0,w3,w2],[w41,w10,w0,w3,w1,w2],[w10,w3,w12,w1,w2,w17],[w108,w10,w0,w3,w1,w2],[w10,w0,w3,w1,w20,w17],[w98,w10,w0,w3,w1,w2],[w10,w144,w0,w3,w1,w2],[w246,w22,w0,w1,w2,w4],[w22,w0,w1,w247,w2,w4],[w248,w22,w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_6 : LevelN true s21_T 5 s21_d_5_6 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 13 [14827872490563526621,62419220869460733]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_7 : List (List Nat) := [[w22,w249,w0,w1,w2,w4],[w250,w22,w0,w1,w2,w4],[w22,w0,w1,w2,w251,w4],[w252,w22,w0,w1,w2,w4],[w22,w253,w0,w1,w2,w4],[w254,w22,w0,w1,w2,w4],[w22,w0,w1,w2,w4,w255],[w256,w22,w0,w1,w2,w4],[w22,w257,w0,w1,w2,w4],[w22,w0,w71,w1,w2,w4],[w22,w0,w1,w2,w17,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_7 : LevelN true s21_T 5 s21_d_5_7 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 4 [11542155210751998559]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_8 : List (List Nat) := [[w102,w22,w0,w1,w2,w4],[w185,w22,w0,w1,w2,w4],[w22,w0,w44,w1,w2,w4],[w22,w0,w1,w2,w4,w258],[w145,w22,w0,w1,w2,w4],[w28,w22,w0,w1,w2,w4],[w22,w0,w1,w259,w2,w4],[w22,w0,w1,w2,w4,w260],[w261,w22,w0,w1,w2,w4],[w13,w22,w0,w1,w2,w4],[w15,w0,w133,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_8 : LevelN true s21_T 5 s21_d_5_8 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 4 [18231380258047328991,168]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_9 : List (List Nat) := [[w15,w0,w151,w1,w2,w4],[w15,w0,w109,w1,w2,w4],[w246,w22,w3,w1,w2,w4],[w22,w3,w1,w247,w2,w4],[w248,w22,w3,w1,w2,w4],[w22,w249,w3,w1,w2,w4],[w250,w22,w3,w1,w2,w4],[w22,w3,w1,w2,w251,w4],[w252,w22,w3,w1,w2,w4],[w22,w253,w3,w1,w2,w4],[w254,w22,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_9 : LevelN true s21_T 5 s21_d_5_9 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 4 [9339216323147199]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_10 : List (List Nat) := [[w22,w3,w1,w2,w4,w255],[w256,w22,w3,w1,w2,w4],[w22,w257,w3,w1,w2,w4],[w22,w3,w71,w1,w2,w4],[w22,w3,w1,w2,w17,w4],[w102,w22,w3,w1,w2,w4],[w185,w22,w3,w1,w2,w4],[w22,w3,w44,w1,w2,w4],[w22,w3,w1,w2,w4,w258],[w145,w22,w3,w1,w2,w4],[w28,w22,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_10 : LevelN true s21_T 5 s21_d_5_10 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 2 [279943779039]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_11 : List (List Nat) := [[w22,w3,w1,w259,w2,w4],[w22,w3,w1,w2,w4,w260],[w261,w22,w3,w1,w2,w4],[w13,w22,w3,w1,w2,w4],[w15,w0,w224,w1,w2,w4],[w132,w0,w3,w1,w17,w4],[w0,w3,w1,w2,w374,w4],[w375,w15,w0,w1,w2,w4],[w376,w0,w3,w1,w2,w4],[w377,w15,w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_11 : LevelN true s21_T 5 s21_d_5_11 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 4 [34128158797402847]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_12 : List (List Nat) := [[w6,w0,w133,w1,w2,w4],[w6,w0,w151,w1,w2,w4],[w6,w0,w109,w1,w2,w4],[w41,w0,w3,w1,w14,w2],[w34,w0,w3,w2,w50,w4],[w34,w0,w3,w2,w53,w4],[w152,w18,w3,w56,w2,w4],[w34,w152,w18,w3,w2,w4],[w5,w3,w12,w1,w68,w2],[w5,w3,w12,w1,w2,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_12 : LevelN true s21_T 5 s21_d_5_12 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 6 [18290358463]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_13 : List (List Nat) := [[w5,w3,w12,w1,w2,w76],[w34,w0,w3,w2,w35,w4],[w11,w13,w34,w0,w3,w4],[w11,w13,w0,w3,w40,w1],[w34,w0,w3,w2,w77,w4],[w186,w0,w3,w56,w2,w4],[w0,w3,w56,w2,w153,w4],[w41,w13,w0,w3,w56,w4],[w0,w3,w56,w2,w154,w4],[w13,w0,w3,w56,w40,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_13 : LevelN true s21_T 5 s21_d_5_13 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 5 [141397]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_14 : List (List Nat) := [[w0,w3,w56,w109,w2,w4],[w41,w34,w0,w3,w187,w4],[w34,w0,w3,w40,w188,w2],[w186,w34,w0,w3,w2,w4],[w34,w0,w3,w2,w153,w4],[w41,w13,w34,w0,w3,w4],[w34,w0,w3,w2,w154,w4],[w13,w34,w0,w3,w40,w2],[w34,w0,w3,w109,w2,w4],[w0,w3,w378,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_14 : LevelN true s21_T 5 s21_d_5_14 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 5 [598579]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_15 : List (List Nat) := [[w41,w13,w0,w3,w40,w1],[w379,w0,w3,w1,w2,w4],[w380,w0,w3,w1,w2,w4],[w13,w0,w3,w40,w1,w17],[w0,w3,w381,w1,w2,w4],[w13,w0,w3,w133,w1,w4],[w382,w0,w3,w1,w2,w4],[w0,w3,w383,w1,w2,w4],[w0,w3,w1,w155,w23,w4],[w0,w3,w39,w1,w155,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_15 : LevelN true s21_T 5 s21_d_5_15 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 5 [624418]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_16 : List (List Nat) := [[w0,w3,w46,w44,w99,w2],[w6,w7,w1,w99,w2,w4],[w6,w5,w3,w1,w155,w2],[w6,w7,w1,w2,w23,w4],[w6,w5,w3,w1,w2,w52],[w0,w3,w134,w1,w23,w4],[w6,w0,w58,w1,w23,w4],[w123,w0,w3,w1,w23,w4],[w6,w0,w47,w1,w23,w4],[w0,w3,w46,w44,w1,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_16 : LevelN true s21_T 5 s21_d_5_16 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 12 [12686391626567720435,422835021471628]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_17 : List (List Nat) := [[w0,w3,w46,w1,w52,w23],[w5,w72,w3,w1,w23,w4],[w6,w5,w7,w1,w23,w4],[w6,w7,w1,w23,w4],[w6,w5,w3,w9,w23,w4],[w6,w5,w21,w3,w23,w4],[w6,w5,w3,w44,w1,w23],[w6,w5,w3,w1,w52,w23],[w156,w0,w3,w1,w23,w4],[w6,w0,w78,w1,w23,w4],[w7,w0,w1,w2,w23,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_17 : LevelN true s21_T 5 s21_d_5_17 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 24 [10878936604822418416,3744760136669809483,17973773727007438623,1100019557951713581,72]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_18 : List (List Nat) := [[w0,w3,w9,w2,w23,w4],[w0,w78,w1,w2,w23,w4],[w0,w3,w262,w1,w2,w4],[w0,w54,w3,w1,w23,w4],[w0,w3,w1,w85,w23,w4],[w7,w0,w1,w23,w4],[w0,w3,w9,w23,w4],[w5,w0,w3,w1,w52,w23],[w0,w3,w1,w68,w23,w4],[w0,w3,w1,w384,w23,w4],[w189,w0,w3,w1,w52,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_18 : LevelN true s21_T 5 s21_d_5_18 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 15 [16374814600102244831,2160935627156058608,493148379352983]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_19 : List (List Nat) := [[w0,w78,w1,w23,w4],[w0,w3,w262,w1,w23,w4],[w385,w0,w3,w1,w2,w4],[w190,w0,w78,w1,w2,w4],[w0,w3,w39,w46,w44,w1],[w5,w72,w3,w39,w1,w4],[w6,w5,w7,w39,w1,w4],[w6,w7,w39,w1,w4],[w6,w5,w3,w39,w9,w4],[w6,w5,w21,w3,w39,w4],[w6,w5,w3,w39,w44,w1],[w156,w0,w3,w39,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_19 : LevelN true s21_T 5 s21_d_5_19 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 28 [17417948356952514379,18140390019074777019,1117164423257526067,13329687214981889016,6562064473265140831]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_20 : List (List Nat) := [[w6,w0,w78,w39,w1,w4],[w0,w3,w386,w1,w2,w4],[w0,w8,w1,w2,w191,w4],[w387,w0,w3,w1,w2,w4],[w6,w0,w147,w1,w2,w4],[w6,w148,w0,w1,w2,w4],[w6,w131,w0,w1,w2,w4],[w0,w3,w134,w1,w20,w4],[w6,w0,w58,w1,w20,w4],[w6,w18,w58,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_20 : LevelN true s21_T 5 s21_d_5_20 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 7 [896743097554452703]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_21 : List (List Nat) := [[w6,w72,w3,w9,w2,w4],[w6,w72,w21,w3,w2,w4],[w6,w72,w3,w44,w1,w2],[w6,w7,w3,w9,w2,w4],[w6,w7,w21,w3,w2,w4],[w6,w7,w1,w9,w2,w4],[w6,w7,w9,w2,w4],[w6,w7,w21,w2,w4],[w6,w7,w1,w2,w36,w4],[w6,w5,w10,w7,w1,w2],[w6,w7,w1,w2,w17,w4],[w6,w16,w5,w3,w9,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_21 : LevelN true s21_T 5 s21_d_5_21 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 39 [3138955124289775727,14919859519486898141,13772838888067497426,18343118388187883001,14699519686344647411,1007891355268284223,66924293]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_22 : List (List Nat) := [[w6,w5,w3,w14,w9,w2],[w6,w16,w5,w21,w3,w2],[w6,w5,w3,w1,w68,w2],[w6,w5,w3,w1,w2,w35],[w6,w5,w58,w1,w2,w4],[w6,w5,w3,w1,w2,w76],[w11,w123,w0,w3,w1,w4],[w13,w0,w3,w134,w1,w4],[w6,w0,w388,w1,w2,w4],[w13,w6,w0,w58,w1,w4],[w123,w0,w3,w1,w17,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_22 : LevelN true s21_T 5 s21_d_5_22 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 16 [15947859803979185935,6174805485508645087,351405128778047]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_23 : List (List Nat) := [[w0,w3,w1,w2,w389,w4],[w6,w0,w390,w1,w2,w4],[w0,w3,w391,w1,w2,w4],[w6,w0,w392,w1,w2,w4],[w0,w3,w1,w14,w2,w86],[w0,w3,w393,w1,w2,w4],[w394,w0,w3,w1,w2,w4],[w0,w395,w3,w1,w2,w4],[w396,w0,w3,w1,w2,w4],[w0,w3,w1,w2,w397,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_23 : LevelN true s21_T 5 s21_d_5_23 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 4 [35209]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_24 : List (List Nat) := [[w0,w398,w3,w1,w2,w4],[w0,w110,w69,w1,w2,w4],[w111,w0,w59,w1,w2,w4],[w0,w110,w55,w1,w2,w4],[w111,w60,w0,w1,w2,w4],[w0,w399,w3,w1,w2,w4],[w0,w110,w45,w1,w2,w4],[w400,w0,w3,w1,w2,w4],[w111,w0,w47,w1,w2,w4],[w401,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_24 : LevelN true s21_T 5 s21_d_5_24 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 1 [3]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_25 : List (List Nat) := [[w402,w0,w3,w1,w2,w4],[w0,w3,w1,w403,w2,w4],[w30,w3,w1,w85,w2,w4],[w0,w3,w1,w404,w2,w4],[w405,w0,w3,w1,w2,w4],[w0,w3,w1,w406,w2,w4],[w0,w3,w1,w407,w2,w4],[w0,w3,w408,w1,w2,w4],[w0,w3,w1,w409,w2,w4],[w410,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_25 : LevelN true s21_T 5 s21_d_5_25 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 4 [37776]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_26 : List (List Nat) := [[w0,w411,w3,w1,w2,w4],[w412,w0,w3,w1,w2,w4],[w11,w0,w93,w1,w20,w4],[w0,w61,w93,w1,w2,w4],[w7,w0,w93,w1,w2,w4],[w11,w13,w0,w93,w1,w4],[w0,w3,w413,w1,w2,w4],[w62,w0,w96,w1,w2,w4],[w0,w96,w8,w1,w2,w4],[w0,w414,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_26 : LevelN true s21_T 5 s21_d_5_26 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 8 [27635063439110619]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_27 : List (List Nat) := [[w0,w8,w1,w2,w100,w4],[w7,w0,w1,w2,w100,w4],[w415,w0,w3,w1,w2,w4],[w0,w416,w3,w1,w2,w4],[w97,w0,w3,w1,w14,w4],[w263,w0,w3,w1,w2,w4],[w38,w3,w1,w14,w2,w4],[w0,w3,w1,w264,w2,w4],[w11,w13,w0,w3,w1,w14],[w0,w3,w1,w14,w2,w77]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_27 : LevelN true s21_T 5 s21_d_5_27 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 12 [17512682498317874681,194742029]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_28 : List (List Nat) := [[w0,w3,w1,w14,w2,w57],[w145,w0,w3,w14,w2,w135],[w0,w3,w45,w1,w14,w2],[w0,w47,w3,w1,w14,w2],[w11,w0,w3,w1,w14,w20],[w0,w61,w3,w1,w14,w2],[w62,w0,w3,w1,w14,w2],[w0,w3,w1,w14,w20,w135],[w0,w3,w1,w14,w2,w417],[w0,w192,w3,w1,w83,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_28 : LevelN true s21_T 5 s21_d_5_28 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 21 [8133272987546218675,17369045042384974008,174870429955853]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_29 : List (List Nat) := [[w124,w0,w3,w1,w83,w2],[w0,w3,w1,w14,w179,w83],[w0,w3,w1,w14,w2,w418],[w97,w0,w3,w1,w14,w83],[w97,w0,w3,w1,w14,w2],[w97,w0,w3,w1,w14],[w124,w419,w3,w1,w14,w2],[w124,w420,w3,w1,w14,w2],[w0,w3,w1,w14,w2,w421],[w422,w0,w3,w1,w14,w2],[w124,w193,w0,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_29 : LevelN true s21_T 5 s21_d_5_29 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 42 [10533349920716755423,3512630950472852191,6852784435215138655,17726044957952651455,1004591885776715199,16113630934453959432,16137511072041070720,17338630630307575505,12573]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_30 : List (List Nat) := [[w0,w3,w1,w14,w2,w423],[w11,w0,w3,w1,w14,w24],[w263,w0,w3,w1,w14,w2],[w11,w38,w3,w1,w14,w2],[w38,w3,w1,w14,w2],[w11,w30,w3,w1,w14,w2],[w0,w3,w1,w14,w264,w2],[w11,w194,w0,w3,w1,w14],[w0,w95,w3,w14,w2,w135],[w0,w424,w3,w1,w14,w2],[w425,w0,w3,w1,w14,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_30 : LevelN true s21_T 5 s21_d_5_30 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 31 [13769466410273812659,10083963185112487672,16080117831543026991,6914700033835007937,3149770301962687]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_31 : List (List Nat) := [[w0,w3,w234,w1,w14,w2],[w0,w426,w3,w1,w14,w2],[w194,w0,w95,w3,w14,w2],[w19,w29,w0,w3,w1,w4],[w0,w235,w8,w1,w2,w4],[w29,w0,w37,w8,w1,w4],[w19,w29,w0,w8,w1,w4],[w7,w427,w0,w1,w2,w4],[w136,w5,w0,w3,w1,w2],[w11,w0,w3,w1,w195,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_31 : LevelN true s21_T 5 s21_d_5_31 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 30 [17428702681441025727,10349023448684799737,3665694752707370847,16089975181828094401,101932203688981298]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_32 : List (List Nat) := [[w0,w3,w1,w2,w428,w4],[w429,w0,w3,w1,w2,w4],[w430,w0,w3,w1,w2,w4],[w0,w3,w1,w2,w431,w4],[w11,w196,w0,w3,w1,w4],[w16,w0,w3,w157,w1,w2],[w193,w0,w3,w157,w1,w2],[w0,w3,w1,w432,w2,w4],[w136,w0,w27,w3,w1,w2],[w136,w0,w192,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_32 : LevelN true s21_T 5 s21_d_5_32 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 5 [7812071]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_33 : List (List Nat) := [[w0,w3,w1,w433,w2,w4],[w0,w434,w3,w1,w2,w4],[w0,w3,w435,w1,w2,w4],[w0,w3,w1,w197,w20,w4],[w158,w0,w3,w1,w20,w4],[w0,w61,w55,w1,w2,w4],[w62,w60,w0,w1,w2,w4],[w436,w0,w3,w1,w2,w4],[w437,w0,w3,w1,w2,w4],[w0,w3,w1,w438,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_33 : LevelN true s21_T 5 s21_d_5_33 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 6 [151211059]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_34 : List (List Nat) := [[w439,w0,w3,w1,w2,w4],[w0,w3,w1,w2,w440,w4],[w441,w0,w3,w1,w2,w4],[w11,w0,w75,w1,w20,w4],[w0,w61,w265,w1,w2,w4],[w0,w61,w1,w2,w198,w4],[w0,w3,w442,w1,w2,w4],[w0,w61,w75,w1,w2,w4],[w62,w0,w266,w1,w2,w4],[w199,w62,w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_34 : LevelN true s21_T 5 s21_d_5_34 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 8 [327989366899]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_35 : List (List Nat) := [[w443,w0,w3,w1,w2,w4],[w62,w0,w78,w1,w2,w4],[w0,w159,w3,w1,w20,w4],[w0,w58,w3,w1,w48,w4],[w0,w3,w444,w1,w2,w4],[w445,w0,w3,w1,w2,w4],[w446,w0,w3,w2,w48,w4],[w0,w267,w69,w1,w2,w4],[w200,w0,w69,w1,w2,w4],[w7,w0,w69,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_35 : LevelN true s21_T 5 s21_d_5_35 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 3 [4543530418399]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_36 : List (List Nat) := [[w0,w3,w69,w9,w2,w4],[w0,w447,w3,w1,w2,w4],[w268,w0,w59,w1,w2,w4],[w0,w59,w1,w2,w201,w4],[w0,w59,w8,w1,w2,w4],[w0,w59,w3,w9,w2,w4],[w0,w3,w448,w1,w2,w4],[w0,w3,w1,w449,w2,w4],[w450,w0,w3,w1,w2,w4],[w451,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_36 : LevelN true s21_T 5 s21_d_5_36 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 2 [0]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_37 : List (List Nat) := [[w0,w3,w1,w2,w452,w4],[w0,w236,w8,w1,w2,w4],[w26,w19,w0,w8,w1,w4],[w7,w453,w0,w1,w2,w4],[w0,w3,w1,w454,w2,w4],[w0,w3,w1,w455,w2,w4],[w16,w0,w3,w160,w1,w2],[w0,w3,w456,w1,w2,w4],[w0,w457,w3,w1,w2,w4],[w137,w60,w0,w3,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_37 : LevelN true s21_T 5 s21_d_5_37 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 11 [16087752812429964551,30856653345]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_38 : List (List Nat) := [[w0,w269,w55,w1,w2,w4],[w0,w270,w55,w1,w2,w4],[w137,w0,w3,w2,w53,w4],[w137,w458,w0,w3,w2,w4],[w0,w3,w459,w1,w2,w4],[w271,w60,w0,w1,w2,w4],[w272,w60,w0,w1,w2,w4],[w0,w460,w3,w1,w2,w4],[w0,w3,w1,w461,w2,w4],[w0,w3,w1,w462,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_38 : LevelN true s21_T 5 s21_d_5_38 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 5 [2471702003]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_39 : List (List Nat) := [[w202,w5,w0,w3,w1,w2],[w5,w0,w203,w3,w1,w2],[w5,w0,w125,w3,w1,w2],[w204,w5,w0,w3,w1,w2],[w0,w463,w3,w1,w2,w4],[w464,w0,w3,w1,w2,w4],[w11,w161,w0,w3,w1,w4],[w465,w0,w125,w3,w2,w4],[w466,w0,w125,w3,w2,w4],[w0,w3,w467,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_39 : LevelN true s21_T 5 s21_d_5_39 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 7 [2570664203]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_40 : List (List Nat) := [[w0,w468,w3,w1,w2,w4],[w19,w7,w0,w3,w1,w4],[w0,w8,w1,w2,w87,w4],[w91,w0,w8,w1,w2,w4],[w10,w7,w0,w8,w1,w2],[w7,w0,w37,w8,w1,w4],[w7,w0,w1,w2,w112,w4],[w19,w7,w0,w8,w1,w4],[w19,w7,w0,w1,w2,w4],[w19,w7,w0,w1,w4],[w7,w0,w8,w44,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_40 : LevelN true s21_T 5 s21_d_5_40 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 48 [17735838561220909899,8299560386668700800,3745797745076558748,2716584492632685503,3744799024256793412,17494007211141365695,17983118726424354611,2870686554764077]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_41 : List (List Nat) := [[w0,w105,w8,w1,w2,w4],[w19,w0,w3,w1,w9,w4],[w0,w105,w8,w9,w2,w4],[w138,w0,w8,w9,w2,w4],[w0,w119,w8,w9,w2,w4],[w0,w8,w9,w2,w24,w4],[w11,w0,w8,w9,w2,w4],[w82,w0,w8,w9,w2,w4],[w0,w3,w37,w8,w9,w4],[w0,w3,w9,w2,w112,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_41 : LevelN true s21_T 5 s21_d_5_41 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 17 [3313456604512241394,1107955361448763347,3338432298]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_42 : List (List Nat) := [[w19,w0,w3,w8,w9,w4],[w19,w0,w3,w9,w2,w4],[w19,w0,w3,w9,w4],[w0,w3,w8,w14,w9,w2],[w21,w0,w119,w8,w2,w4],[w21,w0,w8,w2,w24,w4],[w11,w21,w0,w8,w2,w4],[w82,w21,w0,w8,w2,w4],[w21,w0,w3,w37,w8,w4],[w21,w0,w3,w2,w112,w4],[w19,w21,w0,w3,w8,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_42 : LevelN true s21_T 5 s21_d_5_42 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 29 [5331050430371017183,2088666690589085484,16082560718213674399,17467759479530058562,2158967906898932260,120708963]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_43 : List (List Nat) := [[w19,w21,w0,w3,w2,w4],[w19,w21,w0,w3,w4],[w0,w162,w8,w1,w2,w4],[w205,w0,w8,w1,w2,w4],[w5,w88,w8,w1,w2,w4],[w126,w0,w8,w1,w2,w4],[w5,w30,w8,w1,w2,w4],[w19,w101,w0,w3,w1,w4],[w19,w5,w30,w3,w1,w4],[w19,w5,w0,w3,w1,w52],[w19,w21,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_43 : LevelN true s21_T 5 s21_d_5_43 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 26 [11469676453891631602,9170098796389120966,18428462460368272216,3441291292]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_44 : List (List Nat) := [[w19,w5,w0,w3,w44,w1],[w0,w37,w8,w1,w9,w4],[w19,w0,w8,w1,w9,w4],[w74,w0,w8,w1,w2,w4],[w0,w469,w8,w9,w2,w4],[w0,w37,w8,w9,w2,w4],[w0,w37,w8,w9,w4],[w0,w8,w9,w2,w112,w4],[w19,w0,w8,w9,w2,w4],[w19,w0,w8,w9,w4],[w273,w0,w8,w9,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_44 : LevelN true s21_T 5 s21_d_5_44 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 33 [2159831022550266591,3108384104513236819,14337384828691996604,5989212250391200479,3209366706392607855,14336419824966517471,2160724057986716383,83]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_45 : List (List Nat) := [[w0,w8,w274,w9,w2,w4],[w74,w0,w8,w9,w2,w4],[w0,w8,w14,w9,w2],[w21,w0,w37,w8,w2,w4],[w21,w0,w37,w8,w4],[w21,w0,w8,w2,w112,w4],[w19,w21,w0,w8,w2,w4],[w19,w21,w0,w8,w4],[w273,w21,w0,w8,w2,w4],[w19,w0,w8,w1,w36,w4],[w241,w5,w0,w8,w1,w4],[w21,w0,w37,w8,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_45 : LevelN true s21_T 5 s21_d_5_45 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 35 [7012913091503634847,8010554833786354731,8443675712184200701,2161006082719765215,18037725571918716771,3593717600308147501,18181840647621403175,3921197]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_46 : List (List Nat) := [[w5,w0,w37,w8,w44,w1],[w19,w101,w0,w8,w1,w4],[w91,w19,w0,w8,w1,w4],[w19,w5,w30,w8,w1,w4],[w19,w5,w0,w8,w1,w52],[w19,w21,w0,w8,w1,w4],[w19,w5,w0,w8,w44,w1],[w163,w0,w8,w1,w2,w4],[w0,w8,w1,w2,w113,w4],[w19,w118,w0,w3,w1,w4],[w0,w58,w8,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_46 : LevelN true s21_T 5 s21_d_5_46 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 27 [14932611707248114543,9452475500367770310,3314577884030386911,17465767591249628933,12841501910047367981,144164608421362]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_47 : List (List Nat) := [[w0,w3,w181,w1,w2,w4],[w0,w8,w1,w2,w470,w4],[w118,w0,w37,w8,w1,w4],[w19,w0,w8,w1,w17,w4],[w19,w102,w0,w8,w1,w4],[w149,w19,w0,w8,w1,w4],[w19,w30,w0,w8,w1,w4],[w471,w19,w0,w8,w1,w4],[w19,w0,w8,w1,w472,w4],[w473,w19,w0,w8,w1,w4],[w19,w0,w8,w474,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_47 : LevelN true s21_T 5 s21_d_5_47 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 18 [17689283071602194562,3201202489938376237,7124496106472891103,31993]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_48 : List (List Nat) := [[w19,w118,w0,w8,w1,w4],[w0,w181,w8,w1,w2,w4],[w138,w7,w0,w1,w2,w4],[w0,w3,w9,w2,w87,w4],[w91,w0,w3,w9,w2,w4],[w10,w7,w0,w3,w9,w2],[w7,w0,w105,w9,w2,w4],[w138,w7,w0,w9,w2,w4],[w7,w0,w119,w9,w2,w4],[w7,w0,w9,w2,w24,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_48 : LevelN true s21_T 5 s21_d_5_48 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 26 [17357573306550188703,15203342903720746765,2430239414477864335,491452435463444466]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_49 : List (List Nat) := [[w11,w7,w0,w9,w2,w4],[w82,w7,w0,w9,w2,w4],[w16,w7,w0,w3,w9,w2],[w7,w0,w3,w14,w9,w2],[w21,w0,w3,w2,w87,w4],[w91,w21,w0,w3,w2,w4],[w10,w7,w21,w0,w3,w2],[w7,w21,w0,w119,w2,w4],[w7,w21,w0,w2,w24,w4],[w11,w7,w21,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_49 : LevelN true s21_T 5 s21_d_5_49 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 31 [13627839824665716466,2160425900368948155,3593776905094044575,18275356367068593625,16698462840562]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_50 : List (List Nat) := [[w82,w7,w21,w0,w2,w4],[w16,w7,w21,w0,w3,w2],[w164,w7,w0,w1,w2,w4],[w16,w7,w0,w1,w2,w36],[w103,w7,w0,w1,w2,w4],[w5,w7,w88,w1,w2,w4],[w101,w7,w0,w1,w2,w4],[w5,w7,w30,w1,w2,w4],[w10,w7,w0,w1,w9,w2],[w74,w7,w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_50 : LevelN true s21_T 5 s21_d_5_50 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 21 [3139254857454203359,5129024068476473124,11468122005122793420,156094]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_51 : List (List Nat) := [[w475,w7,w0,w9,w2,w4],[w275,w7,w0,w9,w2,w4],[w7,w0,w9,w2,w87,w4],[w91,w7,w0,w9,w2,w4],[w276,w7,w0,w9,w2,w4],[w10,w7,w0,w9,w2],[w7,w0,w274,w9,w2,w4],[w74,w7,w0,w9,w2,w4],[w7,w0,w14,w9,w2],[w275,w7,w21,w0,w2,w4],[w7,w21,w0,w2,w87,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_51 : LevelN true s21_T 5 s21_d_5_51 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 35 [2797282636710486454,2241505221183402607,13114077296963082493,3313100990493864374,122251310668647]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_52 : List (List Nat) := [[w91,w7,w21,w0,w2,w4],[w276,w7,w21,w0,w2,w4],[w10,w7,w21,w0,w2],[w7,w0,w1,w36,w87,w4],[w10,w7,w0,w1,w2,w36],[w7,w0,w44,w1,w2,w36],[w10,w7,w21,w0,w1,w2],[w10,w7,w182,w0,w1,w2],[w7,w163,w0,w1,w2,w4],[w98,w7,w0,w1,w2,w4],[w277,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_52 : LevelN true s21_T 5 s21_d_5_52 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 17 [16116428093600557554,9740713641825270065,13199481454177234418,8626]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_53 : List (List Nat) := [[w107,w7,w0,w1,w2,w4],[w476,w7,w0,w1,w2,w4],[w7,w0,w1,w87,w17,w4],[w277,w7,w0,w1,w2,w4],[w74,w5,w0,w3,w44,w2],[w0,w162,w3,w9,w2,w4],[w164,w0,w3,w9,w2,w4],[w74,w0,w3,w9,w36,w4],[w0,w3,w14,w9,w2,w36],[w5,w0,w105,w3,w14,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_53 : LevelN true s21_T 5 s21_d_5_53 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 15 [18415006048693903156,18010421824778712056,3062]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_54 : List (List Nat) := [[w126,w0,w3,w9,w2,w4],[w101,w0,w3,w9,w2,w4],[w5,w30,w3,w9,w2,w4],[w5,w0,w477,w3,w9,w2],[w74,w5,w0,w3,w14,w2],[w182,w0,w3,w14,w9,w2],[w5,w0,w3,w9,w83,w2],[w11,w0,w3,w9,w24,w4],[w11,w38,w3,w9,w2,w4],[w11,w30,w3,w9,w2,w4],[w30,w3,w9,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_54 : LevelN true s21_T 5 s21_d_5_54 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 32 [17906237106588421618,18415122091898440486,13112457962131152780,2237711822485791455,2237711595876389343,2159882702432400095,42000380]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_55 : List (List Nat) := [[w11,w0,w3,w9,w2,w35],[w0,w3,w9,w2,w35],[w21,w0,w162,w3,w2,w4],[w164,w21,w0,w3,w2,w4],[w21,w126,w0,w3,w2,w4],[w101,w21,w0,w3,w2,w4],[w5,w21,w30,w3,w2,w4],[w0,w3,w1,w478,w2,w4],[w0,w3,w1,w63,w2,w36],[w0,w3,w1,w479,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_55 : LevelN true s21_T 5 s21_d_5_55 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 13 [2159119672954155743,17740205746986082269,1050615565]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_56 : List (List Nat) := [[w480,w0,w3,w1,w2,w4],[w73,w5,w0,w3,w1,w4],[w240,w103,w0,w3,w1,w4],[w73,w103,w0,w3,w1,w4],[w16,w5,w88,w3,w1,w2],[w481,w0,w3,w1,w2,w4],[w5,w38,w3,w1,w2,w35],[w5,w30,w3,w1,w2,w35],[w16,w5,w30,w3,w1,w2],[w5,w49,w3,w1,w127,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_56 : LevelN true s21_T 5 s21_d_5_56 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 21 [12474394217581784563,17880684357944735647,17582468538400974381,18585094248237]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_57 : List (List Nat) := [[w5,w0,w159,w3,w1,w2],[w0,w3,w482,w1,w2,w4],[w483,w0,w3,w1,w2,w4],[w114,w38,w3,w1,w2,w4],[w114,w3,w70,w1,w2,w4],[w484,w0,w3,w1,w2,w4],[w114,w51,w3,w1,w2,w4],[w115,w30,w3,w1,w2,w4],[w79,w115,w3,w1,w2,w4],[w485,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_57 : LevelN true s21_T 5 s21_d_5_57 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 9 [51786444518271026]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_58 : List (List Nat) := [[w115,w80,w3,w1,w2,w4],[w11,w13,w0,w3,w1,w63],[w0,w51,w3,w1,w63,w2],[w486,w0,w3,w1,w2,w4],[w487,w0,w3,w1,w2,w4],[w64,w116,w3,w1,w2,w4],[w49,w116,w3,w1,w2,w4],[w0,w488,w3,w1,w2,w4],[w0,w3,w1,w206,w4,w89],[w16,w0,w3,w1,w206,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_58 : LevelN true s21_T 5 s21_d_5_58 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 9 [9212988573307369909,12]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_59 : List (List Nat) := [[w65,w88,w3,w1,w2,w4],[w88,w66,w3,w1,w2,w4],[w489,w0,w3,w1,w2,w4],[w490,w0,w3,w1,w2,w4],[w0,w491,w3,w1,w2,w4],[w64,w278,w3,w1,w2,w4],[w64,w3,w1,w2,w207,w4],[w64,w3,w70,w1,w2,w4],[w0,w492,w3,w1,w2,w4],[w64,w139,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_59 : LevelN true s21_T 5 s21_d_5_59 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 3 [2176]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_60 : List (List Nat) := [[w64,w0,w78,w1,w2,w4],[w11,w0,w208,w3,w1,w4],[w65,w279,w3,w1,w2,w4],[w209,w65,w3,w1,w2,w4],[w79,w65,w3,w1,w2,w4],[w493,w0,w3,w1,w2,w4],[w65,w165,w3,w1,w2,w4],[w0,w494,w3,w1,w2,w4],[w495,w0,w3,w1,w2,w4],[w140,w30,w0,w3,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_60 : LevelN true s21_T 5 s21_d_5_60 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 2 [37104]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_61 : List (List Nat) := [[w280,w38,w3,w1,w2,w4],[w210,w38,w3,w1,w2,w4],[w140,w0,w3,w2,w35,w4],[w140,w0,w3,w2,w4,w496],[w49,w38,w3,w1,w2,w4],[w497,w0,w3,w1,w2,w4],[w281,w30,w3,w1,w2,w4],[w30,w3,w1,w2,w211,w4],[w30,w66,w3,w1,w2,w4],[w0,w498,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_61 : LevelN true s21_T 5 s21_d_5_61 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 9 [158670580937475]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_62 : List (List Nat) := [[w30,w0,w75,w1,w2,w4],[w0,w139,w3,w1,w2,w35],[w0,w499,w3,w1,w2,w4],[w500,w0,w3,w1,w2,w4],[w282,w3,w70,w1,w2,w4],[w283,w3,w70,w1,w2,w4],[w0,w3,w501,w1,w2,w4],[w79,w284,w3,w1,w2,w4],[w79,w285,w3,w1,w2,w4],[w0,w3,w502,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_62 : LevelN true s21_T 5 s21_d_5_62 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 4 [35155]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_63 : List (List Nat) := [[w0,w3,w503,w1,w2,w4],[w0,w3,w504,w1,w2,w4],[w286,w66,w3,w1,w2,w4],[w287,w66,w3,w1,w2,w4],[w166,w66,w3,w1,w2,w4],[w0,w505,w3,w1,w2,w4],[w288,w49,w3,w1,w2,w4],[w289,w49,w3,w1,w2,w4],[w506,w0,w3,w1,w2,w4],[w167,w49,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_63 : LevelN true s21_T 5 s21_d_5_63 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 0 []) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_64 : List (List Nat) := [[w16,w0,w3,w1,w507,w4],[w0,w508,w3,w1,w2,w4],[w509,w0,w3,w1,w2,w4],[w0,w51,w58,w3,w1,w4],[w290,w51,w3,w1,w2,w4],[w291,w0,w45,w1,w2,w4],[w292,w51,w3,w1,w2,w4],[w293,w0,w47,w1,w2,w4],[w294,w51,w3,w1,w2,w4],[w295,w0,w45,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_64 : LevelN true s21_T 5 s21_d_5_64 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 2 [3086696927]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5_65 : List (List Nat) := [[w296,w80,w3,w1,w2,w4],[w0,w47,w297,w1,w2,w4],[w80,w3,w298,w1,w2,w4],[w299,w80,w3,w1,w2,w4],[w0,w300,w45,w1,w2,w4],[w301,w0,w47,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_65 : LevelN true s21_T 5 s21_d_5_65 := levelStep_fast (nl := 132) (nx := s21_x_4) (decHints s21_P 0 []) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_5 : List (List Nat) := ((((((s21_d_5_0 ++ s21_d_5_1) ++ (s21_d_5_2 ++ s21_d_5_3)) ++ ((s21_d_5_4 ++ s21_d_5_5) ++ (s21_d_5_6 ++ s21_d_5_7))) ++ (((s21_d_5_8 ++ s21_d_5_9) ++ (s21_d_5_10 ++ s21_d_5_11)) ++ ((s21_d_5_12 ++ s21_d_5_13) ++ (s21_d_5_14 ++ s21_d_5_15)))) ++ ((((s21_d_5_16 ++ s21_d_5_17) ++ (s21_d_5_18 ++ s21_d_5_19)) ++ ((s21_d_5_20 ++ s21_d_5_21) ++ (s21_d_5_22 ++ s21_d_5_23))) ++ (((s21_d_5_24 ++ s21_d_5_25) ++ (s21_d_5_26 ++ s21_d_5_27)) ++ ((s21_d_5_28 ++ s21_d_5_29) ++ (s21_d_5_30 ++ (s21_d_5_31 ++ s21_d_5_32)))))) ++ (((((s21_d_5_33 ++ s21_d_5_34) ++ (s21_d_5_35 ++ s21_d_5_36)) ++ ((s21_d_5_37 ++ s21_d_5_38) ++ (s21_d_5_39 ++ s21_d_5_40))) ++ (((s21_d_5_41 ++ s21_d_5_42) ++ (s21_d_5_43 ++ s21_d_5_44)) ++ ((s21_d_5_45 ++ s21_d_5_46) ++ (s21_d_5_47 ++ s21_d_5_48)))) ++ ((((s21_d_5_49 ++ s21_d_5_50) ++ (s21_d_5_51 ++ s21_d_5_52)) ++ ((s21_d_5_53 ++ s21_d_5_54) ++ (s21_d_5_55 ++ s21_d_5_56))) ++ (((s21_d_5_57 ++ s21_d_5_58) ++ (s21_d_5_59 ++ s21_d_5_60)) ++ ((s21_d_5_61 ++ s21_d_5_62) ++ (s21_d_5_63 ++ (s21_d_5_64 ++ s21_d_5_65)))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s21_l_5_0 s21_l_5_1) (LevelN_append s21_l_5_2 s21_l_5_3)) (LevelN_append (LevelN_append s21_l_5_4 s21_l_5_5) (LevelN_append s21_l_5_6 s21_l_5_7))) (LevelN_append (LevelN_append (LevelN_append s21_l_5_8 s21_l_5_9) (LevelN_append s21_l_5_10 s21_l_5_11)) (LevelN_append (LevelN_append s21_l_5_12 s21_l_5_13) (LevelN_append s21_l_5_14 s21_l_5_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s21_l_5_16 s21_l_5_17) (LevelN_append s21_l_5_18 s21_l_5_19)) (LevelN_append (LevelN_append s21_l_5_20 s21_l_5_21) (LevelN_append s21_l_5_22 s21_l_5_23))) (LevelN_append (LevelN_append (LevelN_append s21_l_5_24 s21_l_5_25) (LevelN_append s21_l_5_26 s21_l_5_27)) (LevelN_append (LevelN_append s21_l_5_28 s21_l_5_29) (LevelN_append s21_l_5_30 (LevelN_append s21_l_5_31 s21_l_5_32)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s21_l_5_33 s21_l_5_34) (LevelN_append s21_l_5_35 s21_l_5_36)) (LevelN_append (LevelN_append s21_l_5_37 s21_l_5_38) (LevelN_append s21_l_5_39 s21_l_5_40))) (LevelN_append (LevelN_append (LevelN_append s21_l_5_41 s21_l_5_42) (LevelN_append s21_l_5_43 s21_l_5_44)) (LevelN_append (LevelN_append s21_l_5_45 s21_l_5_46) (LevelN_append s21_l_5_47 s21_l_5_48)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s21_l_5_49 s21_l_5_50) (LevelN_append s21_l_5_51 s21_l_5_52)) (LevelN_append (LevelN_append s21_l_5_53 s21_l_5_54) (LevelN_append s21_l_5_55 s21_l_5_56))) (LevelN_append (LevelN_append (LevelN_append s21_l_5_57 s21_l_5_58) (LevelN_append s21_l_5_59 s21_l_5_60)) (LevelN_append (LevelN_append s21_l_5_61 s21_l_5_62) (LevelN_append s21_l_5_63 (LevelN_append s21_l_5_64 s21_l_5_65)))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_x_5 := toC16 s21_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_n_5 : 685 = s21_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_0 : List (List Nat) := [[w6,w10,w3,w1,w2,w4],[w6,w10,w3,w1,w2],[w6,w15,w3,w1,w2,w17,w4],[w28,w6,w15,w3,w1,w2,w4],[w13,w6,w15,w3,w1,w2,w4],[w0,w3,w1,w23,w4],[w25,w15,w0,w1,w2,w17,w4],[w28,w25,w15,w0,w1,w2,w4],[w13,w25,w15,w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_0 : LevelN true s21_T 6 s21_d_6_0 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 88 [4904717180775514337,13977273139857515690,5351540882629541802,18167483393095228686,10808029859242598181,4581380494567677917,2166759590564164697,2169642113973486053,5474453410460897760,114]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_1 : List (List Nat) := [[w0,w3,w1,w121,w2,w42,w4],[w0,w3,w1,w121,w2,w92],[w10,w0,w3,w1,w121,w2,w4],[w10,w0,w3,w1,w121,w2],[w183,w15,w0,w3,w1,w2,w4],[w15,w0,w3,w1,w510,w2,w4],[w0,w3,w1,w2,w42,w92],[w10,w0,w3,w1,w2,w42,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_1 : LevelN true s21_T 6 s21_d_6_1 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 108 [9887302010968715743,3313718997462959073,14636118796469772176,18011988719430140639,12278213322355600436,4750288731118041590,15861656915562874337,17332503440239111678,13956705797034423581,17574239902986008950,18208579980743393325,8578940511290777348,7243189011050678351,1706]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_2 : List (List Nat) := [[w10,w0,w3,w1,w2,w42],[w15,w0,w3,w1,w42,w17,w4],[w15,w0,w3,w1,w2,w302,w4],[w104,w15,w0,w3,w1,w2,w4],[w0,w3,w12,w1,w2,w42,w4],[w0,w3,w1,w33,w2,w42,w4],[w5,w0,w3,w1,w2,w42,w4],[w0,w3,w1,w31,w2,w42,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_2 : LevelN true s21_T 6 s21_d_6_2 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 77 [13161261923781527631,15213063831742714906,14968590707938156253,17371695463008240010,17463779877068965764,14631269124264826500,17612443461897467904,2159405690346196859,550640864187]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_3 : List (List Nat) := [[w16,w0,w3,w1,w2,w42,w4],[w28,w0,w3,w1,w2,w42,w4],[w0,w3,w1,w2,w302,w4],[w0,w3,w1,w2,w130,w4],[w0,w3,w1,w2,w130],[w149,w28,w0,w3,w1,w2,w4],[w10,w0,w3,w1,w2],[w303,w0,w3,w1,w2,w17,w4],[w15,w0,w3,w1,w2,w17,w92]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_3 : LevelN true s21_T 6 s21_d_6_3 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 133 [234770879765056688,17877069171614887411,8328158598895517697,8391365090218270832,8103766131377148388,136266950855496928,16087189879032767518,8288332914045773074,14271425925606573814,1446150218507017582,666196151717192846,5749722329412219672,2067678965895540208,46159284591]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_4 : List (List Nat) := [[w15,w0,w3,w1,w2,w84,w4],[w28,w10,w15,w0,w3,w1,w2],[w13,w10,w15,w0,w3,w1,w2],[w10,w15,w0,w3,w1,w106,w2],[w146,w10,w15,w0,w3,w1,w2],[w10,w15,w0,w3,w1,w2,w84],[w104,w10,w15,w0,w3,w1,w2],[w10,w15,w0,w3,w1,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_4 : LevelN true s21_T 6 s21_d_6_4 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 64 [1014188823778177520,1819301112154100447,13534433178203645425,1360065209419357247,2735319122869270779,16571753084749677279,10804222942877008991,10312910209312353517,2285388]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_5 : List (List Nat) := [[w10,w0,w3,w1,w106,w2,w4],[w10,w0,w3,w1,w2,w84,w4],[w10,w0,w3,w12,w1,w2,w4],[w10,w3,w12,w1,w2,w4],[w10,w0,w3,w1,w33,w2,w4],[w10,w0,w3,w1,w2,w20,w4],[w5,w10,w0,w3,w1,w2],[w10,w0,w3,w1,w31,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_5 : LevelN true s21_T 6 s21_d_6_5 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 133 [16051222775191910092,12256104998549425949,13673468404646158625,16959186663253999310,15919075754761929185,2158669939580254079,15237408320482175877,18016483193907503610,6585412819182070797,7352688063417835631,7044182399880981725,7580716786302547473,117262524554039]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_6 : List (List Nat) := [[w10,w0,w3,w1,w2,w24,w4],[w16,w10,w0,w3,w1,w2],[w10,w0,w3,w1,w2,w17,w4],[w28,w10,w0,w3,w1,w2],[w13,w10,w0,w3,w1,w2],[w10,w7,w0,w1,w2],[w10,w0,w3,w1,w106,w2],[w146,w10,w0,w3,w1,w2],[w10,w0,w3,w1,w2,w84],[w104,w10,w0,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_6 : LevelN true s21_T 6 s21_d_6_6 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 261 [5091993156266362724,7914774435848444948,2181509667936150239,18280724360057075995,10838658083603869164,13788724733469430161,7791067648850544237,16053431968930031254,7908716873337720542,15487145085647566401,4567263517002328685,5351154978663641597,7003905985188902566,14348396133651278703,15884756392387310077,17740487430512063199,7914559510799151917,17144293352265420509,7398088515224514977,15858982022459350047,17033817127797875734,18289934757445971446,18360857779360477997,17360285212850483176,1878880461413048121,7988786358463538347,7396869601133183262,17502731938168755780,9193240056086962113,12792]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_7 : List (List Nat) := [[w10,w0,w3,w12,w1,w2],[w10,w3,w12,w1,w2],[w10,w0,w3,w1,w33,w2],[w10,w0,w3,w1,w2,w20],[w10,w0,w3,w1,w31,w2],[w10,w0,w3,w1,w2,w24],[w10,w0,w3,w1,w2,w17],[w22,w0,w3,w1,w2,w4],[w34,w15,w0,w3,w2,w4],[w41,w15,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_7 : LevelN true s21_T 6 s21_d_6_7 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 297 [16261207861225180849,17427830492744466754,15986729418182722845,13978558409895374316,14895006938662293468,12911248604122314173,16089659010216490879,15878416809201637457,6619311916080651099,16102609057947865567,2146729000182085713,17371990068957404446,13898040225631825345,12351793916355149258,17518934319579652572,15938787528644871394,17072388757294800365,15861344796875077286,2300474389705904356,7263195675551727324,5603001376534408042,15987459664699465486,2300754826654372942,6482442241051101171,17083032089661458783,14831959879137025473,2152118226627198430,7494140634645733665,1302123093905249911,4991471925773603346,9177631424142587205,1131236657126761053,8282734835574747888,3409878168751569711,14919005890118962439,1]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_8 : List (List Nat) := [[w15,w0,w3,w40,w1,w2,w4],[w22,w0,w1,w2,w4],[w15,w0,w12,w1,w2,w17,w4],[w28,w15,w0,w12,w1,w2,w4],[w13,w15,w0,w12,w1,w2,w4],[w22,w3,w1,w2,w4],[w15,w3,w12,w1,w2,w17,w4],[w28,w15,w3,w12,w1,w2,w4],[w13,w15,w3,w12,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_8 : LevelN true s21_T 6 s21_d_6_8 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 83 [16077309789158670001,11830385861784631106,16090503642363066527,11092738475008327490,6137840521251256801,17893609963871687391,16119840994398016813,14976427883850759250,16080756537314636326,2751120007715680610,17681940579521618655,7124560667505516412,5576265132492696057,11518515284859318174,16116118565776993790,3312523830033774194,5921664509939507095,421678117599]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_9 : List (List Nat) := [[w108,w15,w0,w3,w1,w2,w4],[w15,w0,w3,w1,w85,w2,w4],[w15,w0,w3,w1,w20,w17,w4],[w15,w0,w3,w1,w2,w48,w4],[w15,w0,w8,w1,w2,w4],[w15,w0,w3,w9,w2,w4],[w15,w0,w3,w1,w2,w36,w4],[w16,w5,w15,w0,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_9 : LevelN true s21_T 6 s21_d_6_9 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 99 [15050857264781004272,2262901642472205812,15050750254806418798,6973385047767198966,4263708988598527301,7660375190494574271,15200850895707447407,17852164403578843362,15199907939883814866,15131284601959483894,16068988264829025039,13457021296721643728,4031]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_10 : List (List Nat) := [[w98,w15,w0,w3,w1,w2,w4],[w15,w0,w3,w1,w63,w2,w4],[w15,w0,w3,w1,w2,w67,w4],[w15,w0,w3,w1,w2,w57,w4],[w150,w15,w0,w3,w1,w2,w4],[w150,w0,w3,w1,w2,w4],[w107,w15,w0,w1,w2,w4],[w13,w15,w0,w3,w1,w17,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_10 : LevelN true s21_T 6 s21_d_6_10 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 80 [15050855065761943024,8007232672628828666,9642283114213916997,17664140481773272832,9840984353442402198,1135203933290535305,229936065655529307,13886618485420698608,2620247875566006]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_11 : List (List Nat) := [[w15,w0,w3,w1,w2,w76,w4],[w15,w184,w0,w3,w1,w2,w4],[w184,w0,w3,w1,w2,w4],[w15,w0,w75,w1,w2,w4],[w15,w0,w3,w1,w2,w122,w4],[w13,w132,w0,w3,w1,w2,w4],[w15,w132,w0,w3,w1,w2,w4],[w132,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_11 : LevelN true s21_T 6 s21_d_6_11 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 106 [17316116640485706993,10534800456564453677,5696614065825155447,1010208261249453968,17443249718463487829,3296471718143325830,8462802233869650,8106231663869981407,2377919457721569032,8921499433828585984,8277498400782450446,811488708603]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_12 : List (List Nat) := [[w13,w511,w0,w3,w1,w2,w4],[w13,w15,w0,w45,w1,w2,w4],[w15,w0,w45,w1,w2,w4],[w13,w15,w0,w47,w1,w2,w4],[w6,w0,w12,w1,w2,w17,w4],[w28,w6,w0,w12,w1,w2,w4],[w13,w6,w0,w12,w1,w2,w4],[w54,w3,w12,w1,w2,w4],[w25,w3,w12,w1,w2,w17,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_12 : LevelN true s21_T 6 s21_d_6_12 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 51 [17811161852110470095,2496953823726100485,2342680591608071253,16290674862574913522,39160398400]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_13 : List (List Nat) := [[w28,w25,w3,w12,w1,w2,w4],[w13,w25,w3,w12,w1,w2,w4],[w0,w3,w12,w1,w2,w100,w4],[w0,w3,w12,w1,w14,w2,w4],[w0,w3,w12,w1,w14,w2],[w41,w29,w0,w3,w1,w2,w4],[w29,w0,w3,w40,w1,w2,w4],[w0,w3,w12,w1,w2,w50,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_13 : LevelN true s21_T 6 s21_d_6_13 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 90 [81310040475353465,2368741880675373696,17357334700447479331,17412026270776291683,795910065549676882,3414889307095383251,4597422000441353205,15004067617577368794,16962734550450899700,14367752605859391798,378405]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_14 : List (List Nat) := [[w26,w34,w0,w3,w2,w4],[w26,w0,w3,w40,w1,w2,w4],[w0,w3,w12,w1,w2,w53,w4],[w34,w18,w0,w3,w2,w4],[w41,w18,w0,w3,w1,w2,w4],[w60,w18,w3,w12,w1,w2,w4],[w152,w18,w3,w12,w1,w2,w4],[w152,w3,w12,w1,w2,w4],[w18,w3,w12,w1,w141,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_14 : LevelN true s21_T 6 s21_d_6_14 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 82 [17679776576913782707,3312168221841236684,7977703084549738312,179879851096742641,2823674444926923648,6353998599943445295,3396473816644385583,1015364914133725223,2453921786224631570,145506640401]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_15 : List (List Nat) := [[w18,w3,w12,w1,w2,w53,w4],[w32,w18,w3,w12,w1,w2,w4],[w11,w18,w3,w12,w1,w2,w4],[w18,w3,w56,w12,w2,w4],[w34,w18,w3,w12,w1,w2,w4],[w34,w18,w3,w12,w2,w4],[w41,w18,w3,w12,w1,w2,w4],[w18,w3,w12,w1,w2,w17,w4],[w32,w5,w3,w12,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_15 : LevelN true s21_T 6 s21_d_6_15 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 33 [9159753614925034159,3094221881079230943,3120912062811911410,3111721457458937039,17620384114237469426,171924387]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_16 : List (List Nat) := [[w11,w5,w3,w12,w1,w2,w4],[w5,w3,w12,w1,w2,w17,w4],[w0,w3,w12,w1,w2,w113,w4],[w0,w3,w12,w1,w68,w2,w4],[w41,w32,w0,w3,w1,w2,w4],[w32,w0,w3,w40,w1,w2,w4],[w0,w3,w12,w1,w2,w35,w4],[w11,w34,w0,w3,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_16 : LevelN true s21_T 6 s21_d_6_16 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 78 [1005908657486870111,2368649226197024562,9227630303708657886,2319599506982208223,8013258889417134326,14193519595887703667,8878483992809800415,16501465214549685115,6594078489290198256,17298093076472213727,3521594025633024]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_17 : List (List Nat) := [[w11,w0,w3,w40,w1,w2,w4],[w11,w13,w0,w3,w12,w1,w4],[w0,w3,w12,w1,w2,w77,w4],[w34,w0,w27,w3,w2,w4],[w41,w0,w27,w3,w1,w2,w4],[w41,w0,w3,w56,w2,w4],[w0,w3,w56,w40,w2,w4],[w13,w0,w3,w56,w12,w2,w4],[w0,w3,w12,w1,w2,w187,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_17 : LevelN true s21_T 6 s21_d_6_17 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 112 [6738193735205945008,16125189001205187997,9430382648470453634,12932992331735368190,3398862206303806199,71160290241154903,5550690384821285349,2491527686688494050,661462208567280351,3310303209476543778,5114196888162394649,18411523594601402126,9430319014407512584,16071361555176747567,1004896862163825042,713616064050099]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_18 : List (List Nat) := [[w0,w3,w12,w1,w188,w2,w4],[w41,w34,w0,w3,w1,w2,w4],[w34,w0,w3,w40,w1,w2,w4],[w34,w0,w3,w12,w2,w187,w4],[w34,w0,w3,w12,w188,w2,w4],[w41,w34,w0,w3,w2,w4],[w34,w0,w3,w40,w2,w4],[w13,w34,w0,w3,w12,w2,w4],[w13,w34,w0,w3,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_18 : LevelN true s21_T 6 s21_d_6_18 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 120 [2519244710974256703,3805677146174225202,1006470093614061435,2861354624755071923,17472602843023602299,2171715214375872813,16101203399456989669,17677226737675401362,2519679858365357824,16069111636373705439,16078679839172262546,17923362104075156370,3616312632913616640,14770451228969376667,3386978702947307349,1137209414988267762,493689467632]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_19 : List (List Nat) := [[w28,w0,w3,w1,w2,w304,w4],[w0,w3,w1,w2,w512,w4],[w186,w0,w3,w12,w1,w2,w4],[w0,w3,w12,w1,w2,w153,w4],[w41,w0,w3,w40,w1,w2,w4],[w41,w13,w0,w3,w12,w1,w4],[w0,w3,w1,w2,w153,w4],[w41,w28,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_19 : LevelN true s21_T 6 s21_d_6_19 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 78 [1019826970032993027,506436400318994181,17406403961193291566,7064731131435747629,16090524652332056751,10583205334437342866,9620395243235519993,10583233588884640661,234255]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_20 : List (List Nat) := [[w0,w3,w12,w1,w2,w154,w4],[w13,w0,w3,w40,w12,w1,w2],[w0,w3,w40,w1,w513,w2,w4],[w0,w3,w40,w1,w2,w154,w4],[w0,w3,w40,w1,w2,w17,w4],[w13,w0,w3,w40,w1,w2],[w305,w0,w3,w1,w2,w17,w4],[w0,w3,w133,w12,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_20 : LevelN true s21_T 6 s21_d_6_20 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 64 [337674511884410657,16084938083248140523,473843962894547858,17339666927136729960,16962852150183074349,11736246938812413103,3039352722087955185,57934427076985567]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_21 : List (List Nat) := [[w0,w3,w133,w1,w2,w4],[w13,w0,w3,w12,w1,w17,w4],[w0,w3,w12,w1,w2,w76,w4],[w0,w3,w151,w12,w1,w2,w4],[w0,w3,w151,w1,w2,w4],[w0,w3,w12,w1,w2,w122,w4],[w13,w0,w3,w514,w1,w2,w4],[w13,w0,w3,w109,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_21 : LevelN true s21_T 6 s21_d_6_21 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 109 [3521572066995074767,18217396052321172701,9263774266747245325,10363642519726102921,4192271328575950320,11736103152021900155,16079607899209138129,14840220531164128418,18185292456930599647,1007925817618142149,8755007123562666483,3521751133454323095,25383269672284703,9401396831595662834,1927]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_22 : List (List Nat) := [[w0,w3,w109,w12,w1,w2,w4],[w0,w3,w109,w1,w2,w4],[w0,w3,w1,w99,w2,w23,w4],[w0,w3,w1,w99,w23,w4],[w0,w3,w39,w1,w99,w4],[w0,w3,w46,w1,w99,w2,w4],[w6,w5,w3,w1,w99,w2,w4],[w515,w6,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_22 : LevelN true s21_T 6 s21_d_6_22 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 100 [16125470469236132303,18149751827382202722,9761714065617501709,3948724541893412728,14487829386659881353,13160327124103237873,8205345576079914164,1438943090615721458,14385306227543457553,14085408287891519945,16112241132775812598,10862869917736173280,176167065026949416]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_23 : List (List Nat) := [[w6,w0,w3,w1,w155,w2,w4],[w0,w3,w46,w1,w2,w23,w4],[w6,w5,w3,w1,w2,w23,w4],[w6,w0,w3,w1,w23,w17,w4],[w13,w6,w0,w3,w1,w23,w4],[w6,w0,w3,w1,w2,w52,w4],[w306,w6,w0,w3,w1,w2,w4],[w0,w3,w46,w1,w23,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_23 : LevelN true s21_T 6 s21_d_6_23 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 85 [17844070320726177473,915714696457678349,11736211280145910960,1770180506834302139,17299991026863365888,17330145133111343661,11736209897345337117,6188322952893437020,17946594190165363502,12889039672391179408,322846979249]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_24 : List (List Nat) := [[w6,w5,w3,w1,w23,w4],[w6,w0,w3,w1,w23,w516,w4],[w189,w6,w0,w3,w1,w23,w4],[w28,w6,w0,w3,w1,w23,w4],[w6,w0,w3,w1,w52,w23,w4],[w306,w6,w0,w3,w1,w23,w4],[w25,w0,w3,w1,w2,w23,w4],[w0,w3,w1,w33,w2,w23,w4],[w5,w0,w3,w1,w2,w23,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_24 : LevelN true s21_T 6 s21_d_6_24 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 100 [5410616536488160753,18315940870290812689,1259651058366372653,3311474704415137355,16079853950087220123,17423050463861669282,18064746342829202576,4547669134449529232,16090032287830330129,18027339579260793522,10137616734602604021,2842298131635227392,3868533809202360799,12812093189195167104,7018284214475599884,7]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_25 : List (List Nat) := [[w32,w0,w3,w1,w2,w23,w4],[w0,w27,w3,w1,w2,w23,w4],[w28,w0,w3,w1,w2,w23,w4],[w0,w3,w1,w2,w52,w4],[w25,w0,w3,w1,w23,w4],[w0,w3,w1,w33,w23,w4],[w5,w0,w3,w1,w23,w4],[w32,w0,w3,w1,w23,w4],[w0,w27,w3,w1,w23,w4],[w189,w0,w3,w1,w23,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_25 : LevelN true s21_T 6 s21_d_6_25 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 213 [14643829066173186251,16946470851162196736,1151564651487232203,8205387787933397449,4123405127746344964,16235723363356970503,14991552736717238720,16235771523165893321,8205372982230982128,17373780982600970071,11317925261098321693,10445172111350680320,18315906649601261899,4336395859787525165,1860000603703527695,13020210749856879297,5489316478346071541,14631722131175686475,6642234082477448448,14487829374101425948,5468202467223245041,14991552736717238725,6679343597894704729,17632921915167345109,14487829755483679789,33334169089]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_26 : List (List Nat) := [[w28,w0,w3,w1,w23,w4],[w0,w3,w1,w52,w23,w4],[w0,w3,w1,w2,w517,w4],[w190,w28,w0,w3,w1,w2,w4],[w0,w3,w39,w46,w1,w4],[w6,w5,w3,w39,w1,w4],[w28,w6,w0,w3,w39,w1,w4],[w0,w3,w1,w518,w4],[w212,w0,w3,w1,w2,w17,w4],[w6,w0,w3,w1,w2,w191,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_26 : LevelN true s21_T 6 s21_d_6_26 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 177 [1033874704660755137,17421252405695281423,10444095792546250896,11318040389098785039,6473303567463922865,10444350077580636639,8143830702601547248,17742274940760428913,12406839927487549197,6044319080479757104,8037175297833278510,14708177212406350053,14754600593661936095,6853460343855963929,3312899942062857238,15195140942151671788,6871119312134680048,11253701580058027510,3311584720000462321,423641816254848077,16149435336820384030,3566913705994832737,2423068914320485875]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_27 : List (List Nat) := [[w25,w0,w3,w46,w1,w2,w4],[w0,w3,w46,w1,w33,w2,w4],[w0,w3,w46,w1,w2,w20,w4],[w32,w0,w3,w46,w1,w2,w4],[w11,w0,w3,w46,w1,w2,w4],[w0,w3,w46,w1,w519,w2,w4],[w0,w3,w46,w1,w2,w191,w4],[w0,w3,w46,w1,w2,w17,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_27 : LevelN true s21_T 6 s21_d_6_27 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 64 [4674515832840808354,11993846285879093867,600850643322639190,7409229961617815228,9020133042090617728,681551]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_28 : List (List Nat) := [[w6,w0,w3,w1,w2,w86,w4],[w6,w0,w54,w3,w1,w2,w4],[w6,w25,w0,w1,w2,w17,w4],[w28,w6,w25,w0,w1,w2,w4],[w13,w6,w25,w0,w1,w2,w4],[w6,w54,w3,w1,w2,w4],[w6,w25,w3,w1,w2,w17,w4],[w28,w6,w25,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_28 : LevelN true s21_T 6 s21_d_6_28 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 46 [8201356745705554416,2405443858600832502,3312629381912794382,14927975772863722141,4590278712783474165,17600666694630444539,688053]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_29 : List (List Nat) := [[w13,w6,w25,w3,w1,w2,w4],[w108,w6,w0,w3,w1,w2,w4],[w6,w0,w3,w1,w85,w2,w4],[w11,w6,w0,w3,w1,w20,w4],[w6,w0,w3,w1,w20,w17,w4],[w6,w0,w3,w1,w2,w48,w4],[w32,w6,w18,w3,w1,w2,w4],[w11,w6,w18,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_29 : LevelN true s21_T 6 s21_d_6_29 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 46 [17305096140442137311,17420731945923244386,17387629746231162653,18145811075153218691,2405140388608999786,81784218537797]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_30 : List (List Nat) := [[w6,w18,w3,w1,w2,w17,w4],[w6,w7,w0,w1,w2,w4],[w6,w0,w3,w9,w2,w4],[w6,w0,w3,w1,w2,w36,w4],[w6,w5,w72,w3,w1,w2,w4],[w6,w72,w3,w1,w2,w4],[w6,w5,w7,w3,w1,w2,w4],[w6,w5,w7,w1,w2,w4],[w6,w7,w1,w2,w4],[w6,w5,w3,w1,w9,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_30 : LevelN true s21_T 6 s21_d_6_30 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 186 [4767974849693761759,17807093227389239730,17807076739111701293,4990800130214272896,8210766849432024052,12912014619919426210,14042183153732264176,13504623616740807411,2158052088852182715,4679309299015742103,16338793297704849167,18059748703538458096,1878320039667428653,11736737567187276306,17483580275360226078,1020729015333478266,1055847736885424863,2471963770979558050,9291641754785546047,3404708089304133282,17579554417521147662,8211666169550993423,4593181147473508367,12627953713941458431,4607450574532554559,16557620064496]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_31 : List (List Nat) := [[w6,w5,w3,w9,w2,w4],[w6,w5,w21,w3,w2,w4],[w6,w5,w3,w1,w2,w36,w4],[w32,w6,w5,w3,w1,w2,w4],[w11,w6,w5,w3,w1,w2,w4],[w6,w5,w3,w1,w2,w17,w4],[w6,w0,w3,w1,w2,w113,w4],[w6,w0,w3,w1,w68,w2,w4],[w6,w0,w3,w1,w2,w35,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_31 : LevelN true s21_T 6 s21_d_6_31 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 100 [3312031247062979295,17357641539622088461,8205328788182196090,16347959092563689257,12889036257121792250,6913862026961694199,3327580557192393469,6854180608015721183,18150315682982523645,16347972364216955530,12421455473176338252,10245109717681431263,18378943917371351775,17296130376243805741,16097893727055455501,16347891893576529346,16097754538980475996,286178]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_32 : List (List Nat) := [[w11,w13,w6,w0,w3,w1,w4],[w6,w0,w3,w1,w2,w77,w4],[w6,w0,w3,w134,w1,w2,w4],[w0,w3,w134,w1,w2,w4],[w6,w0,w58,w1,w2,w4],[w13,w6,w0,w3,w1,w17,w4],[w6,w0,w3,w1,w2,w76,w4],[w6,w156,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_32 : LevelN true s21_T 6 s21_d_6_32 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 109 [36062882134095061,16087123122692751839,17515362939955314082,3567378383466925843,9331985717812851250,10466251739917008654,2158366674556188520,17595332796261523224,16206816731836138765,4680454832025771504,3314036756707145391,16087126497148159214,7783613096654664321,284535051485485963,8058652716094947807,3313157147610571487,16957]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_33 : List (List Nat) := [[w156,w0,w3,w1,w2,w4],[w6,w0,w78,w1,w2,w4],[w6,w0,w3,w1,w2,w122,w4],[w13,w123,w0,w3,w1,w2,w4],[w6,w123,w0,w3,w1,w2,w4],[w123,w0,w3,w1,w2,w4],[w13,w520,w0,w3,w1,w2,w4],[w13,w6,w0,w45,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_33 : LevelN true s21_T 6 s21_d_6_33 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 98 [9225790383456457521,16086890802808067961,5112394011596682576,14042200745893355315,17448744663153126904,1233709586072948765,17331993292483780352,2450239746398288429,8135924764386079632,1093799123160439943,9731887678348391135,1024]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_34 : List (List Nat) := [[w13,w6,w0,w47,w1,w2,w4],[w6,w0,w47,w1,w2,w4],[w0,w3,w1,w213,w2,w86,w4],[w0,w54,w3,w1,w213,w2,w4],[w521,w25,w0,w3,w1,w2,w4],[w25,w0,w3,w1,w522,w2,w4],[w0,w54,w3,w1,w2,w86,w4],[w25,w0,w3,w1,w2,w307,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_34 : LevelN true s21_T 6 s21_d_6_34 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 63 [12889100866522711296,2157829388876320256,9364075390252998496,1096518822498918640,7502417029244132718,2234461622873088242,8647438095947204488,109059576]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_35 : List (List Nat) := [[w523,w25,w0,w3,w1,w2,w4],[w29,w0,w3,w1,w2,w86,w4],[w18,w0,w3,w1,w2,w86,w4],[w0,w3,w1,w31,w2,w86,w4],[w16,w0,w3,w1,w2,w86,w4],[w28,w0,w3,w1,w2,w86,w4],[w0,w3,w1,w2,w307,w4],[w0,w3,w1,w2,w524,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_35 : LevelN true s21_T 6 s21_d_6_35 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 78 [5827429804035080671,2234799108516748791,9587583622685065352,3991736284994275331,8655340701366804272,8328165612940970048,5136145241366257776,16172556829395751828,2]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_36 : List (List Nat) := [[w308,w28,w0,w3,w1,w2,w4],[w309,w0,w3,w1,w2,w17,w4],[w25,w0,w3,w1,w2,w310,w4],[w29,w0,w54,w3,w1,w2,w4],[w26,w0,w54,w3,w1,w2,w4],[w0,w54,w3,w1,w525,w2,w4],[w0,w54,w3,w1,w2,w310,w4],[w0,w54,w3,w1,w31,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_36 : LevelN true s21_T 6 s21_d_6_36 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 45 [3644286653486280179,15021940304130289139,15029463955302047537,17543350587840648817,120474]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_37 : List (List Nat) := [[w0,w54,w3,w1,w2,w24,w4],[w0,w54,w3,w1,w2,w17,w4],[w25,w0,w3,w1,w2,w100,w4],[w25,w0,w3,w1,w14,w2,w4],[w25,w0,w3,w1,w14,w2],[w25,w0,w3,w1,w2,w50,w4],[w25,w0,w3,w1,w2,w53,w4],[w98,w25,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_37 : LevelN true s21_T 6 s21_d_6_37 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 71 [3311049769981431926,17502410851436523743,1004984120820364557,17729320480648085254,7204056119939349313,2235489594147542319,6980335263748661746,17296351473166670880,6985223854263164957]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_38 : List (List Nat) := [[w25,w0,w3,w1,w63,w2,w4],[w25,w0,w3,w1,w2,w67,w4],[w25,w0,w3,w1,w2,w57,w4],[w25,w0,w147,w3,w1,w2,w4],[w0,w147,w3,w1,w2,w4],[w13,w25,w0,w3,w1,w17,w4],[w25,w0,w3,w1,w2,w76,w4],[w25,w148,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_38 : LevelN true s21_T 6 s21_d_6_38 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 53 [8629582016660508146,4540155092704192454,17929638489305002847,9910330628669300532,17477234169451341977,712752951085]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_39 : List (List Nat) := [[w148,w0,w3,w1,w2,w4],[w25,w0,w3,w1,w2,w122,w4],[w13,w131,w0,w3,w1,w2,w4],[w25,w131,w0,w3,w1,w2,w4],[w131,w0,w3,w1,w2,w4],[w13,w526,w0,w3,w1,w2,w4],[w0,w3,w69,w1,w33,w2,w4],[w0,w59,w3,w1,w33,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_39 : LevelN true s21_T 6 s21_d_6_39 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 74 [9225790382937289251,6980470768247215993,1287807451975852531,215941815989571056,9886405036465063103,18073753771975346295,279100160331454493,17524794035604086608,69758931981]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_40 : List (List Nat) := [[w0,w3,w1,w33,w2,w50,w4],[w26,w0,w110,w3,w1,w2,w4],[w26,w111,w0,w3,w1,w2,w4],[w26,w0,w3,w1,w85,w2,w4],[w0,w3,w55,w1,w33,w2,w4],[w60,w0,w3,w1,w33,w2,w4],[w0,w3,w1,w33,w2,w53,w4],[w18,w0,w110,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_40 : LevelN true s21_T 6 s21_d_6_40 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 53 [1215696773270527862,955008329279468550,17759488691493134165,8146435122799703777,4464443879196988723,16075602744193383472,321195873670928]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_41 : List (List Nat) := [[w111,w18,w0,w3,w1,w2,w4],[w108,w18,w0,w3,w1,w2,w4],[w527,w0,w3,w1,w2,w4],[w13,w0,w110,w3,w1,w2,w4],[w0,w3,w528,w1,w2,w4],[w13,w111,w0,w3,w1,w2,w4],[w11,w0,w3,w1,w33,w24,w4],[w0,w3,w1,w311,w2,w24,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_41 : LevelN true s21_T 6 s21_d_6_41 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 91 [2523105755610222065,1306434151999999472,5188297625336837987,2951790028533410036,16088269501241507312,6140221944199518849,7275096256451656022,9254965358071135728,64329476702687]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_42 : List (List Nat) := [[w0,w3,w1,w311,w2,w4],[w0,w3,w1,w85,w2,w24,w4],[w0,w3,w1,w33,w2,w67,w4],[w214,w0,w3,w1,w33,w2,w4],[w11,w38,w3,w1,w33,w2,w4],[w11,w30,w3,w1,w33,w2,w4],[w30,w3,w1,w33,w2,w4],[w11,w0,w3,w1,w312,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_42 : LevelN true s21_T 6 s21_d_6_42 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 58 [9358343151788502413,8538833935367937530,279001626343114343,148057625495547961,17294126313838156176,267997162135072829]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_43 : List (List Nat) := [[w0,w3,w1,w312,w2,w4],[w215,w0,w3,w1,w33,w2,w4],[w0,w3,w1,w33,w2,w35,w4],[w11,w0,w3,w1,w85,w2,w4],[w11,w13,w0,w3,w1,w33,w4],[w313,w0,w27,w3,w1,w2,w4],[w313,w0,w3,w1,w2,w4],[w0,w3,w1,w33,w2,w77,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_43 : LevelN true s21_T 6 s21_d_6_43 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 73 [17547021963076866192,37035518057232413,7783309991181973352,12699573047172021747,16085838481579851248,9886411854213354001,16086211416083093504,3476501694221513233]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_44 : List (List Nat) := [[w16,w0,w27,w3,w1,w33,w2],[w108,w0,w27,w3,w1,w2,w4],[w16,w0,w314,w3,w1,w2,w4],[w0,w314,w3,w1,w2,w4],[w0,w3,w1,w33,w2,w57,w4],[w108,w16,w0,w3,w1,w2,w4],[w0,w3,w1,w2,w529,w4],[w0,w3,w1,w85,w530,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_44 : LevelN true s21_T 6 s21_d_6_44 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 72 [1806663854031363849,4122891373298244313,2950578242941094035,5773964299075654623,7264551752230774887,3978671843559675120,288584196576]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_45 : List (List Nat) := [[w531,w0,w3,w1,w85,w2,w4],[w0,w3,w1,w85,w2,w532,w4],[w0,w3,w45,w1,w33,w2,w4],[w0,w47,w3,w1,w33,w2,w4],[w13,w0,w3,w1,w315,w2,w4],[w0,w3,w1,w315,w2,w4],[w0,w3,w93,w1,w2,w20,w4],[w5,w0,w3,w93,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_45 : LevelN true s21_T 6 s21_d_6_45 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 73 [6125985660718670322,3696435906454164447,13452031101749171167,12318351675110263049,4466929228951554735,1300960309960499025,16079301010901546240,29031234998580000]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_46 : List (List Nat) := [[w11,w0,w93,w1,w2,w4],[w0,w3,w533,w1,w2,w4],[w13,w0,w3,w93,w1,w2,w4],[w0,w96,w3,w1,w2,w20,w4],[w5,w0,w96,w3,w1,w2,w4],[w534,w0,w3,w1,w2,w4],[w0,w96,w1,w2,w24,w4],[w13,w0,w96,w3,w1,w2,w4],[w5,w0,w3,w1,w2,w100,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_46 : LevelN true s21_T 6 s21_d_6_46 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 123 [12408878084075413265,6181223427003602227,16092221271686743384,3978685223591083137,17570046280580960741,1432034254638829638,1004307667306947320,5827422707679899621,8155472694200890415,38618780262277654,5224479334699234376,870284362413670879,14114630864325285108,405578065972996]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_47 : List (List Nat) := [[w0,w27,w3,w1,w2,w100,w4],[w16,w0,w3,w1,w2,w100,w4],[w0,w3,w1,w2,w535,w4],[w0,w3,w1,w14,w2,w20,w4],[w0,w3,w1,w14,w83,w2,w4],[w124,w0,w3,w1,w14,w2,w4],[w0,w3,w1,w14,w2,w24,w4],[w11,w0,w3,w1,w14,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_47 : LevelN true s21_T 6 s21_d_6_47 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 108 [6705594948198089923,17878718877964427008,8319155240528332096,8538885426724871683,6209174965218381296,11670000022636846950,6272938621615023071,16088843532525837235,16076648965312558448,2584785138738050833,3508640826412219234,16099167684939365872,5926167695886841873]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_48 : List (List Nat) := [[w0,w27,w3,w1,w14,w2],[w16,w0,w3,w1,w14,w2],[w0,w3,w1,w14,w2,w135,w4],[w13,w0,w3,w1,w14,w2],[w0,w3,w1,w14,w2,w20],[w0,w192,w3,w1,w14,w2],[w0,w3,w1,w14,w83,w2],[w124,w0,w3,w1,w14,w2],[w193,w0,w3,w1,w14,w2],[w0,w3,w1,w14,w2,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_48 : LevelN true s21_T 6 s21_d_6_48 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 311 [3703743461038580721,4464867192283902134,7373476093741954658,1613398722605209189,795836288950799862,3415738284784018246,7858328782311323509,9384921850588298831,14343396850444691462,16098437785331318547,9477274609384843811,11229459569453262467,18262342119546812959,7554522282108885921,8133310648486519174,13996619348431732147,1008169853370234431,8133460940674883383,2584838256679390707,4543591199247081982,795836288947938838,16100178413452390630,5762060860394782195,17418536556978742522,4463826795137739585,3251019376987338243,15122859619278064427,1386530010106552114,3692382281956209631,17740768905757209567,13493334374493319506,3508499506592756703,3103892672196497887,5979148490628789551,13101498042680473375,2159110149991817057,7367626988009233245,16576355364227132257,7138732431779249648,15052915883240775279,15244513152087484150,17667572126257750514,18023186849369888781,3662283225781177144,18135964079707340278,54077]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_49 : List (List Nat) := [[w11,w0,w3,w1,w14,w2],[w0,w3,w1,w14,w2,w135],[w194,w0,w3,w1,w14,w2],[w11,w29,w0,w3,w1,w20,w4],[w29,w0,w61,w3,w1,w2,w4],[w29,w62,w0,w3,w1,w2,w4],[w29,w0,w3,w1,w2,w48,w4],[w29,w0,w3,w8,w1,w2,w4],[w29,w0,w8,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_49 : LevelN true s21_T 6 s21_d_6_49 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 188 [4540822452140457457,4039154023320010230,17729321172718369711,18245172162637800509,18071731039992274744,18069901452678258514,3764439877739487162,17590809119273395167,16092555477319107645,2158987699166245683,3511153640002019101,17739889553301426655,1613398512158045778,16385929695896813046,4890805776371354464,17993678504371288505,5976530288881146785,1008295392555686672,1005343121075199848,2584798206254596882,16092837360541419836,5699654027696142867,15122912479258140469,17533552653951027513,15056549239754257677,4890721986872493023,17742982763829768747,12745797360751274499,13532547083667372994,2819058]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_50 : List (List Nat) := [[w29,w7,w0,w3,w1,w2,w4],[w29,w7,w0,w1,w2,w4],[w29,w0,w3,w1,w2,w36,w4],[w29,w16,w5,w0,w3,w1,w2],[w0,w3,w1,w195,w2,w24,w4],[w0,w3,w1,w195,w2,w4],[w11,w29,w0,w3,w1,w24,w4],[w29,w0,w3,w1,w2,w67,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_50 : LevelN true s21_T 6 s21_d_6_50 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 108 [14731623975414271475,18213039712163208100,1018293782858036433,2263076185380354063,13958659799707750061,2002991472242053628,12109602189744389407,1006260113775218524,649993837326569928,377736678011536137,609408707035347257,17317430201942505088,3554429984881750301,9660358]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_51 : List (List Nat) := [[w214,w29,w0,w3,w1,w2,w4],[w11,w316,w0,w3,w1,w2,w4],[w316,w0,w3,w1,w2,w4],[w11,w29,w38,w3,w1,w2,w4],[w29,w38,w3,w1,w2,w4],[w11,w29,w30,w3,w1,w2,w4],[w215,w29,w0,w3,w1,w2,w4],[w29,w0,w3,w1,w2,w35,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_51 : LevelN true s21_T 6 s21_d_6_51 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 103 [952085342845222387,3713500020579730860,8538834321933570264,1153163954968333671,16072770092504542989,17357276485228177744,978012432949523005,15857701010297188719,17312114173218332672,10597585878386938941,10621377107061585515,528863]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_52 : List (List Nat) := [[w11,w13,w29,w0,w3,w1,w4],[w0,w27,w3,w157,w1,w2,w4],[w0,w3,w157,w1,w2,w4],[w29,w0,w3,w1,w2,w77,w4],[w29,w16,w0,w27,w3,w1,w2],[w16,w136,w0,w3,w1,w2,w4],[w136,w0,w3,w1,w2,w4],[w29,w0,w3,w1,w2,w57,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_52 : LevelN true s21_T 6 s21_d_6_52 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 93 [4463160955395399903,4464002081740115841,4448772716965222245,617900680873710047,8448173351769077120,17854612940762371029,6043647441722630717,4117016258189146438,1287827185590309751,17587083530186198644,15006308390066451517,8232006978329587765,147]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_53 : List (List Nat) := [[w13,w196,w0,w3,w1,w2,w4],[w196,w0,w3,w1,w2,w4],[w29,w0,w3,w45,w1,w2,w4],[w29,w0,w47,w3,w1,w2,w4],[w0,w59,w3,w1,w20,w4],[w26,w0,w3,w1,w31,w20,w4],[w26,w32,w0,w3,w1,w20,w4],[w26,w0,w27,w3,w1,w20,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_53 : LevelN true s21_T 6 s21_d_6_53 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 70 [6093380859424480755,15068473188978735429,16080416896181989607,5761496531655259475,16083828791191346687,1005315521181908051,4463770109994726342,15842271511152441762,8780622778680270984]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_54 : List (List Nat) := [[w26,w16,w0,w3,w1,w20,w4],[w26,w28,w0,w3,w1,w20,w4],[w0,w3,w55,w1,w2,w20,w4],[w60,w0,w3,w1,w2,w20,w4],[w11,w18,w0,w3,w1,w20,w4],[w18,w0,w61,w3,w1,w2,w4],[w62,w18,w0,w3,w1,w2,w4],[w18,w0,w3,w1,w20,w17,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_54 : LevelN true s21_T 6 s21_d_6_54 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 45 [5499004956982596575,16068915282352998619,1162455444621315585,16073668154289820287,2406012188299976193,73582762828]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_55 : List (List Nat) := [[w11,w0,w3,w1,w31,w20,w4],[w0,w3,w1,w317,w2,w20,w4],[w0,w3,w1,w317,w2,w4],[w0,w3,w1,w63,w2,w20,w4],[w0,w3,w1,w31,w2,w48,w4],[w216,w0,w3,w1,w31,w2,w4],[w0,w3,w1,w318,w2,w20,w4],[w0,w3,w1,w318,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_55 : LevelN true s21_T 6 s21_d_6_55 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 93 [4049590228229349339,10635541911247832264,9225707726927951043,2244549565407258486,7196530170999725935,16088614833528980787,9476479616890944209,17623112046781723983,988633530780695010,113758727954190]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_56 : List (List Nat) := [[w0,w3,w1,w68,w2,w20,w4],[w32,w0,w3,w1,w2,w48,w4],[w216,w32,w0,w3,w1,w2,w4],[w11,w16,w0,w3,w1,w20,w4],[w11,w28,w0,w3,w1,w20,w4],[w11,w0,w3,w1,w48,w4],[w62,w0,w61,w3,w1,w2,w4],[w0,w536,w3,w1,w2,w20,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_56 : LevelN true s21_T 6 s21_d_6_56 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 53 [16082631716676568704,5982860440279332451,16070341150770444596,1022183241044310289,9286595183579881230,1011058482164604408,474885]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_57 : List (List Nat) := [[w319,w0,w3,w1,w2,w20,w4],[w168,w0,w61,w3,w1,w2,w4],[w0,w61,w3,w1,w2,w48,w4],[w319,w0,w3,w1,w2,w4],[w28,w0,w61,w3,w1,w2,w4],[w537,w0,w3,w1,w2,w20,w4],[w0,w3,w320,w1,w2,w20,w4],[w168,w62,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_57 : LevelN true s21_T 6 s21_d_6_57 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 84 [10613912048968882176,2458390097541293023,1487944829517525188,617900247241589026,17513483303922713728,9244848126916015677,5491927983273230348,382529732509300115]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_58 : List (List Nat) := [[w62,w0,w3,w1,w2,w48,w4],[w0,w3,w320,w1,w2,w4],[w28,w62,w0,w3,w1,w2,w4],[w0,w27,w3,w1,w2,w538,w4],[w217,w0,w27,w3,w1,w2,w4],[w217,w0,w3,w1,w2,w20,w4],[w217,w0,w3,w1,w2,w4],[w16,w0,w27,w3,w1,w2,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_58 : LevelN true s21_T 6 s21_d_6_58 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 78 [17681348125679295984,362385795981633085,9225785711135707239,17677743708297229909,17326461911555049277,9886411635168908403,18315956194746259456,8863603]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_59 : List (List Nat) := [[w0,w27,w3,w1,w20,w17,w4],[w16,w0,w3,w1,w57,w20,w4],[w16,w0,w3,w1,w2,w539,w4],[w16,w0,w218,w3,w1,w2,w4],[w0,w218,w3,w1,w2,w20,w4],[w0,w218,w3,w1,w2,w4],[w16,w0,w3,w1,w20,w17,w4],[w0,w58,w3,w1,w20,w4],[w0,w3,w1,w48,w17,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_59 : LevelN true s21_T 6 s21_d_6_59 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 86 [9277428771608939739,4109377275403796816,5479768347639810195,18315877644656046299,16147953322404405098,69821122566757872,9286173946028285915,15123040201649028543,11321472560736893065,16113122522353761615,491138465049934289,30]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_60 : List (List Nat) := [[w0,w3,w265,w1,w2,w20,w4],[w0,w266,w3,w1,w2,w20,w4],[w0,w3,w1,w540,w2,w20,w4],[w168,w0,w3,w1,w2,w48,w4],[w0,w3,w75,w1,w2,w20,w4],[w0,w78,w3,w1,w2,w20,w4],[w0,w3,w321,w1,w2,w20,w4],[w0,w3,w321,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_60 : LevelN true s21_T 6 s21_d_6_60 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 87 [15821150715786126303,15784382079585749376,15345208548686592384,16130570261023519939,4463208817647024227,17614667759972843575,5203977208556549346,619097455980311877,8727398356954347904,17735702174982377695,10509]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_61 : List (List Nat) := [[w0,w3,w1,w2,w20,w198,w4],[w199,w0,w3,w1,w2,w20,w4],[w0,w3,w1,w2,w48,w198,w4],[w199,w0,w3,w1,w2,w48,w4],[w0,w3,w1,w2,w48,w541,w4],[w0,w542,w1,w2,w4],[w0,w543,w1,w2,w4],[w0,w59,w3,w69,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_61 : LevelN true s21_T 6 s21_d_6_61 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 77 [8073837969940308959,6261760450287923488,5819284090263567695,16509670531522967140,8355899152120284417,2171263190269191999,13890823094141845988,8577120]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_62 : List (List Nat) := [[w0,w3,w69,w1,w169,w2,w4],[w0,w3,w69,w1,w2,w50,w4],[w26,w0,w3,w322,w1,w2,w4],[w26,w544,w0,w3,w1,w2,w4],[w5,w0,w3,w69,w1,w2,w4],[w0,w3,w322,w1,w2,w4],[w28,w0,w3,w69,w1,w2,w4],[w0,w59,w3,w1,w169,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_62 : LevelN true s21_T 6 s21_d_6_62 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 67 [10607401217906078687,17319829714725453301,8349486239786682167,14958492826199860520,3716965511344558623,11129484523783848073,8349468165760421683,11]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_63 : List (List Nat) := [[w0,w59,w3,w1,w2,w50,w4],[w26,w0,w545,w3,w1,w2,w4],[w26,w323,w0,w3,w1,w2,w4],[w5,w0,w59,w3,w1,w2,w4],[w323,w0,w3,w1,w2,w4],[w28,w0,w59,w3,w1,w2,w4],[w0,w3,w1,w169,w2,w50,w4],[w26,w0,w267,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_63 : LevelN true s21_T 6 s21_d_6_63 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 70 [9172833944369198532,6338101239000035571,17642638184165728038,2456275064746665789,17602319732853208833,1095570376256407127,10399075819192383381,3678827487]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_64 : List (List Nat) := [[w26,w268,w0,w3,w1,w2,w4],[w26,w0,w3,w1,w546,w2,w4],[w219,w0,w3,w1,w31,w2,w4],[w219,w32,w0,w3,w1,w2,w4],[w26,w0,w3,w1,w2,w201,w4],[w200,w26,w0,w3,w1,w2,w4],[w26,w16,w0,w3,w1,w2,w50],[w0,w3,w1,w31,w2,w50,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_64 : LevelN true s21_T 6 s21_d_6_64 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 49 [5832362994185556208,593898115097026455,8126532175896526323,4463087053541770688,2899741368206230647,23651]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_65 : List (List Nat) := [[w32,w0,w3,w1,w2,w50,w4],[w0,w3,w1,w2,w50,w201,w4],[w200,w0,w3,w1,w2,w50,w4],[w16,w0,w3,w1,w2,w50],[w0,w3,w1,w2,w50,w547,w4],[w26,w0,w3,w8,w1,w2,w4],[w26,w0,w8,w1,w2,w4],[w26,w7,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_65 : LevelN true s21_T 6 s21_d_6_65 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 90 [6202853463458070003,4637671171960341958,16158916903526863206,1508871035525822272,1004391602291300943,9502407905701988543,13162440762262799028,15050754543639531043,17376138574212056072,153214833]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_66 : List (List Nat) := [[w26,w7,w0,w1,w2,w4],[w26,w0,w3,w9,w2,w4],[w26,w16,w5,w0,w3,w1,w2],[w26,w0,w3,w1,w197,w2,w4],[w0,w3,w1,w197,w2,w4],[w26,w0,w3,w1,w63,w2,w4],[w26,w324,w0,w3,w1,w2,w4],[w324,w0,w3,w1,w2,w4],[w26,w0,w3,w1,w68,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_66 : LevelN true s21_T 6 s21_d_6_66 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 107 [1956830836236500468,8210742332419198156,1084848607044641247,4466778732047970090,7762998640036219879,10329302575111612943,6043611041969861396,16084950837193416190,7455287007238813841,3711932698436582896,8604127677367517336,17728564927063391478,1552]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_67 : List (List Nat) := [[w26,w0,w3,w160,w1,w2,w4],[w0,w27,w3,w160,w1,w2,w4],[w0,w3,w160,w1,w2,w4],[w548,w0,w27,w3,w1,w2,w4],[w26,w16,w0,w27,w3,w1,w2],[w26,w158,w0,w3,w1,w2,w4],[w16,w158,w0,w3,w1,w2,w4],[w158,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_67 : LevelN true s21_T 6 s21_d_6_67 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 56 [17325473671472733956,6341219130049552183,16093694099142997367,4109376889322671955,18398294400728828051,39197]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_68 : List (List Nat) := [[w549,w16,w0,w3,w1,w2,w4],[w26,w325,w0,w3,w1,w2,w4],[w325,w0,w3,w1,w2,w4],[w26,w0,w3,w75,w1,w2,w4],[w26,w0,w78,w3,w1,w2,w4],[w60,w0,w3,w55,w1,w2,w4],[w0,w3,w55,w1,w141,w2,w4],[w0,w3,w55,w1,w2,w53,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_68 : LevelN true s21_T 6 s21_d_6_68 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 67 [8738483574542726527,18055458222776518807,4463155571474721037,4903157613220794280,16112455880244183775,3527216765614292099,9502343382240721203,549797695439]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_69 : List (List Nat) := [[w5,w0,w3,w55,w1,w2],[w18,w0,w3,w550,w55,w2,w4],[w137,w18,w0,w3,w55,w2,w4],[w137,w18,w0,w3,w2,w4],[w18,w0,w3,w1,w2,w551,w4],[w552,w18,w0,w3,w1,w2,w4],[w0,w3,w55,w1,w2,w17,w4],[w18,w0,w3,w1,w2,w553,w4],[w554,w18,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_69 : LevelN true s21_T 6 s21_d_6_69 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 88 [17830016865093415403,8133936406413119261,818259900698072972,12546454314783793631,6570524198098565967,8282735110361220063,3419067573464938451,16119223659630277367,3437073983541018499,8284141866860880626,387036696053021487,1818877674020340008,17617800871039403315,29269]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_70 : List (List Nat) := [[w60,w0,w3,w1,w141,w2,w4],[w60,w0,w3,w1,w2,w53,w4],[w60,w0,w3,w1,w2,w17,w4],[w0,w3,w1,w141,w2,w53,w4],[w18,w0,w269,w3,w1,w2,w4],[w271,w18,w0,w3,w1,w2,w4],[w555,w18,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_70 : LevelN true s21_T 6 s21_d_6_70 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 57 [10655308975950729009,16090800575940116498,4463969465445249939,1770812890068225865,2535795799799436047,1081589447877922577,977807799319656595]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_71 : List (List Nat) := [[w11,w18,w0,w3,w1,w53,w4],[w18,w0,w270,w3,w1,w2,w4],[w272,w18,w0,w3,w1,w2,w4],[w18,w0,w3,w1,w53,w17,w4],[w0,w3,w1,w31,w2,w53,w4],[w32,w0,w3,w1,w2,w53,w4],[w5,w18,w0,w3,w1,w31,w2],[w32,w5,w18,w0,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_71 : LevelN true s21_T 6 s21_d_6_71 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 51 [16734804548704013840,17683121763507966244,1159884840354396477,3473845273838211551,17407422546565935356,52092767460882749]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_72 : List (List Nat) := [[w5,w18,w0,w3,w1,w2,w24],[w11,w5,w18,w0,w3,w1,w2],[w5,w18,w0,w3,w1,w2,w17],[w202,w18,w0,w3,w1,w2,w4],[w202,w0,w3,w1,w2,w4],[w98,w18,w0,w3,w1,w2,w4],[w18,w0,w203,w3,w1,w2,w4],[w0,w203,w3,w1,w2,w4],[w18,w116,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_72 : LevelN true s21_T 6 s21_d_6_72 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 92 [16073551034350910968,11031342400942324371,12966557290844468113,16070976384270203711,17857739225424792467,3959635431648299325,10455538909233405821,8250603945732576111,3252126430757351207,130988200047428]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_73 : List (List Nat) := [[w18,w0,w3,w1,w2,w113,w4],[w556,w0,w3,w1,w2,w24,w4],[w161,w18,w0,w3,w1,w2,w4],[w161,w0,w3,w1,w2,w24,w4],[w161,w0,w3,w1,w2,w4],[w11,w18,w0,w3,w1,w24,w4],[w11,w0,w125,w3,w1,w2,w4],[w18,w0,w125,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_73 : LevelN true s21_T 6 s21_d_6_73 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 48 [1173183939985019789,3715900799931225055,18104386881015251081,15653932301952207133,17809928787535249617,32048]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_74 : List (List Nat) := [[w0,w125,w3,w1,w2,w4],[w11,w557,w0,w3,w1,w2,w4],[w11,w18,w38,w3,w1,w2,w4],[w18,w38,w3,w1,w2,w4],[w11,w30,w18,w3,w1,w2,w4],[w204,w18,w0,w3,w1,w2,w4],[w204,w0,w3,w1,w2,w4],[w18,w0,w58,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_74 : LevelN true s21_T 6 s21_d_6_74 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 99 [9302353521722459911,10610361834061861855,576712949149892616,8004853955225841680,3593915873776246785,10655373270979719647,10345295647225623418,2842485603311869710,10655256262815027423,16073594674405248506,8205280422170726563,617787511664940]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_75 : List (List Nat) := [[w107,w18,w0,w3,w1,w2,w4],[w7,w0,w3,w8,w1,w2,w4],[w7,w0,w8,w1,w2,w4],[w0,w3,w8,w1,w9,w2,w4],[w0,w3,w8,w9,w2,w4],[w21,w0,w3,w8,w2,w4],[w0,w3,w8,w1,w2,w36,w4],[w5,w0,w8,w1,w31,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_75 : LevelN true s21_T 6 s21_d_6_75 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 165 [6589376754733432305,4801927170815042722,12879111596447802082,17679552949241134579,2172038912450910781,1110768366564196794,11808308746842493432,6561263517925260793,17490797615040314870,795785883038370365,2500269254673234227,18031845335825112958,17488567086106063839,3678139344443816765,4465899164465880843,12961213758657781595,13381284571651678456,16104345475664810722,4466642703945169587,18353258575103719131,17348956459730358052,1006032191850748989,12633656743912595313,13567094698026220380,2922829363434027]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_76 : List (List Nat) := [[w32,w5,w0,w8,w1,w2,w4],[w5,w0,w8,w1,w2,w24,w4],[w11,w5,w0,w8,w1,w2,w4],[w16,w5,w0,w8,w1,w2],[w5,w0,w3,w37,w8,w1,w4],[w5,w0,w3,w1,w2,w112,w4],[w19,w5,w0,w3,w8,w1,w4],[w19,w5,w0,w3,w1,w2,w4],[w19,w5,w0,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_76 : LevelN true s21_T 6 s21_d_6_76 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 143 [14153226200090919602,13492205813519004347,3219857277624119890,16081015014424329714,16575206386645056691,6587185940797039858,4464572417947187814,18353258420719918954,17679896609638227032,5439498693490499546,17484063963220356252,12818566980392938301,7431264859108783285,2035054958563966453,12721611149409976379,16090019156497134275,3174567914123868867,16081277479128572895,14114048327028702627,3191693462297394683,1333449358777931]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_77 : List (List Nat) := [[w0,w8,w1,w9,w2,w4],[w0,w8,w9,w2,w4],[w21,w0,w8,w2,w4],[w0,w8,w1,w2,w36,w4],[w5,w0,w8,w1,w558,w2,w4],[w326,w5,w0,w8,w1,w2,w4],[w5,w0,w37,w8,w1,w4],[w5,w0,w8,w1,w2,w112,w4],[w19,w5,w0,w8,w1,w2,w4],[w19,w5,w0,w8,w1,w4],[w212,w5,w0,w8,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_77 : LevelN true s21_T 6 s21_d_6_77 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 233 [13570105146867889634,14029327208021769717,6981336158663590587,3126258727554890811,13532121521591297566,4412950201688210930,7409511403519005663,16121898471153463359,3099595656942831827,3106962591289665067,12483408492854687358,18290208584282919903,17509766033582320957,16085518831090347878,3151441516330987747,3151618597590540988,12873009836315689951,13604365518788242370,17662869504949758763,4464632217840085565,4464632217801580508,4268176977859698478,13020945465746627740,4485010982132368307,18218150371769823132,16078636767683243069,17641690018897897411,12948623963578948925,14102428356410471107,16419925900800179698,11808308746659345591,14254983451302347466,12884468541071160002,11402539975966900452,3128429780315104843,6583131972421722342]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_78 : List (List Nat) := [[w5,w0,w8,w1,w2,w17,w4],[w32,w0,w8,w1,w2,w4],[w11,w0,w8,w1,w2,w4],[w19,w0,w3,w1,w4],[w0,w3,w8,w1,w2,w17,w4],[w326,w0,w8,w1,w2,w4],[w0,w37,w8,w1,w4],[w19,w0,w8,w1,w2,w4],[w19,w0,w8,w1,w4],[w0,w8,w1,w2,w17,w4],[w7,w0,w3,w1,w9,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_78 : LevelN true s21_T 6 s21_d_6_78 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 242 [17490893876002274331,18036673226279202365,4304524517150090726,3122566129292896934,2160125981492249055,12278310925626422551,17366407402728174278,16419876095628677149,16509715939092984524,14257901583042995381,13570259250617815899,16419907699119640354,5961572621553482703,2184777703207414574,6412074596017697759,2205706342033071772,13424987106043348453,7684923460492733267,4268097110930304059,12894895483368222949,16081277019567023283,17572868990734914803,5901044769328414198,3230274945711071006,18141257844864130635,12879101672815541044,13095441819953479155,2314272637149491426,11970600734801472299,17080802708307358314,14718252644832633567,476900816272884]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_79 : List (List Nat) := [[w7,w0,w3,w9,w2,w4],[w7,w21,w0,w3,w2,w4],[w7,w0,w3,w1,w2,w36,w4],[w5,w0,w3,w1,w2,w87,w4],[w91,w5,w0,w3,w1,w2,w4],[w5,w10,w7,w0,w3,w1,w2],[w5,w7,w0,w1,w31,w2,w4],[w32,w5,w7,w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_79 : LevelN true s21_T 6 s21_d_6_79 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 149 [17344260126205997794,7642572550000861088,718024240107601183,17572804827853550050,17367251255448882383,17744268237993877581,13115853639776149201,2513816931377290129,17871654894750027534,1006291594172560932,16302498403315932978,351040952295370225,15009930230958673402,3428116723211116022,16068988263047646719,5597772780753778896,17299697887298389215,505775139362978365,1663874395589870879,2269899965308292271,17239205816091040517,3314017842784437471,3053918612142998910,7647479339235218655,28425413]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_80 : List (List Nat) := [[w5,w7,w0,w1,w2,w24,w4],[w11,w5,w7,w0,w1,w2,w4],[w16,w5,w7,w0,w3,w1,w2],[w16,w5,w7,w0,w1,w2],[w7,w0,w1,w9,w2,w4],[w7,w0,w9,w2,w4],[w7,w21,w0,w2,w4],[w7,w0,w1,w2,w36,w4],[w5,w7,w0,w1,w327,w2,w4],[w559,w5,w7,w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_80 : LevelN true s21_T 6 s21_d_6_80 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 190 [3291897152554421749,5616237513071863071,18159884996024035905,351099672581123153,5063662055888801269,1975585888697972294,13453942371174213046,4736886040405663525,9089694374449755340,2004653908405505051,9292637832566863374,5633425763029071387,9317374873125571611,7716037945483400415,16113364984936852767,5617902853239393556,2292884584762515441,16095352639467690861,5616592225787834404,17794559070300206642,1953264684398428749,10012187173328412198,5905585754271458527,13958311531947565535,2963895711814173116,14709245441366167138,2399840332594962866,116430519402]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_81 : List (List Nat) := [[w5,w7,w0,w1,w2,w87,w4],[w91,w5,w7,w0,w1,w2,w4],[w5,w10,w7,w0,w1,w2],[w5,w7,w0,w1,w2,w17,w4],[w7,w0,w1,w31,w2,w4],[w7,w0,w1,w2,w24,w4],[w7,w0,w3,w1,w2,w17,w4],[w7,w0,w1,w327,w2,w4],[w7,w0,w1,w2,w87,w4],[w7,w0,w1,w2,w17,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_81 : LevelN true s21_T 6 s21_d_6_81 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 204 [17376259077473280991,17662886493835711053,18207888647195341133,16585721628141265229,5617794547608862192,16105520938200915793,7576426102942295076,9092198863911718506,3225198510544243755,5280767750698575071,14718938695800737647,7498407952618360603,17602180464595191466,5530909357496201841,3783185530183133796,13603372125850324467,12890707113134050369,14142090248297126721,9294907224566591932,4936214026266110630,5908481776986040095,18260590453539458075,2301988060189483743,3665926812337491013,14011249430108094901,1981849608871877420,30019957334678525]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_82 : List (List Nat) := [[w0,w3,w1,w9,w2,w36,w4],[w5,w0,w105,w3,w1,w2,w4],[w138,w5,w0,w3,w1,w2,w4],[w16,w5,w0,w3,w1,w9,w2],[w74,w5,w0,w3,w1,w2,w4],[w0,w3,w9,w2,w36,w4],[w5,w0,w105,w3,w9,w2,w4],[w138,w5,w0,w3,w9,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_82 : LevelN true s21_T 6 s21_d_6_82 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 97 [10595566634161713931,3803920975472522488,2957509735816965999,7988945092287092578,17476511985086952971,256950602131569725,2543957516846234127,17524878199915656159,5616845464070840224,2791030064536833875,18443331096166838795,803387717536756470,21954652493537803,3695]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_83 : List (List Nat) := [[w5,w0,w3,w9,w2,w24,w4],[w11,w5,w0,w3,w9,w2,w4],[w16,w5,w0,w3,w9,w2],[w74,w5,w0,w3,w9,w2,w4],[w5,w0,w3,w14,w9,w2],[w0,w3,w9,w2,w24,w4],[w11,w0,w3,w9,w2,w4],[w21,w0,w3,w2,w36,w4],[w5,w21,w0,w3,w2,w24,w4],[w11,w5,w21,w0,w3,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_83 : LevelN true s21_T 6 s21_d_6_83 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 178 [4463785350563738591,16105802396118938203,4464962321926729203,7362436447036825387,5617883662808670367,5720984257710241443,12870775352970043246,16132261071319670960,12920257849456456592,7625684451920866230,796696319528816118,4594601765202949643,5616188895414595062,17564238917225281235,18018670314777457485,11599920101771358112,9303860201481491245,3809995766932139695,4962917243775028783,18069350778625040625,16985345645832429546,1093306318990888432,12442335955148316922,8428506354265488303,16086338141808465743,5618245895184053316,6980302405370258004,351205170770730854,16079615244941647659,17889668959096928068,5619564207576839893,46288832]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_84 : List (List Nat) := [[w16,w5,w21,w0,w3,w2],[w5,w0,w162,w3,w1,w2,w4],[w164,w5,w0,w3,w1,w2,w4],[w16,w5,w0,w3,w1,w2,w36],[w0,w3,w1,w31,w2,w36,w4],[w32,w0,w3,w1,w2,w36,w4],[w5,w205,w0,w3,w1,w2,w4],[w205,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_84 : LevelN true s21_T 6 s21_d_6_84 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 106 [16275743386787834982,9286262243927842664,14866352674627849836,16105645284058344957,16088069471538725827,1004978964807157633,17524878273198499981,3891477285452076109,6675546253802360313,1967015254165418755,2457618990619564860,617903791835091385,4331085545831100800,479136857579291]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_85 : List (List Nat) := [[w98,w5,w0,w3,w1,w2,w4],[w5,w0,w3,w1,w63,w2],[w5,w103,w0,w3,w1,w2,w4],[w103,w0,w3,w1,w2,w4],[w5,w88,w3,w1,w2,w4],[w5,w0,w3,w1,w2,w113,w4],[w5,w0,w3,w1,w68,w2],[w32,w16,w5,w0,w3,w1,w2],[w560,w0,w3,w1,w2,w24,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_85 : LevelN true s21_T 6 s21_d_6_85 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 157 [15254340603069353456,7373919334367781104,6587153129834485299,809688119159906651,5616749146639943542,4962750331989212177,12745797807771922813,16451079422321346962,12787716059319627912,17518422982010254274,4909290786759066043,1665788780439724860,1148682152304647671,5615991540829535743,7234553967804649237,3312541420503635507,15872670744310800846,10172866689167807711,11388]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_86 : List (List Nat) := [[w5,w126,w0,w3,w1,w2,w4],[w126,w0,w3,w1,w2,w24,w4],[w126,w0,w3,w1,w2,w4],[w11,w5,w0,w3,w1,w24,w4],[w11,w101,w0,w3,w1,w2,w4],[w5,w101,w0,w3,w1,w2,w4],[w101,w0,w3,w1,w2,w4],[w11,w561,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_86 : LevelN true s21_T 6 s21_d_6_86 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 101 [16101298807969168880,2235879439139612228,38618776250319397,14415882725039896344,3231629595128460727,3552763618447932192,1669774932557968607,12745815318350361778,631593599214238083,16451383611113304448,2161821776]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_87 : List (List Nat) := [[w11,w5,w38,w3,w1,w2,w4],[w11,w5,w30,w3,w1,w2,w4],[w5,w30,w3,w1,w2,w4],[w11,w5,w0,w3,w1,w2,w35],[w5,w0,w3,w1,w2,w35],[w11,w16,w5,w0,w3,w1,w2],[w16,w5,w66,w3,w1,w2],[w16,w5,w49,w0,w3,w1,w2],[w16,w5,w49,w3,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_87 : LevelN true s21_T 6 s21_d_6_87 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 116 [5617117198785310976,17597056830714994931,16103814486116271181,18429256973937820692,37240457790428237,6115682647027880465,5615991487854022132,10218811463884581,5619878667420583606,10965685710165665332,8001602919828677343,13899897648704257478,8207379213774626157,18045297062482657559,8583418825417315661]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_88 : List (List Nat) := [[w16,w5,w0,w3,w1,w127,w2],[w16,w5,w0,w3,w1,w2,w57],[w16,w5,w0,w3,w1,w2,w17],[w5,w163,w0,w3,w1,w2,w4],[w163,w0,w3,w1,w2,w4],[w5,w0,w58,w3,w1,w2,w4],[w107,w5,w0,w3,w1,w2,w4],[w5,w0,w3,w1,w2,w76]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_88 : LevelN true s21_T 6 s21_d_6_88 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 108 [14565449384907300845,18078538753640456382,5702964025843556941,4861424214226307875,10963160733118755925,8581649707090644472,4333856263088180721,1004953597957345503,2834135397817245689,2157541839523954164,8228604208248594631,8513357240436526582,17751889068764057077,1022599016411957773,7329069769798184177,119]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_89 : List (List Nat) := [[w562,w0,w3,w1,w2,w4],[w11,w114,w0,w3,w1,w2,w4],[w114,w0,w27,w3,w1,w2,w4],[w13,w114,w0,w3,w1,w2,w4],[w0,w563,w3,w1,w2,w4],[w11,w115,w0,w3,w1,w2,w4],[w115,w0,w27,w3,w1,w2,w4],[w13,w115,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_89 : LevelN true s21_T 6 s21_d_6_89 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 99 [7149062151836153715,14898155348593477785,17356150326090210803,246599931908890893,1897386886764224280,11176901692261486064,4113283044162549559,2312050783723456659,17443046148109848050,5616587923231139149,6]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_90 : List (List Nat) := [[w0,w38,w3,w1,w31,w2,w4],[w30,w0,w3,w1,w31,w2,w4],[w0,w3,w1,w31,w2,w35,w4],[w11,w0,w3,w1,w63,w2,w4],[w11,w13,w0,w3,w1,w31,w4],[w0,w3,w70,w1,w31,w2,w4],[w79,w0,w3,w1,w31,w2,w4],[w0,w3,w1,w31,w2,w77,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_90 : LevelN true s21_T 6 s21_d_6_90 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 58 [2538359890899457247,6115630003459928467,13649112059231037757,5617943625978666755,12782587082819876118,4770351103779098102,2298328882963411761,550638771968]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_91 : List (List Nat) := [[w98,w0,w27,w3,w1,w2,w4],[w0,w3,w1,w2,w564,w4],[w0,w3,w1,w63,w565,w2,w4],[w566,w0,w3,w1,w63,w2,w4],[w0,w3,w1,w63,w2,w567,w4],[w13,w0,w3,w1,w63,w2],[w0,w51,w3,w1,w31,w2,w4],[w80,w0,w3,w1,w31,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_91 : LevelN true s21_T 6 s21_d_6_91 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 86 [2387295863541730800,3978711716085127256,16078916156364317152,6489113667968253072,9476562306019511795,2159958298359107062,11664158168029912890,7387769120165329331,17452352689404202488,3537562547375812535,6931830164979]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_92 : List (List Nat) := [[w13,w0,w3,w1,w328,w2,w4],[w0,w3,w1,w328,w2,w4],[w0,w568,w3,w1,w2,w4],[w0,w116,w3,w1,w2,w24,w4],[w16,w0,w116,w3,w1,w2,w4],[w13,w0,w116,w3,w1,w2,w4],[w0,w3,w1,w206,w4],[w569,w0,w3,w1,w2,w4],[w88,w0,w3,w1,w2,w24,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_92 : LevelN true s21_T 6 s21_d_6_92 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 127 [11027347439320795571,13766366761568695187,4765779791926818688,5616595668051399697,5616586934632534614,145764468636393830,2163382621084017887,5619981190932054497,16267530265197162374,10691794435432455681,2157753636503511862,5827376546025793267,174382866]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_93 : List (List Nat) := [[w16,w88,w0,w3,w1,w2,w4],[w13,w88,w0,w3,w1,w2,w4],[w16,w0,w3,w1,w2,w113,w4],[w0,w3,w1,w2,w570,w4],[w0,w3,w1,w68,w571,w2,w4],[w572,w0,w3,w1,w68,w2,w4],[w0,w3,w1,w68,w2,w24,w4],[w0,w3,w1,w68,w2,w573,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_93 : LevelN true s21_T 6 s21_d_6_93 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 72 [17589763678871555569,16068936788946556493,590798628071738468,11664077987519270384,1004409652454392839,7089193816212191642,7006616816148024817,9250692051645695758]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_94 : List (List Nat) := [[w32,w64,w0,w3,w1,w2,w4],[w32,w65,w0,w3,w1,w2,w4],[w32,w0,w3,w1,w2,w67,w4],[w32,w0,w66,w3,w1,w2,w4],[w32,w49,w0,w3,w1,w2,w4],[w32,w0,w3,w1,w2,w57,w4],[w13,w329,w0,w3,w1,w2,w4],[w329,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_94 : LevelN true s21_T 6 s21_d_6_94 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 79 [17516017235002527219,17551555026498037005,4279790902297733645,3472520725310529330,602642955909877233,10457947137084362227,16102772329002801408,17993727173210894913,4746528376293919261,2]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_95 : List (List Nat) := [[w32,w0,w51,w3,w1,w2,w4],[w32,w80,w0,w3,w1,w2,w4],[w65,w64,w0,w3,w1,w2,w4],[w330,w0,w3,w1,w2,w24,w4],[w170,w64,w0,w3,w1,w2,w4],[w64,w0,w3,w1,w2,w67,w4],[w330,w0,w3,w1,w2,w4],[w64,w0,w27,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_95 : LevelN true s21_T 6 s21_d_6_95 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 76 [17526056672778122019,8937151911691544141,15212988977696815046,74113639915158552,617900393771704439,7477778309407510912,78617233734496636]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_96 : List (List Nat) := [[w28,w64,w0,w3,w1,w2,w4],[w0,w208,w3,w1,w2,w24,w4],[w170,w65,w0,w3,w1,w2,w4],[w11,w65,w0,w3,w1,w4],[w65,w0,w3,w1,w2,w67,w4],[w0,w208,w3,w1,w2,w4],[w65,w0,w27,w3,w1,w2,w4],[w28,w65,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_96 : LevelN true s21_T 6 s21_d_6_96 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 84 [17659587065297718771,7310713595198785357,15233229968856921215,5616772137450604680,5616665765920003415,1536047104165087095,18046450521120215865,1310580417991432013,2564604221153210983,10964466]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_97 : List (List Nat) := [[w11,w28,w0,w3,w1,w24,w4],[w11,w0,w3,w1,w67,w4],[w0,w3,w70,w1,w2,w24,w4],[w79,w0,w3,w1,w2,w24,w4],[w0,w278,w3,w1,w2,w24,w4],[w279,w0,w3,w1,w2,w24,w4],[w0,w3,w1,w574,w2,w24,w4],[w170,w0,w3,w1,w2,w67,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_97 : LevelN true s21_T 6 s21_d_6_97 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 59 [6377874152342488153,4756073825648373765,16106928290603593729,14990654190790913892,2159068135099260696,2484242528916276]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_98 : List (List Nat) := [[w0,w139,w3,w1,w2,w24,w4],[w165,w0,w3,w1,w2,w24,w4],[w0,w78,w1,w2,w24,w4],[w0,w3,w331,w1,w2,w24,w4],[w0,w3,w331,w1,w2,w4],[w0,w3,w1,w2,w24,w207,w4],[w209,w0,w3,w1,w2,w24,w4],[w0,w3,w1,w2,w67,w207,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_98 : LevelN true s21_T 6 s21_d_6_98 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 69 [81077389880423647,3521717386837708272,17620540447647915824,1302530292005960221,8617638477390428210,526355598860230137,1711375851452875458,308770015]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_99 : List (List Nat) := [[w209,w0,w3,w1,w2,w67,w4],[w0,w3,w1,w2,w67,w575,w4],[w30,w0,w38,w3,w1,w2,w4],[w0,w38,w3,w1,w171,w2,w4],[w0,w38,w3,w1,w2,w35,w4],[w11,w576,w0,w38,w3,w2,w4],[w11,w140,w0,w38,w3,w2,w4],[w11,w140,w0,w3,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_99 : LevelN true s21_T 6 s21_d_6_99 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 74 [16094441065382372882,950488419323026804,16138453493228632371,2789716657055265364,17298144689687230134,10333524677529378333,17838609624940732199,5616595181237879552,10304508140991811543,12396243699990285815,10304499896667868942,32464830711]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_100 : List (List Nat) := [[w11,w0,w332,w3,w1,w2,w4],[w0,w332,w3,w1,w2,w4],[w16,w0,w38,w3,w1,w2,w4],[w28,w0,w38,w3,w1,w2,w4],[w30,w0,w3,w1,w171,w2,w4],[w30,w0,w3,w1,w2,w35,w4],[w11,w333,w0,w3,w1,w2,w4],[w333,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_100 : LevelN true s21_T 6 s21_d_6_100 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 98 [506514655977887216,16321054478004458530,12527914592143691248,4123131165519474541,17395168885383336147,5617795402235398221,5703603251565162840,6981252355484829028,7228029015389975444,17654]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_101 : List (List Nat) := [[w16,w30,w0,w3,w1,w2,w4],[w28,w30,w0,w3,w1,w2,w4],[w0,w3,w1,w171,w2,w35,w4],[w11,w280,w0,w3,w1,w2,w4],[w11,w281,w0,w3,w1,w2,w4],[w11,w0,w3,w1,w577,w2,w4],[w11,w0,w3,w1,w2,w211,w4],[w210,w11,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_101 : LevelN true s21_T 6 s21_d_6_101 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 75 [6059176442303880689,1240606316554411879,3587456338206114271,1126145559158946061,238956755998539984,12744984970101001480,16079614415102595120,5798015120487941508,135104759812]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_102 : List (List Nat) := [[w11,w28,w0,w3,w1,w2,w35],[w0,w3,w1,w2,w35,w211,w4],[w210,w0,w3,w1,w2,w35,w4],[w0,w3,w1,w2,w35,w578,w4],[w28,w0,w3,w1,w2,w35],[w11,w0,w66,w3,w1,w2,w4],[w11,w49,w0,w3,w1,w2,w4],[w11,w334,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_102 : LevelN true s21_T 6 s21_d_6_102 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 71 [7088744828497579776,17970222748025358001,5720809880056361156,15933168475364691980,5616667588281672159,1724888484670349416,1005226328456486672,1803922459]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_103 : List (List Nat) := [[w334,w0,w3,w1,w2,w4],[w11,w0,w139,w3,w1,w2,w4],[w11,w165,w0,w3,w1,w2,w4],[w11,w0,w75,w1,w2,w4],[w11,w0,w51,w3,w1,w4],[w79,w0,w3,w70,w1,w2,w4],[w0,w3,w70,w1,w172,w2,w4],[w0,w3,w70,w1,w2,w77,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_103 : LevelN true s21_T 6 s21_d_6_103 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 97 [17839234073016930849,17976003565746344989,1949490886382197517,5616024280982962655,13280535413119291304,5618363131499699984,12408174396737445768,13411148373212681523,16080962268860221525,9520030034142558017,152541990669388671,4310728030486300757,17294371054914450365,524535]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_104 : List (List Nat) := [[w16,w0,w3,w70,w1,w2],[w579,w0,w27,w3,w1,w2,w4],[w0,w3,w70,w1,w2,w17,w4],[w0,w27,w3,w1,w2,w580,w4],[w79,w0,w3,w1,w172,w2,w4],[w79,w0,w3,w1,w2,w77,w4],[w79,w0,w3,w1,w2,w17,w4],[w282,w0,w27,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_104 : LevelN true s21_T 6 s21_d_6_104 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 60 [8206815601053786076,17554364901844287239,37596558903208013,9574401926833715007,16074193552313163535,1266882805737164948,31357007112637]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_105 : List (List Nat) := [[w284,w0,w27,w3,w1,w2,w4],[w0,w3,w1,w172,w2,w77,w4],[w581,w0,w27,w3,w1,w2,w4],[w283,w0,w27,w3,w1,w2,w4],[w285,w0,w27,w3,w1,w2,w4],[w16,w0,w27,w3,w1,w2,w17],[w166,w0,w27,w3,w1,w2,w4],[w167,w0,w27,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_105 : LevelN true s21_T 6 s21_d_6_105 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 54 [17563467135475358674,16071266590229516289,15586382520831123105,2773042892376235809,4990315276845225183,4771930986014176189,12767]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_106 : List (List Nat) := [[w335,w0,w27,w3,w1,w2,w4],[w335,w0,w3,w1,w2,w4],[w49,w0,w66,w3,w1,w2,w4],[w0,w66,w3,w1,w127,w2,w4],[w0,w66,w3,w1,w2,w57,w4],[w582,w16,w0,w3,w1,w2,w4],[w0,w66,w3,w1,w2,w17,w4],[w49,w0,w3,w1,w127,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_106 : LevelN true s21_T 6 s21_d_6_106 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 74 [11063524142596825619,12744972863047825240,2145363192825781748,16110284972851762399,576724763680777620,5618682397193667967,12480094113488933481,5618404221160969017,85]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_107 : List (List Nat) := [[w49,w0,w3,w1,w2,w57,w4],[w16,w0,w3,w1,w2,w583,w4],[w16,w10,w49,w0,w3,w1,w2],[w49,w0,w3,w1,w2,w17,w4],[w0,w3,w1,w127,w2,w57,w4],[w16,w286,w0,w3,w1,w2,w4],[w16,w288,w0,w3,w1,w2,w4],[w584,w16,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_107 : LevelN true s21_T 6 s21_d_6_107 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 69 [17411529624608867792,13889110094650579277,5616887588559758877,419870201663843497,1483055998374024109,10497088594124267333,16097986769274359282,116466400928]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_108 : List (List Nat) := [[w16,w287,w0,w3,w1,w2,w4],[w16,w289,w0,w3,w1,w2,w4],[w16,w0,w159,w3,w1,w2,w4],[w0,w159,w3,w1,w2,w4],[w16,w166,w0,w3,w1,w2,w4],[w16,w167,w0,w3,w1,w2,w4],[w585,w0,w3,w1,w2,w4],[w0,w586,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_108 : LevelN true s21_T 6 s21_d_6_108 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 119 [4978048650823343601,15678401565968770677,2530449967602940630,1674766038402539809,8590146658576282079,10858423955005497235,17775953389674596760,6743259805811436301,16079674571890445809,224612173255696020,9914168156930455411,1006097402796316672,10608586624901527419,2261000]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_109 : List (List Nat) := [[w587,w0,w3,w1,w2,w4],[w13,w0,w58,w3,w1,w4],[w0,w3,w588,w1,w2,w4],[w0,w51,w3,w1,w17,w4],[w0,w3,w1,w2,w76,w589,w4],[w590,w0,w3,w1,w2,w76,w4],[w0,w3,w1,w2,w76,w591,w4],[w592,w0,w3,w1,w2,w76,w4],[w80,w0,w51,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_109 : LevelN true s21_T 6 s21_d_6_109 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 115 [9225785710621168161,10727461020896956228,17500870472825249295,9696776666402655731,4183274195211312910,10760070868485377822,698303568603547955,2440689443040916720,9189595707510224113,5696858981987775739,11592008318340701695,16091614438042235440,1977219349823024]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_110 : List (List Nat) := [[w0,w51,w3,w45,w1,w2,w4],[w0,w51,w47,w3,w1,w2,w4],[w0,w51,w3,w1,w142,w2,w4],[w13,w291,w0,w3,w1,w2,w4],[w13,w293,w0,w3,w1,w2,w4],[w80,w0,w3,w45,w1,w2,w4],[w80,w0,w47,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_110 : LevelN true s21_T 6 s21_d_6_110 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 63 [3156831632369951967,2389808254189428513,17331010198308864668,5695139876831382093,465025583584890639,5617537098118926492,7660044142507008346,17616478594658262800,100941]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_111 : List (List Nat) := [[w80,w0,w3,w1,w142,w2,w4],[w13,w0,w3,w297,w1,w2,w4],[w13,w295,w0,w3,w1,w2,w4],[w0,w47,w3,w45,w1,w2,w4],[w0,w3,w45,w1,w142,w2,w4],[w13,w290,w0,w3,w1,w2,w4],[w13,w296,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_111 : LevelN true s21_T 6 s21_d_6_111 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 53 [17697543385523656883,8505256863361694285,8090053583871942128,4085762508384570885,8145408573733535891,478752797681114886]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6_112 : List (List Nat) := [[w0,w47,w3,w1,w142,w2,w4],[w13,w0,w3,w298,w1,w2,w4],[w13,w292,w0,w3,w1,w2,w4],[w13,w294,w0,w3,w1,w2,w4],[w13,w299,w0,w3,w1,w2,w4],[w13,w0,w300,w3,w1,w2,w4],[w13,w301,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_112 : LevelN true s21_T 6 s21_d_6_112 := levelStep_fast (nl := 685) (nx := s21_x_5) (decHints s21_P 64 [17490377815549515955,13308345865952332365,1343443851293450377,13258960476706484352,576630411876141833,626141406286549131,10686073986905]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_6 : List (List Nat) := ((((((s21_d_6_0 ++ (s21_d_6_1 ++ s21_d_6_2)) ++ ((s21_d_6_3 ++ s21_d_6_4) ++ (s21_d_6_5 ++ s21_d_6_6))) ++ ((s21_d_6_7 ++ (s21_d_6_8 ++ s21_d_6_9)) ++ ((s21_d_6_10 ++ s21_d_6_11) ++ (s21_d_6_12 ++ s21_d_6_13)))) ++ (((s21_d_6_14 ++ (s21_d_6_15 ++ s21_d_6_16)) ++ ((s21_d_6_17 ++ s21_d_6_18) ++ (s21_d_6_19 ++ s21_d_6_20))) ++ ((s21_d_6_21 ++ (s21_d_6_22 ++ s21_d_6_23)) ++ ((s21_d_6_24 ++ s21_d_6_25) ++ (s21_d_6_26 ++ s21_d_6_27))))) ++ ((((s21_d_6_28 ++ (s21_d_6_29 ++ s21_d_6_30)) ++ ((s21_d_6_31 ++ s21_d_6_32) ++ (s21_d_6_33 ++ s21_d_6_34))) ++ ((s21_d_6_35 ++ (s21_d_6_36 ++ s21_d_6_37)) ++ ((s21_d_6_38 ++ s21_d_6_39) ++ (s21_d_6_40 ++ s21_d_6_41)))) ++ (((s21_d_6_42 ++ (s21_d_6_43 ++ s21_d_6_44)) ++ ((s21_d_6_45 ++ s21_d_6_46) ++ (s21_d_6_47 ++ s21_d_6_48))) ++ ((s21_d_6_49 ++ (s21_d_6_50 ++ s21_d_6_51)) ++ ((s21_d_6_52 ++ s21_d_6_53) ++ (s21_d_6_54 ++ s21_d_6_55)))))) ++ (((((s21_d_6_56 ++ (s21_d_6_57 ++ s21_d_6_58)) ++ ((s21_d_6_59 ++ s21_d_6_60) ++ (s21_d_6_61 ++ s21_d_6_62))) ++ ((s21_d_6_63 ++ (s21_d_6_64 ++ s21_d_6_65)) ++ ((s21_d_6_66 ++ s21_d_6_67) ++ (s21_d_6_68 ++ s21_d_6_69)))) ++ (((s21_d_6_70 ++ (s21_d_6_71 ++ s21_d_6_72)) ++ ((s21_d_6_73 ++ s21_d_6_74) ++ (s21_d_6_75 ++ s21_d_6_76))) ++ ((s21_d_6_77 ++ (s21_d_6_78 ++ s21_d_6_79)) ++ ((s21_d_6_80 ++ s21_d_6_81) ++ (s21_d_6_82 ++ s21_d_6_83))))) ++ ((((s21_d_6_84 ++ (s21_d_6_85 ++ s21_d_6_86)) ++ ((s21_d_6_87 ++ s21_d_6_88) ++ (s21_d_6_89 ++ s21_d_6_90))) ++ ((s21_d_6_91 ++ (s21_d_6_92 ++ s21_d_6_93)) ++ ((s21_d_6_94 ++ s21_d_6_95) ++ (s21_d_6_96 ++ s21_d_6_97)))) ++ (((s21_d_6_98 ++ (s21_d_6_99 ++ s21_d_6_100)) ++ ((s21_d_6_101 ++ s21_d_6_102) ++ (s21_d_6_103 ++ s21_d_6_104))) ++ (((s21_d_6_105 ++ s21_d_6_106) ++ (s21_d_6_107 ++ s21_d_6_108)) ++ ((s21_d_6_109 ++ s21_d_6_110) ++ (s21_d_6_111 ++ s21_d_6_112)))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s21_l_6_0 (LevelN_append s21_l_6_1 s21_l_6_2)) (LevelN_append (LevelN_append s21_l_6_3 s21_l_6_4) (LevelN_append s21_l_6_5 s21_l_6_6))) (LevelN_append (LevelN_append s21_l_6_7 (LevelN_append s21_l_6_8 s21_l_6_9)) (LevelN_append (LevelN_append s21_l_6_10 s21_l_6_11) (LevelN_append s21_l_6_12 s21_l_6_13)))) (LevelN_append (LevelN_append (LevelN_append s21_l_6_14 (LevelN_append s21_l_6_15 s21_l_6_16)) (LevelN_append (LevelN_append s21_l_6_17 s21_l_6_18) (LevelN_append s21_l_6_19 s21_l_6_20))) (LevelN_append (LevelN_append s21_l_6_21 (LevelN_append s21_l_6_22 s21_l_6_23)) (LevelN_append (LevelN_append s21_l_6_24 s21_l_6_25) (LevelN_append s21_l_6_26 s21_l_6_27))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s21_l_6_28 (LevelN_append s21_l_6_29 s21_l_6_30)) (LevelN_append (LevelN_append s21_l_6_31 s21_l_6_32) (LevelN_append s21_l_6_33 s21_l_6_34))) (LevelN_append (LevelN_append s21_l_6_35 (LevelN_append s21_l_6_36 s21_l_6_37)) (LevelN_append (LevelN_append s21_l_6_38 s21_l_6_39) (LevelN_append s21_l_6_40 s21_l_6_41)))) (LevelN_append (LevelN_append (LevelN_append s21_l_6_42 (LevelN_append s21_l_6_43 s21_l_6_44)) (LevelN_append (LevelN_append s21_l_6_45 s21_l_6_46) (LevelN_append s21_l_6_47 s21_l_6_48))) (LevelN_append (LevelN_append s21_l_6_49 (LevelN_append s21_l_6_50 s21_l_6_51)) (LevelN_append (LevelN_append s21_l_6_52 s21_l_6_53) (LevelN_append s21_l_6_54 s21_l_6_55)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s21_l_6_56 (LevelN_append s21_l_6_57 s21_l_6_58)) (LevelN_append (LevelN_append s21_l_6_59 s21_l_6_60) (LevelN_append s21_l_6_61 s21_l_6_62))) (LevelN_append (LevelN_append s21_l_6_63 (LevelN_append s21_l_6_64 s21_l_6_65)) (LevelN_append (LevelN_append s21_l_6_66 s21_l_6_67) (LevelN_append s21_l_6_68 s21_l_6_69)))) (LevelN_append (LevelN_append (LevelN_append s21_l_6_70 (LevelN_append s21_l_6_71 s21_l_6_72)) (LevelN_append (LevelN_append s21_l_6_73 s21_l_6_74) (LevelN_append s21_l_6_75 s21_l_6_76))) (LevelN_append (LevelN_append s21_l_6_77 (LevelN_append s21_l_6_78 s21_l_6_79)) (LevelN_append (LevelN_append s21_l_6_80 s21_l_6_81) (LevelN_append s21_l_6_82 s21_l_6_83))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s21_l_6_84 (LevelN_append s21_l_6_85 s21_l_6_86)) (LevelN_append (LevelN_append s21_l_6_87 s21_l_6_88) (LevelN_append s21_l_6_89 s21_l_6_90))) (LevelN_append (LevelN_append s21_l_6_91 (LevelN_append s21_l_6_92 s21_l_6_93)) (LevelN_append (LevelN_append s21_l_6_94 s21_l_6_95) (LevelN_append s21_l_6_96 s21_l_6_97)))) (LevelN_append (LevelN_append (LevelN_append s21_l_6_98 (LevelN_append s21_l_6_99 s21_l_6_100)) (LevelN_append (LevelN_append s21_l_6_101 s21_l_6_102) (LevelN_append s21_l_6_103 s21_l_6_104))) (LevelN_append (LevelN_append (LevelN_append s21_l_6_105 s21_l_6_106) (LevelN_append s21_l_6_107 s21_l_6_108)) (LevelN_append (LevelN_append s21_l_6_109 s21_l_6_110) (LevelN_append s21_l_6_111 s21_l_6_112)))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_x_6 := toC16 s21_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_n_6 : 945 = s21_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7_0 : List (List Nat) := [[w6,w15,w3,w1,w2,w4],[w6,w0,w3,w1,w2,w4],[w25,w15,w0,w1,w2,w4],[w25,w0,w3,w1,w2,w4],[w15,w0,w3,w1,w121,w2,w4],[w15,w0,w3,w1,w2,w42,w4],[w0,w3,w1,w2,w42,w4],[w149,w0,w3,w1,w2,w4],[w303,w0,w3,w1,w2,w4],[w15,w0,w3,w1,w2,w92]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7_0 : LevelN true s21_T 7 s21_d_7_0 := levelStep_fast (nl := 945) (nx := s21_x_6) (decHints s21_P 460 [4597635213643845857,14120685768626459641,12307181055817599852,1806808873905820255,1015703622100386072,5745151956334876439,17781799389883614533,2264380386188422321,16290110367784939451,10808092699917345447,6908787764431552015,16216945896206467571,2314894365616711968,1306356218321112616,16438456541052477761,16211023384809562361,2098045177638746399,13937571151083346959,11462000929353232790,3312963632980045311,5737377148082143664,3313259317057752849,16262773875419368384,12682666158550937920,17373356313678498588,17591592712200961883,7832031091916272772,1359992671970597647,1518521301706399507,1733331707744029391,14936310510929254479,5712831554912125962,218715124352532296,679952251244835593,4612000508935847774,506501990943043728,1360190559933771248,1089310239137850414,4819166123340658117,9295712761867743633,9100896616639867665,140473369124343370,16231783855170981798,17357159871485586928,1468080093182091688,17316074805372248385,5737672820785087021,46081424048]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7_1 : List (List Nat) := [[w10,w15,w0,w3,w1,w2,w4],[w10,w15,w0,w3,w1,w2],[w10,w0,w3,w1,w2,w4],[w10,w0,w3,w1,w2],[w15,w0,w3,w12,w1,w2,w4],[w15,w0,w12,w1,w2,w4],[w15,w3,w12,w1,w2,w4],[w15,w0,w3,w1,w33,w2,w4],[w15,w0,w3,w1,w2,w20,w4],[w5,w15,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7_1 : LevelN true s21_T 7 s21_d_7_1 := levelStep_fast (nl := 945) (nx := s21_x_6) (decHints s21_P 548 [17780744199581079322,16073960583460491184,16074500728870974226,16227016309595707906,12368085111418235809,12907273645901922788,4908386047301843642,14205162241925375147,1377827665215435262,12695067774878039822,2237751074681176289,13880072466289738003,12259943286161093118,10533349340182431591,435198657426277219,1269929530343129887,2215523359657118015,17629048347142722335,4836656211569853481,17057091824201149348,12371043144463233759,13416775533307817196,12032124325285243818,14281722883434326849,3602536872765763070,3665669648305487807,2103989256483584507,14161556048628543980,17013753606295310158,2076539799414379295,14893708331665191291,2169383581857476888,2387225703656530210,14002909862570513425,12840938993854079478,2513336412416429868,12385635729094886111,5899671493857499122,5899568166558488572,6071101423750135484,16434783016650949343,11403361895485228048,9161769858422362709,13654849327808350717,16989018138615994366,17445031333990748139,2238679278368453041,2437342391193135102,16284487740272222945,11742060647158041361,1191224924276133394,1244102634236942336,4548955448942395071,1007329532059116280,1090553373705559980,3436566070195777819,12750293361624044065,15488549780927501023,798193910665845938,6993651600747212273,12369894017630083695,10452284161058483706]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7_2 : List (List Nat) := [[w15,w0,w3,w1,w31,w2,w4],[w15,w0,w3,w1,w2,w24,w4],[w16,w15,w0,w3,w1,w2,w4],[w15,w0,w3,w1,w2,w17,w4],[w28,w15,w0,w3,w1,w2,w4],[w13,w15,w0,w3,w1,w2,w4],[w6,w0,w12,w1,w2,w4],[w25,w3,w12,w1,w2,w4],[w29,w0,w3,w12,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7_2 : LevelN true s21_T 7 s21_d_7_2 := levelStep_fast (nl := 945) (nx := s21_x_6) (decHints s21_P 457 [8018975059617596500,17600172836553887560,1027403528753676073,6680561942066910533,6078266660535816927,6869256105864909028,17380199396535682119,6075606728262436108,9596594984213376069,6504625172987008421,5527488142290737935,5314048361543648526,1028429258691134557,2288941613987323819,2237791003029247483,1767732183235004822,5971547788604807951,2512948098848764154,3687868239821602768,6900632417794388431,1747120875486798329,4993101405724144146,17784679590885568757,1108444842457525345,6700602940542338763,16099518810611716010,2453928599192809570,5408631162591186753,13479034188698361764,2248979703328589516,2298517440280736665,4840796586108234593,2248983138769172383,14586141024073724150,7124472706452447734,9002749728489090548,3311683040741302497,18090797270003742086,18424894216987110576,38484804152070053,5993718159434558312,4586338286405501663,14664843344030110968,12543332111721015994,1007293324340669666,16203935026556035057,16093083285012418032,16303639226707996896,11403750694117368464,148040921362856930,17429175757840998879,16203782263259726349,1447078371360902641,12760054378231075314,1014280647116658894,15542223657853915666,3310938444794140972,16103690480157979207,504800]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7_3 : List (List Nat) := [[w26,w0,w3,w12,w1,w2,w4],[w18,w0,w3,w12,w1,w2,w4],[w18,w3,w12,w1,w2,w4],[w5,w3,w12,w1,w2,w4],[w32,w0,w3,w12,w1,w2,w4],[w11,w0,w3,w12,w1,w2,w4],[w0,w27,w3,w12,w1,w2,w4],[w0,w3,w56,w12,w2,w4],[w34,w0,w3,w12,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7_3 : LevelN true s21_T 7 s21_d_7_3 := levelStep_fast (nl := 945) (nx := s21_x_6) (decHints s21_P 472 [12811922212286189793,2369288326003495447,4562412577910481185,9225667210996937250,1447078327287837407,10893628584745877746,1302123111555142865,17514253837615108626,17508916124173804162,14922892948883552045,2194061988461731656,1189758559963804383,4590558769593344479,18104371674753255419,17928476867487195036,3311415520909254580,14008497161128243800,13041808472004278056,14468746101630067167,2814226735263825592,11813780925150556786,13574376647213375323,14895880488263101941,17470069533434236600,11816427135470325667,13315114673004001855,12823171186915069630,17648275245195195476,9209152114264426541,6144406208217886204,15577376285422474137,2078328837504511477,5166980389491589410,1028303922637630277,6076649120461704492,12417993110612889828,16107212991775150815,4695334616086303122,10127485352708153636,3311407195945128164,4991207012244444217,5273138836286717268,2699737935329427957,2184776025169060434,2731348682101117522,10308219009346969743,18185263656564887073,12976349516034924485,5606305533806127399,6783875224013892557,8897742756854923999,3139817219015189298,8920921823641375455,225928751329295]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7_4 : List (List Nat) := [[w34,w0,w3,w12,w2,w4],[w34,w0,w3,w2,w4],[w0,w3,w1,w2,w304,w4],[w41,w0,w3,w12,w1,w2,w4],[w41,w0,w3,w1,w2,w4],[w0,w3,w40,w12,w1,w2,w4],[w0,w3,w40,w1,w2,w4],[w305,w0,w3,w1,w2,w4],[w0,w3,w12,w1,w2,w17,w4],[w28,w0,w3,w12,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7_4 : LevelN true s21_T 7 s21_d_7_4 := levelStep_fast (nl := 945) (nx := s21_x_6) (decHints s21_P 535 [16069117419345301986,2518127699184901522,6354009399726346975,17357436954803852002,17357447106270525741,3310760503173653026,68207328427369242,2518258957436792306,5273140158495260914,16078679903359542005,16509668618152059554,661468278416082177,16119242828668273417,6774437346160802528,4693331384042037983,2863406282166293525,2784033724027252210,17461903977533619749,16120966859201896250,11736114684591157138,578891632072503079,650785560927407618,11736106881637745411,5129021885632359673,17441019375509450242,3311603703637472570,789166903188452697,5917172254666257327,16324473469264249122,15543943995197572417,11736303860494875868,16078441057780376789,3310791079484062866,11736253146491642490,2485619926578129404,8277374974881113199,9130299898765387304,6102199936295923477,17970874021022110431,3312513279383034413,17613312233888047338,5115726659784276525,16288163015852616550,11034437232215915346,6765123670101852802,2161287033710866334,17792573580051920407,10516590855674885165,2387274167458706031,8920973332928331215,617904453390652500,3619537289412272000,18300990556620405971,15543277907499737085,5417255134134327220,4693345504681374431,14785935694724150357,5583315077340508895,8788695185263997663,6886561693786981087,13607551093683308747,11736118915964418455,13607194583173311987,33147500471]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7_5 : List (List Nat) := [[w13,w0,w3,w12,w1,w2,w4],[w15,w0,w3,w1,w2,w4],[w0,w3,w12,w1,w2,w4],[w6,w0,w3,w1,w99,w2,w4],[w6,w0,w3,w1,w2,w23,w4],[w6,w0,w3,w1,w23,w4],[w0,w3,w1,w2,w23,w4],[w0,w3,w1,w23,w4],[w190,w0,w3,w1,w2,w4],[w6,w0,w3,w39,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7_5 : LevelN true s21_T 7 s21_d_7_5 := levelStep_fast (nl := 945) (nx := s21_x_6) (decHints s21_P 535 [17319205826985202209,16117026200829991725,8921012368464280498,4393616439375686635,10127691746483239295,10583222926702116859,16112500876613564600,622304926212076194,10119785035371569024,10154294779206039159,9336297591473889771,12760693847059661057,16476389404228797946,7059047304214476480,1243304361161269100,1336463058244080354,4991471925827002658,2893882933807518245,8872780052176576544,16235724652040391774,15793544559748105009,12889063668110504671,1013524179709910815,6143549059150859797,18209196450294718687,12266730048404512576,2025972078587286543,12793795932727542241,16099828868118142740,17421248631563769282,17781354187932331053,17853077387334193472,1526185648492022829,11317858185528925966,16261422867123211800,6105163366265446739,2079587644484017948,5475301819190025291,1284334125323575115,707874451245683423,4408444915093997569,5971945751988532508,5428476782435164288,649372709068741637,15123207592807281091,8105685416915176969,3310582429555687536,16074668257861288349,44292532591512274,15194863789451602677,15195124449356853709,218711554745453327,506388912219752707,16509652939335328479,17456197475661848065,1288164674317012749,3310393691655443758,1016055263883485691,16347976578637161183,14672055870093565523,1439421016667967807,335778234268]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7_6 : List (List Nat) := [[w212,w0,w3,w1,w2,w4],[w6,w0,w3,w46,w1,w2,w4],[w0,w3,w46,w1,w2,w4],[w6,w25,w0,w3,w1,w2,w4],[w6,w25,w0,w1,w2,w4],[w6,w25,w3,w1,w2,w4],[w6,w0,w3,w1,w33,w2,w4],[w6,w0,w3,w1,w2,w20,w4],[w6,w18,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7_6 : LevelN true s21_T 7 s21_d_7_6 := levelStep_fast (nl := 945) (nx := s21_x_6) (decHints s21_P 469 [1261449011111482081,18091390784742764016,17960600894249635809,16115646510653300618,1702731063209912640,5489308598952575711,1360895601924555487,16283885121751095822,6489215004274151345,16348008838184832876,7275089185912663543,8507715386897985873,12550953152404139505,18110511635961566961,13703879055069838075,16885514314104264437,7274267629038691664,1753853404010903657,6266283884644028174,7684942305336911094,1085964622555881249,17372867418290778398,1337056652974055297,2374205311138460174,1306572890945266379,4991468407390081554,1604089750481093957,11389852668300230910,18176773489795285215,16104606169571489565,1006398245392219200,17605783902149992319,5860613670314353709,4774451406437684501,1007087089138017346,8205492610349064132,14127220220049493495,17866025424475648735,3716048142850817805,3310940531581907481,17429477440239899037,2387225428774460973,10308168835543475233,12623012096073976593,109425437608645282,16073559842531868942,15137181149187414754,18010140453751434745,17448855757098295053,8133828778844426560,16244900440039102231,3313311404772548934,3313312002280173551,12680762915903627263,12661340330554047986,4427388648861602]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7_7 : List (List Nat) := [[w6,w5,w0,w3,w1,w2,w4],[w6,w5,w3,w1,w2,w4],[w32,w6,w0,w3,w1,w2,w4],[w11,w6,w0,w3,w1,w2,w4],[w6,w0,w27,w3,w1,w2,w4],[w6,w0,w3,w1,w2,w17,w4],[w28,w6,w0,w3,w1,w2,w4],[w13,w6,w0,w3,w1,w2,w4],[w25,w0,w3,w1,w213,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7_7 : LevelN true s21_T 7 s21_d_7_7 := levelStep_fast (nl := 945) (nx := s21_x_6) (decHints s21_P 567 [1228097043589868321,6862097892727050975,2689248376584080913,279013110600425282,12839830650210402850,2387225703656594972,17706741616965918945,13043514412806115312,17433699260883340842,3311939148815752237,13813718420370886974,4464316542053769007,1092690118323335808,7346145314491874815,17365039996065607905,12661412819115554399,16136667668688124667,12614566022250299139,6123676117580709647,89496195878232443,6076553350836014260,16090567575451423641,5840978703906331602,17586470732597813983,17605994042215100205,1027139662889881521,2395339563459167247,5827754732198118724,17601559255940773256,16158352456674033453,6071718573762760932,3311654072415967428,8599464067689000797,13813741884592493590,1431941015244416079,7060587878515264324,3693219535885154975,17404333443541819273,5854102483290353984,18437693647240426511,17506300622717058605,15921033102892166957,18375776096734024217,5003848779423227712,13979700047369289973,12825331584075608566,16105221885713105935,16087125132987509011,4680155853162936851,4679492079973441761,1432087171803725300,7061151000677794045,11177668416919550879,16099574815133733369,2238839745029013202,4552571462484391777,11821863258862121695,801478722323431674,2585049959691968257,1013630831983517440,2584800457085894946,14127581984681353027,14519511903358466726,559255082071865528,10948918542066031886,11383969075478983391,14672025264240923615,16209354331657514938,9358239386697326834,1019541806985109286,2243427162597233188,17879169535758537202,15574537685667405601,2224593]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7_8 : List (List Nat) := [[w25,w0,w3,w1,w2,w86,w4],[w0,w3,w1,w2,w86,w4],[w308,w0,w3,w1,w2,w4],[w309,w0,w3,w1,w2,w4],[w25,w0,w54,w3,w1,w2,w4],[w0,w54,w3,w1,w2,w4],[w29,w25,w0,w3,w1,w2,w4],[w26,w25,w0,w3,w1,w2,w4],[w25,w18,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7_8 : LevelN true s21_T 7 s21_d_7_8 := levelStep_fast (nl := 945) (nx := s21_x_6) (decHints s21_P 445 [7281742607568486626,16080245348088414690,1307185361702561793,1090431926270837266,17424948280875426302,5827412670338609725,16176968207723388710,2882830621462175872,16159026573622787572,17618114678244802626,16082512807637086781,4464845001441801808,16172549489833664515,4470107416712970273,2441054499026962183,16077289799026861086,4465689427445676368,3614467129297985587,2891346317640082211,8051955519413469426,15454135104242400767,3310750582559930097,17465590415602340566,12042047688577037581,2602554060521459938,1090418803532162066,2283956084376830462,2603768681991520808,2734493248775873247,8205319050321678559,4765320942042996522,4049826326422909393,663119339377975094,3737777557470306054,16090011127845543754,18109219723350919793,15467364410458096445,12832476200353205745,2104270719651483159,3737725736129206303,3619084364714032638,3148808830544900755,2274865566484673503,1810394402378424818,1085964631262762194,1013877530196513310,2720877898091360498,2936666013289624543,4463683998717122753,1447078344921170642,2238645115340919327,1177057104408]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7_9 : List (List Nat) := [[w25,w0,w3,w1,w31,w2,w4],[w25,w0,w3,w1,w2,w24,w4],[w16,w25,w0,w3,w1,w2,w4],[w25,w0,w3,w1,w2,w17,w4],[w28,w25,w0,w3,w1,w2,w4],[w13,w25,w0,w3,w1,w2,w4],[w26,w0,w3,w1,w33,w2,w4],[w18,w0,w3,w1,w33,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7_9 : LevelN true s21_T 7 s21_d_7_9 := levelStep_fast (nl := 945) (nx := s21_x_6) (decHints s21_P 400 [16088581166935393364,3737793211478789667,4991411438944015434,4464617512576873541,16452865314837624100,5205972603139605200,2387265438850348156,17680586041969402964,12994324547600598049,6777726258727952922,1028243792850142175,16455395628970333293,6758793930951062640,17969216445468722260,619686887528986977,17524125320941269632,3737834025144771645,2808381134805655508,2448022434825302751,10516502307019289423,9366941394684302420,18306888364143540511,15655602488738275296,4890665048497844689,2459514198669147642,9365551110671307297,1144187117949961183,10608618095154804222,1293434550910578975,17578358268145657718,10516502310637502253,16069416452933934607,16073140223994625347,4693333691728857891,16001045324871300181,6885100014771761617,7494140111210724026,16091130556651533943,6882694271518243058,16072803756975948279,17445031335161696595,3836488410304955917,2617681140741382369,6043689997093387762,16075409612401171494,17399109543848548435,1305500876587242813,6043587318058652178,2843508953469403419]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7_10 : List (List Nat) := [[w0,w110,w3,w1,w2,w4],[w111,w0,w3,w1,w2,w4],[w0,w3,w1,w33,w2,w24,w4],[w11,w0,w3,w1,w33,w2,w4],[w0,w27,w3,w1,w33,w2,w4],[w16,w0,w3,w1,w33,w2,w4],[w108,w0,w3,w1,w2,w4],[w0,w3,w1,w85,w2,w4],[w13,w0,w3,w1,w33,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7_10 : LevelN true s21_T 7 s21_d_7_10 := levelStep_fast (nl := 945) (nx := s21_x_6) (decHints s21_P 508 [17519638225261728276,4989410766067196769,4115782260914208242,5120109267160418606,2158038127431900999,2158881246779753640,2404451468992221096,6366170371119470889,6043645256368934992,3135032136409883231,1287795657677296607,16095402731624456994,1287950457270129169,10165451620664548850,3410443319091563821,6980406736349782774,37035480733147898,3473229547703235288,14394740119264493613,6214388472096158423,7196495347775045151,17970452233986182695,13883481868531195746,4466104510786503482,18186624992704454582,13896190722437947361,3410443601782563034,14496914535020379638,12424142633657958538,15289475689695016495,11340310023221531611,16083272584153352499,4464807857454567539,17542610589772406567,18311603058726163618,16086015590785824573,2238888693001745523,7878719426440596990,8349512455637120307,3415485500417336054,7903152090752957942,4464550805952728749,7900156107203419959,465953066787499357,3750941097468692744,17325471874107911737,17521802865470838589,17493456437953815331,5133525095153814797,4067840410485313759,12623012461146136702,16110077491123985970,16281117548955511665,4464658490142614306,17610164945523401911,16284487848950752829,8349540248288377142,2261057200990389772,16124643621714977278,3719537745584848243,8349448323113982729,292168960084670911,10059787625588192815,449790113964351246,10055301618468779567,9214916996036460552,57846]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7_11 : List (List Nat) := [[w0,w3,w93,w1,w2,w4],[w0,w96,w3,w1,w2,w4],[w0,w3,w1,w2,w100,w4],[w0,w3,w1,w14,w2,w4],[w0,w3,w1,w14,w2],[w29,w0,w3,w1,w2,w20,w4],[w29,w5,w0,w3,w1,w2,w4],[w29,w0,w3,w1,w2,w24,w4],[w11,w29,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7_11 : LevelN true s21_T 7 s21_d_7_11 := levelStep_fast (nl := 945) (nx := s21_x_6) (decHints s21_P 568 [16367648011285763345,16076867564877373201,5635443711033676561,16399069578212012517,5205586695973864852,16081852556549387637,4463931305953721473,4689391960751116632,2126225786890293731,4115788148986089951,5120109267160418606,9502388772801863495,1287985641642217033,2134453902085529076,9264713743285957599,13276032607255101584,17667062984055128547,16091675881975564349,16171926045187784067,16857255363155082738,10483176044123864561,13479733220320604534,5052529377504465951,2258064366535480287,17771753421010451962,17744740757861517629,12962216878013634877,10655382797168631344,13411544745723758086,1698947105570898427,17374393904460427999,4188093201859522881,18056021180320703243,10655413349566626109,16360203306345774589,11808430792573399218,4463375360014262768,16078272886615384424,9502332722274702464,2387155333845433855,4463528887380193807,13623143628617490986,17551252478799847677,3148802226224341277,1334155166265433889,4259142866713412575,4463666605054813969,11808397481553944410,3000487146395939480,12745504849829895439,12732743376680645568,16513935504692001712,581794317918487248,17497332276557697920,17853063717934053949,15653934596728126547,1365173534844726669,15059372910676086573,17947685709397254367,3418546522423900434,13540703389228176113,13885687486512095163,17380424549125537274,5421755862680218429,4150400990563864337,4463401320089990060,4670468881624316763,18069649815829869996,14612084086803187858,10655298181744617146,17412005833737945310,18276697801453285328,17955712205084102352,129228752]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7_12 : List (List Nat) := [[w29,w0,w27,w3,w1,w2,w4],[w29,w16,w0,w3,w1,w2,w4],[w13,w29,w0,w3,w1,w2,w4],[w26,w0,w3,w1,w20,w4],[w18,w0,w3,w1,w2,w20,w4],[w0,w3,w1,w31,w2,w20,w4],[w32,w0,w3,w1,w2,w20,w4],[w11,w0,w3,w1,w20,w4],[w0,w61,w3,w1,w2,w20,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7_12 : LevelN true s21_T 7 s21_d_7_12 := levelStep_fast (nl := 945) (nx := s21_x_6) (decHints s21_P 509 [16108036609651490237,15300150993530730931,2251175557102256883,5277645080444018528,18139325223529160993,17984050950043194893,18234893738003652560,12979160008979626813,18137173541508742075,12961301719590064962,6145965251320048957,15482676089341540052,6430566791209295717,16387929857490358817,16135058247082681072,12484817866997170083,18060524405160292205,13493342742173937058,4463965132220411757,4156992883651484667,17421013366573441555,12746202425042401853,1007978401689745816,17993432882639244259,4753127230926465085,13382648138467750119,17921991016009281768,13623261035435367376,14114050338641887739,1288188819770552323,4467149576168597598,17429185704579293004,16132208317276580925,16221401262310950851,1013838284075204831,13968788097783677919,2166830774628122756,16121828934744674834,14898998129296813251,2389007944829251839,6986424286130343713,14822685644890079455,17673620015370268900,17442401091253689120,61652391773681952,3472789742632697272,13889897156530340059,4412952331992432048,13916708698756087583,15783009132560102596,15794176728598525952,868310090413102047,3671330739434542047,3671701292334826463,5633777685673007948,10633578790168622405,14114039329723465139,15266939889343348213,17933574509479153161,14696053917942407301,1004764370792156658,17947371989634181129,18175948176147386653,16352662468671962671,780212974831342047,10439222019044204318,1288255159343594992,13024656554158073880,16105400619387637181,16072235383264710099,4465284412913012691,16068927600009678045,211236120690915]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7_13 : List (List Nat) := [[w0,w61,w3,w1,w2,w4],[w62,w0,w3,w1,w2,w20,w4],[w62,w0,w3,w1,w2,w4],[w0,w27,w3,w1,w2,w20,w4],[w16,w0,w3,w1,w2,w20,w4],[w0,w3,w1,w20,w17,w4],[w168,w0,w3,w1,w2,w20,w4],[w28,w0,w3,w1,w2,w20,w4],[w0,w3,w1,w2,w48,w20,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7_13 : LevelN true s21_T 7 s21_d_7_13 := levelStep_fast (nl := 945) (nx := s21_x_6) (decHints s21_P 537 [5486020020659323412,14114034996103233010,10679218426897108012,16088906320471777412,13899267353778995939,5479839281370107456,110355834809344991,9930965514320721088,13890477698722905592,5693128275910344176,16203175143413732597,17295317479836316659,522144757078584893,6005920501439037973,9606187209380616531,5919293682010648805,57178607002668834,6147222674333253106,5717107720118657086,16092759219882471429,8007717927447738851,17419644043052122615,598094585453612033,49044768109229184,4466695480553631748,16354662909649084382,17167142065323070548,4448779890866512863,1306439125233957935,4465403537698589708,6116978290194440207,17506581368954549215,4606687591119404861,15113901662675523028,4993036093199500277,4463283005803085301,18171863613100088671,3814640003849813053,12745766715392848607,17023030310197953741,17637027895517303007,17501024387561675552,15051028021699964733,1011346136305044982,5485650493651714057,16071409771668681231,17573005169319086067,613068994621865400,4463279220529088542,18280690338949554863,496485575272820944,2157470719158652702,2157434494251044690,15838946574293143634,12934347067380069343,17239213893935487805,17374625630390318047,17374685112135814205,16420050840152169248,11402537235685977587,4116556209330450959,16078961242157108281,2889077715862251715,21953759140626976,136197940890895583,13028268101433441776,16177083741049509117,246342916440258]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7_14 : List (List Nat) := [[w0,w3,w1,w2,w48,w4],[w216,w0,w3,w1,w2,w4],[w26,w0,w3,w69,w1,w2,w4],[w0,w3,w69,w1,w2,w4],[w26,w0,w59,w3,w1,w2,w4],[w0,w59,w3,w1,w2,w4],[w26,w0,w3,w1,w169,w2,w4],[w219,w0,w3,w1,w2,w4],[w26,w0,w3,w1,w2,w50,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7_14 : LevelN true s21_T 7 s21_d_7_14 := levelStep_fast (nl := 945) (nx := s21_x_6) (decHints s21_P 481 [3264878776015737567,8126788829466864815,15267155398206039682,17298273174463266291,16091929775563394365,959091626730734340,351165309262492639,7409812021041778484,5620703466968104967,16087385979454037506,689054055213368836,16077324967295074094,1007068947721089936,435736878458990649,16168926374850027310,8092388470589480978,9155272474357980932,1153345371054071555,9588006338111271648,351100848854398976,1321826660153119003,17387553872965358559,16153937839653777719,2164077835367038545,14939976487737881989,16140042895619313679,5616006342532980228,16077295437262751088,4340889534362226436,1015588109853677552,17802572049840734464,17709773405097560144,1235254191589433677,9587584323996958996,17399085547506622209,4848477805485093207,8390457361881909571,17502147049636842996,9188765974042543373,17330402311096569333,351008112972464215,41956285934149135,1252367866487763163,8139997799522506776,17870426122648155919,16145412426678702413,16181486446278926416,1004831710944281330,10439257409734369097,6656848451944717828,10398231078533107935,1508812862536109552,85011768924291296,13929054294470694936,5619418869320717535,5724344573056323553,197703242993]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7_15 : List (List Nat) := [[w0,w3,w1,w2,w50,w4],[w26,w5,w0,w3,w1,w2,w4],[w26,w0,w3,w1,w31,w2,w4],[w26,w32,w0,w3,w1,w2,w4],[w26,w0,w27,w3,w1,w2,w4],[w26,w16,w0,w3,w1,w2,w4],[w26,w28,w0,w3,w1,w2,w4],[w18,w0,w3,w55,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7_15 : LevelN true s21_T 7 s21_d_7_15 := levelStep_fast (nl := 945) (nx := s21_x_6) (decHints s21_P 458 [4463353369790459377,8487055144433021237,16074743524411668097,12683175928504647444,7215415267970380899,17520374078688418917,5707227170502017044,1509074607053092497,414337764763371366,2018983784536285486,8579938593497355487,2748567217190871334,8138611615444651506,36661363865101535,18171761855463235864,1105930531844891213,17335262360608574966,12848192700304912496,2374738269336106767,17387834249016120543,17730474086985834785,1031595959822466912,9225663376396448319,17523630350986454239,8138270943329903181,6072556485675806960,16078120891331066181,2378549250940271380,586584021643104018,4540558567300075392,17523326096264622322,4562412776818282290,5616059417341423858,5616045145200058131,13638395987034501187,8521926241047887165,8028860337218462055,1112658554283360759,14048192747182510327,17316432161540525103,17330781515191116621,10330507335968002893,4466118198773962052,1503936727098867580,17709773461798575982,17870429622772371280,6736327268809790285,14210228612446826333,1126830038656533237,3706726861191204343,16162854322853245215,14114161631588906927,17802467786697875704,4565756454057788237,16073897991193755778,17802487370534222019,2590994049791049489,3809786809092339169,10511137943292440351,8133936407805660187,7053176951589619905,16104171822989463030,18429590886170481476,177733607654118477]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7_16 : List (List Nat) := [[w0,w3,w55,w1,w2,w4],[w60,w18,w0,w3,w1,w2,w4],[w60,w0,w3,w1,w2,w4],[w18,w0,w3,w1,w141,w2,w4],[w18,w0,w3,w1,w2,w53,w4],[w0,w3,w1,w2,w53,w4],[w5,w18,w0,w3,w1,w2],[w18,w0,w3,w1,w31,w2,w4],[w32,w18,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7_16 : LevelN true s21_T 7 s21_d_7_16 := levelStep_fast (nl := 945) (nx := s21_x_6) (decHints s21_P 505 [17376419142907794705,17409858365725701437,4962839352560433437,3862186706461855249,14232787718648443733,17817611452871563096,14082733181192232758,17821283554823157960,9020975136607093132,4962830784923897725,2170364682919423945,1964940638845289695,2168710939998458335,8363820319708156189,325548025018846743,1279291075175154692,11164851452315439428,1284028499223133681,4962855721771093007,12618412140531784444,16267267737704710393,3594334632297057776,2109055824804524275,16282533514499166687,16451070125526839664,16124682302774017405,17357197830850432503,15298149265951491149,1800348860567067377,1256909882820260927,2688069899447439628,17533885077316256991,9020982539501454669,17408433398396020241,1160505477292954685,4544344781404271328,12638593645371398900,14141112478114839553,218723386564800704,16160025622060135177,31648634531496945,17370638703988805863,10237313144458384461,17894172914362061023,16110868997752191245,5618118351531145812,18383668518866444213,1716314807190451725,16104244781130003325,11623215958186851668,12969028870388708879,5620245983962013985,17357734419182923637,5618205111051189634,5618191140461673701,1015512775631626229,3526626174292587133,15160488521257964303,5143356038404599751,3428145123312202837,16083193286359338483,9439248911961208916,15208521036453711741,298530074755831]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7_17 : List (List Nat) := [[w18,w0,w3,w1,w2,w24,w4],[w11,w18,w0,w3,w1,w2,w4],[w18,w0,w3,w1,w2,w17,w4],[w5,w0,w3,w8,w1,w2,w4],[w5,w0,w8,w1,w2,w4],[w0,w3,w8,w1,w2,w4],[w0,w8,w1,w2,w4],[w5,w7,w0,w3,w1,w2,w4],[w5,w7,w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7_17 : LevelN true s21_T 7 s21_d_7_17 := levelStep_fast (nl := 945) (nx := s21_x_6) (decHints s21_P 575 [10172837218076621948,6074776687930867720,17682503530011689216,18104281357388572237,5618178710149603763,3170471898760674453,16099098942235676668,17898676014573643620,667903880492717645,16081339278610359519,7421863047215394148,17826618626448806671,956263316226274899,13898131874683661484,3312907062149511311,5616242446762762239,13168472290752461989,8380632174697512918,9023410659337828527,9870779895055878451,17748109099179775953,14919217536946200445,17023034674403884541,5620456945218560508,9042409250473606581,18172297378008298719,1094638796302960687,16099848012052759283,2609640212058207092,17488082586438159858,18096504021902849869,13812947362579985122,17975237389100049023,5619213462194071373,16097478033253219271,16667242450842074484,17331223519286091579,16716064060300269645,8421500554767832496,5210088095942060724,5616237604223758818,18094952794970710632,9821778512416845026,16116217000616737579,7708937962868571012,4263756893718938847,11481551655815324342,13195924183795978793,5930662620165300002,16072875057980518322,670456786877046660,6005847358026264805,10727298680060467539,16080970488691251281,18157154300473815700,4463677619289717674,11744022393103037034,10727358067585798834,6896534187941355348,11723910756521945946,3985108408012110635,16305086683951349285,17416028428377345522,12849318089555355981,2520632622326903322,18200417438795578379,10727308757542099277,4464760337671548782,5620374545943880304,11880243264153918218,4201289642616967666,8421487328023432694,7660048629696966580,5616237750252581346,17501739265807147658,12271739046167539773,18204921585003208475,13703790520632583761,1974018216427385274,458057953722]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7_18 : List (List Nat) := [[w7,w0,w3,w1,w2,w4],[w7,w0,w1,w2,w4],[w5,w0,w3,w1,w9,w2,w4],[w5,w0,w3,w9,w2,w4],[w0,w3,w9,w2,w4],[w5,w21,w0,w3,w2,w4],[w5,w0,w3,w1,w2,w36,w4],[w0,w3,w1,w2,w36,w4],[w5,w0,w3,w1,w31,w2,w4],[w32,w5,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7_18 : LevelN true s21_T 7 s21_d_7_18 := levelStep_fast (nl := 945) (nx := s21_x_6) (decHints s21_P 601 [10668501145149194772,1478310995135050804,2469175438774585156,12837514995222961988,2820624617170644769,1031224117615043243,5904469848686126107,5616475483516150244,12370011182845598491,16073415182547987370,5617144608554174467,3313159125173662779,17461003905850809187,13033165714552422989,12302340744996319668,4057168721638992570,3594534743524564770,6579181333934443299,16325616759915847922,4340357038902548241,8885025662049771275,809534276013782047,13118435662554511887,8121691328645821379,5617806087628617483,2784596319152497224,17357624265081524402,3027508695071138464,5617048439941479374,18353540514440679371,18108400960852965024,16098696363511106063,7762998909101388228,17429812382877831903,3148651599577871008,4345396142861775331,9093928438728882703,2525149682862896159,17429590599764598606,14186072914672986445,12817951465919155748,278974850981914592,17709524984690347563,15212593702440496205,15419585598475693407,2479317324375465510,13033173824042669279,5498322639345372661,3183807696041148898,6633282281205924831,18272475841407010015,4326741317962931277,8135227662652095499,2832521190175502103,9255038121524437983,14186185935517658992,3315825834589965819,661479592822620917,14048784821123221763,8102190078048268768,10902639138121391872,14554030860351172837,3691865113235230259,18358043433556112178,17730475186593259360,17443028176982734157,12735932381842601293,4326651948093715392,13818415006461332284,7453562321510556611,3662797713913922339,1423386229879325500,17559732587297232095,13900097424644132173,5224420831686614883,11880319366314226911,3673126060498392128,5616885512657487071,13619975474078297989,13884845107960476608,16192363564784201907,4337]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7_19 : List (List Nat) := [[w5,w0,w3,w1,w2,w24,w4],[w11,w5,w0,w3,w1,w2,w4],[w16,w5,w0,w3,w1,w2],[w5,w0,w3,w1,w2,w17,w4],[w114,w0,w3,w1,w2,w4],[w115,w0,w3,w1,w2,w4],[w11,w0,w3,w1,w31,w2,w4],[w0,w27,w3,w1,w31,w2,w4],[w98,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7_19 : LevelN true s21_T 7 s21_d_7_19 := levelStep_fast (nl := 945) (nx := s21_x_6) (decHints s21_P 561 [5616241310780652668,15975639575063032858,17930453954260127218,5616689459018860562,15339134221725860087,6580877623443672569,6050525990753476955,13779815627368783740,4326617886494028722,8605205569063154575,16131135188609466886,3446624864270487252,1289400645109210898,4340356677681472735,1042220835606421259,5095458923509703903,11880302942359418079,14186247477865272386,1583348478695570115,17778615797900558472,16075021411611023405,6898755913241770580,13473555529778770865,7232683125416291179,5617798866440119393,16072046240873111422,7702526869313120740,8421550184654348767,16097072666789601133,14186309100669630644,3310886657011801959,18288642943350463573,16130814273643326013,5617605357432863268,16492000596904005485,5746115929216523765,4465460730051304958,10727338252379152195,1967508596301966839,17983067802110833887,13996105723313948693,5617058443630420787,4467236041867452382,2387213412233645040,809800222344172767,3458287273224627423,4254559204494167536,3387534511396822539,7453509545489294272,3330748482793115875,1663814083848181785,16230463851375752415,16092366280995512117,6787451665107604212,16084920473164575203,1023712257745223217,9408832792341680354,5616677514446504450,2176894751663579743,17644917474780025311,9880323514356064087,5257072621148381663,11028834953055565023,17605897014364156739,17677460729207059697,5828890469343391565,617826644334273620,16096134909692010368,6124699775672471028,10684777881004887540,26446373028448563,16452868045096116468,5838318027170575313,10412340893290878838,1009056536553816208,6153374983375488775,16096132112615359455,5619033144197774932,17658717446539961340,135214574846979341]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7_20 : List (List Nat) := [[w0,w3,w1,w63,w2,w4],[w13,w0,w3,w1,w31,w2,w4],[w0,w116,w3,w1,w2,w4],[w88,w0,w3,w1,w2,w4],[w0,w3,w1,w2,w113,w4],[w0,w3,w1,w68,w2,w4],[w32,w0,w3,w1,w2,w24,w4],[w32,w16,w0,w3,w1,w2,w4],[w13,w32,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7_20 : LevelN true s21_T 7 s21_d_7_20 := levelStep_fast (nl := 945) (nx := s21_x_6) (decHints s21_P 533 [7053538882106118879,17465311602158886385,16128038920899213853,16100121303488357281,2275855058802258132,6698224096097834367,16397856465197593942,6940150347203822323,6913577443923729904,18020273614002516464,6088970002312949853,3473290203552233797,17436255365264072179,5619983120967155935,13310592060556548943,13312065313818339513,9660093157456541881,8504449116510657288,17320828731012903007,2585949223402922993,2381886531031064366,9368052934750999097,4747676307124411890,2440747184108078559,17771731200424402764,16420227578874282525,1814450617088874768,1765710254334476568,3759960425024132878,16087389196384657726,5706587688453226773,2158510509961385439,3311325905807335411,135973249712644024,4746554648489230638,3399712857591651825,16089119598899495937,1024936375815717185,6769719816328515129,16125188991802699857,17465344121230278931,15267192969801855325,16217303318047968759,8146893108409589600,17806657338157069972,16397856465437658948,17806652799239190633,6770142857181662776,9225712777142596800,9321875618387779412,1576072546157252911,17551536296617643595,5840988490732678418,16090523500332244820,6720520592624075285,16239406110941210484,17392327348576687429,1222404245438083829,11742086291356308703,6771637191433191695,18092331015791554578,6067014975604335197,3387848148689041733,17995827618970275315,9452927643051307357,13382646916693662472,16769521767830567352,15465962213616]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7_21 : List (List Nat) := [[w64,w0,w3,w1,w2,w24,w4],[w64,w0,w3,w1,w2,w4],[w65,w0,w3,w1,w2,w24,w4],[w65,w0,w3,w1,w2,w4],[w11,w0,w3,w1,w24,w4],[w0,w27,w3,w1,w2,w24,w4],[w170,w0,w3,w1,w2,w24,w4],[w28,w0,w3,w1,w2,w24,w4],[w0,w3,w1,w2,w67,w24,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7_21 : LevelN true s21_T 7 s21_d_7_21 := levelStep_fast (nl := 945) (nx := s21_x_6) (decHints s21_P 446 [616198397686744064,8950427011292454784,2729003276206202748,7088085309196394580,1013838214435561216,583518599467112472,9393929867292147998,17693849165322130705,6423785978417488221,17931021291570648444,5225316894118748765,2729040673426451853,2729036773329858820,16164510063211316571,875350895650271312,323993254025649648,3617114058928480798,2821239257100747410,2441019327175927263,2259423687043243822,3881923821053179384,9362991669228896080,6770969484690149599,65352791442857747,10439095729557399582,15640435961191874045,2159305458817299168,9359814068205117361,2161042684163253262,6768949126530916273,6007225990198190131,4626849750813897812,3167517080057818382,6178169392804717652,15435488683716133949,9225624148128259570,17885447220924092557,14005614325387963666,217172298397778149,17335302676099968782,16081689468310926365,3881894868782238517,3256898027387025356,3882053804275991296,17555840185897900254,17374655446798163834,18041665375417261841,4123347794808348433,17955591099330908973,6769865575544267613,2729037672906874867,9548772528367726599,11592034050252821765,16072792953057046537,16175854569337652021,0]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7_22 : List (List Nat) := [[w0,w3,w1,w2,w67,w4],[w214,w0,w3,w1,w2,w4],[w11,w0,w38,w3,w1,w2,w4],[w0,w38,w3,w1,w2,w4],[w11,w30,w0,w3,w1,w2,w4],[w30,w0,w3,w1,w2,w4],[w11,w0,w3,w1,w171,w2,w4],[w215,w0,w3,w1,w2,w4],[w11,w0,w3,w1,w2,w35,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7_22 : LevelN true s21_T 7 s21_d_7_22 := levelStep_fast (nl := 945) (nx := s21_x_6) (decHints s21_P 516 [11592058998774846175,11100808636318236153,2397567662259437599,16098055046915311071,8570384571250465184,6304060321660526336,17296532724965463400,11070093295385286145,13837141191964476982,1009472653863813239,17501146688609341441,17754280352373925203,14395226307113777725,2162261213210338663,5034881476585191366,6079279230028734212,452012551783186640,2162488543434110016,9531884339439394637,5034932655529346527,5556887844638554824,18252516129472110472,16095341846184395776,3270984567003161523,2533716966423537710,6769616255388820274,15321050168283001524,14149734254276051008,6769144844159614989,2613740351293246932,6768982671413342432,6768986041284751588,985351592541159668,13167228846780259848,4465428841107906038,16492153583032197195,16222389298778882049,17298468629325648256,16075342744223023237,16255248010675360085,17595086508326256897,5714135559978659661,12667218767522422596,17351020667045102837,1028473303664099396,17357032187134942724,14219516887513973789,5207393654756211402,6187805185650458696,16150436445856118455,3317185912106123280,18186624958823785579,13165743548980484925,13122928443471815782,452012726383480310,5693770245237327327,15123205256708296204,10763031732194528757,288298880724882655,7758591290657097800,7714112043989226975,992]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7_23 : List (List Nat) := [[w0,w3,w1,w2,w35,w4],[w11,w16,w0,w3,w1,w2,w4],[w11,w28,w0,w3,w1,w2,w4],[w11,w13,w0,w3,w1,w4],[w0,w27,w3,w70,w1,w2,w4],[w0,w3,w70,w1,w2,w4],[w79,w0,w27,w3,w1,w2,w4],[w79,w0,w3,w1,w2,w4],[w0,w27,w3,w1,w172,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7_23 : LevelN true s21_T 7 s21_d_7_23 := levelStep_fast (nl := 945) (nx := s21_x_6) (decHints s21_P 513 [18180822873847377396,26393736692880957,2041783383299659357,16088235416928826918,7747419514845744116,887037906450344007,7621484567147931088,7950506373474380643,3316531715429019655,6187748276012740436,6230524797184183874,12417638471036786143,17605776009486422229,1028479738154167613,6769807902783718725,4233572776027335702,16083266852278494707,11066183627880657749,13119814977681832643,14868035392633769590,12413158484281286138,10589849807039651317,1295862272749305864,1293155275204380975,7751522713538735886,65370394507403371,7340618933172308400,16110766647811587590,7137635102975980178,13128238634199114719,10736006326997873126,7738043917361623263,2838920392535847135,1685998887923475492,5288878854197632500,8393132866364350943,2287051521151789892,8503353986415214064,1019834593410433623,6770244286658068775,10108556639781909571,2893882869483726303,13628581258679820320,16986973191825810911,16088138713771314365,15263785279701534565,2252729989346558459,3334746057880270672,4674541137678713958,18106038265208758091,10480123866651903140,16249270036509831473,18135454937800339824,6770234111882644980,18427122895070032979,16119524292686754829,18137136969741628817,7340733655737412347,4412708902183120718,11228807798727013855,429225278879260148,17569075349185578820,2253873440272377410,358240]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7_24 : List (List Nat) := [[w0,w27,w3,w1,w2,w77,w4],[w0,w3,w1,w2,w77,w4],[w16,w0,w27,w3,w1,w2],[w0,w27,w3,w1,w2,w17,w4],[w16,w0,w66,w3,w1,w2,w4],[w0,w66,w3,w1,w2,w4],[w16,w49,w0,w3,w1,w2,w4],[w49,w0,w3,w1,w2,w4],[w16,w0,w3,w1,w127,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7_24 : LevelN true s21_T 7 s21_d_7_24 := levelStep_fast (nl := 945) (nx := s21_x_6) (decHints s21_P 472 [8493594721205509620,7448377866668883445,16461516405521379556,4989786085375733761,13636263348588016756,4120217890507342909,2827687930334811103,16146214398837044191,6770128463518318370,9255706751612613632,661471964615180400,3521670267224131843,6049143900656915447,1042880671049085040,1005680020002457061,12745111345233649467,6002734133023481331,4255336378872603103,18420249395652425183,3737714315988688840,16102338871877780212,16140223069344225397,619600026112204128,6769812059543819392,3420305776606920103,16127442304851178458,142941114699570687,13672087291550626863,17447478663934308399,16072874036848609117,6806591999427173749,13904334280296337887,7903051486497470172,17824668929929096557,1032535705491928669,1360862208305979933,9408637764290900594,2482172517662458370,10511222403829092575,17662374534710681433,16124309367559275789,18181277014647765393,6770529759661920192,6498232973665587911,17665472848116942303,15768359335089212189,3809825785986602710,17746537620913735129,5617816458575107510,10457764552251598222,16249270036509831473,16235780532771844465,16095326167314903055,1055438049483116721,15038046566371687125,6770506364334353834,6544631742548800983,5886731750656137645,15480989438772965647,6169454237287210486,6730160224401192052,1257179231674221]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7_25 : List (List Nat) := [[w16,w0,w3,w1,w2,w57,w4],[w0,w3,w1,w2,w57,w4],[w16,w0,w3,w1,w2,w17,w4],[w166,w0,w3,w1,w2,w4],[w167,w0,w3,w1,w2,w4],[w0,w58,w3,w1,w2,w4],[w107,w0,w3,w1,w2,w4],[w13,w0,w3,w1,w17,w4],[w0,w3,w1,w2,w76,w4],[w0,w139,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7_25 : LevelN true s21_T 7 s21_d_7_25 := levelStep_fast (nl := 945) (nx := s21_x_6) (decHints s21_P 608 [17358324722792095221,14988513214104692829,17712925475352370517,16110305993608374365,8391426212818762629,7302264462157197541,4890721819557132046,16950976649533001205,2513026584462864607,6851627967246704235,13072666040318579424,12744958866330148950,482413386799118005,6771354456172817198,16140153800075960072,617897856323485536,6769813159861998976,3420305785465302472,6770552858223682292,16069687370855575016,8493600144732117988,15769969469511892951,12514662213092221685,1013559949659402287,583559440850226709,17397810949344790929,1009089158144133469,2157228283997860833,4746517059040829243,17310462534656482800,4675388294994854941,650815378662372243,2420085734033467433,16370058942096810782,6770231711185444337,9646449946172448663,86095079153819199,8159944062025344020,896743121761656628,7574487714310321119,17171655349375169759,597082657808159203,10799428801965607177,17501883437362204210,10511338986732238349,5931614087380832006,601573839358275922,10799446462872181001,2157755416024637268,16079906712196153435,4485555402798135617,410354636741221893,6774985999694512607,16760550663754690057,9312868653568699888,2164183794716263391,11208204942640664623,212197194456895115,3399807663107735037,12889122846299065856,16077350683435679221,10799374861733987201,216126766229872422,4043653997965211389,17692775915324563200,3330128239256705373,18271233697845426233,2171829038706878727,1018990167428309987,2317147325408555557,16077350560082765856,2158180657633557137,137517560800776105]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7_26 : List (List Nat) := [[w165,w0,w3,w1,w2,w4],[w0,w3,w75,w1,w2,w4],[w0,w78,w3,w1,w2,w4],[w0,w3,w1,w2,w122,w4],[w13,w0,w51,w3,w1,w2,w4],[w0,w51,w3,w1,w2,w4],[w13,w80,w0,w3,w1,w2,w4],[w80,w0,w3,w1,w2,w4],[w13,w0,w3,w45,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7_26 : LevelN true s21_T 7 s21_d_7_26 := levelStep_fast (nl := 945) (nx := s21_x_6) (decHints s21_P 512 [3979268980845973731,1664387994558667063,3593712059358779671,17839284919862353725,16102934878158304093,16416498040767380785,17543224735317757425,6715394629558063901,3625769683632874207,3809991674900373278,17009528727504821756,16380123751179534559,14131720952888630868,9625167891487076837,16399142766019675397,16124045494937062897,4705208140689178304,16378487793845944642,15226105139079814641,17654638116398014943,3979244994205536285,5136716290786347319,6794865170834143559,2160955823822291423,7124646360653094736,14140736666809871858,2227014820160209379,2227018118745424355,9152690428258260195,16086304844801453582,13357096066824997525,17649845937159888368,16815867483903488224,12705745235858797279,17903928890611055032,1009227489877098746,2607058339088959202,588039860268180750,17651901788609586951,18086261637567153631,2017524012282810287,6769179559068168575,17401896864189182041,16068869790486347764,17429116778862094997,3052860118462892637,17856491360826206960,10036938009818905181,38131645094271899,16171051803745574758,1445115680589412336,1735863912736428825,4472602668410803992,3629329578841535631,17776234397098179247,48119645219028808,10352367617258729951,834818501199808756,16070433223578002911,16170438801706993061,16078481752391101424,6769231158202726309,10044749037294256266,8104376727482637211,17357008332405569671,59]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7_27 : List (List Nat) := [[w0,w3,w45,w1,w2,w4],[w13,w0,w47,w3,w1,w2,w4],[w0,w47,w3,w1,w2,w4],[w13,w0,w3,w1,w142,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7_27 : LevelN true s21_T 7 s21_d_7_27 := levelStep_fast (nl := 945) (nx := s21_x_6) (decHints s21_P 243 [2672082717004672501,7562040615488059023,17491834846241599967,16158441436792209211,3834132170758508624,6365934233428972949,17848291991100086103,17306192897014742888,118746210342207547,16166337101537060319,7417674928165117425,4466345835522553807,10016060813030383365,9759432911304235931,2157336500653492088,2599742553887662219,8349405377879470564,24802717787241982,8009637091303850463,8107768181115063814,208437118471799920,2157225043576480798,8027368089633996632,6769149237419736838,16184351498067374122,4746527966421889841,16112643385310427326,11952443030018850213,8108283305198820863,2157471093829962510,228]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_7 : List (List Nat) := ((((s21_d_7_0 ++ (s21_d_7_1 ++ s21_d_7_2)) ++ ((s21_d_7_3 ++ s21_d_7_4) ++ (s21_d_7_5 ++ s21_d_7_6))) ++ ((s21_d_7_7 ++ (s21_d_7_8 ++ s21_d_7_9)) ++ ((s21_d_7_10 ++ s21_d_7_11) ++ (s21_d_7_12 ++ s21_d_7_13)))) ++ (((s21_d_7_14 ++ (s21_d_7_15 ++ s21_d_7_16)) ++ ((s21_d_7_17 ++ s21_d_7_18) ++ (s21_d_7_19 ++ s21_d_7_20))) ++ ((s21_d_7_21 ++ (s21_d_7_22 ++ s21_d_7_23)) ++ ((s21_d_7_24 ++ s21_d_7_25) ++ (s21_d_7_26 ++ s21_d_7_27)))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s21_l_7_0 (LevelN_append s21_l_7_1 s21_l_7_2)) (LevelN_append (LevelN_append s21_l_7_3 s21_l_7_4) (LevelN_append s21_l_7_5 s21_l_7_6))) (LevelN_append (LevelN_append s21_l_7_7 (LevelN_append s21_l_7_8 s21_l_7_9)) (LevelN_append (LevelN_append s21_l_7_10 s21_l_7_11) (LevelN_append s21_l_7_12 s21_l_7_13)))) (LevelN_append (LevelN_append (LevelN_append s21_l_7_14 (LevelN_append s21_l_7_15 s21_l_7_16)) (LevelN_append (LevelN_append s21_l_7_17 s21_l_7_18) (LevelN_append s21_l_7_19 s21_l_7_20))) (LevelN_append (LevelN_append s21_l_7_21 (LevelN_append s21_l_7_22 s21_l_7_23)) (LevelN_append (LevelN_append s21_l_7_24 s21_l_7_25) (LevelN_append s21_l_7_26 s21_l_7_27)))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_x_7 := toC16 s21_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_n_7 : 251 = s21_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_8_0 : List (List Nat) := [[w15,w0,w3,w1,w2,w4],[w0,w3,w12,w1,w2,w4],[w6,w0,w3,w1,w2,w4],[w25,w0,w3,w1,w2,w4],[w0,w3,w1,w33,w2,w4],[w29,w0,w3,w1,w2,w4],[w0,w3,w1,w2,w20,w4],[w26,w0,w3,w1,w2,w4],[w18,w0,w3,w1,w2,w4],[w5,w0,w3,w1,w2,w4],[w0,w3,w1,w31,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_8_0 : LevelN true s21_T 8 s21_d_8_0 := levelStep_fast (nl := 251) (nx := s21_x_7) (decHints s21_P 760 [10512523304022021105,17897165925962035807,12368557519121281429,207042634975769791,15000923023113989626,17421036699845917327,12791332881295339883,2252664988710919962,12370060238065426246,7002523609997376180,8025971671070668319,15000920535455204344,17486336708371544719,5560558914572566499,17477384248216434930,2512823571052754376,14256414078870572368,16126250250809604952,17475331211921405218,2512870681443606278,12798992150183423482,13797776344588475383,11498799973047780574,4282801282214358866,3311046086580969265,3310536250132455235,13816789155044105587,17416314736590418303,11516599196494263699,11317773578974822164,17528818277084241137,16093225526632445361,4818765792386176578,11507259702062723575,12390128450134850007,16109984980427420383,17915181436868115010,5544642934360687661,373235006823365647,15217086583064937460,8498878733888910495,4810110712249752050,6864984325954162031,16109928177875029831,18162896313854850898,13906006748765020049,2202972643000931039,16080756537851588243,5971546508359576402,17712484699628056124,7491314694695038828,1024628191036269279,3977631606758335199,7124527443920220983,17357812144130952852,1024396151110580604,17898113281197284920,1526141592030778925,2093921622236410089,18234955175915623455,4751983500224290711,1050234349581366303,2864229938364546319,17431229220697088207,2374034664163829977,2198336366498247391,17327368627843730047,10893636245934370822,13199474635453395679,10389964933709746056,17442234588746052319,8277368233746032429,14407143023769562623,253010394277150952,397125218263839455,11495759050481085945,9430379823418372237,17409211611206921720,16778706766571611437,9430295722040504080,9430289689501773307,17431437641939665661,2202122637700509475,10583187742422667495,1410435001278775057,17877464176336121337,10362166013509720365,2085525061268609271,1742641623559525087,17883540081159708319,16139919173011605805,9435577766942472850,14927436036634874591,17955287196170268148,16076212335632491231,17952653094243136162,2856090539460090413,11736242749910675635,17834641311738244601,17699086002853639960,2404688688487478317,3310342431743356623,11736123277651926970,11736150218426166781,824544707822350527,2206041804169410023,1093017855783022067,16096141607731408374,16841824266915018898,17670768094835042609,10635595307225008941,17546968826038682446,429547528115153709,2066608223]) s21_cfg s21_l_7 s21_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_8_1 : List (List Nat) := [[w32,w0,w3,w1,w2,w4],[w0,w3,w1,w2,w24,w4],[w11,w0,w3,w1,w2,w4],[w0,w27,w3,w1,w2,w4],[w16,w0,w3,w1,w2,w4],[w0,w3,w1,w2,w17,w4],[w28,w0,w3,w1,w2,w4],[w13,w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_8_1 : LevelN true s21_T 8 s21_d_8_1 := levelStep_fast (nl := 251) (nx := s21_x_7) (decHints s21_P 484 [11181858309914095843,1025328536970932713,16090150765485035064,17523386434666164258,10583233709452773165,3524570482060759289,1099774740473528553,1095205315822149441,6143241938655973617,3429479910991024863,17297250845064109697,3310641466059911174,3311622730919632684,17431284281058078682,6049825434674674733,14042100701433110149,7795151715622268725,17853077195002666888,11253915430234917933,17346790419758790128,65544284669140796,16107567114707807737,17800314783051842498,17375695786152496429,3446993102866412649,7762285945468483721,3405762415388974955,5094713037535776393,10589855185834791647,6864843588019409631,9020137014243962362,3313962426512757471,3397667276340786276,8059242086871824116,3401407196428521079,17635302271155668116,16088945805166115885,8017747500803769522,18289926515404521079,15195140699041787714,17357681216433499646,17533408549274707834,6116696702074771874,3312233662289396447,7124592314359436625,16120403925146777073,11745285432646426242,5968078015972453877,17717969774981901047,18284439862174506402,9841243246013936685,3310958861993543887,3310197415991238526,16347840045124917515,3448963440912051768,9914743393133462256,4243199189760684777,16347835987062940383,16347800831340252732,17547035286127447614,13800982993803874093,17374639526992902654,10513391644229756717,15194982612346049310,16822045466629181939,3310694244392377968,5705484527410343983,8011329735650717168,10317174943881375216,2195939332566736784,3312752529254236024,16756708890030082965,16946473320491720305,9808409311338162315,209279836589056735]) s21_cfg s21_l_7 s21_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_8 : List (List Nat) := (s21_d_8_0 ++ s21_d_8_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_8 : LevelN true s21_T 8 s21_d_8 := (LevelN_append s21_l_8_0 s21_l_8_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_x_8 := toC16 s21_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_n_8 : 19 = s21_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_9 : List (List Nat) := [[w0,w3,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_9 : LevelN true s21_T 9 s21_d_9 := levelStep_fast (nl := 19) (nx := s21_x_8) (decHints s21_P 40 [2736468921146407231,8817911041975949407,11097678242133920759,207038051853020664,17976550415749674877,2079815787]) s21_cfg s21_l_8 s21_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_x_9 := toC16 s21_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_n_9 : 1 = s21_d_9.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 10 := lowSearch s21_B s21_l_9 (by decide +kernel)

def stop_T : Nat := 17363001389167424448
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,32,33),(1,4,6),(2,2,6),(3,0,8),(4,4,20),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,10,[5,2,4,1,3],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List SliceD := [(6148914691236517205,10,[5,2,4,1,3],false)]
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
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[13,21,25,39,42,46,48,50,62],[5,17,18,27,35,37,43,44,45,49,58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8192,2097152,33554432,549755813888,4398046511104,70368744177664,281474976710656,1125899906842624,4611686018427387904]
def stop_QM : List Nat := [32,131072,262144,134217728,34359738368,137438953472,8796093022208,17592186044416,35184372088832,562949953421312,288230376151711744]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 2047 9 11 2048 (ofL [36046397799139329,268566592]) (ofL [1152921504606846975,549755813887]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_10 : List (List Nat) := [[w0,w3,w1,w2,w4,w593]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [192480]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 1083742684542127167
def wit : Circuit := ⟨[⟨.or, [1,4]⟩, ⟨.not, [5]⟩, ⟨.and, [7,3]⟩, ⟨.and, [6,2]⟩, ⟨.or, [8,9]⟩, ⟨.and, [4,3]⟩, ⟨.or, [0,2]⟩, ⟨.or, [12,11]⟩, ⟨.not, [10]⟩, ⟨.or, [13,7]⟩, ⟨.and, [1,8]⟩, ⟨.and, [14,15]⟩, ⟨.or, [17,16]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 6) (p2 := 14) (p3 := 46) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127730__k13

theorem PEqualNP.Outside.V_meta_127730__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1083742684542127167 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1083742684542127167 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127730__k13.upper, PEqualNP.Outside.V_meta_127730__k13.lower⟩
