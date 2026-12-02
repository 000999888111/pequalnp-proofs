import PEqualNP.Defs
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

-- Adapted from open-goat/pequalnp-proofs PR 142829 by davidmacro (Apache-2.0).
namespace PEqualNP.Outside.V_meta_129301__k13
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
def WT : Nat := 0xffffffffff88ff88ffffffffeecceeccffffffffee00ee00ffffffffcc00cc00ffffffff44444444ffffffff00cc00ccffffccccffffccccffff8888ffff8888ffeeffeeffccffccffeeffeecceecceeffccffccff00ff00ffccffcc00cc00ccffc0ffc0ffc0ffc0ffaaffaa00000000ff77ff77ff00ff00ff77ff77aa00aa00ff55ff55aa00aa00ff33ff3333003300ff33ff3300000000ff22ff22ff22ff22ff0cff0cff0cff0cff00ff00ffccffccff00ff00dd00dd00feccfeccfeccfeccfdccfdccfdccfdccfa00fa00fa00fa00f8f8f8f8f8f8f8f8f7f0f7f0f7f0f7f0f5c4f5c4f5c4f5c4f4f4f4f4f4f4f4f4f444f444f444f444f300f300f300f300f0ccf0ccf0ccf0ccf0c0f0c0f0c0f0c0f030f030f030f030efccefccefccefcceeffeeffeecceecceeffeeff22002200eeff0000eecc0000eeeeeeeeee00ee00eeeeeeee00ee00eeeee0eee0eee0eee0eecceecceeeeeeeeeecceecc00000000ee44ee44ee44ee44ee0eee0eee0eee0eee00ee00eeeeeeeeeca0eca0eca0eca0ec00ec00ec00ec00e0eee0eee0eee0eeddccddccffccffccdd00dd00dd00dd00cffccffccffccffccfcecfcecfcecfcece0ace0ace0ace0ace00ce00ce00ce00ccffccff88008800ccff0000ffcc0000ccfeccfeccfeccfeccf0ccf0ccf0ccf0cceecceeeeeeeeeeccccccccff00ff00cccccccceecceecccccccccc00cc00cccc00cc0033003300c8c8c8c8c8c8c8c8c3f0c3f0c3f0c3f0c0c0c0c0c0c0c0c0bbeebbeebbeebbeebbbbbbbbbb00bb00bbbbbbbbaa00aa00bbb0bbb0bbb0bbb0bba0bba0bba0bba0bb33bb33aa00aa00bababababababababaaabaaabaaabaaab3a0b3a0b3a0b3a0b0b0b0b0b0b0b0b0af8caf8caf8caf8cae0cae0cae0cae0cabaaabaaabaaabaaaaffaaffaa00aa00aaffaaff00000000aaaaaaaaeecceeccaaaaaaaa00220022aaaa2222aaaa2222aa00aa00ccccccccaa00aa00aa22aa22aa00aa0088008800a8aaa8aaa8aaa8aaa0eca0eca0eca0ec99aa99aa99aa99aa8f888f888f888f888baa8baa8baa8baa8aaa8aaa8aaa8aaa88ff88ff8888888888aa88aaaa88aa8888aa88aa22aa22aa88a888a888a888a88822882288228822777777777700770077707770777077707722772277227722750075007500750074547454745474547350735073507350707070707070707066446644666666665f4c5f4c5f4c5f4c55f055f055f055f055555555ff00ff0055555555aa00aa0055555555550055004f444f444f444f444c4c4c4c4c4c4c4c44ff44ff4444444444f444f444f444f444ee44ee44ee44ee445444544454445444444444ff44ff4444444444eecceecc44444444ee44ee444444444444cc44cc3f003f003f003f003b0a3b0a3b0a3b0a33ff33ff0000000033f033f033f033f033bb33bb00aa00aa33333333ff00ff003333333300220022332033203320332033113311cceeccee330233023302330233003300cc00cc003232323232323232310031003100310030f030f030f030f023002300230023002222222222002200130013001300130011ff11ff0000000011331133000000000fcc0fcc0fcc0fcc0faa0faa0faa0faa0f0c0f0c0f0c0f0c0f080f080f080f080eee0eee0eee0eee0e0f0e0f0e0c0e0c0cae0cae0cae0cae0c0f0c0f0f0c0f0c0ace0ace0ace0ace0700070007000700033003300330033000ff00ffaaaaaaaa00ff00ffaa00aa0000ff00ff3300330000ff00ff00aa00aa00ee00eeeeeeeeee00ee00ee00cc00cc00cc00cccc00cc0000aa00aa22aa22aa003300332200220000220022aaaaaaaa0000cccc0000cccc00000000ffaaffaaffffffffbb00bb00ffffffff55005500ffddffddccccccccff8aff8aff8aff8aff55ff55cc44cc44ff54ff54ff54ff54ff44ff44ff44ff44ff44ff4444444444fc54fc54fc54fc54f0fcf0fcf0fcf0fceeeeeeeeeecceecceecceeccccccccccddffddff00000000ccffccffffccffccccffccffff00ff00ccffccffcc00cc00ccaaccaaccaaccaabbbbbbbbaa88aa88b0a0b0a0b0a0b0a0af00af00af00af00aaaaaaaa88aa88aaaa88aa88aaaaaaaaaa88aa8800000000aa22aa22aa22aa22aa00aa00ff00ff00a8fca8fca8fca8fc8888888888aa88aa7754775477547754775077507750775055ff55ff44cc44cc5510551055105510550055007700770054fc54fc54fc54fc44ff44ff00000000445544551100110033ff33ff3300330033223322332233222222222200000000220022002222222211001100110011000ff00ff00ff00ff00f0a0f0a0f0a0f0a0c0f00000f0f000000ff00ff33cc33cc00ff00ff0088008800fa00fa00fa00fa00cc00ccffccffcc00000000eecceeccffffffffcceecceeffffffff77007700ffff0000ffcc0000ffccffccddccddccffccffcc55445544ff00ff00ccccccccfcf0fcf0fcf0fcf0eeeeeeeecceecceedcdcdcdcdcdcdcdccf8acf8acf8acf8acc33cc33ff00ff00c0f0c0f0c0f0c0f0bbbbbbbb00000000bba8bba8bba8bba8b8a8b8a8b8a8b8a8ab00ab00ab00ab00aaeeaaeeaaeeaaeeaaccaaccaaccaaccaaaaaaaa22222222aa20aa20aa20aa20aa00aa000000000088ff88ff000000007530753075307530570057005700570055aa55aa55aa55aa55555555aaaaaaaa5550555055505550554455445544554444444444eeeeeeee44444444554455443311331100000000331033103310331033003300cccccccc30003000300030000f0f0f0f0f0c0f0c0b0a0b0a0b0a0b0a00ff00ffcccccccc007700770000000000000000aa88aa88ffa8ffa8ffa8ffa8ff50ff50ff50ff50ff0aff0aff0aff0aff000000ff000000f500f500f500f500f3f0f3f0f3f0f3f0eeeeeeee00000000dfccdfccdfccdfcccceeccee00000000cccccccc33003300aaaaaaaaaa88aa88aa00aa00aaaaaaaa8a8a8a8a8a8a8a8a88aa88aa888888887777777722002200775577550000000077447744554455445f005f005f005f0055445544ffccffcc33303330333033300c0c0c0c0c0c0c0c030003000300030000cc00cccccccccc00000000eeeeeeee00000000cceeccee0000000022222222ffffffff22002200ff88ff88ff88ff88ff00ff0033003300fca8fca8fca8fca8fafafafafafafafaddccddccddccddcccccccccceeeeeeee888888882222222255005500ff00ff0033003300ff00ff0000aa00aaaaaaaaaaffffffff88aa88aaffa0ffa0ffa0ffa0ff55ff5500000000ff33ff33ff00ff00ff00ff00aa00aa00f0a0f0a0f0a0f0a0cecececececececeaaaaaaaaeeeeeeee88bb88bbaaaaaaaa88888888aa88aa8833cc33cc33cc33cc00ee00ee00ee00eeffffffffaa88aa88ffffffff00aa00aaff00ff0055005500aaaaaaaa88888888aaaaaaaa00aa00aaaaa0aaa0aaa0aaa0555555551100110000ff00ffff00ff00003300333300330000000000aa00aa00ffffffff88888888fcecfcecfcecfcecf3f0f3f0f0f0f0f0ccfcccfcccfcccfc88aa88aaaaaaaaaa00fc00fc00fc00fcffffffffffccffccffffffffaaaaaaaaececececececececcc00cc00ff00ff00bb00bb00bb00bb0000ff00ff00cc00ccff30ff30ff30ff30fcccfcccfcccfccceeeeeeeeccccccccccff0000ffff000055ff55ff000000000f0f00000f0f0000ee00ee00ee00ee00ddffddffccccccccccffccff330033000a0a0a0a0a0a0a0a00000000ccccccccf0f00000f0f0000055775577000000005050505050505050220022002200220000cc00cc00cc00cc0033003300000000cfcccfcccfcccfcc333333332200220000f000f000f000f0cccccccc00000000eecceecceecceecc545454545454545433333333cccccccc2222222222222222ff00ff00cc00cc00cf00cf00cf00cf00888888888888888877777777000000003300330000000000fff0fff0fff0fff0cc00cc00cc00cc00555555550000000000000000ffccffccf000f000f000f000bbbbbbbbaaaaaaaaa0a0a0a0a0a0a0a0ffaaffaaffaaffaafc00fc00fc00fc00cceecceecceecceeffffffffaa00aa00ccccccccffccffccaaaaaaaaaa00aa00aaaaaaaa220022007700770077007700000000003300330000000000aaaaaaaa00aa00aa00aa00aa88aa88aa88aa88aabbaabbaabbaabbaaa8a8a8a8a8a8a8a84444444444444444eeeeeeeeeeeeeeeeaaaaaaaa000000000f000f000f000f00550055005500550088888888aaaaaaaa333333333300330000000000ff00ff00ffccffcc00000000ffffffffff00ff00ffccffccccccccccff00ff0000000000aa88aa88aa88aa88ffffffff33003300ccffccffcccccccc00ff00ff00000000aa00aa00aa00aa003030303030303030ccffccff00000000fcfcfcfcfcfcfcfc3333333300000000ffccffccffccffccffffffffcccccccc3300330033003300ffffffff00000000ffff0000ffff0000ff00ff00ff00ff00aaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0cccccccccccccccc
def sp : Nat → Nat → List Nat → List Nat
  | 0, _, r => r
  | n + 1, w, r => Nat.mod w 18446744073709551616 :: sp n (Nat.div w 18446744073709551616) r
def unW : List Nat → List Nat
  | [] => []
  | c :: cs => sp 64 c (unW cs)
def gW (i : Nat) : Nat := Nat.land (Nat.shiftRight WT (Nat.mul 64 i)) 18446744073709551615
def rdI : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, b :: r =>
    if Nat.blt b 8 then b :: rdI f r
    else if Nat.blt b 13 then
      match r with
      | x :: r => Nat.add (Nat.add 8 (Nat.mul 16 (Nat.sub b 8))) x :: rdI f r
      | [] => []
    else if Nat.blt b 15 then
      match r with
      | x :: y :: r => Nat.add (Nat.add 88 (Nat.mul 256 (Nat.sub b 13))) (Nat.add (Nat.mul 16 x) y) :: rdI f r
      | _ => []
    else
      match r with
      | x :: y :: z :: r => Nat.add (Nat.mul 256 x) (Nat.add (Nat.mul 16 y) z) :: rdI f r
      | _ => []
def frc {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (Nat.succ n)
def grS : Nat → Nat → List Nat → List Nat → List (List Nat)
  | 0, _, _, _ => []
  | _ + 1, _, [], _ => []
  | f + 1, 0, n :: r, _ => grS f n r []
  | f + 1, 1, i :: r, acc => frc (gW i) (fun w => (w :: acc) :: grS f 0 r [])
  | f + 1, c + 2, i :: r, acc => frc (gW i) (fun w => grS f (c + 1) r (w :: acc))
def dS (F : Nat) (c : List Nat) : List (List Nat) := grS F 0 (rdI F (unpack16 (unW c))) []
def rdH (pal : List (List Nat)) (prev nw : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 10 then
      let h := get16D pal b
      rdH pal h nw n bs (h :: acc)
    else if Nat.blt b 13 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 10 (Nat.add (Nat.mul 16 (Nat.sub b 10)) x))
        rdH pal h nw n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 13 then frc nw (fun v => rdH pal v (Nat.succ v) n bs (v :: acc))
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.blt r 14 then rdH pal prev nw n rest (pushRep prev (Nat.add r 2) acc)
        else
          match rest with
          | x :: y :: rest2 =>
            if Nat.beq r 14 then rdH pal prev nw n rest2 (pushRep prev (Nat.add 16 (Nat.add x (Nat.mul 16 y))) acc)
            else
              let h := get16D pal (Nat.add 58 (Nat.add x (Nat.mul 16 y)))
              rdH pal h nw n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
    else
      match bs with
      | x :: y :: z :: rest =>
        let h := Nat.add x (Nat.mul 16 (Nat.add y (Nat.mul 16 z)))
        if Nat.beq h 4095 then
          match rest with
          | a :: b :: c :: d :: e :: rest2 =>
            let h := Nat.add a (Nat.mul 16 (Nat.add b (Nat.mul 16 (Nat.add c (Nat.mul 16 (Nat.add d (Nat.mul 16 e)))))))
            rdH pal h nw n rest2 (h :: acc)
          | _ => acc.reverse
        else rdH pal h nw n rest (h :: acc)
      | _ => acc.reverse
def dH (P : List (List Nat)) (nw n : Nat) (c : List Nat) : List Nat := rdH P 0 nw n (unpack16 (unW c)) []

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
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 (ofL [5]) (ofL [15]) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_1 := dS 3 [0x202]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s0_P 0 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 2 := lowSearch s0_B s0_l_1 (by decide +kernel)

def s1_T : Nat := 1880844493789993498
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (3689348814741910323,2,[0,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(3689348814741910323,2,[0,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,8,16]
def s1_QM : List Nat := [1,4,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 31 3 5 32 (ofL [1057]) (ofL [32767]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_2 := dS 8 [0x4821324913]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s1_P 1 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := by decide +kernel
def s1_d_3 := dS 4 [0x2013]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (dH s1_P 1 4 [0xd00d]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 3182967604875373612
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (12297829382473034410,2,[1,2],false) := mkSlice (w := 1) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(12297829382473034410,2,[1,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32]
def s2_QM : List Nat := [1,2,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 31 3 5 32 (ofL [1057]) (ofL [32767]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_2 := dS 8 [0x4a0130b013]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s2_P 1 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := by decide +kernel
def s2_d_3 := dS 4 [0x2013]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (dH s2_P 1 4 [0xdd0]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 13599952493558414524
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (6148914691236517205,2,[1,2],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(6148914691236517205,2,[1,2],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,16,32,128]
def s3_QM : List Nat := [1,2,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 7 5 3 8 (ofL [4681]) (ofL [32767]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_2 := dS 8 [0xbb01359013]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s3_P 1 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := by decide +kernel
def s3_d_3 := dS 4 [0x2013]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (dH s3_P 1 4 [0xd0d0]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 434041037028460038
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (1085102592571150095,2,[0,1],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(1085102592571150095,2,[0,1],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4]
def s4_QM : List Nat := [1,8,16,32,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 63 2 6 64 (ofL [65]) (ofL [4095]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_3 := dS 4 [0x2013]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s4_P 1 2 [0x1e0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 13744632839234567870
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (6148914691236517205,2,[1,2],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(6148914691236517205,2,[1,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,16,32,128]
def s5_QM : List Nat := [1,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 3 6 2 4 (ofL [1365]) (ofL [4095]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_3 := dS 4 [0x2013]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s5_P 1 2 [0x1e0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 10272304543006887566
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,128]
def s6_QM : List Nat := [1,16,32,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3 := dS 4 [0x2013]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s6_P 0 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 3327647950551526958
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,32]
def s7_QM : List Nat := [1,16,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_2 := dS 4 [0x2013]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s7_P 0 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 164946853241684554
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s8_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (57421771435671756,2,[0,2],false) := mkSlice (w := 2) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(71777214294589695,4,[1,0,2],false),(57421771435671756,2,[0,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,6,9],[0,2,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,64,512]
def s8_QM : List Nat := [1,4,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 3 3 4095 4 12 4096 (ofL [68736258049]) (ofL [281474976710655]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2]]
def s8_d_3 := dS 25 [0xfbbb03496d20142afd13420191d49cd2134]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s8_P 3 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 5 = s8_d_3.length := by decide +kernel
def s8_d_4 := dS 24 [0xbb20135fb2013520112d354a20135]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 5) (nx := s8_x_3) (dH s8_P 3 10 [0x7fdd10d1dd0]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 4 = s8_d_4.length := by decide +kernel
def s8_d_5 := dS 5 [0x20134]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 4) (nx := s8_x_4) (dH s8_P 3 13 [0x1e17e00e12dddd1e0]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 644024573749102832
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (9838263505978427528,2,[2,3],false) := mkSlice (w := 3) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(9838263505978427528,2,[2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[4,5,6,7,11],[0,1,2,3,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [16,32,64,128,2048]
def s9_QM : List Nat := [1,2,4,8,256,512,1024,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1]]
def s9_d_4 := dS 5 [0x20134]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s9_P 2 4 [0x8e011]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 7318461065330714
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s10_B s4_B s4_L (by decide +kernel)
def s10_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16]
def s10_QM : List Nat := [1,4,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 8191 3 13 8192 (ofL [67117057]) (ofL [549755813887]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 := dS 5 [0x20134]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s10_P 1 2 [0x7e0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 461063047115834982
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s11_B s4_B s4_L (by decide +kernel)
def s11_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,5,6,9,10],[0,3,4,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,32,64,512,1024]
def s11_QM : List Nat := [1,8,16,128,256,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 := dS 5 [0x20134]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s11_P 1 2 [0x2e0]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 52918103087775932
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s12_B s4_B s4_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,4,5,7],[0,1,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,16,32,128]
def s12_QM : List Nat := [1,2,64,256,512,1024,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 := dS 5 [0x20134]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s12_P 1 2 [0x7e0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 772942080207620794
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,4,5,7,9,11],[0,2,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,16,32,128,512,2048]
def s13_QM : List Nat := [1,4,64,256,1024,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 := dS 5 [0x20134]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s13_P 0 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 9865848474609289450
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s14_B s6_B s6_L (by decide +kernel)
def s14_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,5,6,7,11,15],[0,2,4,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,32,64,128,2048,32768]
def s14_QM : List Nat := [1,4,16,256,512,1024,4096,8192,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 := dS 5 [0x20134]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s14_P 1 2 [0x3e0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 10005462193394059994
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (14355442858917939,2,[0,2],false) := mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false),(14355442858917939,2,[0,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,4,6,7,9,11,15],[0,2,5,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,16,64,128,512,2048,32768]
def s15_QM : List Nat := [1,4,32,256,1024,4096,8192,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 2 2 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1]]
def s15_d_4 := dS 5 [0x20134]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s15_P 2 3 [0x4e01]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 10082587513851775980
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (2459565876494606882,2,[2,3],false) := mkSlice (w := 1) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (361700864190383365,2,[1,3],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_7 : SliceProp true s16_R s16_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s16_B s7_B s7_L (by decide +kernel)
def s16_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false),(17361641481138401520,4,[0,1,3],false),(2459565876494606882,2,[2,3],false),(6148914691236517205,4,[1,2,3],false),(1085102592571150095,4,[0,1,3],false),(12297829382473034410,4,[1,2,3],false),(361700864190383365,2,[1,3],false),(18374966859414961920,3,[2,1,0],true)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_7
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(3,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(3,[(3,1,2)]),(4,[(3,0,2)]),(4,[(3,0,1)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,5,6,7,8,9,11,15],[0,1,4,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,32,64,128,256,512,2048,32768]
def s16_QM : List Nat := [1,2,16,1024,4096,8192,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 14 14 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[1,2,0,3,4,5,6,7,8,9,10,11,12,13,32,35],[53,23,37,39,40,55,79,81,174,182,193,194,15,20,24,25],[30,31,33,34,36,44,47,48,52,56,59,64,70,72,80,138],[140,179,181,202,203,207,221,238,239,252]]
def s16_d_2 := dS 15 [0x95d02a36983d2a3c930d2c930d33]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s16_P 14 0 []) s16_cfg (LevelN_nil true s16_T 1) rfl rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 4 = s16_d_2.length := by decide +kernel
def s16_d_3 := dS 372 [0x210d7b342070e343ad2034c2d27c3490d07c3429fd03467930d34797b134edd013434d890340ed013401d8913401d791345b29a7b401d8dd13401d7fd1344879308435d0ea3420ea39d490d0ea343dd0283485d03385d02834685d03489283084b7d0283474d2b283466902a495d028346902a084f4d6902a46983d28346902af3d46975d034202af3d4487928344822a084fc20ea462288c4b7d0134482b30846907c3495d0134690ea34e6d1920405d228346902d28342b1a2834191a283469030d346230d3469022d346255d1458030d3458022d3448e4d034e4d0283474d2283420ead3d4241d7c34283d2834202a91d427bcc34619cc14594a7b343fd013427b2c144822c084f0d62284da30d33c9a7d014c9051d3c901e3d4a7d0134c9051d34]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 4) (nx := s16_x_2) (dH s16_P 14 33 [0x160e1011fd1010fd11619116110a322b00ef0e13a0e1d61d]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 75 = s16_d_3.length := by decide +kernel
def s16_d_4_0 := dS 1063 [0x1359b6582155820d8d35255d0135582006d352ced01352b580283567d20283567d2013558051d3427d5801354858033a55802833a5e4d0134623b13529a3b1354823b3448203b35203b28352dd201352ded0135bb5802835238d028352081e13574d2013520283e3d52bd201352e5d13085580e5d135fb207c35fbd201355ad20135201f1e352050e135fb20ea356201b3d5201b3d08520132e354820b3d357bd201356201d3d548203d3d52041d6a354bd201352040e1359b241d135241d130852010e13520142e354a207b352fed01351ed20135fcd2013520c0e1354a202a3529194a0356194a015194a01085194a028356e2d2015e2d201085e2d2028352083d1359bd20135620191d52028391d52920cc350bd2013520b0e13562cc13529acc135190cc1355927b135acd2013559210d1357cd2013524fd0135201d1e3529594a0355901391d54aac013599ac01350b228308520a0e13527b4913520e0e135210d491352021e1359ad20135f0d29201529202c15202c1aa5f0d620156202c15202c1085f0d48203548202c35482493085482041d354833d04935f0d202835202c283520cc2835624928356904928354824928354858049355804928356cd0134fdd201356dd20135da051d345dd0134da013e3d5bbc90144adc92015c920102e529c92015c9201aa5c9013a4bbc90135c90133a5aad20142d52920142d5,0x48228308520ea2835202838c562b01352b013085482b0346906a3466901356901308548690345b291920519206aaa561989015255d01085619210854805d203505d20135196902835d7d202835481922835d7d201356202d135202d2834202d12835992006d357ad20135992b0283520e8d2835201e8d359929190159961901599481903599190283548201a35b2d21a13521a283421a12835201a28351901a1352060e342030d34cad201356268d015689013a5d6d6203562051d35268d013520d5d344820d5d354833d033a520d5d1352022d342022d28356902833a520122d354822833a5ecd20]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_0 : LevelN true s16_T 4 s16_d_4_0 := levelStep_fast (nl := 75) (nx := s16_x_3) (dH s16_P 14 367 [0x4ddb0d2002df20d181ddb1d110011066d1e60a063d00e6d600e67bbd693ab2ab102bf02bf0e10a02af14204d1004411d4411029f4880e07938b9aa4a68844aa0e8d898449987d9900026f14115a1d11013f1e11a1d16133e12a44e19b18a0e18a00d1100abd268068006d2e1618b16d4add6e611a1a17b113d1130e16101df110e26b120031031dd31200301664b01af112200101bf175b0a310a3201cfd11431d071a1ad0125b43343d2a0a0a4b0234112023ad03a3a7a0d0e1016f3301d13b122015f2015f66d100a83b9824188d188124883e94e1d61011f00efce12b010f1131e1d1a3111a1a30e1311d161e1331dd3d3]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_1 := dS 731 [0xb35292010d355cd010d1359dd010d135e6d2034c2d206a3590d06a34207c3aa56c4d0135690d0135a2d2b5d035627b13562ed01356bed013554d20a3d356217c356ddd013560fd01352989013589013aa56c989015a2d8901358901a3d35f6d890135297901355b79013579013aa57906a13534d679035648d7903579b5d0135a2d7901357901a3d3554d79013534d620356248d03589790135ab7901359b2962159b6891359b679135601d213529f7d01352965d013565d06a13520b1e135dad201356891308567913085890130857901308529a7b1355b2929a052000e135dbd2013590d9a013529a17c3529a6a108501d2134689013567901354889034486890354879034486790354862308548620ea54820ea085486208c548208c0854887d0344887d038c54835d0344835d038c520ea38c5484dd20354820339d533d20ea3548207b3548c2d203548c4d0344890d0344879013520ea3aa5620ea1520ea108562018c5fc202a35fc6202856202a285890283468902835790283467902835fc2028085202a280856228308562b028352b02830852b75d028352b028319d5275d028352028319d56902a3466902835690283085f4d6902835690283f3d5690cc283569202a352b69034f4d20283520283f3d55b202a352010d2835207c2835fc6201562012a589012835790128352012a085fc48203548202a3548622835,0x5b207]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4_1 : LevelN true s16_T 4 s16_d_4_1 := levelStep_fast (nl := 75) (nx := s16_x_3) (dH s16_P 53 287 [0x404bf057f058f771a057fd13a66861bb7056fd055f056f066054f66ddd12b70637a053f2da3131d6631312b3914c04ef1da17aca1d6d6dca1026f1611d61d04df04cfdd722311c3c04bf0d4110e604dd12e686113c16a113c622d6642416032f5e12a0e6047f6861047f42d412c6d11e066045f6006a42d0e64032f160e02203df991c6681d0e891c16a0e1dd11d802eb0c22d11ddbbad11ba07b0e10003df0c6cb03affb18ad0a068d0cbdd8010ad08ad66181036f0e1d0e1008201cf01d024184cb0663a36a16eb033f42eb4266d032f0]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4 : List (List Nat) := (s16_d_4_0 ++ s16_d_4_1)
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := (LevelN_append s16_l_4_0 s16_l_4_1)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 304 = s16_d_4.length := by decide +kernel
def s16_d_5_0 := dS 1132 [0xcd201352013f2e54820342919201365b1920136192013aa619206a1366192015619201361920108519201308648192035481920136192028351920128362002d135992920136996201369929a01369948203599b2d201369920283599201283699190135201a135d6d20342051d342920133a6206a133a627d2013562013a5620133a62013a085482033a54820133a6202833a52012833a6295820136582013aa6658201369b58201365820130865829a013648582035b2d582013658202835582012836580133a5203b1356bb20136bb2013086bb202835bb580135238d01352013e3d520e5d135fb206a35fb6201369bfb20136fb2013086fb29a0136fb482035201b3d352013d3d52041d13596d2013520122e35620112d3620112d30865bd20135482012d35294a203564a201369b4a201364a20130864a29a01364a202835194a0135e2d20135201391d520cc1352959201365b5920136592013aa659206a13699590135594a01352ac0135201309d52eed03420e1e34290b201360b2013aa60b6201360b20130860b4820350b2028350b20128360b1901352080e135201382e52920491365b2049136204913aa620496a136f0d20135202c1356204913620491308648204935482049136204928352049128365804913529da20136da2013aa6da0133a5bbda0135c92014c92013520142d4201342d51dd20342012e34,0x9b206a1369b6213520130852091e3420d8d34f7d013465d0134bad201308620a1e13086292013086206a13086621308562013086b4d20130869820130862929a01365b29a013629a013aa629a06a13629a130856201353bd20342006d344862035482030854820ea35482038c54833d20354821fd0352948203548203aa54862013648201308620ea13520138c5201c1e35201372e5202834fc202835202a28356202835202830852b028342b202835690283469202835fc201352012a355b202835206a2835620128362012830864822834482028352b01346901340]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_0 : LevelN true s16_T 5 s16_d_5_0 := levelStep_fast (nl := 304) (nx := s16_x_4) (dH s16_P 14 2484 [0x60553e026d20e5305e62d6608e600635070610e03e17160e032212e520606100244040033052f1a0c1a774047f04400d005040da04ef049f2044f043532cd4403532d204534cd77304df740532043f23d20d44ca8505000a0a04cf43c404245a200d2add2ad77533042f30e5050a53544dd4d1e3500522cd21e30e72e4571e4d772d74d73e370e303af3d4d77d440e25a5dd0e45a433d0e30a3e30a1e30c402d3520d2402d5324d553d002403a354042d0e9fb0e535533a39901df53d3a0a0a3d530a0a039f550e050e353e240041e25fb0e5d255d1e532204045e23e51e21e43e29e51e07e21e53e01e20431135310031130e15353ba53153530e160e1226611616112240142d6118182e181810041122653500440041e1332231e13535b50e34002e152525e3010404146e10e320e133113dbcb04d5502dd5542d35500d702ef53045d54d702df702af8a5577995540042332371e53dd554004bb02bf029fab3232552323dd9b135533553537daa5311d1d2d0e17b1e122d40424ad140044a3503311d1d400dd24a1e16b1d1e10e250044004d5327566dd3353d53221a3b00ef403520d253d002013f7403355d563e1d53012f010f6e17a011f1e30e030e5d30e1353e2d2e32e266dd61e20e3012f33d6d63e21e3d010f33d31e240041e22e3d3d7767e25e33e20404d7767e25e31e21e31e21e43e21e31e07e21e302e31e2,0x403031e1da1124e17c3d1320e327c0a3f120acf3523257c0e171e14c11d2e1d0e71086f110a2f2e165e1ea2a2a14d1ea2a2a40015354d0e1ea10a1f1e1d1181d00120e10abf2e1d531cad005400120aaf32234001d0e1dd15e50a4f04098f70a3f35116d53093f0a2f0e690e680e611260a0f3e648209ff23d0e60a1f0e8d89811d008228809ef09cf1e8653d0034004209dfd7d7dd3395532a3309bf07cf532552400477ddddd33d0e393e390e3095f7715e54e0d3e01e4094f771441d411e5080f6e501af50476047d7711507ff1e1233210010442e155be1d7733d13dd71d352322e74e10e72e1667e107ef0e1d1d1141415cd104045cd554358801010d1d3e15c2e107df11d11050d0404d531a4035355353d088f1207bf352523d6d35d35116d35207af2350e607ef667b112266079f078f3e683e6483532d0e68807df1d886b11d00828077f0e8653074f8d00340043355d56d5ddd530e1352254004ddd6dd67e3135506ffd5531d775206ef011074f03300e1073f4070f401e12006d5300137735506df3544114d553003206ffd21e503035e4d770e14d5500e71e57754bd771440e20e1d441140e5d5507e1044d557740005ff400435066f061f05ef3d3205cf403532d004d773065f7205bf4023d2d40055063f0060f0209a20e46e0dd05ef2d2d03e34e00e71e077d772d7d03e30dd77d229a0e02dd9a1e03e323e,0x1d30e2116161e21e41e23e41e06e2110a9f1085f3e03e2fc0e10e2fcd6d1d1d60fbf0f9f21b04dc422fc2d0e211616112aaec4040faf0f8f20b44dd02ec26616160e40f3f40f3f40c0f40f0f0e4dc202dddd161dd0e60f3f4d0e40bff46090f6026fd6d6209a244d480e4140e1616110663e141410e477001a44020d261104044d002d0100d06040eaf4001b40066d0e9f0e7f0404040420b04040e8f70e40eaf3e400d2dd40c0f020266067f413130e72e4270e40202d740bff57131370e65e05e20e13135e05e21313111e01e202218183e01e21e00e6f0e5f0dff00c4f2e00e6f24ac2811800e6f2e0d0e4f0def00c3f429c2000d6f00d0f1818dd0e2cc21b2110dcf0d5f29b22ac0042ccd8d1d1d8220409cddcc2d0e20b21818110dbf0d4fba21e0d1d100bcf0d1d10bc01e10110a7f1083f0e0bc02e1d1d101e123e0d0d0ad0a00b8f0d8d80bc00a8d80d660b0f86c8d010e00a88b8d8d811245a22e0770c9f70c4f1e072e0244235530e00ccf0020ccf2e00c8f0c5f42420c3f053530053f0d442e0424d2811471e01e42d2000bbf061814dd21b0bef0baf40044004dd04047d04040b0bdf0b9f1e0ea65c63e01e423e40d0dd2d20bcf01000b8f06264a2d4d481141e0d1d1d2e0be51e0d0d0ad0ad2e0be3441e2113e41e235535e45e25353110e2116161e21e423e40b7f0a4f052f40355330d53089ffa5376d2a35,0x40110f6111fd77088f22dd72e2103fd0e204047272e21313111e46e2116161e41e21e06e21171087f1e01e2d7767e25e31e2d77d9e25e51e270477040d40d104f227c72e2dd0e2fccc2dd7113110e7112109f402d2042d740dd401d104f2d4040020e7dd7272e270e2112240047733d55]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_1 := dS 159 [0x207b1355b2920352010d135c2d20135c4d013490d0134206a3aa52017c35296201365b62013662013aa66206a13662b5d0136a2d6201366201a3d3654d620136890134689013568920136f6d620136790134679013562790136ab6201369b2920136]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_1 : LevelN true s16_T 5 s16_d_5_1 := levelStep_fast (nl := 304) (nx := s16_x_4) (dH s16_P 280 338 [0x13df0422422ec0e02132f10afec4e0058f1313041f6a7109f0b7f7400d04413cf1a4139f04d42002440e2ac4770e4ac0e45d1313d303ff033f0138f77dc1e024421e022dc0031131e0135f7710edf2e00e510e02e11e0137f0134f77106f0ecf2e09e344d0400d04136f00d06fa702204d0e429c4412ef105f2e49c4131306cf466117f4012bf125f2132f4220066124f107f7dd108f0412af123f212ef4020266122f133f40611ffd0128f11ef0c8fddd44012ff127f11df4d611cf0e9fddd0d6d6102f910cf9100f690e3f0c7f6be3116f910ef90fff0e2fd096f996dd610cf10ef5119f101f8c096f21126f119f31d1bb0acf101f3dddd101f110bf10fef0ebf10e1f0c6f17e51e1115f110df10fdf0e0f11dd11dddd10bf10df3119f102f11dd113d1118f3d107bf102f17117f40113f112f10ff]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5 : List (List Nat) := (s16_d_5_0 ++ s16_d_5_1)
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := (LevelN_append s16_l_5_0 s16_l_5_1)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 205 = s16_d_5.length := by decide +kernel
def s16_d_6 := dS 154 [0x29201355b201352013aa5206a1356201359b20135201308529a01354820344820135b2d20135202834201283528fd01351920135992013520133a55820135bb20135fb2013520112d354a2013559201350b201352049135da20135]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 205) (nx := s16_x_5) (dH s16_P 14 987 [0xcdd22ea220a9f0a1f2098f08ef25d37573d080f07ff7069f7060f057f04ef045f03ff202bf01df2dddd1e2d5e2d22d41e2d03e211077f105ff104df103ef3e23250e2d2d207ef076f068f05ef202af01cf2d4d409cf08df6cd4d4d0e4d0e4d2d202208df06c02207df6067f64404cf0043f0e42601bf2d0e4d0e40e20e030e450e41e01e202e211075f105df1e01e2d0e2d0e2d02e230e251e0d0dd2d208df087f6c07cf074f066f05cfdd00dd2029f01af200d0e0d0e0d0e0d00e2d2d2440d0d1e02207bf073f065f05bfd052e0d030056f2e003df02aa5b21e43e20e022d0e2d0e2d41e2116161e43e23250e2dddddd1dd1dd1dd1072f7e503cf559a0e51e340e500e520e5d3e5d776d77dd6ddd6d7e3eb2e353340e300e320e3d6e3d502e5d545d77dd2e525dd1d71dd1dd12e53305af7e5015f3d6d6ddddd6ddd61e3d33055f5e34b3353340e300e320e3d3e31e4d1d1440d011e5d307e53b3d0e5d0e50e320e5d0e54e0d0ddddd2e01e307e3d0e3d0e353320e3d3e355d0e5d2e00e3d1d1d2e525d2e03e53e02e53d1e46dddd460d06d4e30e033033f2e3d0e3d0e353320e3d3e3dddd7e25d5e5d3232e2d0e2d0e2d41e2d02e20e522d6d6d2d2d62dd2d6e321e322d0e3d0e340e300e35330e2dddd55d551d551055145d2d2dd2dd23355131d313132e233232d6d67e20e3d33d2e32e232dd1e2dd1e2d41e2d02e21e31,0xd9f3e00d2f1b0b8f0b2f0a4f2e0086f079f06ef064f1e0042f0fb02efab7a42e020e0d0e030e050e0d3e40d1f770b1f440091f44085f7761e4ba65a602e420e4d0e430e452e45e00d4f00d2e0200d0f770b0f0a3f2e0d052e0d030084f77063f1e0036f02df9b016f1e4d0e02e4bc0b0b7f0aff440090f1e424d0e4083f606df64da3e43450e46a68b6dddd0c0f22fa8c220aaf0a2f2099f08ff2082f081f078f06bf06af062f058f4c2c041f2bb6b1e24d0d0d4d0bfffa8cd3dd5dd5dd3dd77dd8e21171061f1ca11c1e2d22d41e2d04e2d31e2d54e20d47074dd77dfa0adf8]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_x_6 := toC16 s16_d_6
theorem s16_n_6 : 26 = s16_d_6.length := by decide +kernel
def s16_d_7 := dS 5 [0x20134]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := levelStep_fast (nl := 26) (nx := s16_x_6) (dH s16_P 14 26 [0xdddddddddddddddddddddddddd]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 8 := lowSearch s16_B s16_l_7 (by decide +kernel)

def s17_T : Nat := 39970056587575438
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s17_B s6_B s6_L (by decide +kernel)
def s17_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,7],[0,4,5,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,128]
def s17_QM : List Nat := [1,16,32,64,256,512,1024,2048,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 4095 4 12 4096 (ofL [68736258049]) (ofL [281474976710655]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 := dS 5 [0x20134]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s17_P 1 2 [0x3e0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 786453085251308266
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,32,64,128,512,2048]
def s18_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 := dS 5 [0x20134]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s18_P 0 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 12609708415564820222
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192,32768]
def s19_QM : List Nat := [1,256,4096,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 15 12 4 16 (ofL [18764998447377]) (ofL [281474976710655]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 := dS 5 [0x20134]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s19_P 0 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 220430091187855360
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,12,13),(1,13,15),(2,9,13),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,6,[4,3,2,1],false) := mkSlice (w := 1) s20_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (3689348814741910323,5,[0,3,4,2],false) := mkSlice (w := 0) s20_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (12249977906276641280,4,[2,4,1],false) := mkSlice (w := 9) s20_B s4_B s4_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,6,[4,3,2,1],false),(3689348814741910323,5,[0,3,4,2],false),(12249977906276641280,4,[2,4,1],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[13,16,17,18,19,24,25],[0,1,2,3,4,5,6,7,8,9,10,11,12,14,15,20,21,22,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8192,65536,131072,262144,524288,16777216,33554432]
def s20_QM : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,16384,32768,1048576,2097152,4194304,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 3 3 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,1,2]]
def s20_d_6 := dS 6 [0x201345]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s20_P 3 5 [0x1aee023e1]) s20_cfg (LevelN_nil true s20_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T : Nat := 10055390956293450956
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (18374966859414961920,8,[0,1,2,4],false) := mkSlice (w := 8) s21_B s16_B s16_L (by decide +kernel)
def s21_Z : List SliceD := [(18374966859414961920,8,[0,1,2,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(3,0,2)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,6,7,10,11,13,14,15,16,17,19,23,24,25,27,31],[0,1,4,5,8,9,12,18,20,21,22,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,8,64,128,1024,2048,8192,16384,32768,65536,131072,524288,8388608,16777216,33554432,134217728,2147483648]
def s21_QM : List Nat := [1,2,16,32,256,512,4096,262144,1048576,2097152,4194304,67108864,268435456,536870912,1073741824]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 9 9 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8]]
def s21_d_8 := dS 6 [0x201345]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_8 : LevelN true s21_T 8 s21_d_8 := levelStep_fast (nl := 0) (nx := []) (dH s21_P 9 11 [0x18ee0118765432]) s21_cfg (LevelN_nil true s21_T 7) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 9 := lowSearch s21_B s21_l_8 (by decide +kernel)

def s22_T : Nat := 39125897945219276
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,16,20),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (6148914691236517205,5,[1,2,4,3],false) := mkSlice (w := 0) s22_B s10_B s10_L (by decide +kernel)
def s22_Z : List SliceD := [(6148914691236517205,5,[1,2,4,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,6,7,16,17,19,23],[0,1,4,5,8,9,10,11,12,13,14,15,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,64,128,65536,131072,524288,8388608]
def s22_QM : List Nat := [1,2,16,32,256,512,1024,2048,4096,8192,16384,32768,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_5 := dS 6 [0x201345]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s22_P 1 2 [0xde0]) s22_cfg (LevelN_nil true s22_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 614757618615324364
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (1085102592571150095,5,[1,0,3,4],false) := mkSlice (w := 0) s23_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (18374966859414961920,5,[0,1,4,2],false) := mkSlice (w := 8) s23_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (187647121205930,3,[1,3,2],false) := mkSlice (w := 1) s23_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (12297829382473034410,4,[1,4,3,2],false) := mkSlice (w := 1) s23_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (281470681808895,4,[1,0,3,2],false) := mkSlice (w := 0) s23_B s18_B s18_L (by decide +kernel)
def s23_Z : List SliceD := [(1085102592571150095,5,[1,0,3,4],false),(18374966859414961920,5,[0,1,4,2],false),(187647121205930,3,[1,3,2],false),(12297829382473034410,4,[1,4,3,2],false),(281470681808895,4,[1,0,3,2],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_4
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,6,7,9,10,11,19,23,27],[0,1,4,5,8,12,13,14,15,16,17,18,20,21,22,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,8,64,128,512,1024,2048,524288,8388608,134217728]
def s23_QM : List Nat := [1,2,16,32,256,4096,8192,16384,32768,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 5 5 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1,2,3,4]]
def s23_d_4 := dS 12 [0x6ed01345201343e5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s23_P 5 0 []) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 2 = s23_d_4.length := by decide +kernel
def s23_d_5 := dS 28 [0x89d2013462013453e60b201346da201346]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 2) (nx := s23_x_4) (dH s23_P 5 4 [0xd22d]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 4 = s23_d_5.length := by decide +kernel
def s23_d_6 := dS 6 [0x201345]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 4) (nx := s23_x_5) (dH s23_P 5 27 [0x1e11e012e02dd21e11e022341e11e03d3d]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T : Nat := 579572421884579340
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,2,6),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (1085102592571150095,8,[0,1,3,4],false) := mkSlice (w := 0) s24_B s16_B s16_L (by decide +kernel)
def s24_Z : List SliceD := [(1085102592571150095,8,[0,1,3,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,1,3)]),(0,[(3,0,1)]),(0,[(3,0,3)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,9,10,11,16,17,19,27],[0,1,4,5,6,7,8,12,13,14,15,18,20,21,22,23,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,8,512,1024,2048,65536,131072,524288,134217728]
def s24_QM : List Nat := [1,2,16,32,64,128,256,4096,8192,16384,32768,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 24 24 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[16,17,18,19,20,21,22,23]]
def s24_d_8 := dS 6 [0x201345]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_8 : LevelN true s24_T 8 s24_d_8 := levelStep_fast (nl := 0) (nx := []) (dH s24_P 24 29 [0xdacabaaaae09a8a7a446a335a4e24a3a2a1a0a984e1765]) s24_cfg (LevelN_nil true s24_T 7) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 9 := lowSearch s24_B s24_l_8 (by decide +kernel)

def s25_T : Nat := 17867036759787075396
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,16,20),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (17361641481138401520,4,[4,3,1,0],false) := mkSlice (w := 4) s25_B s19_B s19_L (by decide +kernel)
def s25_Z : List SliceD := [(17361641481138401520,4,[4,3,1,0],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,6,8,9,10,12,13,14,18,20,21,22,23,24,25,26,28,29,30,31],[0,1,3,4,5,7,11,15,16,17,19,27])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,64,256,512,1024,4096,8192,16384,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648]
def s25_QM : List Nat := [1,2,8,16,32,128,2048,32768,65536,131072,524288,134217728]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 := dS 6 [0x201345]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s25_P 1 1 [0x0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def stop_T : Nat := 579707314023222476
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,24,25),(1,0,2),(2,18,22),(3,17,25),(4,6,22),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (23925738098196565,5,[1,5,2,4],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (2459565876494606882,6,[5,4,3,2],false) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (2852170240,3,[1,4,2],false) := mkSlice (w := 9) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18374966859414961920,7,[0,1,2,4,5],false) := mkSlice (w := 8) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18446744069414584320,5,[0,1,2,3,4],true) := mkSlice (w := 32) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (16557098926080,3,[3,1,0],true) := mkSlice (w := 32) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (18446462603027742720,9,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (64424509455,4,[0,1,5],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (1085102592571150095,9,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (17361641481138401520,6,[0,1,3,4,5],false) := mkSlice (w := 4) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (67555025218437360,5,[0,1,5,4],false) := mkSlice (w := 4) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (16557098929935,5,[1,0,5,3],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (5787213827046133840,5,[1,3,5,4],false) := mkSlice (w := 4) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (17361641477096079360,4,[4,3,1,0],true) := mkSlice (w := 36) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (21474836485,2,[1,5],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (23925373025976320,4,[1,5,2],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (4278255360,4,[1,0,4,2],false) := mkSlice (w := 8) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (3689348814741910323,7,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (1085086035472220160,8,[0,1,3,5],false) := mkSlice (w := 16) stop_B s16_B s16_L (by decide +kernel)
def stop_Z : List SliceD := [(23925738098196565,5,[1,5,2,4],false),(2459565876494606882,6,[5,4,3,2],false),(2852170240,3,[1,4,2],false),(18374966859414961920,7,[0,1,2,4,5],false),(18446744069414584320,5,[0,1,2,3,4],true),(16557098926080,3,[3,1,0],true),(18446462603027742720,9,[0,1,2,3,5],false),(64424509455,4,[0,1,5],false),(1085102592571150095,9,[0,1,3,4,5],false),(17361641481138401520,6,[0,1,3,4,5],false),(67555025218437360,5,[0,1,5,4],false),(16557098929935,5,[1,0,5,3],false),(5787213827046133840,5,[1,3,5,4],false),(17361641477096079360,4,[4,3,1,0],true),(21474836485,2,[1,5],false),(23925373025976320,4,[1,5,2],false),(4278255360,4,[1,0,4,2],false),(3689348814741910323,7,[0,2,3,4,5],false),(1085086035472220160,8,[0,1,3,5],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[(0,0,2)]),(5,[]),(3,[(1,1,4)]),(1,[(3,0,2)]),(6,[(1,1,3)]),(7,[]),(8,[(1,1,2)]),(8,[(3,1,2),(1,4,5)]),(1,[(2,0,2),(3,0,2)]),(8,[(3,1,4),(2,0,5)]),(6,[(3,1,3),(2,4,5)]),(6,[(3,1,4),(2,0,5)]),(8,[(3,1,2),(2,4,5)]),(8,[(1,1,2),(0,0,5)]),(9,[]),(10,[]),(11,[]),(6,[(1,1,3),(0,0,5)]),(3,[(2,1,4)]),(6,[(3,1,3),(1,4,5)]),(8,[(3,1,2)]),(8,[(1,1,2),(0,4,5)]),(6,[(3,1,3),(1,1,4)]),(6,[(3,1,3)]),(6,[(1,1,3),(0,4,5)]),(6,[(0,0,1),(2,4,5)]),(6,[(1,1,3),(3,4,5)]),(8,[(0,0,1),(2,4,5)]),(8,[(1,2,4),(0,0,5)]),(8,[(0,0,1),(1,4,5)]),(8,[(1,1,4)]),(8,[(0,2,4),(1,1,5)]),(8,[(3,1,2),(0,4,5)]),(8,[(3,1,4),(1,0,5)]),(6,[(3,1,3),(3,1,4)]),(12,[]),(3,[(0,0,1)]),(8,[(1,1,2),(3,1,2)]),(6,[(1,3,4),(0,0,5)]),(6,[(0,3,4)]),(6,[(1,1,3),(3,1,3)]),(8,[(1,1,4),(0,2,5)]),(8,[(2,1,4),(2,2,5)]),(6,[(1,3,4)]),(8,[(3,1,4)]),(8,[(0,0,1),(2,2,5)]),(8,[(1,0,4),(0,2,5)]),(8,[(3,1,2),(3,4,5)]),(13,[]),(8,[(0,0,2),(1,4,5)]),(6,[(3,1,4),(1,0,5)]),(8,[(0,2,4)]),(6,[(0,0,3)]),(6,[(3,3,4)]),(8,[(1,1,2),(1,1,4)]),(14,[]),(6,[(0,0,1),(1,4,5)]),(8,[(1,1,4),(3,1,4)]),(8,[(3,0,1),(2,2,5)]),(9,[(3,1,2)]),(6,[(2,3,4)]),(8,[(0,0,4)]),(8,[(0,1,4),(2,2,5)]),(6,[(0,3,4),(1,1,5)]),(8,[(0,0,2),(2,4,5)]),(6,[(3,1,3),(1,4,5),(0,0,6)]),(6,[(0,0,4),(1,1,3)]),(6,[(1,1,3),(1,1,4)]),(8,[(1,1,2),(3,1,4)]),(8,[(1,1,2),(3,4,5)]),(8,[(3,1,2),(1,1,4)]),(6,[(1,1,4)]),(11,[(3,0,3)]),(6,[(3,1,4)]),(8,[(2,2,4)]),(6,[(3,1,3),(0,4,5)]),(8,[(3,1,2),(3,1,4)]),(8,[(1,2,4)]),(8,[(3,1,2),(2,0,5)]),(6,[(1,1,4),(3,1,4)]),(8,[]),(8,[(2,2,4),(1,1,5)]),(8,[(2,0,4)]),(6,[(2,0,4),(1,1,5)]),(8,[(0,0,4),(1,1,5)]),(8,[(3,2,4),(1,1,5)]),(6,[(3,3,4),(1,1,5)]),(6,[(0,0,4),(1,1,5)]),(8,[(0,0,4),(1,1,2)]),(6,[(1,1,3),(3,1,4)]),(8,[(3,2,4)]),(9,[(1,1,2)]),(6,[(0,1,4),(2,3,5)]),(6,[(3,0,1),(2,4,5)]),(8,[(1,2,4),(3,1,5)]),(6,[(0,0,4)]),(8,[(1,1,4),(0,0,5)]),(6,[(2,1,4),(2,3,5)]),(8,[(3,1,2),(0,4,5),(2,0,6)]),(6,[(0,0,3),(1,1,5)]),(6,[(0,0,3),(1,4,5)]),(8,[(1,1,2),(0,0,5),(0,4,5)]),(8,[(1,1,2),(0,2,4)]),(8,[(3,1,2),(1,2,4)]),(6,[(3,0,1),(2,3,5)]),(8,[(1,1,2),(0,0,5),(1,4,6)]),(6,[(3,1,3),(0,4,5),(1,2,6)]),(6,[(1,1,4),(0,3,5)]),(6,[(1,1,3),(0,0,5),(0,4,5)]),(8,[(2,0,4),(2,2,5)]),(8,[(3,1,2),(3,2,4)]),(15,[]),(7,[(3,0,1)]),(8,[(1,1,2),(0,0,5),(2,4,6)]),(6,[(0,0,1),(2,3,5)]),(8,[(1,0,4)]),(6,[(1,0,4)]),(8,[(3,1,4),(2,2,5)]),(8,[(3,1,2),(0,2,4)]),(6,[(1,0,4),(0,3,5)]),(8,[(0,0,1),(2,4,5),(2,0,6)]),(6,[(1,0,1)]),(6,[(2,0,4),(1,1,3)]),(6,[(2,3,4),(1,1,5)]),(6,[(0,0,4),(1,0,1),(3,5,6)]),(8,[(0,0,1)]),(8,[(3,0,1)]),(8,[(3,0,4)]),(8,[(1,0,1),(0,4,5)]),(8,[(3,0,1),(1,4,5)]),(8,[(3,0,1),(2,4,5)]),(6,[(1,3,4),(3,1,5)]),(8,[(2,2,4),(2,0,5)]),(16,[]),(6,[]),(6,[(1,1,3),(0,0,5),(1,4,6)]),(6,[(1,1,4),(0,0,5)]),(6,[(3,0,4)]),(6,[(0,0,3),(2,4,5)]),(8,[(2,0,4),(1,1,2)]),(8,[(3,1,2),(0,2,4),(1,1,6)]),(6,[(1,1,3),(0,3,4)]),(6,[(1,1,3),(2,3,4)]),(6,[(3,1,3),(1,3,4)]),(6,[(1,1,4),(0,3,4)]),(6,[(1,1,3),(3,1,4),(2,0,6)]),(6,[(2,0,1)]),(6,[(2,0,4)]),(8,[(0,1,4)]),(8,[(1,1,2),(3,0,5)]),(6,[(3,1,3),(3,4,5)]),(6,[(3,1,3),(0,3,4),(1,1,6)]),(8,[(2,0,2)]),(8,[(2,1,4)]),(8,[(1,0,1),(3,4,5)]),(8,[(2,0,1)]),(6,[(0,0,1),(2,4,5),(2,0,6)]),(8,[(1,1,2),(3,1,4),(2,0,6)]),(6,[(3,1,3),(0,4,5),(2,0,6)]),(6,[(3,1,4),(2,3,5)]),(6,[(2,3,4),(3,1,3),(2,4,6)]),(8,[(1,0,1),(0,0,4)]),(8,[(0,0,2),(3,4,5)]),(6,[(0,0,3),(3,3,4)]),(8,[(2,0,2),(1,1,5)]),(8,[(2,0,2),(2,4,5)]),(8,[(0,0,4),(2,2,5)]),(8,[(0,1,2),(1,4,5)]),(8,[(3,1,2),(2,2,4)]),(8,[(0,2,4),(2,2,4)]),(11,[(1,0,3)]),(8,[(0,0,2),(0,0,1),(2,4,6)]),(8,[(2,0,4),(0,0,1),(2,4,6)]),(8,[(3,1,2),(2,2,4),(1,1,6)]),(6,[(3,1,3),(3,1,4),(2,0,6)]),(8,[(1,0,1)]),(8,[(0,0,2),(0,4,5)]),(6,[(0,0,3),(1,1,3)]),(6,[(2,0,3),(2,4,5)]),(6,[(3,0,3),(2,4,5)]),(6,[(0,1,3),(2,4,5)]),(8,[(0,2,4),(2,0,5)]),(8,[(3,2,4),(2,0,5)]),(3,[(2,0,1)]),(6,[(0,0,1)]),(6,[(3,0,1)]),(6,[(2,3,4),(1,1,5),(0,0,6)]),(6,[(1,0,1),(0,0,4)]),(6,[(1,0,1),(0,4,5)]),(6,[(1,0,1),(3,4,5)]),(8,[(2,0,1),(3,4,5)]),(8,[(0,0,2),(0,0,4)]),(8,[(0,0,2),(0,2,4)]),(8,[(2,0,2),(0,2,4)]),(6,[(2,3,4),(3,3,4)]),(3,[(2,1,4),(2,0,5)]),(8,[(0,0,2)]),(6,[(1,1,3),(0,0,5),(2,4,6)]),(8,[(1,1,2),(3,1,2),(1,4,6)]),(6,[(1,1,3),(3,1,3),(1,4,6)]),(8,[(2,2,4),(3,1,2),(2,4,6)]),(8,[(3,0,2)]),(8,[(0,1,2)]),(8,[(2,1,2)]),(8,[(1,0,1),(0,2,5)]),(8,[(2,0,1),(0,2,5)]),(6,[(3,0,1),(0,0,3)]),(6,[(3,0,1),(2,0,4)]),(6,[(0,0,3),(3,0,4)]),(8,[(0,0,2),(3,1,2)]),(8,[(2,0,2),(3,1,2)]),(8,[(0,0,4),(3,1,2)]),(8,[(2,0,4),(3,1,2)]),(8,[(2,1,2),(2,4,5)]),(6,[(3,1,3),(3,3,4)]),(8,[(3,1,2),(0,0,5)]),(6,[(3,1,3),(0,0,4),(1,1,6)]),(10,[(0,0,2)]),(8,[(2,1,4),(1,0,5)]),(8,[(0,0,2),(1,1,5)]),(8,[(2,0,4),(1,1,5)]),(6,[(2,1,4),(1,0,5)]),(6,[(0,0,3),(0,0,1),(2,4,6)]),(6,[(2,0,4),(0,0,1),(2,4,6)]),(8,[(0,0,4),(1,0,4),(3,5,6)]),(8,[(0,0,1),(0,0,2)]),(8,[(0,0,1),(2,0,4)]),(8,[(2,0,1),(0,4,5)]),(8,[(1,0,2),(0,4,5)]),(6,[(2,0,3),(1,1,5)]),(8,[(2,0,2),(1,4,5)]),(8,[(3,0,4),(2,2,5)]),(6,[(0,1,3),(1,4,5)]),(8,[(0,1,4),(1,1,4)]),(8,[(0,2,4),(1,2,4)]),(6,[(0,3,4),(1,3,4)]),(6,[(3,1,3),(0,0,3),(1,1,6)]),(6,[(3,1,3),(2,0,5)]),(8,[(2,1,4),(2,0,5)]),(6,[(3,0,1),(2,3,5),(1,4,6)]),(8,[(3,0,1),(2,2,5),(2,4,6)]),(6,[(3,1,3),(2,3,4),(1,1,6)]),(6,[(0,1,4),(1,1,4),(3,5,6)]),(6,[(1,0,3)]),(6,[(3,0,1),(1,4,5)]),(8,[(3,0,2),(0,0,4)]),(8,[(0,0,4),(2,0,4)]),(6,[(0,0,4),(1,1,4)]),(8,[(2,1,4),(3,1,4)]),(8,[(3,1,2),(1,2,4),(0,0,6)]),(6,[(0,0,1),(2,3,5),(1,4,6)]),(8,[(0,0,4),(1,0,1),(3,5,6)]),(6,[(1,1,4),(1,1,3),(0,0,6)]),(6,[(2,0,3),(1,4,5)]),(8,[(1,0,4),(3,2,4)]),(6,[(2,0,4),(3,0,4)]),(8,[(3,0,4),(1,2,4)]),(8,[(3,0,4),(3,2,4)]),(8,[(1,1,2),(2,2,4)]),(6,[(2,1,3),(2,4,5)]),(8,[(1,1,4),(1,2,5)]),(8,[(0,2,4),(1,1,2),(0,0,6)]),(6,[(0,1,4)]),(6,[(1,1,3),(3,0,5)]),(6,[(2,1,4),(2,0,5)]),(8,[(0,0,1),(2,2,5),(2,4,6)]),(6,[(0,0,1),(2,3,5),(2,4,6)]),(8,[(1,1,2),(3,1,2),(2,4,6)]),(8,[(1,0,2)]),(6,[(2,1,4)]),(6,[(1,0,1),(1,3,4)]),(6,[(0,0,3),(1,1,4)]),(8,[(0,0,2),(3,2,4)]),(8,[(1,0,2),(3,4,5)]),(8,[(3,0,2),(1,4,5)]),(8,[(2,1,2),(1,4,5)]),(6,[(3,1,3),(0,3,4)]),(8,[(0,1,4),(1,2,4)]),(8,[(0,1,4),(3,2,4)]),(8,[(2,1,4),(3,2,4)]),(6,[(3,1,3),(1,1,3),(0,0,6)]),(6,[(0,3,4),(1,3,4),(3,5,6)]),(8,[(1,1,4),(0,2,4)]),(6,[(0,0,4),(1,0,4),(3,5,6)]),(6,[(2,0,3)]),(8,[(0,0,1),(1,2,5)]),(8,[(2,0,1),(0,0,4)]),(8,[(3,0,1),(1,2,5)]),(8,[(3,0,1),(0,2,4)]),(8,[(3,0,1),(3,2,4)]),(8,[(3,0,2),(2,4,5)]),(8,[(0,0,4),(1,0,4)]),(6,[(0,0,4),(1,0,4)]),(6,[(1,0,4),(1,3,4)]),(6,[(1,0,4),(3,3,4)]),(8,[(1,0,4),(3,2,5)]),(6,[(2,0,4),(2,3,5)]),(8,[(3,0,4),(0,2,4)]),(6,[(3,0,4),(1,3,4)]),(8,[(0,1,2),(2,4,5)]),(6,[(3,1,3),(2,3,4)]),(8,[(0,1,4),(1,2,5)]),(6,[(0,1,4),(1,1,4)]),(8,[(0,1,4),(0,2,4)]),(6,[(1,1,4),(1,3,4)]),(8,[(1,1,4),(3,2,5)]),(8,[(2,1,4),(1,2,5)]),(8,[(2,1,4),(0,2,4)]),(8,[(2,1,4),(1,2,4)]),(8,[(3,1,4),(0,2,4)]),(8,[(0,2,4),(2,1,5)]),(8,[(1,2,4),(3,0,5)]),(6,[(2,3,4),(2,0,5)]),(11,[(0,2,3)]),(8,[(3,0,1),(2,2,5),(1,4,6)]),(8,[(3,1,4),(1,1,2),(0,0,6)]),(8,[(1,1,4),(3,1,2),(2,4,6)]),(6,[(1,1,4),(3,1,3),(2,4,6)]),(8,[(1,0,1),(0,2,4)]),(6,[(1,0,1),(3,3,4)]),(6,[(3,0,1),(1,3,4)]),(6,[(0,0,3),(0,4,5)]),(6,[(0,0,3),(0,0,4)]),(8,[(0,0,2),(1,1,2)]),(6,[(0,0,3),(0,3,4)]),(6,[(2,0,3),(0,3,4)]),(6,[(3,0,3),(1,4,5)]),(6,[(0,0,4),(2,3,5)]),(8,[(0,0,4),(3,1,4)]),(6,[(3,0,4),(3,3,4)]),(6,[(2,1,3),(1,4,5)]),(8,[(1,1,4),(3,2,4)]),(6,[(1,1,4),(3,3,4)]),(6,[(1,1,4),(3,3,5)]),(6,[(2,1,4),(3,1,4)]),(6,[(2,1,4),(0,3,4)]),(6,[(2,1,4),(1,3,4)]),(6,[(3,1,4),(1,3,5)]),(8,[(3,1,4),(3,2,5)]),(8,[(3,1,4),(3,2,4)]),(6,[(0,3,4),(2,0,5)]),(8,[(2,2,4),(3,2,4)]),(6,[(3,3,4),(2,0,5)]),(6,[(0,0,1),(3,3,4),(1,5,6)]),(6,[(3,0,1),(1,3,4),(3,5,6)]),(8,[(1,1,4),(1,1,2),(0,0,6)]),(6,[(1,1,3),(3,1,3),(2,4,6)]),(8,[(3,1,4),(3,1,2),(2,4,6)]),(6,[(3,1,4),(3,1,3),(2,4,6)]),(8,[(3,1,2),(3,1,4),(2,0,6)]),(8,[(0,0,1),(1,2,4)]),(8,[(0,0,1),(3,2,4)]),(8,[(1,0,1),(3,2,4)]),(6,[(2,0,1),(0,4,5)]),(8,[(3,0,1),(0,0,2)]),(8,[(3,0,1),(2,0,4)]),(6,[(3,0,1),(3,3,4)]),(8,[(0,0,2),(3,0,4)]),(8,[(2,0,2),(1,1,4)]),(8,[(2,0,2),(3,1,4)]),(8,[(0,0,4),(1,1,4)]),(8,[(0,0,4),(3,2,4)]),(8,[(1,0,4),(0,2,4)]),(6,[(0,1,4),(1,3,4)]),(8,[(2,1,4),(2,2,4)]),(6,[(2,1,4),(3,3,4)]),(8,[(3,1,4),(0,0,5)]),(6,[(3,1,4),(3,3,5)]),(6,[(2,0,1),(0,3,5),(1,4,6)]),(8,[(1,1,2),(0,0,2),(1,4,6)]),(8,[(3,1,2),(0,0,2),(1,4,6)]),(6,[(3,1,3),(0,0,3),(1,4,6)]),(8,[(3,1,2),(0,0,4),(1,1,6)]),(8,[(2,0,4),(2,2,5),(1,1,6)]),(6,[(3,1,3),(1,1,3),(0,4,6)]),(8,[(3,1,2),(0,0,5),(1,4,6)]),(6,[(3,1,3),(0,0,5),(1,4,6)]),(8,[(3,1,2),(1,4,5),(3,0,6)]),(6,[(3,1,3),(1,4,5),(3,0,6)]),(6,[(3,0,1),(2,3,5),(2,4,6)]),(6,[(1,1,4),(1,1,3),(0,4,6)]),(6,[(3,1,4),(1,1,3),(0,4,6)]),(6,[(3,0,3)]),(6,[(0,1,3)]),(6,[(2,1,3)]),(6,[(0,0,1),(0,0,3)]),(6,[(0,0,1),(2,0,4)]),(6,[(0,0,1),(1,3,4)]),(6,[(1,0,1),(0,3,4)]),(6,[(1,0,1),(2,3,4)]),(6,[(2,0,1),(0,3,5)]),(6,[(2,0,1),(3,4,5)]),(8,[(3,0,1),(1,2,4)]),(6,[(0,0,3),(3,4,5)]),(6,[(0,0,3),(3,1,3)]),(8,[(0,0,2),(1,1,4)]),(8,[(0,0,2),(3,1,4)]),(6,[(0,0,3),(3,1,4)]),(6,[(2,0,3),(3,1,3)]),(6,[(2,0,3),(1,1,4)]),(6,[(0,0,4),(3,1,3)]),(6,[(0,0,4),(1,3,4)]),(6,[(1,0,4),(0,3,4)]),(8,[(1,0,4),(1,2,4)]),(6,[(2,0,4),(3,1,3)]),(6,[(2,0,4),(1,1,4)]),(8,[(2,0,4),(3,1,4)]),(6,[(2,0,4),(3,1,4)]),(6,[(3,1,3),(0,0,5)]),(8,[(0,1,4),(2,2,4)]),(6,[(0,1,4),(2,3,4)]),(6,[(0,1,4),(3,3,4)]),(6,[(1,1,4),(2,0,5)]),(8,[(1,1,4),(1,2,4)]),(6,[(1,1,4),(2,3,4)]),(6,[(1,1,4),(1,3,5)]),(6,[(1,1,4),(2,3,5)]),(8,[(3,1,4),(0,2,5)]),(6,[(3,1,4),(1,3,4)]),(8,[(3,1,4),(2,2,4)]),(6,[(3,1,4),(2,3,4)]),(6,[(0,3,4),(2,1,5)]),(6,[(0,3,4),(2,3,4)]),(8,[(3,2,4),(0,0,1),(2,2,6)]),(8,[(3,2,4),(0,0,1),(1,4,6)]),(8,[(0,0,1),(1,4,5),(3,2,6)]),(6,[(0,0,1),(1,3,4),(3,5,6)]),(6,[(1,0,1),(0,3,4),(2,5,6)]),(6,[(1,0,1),(1,3,4),(0,0,6)]),(6,[(1,0,1),(1,3,4),(0,5,6)]),(6,[(1,0,1),(3,3,4),(2,5,6)]),(8,[(2,0,1),(0,2,5),(1,4,6)]),(8,[(2,0,1),(0,2,5),(2,4,6)]),(6,[(3,0,1),(2,3,4),(1,5,6)]),(6,[(0,0,3),(1,1,5),(0,0,6)]),(6,[(1,1,3),(0,0,3),(1,4,6)]),(6,[(0,0,4),(1,0,4),(0,3,6)]),(8,[(3,2,4),(1,0,4),(0,2,6)]),(6,[(2,0,4),(1,1,5),(0,0,6)]),(8,[(3,0,4),(1,2,4),(0,0,6)]),(6,[(1,1,3),(0,0,5),(1,1,6)]),(8,[(3,1,2),(2,4,5),(2,2,6)]),(6,[(3,1,3),(1,3,4),(0,0,6)]),(6,[(3,1,3),(1,4,5),(2,4,5)]),(6,[(3,1,3),(1,1,4),(1,4,5)]),(6,[(3,1,4),(1,0,5),(2,3,5)]),(8,[(0,2,4),(3,1,4),(1,0,6)]),(6,[(2,3,4),(3,1,4),(1,0,6)]),(9,[(0,2,4)]),(11,[(2,2,3)]),(17,[(0,2,4),(1,1,5)]),(8,[(3,1,2),(0,0,1),(1,4,5),(0,0,7)]),(8,[(0,0,1),(2,2,5),(1,4,6)]),(6,[(0,0,4),(1,1,3),(3,5,6)]),(6,[(3,1,4),(3,1,3),(1,4,6)]),(6,[(0,0,1),(1,3,5)]),(6,[(0,0,1),(3,3,4)]),(6,[(1,0,1),(0,3,5)]),(6,[(2,0,1),(0,0,4)]),(6,[(2,0,1),(1,3,4)]),(6,[(3,0,1),(1,3,5)]),(6,[(1,0,3),(0,4,5)]),(6,[(3,0,3),(0,0,4)]),(6,[(0,0,4),(2,0,4)]),(6,[(0,0,4),(3,1,4)]),(8,[(0,0,4),(1,2,4)]),(6,[(0,0,4),(3,3,4)]),(6,[(1,0,4),(2,3,4)]),(6,[(1,0,4),(3,3,5)]),(8,[(2,0,4),(1,1,4)]),(6,[(2,0,4),(1,3,4)]),(6,[(3,0,4),(2,3,5)]),(6,[(0,1,4),(1,3,5)]),(6,[(0,1,4),(0,3,4)]),(8,[(1,1,4),(2,0,5)]),(8,[(1,1,4),(2,2,4)]),(8,[(1,1,4),(2,2,5)]),(6,[(2,1,4),(1,3,5)]),(6,[(3,1,4),(0,3,5)]),(8,[(3,1,4),(1,2,5)]),(6,[(3,1,4),(0,3,4)]),(8,[(3,1,4),(1,2,4)]),(6,[(3,1,4),(3,3,4)]),(6,[(1,3,4),(3,0,5)]),(6,[(1,3,4),(0,0,1),(2,3,6)]),(6,[(1,3,4),(0,0,1),(1,4,6)]),(6,[(0,0,1),(1,4,5),(1,3,6)]),(6,[(1,3,4),(0,0,1),(2,4,6)]),(6,[(0,0,1),(2,4,5),(1,3,6)]),(8,[(0,0,1),(0,0,2),(1,4,6)]),(6,[(0,0,1),(0,0,3),(1,4,6)]),(6,[(1,0,1),(0,3,5),(1,4,6)]),(6,[(1,3,4),(3,0,1),(2,3,6)]),(8,[(3,0,1),(0,0,2),(1,4,6)]),(8,[(3,0,1),(2,0,4),(2,2,6)]),(8,[(3,0,1),(3,2,4),(1,5,6)]),(6,[(3,0,1),(3,3,4),(1,1,6)]),(8,[(3,1,2),(0,0,2),(1,1,6)]),(6,[(0,0,3),(1,4,5),(0,0,6)]),(6,[(0,0,3),(1,4,5),(0,3,6)]),(6,[(0,0,3),(3,0,4),(3,3,4)]),(6,[(3,1,3),(2,0,3),(2,4,6)]),(8,[(2,0,2),(3,1,2),(2,4,6)]),(6,[(1,0,4),(1,3,4),(0,0,6)]),(6,[(1,3,4),(1,0,4),(0,3,6)]),(6,[(1,1,3),(3,1,3),(1,1,4)]),(8,[(1,1,2),(0,4,5),(3,4,5)]),(8,[(1,2,4),(3,1,2),(2,4,6)]),(8,[(3,1,2),(0,0,5),(2,4,5)]),(8,[(3,1,2),(2,0,5),(2,4,5)]),(6,[(3,1,4),(1,0,5),(1,3,5)]),(8,[(3,1,4),(1,0,5),(3,2,5)]),(6,[(1,3,4),(3,1,4),(1,0,6)]),(8,[(3,2,4),(3,1,4),(1,0,6)]),(9,[(3,2,4)]),(17,[(0,2,4),(2,3,5)]),(11,[(0,1,2)]),(6,[(2,0,4),(1,1,3),(3,5,6)]),(6,[(3,1,4),(1,1,3),(0,0,6)]),(8,[(1,1,4),(1,1,2),(0,4,6)]),(8,[(3,1,4),(1,1,2),(0,4,6)]),(8,[(2,0,1),(1,2,4)]),(8,[(2,0,1),(3,2,4)]),(6,[(2,0,1),(3,3,4)]),(8,[(3,0,1),(2,2,4)]),(8,[(2,0,4),(3,0,4)]),(8,[(2,0,4),(3,2,4)]),(6,[(2,0,4),(3,3,4)]),(8,[(3,0,4),(2,2,4)]),(8,[(2,2,4),(2,1,5)]),(6,[(3,3,4),(0,0,1),(1,4,6)]),(6,[(0,0,1),(1,4,5),(3,3,6)]),(8,[(3,2,4),(0,0,1),(2,4,6)]),(6,[(3,3,4),(0,0,1),(2,4,6)]),(8,[(0,0,1),(2,4,5),(3,2,6)]),(6,[(0,0,1),(2,4,5),(3,3,6)]),(8,[(1,0,1),(0,2,5),(2,4,6)]),(6,[(1,0,1),(2,3,4),(2,0,6)]),(8,[(1,0,1),(2,2,4),(2,5,6)]),(8,[(3,2,4),(3,0,1),(2,2,6)]),(6,[(2,0,4),(3,0,1),(2,4,6)]),(6,[(0,0,3),(3,0,1),(2,4,6)]),(6,[(3,0,1),(0,0,3),(1,4,6)]),(6,[(3,0,1),(0,0,3),(3,3,4)]),(8,[(3,0,1),(0,2,4),(1,5,6)]),(8,[(3,0,1),(1,2,4),(0,0,6)]),(6,[(3,0,1),(3,3,4),(1,5,6)]),(6,[(0,0,4),(0,0,3),(1,1,6)]),(8,[(0,0,2),(1,1,5),(0,4,6)]),(6,[(0,0,3),(3,4,5),(1,1,6)]),(6,[(0,0,3),(1,1,3),(0,4,6)]),(8,[(0,0,4),(1,1,2),(0,0,6)]),(6,[(0,3,4),(1,1,3),(0,0,6)]),(8,[(1,1,2),(3,1,2),(1,1,4)]),(8,[(1,1,2),(3,1,2),(3,1,4)]),(6,[(2,3,4),(1,1,3),(0,4,6)]),(8,[(1,1,2),(0,0,5),(3,1,6)]),(8,[(1,1,2),(0,0,5),(0,4,6)]),(6,[(1,3,4),(3,1,3),(2,4,6)]),(6,[(3,1,3),(0,0,5),(2,4,5)]),(6,[(3,1,3),(2,0,5),(2,4,5)]),(6,[(0,1,4),(2,3,4),(3,3,4)]),(8,[(0,1,4),(3,2,4),(1,1,6)]),(6,[(0,1,4),(3,3,4),(1,1,6)]),(6,[(3,1,4),(1,0,5),(0,3,5)]),(6,[(3,1,4),(1,0,5),(3,3,5)]),(6,[(0,3,4),(3,1,4),(1,0,6)]),(6,[(3,3,4),(3,1,4),(1,0,6)]),(6,[(3,1,4),(2,0,5),(2,4,6)]),(6,[(3,1,4),(2,3,5),(3,3,5)]),(8,[(0,2,4),(1,2,4),(0,0,6)]),(6,[(2,3,4),(1,1,5),(3,0,6)]),(6,[(3,0,1),(0,0,3),(3,3,4),(1,1,7)]),(6,[(1,1,3),(0,0,5),(0,4,5),(2,4,6)]),(6,[(0,1,4),(2,3,4),(3,3,4),(1,1,7)]),(3,[(0,0,1),(1,4,5)]),(12,[(3,1,2)]),(8,[(2,0,4),(1,1,2),(3,5,6)]),(1,[(1,0,2),(3,3,4)]),(1,[(1,0,2),(0,1,4)]),(18,[(3,1,3),(1,0,4),(0,2,4)]),(8,[(1,0,1),(1,2,4)]),(6,[(3,0,1),(0,3,4)]),(6,[(2,0,3),(3,1,4)]),(6,[(3,0,4),(0,3,4)]),(6,[(2,1,4),(2,3,4)]),(6,[(3,1,4),(0,0,5)]),(6,[(3,3,4),(0,0,1),(2,3,6)]),(8,[(0,0,1),(0,0,2),(3,2,4)]),(8,[(0,0,1),(1,2,4),(3,5,6)]),(8,[(0,0,1),(3,2,4),(1,5,6)]),(6,[(3,3,4),(1,0,1),(0,4,6)]),(6,[(3,3,4),(1,0,1),(3,4,6)]),(6,[(1,0,1),(3,3,4),(1,1,6)]),(6,[(2,0,1),(0,3,5),(2,4,6)]),(8,[(3,2,4),(2,0,1),(0,2,6)]),(8,[(3,0,1),(1,2,4),(3,5,6)]),(8,[(3,0,1),(3,2,4),(1,1,6)]),(6,[(0,0,4),(0,0,3),(1,4,6)]),(6,[(3,0,4),(0,0,3),(1,4,6)]),(6,[(1,1,4),(0,0,3),(1,4,6)]),(8,[(3,1,4),(0,0,2),(1,4,6)]),(8,[(1,1,2),(0,0,2),(2,4,6)]),(8,[(3,1,2),(0,0,2),(2,4,6)]),(6,[(3,1,3),(0,0,3),(2,4,6)]),(8,[(1,1,4),(0,0,2),(2,4,6)]),(6,[(1,1,4),(0,0,3),(2,4,6)]),(8,[(3,1,4),(0,0,2),(2,4,6)]),(8,[(0,0,2),(3,0,4),(3,2,4)]),(8,[(0,0,2),(3,1,2),(2,4,6)]),(8,[(0,0,2),(0,2,4),(1,1,6)]),(8,[(0,0,2),(3,2,4),(1,1,6)]),(6,[(0,0,3),(3,3,4),(1,1,6)]),(6,[(2,0,3),(3,1,3),(2,4,6)]),(8,[(2,0,2),(0,2,4),(1,1,6)]),(6,[(1,0,4),(0,3,4),(2,5,6)]),(6,[(1,0,4),(2,3,4),(2,0,6)]),(6,[(3,3,4),(1,0,4),(0,3,6)]),(6,[(1,1,3),(2,0,4),(2,3,6)]),(6,[(1,3,4),(2,0,4),(2,3,6)]),(6,[(2,0,4),(3,0,4),(3,3,4)]),(6,[(3,0,4),(1,3,4),(0,0,6)]),(8,[(3,1,2),(1,1,2),(0,0,6)]),(6,[(0,3,4),(0,0,1),(0,0,3),(1,6,7)]),(6,[(1,1,3),(3,1,3),(0,4,6)]),(8,[(3,1,2),(1,1,2),(0,4,6)]),(6,[(1,1,3),(1,1,4),(0,3,6)]),(6,[(1,1,3),(1,1,4),(0,5,6)]),(6,[(1,1,3),(0,4,5),(3,4,5)]),(6,[(1,3,4),(3,1,3),(0,4,6)]),(6,[(3,1,3),(2,4,5),(2,3,6)]),(8,[(3,1,2),(1,2,4),(3,5,6)]),(8,[(3,1,2),(1,1,4),(3,5,6)]),(6,[(3,1,3),(1,1,4),(3,5,6)]),(8,[(3,1,2),(0,0,5),(2,4,6)]),(6,[(3,1,3),(0,0,5),(2,4,6)]),(8,[(3,1,2),(0,4,5),(2,3,6)]),(6,[(0,1,4),(0,3,4),(1,1,6)]),(6,[(1,1,4),(0,3,4),(2,5,6)]),(8,[(3,2,4),(2,1,4),(1,0,6)]),(6,[(3,3,4),(2,1,4),(2,0,6)]),(8,[(3,1,4),(1,0,5),(0,2,5)]),(6,[(3,1,4),(2,0,5),(3,3,5)]),(6,[(3,3,4),(3,1,4),(2,0,6)]),(6,[(3,1,4),(0,3,4),(1,1,6)]),(6,[(3,1,4),(0,3,5),(1,3,5)]),(6,[(3,1,4),(3,3,4),(1,1,6)]),(8,[(2,2,4),(3,2,4),(1,1,6)]),(6,[(2,3,4),(3,3,4),(1,1,6)]),(6,[(1,0,1),(0,4,5),(3,3,4),(1,1,7)]),(8,[(3,1,2),(1,4,5),(2,4,5)]),(9,[(0,0,4)]),(8,[(0,0,4),(1,1,2),(3,5,6)]),(8,[(1,1,4),(1,1,2),(3,4,6)]),(6,[(1,1,4),(1,1,3),(3,4,6)]),(8,[(3,1,4),(1,1,2),(3,4,6)]),(6,[(3,1,4),(1,1,3),(3,4,6)]),(8,[(3,1,2),(2,0,5),(1,4,6)]),(6,[(3,1,3),(2,0,5),(1,4,6)]),(8,[(3,1,2),(2,0,5),(2,4,6)]),(6,[(3,1,3),(2,0,5),(2,4,6)]),(8,[(1,1,4),(3,1,4),(2,0,6)]),(6,[(1,1,4),(3,1,4),(2,0,6)]),(8,[(1,2,4),(0,0,5),(1,1,6)]),(10,[(3,0,1)]),(8,[(3,1,4),(1,1,2),(0,0,6),(1,5,7)]),(6,[(3,1,4),(1,1,3),(0,0,6),(1,5,7)]),(1,[(0,0,2),(1,3,4)]),(1,[(0,0,2),(2,1,4)]),(8,[(1,0,1),(2,2,4)]),(6,[(3,0,1),(2,3,4)]),(6,[(1,0,3),(3,4,5)]),(8,[(1,0,4),(2,2,4)]),(8,[(2,0,4),(1,2,4)]),(6,[(3,0,4),(2,3,4)]),(6,[(2,3,4),(2,1,5)]),(8,[(1,2,4),(0,0,1),(2,2,6)]),(8,[(1,2,4),(0,0,1),(1,4,6)]),(8,[(0,0,1),(1,4,5),(1,2,6)]),(8,[(1,2,4),(0,0,1),(2,4,6)]),(8,[(0,0,1),(2,4,5),(1,2,6)]),(6,[(0,0,1),(0,0,3),(3,3,4)]),(8,[(1,0,1),(0,2,5),(1,4,6)]),(6,[(1,0,1),(0,3,5),(2,4,6)]),(8,[(3,2,4),(1,0,1),(0,4,6)]),(8,[(3,2,4),(1,0,1),(3,4,6)]),(8,[(1,0,1),(0,2,4),(2,5,6)]),(8,[(1,0,1),(1,2,4),(0,0,6)]),(8,[(1,0,1),(1,2,4),(0,5,6)]),(6,[(1,0,1),(2,3,4),(2,5,6)]),(8,[(1,0,1),(3,2,4),(1,1,6)]),(8,[(1,0,1),(3,2,4),(2,5,6)]),(6,[(3,3,4),(2,0,1),(0,3,6)]),(8,[(1,2,4),(3,0,1),(2,2,6)]),(6,[(3,3,4),(3,0,1),(2,3,6)]),(6,[(3,0,1),(2,0,4),(2,3,6)]),(6,[(3,0,1),(0,3,4),(1,5,6)]),(6,[(3,0,1),(1,3,4),(0,0,6)]),(8,[(3,0,1),(2,2,4),(1,5,6)]),(8,[(0,0,2),(1,1,5),(0,0,6)]),(6,[(0,0,3),(1,1,5),(0,4,6)]),(8,[(0,0,2),(1,1,5),(1,4,6)]),(6,[(0,0,3),(1,1,5),(1,4,6)]),(8,[(0,0,4),(0,0,2),(1,4,6)]),(8,[(3,0,4),(0,0,2),(1,4,6)]),(8,[(0,0,2),(1,4,5),(0,0,6)]),(8,[(1,1,4),(0,0,2),(1,4,6)]),(6,[(3,1,4),(0,0,3),(1,4,6)]),(8,[(0,0,2),(1,4,5),(0,2,6)]),(6,[(1,1,3),(0,0,3),(2,4,6)]),(6,[(3,1,4),(0,0,3),(2,4,6)]),(6,[(0,0,3),(3,1,3),(2,4,6)]),(6,[(0,0,3),(0,3,4),(1,1,6)]),(6,[(2,0,3),(0,3,4),(1,1,6)]),(6,[(0,0,4),(1,1,3),(0,0,6)]),(8,[(1,0,4),(1,2,4),(0,0,6)]),(8,[(1,2,4),(1,0,4),(0,2,6)]),(8,[(1,0,4),(2,2,4),(2,0,6)]),(8,[(2,0,4),(1,1,5),(0,0,6)]),(9,[(3,0,4)]),(6,[(3,0,4),(2,0,4),(2,3,6)]),(6,[(2,0,4),(2,3,5),(1,1,6)]),(8,[(1,1,2),(2,0,4),(2,2,6)]),(8,[(1,2,4),(2,0,4),(2,2,6)]),(8,[(1,1,2),(3,1,2),(0,4,6)]),(6,[(1,1,3),(3,1,3),(3,1,4)]),(8,[(1,1,2),(1,1,4),(0,2,6)]),(8,[(1,1,2),(1,1,4),(0,5,6)]),(8,[(1,1,2),(0,0,5),(1,1,6)]),(6,[(1,1,3),(0,0,5),(3,1,6)]),(6,[(1,1,3),(0,0,5),(0,4,6)]),(8,[(1,2,4),(3,1,2),(0,4,6)]),(6,[(3,1,3),(1,3,4),(3,5,6)]),(6,[(3,1,3),(0,0,1),(1,3,4),(0,0,7)]),(6,[(3,1,3),(0,4,5),(1,4,5)]),(8,[(0,1,4),(0,2,4),(1,1,6)]),(6,[(3,3,4),(2,1,4),(1,0,6)]),(6,[(2,1,4),(3,1,4),(2,0,6)]),(8,[(3,1,4),(1,0,5),(1,2,5)]),(8,[(3,1,4),(1,0,5),(2,2,5)]),(8,[(1,2,4),(3,1,4),(1,0,6)]),(8,[(2,2,4),(3,1,4),(1,0,6)]),(8,[(3,1,4),(2,0,5),(3,2,5)]),(8,[(3,1,4),(0,2,4),(1,1,6)]),(6,[(3,1,4),(0,3,5),(1,2,6)]),(6,[(1,1,3),(2,4,5),(2,0,6)]),(8,[(3,1,4),(3,2,4),(1,1,6)]),(6,[(0,3,4),(0,0,1),(1,3,4),(0,0,7)]),(6,[(3,3,4),(2,3,4),(1,1,6)]),(8,[(1,0,1),(0,4,5),(3,2,4),(1,1,7)]),(18,[(0,0,2),(0,0,3),(1,1,2),(3,5,6)]),(18,[(0,0,3),(1,1,2),(0,0,5),(3,4,5)]),(18,[(2,0,3),(1,1,2),(0,0,5),(3,4,5)]),(10,[(0,0,1)]),(6,[(0,3,4),(1,3,4),(3,1,6),(3,5,7)]),(8,[(3,1,4),(3,1,2),(1,4,6)]),(8,[(3,1,2),(0,0,1),(2,0,4),(1,6,7)]),(8,[(0,0,4),(1,0,1),(3,4,6)]),(6,[(0,0,4),(1,0,1),(3,4,6)]),(8,[(3,2,4),(1,0,1),(0,2,6)]),(6,[(3,3,4),(1,0,1),(0,3,6)]),(8,[(1,2,4),(1,0,1),(0,4,6)]),(6,[(1,3,4),(1,0,1),(0,4,6)]),(8,[(1,2,4),(1,0,1),(3,4,6)]),(6,[(1,3,4),(1,0,1),(3,4,6)]),(8,[(1,0,1),(2,2,4),(2,0,6)]),(8,[(2,0,4),(3,0,1),(2,4,6)]),(8,[(0,0,2),(3,0,1),(2,4,6)]),(8,[(0,0,2),(3,0,1),(1,5,6)]),(6,[(0,0,3),(3,0,1),(1,5,6)]),(8,[(3,0,1),(0,0,2),(3,4,6)]),(6,[(3,0,1),(0,0,3),(3,4,6)]),(8,[(3,0,1),(0,0,2),(0,2,4)]),(6,[(3,0,1),(0,0,3),(0,3,4)]),(8,[(3,0,1),(0,0,2),(3,2,4)]),(8,[(2,0,4),(3,0,1),(1,5,6)]),(6,[(2,0,4),(3,0,1),(1,5,6)]),(8,[(3,0,1),(0,2,4),(2,0,6)]),(6,[(3,0,1),(0,3,4),(2,0,6)]),(8,[(3,0,1),(3,2,4),(2,0,6)]),(6,[(3,0,1),(3,3,4),(2,0,6)]),(8,[(0,0,4),(0,0,2),(1,1,6)]),(8,[(3,1,2),(0,0,1),(0,0,2),(1,1,7)]),(8,[(0,0,2),(1,1,5),(3,4,6)]),(6,[(0,0,3),(1,1,5),(3,4,6)]),(8,[(0,0,2),(1,1,5),(2,4,6)]),(6,[(0,0,3),(1,1,5),(2,4,6)]),(8,[(0,2,4),(0,0,2),(1,1,6)]),(6,[(0,3,4),(0,0,3),(1,1,6)]),(8,[(3,2,4),(0,0,2),(1,1,6)]),(6,[(3,3,4),(0,0,3),(1,1,6)]),(8,[(0,0,2),(0,4,5),(1,1,6)]),(6,[(0,0,3),(0,4,5),(1,1,6)]),(8,[(1,1,2),(0,0,2),(0,4,6)]),(6,[(1,1,3),(0,0,3),(0,4,6)]),(8,[(0,0,2),(1,4,5),(3,1,6)]),(6,[(0,0,3),(1,4,5),(3,1,6)]),(8,[(0,2,4),(0,0,2),(1,4,6)]),(6,[(0,3,4),(0,0,3),(1,4,6)]),(8,[(3,2,4),(0,0,2),(1,4,6)]),(6,[(3,3,4),(0,0,3),(1,4,6)]),(8,[(3,0,4),(0,0,2),(3,4,6)]),(6,[(3,0,4),(0,0,3),(3,4,6)]),(8,[(1,1,2),(0,0,2),(3,4,6)]),(6,[(1,1,3),(0,0,3),(3,4,6)]),(8,[(3,2,4),(0,0,2),(3,4,6)]),(6,[(3,3,4),(0,0,3),(3,4,6)]),(8,[(0,0,2),(2,4,5),(1,1,6)]),(6,[(0,0,3),(2,4,5),(1,1,6)]),(8,[(0,0,2),(0,0,4),(1,1,2)]),(6,[(0,0,3),(0,0,4),(1,1,3)]),(8,[(0,0,2),(0,0,4),(3,2,4)]),(6,[(0,0,3),(0,0,4),(3,3,4)]),(8,[(0,0,2),(3,0,4),(1,5,6)]),(6,[(0,0,3),(3,0,4),(1,5,6)]),(8,[(0,0,2),(3,0,4),(0,2,4)]),(6,[(0,0,3),(3,0,4),(0,3,4)]),(8,[(0,0,2),(1,1,2),(0,4,6)]),(8,[(0,0,2),(1,1,4),(3,5,6)]),(6,[(0,0,3),(1,1,4),(3,5,6)]),(8,[(0,0,2),(3,1,4),(1,5,6)]),(6,[(0,0,3),(3,1,4),(1,5,6)]),(8,[(0,0,2),(3,2,4),(1,5,6)]),(6,[(0,0,3),(3,3,4),(1,5,6)]),(8,[(1,1,4),(2,0,2),(1,1,6)]),(6,[(1,1,4),(2,0,3),(1,1,6)]),(8,[(2,0,2),(1,1,5),(0,4,6)]),(6,[(2,0,3),(1,1,5),(0,4,6)]),(8,[(2,0,2),(1,1,5),(1,4,6)]),(6,[(2,0,3),(1,1,5),(1,4,6)]),(8,[(2,0,2),(1,1,5),(3,4,6)]),(6,[(2,0,3),(1,1,5),(3,4,6)]),(8,[(2,0,2),(1,1,5),(2,4,6)]),(6,[(2,0,3),(1,1,5),(2,4,6)]),(8,[(0,2,4),(2,0,2),(1,1,6)]),(6,[(0,3,4),(2,0,3),(1,1,6)]),(8,[(3,1,2),(2,0,2),(1,4,6)]),(6,[(3,1,3),(2,0,3),(1,4,6)]),(8,[(1,1,4),(2,0,2),(1,4,6)]),(6,[(1,1,4),(2,0,3),(1,4,6)]),(8,[(3,1,4),(2,0,2),(1,4,6)]),(6,[(3,1,4),(2,0,3),(1,4,6)]),(8,[(2,0,2),(1,4,5),(3,1,6)]),(6,[(2,0,3),(1,4,5),(3,1,6)]),(8,[(0,2,4),(2,0,2),(1,4,6)]),(6,[(0,3,4),(2,0,3),(1,4,6)]),(8,[(3,1,2),(2,0,2),(2,4,6)]),(8,[(2,0,2),(2,4,5),(1,1,6)]),(6,[(2,0,3),(2,4,5),(1,1,6)]),(8,[(1,1,4),(2,0,2),(2,4,6)]),(6,[(1,1,4),(2,0,3),(2,4,6)]),(8,[(3,1,4),(2,0,2),(2,4,6)]),(6,[(3,1,4),(2,0,3),(2,4,6)]),(8,[(2,0,2),(1,1,4),(3,5,6)]),(6,[(2,0,3),(1,1,4),(3,5,6)]),(8,[(2,0,2),(3,1,4),(1,5,6)]),(6,[(2,0,3),(3,1,4),(1,5,6)]),(8,[(0,0,4),(3,0,2),(1,4,6)]),(6,[(0,0,4),(3,0,3),(1,4,6)]),(8,[(0,0,4),(2,0,4),(1,1,6)]),(6,[(0,0,4),(2,0,4),(1,1,6)]),(8,[(0,0,4),(2,0,4),(1,1,2)]),(6,[(0,0,4),(2,0,4),(1,1,3)]),(8,[(3,1,2),(0,0,1),(0,0,4),(1,1,7)]),(8,[(3,1,4),(0,0,4),(1,1,6)]),(6,[(3,1,4),(0,0,4),(1,1,6)]),(8,[(0,0,4),(2,2,5),(1,1,6)]),(6,[(0,0,4),(2,3,5),(1,1,6)]),(8,[(1,1,2),(0,0,4),(2,2,6)]),(6,[(1,1,3),(0,0,4),(2,3,6)]),(8,[(3,2,4),(0,0,4),(2,2,6)]),(6,[(3,3,4),(0,0,4),(2,3,6)]),(8,[(1,1,2),(0,0,4),(0,5,6)]),(6,[(1,1,3),(0,0,4),(0,5,6)]),(8,[(0,0,4),(1,2,4),(3,5,6)]),(6,[(0,0,4),(1,3,4),(3,5,6)]),(8,[(1,0,4),(0,2,4),(2,5,6)]),(8,[(1,0,4),(2,2,4),(3,2,4)]),(6,[(1,0,4),(2,3,4),(3,3,4)]),(8,[(1,1,4),(2,0,4),(1,1,6)]),(6,[(1,1,4),(2,0,4),(1,1,6)]),(8,[(3,0,4),(2,0,4),(2,2,6)]),(8,[(2,0,4),(3,0,4),(1,5,6)]),(6,[(2,0,4),(3,0,4),(1,5,6)]),(8,[(2,0,4),(3,0,4),(1,2,4)]),(6,[(2,0,4),(3,0,4),(1,3,4)]),(8,[(2,0,4),(3,0,4),(3,2,4)]),(8,[(1,1,2),(2,0,4),(0,5,6)]),(6,[(1,1,3),(2,0,4),(0,5,6)]),(8,[(2,0,4),(1,1,2),(0,0,6)]),(6,[(2,0,4),(1,1,3),(0,0,6)]),(8,[(3,2,4),(3,0,4),(2,2,6)]),(6,[(3,3,4),(3,0,4),(2,3,6)]),(8,[(3,0,4),(0,2,4),(2,0,6)]),(6,[(3,0,4),(0,3,4),(2,0,6)]),(8,[(3,0,4),(2,2,4),(3,2,4)]),(6,[(3,0,4),(2,3,4),(3,3,4)]),(8,[(3,0,4),(3,2,4),(2,0,6)]),(6,[(3,0,4),(3,3,4),(2,0,6)]),(8,[(3,1,2),(0,0,1),(0,0,2),(1,6,7)]),(8,[(1,1,2),(3,1,2),(3,4,6)]),(6,[(1,1,3),(3,1,3),(3,4,6)]),(8,[(3,1,2),(1,1,2),(3,4,6)]),(6,[(3,1,3),(1,1,3),(3,4,6)]),(8,[(1,1,2),(3,1,4),(2,2,6)]),(6,[(1,1,3),(3,1,4),(2,3,6)]),(8,[(1,1,2),(0,2,4),(2,0,6)]),(6,[(1,1,3),(0,3,4),(2,0,6)]),(8,[(0,2,4),(1,1,2),(3,5,6)]),(6,[(0,3,4),(1,1,3),(3,5,6)]),(8,[(0,2,4),(1,1,2),(3,4,6)]),(6,[(0,3,4),(1,1,3),(3,4,6)]),(8,[(1,1,2),(2,2,4),(2,0,6)]),(6,[(1,1,3),(2,3,4),(2,0,6)]),(8,[(1,1,2),(3,1,4),(2,5,6)]),(6,[(1,1,3),(3,1,4),(2,5,6)]),(8,[(2,2,4),(1,1,2),(3,5,6)]),(6,[(2,3,4),(1,1,3),(3,5,6)]),(8,[(2,2,4),(1,1,2),(0,4,6)]),(8,[(1,1,2),(0,0,5),(3,4,6)]),(6,[(1,1,3),(0,0,5),(3,4,6)]),(8,[(1,1,2),(1,1,4),(3,1,4)]),(6,[(1,1,3),(1,1,4),(3,1,4)]),(8,[(1,1,2),(0,4,5),(2,0,6)]),(6,[(1,1,3),(0,4,5),(2,0,6)]),(8,[(1,1,2),(3,4,5),(2,0,6)]),(6,[(1,1,3),(3,4,5),(2,0,6)]),(8,[(3,2,4),(3,1,2),(2,0,6)]),(6,[(3,3,4),(3,1,3),(2,0,6)]),(8,[(3,1,2),(3,1,4),(1,5,6)]),(6,[(3,1,3),(3,1,4),(1,5,6)]),(8,[(3,1,2),(3,2,4),(1,5,6)]),(6,[(3,1,3),(3,3,4),(1,5,6)]),(8,[(3,1,2),(0,4,5),(1,4,5)]),(8,[(3,1,2),(1,1,4),(1,4,5)]),(8,[(3,1,2),(1,1,4),(3,1,4)]),(6,[(3,1,3),(1,1,4),(3,1,4)]),(8,[(0,1,4),(1,1,4),(0,2,4)]),(6,[(0,1,4),(1,1,4),(0,3,4)]),(8,[(0,1,4),(1,2,4),(0,0,6)]),(6,[(0,1,4),(1,3,4),(0,0,6)]),(8,[(0,1,4),(1,2,4),(3,5,6)]),(6,[(0,1,4),(1,3,4),(3,5,6)]),(8,[(0,1,4),(2,2,4),(1,5,6)]),(6,[(0,1,4),(2,3,4),(1,5,6)]),(8,[(0,1,4),(2,2,4),(3,2,4)]),(8,[(1,1,4),(3,1,4),(1,0,6)]),(6,[(1,1,4),(3,1,4),(1,0,6)]),(8,[(1,1,4),(0,2,4),(2,5,6)]),(8,[(1,1,4),(3,2,4),(2,5,6)]),(6,[(1,1,4),(3,3,4),(2,5,6)]),(8,[(0,2,4),(2,1,4),(1,0,6)]),(6,[(0,3,4),(2,1,4),(1,0,6)]),(8,[(3,2,4),(2,1,4),(2,0,6)]),(8,[(3,1,4),(2,1,4),(1,5,6)]),(6,[(3,1,4),(2,1,4),(1,5,6)]),(8,[(2,1,4),(3,1,4),(2,0,6)]),(8,[(3,1,4),(2,0,5),(1,2,5)]),(6,[(3,1,4),(2,0,5),(1,3,5)]),(8,[(3,1,4),(2,0,5),(2,4,6)]),(8,[(1,2,4),(3,1,4),(2,0,6)]),(6,[(1,3,4),(3,1,4),(2,0,6)]),(8,[(3,2,4),(3,1,4),(2,0,6)]),(8,[(3,1,4),(0,2,5),(2,0,6)]),(6,[(3,1,4),(0,3,5),(2,0,6)]),(8,[(3,1,4),(0,2,5),(2,3,6)]),(8,[(3,1,4),(0,2,5),(1,2,5)]),(8,[(3,1,4),(3,2,5),(2,0,6)]),(6,[(3,1,4),(3,3,5),(2,0,6)]),(8,[(3,1,4),(2,2,5),(3,2,5)]),(8,[(3,1,4),(1,2,4),(0,0,6)]),(6,[(3,1,4),(1,3,4),(0,0,6)]),(8,[(0,2,4),(2,0,5),(1,1,6)]),(8,[(1,2,4),(0,2,4),(1,1,6)]),(6,[(1,3,4),(0,3,4),(1,1,6)]),(6,[(0,3,4),(1,3,4),(0,0,6)]),(8,[(0,2,4),(1,2,4),(3,1,6)]),(6,[(0,3,4),(1,3,4),(3,1,6)]),(8,[(1,2,4),(0,0,5),(2,1,6)]),(8,[(2,2,4),(2,0,5),(1,1,6)]),(8,[(3,2,4),(2,2,4),(2,0,6)]),(8,[(3,2,4),(2,2,4),(1,1,6)]),(8,[(3,2,4),(2,0,5),(1,1,6)]),(8,[(0,0,1),(2,4,5),(0,0,2),(1,4,7)]),(8,[(0,0,2),(3,2,4),(0,0,1),(2,4,7)]),(8,[(0,0,2),(0,0,1),(2,4,6),(3,2,7)]),(8,[(0,0,1),(2,4,5),(0,0,2),(1,6,7)]),(8,[(0,0,1),(0,0,2),(1,4,6),(3,5,7)]),(8,[(3,0,1),(0,0,2),(1,4,6),(3,5,7)]),(6,[(3,0,1),(0,0,3),(1,4,6),(3,5,7)]),(8,[(3,0,1),(0,0,2),(3,2,4),(1,1,7)]),(8,[(0,0,4),(0,0,2),(1,1,6),(3,5,7)]),(8,[(0,0,2),(1,1,5),(3,2,4),(1,1,7)]),(6,[(0,0,3),(1,1,5),(3,3,4),(1,1,7)]),(8,[(1,1,2),(0,0,2),(2,4,6),(1,1,7)]),(18,[(1,1,2),(0,0,2),(2,3,5),(1,1,6)]),(8,[(2,0,2),(1,1,5),(0,2,4),(1,1,7)]),(6,[(2,0,3),(1,1,5),(0,3,4),(1,1,7)]),(8,[(2,0,2),(1,4,5),(3,1,2),(2,4,7)]),(6,[(2,0,3),(1,4,5),(3,1,3),(2,4,7)]),(8,[(2,0,4),(1,1,2),(0,0,6),(2,4,7)]),(12,[(1,0,1)]),(8,[(3,1,2),(1,1,4),(1,1,2),(0,4,7)]),(6,[(3,1,3),(1,1,4),(1,1,3),(0,4,7)]),(8,[(1,1,2),(0,0,5),(0,4,5),(1,4,6)]),(6,[(1,1,3),(0,0,5),(0,4,5),(1,4,6)]),(8,[(1,1,2),(0,0,5),(2,4,6),(1,1,7)]),(6,[(1,1,3),(0,0,5),(2,4,6),(1,1,7)]),(8,[(1,1,2),(0,0,5),(0,4,5),(2,4,6)]),(8,[(1,1,4),(1,1,2),(0,0,6),(0,4,6)]),(6,[(1,1,4),(1,1,3),(0,0,6),(0,4,6)]),(8,[(3,1,4),(1,1,2),(0,0,6),(0,4,6)]),(6,[(3,1,4),(1,1,3),(0,0,6),(0,4,6)]),(8,[(1,1,2),(1,1,4),(3,1,4),(2,0,7)]),(6,[(1,1,3),(1,1,4),(3,1,4),(2,0,7)]),(8,[(0,1,4),(2,2,4),(3,2,4),(1,1,7)]),(8,[(0,2,4),(1,2,4),(3,1,6),(3,5,7)]),(8,[(2,2,4),(3,2,4),(1,1,6),(1,5,7)]),(6,[(2,3,4),(3,3,4),(1,1,6),(1,5,7)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,6,7,10,11,14,15,18,19,25,26,27,32,33,35,36,37,39,43,47,48,49,51,59],[0,1,4,5,8,9,12,13,16,17,20,21,22,23,24,28,29,30,31,34,38,40,41,42,44,45,46,50,52,53,54,55,56,57,58,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,64,128,1024,2048,16384,32768,262144,524288,33554432,67108864,134217728,4294967296,8589934592,34359738368,68719476736,137438953472,549755813888,8796093022208,140737488355328,281474976710656,562949953421312,2251799813685248,576460752303423488]
def stop_QM : List Nat := [1,2,16,32,256,512,4096,8192,65536,131072,1048576,2097152,4194304,8388608,16777216,268435456,536870912,1073741824,2147483648,17179869184,274877906944,1099511627776,2199023255552,4398046511104,17592186044416,35184372088832,70368744177664,1125899906842624,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,144115188075855872,288230376151711744,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1026 1026 549755813887 25 39 549755813888 (ofL [549755813889,144115188076118016,68719476736,18014398509514752,8589934592,2251799813689344,1073741824,281474976711168,134217728,35184372088896,16777216,4398046511112,2097152,549755813889,144115188076118016,68719476736]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,2,1,3,4,6,5,7,9,8,10,11,13,15,12,14],[25,21,16,23,18,17,22,79,42,24,43,55,62,19,66,30],[20,27,29,140,98,177,37,45,26,82,59,60,1101,31,35,39],[46,51,71,120,151,204,1056,1184,32,34]]
def stop_d_4 := dS 24 [0x5a78dbc3d5521d0dbc3d553c981cd845981cdbd845]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (dH stop_P 1026 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 4 = stop_d_4.length := by decide +kernel
def stop_d_5 := dS 496 [0x2020e781566ad2078456bdd07814563c2f9784562f978db45611d0781456278f5d14563cf82b8456f82dbb84563c2c5d04562c5d0db4565a781c3d4563c5a7834565a78db3456295a781456c6d5a05c35621d01c3d4563c21d0345621d0db34562921d014563c1b0934561b09db3456263d1b84561badd134563c1be1d34561be1ddb3456f8090381468b200c146200c7814647d0380c1466263d14ec618d9038146d9038147647d00c145680d00c145660d2038146200c14762038146d7644d203847653d0381476f82381476e9038147618200c1468b0901488618278148861821b84886d907814563cf2d008456f2d0db08456981c1d8459801c1d8466b9801d846ab981d8476abcb01d846abcb1084769801d8452d67a3c2038467a2038db46d901d8456f82136d4568bd20134603d58078146207851e1568ad20784566b21b8456a9d2014566b278145623d783b14560dd781345614d13d014566813d01456]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 4) (nx := stop_x_4) (dH stop_P 1026 23 [0x5e1405fd404fd000e3a077fdd2100664a1e15]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 71 = stop_d_5.length := by decide +kernel
def stop_d_6_0 := dS 1386 [0xb0108469801d84e0d66b9801084579801084e0d77980b8d108457ab9801d8457ab981084577abcb01084579801084552d711d01084567a201b845786d201b8457f2d013456b9201d8477e8201d8477680d10845887621d8b8457621b84577621d8476621d845777a20381467a62038147620381d8476238108477b9201d8457201d845887d90108456d90108458877a620148876201d84887618210848876210848877205c108562020d0845600d01084569801b845658d0134569801fa45779801a84577980381456cb980134779801c134576b98013457980134e0d77a9cb010846980126d456f8201c0d45720136d45c87d2d9801456d1d207814572786c13457f826c13457201b823e457201b845d0d7203814d0d621a1b845672d84d2013472073d13466d721a1fa457721a1a8457772d21a13477273d1a1347723d580781457207871e14579c58b0d0145758390781457d2d58014564c5ed20134721c10845650d2078145750d688a014620781450a71ad201456201b8450a76b201a84578b6b2014576bc7d013457686b2014572030e1450a76be90134576b39013457ccd0134562783b145676d68201463cd01345607d59781345759587814565801f8d4565fd01345623d7849134572cd01345627893d134668da01450a713d01345613d013450a7ca013c2e4614dca58014668ca580146ca01340a615d2014556d7,0x6d90145ec7618d90148876d9014887718203814887203814887780d038145887d90381456d9038145887ba20148877ba80d0145887200c1456200c1458876205c157762020d4577600d014577203814a1d62038145a1d7203861e1457203814552d7694df91456618e901457618278145761818d01457618205c1576182020d45761821b845761800d014578b609014576090171d457f809013457620146d57744d6204577653d01457762f9145776f82145776e9014577203888d14620f938146f820381457e90381456b9203814772038147ec764d20381347e8203814772038147c87e820387814737d20381457b92078145720781458870ad201456201b845887263d01348878b182014887ba182014887180901348876818201488718201a8488718d901345768d901456f8d901345718d901348872078d145887baf82014572088d145600d0134577682014a1d6f2d01084567a201b84777a201d84770910845769801d8b8457189801d84658d01084569801b845779801d84769801d84577cb9801d846cb980108477981c1084569801c10845704dc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 71) (nx := stop_x_5) (dH stop_P 1026 807 [0x69900caf0cafd0caf0caf020e0884a4a0081e199003a3a11077f077fdd29ff0e1001e13a122e13fdf3fcf2e170e13fbf3faf2e1776e12a1f2a0f161100e17156a3f9f3f8f3e122414f7511244f244f00244f244f113f7f1413f2e1417f416f0e100412f2211d113f6f3f5f110e511d10e076f002e10100102e13f4f3f3f415f10011d101006600414f0413f21411f220d412f212dd220612d011076f076f11009e11e077f00e100e13a213a107756a3f2f3f1f22311e75dd334a4aca0e15e0300552840ef0cafd076f076f000e0caf60caf11001021e00e64a4a00104a4a00104a4a11001e1076f076f115e0112a1f2a0f60e15512b12f8f2f8f076f076f0055333e0101101003f0f3eff000e10100102e12f7f2f7f3e040df407f407fd02f6f2f6f0e012205e10e03e14a1caca3eef3edf003a3a33003ecf3ebf0040cfd0e5405fd133add0bef3110e5132f5f2f5f0e01221e0113eaf3e9f1e10e3a0e1991e3a100101e100406f131990e10407f1407f408f100dd406f6602d1e012e61e9013e8f3e7f4e1d991e3a2e10ea3e6f0e01e15404f243f243f11243f243f3e5f150e10b2e1077f077f3e13e4f3e3f61e1d10e077f00e10e290f2f4f2f4f0e150e1402f10e2b402f0e00eea3e2f1e600d00d002b2b11e0ea3e1fea16102e100247f3e0f100100e1551100247f3dff100100e15511002b2b11e00eea3def6101e10e0,0x48f2b0e0f2b241af620429f662428f41cf429f3a00cc428f0e02b2b0e0f0e0f076f076f00dd0caf41af3e0424f0426f4a4a0041ef424f81d00d020af1c9f714a4acaca076f076f001e3a6e0077f077f111e00e6061105541cf32202a3f02a2f00741bf82241df7110024af31423f249f31422f630421f0e211223cc63041ff2e4a100d111e02e4a2e10011e0cc30e2b10e0f0e0f076f076f0e141ff3300d10dd2ccd0e010dd10111e3a113341cf41af99818841bf03a03a41df241cfd41bf2d3a0dd0caf0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 613 [0x205c781357207820d345700d0781345703d20781347207898d1457e860d2014572f978145620f97814576811d01456a0d207814576820f5d1457f820134a1d760d70d2014572098d1456c9d70d20145760df820145792d70d20145792df821a8457201a8a2e45760d20145660d201b8457f821b8456f8201b8457e901b845660d201a845770d201b8457f821a8b84572f91b845620f91b84572bc07814572c5d01456c6d18205c357b91821b845709078134575a78134565a05c13565a020d345621d0134568ed013456181be1d134571b0913456e86831d01469c28d201457b6d201456b6d201fa45711d0134577f8201fa4579c77d201457e824b78146b924b1b845764d213b84571b2bfd134576bd1b2134571be1d134561b21fa34571b21a834771be1d1345776f8090145761809145776180903814718f82038147664d203814761823814778b6238147761823878147b98b2038147b920387814720380c146b918203814720380c145761821488ec76263d014887618090148876f8214887720781488776182148877618d9014576d90145776f8d901457]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 71) (nx := stop_x_5) (dH stop_P 1066 250 [0x110011000e140bf13dd118d11dd3a4e10313a1443f076f076f3a3e1d2e13442fd246f3a1401f400f4e1811810e82f9f2f9f3fff0e1dd00811076f076f111e0814a4a13e01e1dd812b439f041bf8002e1dddd150e1d24bf2a3f0e124bf24bf2a2f3e1dddd0e170e11e90e612dd22993a3a144141e11e98110188245f245f6a0e1245f245f3fef13a2e1d10d2dd22042ef10e20042efccd1e055cc055cc41cf03a42df425f3a142cf13e4a00425f1ddd2e03a41ef001042af41cfd003a241df62cc41cf0a0a641cf606429f0caf0641af0428f0caf0caf]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 259 = stop_d_6.length := by decide +kernel
def stop_d_7_0 := dS 1466 [0x145750d2010845750d8a01345720dfd1345720161d450a768201450a7201a8450a76b20134576b2013450a0818201340a7201340a776201450a720108450a7e9013450a78a013450a739013450a76b582013450858201340a70825d20134570825d2010845720b8d1345768203b1457203b1a8457ead201345776d2013457201345a3e72001e13457623b14563903b134579803b1345759278134575943d0134578cd20134574cd201345759e901345726fd013457b1d590134572013f8d4575901c0d3457a9a4d01345768595801457595801a845750d5901345759013450a7580f0e1345758a5d013457a9a5d01345757d2ac014572ac014569d7682ac014572ac0145c8757d201345720134569d768ab20145720a8d1345720134552d720d0e1345727849134572031e13457a0d049134572041e13457e904913457e9d201345782d6820134782d20134c87682093d13472093d134c8768202c1457fad201345720134593e782d39013457a4d013456a4d39013457cdd20134577dd201345768da5801457da013450a7ca580134614dca201347ca2013d2e47ca090134668ca201347ca20134c87a9ca01346a9ca013457ca58013457ca09013457a6d2013440d72013440db3e7a6d20134540d08682013440d76820134540d082013440dc87c915d201457c92014556d768c9201457c920145c8715d201345720134556d7,0x2ad2013457392078134508f83920134508dcd201345798390108457d2d2010845708d20108457d2d2013457390161d456d4d013456d4d3901345768d1d201457d1d201345708d1d201084572090e1345768206c134508206c1345c808d9d206c134508206c1333e45081826c13457626c1456a9390108457390f1d13457390134559d799201b8457cbd201345799201fa4570899201a845708201329d457201329d45708992038145718201381d47201381d477201381d45708201349d457201381d49d4508620181d457201a845d0d7abd20134571820134d0d720134d0d77620145d0d7201a1a845784d201345784d201a13450872d201345772d201a13450820134566d7201a134566d082073d134572073d1a13450821a1345775820781457582aed0145758201b845722fd0134579c582014570858201fa4570868582014570858201a84570858b0d0134570897d201345797d2013457083ed201345708582038145758201d8457688a58014578a5801a845758013b2e4576858390145758390134570858390108457184c2013474c20134774c20134570864c2014574c20108457201c134574c201c1345084c582013470858201c13450850d6820]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 259) (nx := stop_x_6) (dH stop_P 1026 3822 [0x2f1e0be20e5f2e00e21e0b2f003e20e0e5f10405f1e00e0b2f11e20e0d000e21ef21df010110e0d0e0104e121efecec0e10e21df10e520e022110e01e1eff101eff2aff2aff11fc61120110216e0106e12e0a3f2e07ff1e0be20a3f8e01e07ff002e21e0a3f11e00e07ff14e20e21cf21bf010110e0404f0e0104e121cfecec0e10e21bf10e520e022115e01e1eef102aef11fc1eef2aef611201211e00e11e0106e12e0e6f2e0b3f1e0be20e0e6f11e00e0b3f11e20e6f8e01e0b3f006e20e0e6f11e00e0b3f10e6f0b3f8e20e11e012e20e0e5f1d13e00e0b2f10e5f0b2f3e21e0d1e11e0122e10022e10e0a3f11e00e07ff10a3f07ff7e21e11e011e20a3faaaa11e00e07ff13e200400e21af0e1b0f551e021af03ff03ff246f440e1b0f024f0e523e01e1edf4040e02adf44024f1edf2adf3e6243e01e44e0400e219f0e1aff551e0219f03ff03ff246f440e1aff024f0e521e01e45e021e1ecf4040e02acf44024f1ecf2acf3e6242e0111f110f001e111f0e110f034f0e523e0402f0111f0110f110f0100402f0e01e101f0e1cbf034f101f101f3e63e0402f0d0e066252f1aef0040252f01aef1aef011e0252f079f079f0b0e1aef034f0e522e00b001e1ebf2abf0b0b034f1ebf2abf3e63e00b011e01e100e111f110f01011e0111f1a1a122e120e110f123323e01e101f42e0240e01cbf442a101f1cbf3e6243e0,0x141f112a140f6f141f31121401215e02bbf25af5050442bbf025af25af12e0550e00bef259f1001b7f1b7f259f1b7f00259f1a1a10e020e1b7f14e525e03e177f42e0240e02e1b6f4177f1b6f5e643e04006601b5f1b5f02201e1b5f0e122baf2baf12a510202113e5110e258f2b9f2b9f0e140af0e11e50e10034e10d110e02b8f221f0e122b8f1a1a11e00e221f1010e03e10220f220f11220f220f00304f1010022d1020e11b4f1b4f20021e1b4f0e122b7f2b7f12a6102020e1202010e6101b3f1b3f1e11e1b3f1e02b6f2b6f14c01000e1020e01b2f1b2f01e1002e11e1b2f1e02b5f2b5f12a5e00e257f2b4f2b4f13e511559e1303f302f0e62e16627e10e256f2b3f2b3f1e1052e10221e1d52e1301f300f11000e6121e12fff2fef2e100103e101e1551e02b2f21ff01002b2f1a1a10e020e21ff10e523e01e1f2f10e020e10e02b1f112a1f2f2b1f61120111e02e10112fdf2fcf4e21e1404412e20e083f3e10100e102f13e083f011005ee21e083f0e101e102f1e2083f083f1e20e083f2e00e102f03e2083f083f00102f11e200b0b01e15ef00b558e01e15ef0e00e0b20e255f2a233201e0b0e01b1f1b1f660661e00e64e01e1b1f0e0b1e00e254f2a5e60e02b0f253f0409f2b0f0253f253f0e50404f1001100331e05500b011e01e1f1f409f0e02d0e01e1f0f1f1f1f0f3e6dd0e0403f12e0102e0e5f2e0b,0xaf1122af22af1e2314f1002200220e0d10e021101b9f1b9f1e11e1b9f5e22c2f2c2f16b0022002102e2020e10e1f7f25cf25cf150e11f7f1f7f1140ff1125cf1d3e133110b0e1313f312f01e11e0102e10331102e10e229f1f6f1f6f150e10220229f1a1a122e120e1f6f12333e101b8f1b8f01e11e0101e121e1b8f00221102c1f2c1f12a2e023e102c0f228f01e11e0102e12c0fdbdb10e0331100e228f102e115ff15ff6120021e15ff1e121125bf25bf12a23121115ff15ff1125bf6611202010311f310f00e100e1001e11e0104e12bff1a1a1e11e021002bff1e227f1012e013e040ef4e10222bef0e02bef2e1f5f1e73e10030ff30ef3e20e10102e10103e2226f226f11226f226f30df150e104e1d50e132e1030cf30bf772e10e020e0100e100d1101e1030af309f02e101e11e010140bf10e00e225f11222e101e1f4f225f1f4f2e6140df7e10110308f307f116e2103e211224f224f3e231e122e1224f224f22306f120e1d11223f223f7e2223f223f11305f12e2182f10f7f0f7f182f0f7f5502e1001013e0182f06ff06ff10e0f7f10e50e13e02e0f6f13e141f0f6f0f6f3e60e11e01215e02bdf222f0e1001011e02bdf06ff06ff10e222f10e50e13e01e1f3f2bcf11041f1f3f2bcf61120e1001213e0182f102e100f7f0f7f182f0f7f0155013e0182f1a1a122e120e0f7f123323e01e0f6f4110e020e10e,0xa00221e17a12a1122cf22cf0e010e00e11e00e12e01e1faf41e10e02cbf11035f141faf2cbf61121401211e04e10e01c8f1c8f41209f114327f326f418f1141334e1409f22e1d00140f140f14d0e101c7f1325f324f41bf1140d1004e10418fd323f322f440e6415f6620029a1a1a9a21d1e62a7a7a2a110d1e60d60e46416f2011000e12caf260f0e62e166112caf2e1260f260f4100e102022025ff25ff0e40442c9f425ff2c9f1142e60e40424466003e17af3e179f17af179f4e62e06600660d2e0210e012e02e1baf2e123e13e178f1baf178f3e600120235e166001e1f9f41311e00e10e02c8f114c141f9f2c8fd1161405e10e025ef25ef411222e102c7f11425ef2c7f2e611e06610025df25df1220e10e02c6f125df2c6fd101d100e61e10022111e02000e5321f320f000e10bb1a1a1102aabab00e70e031ff31ef12219a1a1a9a001e702a7a7a2a1100776e031df31cf412f1e11c8f1c8f209f1000e13311e56e1d51e1031bf31af11140f140f002021c7f177002e1000e10e0319f318f50e19a1a1a1e122a7a7a15101122110d1e1317f316f0e0a0e10a0a0e141411221e1414200211222e11a11a119a12c5f1e121e17a12c4f112a12a2c5f2c4f1661120201e166112c3f22bf112c3f1a1a0e1221100e22bf10e71020220200e0f3f10e1f8f13e0f3f1e11e0f3f1f8f1f8f1315f21e07e207ee02e21022af22,0xf119a1a1a122e122a7a7a1e1550e120103e1d5234428f12022811d8d340f33ff10e801d1d5e226bf26af2e155424f522d40ff1e5cc41ef26bf26bf26af26af55d155413f513333ef33df0e61e102e1004e12cff269f110770770e073e041cf02cff0e0772269f269f0e070e01133cf33bf63e11a19a1e120e17a12a66120e10e611021e1425f50e4017070e421050e47511070e42d0221e433af339f5102209a1a1a1e122a7a7a10e50022001e522cef1268f268f2cef268f0055331004e1002e1001e1002e122df22df77001121e1771e122df22df11212338f170e11fbf1267f267f1fbf1fbf5541ff0e101fbf1fbf267f1510550e100554e10337f336f1e72e10e020e01010e020773e101e2335f334f2e21103e2333f332f2e53e1001010032e1d4e10220e411331f330f00e2d10e023e10200122003002cdf266f512110e22cdf100266f266f5100e1020e02265f265f00264f264f265f264f10e5007d1e217263f263f262f262f263f262f551e0dababada5a4b4b5a0e523e011e022ccf0e1261f261f2ccf261f55001e100bb1a1a1e122aabab1211421f512022032ff32ef02209a1a1a9a21122a7a7a2a1551d151120201105112111e02412120112121132df32cf4141ff2e100e1d0e1001010041df1e132bf32af002e100e10100e10102010e0d10e0329f328f140100a0a1e11e0101414f0e1022cf22cf2e11a19,0x103e1d2e1020121e136cf36bf001004e10100e101020122e1036af369f2e11a19a00221e17a12a110e012e0211e00e101072212d0a1121d2020012e010e020368f367f5e200222e1221e0dff1e17bf3e0dff1e21e0dff0e17bf366f15ee01e2365f364f020e1021e1010012e2363f362f2220bf20bf00292f0e12207e20020e43e14361f360fae20e12d0f26df114e0430f2d0f0e0d026df26df0042ef70e01135ff35ef110a0e120029a1a1a1022e12a7a7a12140e1221e10e442bf510e442af02209a1a1a9a202035df35cf7a2a7a2a3e72020880771226cf11fdf1fdf26cf1fdf0055333e042ff1026cf01fdf1fdf002e50035bf35af121772e12021e171e1056a11359f358f0e12e700228850e1202209a1a1a9a2020357f356f7a2a7a2a0e10e720200720e1002e1fcf355f4b5a4b5a2e729e0100e411e30e14354f353f14140d3e1352f351f110a120029a1a1a1022e12a7a7a141011222e1350f34ff0e0a2e131e14100e10202233411e434ef34df0e11e0a8002200badabada4b5a4b5a34cf34bf3e0a3e0212e0d10e00e3034af349f44140f140f0e00a1c7f1c7f742af00d075e0348f347f1170e19a1a1a102202a7a7a1710112211042df17120880244346f345f1e6449a1a1a422411422a7a7a420020040e240d46429f6a2310202441a449a2420e40447a442a344f343f10a0a82020201442cf0a18342f341,0x110e26ef373f0103e102e11a19a023e17a12a77122e0211424f011434f3200e5433f616432f02200a0a6110372f371f01e11e0103e11a19a2e17a12a0a0a12024e12d1f22ef00e22d1ffafa0435f1e1000e22ef00e23e102001220e032e11ccf1ccf0e0111ccf1ccf10d10293f0a0a3e11a1bb0e1ab12a0012022e1370f36ff000e1010010110bb1a1a1102aabab00e71e101ccf293f0e02e10e0423f0e0103e11a19a00221e17a12a2e023e14415e014413e1bbf1e002ee2be02e211443e10101441122f2e0e7f011005ee21e122f0e101e0e7f1e2122f0e7f1e20e122f2e00e0e7f05e220bf20bf00292f11e236ef36df3a5e1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 1481 [0xb97a2010845087ed201084577a201d8457201d8b808450899d201084577a18201084718201d8084709010845618090108457201b808457087a201084777a2010845708201d808477201d8084570818210845779801d8456189801084579801084577cb98010845704d98010845798010845e0d708d980108457ab9801084579803b10845798201d8457cb201084572010845e0d72013d8b84508e8201d8457e820103e45720f9108457a0d201084577a201a845786d201a8457201b808457201a8b8084508b1d201084577a18201347182013d8472bc010845709013084572013b8457087a20134772013d84772013d845708b92010845708201fa08457201fa0845708e82010845708201a80845708623810845762108458877a62014576201d845761821084576210845772038108457620381084508b9201084572010845887620108458808ba201084579801a8456189801345798013457769801456cb980134579801345e0d7cb2013457201345e0d78a43d013457e8688a201478ae9013457b1d8a01345768e7d201457a92078134508a9f820134508a998010845720126d0845704d20108457201326d457a9688a01347a98a0134c87a9d4d013457201c0d45c87201c0d345708201c0d08457201336d4578a01c0d34572f1d134577090f1d134576820161d457e8682014dc7a0d01345dc720161d45c87e901345dc7,0x62014588708680d01458876d9014566d901458872038145887620381458808ba620145708ba201458876205c15662020d456600d01456603d201457620145a1d78920381457ab20381457620a8d145762014552d7620781457637d20145762f91456620f914576f82014576e90145662078d1457621b84566201b8457686182014508e8618201450861820145c808618201a845086182bc0145088b618201450861820171d4508ba618201450861809013450818f8201345089c620145708b96201457086201457ec086201fa4570868620145708e86201457086201457c8086201a8457086182134570820781345708e82038146e820381457c1d203814572038145c8718203813472038134772038134570820387813450868620381450862038145c80861820381340862038134708b968201457b9182013450820132d458876820145887201a845887f82013458808182013488718201345880820134887780d01345887d9013456d90134588768620145880862014588c80861820134880862013488708680d013458808203813458808ba20145c87ba201345708205c13562020d345600d013456688920145703d2013457201345a1d7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 259) (nx := stop_x_6) (dH stop_P 1078 3816 [0x10e07a112a1408ef070f6112140111e04e10389f388f5501e11e01011e050e1387f386f1006e3a2e1001010041ff2e10274f110e01bef1bef274f1bef6603e11e010100274fdbdb11e00e1bef1e60e100385f384f77010e0773e11e010110383f382f0e1001011e0551e1021152013cc1212114160e02437f3202011381f380f02d10e01e20e1010438f10331e10100e20e0332e120cf20cf1e1bb1a1a10020cf248f248f112aab101e71e10d1022e10e71137ff37ef002e100e10100e101020123e19a1a1a1e11e0210020cf248f12a7a1012e011026e100e273f37df012e50e1550e10e041ff0e0103e1037cf37bf6101066122e13e010110e037af379f7e20e10102e10102e20e0272f272f41df0e102daf1272f2dafd10436f1002e1001522110711271f271f1220bb1a1a110271f2d9f2d9f102aab001e71e1004e1012219a1a1a9a0d2d8f1e077002d8f4e17cf1e01e70771e01e702e1000e202d7f0e02d7f378f012d6f2d6f3e703e7122377f376f6e20e4223e11bdf1bdf1e21e1bdf1e02d5f2d5f18a112206e2022270f3e101bcf1bcf270f1bcf015505e10e0270f07ef07ef0e10e1bcf10e521e0375f374f3a3a0e10e03a3a32e100103e10e026ff26ff1000e102d4f126ff2d4f0a101414f100e20e01e1fff0e102d3f11035f1fff2d3f611201211e02e10e01e1fef311e00e102d2f114c1fef2d2f1e601101e2,0xf1e120e112f1e14e00e1010e03e0cef3e6a3e0cdf0cef0cdf2d5e06a00e10e060e038ef38df10a0a0e1451f1450f449f11e3dababada5a4b4b5a210e0120220010e210332e17df278f4b5a4b5a77453f452f0e720d02202044ff2c44cf448f17df17df22c07720278f278f11771e12dcf231f1e1222dcf02ff02ff102e100e231f1011223e1447f221103130221e200f81010d0e8dd80e230f02cf200f230f6e21e8301e144ef446f11e2161f1d1e1161f161f112f112f161f112f112f100bb1a1a122e122aabab1e15001123131e1043ef102020dd23321d123550e068d38cf38bf110080e060bb1a1a0702aabab014e03e0cef6a11e60e6ad6a3e0cdf0cef0cdf6a6a321e166100e6202dd0e06a6a003232dd3212dd2060100110e277f2dbf2dbf0e1001000e10dbb00e1a0e102a2a00dab0070d00220e022ff22ff276f133e00e10cf122ff2e10cf0e011743ff122ff276f276f70e0d000e10cf707ee01120df142f221220e11e220dffafa1030e10110e142f12100e1d110221e103f881010d88d0e160f6b103f160f0e12e2101043df43af221e11ff0e275f38af3e11ff9e2de022dae0204e2bc111e09c9cbc9c1d0102e13e010100bcfafa123111e00e9c121d0e1002e08ef1310e020e11e03e070f08ef070fd1121d07e10bc1009c9cbc9c550102e11e0101009a1a1a10e022a7a7a10e5202e10e01a119a4110e020e,0x1f234f002e10100101102e1ffafa0435f100e234f020d0e00befd2e0f233f2d02d01e200210d02e0ffafa00e20e233f02022111bff1bff1e11e1bff0e22dff2dff16b1e02113e2020e1073f073f77001e11e073f23e11e06cf1e71e1073f073f1121206cf170e1bc0e19c9cbc9c5500439f0e10bcbc19c9c55100bb1a1a1e122aabab12211421f51232e10e02e08ef2e123e13e070f08ef070f3e600120235e1661722c1070e1455f11232f232f1457f0011232f232f21139df12c2e139cf39bf000e102100102e139af399f2e11a1bb0e1ab12a112e01121202d1e1398f397f000e10100101e12bb1a1a112202aabab00e0a0e0311396f395f14145bf0e14214411e0310394f393f045af11140f140f2111c7f11e0d827af27af1221bb1a1abb0027af2def2def8ab2aab2a111e0770442f802021e0d20e0392f391f002e102e10102e10102010e0297f296f0a131e142e1221e1184f184f11184f20ff20ff1121774e123e172e1390f38ff002e10100e101020127e11e098f2e101022098f0a4f0a4f118a0110111e03e2d11e04e1770821454f34144295f294f10a0a823e42111e56a1458f81183f183f457f7183f20ef20ef80e1212453f86e752c1457f82112452f80d166144279f279f1220bb1a1a080279f2ddf2ddf802aab003e75e00e411440f10d2012110e451143ff161f0e1112f112f161f112f00161f02ff02f,0x9f209f331e05500e501e50029bf29af7703e11e0101009a1a1a11e02a7a7a10e7202e10e01a449a242e0d40e07a442a299f298f5e0a3e0812c106a45bf2113a5f3a4f000e10100101e12bb1a1a112202aabab00e0a0e031127bf201f1471f145bf1127bf27bf1e201f12c1e172c45bf21455f1146ff3a3f3a2f002e102e10102e10102010e0297f296f10a1131e184e122e1184f184f11184f20ff20ff117121e146ef7e11e70e10e098f2e11e098f0e0a4f1098f6e0a4f0e2470f3e207e20e1010d0e145cf110101e211098f098f220e121e1220e098f1e100e0a4f1470f210e208472f1771454f146cf8811d295f294f1180a880a0a221177471f2110e2145bf8471f110120e1458f81183f183f56a8471f183f20ef20ef811453f8712e746bf82e72c1d8511452f1246af22e13a1f3a0f1e1222e1d11220e073f13310e073f10e06cf1073f5e06cf146ef1746bf46af10e073f7017442fd10e06cf7469f11464f111e073f2112111e06cf1460f1711d1120df142f220e12111e220dffafa1130e10110e142f12145cf0e1d110221e103f88101442fd0e8dd80e160f6b103f103f0e10e2821010468f462f2245ff2bc0e1d119c9cbc9c1d00465f0e10bcbc119c145ef100bcfafa1230e12110e9c12211dd3e139ff39ef00d4e100e1010438f0e10102012e02e08ef131e121e1d113e070f08ef070fd1121d002e101e6112e,0x322d20332d662d30489f57454f0e42122821144486f305521586e0a7f10e0cff10e0a7f3a0e0cff3a13a488f1de00a7f2e01e0cff00d2e0d5e00e0a7f10e0cff10a7f0cff0e13a48af1334e1001476f10010027df11c0f1c0f27df1c0f0027df063f063f10e1c0f12e524e02e100110012e00e235f11e202f235f202f2e0d11489f3310d10e00e163f162f162f0e151121e122163f100e10162f162f201e5100e10144f144f0d0d0144f144f143f143f144f0e143f7d5489f16e52201dd72112d05015321e10402d05500111e061e044ef2000e93a3a0e088d3e910e0484f8018000a635e94040e05e95e6245e09e93147ef44047bf44e06a6ad1e9d40401e93147df40d41e0360e46a647af2066a047ef61cdf2faf3e622479fd0a990d0d1b1b4400d602dd441247cf0a6a0062021e90e403e94642e6002427e941212420e405e95e61e02e947bf5e02e92e048f91e0d4460e048f60e044bf0091b1b603ee05e9d43e040e05e9d446d4044af240e054e06060d1447f20e012e02446f20055660e0456f010e013e04110e027cf27cf2e2f127cf2e2fd111e0d0e12e081e00e15598bcb1b475f21e005ee9a19910e0445f005e9a03ee00e071f15e05e7a9a7a1e011b1b10e071f1c9f0e0444f001e7a03ee00e0a5f15e00e069f10a5f2e069f1e017d10e0a5f70e0443f000e069f703ee03a7f3a6f055000e500474f401c8f020,0xdabada4b5a4b5a299f298fbe0a2e04a6f4a5f0e00a0237f237f204f204f237f204f001e5001e5005001e500dd0237f0204f204f002e500236f236f203f203f236f203f002e50e0550e051e04a3f0236f0203f203fd010e0282f282f281f281f282f281f00dababada5a4b4b5a2e528e0210e03e17ff3e17ef17ff17ef4e62e066006604a3f2e02d0e060e0280f27ff0220dababada5a4b4b5adc534e5486f485f280f280f27ff27ff2e3553abf3aaf0e02dababada5a4b4b5a0e321e0487f00e300e0f8f10e0b4f10f8f2e0b4f1e11e0f8f1e0b4f9e0d0cee00f8f0b4f2332dababada5a4b4b5a10a494f10e0f8f0a0e0b4f0a00e0a7e0490f12e02100103a9f3a8f6493f2002dababada5a4b4b5a33022048ff477f2e31e1c1f1e100f1c1f2e100f4a1f6492f61c1f2e4f2e4f60e100f601ee048efae033e02e3f27ef1e0dababada5a4b4b5a0e322e0478f2e3f027ef27ef0e30e01e09ef87454f455f1e09ef1e093f09ef6e093f19ee032232e09ef093f4b5a4b5a49cf7454f70e09ef7000e093f77e0483f009ef0e07700093f093f71e0547ef032dc022300a1e161162d0a06110249cf23200747df2031300a0e10849af5481f837dd2010499f60e107480f0477f5d029f053fddd2310dd02147ff10498f116623477f4d6050e4080a486f048df66494f0a0a8bdd04df493f162d3148cf37454f0e4550e4780a3048af20,0x203493f2d624b7f485f04b1f4adf003e181f3e180f181f180f3e6000e64b0f54b0f04acf06456f1e048f0e0f1caf0e0f1caf3e048fd6d60e048f61caf0e0f0e0f601ee04affae044bf5e03e048f0e0f1caf0e0f1caf0e0f0e0f048f048fd6d6dd662e04aff4aef04aef0e044af1e01e1c2f1eca1c2f291f2e048ff1dd6a485fd0dd2e050e017014adf1554a9f8b04df4a8f454f4a7f2002e5f2e5f0eca3acf477f1480fdd1e0dd0291f2e0483f3ecada0efbdacaca0e283fda49ef20afd20af0ecadadafbfbda0dee0445f3e01e071f4b0e5c3e071f49df1c9fd1c9f1e071f5c4b4b5c0dee0444f3e01e0a5f1e069f0a5f2e069f49bf7d70e0a5f70e069f70dee0443f3e029bf29af7701e7000e700dababada5a4b4b5a0e720e00e70e016e0ba]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 1168 [0xd180901345088b090134570901371d457685a013457e85a0134575a01345c875a01a834575abc0134578b5a0134575a01371d457ba5a013457ebe86820147eb2f913457ebf8213457ebe9013457201a816d34508eb180913457181b2134576820132d45720132d45c876845d01345745d01345c876831d013457e831d01345731d01345c8731d01a834574ed201345708b99c20145728d201345708201346d57744d203457753d013457753d201345708201fa45ec7b9d20134570820116d345720116d34570843d2013457082f913457720f91345708a0d201345708201fa45c87f82134577f8201345708e90134577e920134570824d201345724d20134570824d201a834508b1d2013457081821fa3457081809134577185a13457718201fa345082bc0134570809013457718090134570862d9c2013450820152e3457089cb0d20134508b0d201345ec0818b0d2134570877d20134570824b7813457e86824b014720efd13457bbd2013457e94b01345724b13b845724b1fa345708e824b1347724b1a834771b2134561b213457768c1d201457c1d20145c87609014566180901457618f82014508618214577620781457086182038147618203814508620381477620381457088b6203814508620387814508b96182014508b92038146b9203814576f820145880862014588ec086182014887618201458808620148877,0xba207813450807d207813450823d20781345082011e13457e820781457e870d2014576820f91457ba20f9145794d0f91345711d01345611d0f913457e894d01345768a0d20145720f5d13457b9f820134508f8c7d201345081bdf8201345081cde9013457e90c8d1345720c8d1345770d20145670d201a8457f8201a8457e901a845620f91a845792d201a845c808201b845c87b9201b8457201a8b845c808e8201b845720ffd1345718e9013457682bc014578b2bc0145718278134571820781345081818d013457ba20171d45718205c1357182020d345718213b8457182013b845081800d01345768090134570901345c8718ca090134762]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 259) (nx := stop_x_6) (dH stop_P 1210 2598 [0x42e1d3a0e1010238f238f3b8f13a6e13b7f3b6f2e11a1911221e17a12a110a102022120201e13b5f3b4f1163e11a191e100e17a12a03103e13b3f3b2f0e1660e19dbdb10113311091b1b146e1284f284fd1284f2e6f2e6f0e1d103e1004214cef1e940e1220e12e950e13b1f3b0f1b14cdf5e1442e10f9f0f9f1914412e0f9f91b11903ee20e0f9f9d11d91b1b9d2e23e9141d4d3e97e2d24a4a0e10010107e4a10e54e1de4a3e6211e04e11e011e0b5f1e164f3e0b5f9e20fee023e00b5f0b5f224caf2e21e0b5f0e164f2fbf24caf0e24c9f4bcf1149af04cbf0661493fd604c8f13477f223aff3aef5e2d1e2dc14c6f4b9f8493f055dc58486f34baf8163f162f524c4f0e24a4acaca201e54c6f00d50163f163f162f162f4b2f6115504c0f0d054c6f2dc203054c0f4b2f048ff4a4acaca144f143f7d4c6f54c5f7e5048df048cf0144f144f143f143f4b1f6544ef557d5820148df4b1f1d534c3f6a44ff20548ff052d354c2f1485f100a4c0f18061300ee4a3a1ecad3ad3ade04a6eca00d00490f0e0ce4a00d3a48df3a8486f1e01c2f4a4a0eca4abfd010e0634bbf64b6f20648ff6a6a2449feb4aca5a314bef6064b5f485f11cdf1cdf62d0e6224b4fd0a1cdf1cdfcaca64b9f00d604b2f56447f481f0480f02164b9f24b8f0a064b2f480f16a0202e1c3fcaca1c3f3adf4b9f6d5e6224b3f66d04adf04b1f56446f,0xc1f3e2d0e290f9f0f9f2e191b1b1d114e24a4a0046e4a55010e03e4a9440e4a90e521e03e9405e9644201245e0400e287f3c0f1b1b551e0910ff10ff1e91b1b90e521e03e94040e03e93e6243e02e7f14dbf1e199286f286f2e7f286f1b10e54e190e4f0e4f1e91b1b10e52e1d111e90e0a1e14140e141424121224e944e15e94e6120e1205e1991190e4f0e4f0e13bff3bef1b1191b14e75e105122050e90e3a4088486f3e9114daf44d9f84d00e4244224e9341414a485e91144124af497f81412b24af4e934141ca484411441249f496f8141ea249fae9341010405e9114416495f810106410101064201221e44a4a99d4d11ca3e944d6f1840040707722072211e9022091a1a9441e703bdf3bcf1b87a97a916e72020440221105122053e401e920229e1020e42241494f12d1001244222e9484f403e94d6f40841e00e413e9642231266428493f3d66493f80122423e9341010405e9114416492f81010641010106201220e40e285f3bbf1b6a12e5022091a1a90e514402a7a7a2a03300220441500e4100121071220721102229df29cf10e22e11e23baf3b9f3e25e1080120071012010122aa2baa2b1010ea8aea8a29df29cf0e12e2470f14e2110e24caf10e54474411e707425f54d5f102022008ff2bea067f200a41e20d020122123af14d4f1e123af23af239f239f23af239f239f111e51e133116a4e1238f238f,0x2e12b2f0f2f0f1e12b2beaea18100e12120e00e28cf3cdfca1477f4e1d1e180e1d3ccf120af1149ef5e109caca99fbfb99100e14e1f1102eff2eff11c9f1149df2e14a071f071f1e14a4a7a7a11b100e14e0f110771e128bf28bfd128bf2eef2eef4e1003e1000e101e7149cf112008073cbf3caf171149bf2e14a0a5f0a5f1e14a4acaca1475f100e123e100e28af3c9f0151011e00e2baaaa0e18aeaea1214e3f23e0aa112b0e10e0ea118a3c8f3c7f498f1166101217e023ff23ff2223ff23ff113c6f11e2110e22b0a3f0a3f1e1007ffeaea1217e2110e289f2edf2edf1151149af4e12baaaa0e18aeaea1d14dff4e1aa12b1e13c5f3c4fea118a1611498f110499fae10e23ef208f208f152e123ef039f039f0e10e208f122114e2f57e11c6f1c6f0a2e11e1c6f112ecf2ecf1028f0a0a123e11e207f3e12ebf11028f207f2ebf2e6120e1240df5e123df23df1123df039f039f0e123df3e1c5f12e76e11c4f1c4f110a1e121e1c4f112eaf2eaf1028f0a0a125e10e23cf206f206f152e123cf039f039f0e10e206f1d5102e121e205f1e1205f2e9f2e9f11028f2e66e10e23bf288f288f0e172e1d23bf10e039f1e1028f028f11d288f1171d11993a3a1e90e3a13a46a414414dbf146a44333e93e1440040e14e966226a60e43310e412e912e62e940043312e94110041d140e0142e8f2e8f3c3f6e12e24dcf123c2f3,0x221e129ff1077f114a2f00a10e0110e00e0c1f1d6e00eea12e0c1fea1e010a4d7f10e0c1f0a0e045cf000eea0a07ee0100c1f0c1f1e10c1f0c1f12b1e045cf1e1ea12b110e014e020e12e077f03e10100e101020100e10247f3dbf3a3e1001010331090caca04faf2e1d1e1d0ea3daf244291a1a91e097a7a90a0a5e080804d6f120b6d60b0b66020bef0bef0060e10ea3d9f0e02e11e0104e19dbdb10e03311091b1b101e10ea29ef2e1db192e11b190e010e02e100110ea29ef2e11a192e17a190e010e00e11e00e1001144114412e120f914410e120f99caca92e1010101010101e1120f120f191ca1914f1fdd1d2e17e4a004f4f4ebf6e099114a14ecf100333d8f3d7f44477f4f3f4eff4eaf4eef1e94f1f4ecfd4f2f477fcaca1100144132e0114413d6f1e241f90e01144192f2f2f2f90e04edf0091b1b903ee010e4a1e9002114a0e1004e9f04e8f0011e0dd0d881e4ad8d8811ca83d5f3d4fd8d88110080d80e082c4a4a4e4f4d3f1e0483f4a4a0770e4a4e9f4e8f0e0d1dd00114a4a111e084a4a0e0770e4a00dd0e0ea3d3f2e11a192e17a191101000e11e00e1000e13d2f3d1f16114a1f2e19dbdb1030e101191b1b14100e140df1104a4a3a3e100105e14e7f476f11240f240f3a0e1240f240f3d0f184e14e7f14e6f3e10e28df2f1f2f1f15511dc8e1332e14e2f111e51dc1d30214e3f53cff3cef151149ff,0xe1d05df4e7f05cfd88d500bef50410f351100b427f0540cfd553113ea3ddf2e11a192e17a1901000e11e00e10e028ff28ef03a00488f13a4d4f13a113a3a113328ff28ff28ef28ef1486f4f7fd11486f4fef4fdf14fbfcc99413e0d1e1010101010102e12f3f2f3f3dcf31e199ca113a11000e104fcf3e14f7f1e1dd14a4a110e4a0e10011e0490f12e02104e9f4e8f2e1242f242f0e12242f242f1077f11]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 501 = stop_d_7.length := by decide +kernel
def stop_d_8_0 := dS 1486 [0x201345088a201345c8088a201a834508e7d2013457a96820134508a9201345c808a91820134508a9201345708a96201457a920108457a92013084508a98a013457201c0d345720f1d13457a920f1d134508f9d20145620161d45620161d345768201345dc08e8201345dc08201345dcc808201a8345dc0868392013450839201345c8081839201345083920134570863920145739201084573920130845083901345dc7d1d2013457206c1345739206c134508a939013457193901345729ed01345720134559d799201a845799182013450899201345708996201457201381d457201345d0d7201a1345779d20134572013e2e457685820145758201a84571858201345085820134570865820145758201084578a5801345758390134574c20134574c582013450850d20134572013450a7582013450a0825d2013457203b1345758203b134508685920134508e8592013450859201345c80859201a834508a95901345759580134572a5d01345720134573e72ac014562ac01345720109d456680b201345080b201345c8080b3901345762d201345717d2013457ab2013457682049134508e8204913450820491345c80820491a83450882d20134572093d13457202c13457390491345768da20134508da201345c808a9da013457da58013457ca201346ca20134572013440d620134540d7c9201456c9201345720142d456,0x9201345718090134571809201345085a013456185a01345717d1820134508eb6820134508ebe820134508eb201345c808eb201a834508eb1821345720132d45620132d345720162e45645d01345631d0134569c201345708b92013457082013457ec08201fa3457201fa34570868201345708e82013457082013457c808201a83457081821345771820134570862d201345708b0d2013457b0d2013457086824b0134508e824b013450824b01345c80824b01a83450824b134577c1d201456c1d201345720113e45661820145762014577620381457b96201457620145887ba6201457689201457ab6201457686201457e86201457620145c876201a845761820134508620134570820381345762038134508b9201345720134588762013458808ba2013457892013457201392e45720134563e77a20108457201d8084571820108457201084577b4d010845698010845698201084577a20134572013d8457e820108457201a8084571820130845082013084570862108456620108457b4d01345698013456982013457ebd201345720134583e7688a20134508e88a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 501) (nx := stop_x_7) (dH stop_P 1026 8888 [0xd9b9bd9b9b1e0c3f1e087f0c3f6e087f0e24e0c3f9b09b39b39b09b3e087f2a9b29ee20e1d0f1d6e01e0d3f1d0f2e0d3f1e0d0e0d0e01d0f0e01a0e00e22e0d3f0e00aee21e00cee20e0c2f1e100e0c2f01e0a8f0c2f5e0a8f02d1e22e0c2f2e2020a8f0a8f0bee20e0c2f2e00e0a8f0d2d3e2000b0b00e1cff166f00b550550e0419f0e01e50413f9b0040af409f001cff1c1c0405f00330e00e166f552e01cffecec0e0b0e166ffc0e520e00e20b1e0303d00b2e01e18af0e0b0e00e165ffc18af165f5e64e0661e01e60d0b0332330e02412f9b00408f40018af032f032f0404f00330e00e165f660e01e189f5e01e0e9f189f2e0e9f1e001ee2411f410f0aee2189f8e01e0e9f002e203e28a00221e188fd6e01e0e8f188f2e0e8f1e001ee20e0d00188f2e00e21e0e8f002e2022417f40ffce23be2330e22eec5efc0be22eec2e2d2fcfc6e22eec0dd01efc1e2d2e25eecd9b00d9b000eec05efcec5efc007ee2dd5e22eec2e2d2fcfcae24eec9b0039b39b003efc2a9b5e28a2d5e21e03ffd0d00e03ff01e024f03ff5e024f018ee2de03ff3d003400dd00d4000e03ff0de024f03ff5e024f02dee21e079f1e034f079f2e034f0bee2d0d00e079f00e034f07e21e079fd0e0d0e02e079f0e01e034f079f7e034f0e01bee2d0e0d0e0079f0e01a0e00e22e034f0e0de21e1cef5e31e124f1cef2e124f1e309ee22e36e2,0x1d0e0d0e02e06ff0e00e041f106ff7e041f0e003ee2d0e0d0e006ff0e01a0e00e22e041f0e017ee21e1d3f5e31e126f1d3f2e126f1e309ee22e36e200bef0bef00e212f211f00bef0e500e50e010505050030e042ff05505012e0212f099f099f0e0bef0e211f0a2f0e524e03e52e01e1d2f0e0bef0e00e210f0a2f1d2f210f5e62e06603e61e0331e010606062e0606010e01e1d1f5e01e125f1d1f2e125f1e002ee2be027e03e2ae02e22e03e21e18ef5e01e0c5f18ef2e0c5f1e002ee23e005ee218ef0e01a8e02e0c5f0e021e020e168f15e00e0eaf1168f2e0eaf1e01aee2168f0e01a8e02e0eaf0e02028a0021e18dfd6e01e0d4f18df2e0d4f1e002ee21e004ee2d0e0d0e018df0e01a0e00e22e0d4f0e021e020e100e146f167f167f11425f0e1423f111e146f03113421f11167f167f1061f5100114e50e0146f080f080f0e10e167f1d112232113132211d54e10e018cf18cf1e11e18cf1e02a4f2a4f1051f01002e1001e10100e1010d11e0221e02012d00222e01e115f2e1024cf11087f115f115f212311332d0e1424f0e1422f111e115f033024cf24cf1054f2e610021202d1e12e63e101018bf080f080f0e018bf3e145f2e11e18bf03113e02d112020e0145f145f103af2e70e08e10e00e0c4f1d11d111e0c4f1e0a1f0c4f6e0a1f09ee241ef05ee24e0c4f4013131012e0a1f12a46e241ef6e20e0c3f9b,0xe0b7f1148f2e0b7f1e017d10e148f70e0d000e0b7f703ee08c00148f0e01a3e02e0b7f0e020e0d3e00e06af1d0e1d110100e0e2f13e06af0110d1d1d1d15e06af8e25e0e2f5e2d08e203e2d05ee23d7e21006af06af1e11e06af5e20e2f0e2f10cbf002200220e01e22e0220023e101020e10101e20e0223e100e16bf128f128f150e116bf16bf1143cf11128f554e116bf1c1c1433f11331100e128f100e10016bf064f064f0e10e128f12211d512d1122110211313d1120e10e02a5f213f01e11e0104e12a5f043f043f10e0331100e213f103e10100e101020100200243af00221e0d13e01e147f2e1018ff11041f147f18ff2e6121202d1e1147f147f1118ff66110d1133231123e1147f032f032f1432f11331100e18ff105e101024df064f064f0e024df3e127f02e71e10e043bf002d0021e0104e124df6c6c10e033111e0202d110020e127f100e10e0d6f3e10100e16af13e0d6f011001ee2436f08ee22e0d6f0d0e043af01e16af103e241df2d20e0d5f1d0e1d110100e169f13e0d5f011001ee21d0d102e0d5f00e21e169f103e2437fae2337e2d220e064f2e11e064f0e089f1064f6e089f06ee24e064f1013131013e089f2a17e2436f2e22e064f2e2d2089f089f9e2d8e24e0fbf1144131013102e11e0fbf8e088f10fbf6e088f29ee21e06ff1e041f06ff2e041f9e2d0d00e06ff00e041f009ee20e06ff,0xe116f3d1010d0dd0e192f038f116f116f0e17e20d2e246ff281e2dd104044bf410d046cf46bf466f445af4453f452f1e116f220e192fcb1e2881e191f1e0d8f191f2e0d8fae21e0ce246af0e0459f0e0191f0e05b0e02e0d8f0e02e2449f23e02dae020e001ee20e0b8f130e1d2e30e14af13e0b8f1e35e207e246ef5e22e38e2469f1463f0458f1451f04e0b8f00e22e14af12a05e23320e0d7f1d0e1d110100e16cf13e0d7f011003ee21462f0456f102e0d7f00e21e16cf102e2007e23ae2d220e149f1d6e00e0c6f1149f2e0c6f1e012d20e149f2002d020e0c6f2201ee026e0455f0e0149f2e00e21e0c6f2e0448f3e031e02e091f110110110102e8c1091f2e8c0110d15dd10e091f5d01d100e8c510110110102e10101011e04e091f1003131003e8c2a1552c1dd2100212100091f111e08c8c091f8c1d011004e1000e100e10100e10101012e0091f0c0c123111e00e8c121d202111e0038f0e1441d6e00e0a9f1190f2e0a9f1e014411e190f0e0d001e0a9fd00ee043af2e0038f00190f0e01a3e02e0a9f0e020e0d6e0ae06bf145ff3100312d00d1011d011010ae038f106bf2e038f0110dd2144bf166d16d410e06bf6d01d100e038f6456f2100213d00d1011d0110102e1010439f101418f0e02e06bf1310e020e11e03e038f06bf038fd1121d01211e00e1004e108c0e11e00e10100e10101010e00e148f15e,0x50f050f1220e16ef10e20e148af11010d11010221e196f881010d88d0e16df09ff196f16df0e1ae288dd8040486f40e80495f494f8448df488196f04ef04ef8220e16dfcb1e2482f282281e195f1e0d9f195f2e0d9f0bee2dae0204e2491f0e048cf0e0195f0e05b0e02e0d9f0e02e22e01e20e0b9f10e04e0b9f11e30e1010210021000e0acf10b9f8e0acf2a10110d17dd10e0b9f748af177dd21d0e3100e0acf71011011010210021002e3110101011e04e104f1144133210021490f5e31d110102e0edf42a11441104f2e0edf0110d124486f421d14d410e104f0ad0e3100e0edf0a2100210110110110102e101010101e0ecf1e3d1e301e0abf0ecf2e0abf0e30dddddddd5e0ecf8e25e0abf0e2d4e22e34e2011ee214417e014412a6f2e118f1e01aee22a6f0e01a8e02e118f0e0de20e1d4f10e21d4f0e01a04ee00e0ebf11d4f7e0ebf4e009ee207ee07e20e0aaf10e117f13e0aaf1547bf10e0aaf50e117f5473f0e1470f11010101043cf101419f01464f045ff102e0aaf01e117f10142ff044ff1033009e31d2e312330d310e14bf133e00e0c7f114bf2e0c7f0e011747af10e14bf70e0d000e0c7f7472f04ee043bf6e045ef0e014bf6e021e01e0c7f2e044ef1e00e1194f193f2211e23e11e246df0e145bf0e11e194f22193f193f17c1e21122194f0c0c1030e10110e193f1210111e200112c11d11011221,0xf0e03e24a1f204ee02de00e049f2e11e049f0e05ff1049f6e05ff5e205e2dc1e22e049f2e2d205ff05ffae24e049f0d13031d03e05ff2a06e2dc2e11e049f2e101022049f05ff05ff11044f0112e0221e00e20222e03e246ef0e02e2049f1a1a0d11e0311e04a8f00300300451f000e05ff00e22e022e12bf214412e2d203e101012af2e2144112bf2e12af011007ee2d2d1e20e12bf2e00e12af03e20e14ef1d6e00e0adf114ef2e0adf1e010ad10e14ef0a0e0d001e0adf05ee020e030e014ef0e01a3e02e0adf0e020e0d8e01e05efd0d00e05ef01e05bf05ef5e05bf05e25e05ef003d3d005e05bfd6e2d08e2011ee205ef05ef1e21e05ef1e00e05bf044f1200222e00e21e020e00e20e04e20e05ef2e00e05bf01e25e014415e014411d6f2e0fdf1e014420e1d6f2002d020e0fdf22be020e02e21d6f8e01e0fdf2e0d02e20e1d5f15e00e0fcf11d5f2e0fcf1e002ee2de06e249ef221d5f3e0221e0fcf3e20e0220e0baf110110110100e129f13e0baf011006ee24e0baf1003131003e129f2a11aee24e14df114413100310110110110102e119f42a1144114df2e119f011013ee249ef6e2d02ee20e14cf133e00e0c8f114cf2e0c8f0e011749af10e14cf70e0d000e0c8f708ee0490f0014cf5e01e0c8f2e048bf1e00e124ef16ef221224e12224ef0b9f0b9f1030e10110e16ef1210112e2496f0e148ef0e124ef,0x205af05af1e21e05af1e00e3f0e3f1059f11220220e0222e022000e20e10102e10101e20e00e249ff001e1dbf1e12ef1dbf2e12ef0bee29e37e21e07ef4baf0460f00e07ef01e035f07ef5e035f005ee24adf02ee20e07ef14baf0e04b7f0e02e07ef0e030e0038f0e007ef0e01a0e00e20e035f107ef01ee035f0e00cee21e009ee24e02e12df131e1d104b9f0e1012df12df3e105f12df105f105f14e53e12e52e012df07bf07bf0e10e105f10e520220e01e1daf313e0d10e02a7f11051f1daf2a7f1e0a1405e10311e022002e10100e10102012d00226e0212038f111e05e12cf40e131e1d2e102e19af11054f1412cf19af8e6121202d4e10e6001e199f311e04e10d0e10199f07bf07bf0e0171f1103af199f3e171f08e7be100e100e1d9f170f015103e10e0470f0e0101101d9f1c1c04aaf00330e00e170f0504a6f2e01d9f049f049f0e10e170f121d20e022111e02112112e01e198f0e10e01d8f11044f198f1d8fd1166101211e04e11e0101d0e10198f032f032f2e00e1d8f0604a5f0e01d7f14ff0e21220e1221d7f1d7f1114ff3e21d7f050f050f2e10e14ff11e24a2f21e1221d7f049f049f1e100e14ff12101102ee21e0fef10100e16ff044f0fef0fef0e13e2043e24220fef0fef246ff16ff6e21e0fef4a9f88452f0e16ffcb1e2441e197f1e0daf197f2e0daf9e20e02e24e0ae2197f0e05b0e02e0da,0xe107f1e65e101024ff090f090f0e024ff3e130f04e73e10e0472f002d0021e01010024ff6c6c10e033111e02023110020e130f1e70e10e1def1d6e00e0eef11def2e0eef1e017ee28c0e030e01def0e01a0e00e22e0eef0e0ce21e100e216f215f0151014c4f4e10e0216f05af05af0e10e215f121d5e1010030e0464f0e10101010e04b5f10e01e1ddf0e10e02a8f11059f1ddf2a8fd1166101213e04c3f2e10211e021002e10104c1f00331e10101010e019ef19df0e211e21e11e219ef05af05af1e100e19df1210115e21e19ef1e119df19df17c1e2112e21e19cf10101dcf44059f19cf1dcf0e17e2041e24400ee219cf04ef04ef44c0f8840e1dcf41e24bcf212241e19bf1e0dbf19bf2e0dbfae22e07e202ee020e05e219bf0e05b0e02e0dbf0e02e2be00e081f2e11e081f0e092f1081f6e092f5e208e2dc6e2dbe24e081f0d13031d02e092f12a06e2dc2e11e081f2e101022081f092f092f11059f0112e02e20e0222e04e20e1010d11e0311e04bff00300300463f0e10101e20e1441d10d0e101014413e106f011003ee2006ee22e106f04bdf0e0462f01e214f103e24acf2d20e12ff10e0d0012ff2e030e020e012ff0e01a3e00e074f112ffde074f00117d10e12ff70e0d1e020d0e00e074f7d0aee043ef2e00e05af3e10100e0e3f13e05af01105e25e05af003131005e0e3f0e2dde205e249ff03ee28ad7e,0xe1d111e060f1e11e060f22060f6e04bf220e124dff18e24d6f14e2060f1a1a1058f11311311011d113113114d8f110e04bf121d114e21e04af881040341026fd88d484dd81e04af8814dbfd0e81dd88d8d1e04af220e03df2a04af6e03df0e10e2824def8ce24d5f84e21e02ff5e31e02cf02ff2e02cf1e3202020202e302020d0d00e02ff03e02cf2e01e02ff33d0e3d34e02ff31e02cf02ff3e02cf2e37b3d0e2d0e22e02ff0e22e02cf02ee24d4f3be2ddd0ddd04e02ff03e02cf2a05e21e10ef5e31e09cf10ef2e09cf1e317ee21efa1e3d1e301e6bfa2e6b0e30d2d20efa2d1e320e6b2d0d00efa020e3000e6b020447f20efa136e00e6b1fa2e6b1e002ee200220022002200226e0220022006e2d0e0d0e0fa0e01a0e08e22e6b0e02e22e020e0bbf110110110100e132f13e0bbf01101cee24e0bbf1003131003e132f2a102ee29e0eff8800340080440080809e0aef0eff2e0aef088029ee2150f14cef0e10150f150f108f108f150f108f108f10e514c4f0e10150f150f11473f11108f55100150f1c1c14cbf11331100e108f1e50e100150f090f090f0e10e108f10e52d1122114e08c11211d10e02a9f217f0a0a03e11e0101002a9f043f043f11e00e217f1e0a3e10100e1010201002002462f004b2f10e02e131f3e103e107f131f107f4e6121202d104c3f0e10131f131f11107f6612e0131f032f032f1e100,0xe3c13d10e01cf13c00ee01cf2a150ff17509f508f10e3c734e0f34d8f1774f3fd210e01cf71e11e3c0e311506f34fdf121d1214aff11e01cf1e70e060f11d11d11e060f0e04bf1060f6e04bf0e2507f4e24dff03ee2505f9e24e060f14f7f131314d8f13e04bf2a12507f2d2d9e29e04af884dbf4e8f884f3fd8dd8dd1e04af9e03df04af6e03df507f22d7e24def0bee2504f8e21e10ef5e31e09cf10ef2e09cf1e35e23be237e21efa1e3d2e31e6bfa2e6b1e3d2d20efa234d4f30e6b2dddd1efa0e21e6b2dd20efa130e1d2e30e6b1fa2e6b1e35e205e24c8f0e24b1f24efa1e2331e24e6b6e2d14c6f0d14aff04efa00e22e6b12a05e233114413e314f5f2e314413e021f1e34f0f144ebf410e021f0a4e1f2e30e04cf0a1e11e021f1e11e04cf1e0a3314e021f404f5f3e31012e04cf12a42104058f124012121010e3c13314e3c1314f9f0e3112e3c3214f9f1e321010e01cf13cbe01cf2e34eff174eaf4e9f10e3c70177026fd214e0f2e30e01cf71e11e3c210121013311474f11e01cf1e70e095f130e1d2e30e109f13e095f1e310a4e5f10e095f0a0e00e109f0a2e10102e31101010103314e095f03d12e109f12a0214dbf0d120d02020463f00e094f11d33112e094f0e314e094f03d10e06df1094f00ee06df2a1174e4f10e094f70e04d8f077dd200e06df72e1010310114d7f30020d020451f1101010101d0,0x520f51cf1e8b220e04dfcb881e22eba11dd00538f1002eba02e3b1ba6e3b11e04eba122d0313d1003e3b2a1d15dd10eba53b014ddf100e3b531553d2110110110100497f00475f11010210021011010baba533f0e0532f0e00eba03b3bba1e3b0e01eba0e030d30d0e00e3b7bdd054e3f04dcf03232ae051ef0e00eba0e00e3b05a51ef012e01e09dfd6e01e036f09df2e036f1e0d440a0e09df0a0e04dbf000e036f0a03ee05a0009df0e01a3e02e036f0e0058fae0beeb52cf6a6a00342d00d6a044d000eeb0be5aeb5e5a03d663466dd6d460eeb65a064daf6a00e5a62d660066dd006006006062e060600e60e03eeb3523f0e023522f0e02d0e0d0e00eeb03e5aeb1e5a03232dd064e2f04d9f02d9e03b51ef0d3e00eeb0e00e5a06a2e00efb10e0d00fb2e00e5c1fb6e5c0017d10efb70e04d8f000e5c705ee03b00dfb1e01a1a4e02a2a1e0d5c1e0026f00d2e022e01e0f4fd6e01e055f0f4f2e055f1e001ee2002e2ce07e2d0e0d0e00f4f0e01a0e08e22e055f0e02e22e020e10af10e24e10af1ce31010e0dcf110af8e0dcf2a11e32cee24e151f1144101ee32e11af42a11441151f2e11af1e329ee20e021f12e31513f2e30e04cf13e021f1e3510f10a50bf50af11e021f34e1f30e04cf0a1e11e021f2e311e04cf1e0a3315e021f3513f15e04cf214dbfd4f7f10a0ad121214c6f10e3c131513f0e312e3c0e314,0x5f3b564fdd00562f000eeb00e5a04daf4e2f4d9f1e01efb1e5cfb2e5c548f7d70efb70e5c703ee0d00fb2e01e5c004d8f5e03b00dfb1e05b5b1e07b7b1e0d5c1e0551f550f00d2e025e01e0f4f1e055f0f4f2e055f9e2002e24e07e2d0e0d0e00f4f0e05b0e02e055f0e02e22e02dae025e01e21e19ff1e0def19ff2e0defae21e0ce2dae020e03e2d0e0d0e019ff0e05b0e02e0def0e0449f21e01e21e0ddf1e075f0ddf2e075f54ff5541f50e0ddf50e075f55050505050500e50533f52ff052cf523f02e0ddf02e075f00e3518f0e042ff1e00ddf0e35b0e32e075f0e320e3d0e300e32300d331e133f1e0aff133f2e0aff54ef0a540f0a0e133f0a0e0aff0ade053bf53afce033e0300133f0e05b0e02e0aff0e021e0dd00ee025e09e096f9e06ef096f2e06efd2e32354df653ff60e096f60e06ef62322e3d3006060606060600e603d3538f532f0522f51df00e096f00e06ef00e31e01e11bf30011bf0e05b0e01e07df11bf7e07df0e054cf753ef70e11bf70e020d0d0e00e07df70bee052bf0e011bf7e022e01e07df0035e0dddd2e029f2e053f2253df0e24dff17e21e029f00d33d33d00d0e053f7b253df02d2e2537f1531f52ef529f528f521f11e029f220e053f7c111e2313052ef03d3010221e8b3d30d03d30d0dddd1e8b0e04df7b8b2e04df53df2d3e24def8be23d3040343051cf0536f535f530f4527f4,0x11a1f1a0f11582f10a0a0e11a1f043f043f1011331100e1a0f144e11e1a1f111a0f1a0f1045f0a0a12d5e12e172f4e13e11cf172f11cf61120e1661d1e1172f032f032f157df11331100e11cf66120e12d9e11e0f1e0f111e0f063f063f0e11e0f3e136f0e1581f17711212d170e11e0f6c6c1011331100112123110020e136f777e100e21e135f1441141d1d11d11e135f1e0f0f1441135f6e0f0fdd22040f17ee21e063f1e045f063f2e045f0bee2539f057df00e063f00e045f07e20e063f1d0e0d0e02e063f0e00e045f1063f7e045f0e01bee23b0e030e0063f0e01a0e00e22e045f0e0de21e1dff5e31e134f1dff2e134f1e309ee22e36e21e029f1e053f3e029f0e2579f0fee25e029f5e053f2579f2d2d6e2577f576f571f56cf56bf548f1e029f1e053f24dff2e2354af0571f554fd0548f0e29e8b9e04df3e8b579f22d1aee2558fd0544f3543f0563f575f574f544f56af569f563f1e8b1e04df24def2e23eba3e3bba2e3b0e05eba5e3bdd5dd50eba50e3b53d55558fd0e50050050505050550055000e50570f56ff00565f564f002eba02e3b0565f5a564f4ddf4e3f4dcf55cf0e055bf01e09df1e036f09df2e036fd0a544f0a0e09df0a0e036f0ade0ddbe04dbf3e05a0009df0e0eb0e02e036f0e0556f555fde0beebbe5aeb2e5a554fd663d66dd6dd60eeb60e5a62d660066dd00600600606060600e6056,0xb596f593f596f7583f7542f4e6f51cf24ecf770707749bf47cf2d2476f551e153f152ff40341040e8153f153f0e152f061f153f152f152f80e1515541f8101055847bfdd8ac8153f8b8b8440e152f82853cf2d228441e1a5f3410104048441e2f44051f1a5f1e2f1144582f10a540f4e5f10100a422104034121e41a5f8b8b4ac40e1e2f42244dd12d22404421234421e4665e137f8834101d400e482e1a4f44054f137f1a4fd4d442420e161653ff824242d4d101066771eac104034108448acacddd881eac440e121f03afac3e121fcb0e17581f1753ef4e4f51cf24ecf210107749af47af2d2452f0e21e056f1441141d1e11e056f1e040f1441056f6e040f24258bf2112111e056f1e11e040f4e20e056f2e10e040f1d12d110e21e056f152ef1d0e040f7c056f040f3e20e056f2579f53df22507f1220e040fbe21e056fd8851cf0e040fcbd2d4e21e1a3fd4401e1f440c5f1a3f1e1f4246e2041e2445e21a3f8b8b4d8840e1e1f44bcf24241e08ff5e01e067f08ff2e067f1e001ee20e03e2ae004ee208ff0e01a8e02e067f0e02e22e00e21e08ffd0d01e067f08ff08ff58bf2d3e2042e240e208ff08ff2479f067fbe21e08ffd88476f0e067fcb1e2441a2f1588f1e11a2f1a2f11df11df1a2f11df11df1e1550e11a2f1c1c157ef11331100e11df558e11a2f063f063f0e10e11df12211d510e203113b1123e1d1e,0x43f043f4004331400e173f41100415b1f14004421234421e43e157f450e46a2e13bf4157f13bfd464424212e624242d40e65a4421234421e4157f032f032f45b5f04331400e13bf4115b3f0415b0f1406a446a156f156f6a6a1e156f44156f3e13af031f1ce7ac7156f6c6c7007331705a5fd70e13af71107715aff7701442e11e155f1441155f6e0fff04ee20e155f2e10e0fff1d2e2040f05ee2580fd221e068f5b6f052df00e068f01e031f068f5e031f015ee21e068fd0e0d0e02e068f0e030e05a0e0068f0e01a0e00e21e031f068f01ee031f0e02bee21e1e4f5e31e139f1e4f2e139f1e315ee21e10ffd0d00e10ff01e0f5f10ff5e0f5f015ee21e0e4fdddd1e0e4f1e0e1f0e4f6e0e1f13ee23e51e154f5adf42e844154f154f1e138f154f138f138f80e1515545f8158ff158df55847df030f030f8ac228154f8b8b8440e138f82853cf2d228441e1a7fd484040441e3f44036f1a7f1e3f452ef0e40a544f4e8f0a4400a4344527f441a7f8b8b4030f40e1e3f45a2f5a1f4d2240444ebf1e48b48b44d42e1a6f8834145a7f4844d47e10bf1a6f10bf59ef459df114416543f824242d4d14158cf641e072f0e059ff00072f2e030e020e0072f0e01a3e01e030f072fde030f0e0593f7072f70e072f70e04e7f1e020026f0e00e030f709ee03e71e072f8040d4844072f072f1e822ac1e072f441e030f072f3e030fc,0xeaa15e00e8a1aa2e8a1e002ee20e00e20e02200227e02200220003ee2aa0e01a8e02e8a0e02e22e020eaa2e11eaa0e8a1aa6e8a5b8f22595f590f220eaa257bf547f250df120e8a2d110e21eaa1e11e8a2d11e24eaa101d1d1014e8a1591f595f590f1e2aa8a2211e20e120e11eaa1e11e8a9e21eaa1e18a8a17c1e211220eaa1e100e8a1213e2011222e039fdddd1e039f1e028f039f6e028f17ee20e039f2e11e039f0e028f1039f6e028f0e2594f1bee24e039f1d1d1d1d14e028f12594f28a28a2251f175f2214e2251f168f168f1e100e175f1210114e2251f029f029f2e10e175f14a2f218a110e2174f174f5bdf40e6a174f174f11ef11ef174f11ef11ef6a16e576a174f068f068f6a440e11ef031f5e585174f1c1c55b6f05331500e11ef5115b4f5515b2f55059af6a5d46a44250f173f12e0a44250f068f068f4740e173f42244d0a10a0a220e4250f0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 225 [0x20781345743d2013457e868201457e82cfd013450820f913457e820f9134508a0d2013457f82013457bcd013456e9013456e92013457201a845c87e8201a845792d201a8345082013b8457201a83b84508b1d2013457681820134508e8182013450818201345c80818201a8345082bc013457182bc01345088b182013450818201371d4508ba182013450809013456]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 501) (nx := stop_x_7) (dH stop_P 1482 1534 [0xe020e0d2e02e10e1e9f15af15af1151154ff4e11e9f1c1c15d6f11331100e15af1815cbf0e15c5f2e11e9faaaa0e10e15af122115d4f5d3f3e101021121133e11abf1aaf10a1154ef2e11abf043f043f1030e10110e1aaf14100e15c4f2e11e1abf111aaf1aaf18a252ef121e1586f1e11e1a9f3e11e8f118a1a9f1e8f546f112161154df120e12d1e1587f1e11a9f032f032f1030e151df110e1e8f1415caf0e15c3f4e11e7f1e7f111e7faaaa0e11e7f3e13cf1171154cf112125cef15cdf8e11e7f6c6c101133110e023112120110e13cf1ac100e15c2f1100e0a6f1d6e00e07cf10a6f2e07cf1e010a592f10e0a6f0a0e04eef000e07cf0a20e030e00a6f0e01a3e02e07cf0e020e0058f0dee00e10a6f0a6f10a1154bf1e121e0a6f1107cf07cf18a252ef125e10e0a6f15d5f0e10110e07cf1592f131100e15c1f2e10e176f159f159f1151154af4e10e176f1d1130e10e159f1815c7f0e15c0f0e14eff11176faaaa0e10e159f1dd1d11220e102e121e158f1e1158f1e6f1e6f118a1611546f112549f6e10e158f100e13115d1f110e1e6f1815c6f0e15bff2e10e1e5f1a8f1a8f11711548f4e11e5ffbfb100e1d110e1a8f151cf100e15bef110537f11d1e5f10eaa1e18a8a11d1a8f11dd1d11220e13111eaad0d00eaa01e8aaa7e8a2591f20eaa257cf0250ef4edf20e8a2414f40ef00e20eaa2e00e8a0204bbf2,0xe01a8e02e08bf0e020e0d3e01e08af1e35e0f2e31e065f08af2e065f1e3546f5bbf659ef59df60e08af6554f5e30e065f664c9f64b3f1e08af1e31e065f3e60d5a52af2546f5e08af4e322554f35e065f0e30d1e60d1e1eaf5e31e13ef1eaf2e13ef1e315ee21edb1e35dff1e301e4cdb2e4c0e305d7f5baf59cf585f1edb553f1e301e4c4cdf0457f00edb2e00e4c0d0d00edb136e00e4c1db2e4c1e01659bf10edb600e3000e4c64cdf0e04b6f0e02edb8e02e4c0e0442f0e0427f0e020e0038f0e0db0e01a8e02e4c0e020e0d6e02e0f2f31441d3d0e310e0f2f00f1f2e314410f2f5e0f1f0d2e314411e0f2f51df05ddf5dcf5daf01e0f1f31011d303e10102e10101010144132e0114411adf2e0b0f0e0114411e1adf0e05d9f001e0b0f03ee03001adf2e05e0b0f2e0d7e0d01acf0500e1acf0e01acf3e13df01100770e0778e017ac11acf6c6c70e033070026f070e13df73e01e046f887724ecf34faf5e046f85d9f0d83e046f077d0024f3f88001e026f046f00ee026f805cef5cdf74ecf584f70e046f70e0551f0550f074f3f8000e026f7707070707700770e049df0047ff0707070770017ac11e046f00d0046f2e034f2f00800e046f0770d00046f7e026f0112e04f2f1e07ce00e15bf15e00e0bcf115bf2e0bcf1e017597f10e15bf70e04f1f000e0bcf74ccf02ee0440f2e030e020e015bf0e01a8e02e0bcf,0x1e05df35f2f1e32e05df31e05cf05df3e05cf2e30d55253cf3b534f5e05df22558f5e35e05cf5d4f5d3f553cf589f50e05df5558f5e30e05cf50e354caf54b4f1e05df1e3481f31e05cf550d550d446f5542bf550e15df15e00e0bdf115df2e0bdf1e0155a3f10e15df500e3000e0bdf54cff02ee0445f2e08c0e020e015df0e01a8e02e0bdf0e020e0d2e01144114413e0c9f15bdf44588f11e0c9f1e15cf4cef104b9f0e10101010101009e31d5e312e0c9f01e15cf10152ff05f0f105eaf0e0464f05e2f3d110e02aaf218f110e03e12aaf043f043f10e0331100e218f105e10100e1010e0110e0058f12e00e082f1d0e15def110100e058f1082f2e058f0110213131215e082f0d021224f7f1005e058f15bcf0a5a2f5a1f10e082f0a556f0555f014f7f1000e058f0a0e02e10102e10102d210021dd01101010e0082f058f1e11e082f0e033110058f058f1051f110e010e0d11e02e10105def0e101020e17e00e13ff1d6e00e08bf113ff2e08bf1e010a5a0f10e13ff0a0e04f6f000e08bf0a0e04b8f0013ff8e01e08bf2e0429f0020e030e013ff0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 207 = stop_d_8.length := by decide +kernel
def stop_d_9 := dS 206 [0x682013457e82013457201345c87201a83457182013457eb20134572013457724b0134576201456620134579b20134572010845620130845729a0134578a2013457a92013457201345dc739201345719201345799201345720133a4575820134575920134570b2013457204913457da2013457]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 207) (nx := stop_x_8) (dH stop_P 1026 1486 [0xf1e24e09af0d0303042bf03e059f057f022417f0dd22044f442f02059f29e07bfd232e2d2d2dddd1e07bf9e07af07bf6e07af12ee2446f03ee21e066fd0d00e066f01e044f066f5e044f0d2d20e066f2d02dd20e044f0e2442f0d222e066f0441f00242ef01e044f202418f240df2e24e066f0d03030428f03e044f057f022416f0dd22059fd01e185f303030301e0d0f185f2e0d0f033005ee2d2e23de2d0e2d0e2185f0e20c0e20c222e0d0fbe21e123f1e3d2e31e09ff123f2e09ff1e3d2d20e123f2d1e320e09ff220202020322e320201e2d0e3d0e3123f0e30c0e30e22e09ff0e320e3d3220c331e0faf22d0e2d24e0faf8e321e113f0faf3e113f2e2057f1e3013ee23e37e21e0cd303d00e0c01e0cbf3e0c0330d2d20e0c2d02d320e0cbf2d202d02020220e30e2020cc0e2409f2ddd0ddd04e0c00e23e0cbf057f022415f0dd223301e0c0fdddd1e0c0f1e085f0c0f6e085f02ee2d1e22e0c0f2e2d2085f085f8e2d0e2d0e20c0f0e208df0e2dd1e2d31e22e085f6e21e099fd0d01e099f1e0a2f099f5e0a2f005ee2d05ee2d0e2d24e099f0e230e2d20e0a2f0e2057f4e21e080fdddd1e080f1e0b6f080f6e0b6f22d0e2d24e080f0e230e2d20e0b6f0e2057f09ee2d06ee21e0bffd0d01e0bff1e084f0bff6e084f02ee2d1e22e0bff2e2d2084f084f8e2dd1e2dd1e20bff0e208df0e2dd1e2d31e22e084f5e20,0x16fd1e114fdddd1e114f1e0a0f114f6e0a0fd17ee2cb22114f0e21a0e2dd1e2d31e22e0a0f3e2d2e2d5e29e04ef3d47ffd3ddddddd1e04ef9ecb04ef6ecb49cf7c49bfdd22493f220e04ef248ef482f2475f46cf20ecb0e2417fd22dd2245cf2244af1e04ef243cf2432f1ecb1e21e10dfdddd1e10df1e09bf10df6e09bf1e2dde27c2210df0e21a0e2dd1e2d31e22e09bf11ee21e5b1e7b5b2e7bd2d20e5b20e7b2245bf2449f1e5b1e7b1e2dddd1e5b1e7b2a46bf46afd22d1e5bd3d0d3d04e5b01e7b5b9e7b0d2d20e5b232246bf346af3220e7b2202020202243bf322431f020201e2ddd0ddd04e5b00e23e7b2a00e3d01e2415f01e187f5e31e0d2f187f2e0d2f1e35e230dee2d0e2d0e2187f0e21a0e22a3222e0d2fbe21e1a3d3d1e1a1e2a1a6e2ad2d20e1a246bf7b46af0e2a2245af2448f1e1ad232dd1e2a1e21e1a33d0e3d34e1a0e3d0e3d34e1a30e21e2a1a03ee2a3d2d20e1a237b3d3d1e3220e2a22459f2447f1e1ad320e322d3d320e322430f31e2a1e21e186f303030301e0d1f186f2e0d1f03307e20e33e2d0e2d0e2186f0e20c0e27b7b222e0d1f11ee21e090fdddd1e090f1e086f090f6e086f03ee2458f3e22e090f2e242ff2086f086f7e2044f22090f0e20c0e2d0e230e22e086fbe21e09afd0d00e09af01e059f09af5e059f0d2d20e09af2d02dd20e059f2d1e2442f02022e02020421f0e240a,0x1e1c4cef3e32e1c31e061f1c3e061f2e34bff4affdc497f1e1c487f2e31e061f464f45ff451f2c1e1c1e3435f31e061f425f41af414f40cf03af331c0e31a3e32e061f0e320e3d0e3d0e320e31e043fd1e34c4f030301e051f043f2e051f03304bef4aef49ff496f1e043f486f0346ff301e051f463f0450f00e043f2e00e051f0424f0413f00e34e043f003af4c4f03e051f2a02d47ff0dd20d0202042bf03051f39e032f4e34c5f3e39e054f032f2e054f1e3d2e3234bdf4adf49ef495f1e032f485f2e31e054fd322e3d3d3462f45ef44ff44cf1e032f1e31e054f423f419f412f40bf1e6c334c4f0d332e6c00e34e6c0051fd01e03af6c00ee03af2a04bcf4acf49df494f1e6c484f0346ef3047cf02ddd201e03af461f044ef00e6c0043ef33434f020d020428f00e03af0422f0411f01e050fdddd1e050f1e7c050f6e7c4abf2249cf49bf220e050f248ff483f2476f46df20e7c0e245df2244bf1e050f243df2433f1e7c4e25e050fdd3d3d47cfd5e7ccb49cf49bfdddd22d2d24]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 26 = stop_d_9.length := by decide +kernel
def stop_d_10 := dS 7 [0x2013456]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 26) (nx := stop_x_9) (dH stop_P 1026 43 [0x1e08dfdddd1e08df1e057f08df6e057fdddd1e08dfdddddd1e057fdddd1e08dfdddd1e057fdddd]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17867036759686329139
def wit : Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [6, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 34) (p3 := 35) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129301__k13

theorem PEqualNP.Outside.V_meta_129301__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17867036759686329139 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17867036759686329139 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129301__k13.upper, PEqualNP.Outside.V_meta_129301__k13.lower⟩
