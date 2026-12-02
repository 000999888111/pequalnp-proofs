import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127602__k13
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
def w0 : Nat := 18446462603027742720
def w1 : Nat := 18374966859414961920
def w2 : Nat := 14757395258967641292
def w3 : Nat := 17361641481138401520
def w4 : Nat := 12297829382473034410
def w5 : Nat := 17361641477096079360
def w6 : Nat := 18446744069414584320
def w7 : Nat := 187647121205930
def w8 : Nat := 18374686483949813760
def w9 : Nat := 17361376567555522560
def w10 : Nat := 1080880407521591040
def w11 : Nat := 18229723554386857164
def w12 : Nat := 868082077290777804
def w13 : Nat := 17294086455919964160
def w14 : Nat := 1081144286285725440
def w15 : Nat := 17294086451893370880
def w16 : Nat := 17293822573129236480
def w17 : Nat := 1152640033925038080
def w18 : Nat := 9838263505978427528
def w19 : Nat := 48038393173158570
def w20 : Nat := 13889313184910721216
def w21 : Nat := 1085086039514480640
def w22 : Nat := 18446650250148948650
def w23 : Nat := 18374966855136706560
def w24 : Nat := 17361376563513262080
def w25 : Nat := 723578337436019370
def w26 : Nat := 18442521884617670400
def w27 : Nat := 18374702976624295680
def w28 : Nat := 71776119077928960
def w29 : Nat := 18442505391943188480
def w30 : Nat := 1081144290312257280
def w31 : Nat := 18446462598732840960
def w32 : Nat := 17365598688180633600
def w33 : Nat := 1080880403494997760
def w34 : Nat := 11577242444125307050
def w35 : Nat := 17294102944567852800
def w36 : Nat := 17361464872083148880
def w37 : Nat := 11574438689463380650
def w38 : Nat := 72057589742960640
def w39 : Nat := 18442520853841248000
def w40 : Nat := 18374686479671623680
def w41 : Nat := 1081057059526475690
def w42 : Nat := 18446727516610560000
def w43 : Nat := 280375465148160
def w44 : Nat := 67818908009165040
def w45 : Nat := 18374779942438196480
def w46 : Nat := 1084258158795096012
def w47 : Nat := 18432388630850633676
def w48 : Nat := 71777214277877760
def w49 : Nat := 1152640029898506240
def w50 : Nat := 3689292520605548544
def w51 : Nat := 18374686483949879040
def w52 : Nat := 18432388629994982604
def w53 : Nat := 723578340130859690
def w54 : Nat := 4539697694678990592
def w55 : Nat := 4557361348983324672
def w56 : Nat := 18229670571670293708
def w57 : Nat := 67555025202708480
def w58 : Nat := 67818907993374720
def w59 : Nat := 14973624116224786380
def w60 : Nat := 47851476196393130
def w61 : Nat := 9259542123273814144
def w62 : Nat := 67555029245030640
def w63 : Nat := 1080863914847109120
def w64 : Nat := 18374702972597702400
def w65 : Nat := 4042322160
def w66 : Nat := 57421774858276044
def w67 : Nat := 3674993371882992384
def w68 : Nat := 14699973487531969536
def w69 : Nat := 17361464868040867840
def w70 : Nat := 18216212549346315468
def w71 : Nat := 14700029562624999168
def w72 : Nat := 187649984473770
def w73 : Nat := 264913582817280
def w74 : Nat := 17365775340185518250
def w75 : Nat := 18229723555195321596
def w76 : Nat := 18374967589559402410
def w77 : Nat := 71776123356119040
def w78 : Nat := 3038287259199220266
def w79 : Nat := 3689348813882916864
def w80 : Nat := 17294087486712115440
def w81 : Nat := 18374950366740480000
def w82 : Nat := 2459565876494606882
def w83 : Nat := 17293910534059479040
def w84 : Nat := 17361652515162073770
def w85 : Nat := 18374686483966525440
def w86 : Nat := 18378908604574924800
def w87 : Nat := 18446639255032627370
def w88 : Nat := 18446726485818408960
def w89 : Nat := 922126097452944588
def w90 : Nat := 11574427654092267680
def w91 : Nat := 14757170082422194176
def w92 : Nat := 17940239237504338056
def w93 : Nat := 264917625139440
def w94 : Nat := 868082074056920076
def w95 : Nat := 868294004923223244
def w96 : Nat := 1081056325355482880
def w97 : Nat := 13835338433968537344
def w98 : Nat := 13892690936171643084
def w99 : Nat := 17578572588084568610
def w100 : Nat := 18378908608617185280
def w101 : Nat := 57421771435671756
def w102 : Nat := 723401728380766730
def w103 : Nat := 868294008157031628
def w104 : Nat := 12297641735351828480
def w105 : Nat := 13889366167627297008
def w106 : Nat := 281470681743360
def w107 : Nat := 57646071807790284
def w108 : Nat := 4539628425446424576
def w109 : Nat := 17294086455935693040
def w110 : Nat := 17364755348800143564
def w111 : Nat := 18432332555757604044
def w112 : Nat := 18446556422293422080
def w113 : Nat := 57646075230342348
def w114 : Nat := 67555025218437360
def w115 : Nat := 67818912035696880
def w116 : Nat := 70932776476213452
def w117 : Nat := 1085367505901322240
def w118 : Nat := 1152827677019712170
def w119 : Nat := 3472328296227680304
def w120 : Nat := 11529402693189675690
def w121 : Nat := 14757451334060670924
def w122 : Nat := 17293822569102704640
def w123 : Nat := 17293822573144965120
def w124 : Nat := 17293822573145026800
def w125 : Nat := 17348130476094714048
def w126 : Nat := 17361377594305413120
def w127 : Nat := 18374689782484710144
def w128 : Nat := 280379743338240
def w129 : Nat := 1085086035472220160
def w130 : Nat := 13892479829939060940
def w131 : Nat := 14699749187159851008
def w132 : Nat := 17361376567555584240
def w133 : Nat := 57702146900819916
def w134 : Nat := 67553994426286080
def w135 : Nat := 578862669948815496
def w136 : Nat := 8608349214746279936
def w137 : Nat := 11718966712524218914
def w138 : Nat := 14757395255531667456
def w139 : Nat := 14757432788391882478
def w140 : Nat := 17294098181180684970
def w141 : Nat := 17348130472055537664
def w142 : Nat := 17361377598347673840
def w143 : Nat := 17365863601763450880
def w144 : Nat := 18158790777910643712
def w145 : Nat := 18432332554901966028
def w146 : Nat := 18446479095702224640
def w147 : Nat := 264913582878960
def w148 : Nat := 720763590352612010
def w149 : Nat := 1148699311488433920
def w150 : Nat := 3472328295419215872
def w151 : Nat := 3674937296789962752
def w152 : Nat := 8102099357864587376
def w153 : Nat := 9838113388281462784
def w154 : Nat := 17293822573129297920
def w155 : Nat := 17361564210634468010
def w156 : Nat := 17365599783380582400
def w157 : Nat := 17578658684998975488
def w158 : Nat := 18162168529184148684
def w159 : Nat := 18374779938159984640
def w160 : Nat := 18378908608601456640
def w161 : Nat := 18389041707765399552
def w162 : Nat := 18442240478360371200
def w163 : Nat := 48038396025285290
def w164 : Nat := 768614333720210090
def w165 : Nat := 9838301035402668714
def w166 : Nat := 14916149569036287744
def w167 : Nat := 17361641480329937088
def w168 : Nat := 17361657969770561280
def w169 : Nat := 18084954904991541930
def w170 : Nat := 18229445395124846592
def w171 : Nat := 18374967950353367040
def w172 : Nat := 18442520853825519360
def w173 : Nat := 18446463693949501440
def w174 : Nat := 4294901760
def w175 : Nat := 176652004884650
def w176 : Nat := 48038393162017450
def w177 : Nat := 67818908009103600
def w178 : Nat := 67835465092300800
def w179 : Nat := 71964131254599680
def w180 : Nat := 1084258157989789644
def w181 : Nat := 1152921500311879680
def w182 : Nat := 4919281870686178508
def w183 : Nat := 8101975731525910528
def w184 : Nat := 12249978636421081770
def w185 : Nat := 14771525306237779968
def w186 : Nat := 17294087143114731680
def w187 : Nat := 17294087482685521920
def w188 : Nat := 17361640450346250240
def w189 : Nat := 17362220988446736384
def w190 : Nat := 17510262536618963712
def w191 : Nat := 18226345803934399728
def w192 : Nat := 18229688232575814860
def w193 : Nat := 18374874126792829610
def w194 : Nat := 18378925161421209600
def w195 : Nat := 18379188984082333440
def w196 : Nat := 18446687779573189836
def w197 : Nat := 18446742978492890880
def w198 : Nat := 67730947078922480
def w199 : Nat := 67741989171428090
def w200 : Nat := 67818907993436400
def w201 : Nat := 71209853406465228
def w202 : Nat := 144865785723136682
def w203 : Nat := 868085375825674188
def w204 : Nat := 1081057055499923370
def w205 : Nat := 1081144286285664000
def w206 : Nat := 1148435432724299520
def w207 : Nat := 2497847057451721386
def w208 : Nat := 3038428546443422378
def w209 : Nat := 3472275313511104512
def w210 : Nat := 3746994885677285376
def w211 : Nat := 4539644918120845056
def w212 : Nat := 9259588483150817962
def w213 : Nat := 12249977906276641280
def w214 : Nat := 12658122851646898090
def w215 : Nat := 13835321941294116864
def w216 : Nat := 13889101254044418048
def w217 : Nat := 13902824189954408688
def w218 : Nat := 14700010870927322624
def w219 : Nat := 17294097447009692160
def w220 : Nat := 17347865768670265344
def w221 : Nat := 17365863666171248640
def w222 : Nat := 18085043209519168250
def w223 : Nat := 18229446477456605388
def w224 : Nat := 18229670572478745804
def w225 : Nat := 18374702976624234240
def w226 : Nat := 18374967585281190570
def w227 : Nat := 18378908604322283520
def w228 : Nat := 18422724877122972330
def w229 : Nat := 18422817605466914560
def w230 : Nat := 18428941610357145792
def w231 : Nat := 18442521880591138560
def w232 : Nat := 264917609410800
def w233 : Nat := 45223643394910890
def w234 : Nat := 45223643405396650
def w235 : Nat := 67553998452817920
def w236 : Nat := 67555029244969200
def w237 : Nat := 67730947063152640
def w238 : Nat := 71963766199134890
def w239 : Nat := 72041097068544000
def w240 : Nat := 868346987639786700
def w241 : Nat := 868346990873595084
def w242 : Nat := 868349258616340428
def w243 : Nat := 922126094231669964
def w244 : Nat := 935637099272211660
def w245 : Nat := 1080863910820581120
def w246 : Nat := 1080880404300316416
def w247 : Nat := 1080880450471264170
def w248 : Nat := 1081056329382035200
def w249 : Nat := 1081145317077876480
def w250 : Nat := 1084434776440242158
def w251 : Nat := 1084522040780455884
def w252 : Nat := 1085099285193673932
def w253 : Nat := 3675217672255110912
def w254 : Nat := 3746713415867891712
def w255 : Nat := 5787213827046133840
def w256 : Nat := 6125175870115086080
def w257 : Nat := 11574251045037015040
def w258 : Nat := 13889348506721771744
def w259 : Nat := 13889359544787725034
def w260 : Nat := 14757448241684204748
def w261 : Nat := 14770906264008182988
def w262 : Nat := 14974187290325090304
def w263 : Nat := 17216961135462248174
def w264 : Nat := 17294087482685583600
def w265 : Nat := 17294098177154132650
def w266 : Nat := 17294104039784448000
def w267 : Nat := 17361588498421825728
def w268 : Nat := 17365019231590858956
def w269 : Nat := 17578570389061304354
def w270 : Nat := 18229710309516177648
def w271 : Nat := 18374967890207112960
def w272 : Nat := 18378344609832815820
def w273 : Nat := 18432107379212156928
def w274 : Nat := 18432388626559008768
def w275 : Nat := 18442510889501349120
def w276 : Nat := 263882790727680
def w277 : Nat := 278159262010572
def w278 : Nat := 280375465082880
def w279 : Nat := 45223646089751210
def w280 : Nat := 57571308439653580
def w281 : Nat := 57632877668204748
def w282 : Nat := 57632880889479372
def w283 : Nat := 67554338023669840
def w284 : Nat := 67730951105474800
def w285 : Nat := 67741641547492010
def w286 : Nat := 67741985129147050
def w287 : Nat := 71776119061217280
def w288 : Nat := 71964131254643370
def w289 : Nat := 868084284903976686
def w290 : Nat := 868223364534947020
def w291 : Nat := 922112903313359052
def w292 : Nat := 935900982062927052
def w293 : Nat := 1080869412405269760
def w294 : Nat := 1080933180053143296
def w295 : Nat := 1081145321104408320
def w296 : Nat := 1084522862180368332
def w297 : Nat := 1084522866219483084
def w298 : Nat := 1085086036280672256
def w299 : Nat := 1085102532188962560
def w300 : Nat := 1085273686635686570
def w301 : Nat := 1085279201373716480
def w302 : Nat := 1085350953097297920
def w303 : Nat := 1138566057721397196
def w304 : Nat := 1152640030703812608
def w305 : Nat := 1152641064717189120
def w306 : Nat := 1152656526599520000
def w307 : Nat := 1152657617521213440
def w308 : Nat := 3732583368597753036
def w309 : Nat := 4539651515190613248
def w310 : Nat := 4539662510306893568
def w311 : Nat := 4543850550098067456
def w312 : Nat := 5497994422938029260
def w313 : Nat := 5787213829730529360
def w314 : Nat := 5787390436101386480
def w315 : Nat := 8102240645108789488
def w316 : Nat := 9259400836029612032
def w317 : Nat := 9259665749612490992
def w318 : Nat := 10127482910086532108
def w319 : Nat := 11574990609942970402
def w320 : Nat := 12659524728977861290
def w321 : Nat := 12682042727114713770
def w322 : Nat := 13816949832134142634
def w323 : Nat := 13835304349108068352
def w324 : Nat := 13835315344224348672
def w325 : Nat := 13889365961468866752
def w326 : Nat := 13889366164393426944
def w327 : Nat := 13889382454143287232
def w328 : Nat := 13892743712729788620
def w329 : Nat := 13902876966512554224
def w330 : Nat := 14178532589018825796
def w331 : Nat := 14757448035525786828
def w332 : Nat := 14916149568230969088
def w333 : Nat := 14916202344789114624
def w334 : Nat := 17293822573129248768
def w335 : Nat := 17293822573380960000
def w336 : Nat := 17293822573397606400
def w337 : Nat := 17293910530032926720
def w338 : Nat := 17293910534075207760
def w339 : Nat := 17293910534075248880
def w340 : Nat := 17294010216223910570
def w341 : Nat := 17294033679361818624
def w342 : Nat := 17294086455114645504
def w343 : Nat := 17294086455923109936
def w344 : Nat := 17294086455935692800
def w345 : Nat := 17294087139088138240
def w346 : Nat := 17294102947789078272
def w347 : Nat := 17294102948594384640
def w348 : Nat := 17307597460963651632
def w349 : Nat := 17348077699536568512
def w350 : Nat := 17351244343759601868
def w351 : Nat := 17361376566747070464
def w352 : Nat := 17361376567555584000
def w353 : Nat := 17361377594321142000
def w354 : Nat := 17361640446303928320
def w355 : Nat := 17361641481138339840
def w356 : Nat := 17361652519204354810
def w357 : Nat := 17364367969328169130
def w358 : Nat := 17364966248874295500
def w359 : Nat := 17365019231590809804
def w360 : Nat := 17365598692207165440
def w361 : Nat := 17365599787422842880
def w362 : Nat := 17509998653828248320
def w363 : Nat := 17509998653828297472
def w364 : Nat := 17578393774649966592
def w365 : Nat := 18014673391583296000
def w366 : Nat := 18062436906849446570
def w367 : Nat := 18158513700980391936
def w368 : Nat := 18158738002157816832
def w369 : Nat := 18161904646393482444
def w370 : Nat := 18216159773593488588
def w371 : Nat := 18216215847881211852
def w372 : Nat := 18229723551152999436
def w373 : Nat := 18374702972346040320
def w374 : Nat := 18374742559042843392
def w375 : Nat := 18374910784321932288
def w376 : Nat := 18374966855388430080
def w377 : Nat := 18374967585281146880
def w378 : Nat := 18375530908883288064
def w379 : Nat := 18379172491407851520
def w380 : Nat := 18379189044211875840
def w381 : Nat := 18386788988828188458
def w382 : Nat := 18424132250664676010
def w383 : Nat := 18432335853487181772
def w384 : Nat := 18442256971034853120
def w385 : Nat := 18442505391958982640
def w386 : Nat := 18442508690478084864
def w387 : Nat := 18442521884633399280
def w388 : Nat := 18446742974197923840
def w389 : Nat := 4026593280
def w390 : Nat := 176613081804960
def w391 : Nat := 193144679366570
def w392 : Nat := 225176545447116
def w393 : Nat := 263886817259520
def w394 : Nat := 3002396899453610
def w395 : Nat := 3377754494779596
def w396 : Nat := 38468243962768042
def w397 : Nat := 57571305017084108
def w398 : Nat := 57608834441325294
def w399 : Nat := 57702150323358924
def w400 : Nat := 57702150323371980
def w401 : Nat := 67730947063193760
def w402 : Nat := 67741645574023850
def w403 : Nat := 67741985129103360
def w404 : Nat := 67741985144875770
def w405 : Nat := 67835400667856640
def w406 : Nat := 67835465108029680
def w407 : Nat := 70932776479359228
def w408 : Nat := 71196662488154316
def w409 : Nat := 72041097068605680
def w410 : Nat := 191968863329059498
def w411 : Nat := 216439967516259072
def w412 : Nat := 792363097690933770
def w413 : Nat := 864968205586713600
def w414 : Nat := 868260890725363374
def w415 : Nat := 922337200464202956
def w416 : Nat := 1080863910820577280
def w417 : Nat := 1080867209355461376
def w418 : Nat := 1080880407537319680
def w419 : Nat := 1080880446444670730
def w420 : Nat := 1081057056305233834
def w421 : Nat := 1081144286034001920
def w422 : Nat := 1081144286285713152
def w423 : Nat := 1081144287091031808
def w424 : Nat := 1081145385528917760
def w425 : Nat := 1081620005992443818
def w426 : Nat := 1083871805267705770
def w427 : Nat := 1085366475109171200
def w428 : Nat := 1148611350558191360
def w429 : Nat := 1148682818829684720
def w430 : Nat := 1148682822840483840
def w431 : Nat := 1148698280712011520
def w432 : Nat := 1152641129141698560
def w433 : Nat := 1152654104237952204
def w434 : Nat := 1152833539381657600
def w435 : Nat := 1152833539381701290
def w436 : Nat := 2459715994191571626
def w437 : Nat := 3617008641903833650
def w438 : Nat := 3727573847591551146
def w439 : Nat := 3732639443690782668
def w440 : Nat := 3746920118886596608
def w441 : Nat := 4539644918120857344
def w442 : Nat := 4557414331699888128
def w443 : Nat := 4919131752989213764
def w444 : Nat := 5832250510525092080
def w445 : Nat := 6076574518398440532
def w446 : Nat := 8575134067975061248
def w447 : Nat := 9187061766998130688
def w448 : Nat := 9847833801217706154
def w449 : Nat := 10344486871501832192
def w450 : Nat := 12259548201515919906
def w451 : Nat := 12297829379609722880
def w452 : Nat := 12655308097842098090
def w453 : Nat := 12731870419501494448
def w454 : Nat := 13889348503487905792
def w455 : Nat := 13892704130311179468
def w456 : Nat := 13892743918888206540
def w457 : Nat := 14468034567615334600
def w458 : Nat := 14699762381299436544
def w459 : Nat := 14699823953950557184
def w460 : Nat := 14699974363705298124
def w461 : Nat := 14700011601071763114
def w462 : Nat := 14719114078010526788
def w463 : Nat := 14757170958595522764
def w464 : Nat := 14757245141270676548
def w465 : Nat := 14766740231632584704
def w466 : Nat := 14766965554206919918
def w467 : Nat := 14770959040566316236
def w468 : Nat := 14770959040569474300
def w469 : Nat := 14987135121265328076
def w470 : Nat := 15407048524798416128
def w471 : Nat := 15914838024376868060
def w472 : Nat := 16204198715729174752
def w473 : Nat := 16927600444109941482
def w474 : Nat := 17293910534311182080
def w475 : Nat := 17294086455919902720
def w476 : Nat := 17294087139088179360
def w477 : Nat := 17294089750428267264
def w478 : Nat := 17294098177154088960
def w479 : Nat := 17294100731585940684
def w480 : Nat := 17341849967159541930
def w481 : Nat := 17361376567539793920
def w482 : Nat := 17361376567555534896
def w483 : Nat := 17361588494379515904
def w484 : Nat := 17361641477096141040
def w485 : Nat := 17361658034195005440
def w486 : Nat := 17364367965301637290
def w487 : Nat := 17364755143450165452
def w488 : Nat := 17364755348800192716
def w489 : Nat := 17364755349608595660
def w490 : Nat := 17364843309730382028
def w491 : Nat := 17364983909779816652
def w492 : Nat := 17365019232399323388
def w493 : Nat := 17365032425730395340
def w494 : Nat := 17365598691401859072
def w495 : Nat := 17365687744310804480
def w496 : Nat := 17365863605790044400
def w497 : Nat := 17365880158845665280
def w498 : Nat := 17510259234862792704
def w499 : Nat := 17510839780226826240
def w500 : Nat := 17524614458678378496
def w501 : Nat := 17654379923751630080
def w502 : Nat := 18084954903644121770
def w503 : Nat := 18086362278533245610
def w504 : Nat := 18158790778715962368
def w505 : Nat := 18158791861047721212
def w506 : Nat := 18216159772788182220
def w507 : Nat := 18226345803113352192
def w508 : Nat := 18227471721021373684
def w509 : Nat := 18229445395933298688
def w510 : Nat := 18229458640804039884
def w511 : Nat := 18229459668362333196
def w512 : Nat := 18229670777828723916
def w513 : Nat := 18374950366757191680
def w514 : Nat := 18374967735588290508
def w515 : Nat := 18374967941746720716
def w516 : Nat := 18375530908880142336
def w517 : Nat := 18379002084285480960
def w518 : Nat := 18379013122351431680
def w519 : Nat := 18392683287056154624
def w520 : Nat := 18398611856975790080
def w521 : Nat := 18413247456256524032
def w522 : Nat := 18420002855699152640
def w523 : Nat := 18422818335611355050
def w524 : Nat := 18428964700101334464
def w525 : Nat := 18429010054955990784
def w526 : Nat := 18442240478360436480
def w527 : Nat := 18442257997800410880
def w528 : Nat := 18442334280446137600
def w529 : Nat := 18442505387664998400
def w530 : Nat := 18442521880339415040
def w531 : Nat := 18442521880591077120
def w532 : Nat := 18445899635085869004
def w533 : Nat := 18446462598985482240
def w534 : Nat := 18446479155831767040

def s0_T : Nat := 1880844493789993498
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,8,16]
def s0_QM : List Nat := [1,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w4,w453],[w473,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w4,w263,w3],[w443,w4,w3],[w4,w20,w3],[w119,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w4,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 2893606913523066920
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,32]
def s1_QM : List Nat := [1,2,4,16,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 63 2 6 64 65 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w18,w90],[w102,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w18,w4,w3],[w82,w4,w3],[w90,w4,w2],[w102,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 4 [4112]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w4,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 3182967604875373612
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32]
def s2_QM : List Nat := [1,2,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w2,w472],[w471,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w2,w263,w3],[w82,w2,w3],[w90,w2,w3],[w255,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w4,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 3327647950551526958
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32]
def s3_QM : List Nat := [1,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w4,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 7668058320836127338
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,32,64]
def s4_QM : List Nat := [1,4,16,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3,4]]
def s4_d_1 : List (List Nat) := [[w4,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w4,w20,w2],[w4,w20,w3],[w4,w20],[w94,w4,w2],[w119,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 1 [14]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 5 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w4,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 5) (nx := s4_x_2) (decHints s4_P 5 [274960]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 9404222468949967490
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,128]
def s5_QM : List Nat := [1,4,8,16,32,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 63 2 6 64 65 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w102,w18],[w82,w90]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w18,w4,w3],[w82,w4,w3],[w90,w4,w2],[w102,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 4 [272]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w4,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 10995706271387654296
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,16,128]
def s6_QM : List Nat := [1,2,4,32,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1 : List (List Nat) := [[w437,w4],[w445,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w4,w2,w222],[w255,w4,w2],[w4,w2,w75],[w119,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [16]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w4,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [12816]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 12442509728149187756
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,32,128]
def s7_QM : List Nat := [1,2,16,64]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_2 : List (List Nat) := [[w4,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 182961526633267850
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,128,512]
def s8_QM : List Nat := [1,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 4095 4 12 4096 68736258049 281474976710655 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 : List (List Nat) := [[w4,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 254457261656114056
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (1085102592571150095,4,[0,3,1],false) := mkSlice (w := 0) s9_B s2_B s2_L (by decide +kernel)
def s9_Z : List SliceD := [(1085102592571150095,4,[0,3,1],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,128,256,512]
def s9_QM : List Nat := [1,2,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 4095 4 12 4096 68736258049 281474976710655 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 : List (List Nat) := [[w4,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [110]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 621506232009623712
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s10_B s2_B s2_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[5,7,11],[0,1,2,3,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [32,128,2048]
def s10_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 8191 3 13 8192 67117057 549755813887 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w4,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [142]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 623758066183571624
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,32,128,2048]
def s11_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 4095 4 12 4096 68736258049 281474976710655 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := [[w4,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 644024573749102832
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s12_B s2_B s2_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[4,5,6,7,11],[0,1,2,3,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [16,32,64,128,2048]
def s12_QM : List Nat := [1,2,4,8,256,512,1024,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w4,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [190]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 1941081057943100144
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(3689348814741910323,4,[2,0,3],false),(14757395258967641292,4,[0,2,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(1,0,1)]),(1,[(2,0,1)]),(0,[(0,1,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[4,5,6,7,9,11,12],[0,1,2,3,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [16,32,64,128,512,2048,4096]
def s13_QM : List Nat := [1,2,4,8,256,1024,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 6 6 511 7 9 512 18049651735527937 9223372036854775807 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,2,1,6,3,4,5,7,8,9]]
def s13_d_2 : List (List Nat) := [[w263,w3,w365]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [6]) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 1 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w4,w2,w3,w365]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 1) (nx := s13_x_2) (decHints s13_P 1 [3]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 1 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w90,w4,w2,w3,w1],[w4,w2,w3,w222,w1],[w102,w4,w2,w3,w1],[w255,w4,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 12 [35528526398466]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 4 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w4,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 4) (nx := s13_x_4) (decHints s13_P 17 [3315741795556393486,48311810]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 3233633873789201632
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s14_B s3_B s3_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[2,1,3],false),(18374966859414961920,4,[0,1,2],false),(17361641481138401520,3,[0,1,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_3
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,0,1)]),(1,[(0,1,2)]),(0,[(0,0,2)]),(0,[(0,0,1),(0,0,2)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [32,64,128,1024,2048,8192]
def s14_QM : List Nat := [1,2,4,8,16,256,512,4096,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 8 8 1023 6 10 1024 1127000493261825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,2,5,1,6,8,10,3,9,4,7]]
def s14_d_3 : List (List Nat) := [[w4,w20,w68,w3],[w4,w2,w332,w3],[w119,w4,w68,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 3 [674]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 3 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w4,w20,w2,w3,w1],[w119,w4,w2,w3,w1],[w4,w68,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 3) (nx := s14_x_3) (decHints s14_P 21 [2598053782834141443,6623524]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 3 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w4,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 3) (nx := s14_x_4) (decHints s14_P 15 [7027714515300909838,1505]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 3237574583593610478
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,4,[3,1,2],true) := mkSlice (w := 1) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s15_B s3_B s3_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,4,[3,1,2],true),(18374966859414961920,4,[0,1,2],false),(17361641481138401520,3,[0,1,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(2,0,1)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,5,6,7,10,11,13],[0,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,32,64,128,1024,2048,8192]
def s15_QM : List Nat := [1,16,256,512,4096,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 4 4 127 9 7 128 72624976668147841 9223372036854775807 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s15_d_3 : List (List Nat) := [[w78,w2,w3,w1],[w4,w2,w332,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 2 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w82,w2,w3,w1],[w4,w20,w2,w3,w1],[w119,w4,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 2) (nx := s15_x_3) (decHints s15_P 7 [1363161870]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 3 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w4,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 3) (nx := s15_x_4) (decHints s15_P 10 [2218136487986222]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 9764515936781633410
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (18374966859414961920,4,[2,0,1],true) := mkSlice (w := 8) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s16_B s3_B s3_L (by decide +kernel)
def s16_Z : List SliceD := [(71777214294589695,4,[0,1,2],false),(14757395258967641292,4,[0,2,3],false),(18374966859414961920,4,[2,0,1],true),(1085102592571150095,3,[3,0,1],false)]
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
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(0,1,2)]),(0,[(0,0,1)]),(0,[(2,0,2)]),(0,[(2,0,2),(0,0,1)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,7,8,9,10,15],[0,2,3,4,5,6,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,128,256,512,1024,32768]
def s16_QM : List Nat := [1,4,8,16,32,64,2048,4096,8192,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 8 8 1023 6 10 1024 1127000493261825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[1,0,4,5,8,9,2,3,10,6,7]]
def s16_d_3 : List (List Nat) := [[w18,w3,w222,w1],[w102,w18,w3,w1],[w4,w457,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 3 [2594]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 3 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w18,w4,w3,w1],[w4,w2,w3,w222,w1],[w102,w4,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 3) (nx := s16_x_3) (decHints s16_P 20 [2343052895971455488,610593]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 3 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w4,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 3) (nx := s16_x_4) (decHints s16_P 20 [63438623410872384,236327262]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 9852337469565601978
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,16,32,128,2048,32768]
def s17_QM : List Nat := [1,4,64,256,512,1024,4096,8192,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_3 : List (List Nat) := [[w4,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 9868100308783237362
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (12297829382473034410,4,[3,2,1],true) := mkSlice (w := 1) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s18_B s7_B s7_L (by decide +kernel)
def s18_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(12297829382473034410,4,[3,2,1],true),(14757395258967641292,3,[0,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(1,0,1)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,4,5,6,7,11,15],[0,2,3,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,16,32,64,128,2048,32768]
def s18_QM : List Nat := [1,4,8,256,512,1024,4096,8192,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 4 4 511 7 9 512 18049651735527937 9223372036854775807 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[1,0,2,3,4,5,6]]
def s18_d_3 : List (List Nat) := [[w4,w2,w191,w1],[w450,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 2 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[w4,w68,w2,w3,w1],[w101,w4,w2,w3,w1],[w4,w2,w1,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 2) (nx := s18_x_3) (decHints s18_P 8 [288575508]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 3 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w4,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 3) (nx := s18_x_4) (decHints s18_P 13 [1015017617236040672]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 10014469530089851642
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,16,32,64,128,512,2048,32768]
def s19_QM : List Nat := [1,4,256,1024,4096,8192,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 : List (List Nat) := [[w4,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 11002461773909498032
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (17361641481138401520,4,[3,1,0],true) := mkSlice (w := 4) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s20_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s20_B s7_B s7_L (by decide +kernel)
def s20_Z : List SliceD := [(17361641481138401520,4,[3,1,0],true),(18374966859414961920,4,[0,1,2],false),(12297829382473034410,3,[1,2,3],false)]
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
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,0,2)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[4,5,7,11,12,15],[0,1,2,3,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [16,32,128,2048,4096,32768]
def s20_QM : List Nat := [1,2,4,8,64,256,512,1024,8192,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[1,2,0,4,3,5,6]]
def s20_d_3 : List (List Nat) := [[w18,w213,w2,w3],[w444,w213,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 2 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w18,w4,w2,w3,w1],[w82,w4,w2,w3,w1],[w213,w4,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 2) (nx := s20_x_3) (decHints s20_P 9 [5388976131]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 3 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w4,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 3) (nx := s20_x_4) (decHints s20_P 18 [16289521364330747155,24065]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 183145694830963210
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,21,23),(2,1,5),(3,5,13),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (12297829382473034410,6,[4,3,2,1],true) := mkSlice (w := 1) s21_B s20_B s20_L (by decide +kernel)
def s21_Z : List SliceD := [(12297829382473034410,6,[4,3,2,1],true)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,9,11,13,15,17,19,23,25],[0,2,4,5,6,7,8,10,12,14,16,18,20,21,22,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,8,512,2048,8192,32768,131072,524288,8388608,33554432]
def s21_QM : List Nat := [1,4,16,32,64,128,256,1024,4096,16384,65536,262144,1048576,2097152,4194304,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_6 : List (List Nat) := [[w4,w2,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [8702]) s21_cfg (LevelN_nil true s21_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T : Nat := 254681570618167178
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (1085102592571150095,6,[0,3,1,4],false) := mkSlice (w := 0) s22_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (12297829382473034410,6,[4,3,2,1],true) := mkSlice (w := 1) s22_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s22_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (6148914691236517205,4,[3,1,2,4],false) := mkSlice (w := 0) s22_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (17361641481138401520,4,[1,0,3,4],false) := mkSlice (w := 4) s22_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (1085086035472220160,4,[0,3,1],false) := mkSlice (w := 16) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_8 : SliceProp true s22_R s22_T (6124988953138320640,3,[4,2,1],true) := mkSlice (w := 8) s22_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_9 : SliceProp true s22_R s22_T (12249977906276641280,3,[4,2,1],true) := mkSlice (w := 9) s22_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_10 : SliceProp true s22_R s22_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s22_B s3_B s3_L (by decide +kernel)
def s22_Z : List SliceD := [(1085102592571150095,6,[0,3,1,4],false),(12297829382473034410,6,[4,3,2,1],true),(18446462603027742720,5,[0,1,2,3],false),(6148914691236517205,4,[3,1,2,4],false),(17361641481138401520,4,[1,0,3,4],false),(1085086035472220160,4,[0,3,1],false),(12297641735351828480,4,[1,2,3],false),(868082074056920076,3,[0,3,4],false),(6124988953138320640,3,[4,2,1],true),(12249977906276641280,3,[4,2,1],true),(13889313184910721216,3,[0,3,4],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_10
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(0,[(2,0,1)]),(1,[(1,2,3)]),(1,[(0,1,3)]),(0,[(0,1,2)]),(0,[(3,1,2)]),(1,[(2,1,3)]),(0,[(2,0,1),(0,2,3)]),(0,[(2,0,1),(3,2,3)]),(1,[(1,2,3),(0,0,1)]),(1,[(2,0,1),(1,2,3)]),(0,[(0,1,2),(2,0,4)]),(1,[(0,1,3),(1,2,4)]),(6,[(1,0,1)]),(5,[(2,0,1)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,7,8,9,10,11,14,15,19,23,24,25],[0,2,4,5,6,12,13,16,17,18,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,128,256,512,1024,2048,16384,32768,524288,8388608,16777216,33554432]
def s22_QM : List Nat := [1,4,16,32,64,4096,8192,65536,131072,262144,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 25 25 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[7,8,6,1,11,5,12,0,3,4,14,28,29,30,32,33],[2,27,31,34,36,10,13,15,25,26,35,37,39,40,41,46],[16,21,22,38,58,61,9,17,18,19,20,23,24,42,43,44],[45,47,48,49,50,51,52,53,54,55,56,57,59,60,62,63],[64,65,66]]
def s22_d_4 : List (List Nat) := [[w60,w2,w465,w3,w1],[w60,w2,w508,w1,w0],[w60,w2,w191,w1,w0],[w60,w2,w185,w3,w1],[w60,w2,w270,w1,w0],[w60,w253,w2,w3,w0],[w438,w2,w3,w1,w0],[w207,w2,w75,w1,w0],[w4,w2,w75,w1,w161],[w410,w2,w75,w1,w0],[w4,w2,w75,w1,w516],[w19,w2,w75,w1,w0],[w107,w4,w75,w1,w0],[w4,w2,w505,w1,w0],[w207,w2,w191,w1,w0],[w119,w4,w2,w1,w161],[w2,w185,w3,w1,w523]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 17 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w60,w2,w466,w3,w1,w0],[w60,w462,w2,w3,w1,w0],[w60,w2,w3,w1,w520,w0],[w60,w2,w75,w1,w0],[w60,w68,w2,w3,w1,w0],[w60,w67,w2,w3,w1,w0],[w60,w91,w2,w3,w1,w0],[w60,w50,w2,w3,w1,w0],[w60,w2,w3,w8,w1,w0],[w4,w68,w2,w75,w1,w0],[w101,w4,w2,w75,w1,w0],[w4,w91,w2,w75,w1,w0],[w4,w2,w504,w75,w1,w0],[w407,w4,w2,w75,w1,w0],[w4,w2,w509,w75,w1,w0],[w4,w2,w75,w8,w1,w0],[w28,w4,w2,w75,w1,w0],[w207,w68,w2,w3,w1,w0],[w207,w2,w3,w1,w0],[w4,w68,w2,w191,w1,w0],[w4,w2,w191,w1,w0],[w4,w131,w2,w3,w1,w0],[w254,w4,w2,w3,w1,w0],[w4,w2,w3,w1,w273,w0],[w4,w2,w492,w1,w0],[w4,w2,w3,w1,w161,w0],[w4,w2,w3,w1,w161],[w448,w2,w3,w1,w0],[w4,w2,w185,w3,w1,w0],[w4,w2,w185,w3,w1],[w4,w91,w2,w270,w1,w0],[w4,w2,w270,w1,w0],[w253,w4,w2,w3,w1,w0],[w28,w4,w91,w2,w3,w1],[w165,w2,w3,w1,w0],[w4,w71,w2,w3,w1,w0],[w50,w4,w2,w3,w8,w1],[w19,w2,w3,w8,w1,w0],[w19,w2,w3,w1,w0],[w107,w4,w2,w3,w1,w0],[w4,w460,w2,w3,w1,w0],[w4,w2,w496,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 17) (nx := s22_x_4) (decHints s22_P 134 [5095194360015663835,1710456025061044923,7301660649228477148,13838452014513632651,8965605904202084296,76720760402984988,4833775703875872,12742091455154830345,1525225122567618641,16222619028128079361,4795022026332593,71083]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 42 = s22_d_5.length := rfl
def s22_d_6 : List (List Nat) := [[w60,w2,w3,w1,w0],[w4,w2,w75,w1,w0],[w4,w68,w2,w3,w1,w0],[w4,w2,w3,w1,w47,w0],[w101,w4,w2,w3,w1,w0],[w67,w4,w2,w3,w1,w0],[w4,w91,w2,w3,w1,w0],[w50,w4,w2,w3,w1,w0],[w4,w2,w3,w8,w1,w0],[w28,w4,w2,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 42) (nx := s22_x_5) (decHints s22_P 297 [9403765921550142904,12876092261066818667,11412440637832933927,11173343311815697931,3171943439046590544,1386314304104971349,5374440656163945393,76746696828436484,4746812562315731370,11606674549454671936,1306342976298473744,1225010708280433105,742543980842123467,195273393351688736,17078180280462938414,265071490326485,703214660904442293,1081231152000271152,12403160016037290498,1018729353390007058,2328625217947112011,1306291429463576748,78548359170687038,3009877970233986580,8417]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 10 = s22_d_6.length := rfl
def s22_d_7 : List (List Nat) := [[w4,w2,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 10) (nx := s22_x_6) (decHints s22_P 24 [12747416167404911075,8337770085727973558,598533163870]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)

def s23_T : Nat := 254733754470825728
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,24,28),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s23_B s13_B s13_L (by decide +kernel)
def s23_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[8,9,10,11,12,13,14,15,19,23,24,25],[0,1,2,3,4,5,6,7,16,17,18,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [256,512,1024,2048,4096,8192,16384,32768,524288,8388608,16777216,33554432]
def s23_QM : List Nat := [1,2,4,8,16,32,64,128,65536,131072,262144,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_6 : List (List Nat) := [[w4,w2,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [9726]) s23_cfg (LevelN_nil true s23_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T : Nat := 624012431326769152
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,8,12),(3,4,12),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (12297829382473034410,6,[1,2,4,3],false) := mkSlice (w := 1) s24_B s14_B s14_L (by decide +kernel)
def s24_Z : List SliceD := [(12297829382473034410,6,[1,2,4,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[12,13,14,15,19,21,23,27],[0,1,2,3,4,5,6,7,8,9,10,11,16,17,18,20,22,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4096,8192,16384,32768,524288,2097152,8388608,134217728]
def s24_QM : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,2048,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_6 : List (List Nat) := [[w4,w2,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [8702]) s24_cfg (LevelN_nil true s24_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 7 := lowSearch s24_B s24_l_6 (by decide +kernel)

def s25_T : Nat := 788405027628710450
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,3,11),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s25_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (12297829382473034410,6,[4,2,3,1],true) := mkSlice (w := 1) s25_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s25_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (71777214294589695,4,[2,4,0,1],false) := mkSlice (w := 0) s25_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (2459565876494606882,4,[4,2,3],true) := mkSlice (w := 1) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (5787213827046133840,4,[3,4,1],true) := mkSlice (w := 4) s25_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (11574427654092267680,4,[3,4,1],true) := mkSlice (w := 5) s25_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_9 : SliceProp true s25_R s25_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_10 : SliceProp true s25_R s25_T (47851476196393130,3,[1,4,2],true) := mkSlice (w := 1) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_11 : SliceProp true s25_R s25_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_12 : SliceProp true s25_R s25_T (14699973487531969536,3,[0,2,4],false) := mkSlice (w := 10) s25_B s3_B s3_L (by decide +kernel)
def s25_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false),(12297829382473034410,6,[4,2,3,1],true),(14757395258967641292,6,[0,2,3,4],false),(71777214294589695,4,[2,4,0,1],false),(2459565876494606882,4,[4,2,3],true),(3689292520605548544,4,[0,2,3],false),(4919131752989213764,4,[2,3,4],false),(5787213827046133840,4,[3,4,1],true),(11574427654092267680,4,[3,4,1],true),(14757170082422194176,4,[0,2,3],false),(47851476196393130,3,[1,4,2],true),(3674993371882992384,3,[0,2,4],false),(14699973487531969536,3,[0,2,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_12
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(0,[(2,0,1)]),(5,[(2,0,1)]),(2,[(0,1,2)]),(0,[(0,1,2)]),(1,[(0,0,1)]),(2,[(0,1,3)]),(1,[(2,0,2)]),(1,[(2,0,2),(0,0,1)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,4,5,9,11,12,13,14,15,20,21,22,23,25,27],[0,2,3,6,7,8,10,16,17,18,19,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,16,32,512,2048,4096,8192,16384,32768,1048576,2097152,4194304,8388608,33554432,134217728]
def s25_QM : List Nat := [1,4,8,64,128,256,1024,65536,131072,262144,524288,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 21 21 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[7,5,0,1,6,3,11,21,13,14,22,9,25,2,8,23],[24,26,4,10,12,15,16,17,18,19,20,27]]
def s25_d_4 : List (List Nat) := [[w44,w102,w2,w1,w0],[w412,w2,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 2 = s25_d_4.length := rfl
def s25_d_5 : List (List Nat) := [[w102,w2,w3,w8,w1,w0],[w28,w102,w2,w3,w1,w0],[w49,w4,w2,w3,w1,w0],[w4,w2,w3,w1,w160,w0],[w28,w4,w2,w9,w3,w1],[w44,w4,w2,w3,w1,w0],[w4,w2,w80,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 2) (nx := s25_x_4) (decHints s25_P 25 [437997707914054020,236275609611]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 7 = s25_d_5.length := rfl
def s25_d_6 : List (List Nat) := [[w102,w2,w3,w1,w0],[w4,w2,w13,w3,w1,w0],[w114,w4,w2,w3,w1,w0],[w4,w2,w9,w3,w1,w0],[w4,w2,w3,w8,w1,w0],[w28,w4,w2,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 7) (nx := s25_x_5) (decHints s25_P 167 [5192166284058309088,238702434474543150,13522996049446519390,4251486029385895429,1252247340344008752,4264351848756011099,1315249148790521347,7372408110689880898,3472408017276837381,12705465237882684738,436345609508950278,5841379849206502944,1014736751025041073]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 6 = s25_d_6.length := rfl
def s25_d_7 : List (List Nat) := [[w4,w2,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 6) (nx := s25_x_6) (decHints s25_P 26 [16297188013315842862,73658805259215538,7016731]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 3228217739639058158
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,25,29),(3,21,29),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s26_B s15_B s15_L (by decide +kernel)
def s26_Z : List SliceD := [(17361641481138401520,6,[0,1,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14,15,18,19,22,23,26,27,29],[0,4,8,12,16,17,20,21,24,25,28,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192,16384,32768,262144,524288,4194304,8388608,67108864,134217728,536870912]
def s26_QM : List Nat := [1,16,256,4096,65536,131072,1048576,2097152,16777216,33554432,268435456,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_6 : List (List Nat) := [[w4,w2,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 1 [8958]) s26_cfg (LevelN_nil true s26_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 9764638669767112482
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,11,15),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (12297829382473034410,6,[4,3,1,2],true) := mkSlice (w := 1) s27_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (14757395258967641292,6,[2,0,3,4],false) := mkSlice (w := 2) s27_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s27_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s27_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (47851476196393130,4,[1,2,4],true) := mkSlice (w := 1) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (67555025218437360,4,[0,1,4],false) := mkSlice (w := 4) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (11574427654092267680,4,[4,3,1],true) := mkSlice (w := 5) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SliceProp true s27_R s27_T (12249977906276641280,4,[4,1,2],true) := mkSlice (w := 9) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_9 : SliceProp true s27_R s27_T (14699973487531969536,4,[4,0,2],true) := mkSlice (w := 10) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_10 : SliceProp true s27_R s27_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s27_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_11 : SliceProp true s27_R s27_T (18374686483949813760,4,[2,0,1],true) := mkSlice (w := 24) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_12 : SliceProp true s27_R s27_T (16557098929935,3,[3,0,1],false) := mkSlice (w := 0) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_13 : SliceProp true s27_R s27_T (1085086035472220160,3,[3,0,1],false) := mkSlice (w := 16) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_14 : SliceProp true s27_R s27_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s27_B s7_B s7_L (by decide +kernel)
def s27_Z : List SliceD := [(12297829382473034410,6,[4,3,1,2],true),(14757395258967641292,6,[2,0,3,4],false),(17361641481138401520,6,[0,1,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(47851476196393130,4,[1,2,4],true),(67555025218437360,4,[0,1,4],false),(71776119077928960,4,[0,1,2],false),(11574427654092267680,4,[4,3,1],true),(12249977906276641280,4,[4,1,2],true),(14699973487531969536,4,[4,0,2],true),(14757170082422194176,4,[0,2,3],false),(18374686483949813760,4,[2,0,1],true),(16557098929935,3,[3,0,1],false),(1085086035472220160,3,[3,0,1],false),(13889313184910721216,3,[0,3,4],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_14
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(3,[(0,0,1)]),(0,[(0,0,2)]),(2,[(0,1,3)]),(1,[(0,0,3)]),(1,[(0,0,1)]),(1,[(2,0,1)]),(0,[(3,0,2)]),(9,[(0,0,2)]),(4,[(0,1,2)]),(8,[(0,0,2)]),(9,[(3,0,2)]),(4,[(2,1,2)]),(8,[(3,0,2)]),(11,[(0,1,2)]),(0,[(2,0,2)]),(8,[(2,0,1)]),(1,[(0,0,1),(0,0,3)]),(1,[(0,1,3),(2,2,4)]),(3,[(2,0,2)]),(2,[(1,2,3)]),(1,[(0,0,3),(2,2,4)]),(2,[(2,1,3)]),(2,[(0,0,1),(1,2,3)]),(2,[(2,2,3),(0,0,1)]),(10,[(1,0,2)]),(10,[(3,0,2)]),(3,[(2,0,2),(0,0,1)]),(3,[(3,2,3),(0,0,1)]),(3,[(2,0,1),(1,2,3)]),(3,[(3,2,3),(2,0,1)]),(7,[(1,0,1)]),(7,[(3,0,1)]),(3,[(1,0,2)]),(3,[(2,0,2),(3,2,3)]),(3,[(0,0,1),(1,0,2)]),(3,[(2,0,2),(3,2,3),(0,0,1)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,5,8,9,10,12,13,14,15,17,23,24,25,26,31],[0,2,3,4,6,7,11,16,18,19,20,21,22,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,32,256,512,1024,4096,8192,16384,32768,131072,8388608,16777216,33554432,67108864,2147483648]
def s27_QM : List Nat := [1,4,8,16,64,128,2048,65536,262144,524288,1048576,2097152,4194304,134217728,268435456,536870912,1073741824]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 51 51 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[7,12,4,6,8,10,0,1,23,5,24,11,18,15,2,22],[3,14,9,28,52,56,51,53,54,57,58,59,35,60,34,55],[61,62,63,68,73,88,64,74,75,76,79,85,86,89,94,13],[41,46,65,66,67,69,70,71,77,78,93,26,72,80,81,87],[90,91,92,95,17,30,82,83,84,96,105,31,33,43,48,50],[100,101,102,103,104,106,108,109,110,111,112,113,116,16,19,20],[21,36,37,38,42,44,97,98,99,107,114,117,118,119,121,122],[123,124,125,127,128,129,130,131,133,134,138,140,141,142,146,147],[25,27,29,32,39,40,45,47,49,115,120,126,132,135,136,137],[139,143,144,145,148]]
def s27_d_3 : List (List Nat) := [[w78,w18,w9,w39],[w14,w78,w18,w9],[w4,w20,w92,w39],[w25,w14,w18,w20],[w61,w18,w9,w381],[w25,w61,w92,w1],[w61,w4,w92,w39],[w25,w14,w61,w18],[w78,w137,w9,w1],[w4,w2,w470,w9],[w137,w2,w9,w501]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 11 = s27_d_3.length := rfl
def s27_d_4 : List (List Nat) := [[w78,w152,w18,w1,w0],[w78,w18,w9,w1,w0],[w78,w18,w9,w1],[w208,w18,w3,w1,w0],[w4,w20,w92,w1,w0],[w4,w20,w9,w92,w1],[w135,w4,w20,w9,w1],[w25,w18,w20,w9,w1],[w18,w4,w20,w9,w39],[w14,w18,w4,w20,w9],[w18,w137,w3,w1,w0],[w4,w2,w3,w92,w39],[w25,w14,w18,w2,w3],[w208,w18,w9,w3,w1],[w18,w137,w9,w3,w1],[w61,w18,w3,w381,w0],[w78,w61,w18,w9,w1],[w60,w61,w18,w9,w1],[w61,w4,w92,w1,w0],[w61,w4,w9,w92,w1],[w135,w61,w4,w9,w1],[w25,w61,w18,w9,w1],[w61,w18,w4,w9,w39],[w14,w61,w18,w4,w9],[w315,w18,w4,w9,w1],[w317,w18,w4,w9,w1],[w135,w136,w4,w3,w1],[w25,w136,w18,w3,w1],[w25,w18,w3,w39,w0],[w25,w14,w18,w3,w0],[w25,w18,w3,w92,w1],[w18,w4,w3,w92,w39],[w135,w183,w4,w3,w1],[w25,w183,w18,w3,w1],[w183,w18,w4,w3,w39],[w25,w18,w9,w3,w39],[w25,w14,w18,w9,w3],[w25,w14,w18,w3],[w25,w14,w90,w2],[w318,w4,w2,w9,w1],[w95,w78,w4,w9,w1],[w78,w4,w2,w9,w39],[w14,w78,w4,w2,w9],[w25,w14,w4,w20,w2],[w137,w4,w20,w9,w1],[w102,w137,w2,w9,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 11) (nx := s27_x_3) (decHints s27_P 62 [13167603626302422351,15785621703599307965,15474010671355841133,18426969050996259509,9520478271815134017,895397050918126072,6634028411640855340]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 46 = s27_d_4.length := rfl
def s27_d_5 : List (List Nat) := [[w61,w18,w4,w2,w9,w1],[w61,w4,w2,w9,w1],[w152,w18,w4,w20,w1,w0],[w136,w18,w4,w91,w3,w1],[w78,w18,w3,w1,w0],[w18,w4,w216,w3,w1,w0],[w55,w18,w4,w3,w1,w0],[w18,w4,w20,w9,w1,w0],[w18,w4,w20,w9,w1],[w18,w4,w91,w9,w3,w1],[w4,w2,w3,w92,w1,w0],[w135,w4,w2,w3,w1,w0],[w25,w18,w2,w3,w1,w0],[w95,w18,w4,w3,w1,w0],[w4,w2,w9,w3,w92,w1],[w135,w4,w2,w9,w3,w1],[w25,w18,w2,w9,w3,w1],[w18,w4,w216,w9,w3,w1],[w95,w18,w4,w9,w3,w1],[w18,w4,w2,w9,w3,w39],[w14,w18,w4,w2,w9,w3],[w78,w61,w18,w3,w1,w0],[w152,w61,w18,w4,w1,w0],[w316,w18,w4,w3,w1,w0],[w447,w18,w4,w3,w1,w0],[w60,w61,w18,w3,w1,w0],[w61,w18,w4,w9,w1,w0],[w61,w18,w4,w9,w1],[w183,w18,w4,w3,w1,w0],[w18,w449,w4,w3,w1,w0],[w60,w152,w18,w3,w1,w0],[w315,w18,w4,w3,w1,w0],[w153,w18,w4,w3,w521,w0],[w446,w153,w18,w4,w3,w0],[w136,w153,w18,w4,w3,w1],[w153,w18,w4,w9,w3,w1],[w317,w18,w4,w3,w1,w0],[w136,w18,w4,w9,w3,w1],[w60,w18,w9,w3,w1],[w18,w4,w3,w92,w1,w0],[w135,w18,w4,w3,w1,w0],[w25,w18,w9,w3,w1,w0],[w25,w18,w3,w1,w0],[w18,w4,w9,w3,w39,w0],[w14,w18,w4,w9,w3,w0],[w316,w18,w4,w9,w3,w1],[w18,w4,w9,w3,w92,w1],[w135,w18,w4,w9,w3,w1],[w183,w18,w4,w9,w3,w1],[w25,w18,w9,w3,w1],[w18,w4,w9,w3,w39],[w14,w18,w4,w9,w3],[w82,w4,w9,w3,w39,w0],[w14,w82,w4,w9,w3,w0],[w82,w4,w9,w3,w39],[w14,w82,w4,w9,w3],[w312,w4,w2,w3,w1,w0],[w25,w90,w2,w9,w1],[w95,w90,w4,w2,w9,w1],[w90,w4,w2,w9,w39],[w14,w90,w4,w2,w9],[w182,w4,w2,w3,w229,w0],[w182,w256,w4,w2,w3,w0],[w182,w4,w2,w9,w3,w1],[w318,w4,w2,w3,w1,w0],[w314,w4,w2,w9,w1],[w4,w2,w9,w3,w229],[w78,w4,w2,w9,w1,w0],[w78,w4,w2,w9,w1],[w208,w4,w2,w3,w1,w0],[w25,w4,w20,w2,w9,w1],[w95,w4,w20,w9,w1],[w4,w20,w2,w9,w39],[w14,w4,w20,w2,w9],[w4,w2,w348,w9,w1],[w4,w2,w9,w3,w487,w1],[w243,w4,w2,w9,w1],[w95,w4,w2,w13,w9,w1],[w4,w2,w13,w9,w39],[w25,w4,w2,w3,w39,w0],[w25,w14,w4,w2,w3,w0],[w4,w330,w2,w3,w1,w0],[w95,w4,w2,w3,w39,w0],[w95,w14,w4,w2,w3,w0],[w137,w4,w2,w3,w1,w0],[w312,w4,w2,w9,w3,w1],[w4,w2,w9,w3,w522],[w14,w257,w4,w2,w3],[w4,w330,w2,w9,w3,w1],[w25,w4,w2,w9,w3,w39],[w25,w14,w4,w2,w9,w3],[w25,w14,w4,w2,w3],[w208,w4,w2,w9,w3,w1],[w4,w2,w9,w3,w525],[w137,w4,w2,w9,w3,w1],[w95,w4,w2,w9,w3,w39],[w95,w14,w4,w2,w9,w3],[w4,w2,w9,w188,w39]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 46) (nx := s27_x_4) (decHints s27_P 640 [220131986316920496,16459249609890521358,15789071335281067696,16981717401317624868,5887525205176660192,4587507453529224,72457862190055505,11942420844718936555,14175380457965059336,589738987775685360,4909572012304612237,14630453609437444290,1084483296722191659,18284654416573008897,6489494257473221268,17140115245546122688,9946410917816535567,414424670654734475,19234156890276061,10029450983807446365,13657971522431749924,17318539778147549967,1135180535554952640,3529309579295961309,4679759007291866383,17996624971206527688,9982382003697343090,1047139468760877598,2242809738339992591,11869882556146659138,9807866405795798814,11741420910966589578,3278867978990256143,1920800751527465217,9358881455089064206,17365969155178725656,11649138851790782544,1160155441153316017,231573312579629792,8139710328771496811,4466187556326584573,3320858342263885803,16234084782671185679,4400512508739793296,77433836977381777,9224868577424744720,9333799514511840014,2520910894046949632,13997203117155885297,1742352858993004565,7861060092309279112,17371526711566242064,14044501908359579697,491967144096860871,11736744679392263169,1808212709294186752,1014631016451150225,12595]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 98 = s27_d_5.length := by decide +kernel
def s27_d_6 : List (List Nat) := [[w61,w18,w4,w2,w3,w1,w0],[w61,w4,w2,w3,w1,w0],[w152,w18,w4,w2,w3,w1,w0],[w152,w4,w2,w3,w1,w0],[w153,w18,w4,w2,w3,w1,w0],[w153,w4,w2,w3,w1,w0],[w136,w18,w4,w2,w3,w1,w0],[w136,w4,w2,w3,w1,w0],[w18,w4,w20,w3,w1,w0],[w18,w4,w91,w3,w1,w0],[w18,w4,w2,w9,w3,w1,w0],[w18,w4,w2,w9,w3,w1],[w147,w18,w4,w2,w3,w1],[w61,w18,w4,w3,w1,w0],[w152,w18,w4,w3,w1,w0],[w153,w18,w4,w3,w1,w0],[w136,w18,w4,w3,w1,w0],[w60,w18,w3,w1,w0],[w18,w4,w9,w3,w1,w0],[w18,w4,w9,w3,w1],[w147,w18,w4,w3,w1],[w82,w4,w9,w3,w1,w0],[w82,w4,w9,w3,w1],[w147,w82,w4,w3,w1],[w257,w4,w2,w3,w1,w0],[w90,w4,w2,w9,w1,w0],[w90,w4,w2,w9,w1],[w60,w4,w2,w9,w3,w1],[w182,w104,w4,w2,w3,w1,w0],[w182,w4,w2,w3,w1,w0],[w314,w4,w2,w3,w1,w0],[w104,w4,w2,w3,w229,w0],[w4,w2,w3,w229,w0],[w256,w104,w4,w2,w3,w0],[w256,w4,w2,w3,w0],[w104,w4,w2,w9,w3,w1],[w78,w4,w2,w3,w1,w0],[w4,w216,w2,w3,w1,w0],[w55,w4,w2,w3,w1,w0],[w4,w20,w2,w9,w1,w0],[w4,w20,w2,w9,w1],[w4,w2,w348,w3,w1,w0],[w101,w4,w2,w9,w3,w1],[w4,w91,w2,w9,w3,w1],[w243,w4,w2,w3,w1,w0],[w4,w2,w13,w9,w1],[w25,w4,w2,w9,w3,w1,w0],[w25,w4,w2,w3,w1,w0],[w95,w4,w2,w9,w3,w1,w0],[w95,w4,w2,w3,w1,w0],[w4,w2,w9,w3,w39,w0],[w4,w2,w3,w39,w0],[w14,w4,w2,w9,w3,w0],[w14,w4,w2,w3,w0],[w28,w4,w2,w9,w3,w1],[w257,w4,w2,w9,w3,w1],[w25,w4,w2,w9,w3,w1],[w4,w216,w2,w9,w3,w1],[w95,w4,w2,w9,w3,w1],[w4,w2,w9,w3,w1,w39],[w4,w2,w9,w3,w39],[w134,w4,w2,w9,w3,w1],[w14,w4,w2,w9,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 98) (nx := s27_x_5) (decHints s27_P 1769 [1216002355792709296,698389999905817632,2309418822909559310,3541027779654844930,2617423932312117267,1027138474254603541,2842389158648943137,1689174364148053329,1525331746219884834,144678624717525269,2649998953603457056,1059853009009276848,2545151901679226107,8897742756814631733,13930415890993840299,12356792241954559685,4734042639131442119,12734799686524601682,1968319536888491529,13461743916107734272,5889049711658926513,361384411730336720,17295318867806040910,17295340947431874644,6182356254523179024,15928880708806979548,13998349396197171437,17573217287784166751,17487741290679697456,6137013360407930048,5958782041793058091,2612722133629346421,10055221530601007885,16330319098296842063,2603697342171963969,10016806779739867918,6986507765868798091,147144010586185212,2164174097873309442,9223979031937143301,1948417254625071584,17081361476170539248,10233619942124192224,2272736690481856557,12889349767760316423,68363579292824834,5971926341737483147,4468136000350418288,9730613020062213,5772218709746982408,5886685316290557211,10011777400865561371,373237902681311775,11386196268738012421,1217117598609010945,16145413532695126050,3314981391994728497,11101375422528804049,13691787523537968641,12185648784959474463,793726419399057818,576657427726342229,338016476871871246,215925741772671747,8080656267918520323,1288134149136527111,17419362900335546231,17433850959243575314,1244158164579787233,2604246222172734500,3679973161055626276,1027114503754563137,3393549258792911330,936224333626482192,1517763897278405009,17343697717939801903,3463514480834711811,5094307855694172448,344156018015628046,72097113090949406,1027138564458745679,1370448893121204769,5863318456893505552,1216059954726957281,5900121450172440881,7712890541960072725,17298356199344505407,3556455151364509747,4547258284424737553,17948321481664190740,144693810432132195,17357226873507025297,12708897813292585331,11914060680151470352,1023816375636564507,10444219996779526411,1517994678532706609,2306461902489867029,16290418162326831374,9814333095104618769,218425716607355008,17631900675232301104,1009142058706678163,8138813836793364273,77120019174002945,16151106860296918380,1011073514306787269,18248354862238537096,1153169057663862243,1566126887243097154,17588842692919514382,17848065149319778739,2530478391702589907,4724470694373568737,11029671806038720830,13926278217463832129,3549171987355054355,3188303972017312561,1806475553018163601,1842274605259481395,3544334088151307057,1228920715237925169,1301858158965859091,1364608293759422483,80511949739068177,1161717051648180494,216488343393097936,23074145678963502,1292590199127092737,74350041773395840,1274959534746240607,1554605494619936030,6845627087292799774,12902814788665364760,5864526875328327856,3816045436812204821,835715312779523151,795898306574199051,4123347907049641145,12732023837494080275,5451079295873253637,11083905210293268239,1391413385107317052,12731874819895284721,10491521333170211604,1377561287833157948,3680336005822063561,3716335836778281273,4546561883652619473,1053313521345974159,1218615061259426833,817]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_x_6 := toC16 s27_d_6
theorem s27_n_6 : 63 = s27_d_6.length := by decide +kernel
def s27_d_7 : List (List Nat) := [[w18,w4,w2,w3,w1,w0],[w18,w4,w3,w1,w0],[w82,w4,w3,w1,w0],[w90,w4,w2,w3,w1,w0],[w213,w4,w2,w3,w1,w0],[w60,w4,w2,w3,w1,w0],[w104,w4,w2,w3,w1,w0],[w4,w20,w2,w3,w1,w0],[w4,w68,w2,w3,w1,w0],[w101,w4,w2,w3,w1,w0],[w4,w91,w2,w3,w1,w0],[w4,w2,w13,w3,w1,w0],[w114,w4,w2,w3,w1,w0],[w4,w2,w9,w3,w1,w0],[w4,w2,w9,w3,w1],[w147,w4,w2,w3,w1],[w4,w2,w3,w8,w1,w0],[w28,w4,w2,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 63) (nx := s27_x_6) (decHints s27_P 955 [12947913841679918710,13090640451302731196,9108375107774667605,2370864721180157563,8586973000537424103,2603217269477352514,10170326963160115044,4768864254618839851,4774392654014033188,1221113395726415478,12709268254771400860,2442114343077611273,6953100452265253890,93815908092469374,7215930852145643010,2440988666817995362,3163287128769695332,2171266214045717478,16303701773577826451,2370619641048392304,9108749832501333540,4013237760880766562,2308993028609419187,1151924752941987358,1099479806663253010,16576955346477387595,6567447068001316927,6570784133616917299,1111087952250946080,8865667950935045636,1475809648817754128,505196117435880084,17658397604118521614,16291062551573893216,63736833139335776,2194112987988996322,2177826742053560946,16433111974027739618,4831870812991783936,1018979167532157710,2842371591451722276,12916271720387700519,8220567244309152400,8877035710370146092,1160452555565896571,8344732727568905488,2175611577014778679,1153240916802207714,1018726265628013026,3678894660332167203,8391019873853104688,1027680811770324916,2450206695545381961,3680078754040922688,266560862228054561,13907413963477107266,66430345866834445,6570753853504892987,1663270628336779520,4400873712311600399,17343958313734976947,10516610961638552673,3725374106225553632,17362321274647543899,3389555796314471788,17360542050026377230,27289542455139249,4277077828722834235,4252235815937102329,12923923777669762575,15546957232732855093,265724486300255500,18311700969776559024,4476774227505664266,16398519014538486243,2171933360059067937,3748121770011685604,2604246351555207396,16367279622274163758,4909519799973987361,802]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_x_7 := toC16 s27_d_7
theorem s27_n_7 : 18 = s27_d_7.length := rfl
def s27_d_8 : List (List Nat) := [[w4,w2,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_8 : LevelN true s27_T 8 s27_d_8 := levelStep_fast (nl := 18) (nx := s27_x_7) (decHints s27_P 44 [14284131275000683451,4287345874095745892,13170596196679184583,13318749075265533891,37676759507]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 9 := lowSearch s27_B s27_l_8 (by decide +kernel)

def stop_T : Nat := 1149438948615061538
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,26,30),(3,1,9),(4,0,16),(5,7,39)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (12297829382473034410,9,[3,4,2,1,5],true) := mkSlice (w := 1) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (17361641481138401520,8,[0,5,1,4,3],false) := mkSlice (w := 4) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (18446744069414584320,8,[0,1,4,2,3],false) := mkSlice (w := 32) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (3689348814741910323,7,[0,4,2,5,3],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (6148914691236517205,7,[4,5,1,3,2],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (14757395258967641292,7,[5,0,4,3,2],false) := mkSlice (w := 2) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (18374966859414961920,7,[0,5,1,4,2],false) := mkSlice (w := 8) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (3472328296227680304,6,[0,4,5,3],false) := mkSlice (w := 4) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (3689348813882916864,6,[0,4,2,3],false) := mkSlice (w := 32) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (6148820867675914240,6,[2,3,1,5],true) := mkSlice (w := 16) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (11574427654092267680,6,[3,4,1,5],true) := mkSlice (w := 5) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (12249977906276641280,6,[5,1,4,2],false) := mkSlice (w := 9) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (12297641735351828480,6,[2,3,1,5],true) := mkSlice (w := 17) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (12297829379609722880,6,[3,4,2,1],true) := mkSlice (w := 33) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (14757395255531667456,6,[0,4,2,3],false) := mkSlice (w := 34) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (4919131752989213764,5,[4,5,3,2],false) := mkSlice (w := 2) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (14699973487531969536,5,[5,0,4,2],false) := mkSlice (w := 10) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (252645135,4,[4,3,0,1],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (2863311530,4,[1,2,3,4],true) := mkSlice (w := 1) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (1085102592318504960,4,[4,3,0,1],false) := mkSlice (w := 32) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (5787213827046133840,4,[4,5,1,3],false) := mkSlice (w := 4) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (13889313184910721216,4,[5,0,4,3],false) := mkSlice (w := 6) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (2314885530818453536,4,[3,4,5],true) := mkSlice (w := 5) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (2449995581255328256,4,[4,2,5],false) := mkSlice (w := 9) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (2459565875921944576,4,[3,2,4],true) := mkSlice (w := 33) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (3458817291183992832,4,[0,4,5],false) := mkSlice (w := 12) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (3674993371027341312,4,[0,4,2],false) := mkSlice (w := 40) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (4919056694140731392,4,[5,3,2],false) := mkSlice (w := 18) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (4919131751843889152,4,[4,2,3],false) := mkSlice (w := 34) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (6148820866244280320,4,[2,3,1],true) := mkSlice (w := 48) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (9799982325021313024,4,[5,4,2],false) := mkSlice (w := 11) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (9838113388281462784,4,[5,3,2],false) := mkSlice (w := 19) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (9838263503687778304,4,[2,3,4],false) := mkSlice (w := 35) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (11529390970613309440,4,[5,1,4],false) := mkSlice (w := 13) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (12297641732488560640,4,[2,3,1],true) := mkSlice (w := 49) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (14699973484109365248,4,[0,4,2],false) := mkSlice (w := 42) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (168430090,3,[1,3,4],true) := mkSlice (w := 1) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (723401728212336640,3,[1,3,4],true) := mkSlice (w := 33) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (3472328295419215872,3,[0,4,3],false) := mkSlice (w := 36) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (5787125522518507520,3,[3,1,5],true) := mkSlice (w := 20) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (11574251045037015040,3,[3,1,5],true) := mkSlice (w := 21) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (13889313181676863488,3,[0,4,3],false) := mkSlice (w := 38) stop_B s3_B s3_L (by decide +kernel)
def stop_Z : List SliceD := [(12297829382473034410,9,[3,4,2,1,5],true),(17361641481138401520,8,[0,5,1,4,3],false),(18446744069414584320,8,[0,1,4,2,3],false),(3689348814741910323,7,[0,4,2,5,3],false),(6148914691236517205,7,[4,5,1,3,2],false),(14757395258967641292,7,[5,0,4,3,2],false),(18374966859414961920,7,[0,5,1,4,2],false),(3472328296227680304,6,[0,4,5,3],false),(3689348813882916864,6,[0,4,2,3],false),(6148820867675914240,6,[2,3,1,5],true),(11574427654092267680,6,[3,4,1,5],true),(12249977906276641280,6,[5,1,4,2],false),(12297641735351828480,6,[2,3,1,5],true),(12297829379609722880,6,[3,4,2,1],true),(14757395255531667456,6,[0,4,2,3],false),(4919131752989213764,5,[4,5,3,2],false),(14699973487531969536,5,[5,0,4,2],false),(252645135,4,[4,3,0,1],false),(2863311530,4,[1,2,3,4],true),(1085102592318504960,4,[4,3,0,1],false),(5787213827046133840,4,[4,5,1,3],false),(13889313184910721216,4,[5,0,4,3],false),(2314885530818453536,4,[3,4,5],true),(2449995581255328256,4,[4,2,5],false),(2459565875921944576,4,[3,2,4],true),(3458817291183992832,4,[0,4,5],false),(3674993371027341312,4,[0,4,2],false),(4919056694140731392,4,[5,3,2],false),(4919131751843889152,4,[4,2,3],false),(6148820866244280320,4,[2,3,1],true),(9799982325021313024,4,[5,4,2],false),(9838113388281462784,4,[5,3,2],false),(9838263503687778304,4,[2,3,4],false),(11529390970613309440,4,[5,1,4],false),(12297641732488560640,4,[2,3,1],true),(14699973484109365248,4,[0,4,2],false),(168430090,3,[1,3,4],true),(723401728212336640,3,[1,3,4],true),(3472328295419215872,3,[0,4,3],false),(5787125522518507520,3,[3,1,5],true),(11574251045037015040,3,[3,1,5],true),(13889313181676863488,3,[0,4,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_37
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_38
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_39
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_40
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_41
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(1,[(2,0,3)]),(2,[(2,0,2)]),(0,[(0,2,3)]),(0,[(2,2,3)]),(0,[(0,0,3)]),(0,[(2,0,3)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(0,[(0,3,4)]),(0,[(3,3,4)]),(0,[(0,0,2)]),(2,[(0,3,4)]),(0,[(0,1,2)]),(2,[(0,2,3)]),(0,[(0,2,4)]),(0,[(2,2,4)]),(0,[(0,0,1)]),(1,[(0,3,4)]),(2,[(0,2,4)]),(0,[(2,0,1)]),(1,[(3,3,4)]),(0,[(0,0,4)]),(1,[(0,1,4)]),(0,[(0,1,4)]),(1,[(0,1,3)]),(1,[(2,1,3)]),(1,[(2,0,3),(1,2,5)]),(3,[(2,0,1)]),(7,[(2,0,1)]),(1,[(2,0,3),(2,4,5)]),(1,[(2,0,3),(2,1,5)]),(8,[(2,0,1)]),(25,[(2,0,1)]),(4,[(0,3,4)]),(2,[(0,3,4),(2,0,2)]),(9,[(0,0,1)]),(4,[(3,3,4)]),(2,[(2,3,4),(2,0,2)]),(9,[(2,0,1)]),(4,[(0,1,4)]),(9,[(0,0,3)]),(1,[(2,0,3),(0,3,4)]),(1,[(0,1,4),(2,0,3)]),(26,[(2,0,1)]),(1,[(2,0,3),(0,1,3)]),(0,[(0,2,3),(0,2,4)]),(14,[(0,1,2)]),(27,[(0,0,2)]),(2,[(0,2,4),(1,1,4)]),(14,[(0,1,3)]),(0,[(2,0,3),(0,2,4)]),(0,[(2,0,3),(0,0,1)]),(0,[(2,1,3),(0,2,4)]),(8,[(0,1,2)]),(0,[(3,3,4),(0,2,4)]),(1,[(3,1,4)]),(0,[(0,0,2),(0,2,4)]),(0,[(0,1,2),(0,0,5)]),(0,[(0,1,2),(2,0,5)]),(2,[(0,2,3),(2,4,5)]),(0,[(0,1,2),(0,4,5)]),(1,[(3,1,3)]),(0,[(0,1,2),(2,4,5)]),(0,[(0,2,4),(0,1,2)]),(0,[(0,1,2),(0,0,1)]),(7,[(0,1,2)]),(0,[(0,2,4),(1,3,5)]),(1,[(1,1,2)]),(0,[(0,2,4),(2,3,5)]),(0,[(0,2,4),(2,0,5)]),(2,[(3,3,4)]),(7,[(3,1,2)]),(0,[(0,2,4),(2,1,5)]),(2,[(2,2,3)]),(0,[(0,2,4),(0,0,1)]),(0,[(2,0,1),(0,2,4)]),(0,[(0,2,4),(0,0,4)]),(0,[(0,2,4),(0,1,4)]),(0,[(0,2,4),(3,3,5)]),(0,[(0,2,4),(0,0,5)]),(0,[(0,2,4),(0,1,5)]),(1,[(1,1,3)]),(0,[(2,2,4),(0,0,1)]),(0,[(2,2,4),(2,0,1)]),(1,[(0,3,4),(2,0,5)]),(0,[(0,0,1),(0,2,5)]),(0,[(0,0,1),(2,2,5)]),(0,[(0,0,1),(0,4,5)]),(1,[(0,3,4),(0,1,5)]),(0,[(0,0,1),(2,4,5)]),(1,[(0,3,4),(2,1,5)]),(0,[(0,0,1),(0,1,4)]),(1,[(3,3,4),(0,1,4)]),(0,[(0,0,4),(1,3,5)]),(1,[(0,1,4),(1,2,5)]),(0,[(0,0,4),(2,3,5)]),(1,[(0,1,3),(2,0,5)]),(14,[(3,1,2)]),(1,[(2,0,3),(1,1,5)]),(14,[(2,0,1),(0,1,3)]),(1,[(2,0,3),(3,1,4)]),(4,[(0,3,4),(0,1,4)]),(9,[(0,0,1),(0,0,3)]),(1,[(0,1,3),(1,0,3)]),(1,[(2,0,3),(3,1,3)]),(1,[(2,0,3),(1,1,2)]),(4,[(0,1,4),(2,2,5)]),(9,[(0,0,3),(2,2,4)]),(2,[(2,0,2),(3,3,4)]),(11,[(0,0,2)]),(11,[(2,0,2)]),(27,[(2,0,1)]),(1,[(2,0,3),(0,1,4),(1,2,6)]),(9,[(0,1,3),(2,2,4)]),(0,[(0,0,4),(2,1,5)]),(23,[(0,1,2)]),(0,[(0,2,3),(0,2,4),(1,3,6)]),(0,[(0,2,3),(0,2,4),(2,1,6)]),(0,[(2,0,3),(0,2,4),(0,1,2)]),(0,[(2,0,3),(0,2,4),(0,0,1)]),(0,[(2,0,3),(0,0,1),(0,2,6)]),(0,[(2,0,3),(0,0,1),(2,2,6)]),(30,[(0,0,2)]),(0,[(2,1,3),(0,2,4),(0,1,2)]),(14,[(0,1,3),(2,0,4)]),(0,[(3,3,4),(0,0,1),(2,4,6)]),(1,[(0,3,4),(3,1,4)]),(0,[(0,0,2),(0,2,4),(1,3,6)]),(0,[(0,0,2),(0,2,4),(2,3,6)]),(0,[(0,0,2),(0,2,4),(2,0,6)]),(0,[(0,0,2),(0,2,4),(2,1,6)]),(0,[(0,2,4),(0,1,2),(0,0,6)]),(0,[(0,2,4),(0,1,2),(2,0,6)]),(7,[(0,1,2),(2,0,4)]),(0,[(0,1,2),(0,2,4),(0,0,1)]),(0,[(0,2,4),(1,3,5),(0,1,2)]),(0,[(0,2,4),(2,3,5),(0,1,2)]),(0,[(0,1,2),(0,2,4),(2,0,6)]),(0,[(0,2,4),(1,1,5),(0,1,2)]),(0,[(0,1,2),(0,2,4),(2,1,6)]),(0,[(0,1,2),(0,0,1),(2,2,6)]),(0,[(0,2,4),(1,3,5),(0,0,1)]),(0,[(2,0,1),(0,2,4),(1,3,6)]),(1,[(1,1,2),(0,1,4)]),(1,[(1,1,2),(0,1,3)]),(1,[(2,1,3),(1,1,2)]),(0,[(0,2,4),(2,3,5),(0,0,1)]),(0,[(2,0,1),(0,2,4),(2,3,6)]),(0,[(0,2,4),(2,0,5),(0,0,1)]),(2,[(3,3,4),(0,2,4)]),(1,[(3,1,4),(2,0,5)]),(1,[(3,1,4),(2,3,5)]),(1,[(3,1,3),(2,4,5)]),(0,[(0,2,4),(0,0,1),(0,2,6)]),(0,[(0,2,4),(0,0,1),(0,4,6)]),(0,[(0,2,4),(0,0,1),(2,4,6)]),(0,[(0,2,4),(0,0,1),(0,1,4)]),(12,[(0,0,3)]),(1,[(1,1,2),(0,3,4)]),(0,[(0,2,4),(2,0,5),(1,3,5)]),(0,[(0,2,4),(2,1,5),(1,3,5)]),(0,[(0,2,4),(1,3,5),(0,2,6)]),(1,[(1,1,2),(0,4,5)]),(1,[(1,1,2),(0,3,5)]),(1,[(1,1,2),(3,3,5)]),(1,[(3,3,4),(1,1,2)]),(0,[(0,2,4),(2,3,5),(2,0,5)]),(0,[(0,2,4),(2,3,5),(2,1,5)]),(0,[(0,2,4),(2,0,5),(2,1,6)]),(2,[(3,3,4),(2,2,5)]),(1,[(0,1,3),(1,2,5)]),(0,[(0,2,4),(0,1,5),(1,3,6)]),(0,[(0,2,4),(0,1,5),(2,0,6)]),(0,[(0,2,4),(0,1,5),(0,0,1)]),(0,[(0,2,4),(2,1,5),(2,0,6)]),(2,[(2,2,3),(2,4,5)]),(0,[(0,2,4),(2,1,5),(0,0,1)]),(0,[(0,2,4),(0,0,1),(0,5,6)]),(0,[(0,2,4),(0,0,1),(1,5,6)]),(0,[(0,2,4),(0,0,1),(2,5,6)]),(0,[(0,2,4),(0,0,1),(3,5,6)]),(0,[(0,0,1),(2,2,5),(0,2,5)]),(0,[(0,0,1),(0,2,5),(2,0,6)]),(0,[(0,0,1),(0,4,5),(1,3,6)]),(29,[(1,1,2)]),(0,[(0,0,1),(0,4,5),(2,3,6)]),(29,[(3,1,2)]),(0,[(0,0,1),(2,4,5),(0,4,5)]),(0,[(0,0,1),(2,4,5),(0,1,4)]),(0,[(0,2,4),(1,3,5),(2,1,2)]),(1,[(1,1,2),(1,0,3)]),(1,[(3,1,3),(1,0,3)]),(35,[(2,0,1)]),(29,[(1,0,2)]),(29,[(3,0,2)]),(35,[(1,0,1)]),(26,[(1,0,1)]),(33,[(1,0,1)]),(25,[(0,0,2)]),(13,[(1,0,2)]),(31,[(0,0,2)]),(30,[(2,0,1)]),(26,[(0,0,2)]),(1,[(1,1,2),(0,3,4),(2,0,6)]),(1,[(1,1,2),(0,3,4),(2,1,6)]),(1,[(3,1,2),(0,1,4),(1,0,3)]),(25,[(1,0,1)]),(25,[(3,0,2)]),(2,[(3,3,4),(0,2,4),(1,0,2)]),(33,[(3,0,1)]),(13,[(3,2,3),(2,0,2),(0,0,1)]),(13,[(2,0,2),(0,0,1)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,5,16,17,20,21,24,25,26,27,28,29,33,37,39,45,47,48,49,52,53,54,55,56,57,58,59],[0,2,3,4,6,7,8,9,10,11,12,13,14,15,18,19,22,23,30,31,32,34,35,36,38,40,41,42,43,44,46,50,51,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,32,65536,131072,1048576,2097152,16777216,33554432,67108864,134217728,268435456,536870912,8589934592,137438953472,549755813888,35184372088832,140737488355328,281474976710656,562949953421312,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488]
def stop_QM : List Nat := [1,4,8,16,64,128,256,512,1024,2048,4096,8192,16384,32768,262144,524288,4194304,8388608,1073741824,2147483648,4294967296,17179869184,34359738368,68719476736,274877906944,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,70368744177664,1125899906842624,2251799813685248,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 254 254 137438953471 27 37 137438953472 (ofL [137438953473,2251799813701632,268435456,4398046511136,72057594038452224,8589934592,140737488356352,16777216,274877906946,4503599627403264,536870912,8796093022272,144115188076904448,17179869184,281474976712704,33554432,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,549755813887]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[25,17,23,29,9,33,41,70,15,7,28,27,8,82,36,26],[39,89,14,3,11,5,10,85,144,74,149,35,1,157,16,59],[6,30,77,73,38,60,42,66,2,19,0,91,164,80,107,43],[88,108,55,261,126,53,76,101,12,62,103,110,71,83,95,114],[153,84,111,64,97,210,284,113,130,254,273,302,190,262,4,22],[109,132,194,265,34,56,129,155,240,136,142,147,193,255,257,258],[259,264,271,274,342,348,364,139,222,263,267,295,314,335,350,358],[67,175,260,266,268,287,307,308,311,316,321,322,327,329,347,354],[370,373,387,112,138,208,270,288,291,301,315,317,323,330,349,359],[361,367,369,374,386,389,393,395,397,401,720,256,275,276,281,285],[289,293,298,299,300,306,309,312,318,319,324,328,333,336,338,339],[343,345,352,356,357,360,379,390,414,467,522,548,13,40,98,115],[127,131,168,183,248,269,272,277,278,279,286,290,294,296,297,303],[313,320,326,331,332,334,340,344,346,355,362,363,365,366,368,372],[385,392,408,410,412,413,424,429,431,433,442,444,450,463,497,508],[542,547,575,662,191,238,280,292,304,305,325,341,353,376,378,384],[391,394,396,402,426,427,430,438,446,449,451]]
def stop_d_3 : List (List Nat) := [[w12,w10,w16,w87],[w10,w13,w269,w0],[w14,w5,w99,w8],[w10,w9,w99,w8],[w12,w9,w74,w8],[w118,w11,w1,w29],[w10,w3,w269,w8],[w10,w16,w99,w8],[w12,w16,w74,w8],[w10,w118,w2,w29],[w118,w59,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 11 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w7,w12,w10,w83,w0],[w7,w428,w2,w5,w0],[w7,w5,w490,w1,w0],[w7,w12,w96,w15,w0],[w7,w96,w17,w2,w5],[w7,w17,w54,w2,w5],[w46,w250,w20,w1,w0],[w7,w12,w10,w16,w0],[w7,w149,w2,w5,w0],[w7,w304,w5,w11,w1],[w12,w10,w41,w13,w0],[w175,w12,w10,w13,w0],[w7,w5,w110,w1,w0],[w7,w12,w14,w15,w0],[w7,w14,w17,w2,w5],[w7,w98,w219,w5,w0],[w204,w5,w192,w1,w0],[w7,w5,w491,w1,w0],[w420,w5,w11,w1,w0],[w7,w12,w10,w17,w3],[w7,w3,w158,w1,w88],[w402,w17,w2,w5,w1],[w7,w17,w2,w5,w376],[w414,w17,w2,w5,w1],[w204,w17,w2,w5,w1],[w7,w17,w98,w5,w1],[w41,w98,w5,w1,w0],[w41,w2,w5,w190,w0],[w41,w2,w347,w5,w0],[w204,w5,w56,w1,w0],[w7,w5,w358,w1,w0],[w204,w2,w35,w5,w0],[w7,w98,w35,w5,w0],[w46,w4,w20,w189,w8],[w46,w108,w4,w8,w0],[w12,w10,w34,w16,w0],[w149,w4,w469,w5,w0],[w10,w2,w16,w5,w87],[w391,w12,w10,w13,w0],[w12,w34,w13,w32,w0],[w12,w10,w13,w0,w87],[w148,w12,w10,w13,w0],[w10,w13,w99,w0],[w12,w10,w13,w74,w0],[w12,w13,w74,w0],[w25,w5,w110,w1,w0],[w5,w110,w169,w1,w0],[w14,w180,w4,w23,w0],[w4,w5,w110,w1,w0],[w14,w180,w4,w15,w0],[w149,w4,w59,w5,w0],[w4,w126,w359,w1,w0],[w4,w350,w5,w1,w0],[w5,w110,w1,w0,w22],[w14,w5,w11,w8,w22],[w14,w251,w4,w15,w0],[w14,w5,w99,w1,w0],[w12,w14,w5,w8,w22],[w14,w2,w35,w5,w22],[w238,w14,w2,w5,w8],[w9,w11,w1,w29,w22],[w12,w10,w426,w1,w0],[w12,w10,w357,w1,w0],[w12,w10,w9,w1,w87],[w12,w9,w486,w1,w0],[w10,w9,w99,w1,w0],[w12,w9,w74,w1,w0],[w12,w10,w9,w8,w22],[w9,w5,w99,w8,w1],[w2,w9,w5,w74,w8],[w3,w74,w11,w8,w6],[w408,w4,w5,w1,w0],[w4,w5,w488,w1,w0],[w10,w3,w99,w8,w6],[w12,w3,w74,w8,w6],[w12,w10,w4,w64,w0],[w38,w2,w3,w74,w8],[w118,w2,w1,w29,w6],[w46,w4,w2,w64,w0],[w5,w3,w74,w11,w8],[w53,w5,w268,w1,w0],[w4,w5,w268,w27,w0],[w116,w4,w346,w5,w0],[w425,w5,w11,w1,w0],[w202,w5,w268,w1,w0],[w4,w334,w11,w386,w0],[w4,w3,w369,w127,w0],[w4,w5,w493,w127,w0],[w16,w11,w1,w29,w22],[w238,w3,w11,w1,w29],[w118,w5,w11,w8,w1],[w10,w5,w3,w99,w8],[w12,w5,w3,w74,w8],[w12,w3,w32,w1,w87],[w12,w34,w3,w32,w8],[w10,w3,w269,w1,w0],[w12,w10,w3,w8,w87],[w12,w480,w3,w8,w0],[w19,w12,w10,w16,w0],[w10,w3,w99,w8,w0],[w12,w3,w74,w8,w0],[w10,w3,w99,w8],[w12,w10,w3,w74,w8],[w12,w3,w74,w8],[w12,w10,w16,w8,w22],[w395,w4,w5,w27,w0],[w12,w4,w372,w27,w0],[w16,w5,w99,w8,w1],[w19,w149,w2,w5,w0],[w2,w3,w74,w8,w29],[w10,w2,w16,w29,w22],[w238,w10,w2,w3,w29],[w58,w2,w3,w74,w8],[w2,w16,w5,w74,w8],[w10,w118,w2,w5,w8],[w53,w5,w358,w1,w0],[w118,w2,w5,w1,w29],[w63,w118,w2,w5,w1],[w59,w16,w5,w8,w22],[w14,w118,w2,w5,w8],[w118,w59,w3,w8,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 11) (nx := stop_x_3) (decHints stop_P 84 [18307098343497972111,4314716389643108109,8015112932594792847,3403369965855639280,4824251332756976372,17667389131002134363,17451216348888350546,17523290512453746547,14609605782865394584,17356759683333015218,14919848058919379660,18352766125144404511,2246419894446820614,5980270043099762162,241368623]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 121 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w289,w2,w36,w5,w1,w0],[w7,w323,w2,w5,w1,w0],[w7,w310,w2,w5,w1,w0],[w7,w218,w2,w13,w5,w0],[w36,w5,w11,w1,w76,w0],[w10,w2,w36,w5,w76,w0],[w247,w2,w36,w5,w1,w0],[w7,w17,w2,w3,w1,w6],[w7,w83,w5,w11,w1,w0],[w7,w12,w83,w5,w1,w0],[w7,w2,w83,w5,w26,w0],[w7,w10,w2,w83,w5,w0],[w7,w96,w2,w5,w23,w0],[w7,w48,w96,w2,w5,w0],[w7,w96,w5,w11,w1,w0],[w7,w12,w96,w5,w1,w0],[w7,w96,w2,w15,w5,w0],[w7,w57,w96,w2,w5,w0],[w2,w36,w5,w1,w226,w0],[w7,w2,w338,w5,w1,w0],[w36,w5,w84,w11,w1,w0],[w12,w36,w5,w84,w1,w0],[w7,w12,w15,w36,w1,w0],[w7,w12,w10,w36,w1,w0],[w2,w265,w36,w5,w1,w0],[w7,w17,w2,w36,w5,w1],[w286,w2,w36,w5,w1,w0],[w41,w2,w36,w5,w1,w0],[w7,w186,w5,w11,w1,w0],[w7,w10,w2,w186,w5,w0],[w7,w17,w2,w5,w3,w1],[w7,w309,w2,w5,w1,w0],[w7,w54,w2,w5,w45,w0],[w7,w284,w2,w5,w1,w0],[w7,w2,w339,w5,w1,w0],[w7,w3,w11,w1,w275,w0],[w7,w237,w3,w11,w1,w0],[w7,w12,w10,w3,w45,w0],[w2,w140,w5,w1,w0,w112],[w7,w324,w2,w5,w1,w0],[w259,w2,w69,w5,w1,w0],[w7,w108,w2,w5,w1,w0],[w7,w54,w5,w11,w1,w0],[w7,w54,w2,w15,w5,w0],[w7,w54,w2,w5,w8,w0],[w7,w97,w2,w5,w1,w0],[w7,w55,w2,w24,w5,w1],[w7,w46,w20,w5,w1,w0],[w7,w46,w20,w1,w0],[w7,w17,w20,w2,w5,w1],[w41,w20,w2,w5,w1,w0],[w250,w2,w5,w3,w1,w0],[w46,w250,w2,w3,w1,w0],[w7,w215,w2,w5,w1,w0],[w7,w211,w2,w5,w1,w0],[w7,w71,w2,w13,w5,w0],[w2,w140,w69,w5,w1,w0],[w7,w140,w5,w11,w1,w0],[w7,w10,w2,w140,w5,w0],[w2,w340,w3,w1,w0,w6],[w7,w16,w5,w11,w1,w0],[w7,w12,w16,w5,w1,w0],[w7,w2,w16,w5,w26,w0],[w7,w10,w2,w16,w5,w0],[w174,w7,w49,w2,w5,w1],[w7,w49,w5,w11,w1,w0],[w7,w10,w49,w2,w5,w0],[w7,w21,w49,w2,w5,w1],[w7,w13,w5,w70,w1,w0],[w7,w17,w2,w13,w5,w1],[w7,w17,w3,w70,w1,w6],[w7,w89,w3,w1,w88,w6],[w7,w89,w17,w3,w1,w6],[w7,w10,w17,w2,w3,w6],[w65,w7,w17,w2,w3,w1],[w7,w12,w10,w13,w0,w6],[w7,w13,w5,w1,w52,w0],[w7,w13,w5,w192,w1,w0],[w7,w248,w2,w13,w5,w0],[w7,w342,w5,w11,w1,w0],[w7,w244,w5,w11,w1,w0],[w7,w13,w5,w11,w26,w0],[w7,w10,w13,w5,w11,w0],[w7,w12,w10,w13,w5,w0],[w7,w12,w10,w13,w0],[w7,w2,w166,w13,w5,w0],[w41,w2,w13,w5,w1,w0],[w10,w41,w2,w13,w5,w0],[w175,w10,w2,w13,w5,w0],[w7,w13,w5,w56,w1,w0],[w7,w30,w2,w13,w5,w0],[w285,w2,w9,w5,w1,w0],[w7,w14,w2,w5,w23,w0],[w7,w48,w14,w2,w5,w0],[w7,w14,w5,w11,w1,w0],[w7,w12,w14,w5,w1,w0],[w7,w14,w2,w15,w5,w0],[w7,w57,w14,w2,w5,w0],[w155,w3,w56,w1,w0,w6],[w103,w155,w3,w1,w0,w6],[w7,w2,w123,w5,w1,w0],[w7,w21,w9,w5,w11,w1],[w7,w12,w15,w9,w1,w0],[w7,w12,w10,w9,w1,w0],[w7,w12,w21,w9,w5,w1],[w7,w17,w2,w9,w5,w1],[w7,w2,w9,w5,w1,w100],[w41,w2,w9,w5,w1,w0],[w7,w17,w3,w11,w1,w6],[w41,w3,w11,w1,w0,w6],[w7,w109,w5,w11,w1,w0],[w7,w12,w17,w3,w1,w6],[w12,w41,w3,w1,w0,w6],[w7,w12,w10,w3,w23,w0],[w7,w5,w3,w1,w272,w0],[w7,w17,w2,w3,w26,w6],[w65,w7,w17,w2,w5,w1],[w7,w206,w2,w3,w0,w6],[w65,w41,w2,w5,w1,w0],[w7,w62,w10,w2,w5,w0],[w7,w10,w2,w109,w5,w0],[w41,w2,w3,w221,w1,w0],[w65,w41,w2,w3,w1,w0],[w2,w5,w3,w193,w1,w0],[w7,w115,w2,w5,w1,w0],[w7,w2,w124,w5,w1,w0],[w7,w199,w2,w5,w1,w0],[w7,w2,w5,w1,w86,w0],[w7,w77,w129,w2,w5,w1],[w7,w33,w2,w219,w5,w0],[w7,w33,w5,w192,w1,w0],[w7,w17,w5,w3,w11,w1],[w7,w5,w3,w158,w1,w0],[w41,w5,w3,w11,w1,w0],[w7,w246,w5,w11,w1,w0],[w7,w116,w5,w167,w1,w0],[w7,w343,w5,w11,w1,w0],[w7,w3,w11,w1,w29,w0],[w7,w58,w3,w11,w1,w0],[w7,w80,w5,w11,w1,w0],[w7,w12,w17,w5,w3,w1],[w7,w12,w10,w15,w3,w0],[w7,w15,w3,w158,w1,w0],[w7,w12,w15,w3,w1,w88],[w7,w12,w17,w15,w3,w1],[w12,w41,w5,w3,w1,w0],[w12,w10,w41,w3,w1,w0],[w175,w12,w10,w3,w1,w0],[w7,w12,w10,w3,w8,w0],[w7,w17,w5,w3,w70,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 121) (nx := stop_x_4) (decHints stop_P 130 [16209070652188751226,3401048068843401075,6066314607623873268,5963737741551883755,8357171782875073333,5829546168603529450,1008440534692525359,13318588811544427262,1075177111670404019,15254745338418951727,9508043534912126648,17663673266578125559,6431014481164205837,13328174076454826933,3423579110687538359,10172554595015848184]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w7,w89,w5,w3,w1,w88],[w7,w89,w17,w5,w3,w1],[w7,w62,w2,w5,w1,w88],[w7,w62,w17,w2,w5,w1],[w7,w10,w17,w2,w5,w3],[w2,w340,w5,w3,w1,w0],[w7,w129,w17,w2,w5,w1],[w7,w17,w2,w5,w356,w1],[w7,w235,w17,w2,w5,w1],[w7,w94,w17,w2,w5,w1],[w7,w17,w2,w5,w3,w26],[w7,w33,w17,w2,w5,w1],[w7,w206,w2,w5,w3,w0],[w41,w2,w5,w356,w1,w0],[w389,w41,w2,w5,w1,w0],[w33,w41,w2,w5,w1,w0],[w390,w41,w2,w5,w1,w0],[w419,w41,w2,w5,w1,w0],[w94,w41,w2,w5,w1,w0],[w41,w129,w2,w5,w1,w0],[w7,w10,w2,w80,w5,w0],[w155,w5,w3,w56,w1,w0],[w103,w155,w5,w3,w1,w0],[w7,w33,w5,w56,w1,w0],[w7,w33,w2,w35,w5,w0],[w7,w21,w2,w80,w5,w1],[w38,w2,w3,w193,w1,w0],[w7,w17,w3,w1,w52,w6],[w7,w66,w17,w3,w1,w6],[w54,w4,w5,w11,w8,w0],[w17,w54,w4,w2,w5,w0],[w53,w54,w2,w5,w1,w0],[w54,w4,w2,w5,w27,w0],[w19,w54,w2,w5,w8,w0],[w54,w4,w5,w8,w111,w0],[w212,w97,w2,w5,w1,w0],[w4,w97,w121,w5,w1,w0],[w4,w97,w5,w11,w1,w0],[w4,w97,w2,w5,w8,w0],[w46,w55,w4,w1,w0],[w4,w2,w5,w1,w519,w0],[w46,w4,w20,w24,w1,w0],[w46,w4,w20,w5,w8,w0],[w46,w319,w20,w1,w0],[w46,w4,w20,w189,w1,w0],[w46,w4,w20,w8,w0],[w297,w4,w20,w5,w1,w0],[w108,w4,w5,w8,w47,w0],[w133,w4,w20,w5,w8,w0],[w201,w4,w20,w5,w1,w0],[w101,w4,w20,w5,w27,w0],[w441,w4,w2,w5,w27,w0],[w281,w4,w20,w5,w27,w0],[w19,w108,w2,w5,w1,w0],[w46,w4,w2,w3,w189,w8],[w46,w4,w2,w16,w8,w0],[w303,w4,w2,w5,w8,w0],[w133,w4,w2,w16,w5,w0],[w67,w2,w16,w5,w8,w22],[w4,w71,w2,w16,w5,w0],[w4,w59,w16,w5,w1,w0],[w292,w4,w2,w5,w1,w0],[w292,w4,w5,w11,w1,w0],[w12,w10,w4,w16,w0],[w149,w4,w2,w5,w0],[w10,w34,w2,w16,w5,w0],[w4,w479,w5,w11,w1,w0],[w10,w49,w4,w5,w11,w0],[w10,w49,w34,w2,w5,w0],[w49,w4,w5,w56,w1,w0],[w30,w49,w4,w2,w5,w0],[w89,w120,w3,w1,w0,w6],[w19,w17,w2,w3,w1,w6],[w12,w37,w13,w1,w0,w6],[w304,w4,w5,w11,w1,w0],[w4,w5,w499,w11,w1,w0],[w244,w4,w5,w170,w1,w0],[w34,w13,w5,w11,w1,w0],[w37,w13,w5,w11,w1,w0],[w202,w13,w5,w11,w1,w0],[w4,w13,w5,w11,w127,w0],[w19,w13,w5,w11,w1,w0],[w4,w13,w11,w1,w29,w0],[w4,w13,w5,w223,w1,w0],[w12,w10,w214,w13,w0],[w12,w10,w34,w4,w13,w0],[w12,w10,w34,w13,w0],[w12,w10,w4,w13,w0,w146],[w12,w10,w4,w13,w32,w0],[w12,w10,w104,w4,w13,w0],[w12,w10,w13,w0,w22],[w7,w12,w10,w4,w13,w0],[w12,w37,w13,w5,w1,w0],[w19,w10,w2,w13,w5,w0],[w34,w2,w13,w5,w32,w0],[w10,w2,w13,w5,w0,w87],[w148,w10,w2,w13,w5,w0],[w243,w4,w2,w5,w27,w0],[w203,w4,w13,w5,w1,w0],[w25,w2,w5,w1,w231,w0],[w25,w14,w5,w11,w1,w0],[w25,w12,w14,w5,w1,w0],[w25,w12,w10,w9,w1,w0],[w180,w4,w9,w5,w1,w0],[w14,w4,w5,w56,w1,w0],[w4,w9,w5,w110,w1,w0],[w14,w5,w169,w11,w1,w0],[w251,w4,w9,w5,w1,w0],[w12,w14,w5,w169,w1,w0],[w14,w21,w2,w5,w169,w1],[w14,w180,w4,w1,w0,w6],[w14,w4,w59,w5,w23,w0],[w48,w14,w4,w59,w5,w0],[w14,w4,w5,w1,w532,w0],[w14,w180,w4,w5,w1,w0],[w14,w4,w59,w15,w5,w0],[w57,w14,w4,w59,w5,w0],[w4,w130,w5,w156,w1,w0],[w14,w4,w130,w5,w23,w0],[w4,w130,w126,w5,w1,w0],[w14,w4,w5,w359,w1,w0],[w14,w4,w130,w15,w5,w0],[w4,w5,w110,w1,w0,w6],[w14,w2,w5,w8,w22,w6],[w14,w4,w5,w1,w52,w0],[w77,w14,w4,w2,w5,w0],[w14,w4,w2,w5,w85,w0],[w14,w4,w2,w15,w231,w0],[w14,w4,w5,w512,w1,w0],[w4,w2,w5,w110,w1,w0],[w14,w4,w2,w5,w144,w0],[w413,w4,w5,w11,w1,w0],[w14,w4,w5,w110,w1,w0],[w4,w5,w110,w11,w1,w0],[w4,w5,w110,w1,w0],[w14,w5,w11,w1,w0,w22],[w14,w4,w5,w144,w11,w0],[w116,w14,w4,w5,w11,w0],[w14,w4,w5,w11,w8,w0],[w28,w14,w4,w5,w11,w0],[w14,w251,w4,w5,w1,w0],[w12,w14,w5,w1,w0,w22],[w12,w14,w4,w15,w0],[w12,w14,w4,w5,w8,w0],[w14,w4,w5,w70,w1,w0],[w14,w17,w4,w2,w5,w1],[w14,w17,w4,w2,w5,w0],[w14,w149,w4,w2,w5,w0],[w14,w4,w2,w5,w100,w0],[w14,w4,w2,w35,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 121) (nx := stop_x_4) (decHints stop_P 259 [10360797501706190607,3706369856077293821,18090872970556346847,6176041678218956614,64934821857771564,7714214607804827301,6248018146919869350,17777590554213703786,886933608975480227,6177899839338111083,406438232707884470,8015015418127369552,2256314339857510677,3445799096056868882,13600654524512472686,8026453463793602035,17563228580205238774,4317549013037416833,4175878859259587643,16950207150648946491,11481486752602591291,1258878242039780593,1353735788502662502,5329447346024932598,17001090731105798646,407276815080483830,37149469983113247,14658937253183879999,16192407958278315506,8058049274534628881,895963184999928826]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w14,w21,w2,w5,w1,w22],[w14,w2,w5,w8,w22],[w44,w14,w2,w8,w22,w6],[w4,w350,w3,w1,w0,w6],[w30,w2,w3,w8,w22,w6],[w2,w9,w1,w29,w22,w6],[w4,w2,w5,w362,w1,w0],[w423,w4,w5,w11,w1,w0],[w116,w4,w351,w5,w1,w0],[w4,w5,w362,w11,w1,w0],[w249,w4,w5,w11,w1,w0],[w4,w5,w489,w11,w1,w0],[w4,w9,w5,w11,w1,w378],[w9,w5,w11,w8,w1,w22],[w4,w9,w11,w1,w29,w0],[w12,w10,w214,w9,w1,w0],[w12,w10,w34,w9,w1,w0],[w12,w10,w9,w169,w1,w0],[w12,w10,w9,w1,w0,w22],[w12,w10,w4,w9,w8,w0],[w12,w9,w5,w8,w1,w22],[w17,w120,w2,w9,w5,w1],[w233,w2,w9,w5,w1,w100],[w10,w2,w5,w357,w1,w0],[w10,w2,w9,w5,w1,w87],[w63,w2,w9,w5,w1,w22],[w10,w2,w9,w5,w8,w22],[w2,w35,w9,w5,w1,w22],[w320,w2,w35,w9,w5,w1],[w2,w9,w5,w1,w29,w22],[w10,w3,w11,w8,w22,w6],[w72,w33,w5,w11,w1,w0],[w4,w5,w11,w64,w1,w0],[w205,w4,w5,w11,w1,w0],[w33,w4,w5,w11,w51,w0],[w12,w10,w3,w8,w22,w6],[w72,w12,w10,w3,w1,w0],[w93,w12,w10,w4,w1,w0],[w12,w10,w4,w132,w1,w0],[w12,w10,w4,w3,w51,w0],[w4,w3,w1,w272,w0,w42],[w12,w33,w4,w27,w0,w6],[w12,w37,w3,w23,w1,w0],[w12,w4,w5,w64,w1,w0],[w12,w205,w4,w5,w1,w0],[w12,w33,w4,w5,w51,w0],[w17,w4,w2,w5,w1,w533],[w4,w2,w5,w64,w26,w0],[w10,w4,w2,w5,w86,w0],[w10,w4,w2,w5,w64,w0],[w2,w3,w32,w1,w87,w6],[w34,w2,w3,w32,w8,w6],[w10,w2,w3,w8,w87,w6],[w38,w10,w2,w3,w8,w22],[w4,w98,w5,w27,w0,w6],[w62,w37,w2,w5,w1,w0],[w37,w2,w109,w5,w1,w0],[w2,w35,w3,w8,w22,w6],[w19,w115,w2,w5,w1,w0],[w19,w2,w124,w5,w1,w0],[w2,w16,w1,w29,w22,w6],[w38,w63,w2,w3,w1,w22],[w115,w2,w5,w8,w1,w22],[w2,w124,w5,w8,w1,w22],[w2,w5,w1,w86,w382,w0],[w279,w2,w5,w1,w86,w0],[w2,w5,w1,w86,w0,w22],[w199,w4,w2,w5,w1,w0],[w176,w2,w123,w5,w1,w0],[w4,w5,w64,w1,w383,w0],[w282,w4,w5,w64,w1,w0],[w4,w2,w5,w64,w47,w0],[w67,w4,w2,w5,w64,w0],[w58,w94,w4,w11,w1,w0],[w4,w3,w11,w27,w26,w0],[w4,w3,w158,w1,w0,w42],[w10,w5,w3,w11,w8,w22],[w53,w33,w5,w11,w1,w0],[w33,w4,w5,w11,w27,w0],[w4,w5,w494,w11,w1,w0],[w246,w4,w5,w11,w8,w0],[w4,w346,w5,w11,w1,w0],[w116,w298,w4,w5,w1,w0],[w201,w4,w5,w167,w1,w0],[w202,w33,w5,w11,w1,w0],[w422,w4,w5,w11,w1,w0],[w33,w4,w5,w11,w127,w0],[w4,w3,w11,w127,w386,w0],[w58,w4,w3,w11,w127,w0],[w4,w334,w5,w11,w127,w0],[w417,w4,w5,w11,w127,w0],[w19,w3,w11,w1,w29,w0],[w19,w58,w3,w11,w1,w0],[w19,w16,w5,w11,w1,w0],[w3,w11,w1,w228,w29,w0],[w3,w11,w8,w1,w29,w22],[w4,w16,w11,w1,w29,w0],[w3,w11,w1,w29,w0,w22],[w58,w3,w11,w8,w1,w22],[w4,w3,w369,w11,w1,w0],[w16,w5,w11,w8,w1,w22],[w33,w4,w5,w223,w1,w0],[w12,w10,w17,w4,w3,w0],[w12,w37,w15,w3,w1,w0],[w4,w3,w158,w1,w0,w88],[w15,w3,w99,w1,w0],[w12,w120,w15,w3,w1,w0],[w53,w12,w10,w3,w1,w0],[w12,w10,w4,w3,w27,w0],[w12,w10,w5,w3,w8,w22],[w12,w34,w3,w32,w1,w0],[w12,w10,w313,w34,w1,w0],[w12,w10,w3,w1,w0,w87],[w12,w10,w34,w3,w8,w0],[w12,w10,w4,w352,w1,w0],[w12,w10,w4,w3,w8,w146],[w148,w12,w10,w3,w1,w0],[w232,w12,w10,w4,w1,w0],[w12,w10,w4,w3,w32,w8],[w12,w10,w214,w3,w8,w0],[w12,w10,w3,w8,w228,w0],[w19,w12,w10,w3,w8,w0],[w12,w10,w3,w8,w0,w22],[w12,w10,w3,w8,w22],[w12,w10,w4,w16,w8,w0],[w12,w33,w4,w5,w27,w0],[w94,w12,w4,w5,w27,w0],[w19,w12,w16,w5,w1,w0],[w12,w16,w5,w8,w1,w22],[w89,w120,w5,w3,w1,w0],[w4,w2,w5,w1,w86,w88],[w17,w4,w2,w5,w1,w86],[w62,w120,w2,w5,w1,w0],[w235,w120,w2,w5,w1,w0],[w17,w4,w2,w5,w376,w0],[w17,w4,w2,w5,w364,w1],[w17,w4,w98,w5,w1,w0],[w17,w4,w2,w5,w360,w1],[w19,w17,w2,w5,w3,w1],[w203,w4,w15,w3,w1,w0],[w19,w2,w16,w5,w26,w0],[w149,w4,w2,w5,w8,w0],[w233,w2,w123,w5,w1,w0],[w2,w5,w3,w32,w1,w87],[w34,w2,w5,w3,w32,w8],[w10,w2,w5,w3,w8,w87],[w10,w34,w2,w80,w5,w0],[w19,w10,w2,w16,w5,w0],[w10,w2,w3,w8,w29,w22],[w10,w4,w2,w16,w29,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 121) (nx := stop_x_4) (decHints stop_P 233 [6150753867642813551,12030620875068013631,18176248767769079839,431852141019217683,12949713592799130991,4599283866824340478,1582378991191211871,13802678474001284927,5700078319224977919,6003948321435029010,3172165305861562203,13942881704382619871,9162556957033212402,9151863644934238210,18018045035714048196,6340471101255301697,1004606158206269743,1081419369193160670,3187189600927362847,14035907197984783148,5705123933761040658,17492912470886409971,8013023242664042265,14036083024349572117,9163747977819190194,13371174046713978103,14609652949904175822,10323369095466578146,4573391895915578057,6879235372630695684,8012945336453288949,18011577123603897170,17669226225537863509,3389793797905665843,196751104347643]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w58,w10,w2,w3,w8,w22],[w10,w2,w16,w5,w8,w22],[w53,w33,w5,w56,w1,w0],[w4,w5,w56,w64,w1,w0],[w103,w4,w5,w64,w1,w0],[w4,w2,w5,w64,w172,w0],[w30,w4,w2,w5,w64,w0],[w30,w4,w98,w5,w1,w0],[w411,w4,w2,w5,w1,w0],[w30,w4,w2,w5,w190,w0],[w30,w4,w2,w347,w5,w0],[w30,w2,w5,w3,w8,w22],[w4,w2,w5,w190,w81,w0],[w4,w2,w5,w364,w81,w1],[w4,w455,w5,w81,w1,w0],[w4,w2,w5,w360,w81,w1],[w4,w98,w5,w81,w1,w0],[w4,w456,w5,w1,w0],[w4,w2,w5,w363,w1,w0],[w4,w2,w5,w190,w27,w0],[w4,w2,w3,w507,w27,w0],[w4,w98,w5,w27,w1,w0],[w4,w98,w2,w5,w27,w0],[w4,w98,w5,w27,w0],[w4,w2,w5,w27,w531,w0],[w4,w2,w5,w372,w27,w0],[w4,w2,w5,w363,w27,w0],[w415,w4,w2,w5,w27,w0],[w37,w2,w344,w5,w1,w0],[w236,w37,w2,w5,w1,w0],[w37,w2,w5,w190,w1,w0],[w452,w2,w5,w1,w0],[w37,w98,w5,w1,w0],[w203,w4,w35,w3,w1,w0],[w2,w35,w5,w3,w8,w22],[w430,w4,w2,w3,w1,w0],[w2,w16,w5,w1,w29,w22],[w58,w63,w2,w3,w1,w22],[w63,w2,w16,w5,w1,w22],[w4,w59,w16,w5,w8,w0],[w14,w2,w16,w5,w8,w22],[w4,w328,w5,w1,w0],[w4,w2,w5,w511,w1,w0],[w4,w98,w126,w5,w1,w0],[w4,w2,w5,w1,w527,w0],[w59,w16,w3,w8,w22,w6],[w429,w4,w2,w1,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 121) (nx := stop_x_4) (decHints stop_P 49 [1005498323956838188,13091972224371634095,4543669305542512645,7302133418838410738,2160372488258677518,6582966282403229495,5151912886502]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := ((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ stop_d_5_3))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 stop_l_5_3))
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 497 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w2,w139,w36,w5,w1,w0],[w7,w323,w2,w3,w1,w0,w6],[w7,w310,w2,w3,w1,w0,w6],[w7,w258,w2,w13,w1,w0,w6],[w7,w258,w2,w5,w1,w0],[w7,w218,w2,w13,w3,w0,w6],[w7,w218,w2,w5,w3,w1,w0],[w7,w2,w139,w13,w5,w1,w0],[w2,w139,w69,w5,w3,w1,w0],[w7,w454,w2,w5,w3,w1,w0],[w7,w289,w2,w5,w3,w1,w0],[w2,w69,w3,w1,w76,w0,w6],[w301,w2,w3,w1,w76,w0,w6],[w2,w36,w5,w1,w76,w0,w6],[w2,w36,w5,w1,w76,w0],[w7,w2,w83,w36,w5,w1,w0],[w7,w198,w2,w83,w1,w0,w6],[w7,w2,w337,w3,w1,w0,w6],[w7,w434,w2,w3,w1,w0,w6],[w7,w2,w83,w5,w1,w0,w6],[w7,w2,w83,w5,w1,w0],[w7,w283,w2,w36,w5,w1,w0],[w7,w2,w3,w495,w1,w0,w6],[w7,w96,w2,w5,w1,w0,w6],[w7,w96,w2,w5,w1,w0],[w7,w96,w2,w3,w23,w0,w6],[w7,w48,w96,w2,w3,w0,w6],[w2,w69,w3,w84,w1,w0,w6],[w7,w290,w69,w3,w1,w0,w6],[w7,w248,w2,w3,w1,w0,w6],[w7,w2,w474,w3,w1,w0,w6],[w2,w36,w5,w84,w1,w0,w6],[w7,w12,w36,w5,w1,w0,w6],[w7,w2,w36,w5,w23,w1,w0],[w7,w48,w2,w36,w5,w1,w0],[w2,w36,w5,w84,w1,w0],[w7,w36,w5,w11,w1,w0],[w7,w12,w36,w5,w1,w0],[w7,w2,w15,w36,w5,w1,w0],[w7,w2,w36,w5,w1,w26,w0],[w7,w57,w2,w36,w5,w1,w0],[w7,w10,w2,w36,w5,w1,w0],[w2,w36,w3,w1,w226,w0,w6],[w7,w2,w338,w3,w1,w0,w6],[w2,w5,w3,w1,w76,w0,w112],[w7,w2,w345,w3,w1,w0,w6],[w7,w2,w186,w5,w1,w0,w6],[w7,w2,w186,w5,w1,w0],[w7,w10,w2,w3,w76,w0,w6],[w7,w247,w2,w3,w1,w0,w6],[w7,w2,w5,w3,w1,w377,w0],[w2,w69,w5,w3,w1,w76,w0],[w7,w5,w3,w11,w1,w76,w0],[w7,w10,w2,w5,w3,w76,w0],[w7,w2,w345,w5,w3,w1,w0],[w7,w247,w2,w5,w3,w1,w0],[w7,w2,w3,w1,w524,w0,w6],[w7,w309,w2,w3,w1,w0,w6],[w7,w54,w2,w3,w45,w0,w6],[w7,w20,w2,w5,w45,w1,w0],[w7,w440,w2,w3,w45,w1,w0],[w7,w2,w83,w5,w45,w1,w0],[w7,w237,w2,w3,w1,w0,w6],[w7,w2,w3,w1,w518,w0,w6],[w7,w198,w2,w13,w1,w0,w6],[w7,w2,w13,w5,w45,w1,w0],[w7,w12,w3,w45,w1,w0,w6],[w7,w2,w3,w1,w275,w0,w6],[w7,w293,w2,w3,w1,w0,w6],[w7,w10,w2,w3,w45,w0,w6],[w7,w2,w5,w3,w159,w1,w0],[w7,w179,w2,w5,w3,w1,w0],[w7,w5,w3,w11,w45,w1,w0],[w7,w12,w5,w3,w45,w1,w0],[w7,w2,w337,w5,w3,w1,w0],[w7,w2,w5,w3,w1,w275,w0],[w7,w237,w2,w5,w3,w1,w0],[w7,w293,w2,w5,w3,w1,w0],[w7,w2,w5,w3,w45,w26,w0],[w7,w10,w2,w5,w3,w45,w0],[w7,w280,w3,w45,w1,w0,w6],[w7,w179,w2,w3,w159,w1,w0],[w7,w280,w3,w159,w1,w0,w6],[w7,w284,w2,w3,w1,w0,w6],[w7,w2,w339,w3,w1,w0,w6],[w7,w179,w2,w3,w23,w1,w0],[w7,w66,w3,w45,w1,w0,w6],[w2,w140,w3,w1,w0,w112,w6],[w7,w2,w13,w5,w1,w0,w112],[w7,w2,w3,w1,w517,w0,w6],[w2,w5,w3,w84,w1,w0,w112],[w7,w12,w5,w3,w1,w0,w112],[w7,w324,w2,w3,w1,w0,w6],[w7,w259,w2,w5,w1,w0],[w7,w108,w2,w3,w1,w0,w6],[w7,w54,w2,w5,w1,w0],[w7,w54,w2,w3,w8,w0,w6],[w7,w97,w2,w3,w1,w0,w6],[w7,w55,w2,w5,w1,w0],[w7,w20,w5,w1,w47,w0],[w7,w20,w2,w5,w84,w1,w0],[w7,w20,w2,w69,w5,w1,w0],[w7,w20,w5,w11,w1,w0],[w7,w20,w2,w15,w5,w1,w0],[w7,w10,w20,w2,w5,w1,w0],[w7,w20,w2,w24,w5,w1,w0],[w7,w21,w20,w2,w5,w1,w0],[w7,w20,w2,w5,w8,w1,w0],[w7,w2,w3,w1,w230,w0,w6],[w7,w2,w141,w3,w1,w0],[w7,w2,w125,w5,w1,w0],[w7,w2,w141,w125,w1,w0],[w7,w2,w141,w5,w3,w1,w0],[w7,w46,w2,w5,w3,w1,w0],[w7,w46,w2,w3,w1,w0],[w7,w217,w2,w5,w1,w0],[w7,w215,w2,w3,w1,w0,w6],[w7,w211,w2,w3,w1,w0,w6],[w7,w105,w2,w13,w1,w0,w6],[w7,w105,w2,w5,w1,w0],[w7,w71,w2,w13,w3,w0,w6],[w7,w71,w2,w5,w3,w1,w0],[w7,w50,w2,w13,w5,w1,w0],[w7,w2,w5,w3,w157,w1,w0],[w7,w326,w2,w5,w3,w1,w0],[w7,w79,w2,w13,w5,w1,w0],[w7,w2,w478,w3,w1,w0,w6],[w7,w2,w140,w5,w1,w0,w6],[w7,w2,w140,w5,w1,w0],[w7,w2,w83,w13,w5,w1,w0],[w7,w44,w2,w13,w1,w0,w6],[w7,w2,w16,w13,w5,w1,w0],[w7,w44,w2,w16,w1,w0,w6],[w7,w2,w122,w3,w1,w0,w6],[w7,w181,w2,w3,w1,w0,w6],[w7,w2,w16,w5,w1,w0,w6],[w7,w2,w16,w5,w1,w0],[w7,w2,w266,w3,w1,w0,w6],[w7,w49,w2,w5,w1,w0,w6],[w7,w49,w2,w5,w1,w0],[w174,w7,w49,w2,w3,w1,w6],[w7,w13,w3,w70,w1,w0,w6],[w7,w17,w2,w13,w3,w1,w6],[w7,w2,w15,w13,w5,w1,w0],[w7,w2,w265,w3,w1,w0,w6],[w7,w15,w3,w70,w1,w0,w6],[w7,w89,w15,w3,w1,w0,w6],[w7,w10,w2,w15,w3,w0,w6],[w7,w2,w15,w3,w1,w88,w6],[w7,w17,w2,w15,w3,w1,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 497) (nx := stop_x_5) (decHints stop_P 806 [11738407554898175795,8008282985679117839,8008230506908514080,8227851323193141104,8302195900788208431,4825502523290685306,8464327875433440747,2691837438652142325,17446794591024501288,2261640285372756962,3423847835699450104,8454863255210777471,8636597160226806619,6582981704030943551,18060455918489797619,18379009226761020344,16389491478461165554,4823613049131971922,8554938382192098218,8337218161173688142,8032074270113319438,14641887909344430322,6572492612405553395,3960687109219171263,10338047892605063923,3614370846149119787,4519944827497208658,11597808207637886835,1287821660216144423,13234691583381795706,8319267881983622334,5113660970262524651,3640517145943060367,4008475464588911909,2138171298364750389,18252856683414549871,3850490766899521506,6285352765367842727,3220779608478922287,3648702694885159818,8008027343950707903,17525607016607391350,284333327500210022,16669887073615114187,18208123075555097776,13218006881180940073,3200800335047101996,9723341085772311340,13166677093506313079,8463802626781719734,6248586288028407147,8807817834692452147,17844765265916196775,4241252439644928569,3745039944199344351,17311684492845885807,11938684539216034422,3853523640898728165,6551511890339264309,17004095446868233818,16908477712442225523,6500166159220496976,7734568810004238367,12012990761536936613,8269719640363644759,8630017559836965802,13184204293478513274,8624032332895221036,14699107975934879539,8583392712023825843,14336468031297731903,2907621482862631765,17649958195752547725,10161807682199837491,6141799341432959803,15847013691178824567,17930342219314230763,17576265455716290518,8001534046727298033,13766119717649497999,368860371826911]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w7,w17,w2,w3,w1,w0,w6],[w7,w17,w2,w3,w1,w6],[w7,w435,w2,w3,w1,w0,w6],[w7,w2,w336,w3,w1,w0,w6],[w7,w13,w5,w11,w1,w0,w6],[w7,w12,w13,w5,w1,w0,w6],[w7,w12,w13,w1,w0,w6],[w7,w2,w13,w5,w26,w0,w6],[w7,w10,w2,w13,w5,w0,w6],[w7,w2,w13,w5,w23,w1,w0],[w7,w2,w13,w5,w1,w31,w0],[w7,w2,w13,w5,w84,w1,w0],[w7,w2,w13,w69,w5,w1,w0],[w7,w2,w13,w5,w11,w1,w0],[w7,w13,w5,w11,w1,w0],[w7,w12,w13,w5,w1,w0],[w7,w150,w2,w13,w5,w1,w0],[w7,w2,w13,w5,w26,w0],[w7,w10,w2,w13,w5,w1,w0],[w7,w10,w2,w13,w5,w0],[w7,w2,w13,w24,w5,w1,w0],[w7,w21,w2,w13,w5,w1,w0],[w7,w2,w13,w5,w8,w1,w0],[w7,w13,w3,w1,w52,w0,w6],[w7,w403,w2,w3,w1,w0,w6],[w7,w2,w3,w1,w227,w0,w6],[w7,w178,w2,w3,w1,w0,w6],[w7,w2,w16,w9,w5,w1,w0],[w285,w2,w9,w3,w1,w0,w6],[w7,w134,w2,w9,w5,w1,w0],[w7,w2,w3,w156,w1,w0,w6],[w7,w14,w2,w5,w1,w0,w6],[w7,w14,w2,w5,w1,w0],[w7,w14,w2,w3,w23,w0,w6],[w7,w48,w14,w2,w3,w0,w6],[w2,w9,w155,w3,w1,w0,w6],[w2,w24,w155,w3,w1,w0,w6],[w7,w24,w3,w56,w1,w0,w6],[w7,w103,w24,w3,w1,w0,w6],[w7,w30,w2,w3,w1,w0,w6],[w7,w21,w2,w24,w3,w1,w6],[w7,w2,w335,w3,w1,w0,w6],[w7,w9,w5,w11,w1,w0,w6],[w7,w12,w9,w5,w1,w0,w6],[w7,w21,w2,w9,w5,w1,w6],[w7,w2,w9,w5,w23,w1,w0],[w7,w48,w2,w9,w5,w1,w0],[w7,w9,w5,w11,w1,w0],[w7,w12,w9,w5,w1,w0],[w7,w2,w15,w9,w5,w1,w0],[w7,w2,w9,w5,w1,w26,w0],[w7,w57,w2,w9,w5,w1,w0],[w7,w10,w2,w9,w5,w1,w0],[w7,w21,w2,w9,w5,w1],[w7,w2,w123,w3,w1,w0,w6],[w7,w12,w3,w84,w1,w0,w6],[w7,w2,w219,w3,w1,w0,w6],[w7,w12,w69,w3,w1,w0,w6],[w7,w15,w3,w11,w1,w0,w6],[w7,w10,w3,w11,w1,w0,w6],[w7,w24,w3,w11,w1,w0,w6],[w7,w21,w3,w11,w1,w0,w6],[w7,w5,w3,w11,w23,w1,w0],[w7,w48,w5,w3,w11,w1,w0],[w7,w5,w3,w11,w1,w31,w0],[w7,w12,w15,w3,w1,w0,w6],[w7,w12,w10,w3,w1,w0,w6],[w7,w12,w24,w3,w1,w0,w6],[w7,w12,w21,w3,w1,w0,w6],[w7,w12,w5,w3,w23,w1,w0],[w7,w12,w5,w3,w1,w31,w0],[w7,w12,w3,w8,w1,w0,w6],[w7,w12,w3,w23,w1,w0],[w7,w17,w2,w5,w3,w1,w6],[w7,w2,w15,w3,w26,w0,w6],[w7,w2,w5,w3,w23,w26,w0],[w7,w57,w10,w2,w3,w0,w6],[w41,w2,w5,w3,w1,w0,w6],[w7,w10,w2,w5,w3,w23,w0],[w7,w48,w10,w2,w5,w3,w0],[w7,w41,w2,w3,w1,w0,w6],[w10,w41,w2,w3,w1,w0,w6],[w41,w2,w3,w1,w0,w6],[w175,w10,w2,w3,w1,w0,w6],[w7,w63,w2,w3,w1,w0,w6],[w7,w2,w3,w32,w1,w0,w6],[w7,w10,w2,w3,w8,w0,w6],[w7,w28,w10,w2,w3,w0,w6],[w7,w21,w2,w5,w3,w1,w31],[w21,w300,w2,w3,w1,w0,w6],[w7,w2,w35,w3,w1,w0,w6],[w7,w28,w21,w2,w3,w1,w6],[w7,w2,w3,w1,w29,w0,w6],[w7,w58,w2,w3,w1,w0,w6],[w7,w2,w5,w3,w40,w1,w0],[w7,w38,w2,w5,w3,w1,w0],[w7,w2,w3,w143,w1,w0,w6],[w7,w2,w187,w3,w1,w0,w6],[w7,w2,w80,w5,w1,w0,w6],[w7,w2,w5,w3,w1,w171,w0],[w7,w2,w5,w3,w1,w226,w0],[w7,w5,w3,w23,w1,w52,w0],[w7,w5,w3,w1,w52,w0],[w7,w66,w5,w3,w23,w1,w0],[w7,w62,w2,w5,w1,w0],[w7,w77,w2,w5,w3,w1,w0],[w7,w288,w2,w5,w3,w1,w0],[w7,w2,w109,w5,w1,w0],[w7,w2,w5,w3,w85,w1,w0],[w2,w69,w5,w3,w84,w1,w0],[w7,w5,w3,w84,w11,w1,w0],[w7,w12,w5,w3,w84,w1,w0],[w7,w2,w219,w5,w3,w1,w0],[w7,w69,w5,w3,w192,w1,w0],[w7,w5,w3,w192,w1,w0],[w7,w290,w69,w5,w3,w1,w0],[w7,w69,w5,w3,w11,w1,w0],[w7,w12,w69,w5,w3,w1,w0],[w7,w248,w2,w5,w3,w1,w0],[w7,w2,w5,w3,w144,w1,w0],[w7,w15,w5,w3,w11,w1,w0],[w7,w5,w3,w11,w1,w26,w0],[w7,w57,w5,w3,w11,w1,w0],[w7,w10,w5,w3,w11,w1,w0],[w7,w24,w5,w3,w11,w1,w0],[w7,w21,w5,w3,w11,w1,w0],[w7,w5,w167,w11,w1,w0],[w7,w5,w3,w144,w11,w1,w0],[w7,w116,w5,w3,w11,w1,w0],[w7,w5,w3,w11,w8,w1,w0],[w7,w28,w5,w3,w11,w1,w0],[w7,w12,w15,w5,w3,w1,w0],[w7,w12,w15,w3,w1,w0],[w7,w12,w10,w5,w3,w1,w0],[w7,w12,w10,w3,w1,w0],[w7,w12,w24,w5,w3,w1,w0],[w7,w12,w21,w5,w3,w1,w0],[w7,w12,w5,w3,w8,w1,w0],[w7,w2,w166,w5,w3,w1,w0],[w7,w2,w265,w5,w3,w1,w0],[w7,w15,w5,w3,w70,w1,w0],[w7,w5,w3,w70,w1,w0],[w7,w89,w15,w5,w3,w1,w0],[w7,w62,w2,w15,w5,w1,w0],[w7,w10,w2,w15,w5,w3,w0],[w7,w2,w122,w5,w3,w1,w0],[w7,w2,w15,w5,w3,w1,w88],[w7,w17,w2,w15,w5,w3,w1],[w7,w17,w2,w5,w3,w1,w0],[w7,w17,w2,w5,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 497) (nx := stop_x_5) (decHints stop_P 733 [11685333636861595195,5702344289040605775,16380170128579518242,11093829850260250096,4268042443437101287,16641151881295527850,13704431088115531639,12445924826337407923,16939478494058860407,3410490853976896383,2260313701236340054,14919966756632764255,6158485032226755312,6016550845761617899,8466707985800824309,13069234132931441971,6561275306796512637,1142602035673543203,6581363586012247474,13095543532674307419,16083466286351744437,2536931350359162705,17704531735077893555,13249835523123245687,15707631272071536544,10236108778072503733,17777601791349219551,13222180838427995923,7714230427390525951,9189585639575976588,14643594336219168697,13068107185446143475,18397731865219101558,12875896440919118677,11471636798754386611,2488033126713607166,16102632560664455309,8854322550071605952,17345422709842999275,3097546013119659533,15050860615693201962,7346192824292061361,5633124484281065419,18419487329907057355,3971600166413623066,3094165595264694111,16084710956388529327,6602544027297523569,16362126468638013967,10208831292653613856,4393114750984333427,2489684133580341111,13744067676585266723,2736630628340525692,13198404224220303583,12818220174801313276,18211636468170300924,17363450731529190244,8304280575457751285,3982577730407711991,12932832997081100195,12748136897004113724,13165375802233551523,11094400046018006694,17779853853890173675,17969277814880332634,18068687067880598132,12582910279529774605,13006922492808739598,9184836347861378742,4569735041816307196,18143760430663241585,12857511866967832271,13573601661242225587,9799479564636771838,14266479685063008235,6848037688351740383,12881083627374968510,13743521427008244654,18356306489501271550,7718340724056386455,3182993767527145695,15633260380148791503,17777869429138209971,8578974320438229277,12012994187437076714,17535079560400325611,7574480970889014797,17847594883384578527,16099155854170429725,17559806053503595665,16134178605606320413,12629768784232249233,11168522151159641016,18063737954795976879,16075026779583053652,3985]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w7,w2,w15,w5,w3,w26,w0],[w7,w2,w5,w3,w1,w528,w0],[w7,w2,w5,w3,w8,w26,w0],[w7,w2,w5,w3,w1,w162,w0],[w7,w286,w2,w5,w3,w1,w0],[w7,w261,w5,w3,w1,w0],[w7,w2,w5,w3,w1,w100,w0],[w7,w57,w10,w2,w5,w3,w0],[w7,w41,w2,w5,w3,w1,w0],[w10,w41,w2,w5,w3,w1,w0],[w41,w2,w5,w3,w1,w0],[w175,w10,w2,w5,w3,w1,w0],[w7,w63,w2,w5,w3,w1,w0],[w7,w2,w5,w3,w32,w1,w0],[w7,w10,w2,w5,w3,w8,w0],[w7,w28,w10,w2,w5,w3,w0],[w2,w24,w155,w5,w3,w1,w0],[w7,w24,w5,w3,w56,w1,w0],[w7,w5,w3,w56,w1,w0],[w7,w103,w24,w5,w3,w1,w0],[w7,w30,w2,w5,w3,w1,w0],[w7,w21,w2,w24,w5,w3,w1],[w21,w300,w2,w5,w3,w1,w0],[w7,w2,w35,w5,w3,w1,w0],[w7,w28,w21,w2,w5,w3,w1],[w7,w2,w5,w3,w1,w29,w0],[w7,w58,w2,w5,w3,w1,w0],[w7,w2,w16,w5,w8,w1,w0],[w7,w2,w5,w3,w143,w1,w0],[w7,w2,w187,w5,w3,w1,w0],[w7,w2,w80,w5,w1,w0],[w7,w210,w2,w3,w8,w1,w0],[w7,w2,w3,w1,w194,w0,w6],[w2,w3,w8,w193,w1,w0,w6],[w7,w113,w3,w8,w1,w0,w6],[w7,w38,w2,w3,w40,w1,w0],[w2,w3,w40,w193,w1,w0,w6],[w2,w3,w193,w1,w0,w6],[w7,w3,w40,w1,w145,w0,w6],[w7,w113,w3,w40,w1,w0,w6],[w7,w115,w2,w3,w1,w0,w6],[w7,w2,w124,w3,w1,w0,w6],[w7,w38,w2,w3,w23,w1,w0],[w7,w66,w3,w8,w1,w0,w6],[w7,w2,w476,w3,w1,w0,w6],[w7,w66,w3,w159,w1,w0,w6],[w7,w15,w3,w1,w52,w0,w6],[w7,w3,w40,w1,w52,w0,w6],[w7,w66,w15,w3,w1,w0,w6],[w7,w66,w3,w40,w1,w0,w6],[w7,w17,w2,w3,w23,w1,w6],[w7,w199,w2,w3,w1,w0,w6],[w7,w2,w3,w1,w86,w0,w6],[w7,w2,w264,w3,w1,w0,w6],[w7,w77,w129,w2,w3,w1,w6],[w7,w401,w2,w3,w1,w0,w6],[w7,w200,w2,w3,w1,w0,w6],[w108,w4,w2,w5,w1,w0],[w54,w4,w5,w11,w1,w0],[w54,w4,w2,w15,w5,w0],[w54,w4,w2,w24,w5,w1,w0],[w73,w54,w4,w2,w5,w1,w0],[w54,w4,w2,w5,w8,w0],[w19,w54,w2,w3,w8,w0,w6],[w54,w4,w3,w8,w111,w0,w6],[w55,w322,w2,w5,w1,w0],[w212,w97,w2,w3,w1,w0,w6],[w55,w212,w2,w5,w1,w0],[w55,w4,w97,w2,w5,w1,w0],[w4,w97,w121,w3,w1,w0,w6],[w4,w97,w2,w5,w1,w0],[w4,w97,w2,w3,w8,w0,w6],[w55,w2,w5,w1,w0,w22],[w55,w4,w5,w1,w47,w0],[w55,w4,w5,w11,w1,w0],[w55,w4,w2,w15,w5,w1,w0],[w55,w4,w2,w24,w5,w1,w0],[w55,w4,w2,w24,w5,w1],[w73,w55,w4,w2,w5,w1],[w55,w4,w2,w5,w8,w1,w0],[w46,w4,w20,w5,w1,w0],[w46,w4,w20,w1,w0],[w4,w20,w24,w5,w1,w47,w0],[w4,w20,w5,w8,w47,w0],[w108,w4,w3,w8,w47,w0,w6],[w133,w4,w20,w3,w8,w0,w6],[w4,w20,w5,w11,w8,w1,w0],[w17,w4,w20,w2,w5,w1,w0],[w34,w20,w2,w5,w1,w0],[w4,w20,w2,w5,w32,w1,w0],[w10,w4,w20,w2,w5,w8,w0],[w53,w20,w2,w5,w1,w0],[w30,w4,w20,w2,w5,w1,w0],[w442,w4,w2,w5,w1,w0],[w4,w20,w2,w5,w81,w1,w0],[w4,w20,w2,w5,w27,w1,w0],[w4,w20,w2,w5,w27,w0],[w37,w20,w2,w5,w1,w0],[w4,w20,w2,w35,w5,w1,w0],[w19,w20,w2,w5,w8,w1,w0],[w19,w20,w2,w5,w1,w0],[w108,w4,w2,w5,w8,w1,w0],[w4,w20,w5,w8,w1,w111,w0],[w4,w327,w2,w5,w1,w0],[w19,w2,w3,w1,w230,w0,w6],[w19,w108,w2,w3,w1,w0,w6],[w4,w2,w220,w5,w1,w0],[w4,w2,w141,w9,w1,w0],[w4,w2,w220,w141,w1,w0],[w296,w4,w2,w5,w1,w0],[w46,w4,w2,w9,w5,w1,w0],[w46,w4,w2,w9,w1,w0],[w4,w2,w5,w3,w189,w1,w0],[w46,w4,w2,w24,w3,w1,w0],[w46,w4,w2,w5,w3,w8,w0],[w46,w319,w2,w3,w1,w0],[w46,w4,w2,w3,w189,w1,w0],[w46,w4,w2,w3,w8,w0],[w297,w4,w2,w5,w3,w1,w0],[w4,w2,w16,w5,w8,w47,w0],[w133,w4,w2,w5,w3,w8,w0],[w439,w4,w3,w8,w0,w6],[w133,w4,w131,w3,w8,w0,w6],[w303,w4,w2,w3,w8,w0,w6],[w133,w4,w2,w16,w3,w0,w6],[w133,w44,w4,w2,w3,w0,w6],[w311,w4,w2,w5,w1,w0],[w67,w4,w2,w16,w5,w8,w0],[w4,w2,w341,w5,w1,w0],[w252,w4,w2,w13,w5,w1,w0],[w294,w4,w2,w5,w1,w0],[w433,w4,w2,w5,w3,w1,w0],[w252,w4,w2,w15,w3,w1,w0],[w4,w2,w477,w5,w3,w1,w0],[w165,w2,w13,w5,w1,w0],[w165,w2,w15,w5,w3,w1,w0],[w105,w2,w5,w1,w0,w22],[w4,w215,w2,w5,w1,w0],[w211,w4,w2,w5,w1,w0],[w14,w4,w105,w2,w1,w0,w6],[w4,w105,w2,w5,w8,w1,w0],[w4,w71,w2,w16,w3,w0,w6],[w4,w71,w2,w13,w5,w0],[w4,w71,w2,w9,w5,w1,w0],[w4,w71,w2,w15,w5,w3,w0],[w4,w71,w2,w5,w3,w8,w0],[w107,w4,w71,w3,w8,w0,w6],[w44,w4,w71,w2,w3,w0,w6],[w50,w4,w2,w16,w5,w1,w0],[w4,w2,w13,w5,w157,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 497) (nx := stop_x_5) (decHints stop_P 1134 [17678658063837552587,11957324586048247267,17358398048159037269,16106544220393173828,16080698350927016353,5340689505133130657,18411242445056877023,13398999762252980187,11598917345907810783,3419253534215239091,1292638152037839741,16401258416618322675,12748137900979920368,13167064437345450659,4368337492407655670,16118660914139048750,14973055955893091489,8135025896910726965,1097962105102841179,8304280781616175963,2174306078382448055,16091628361903946995,14487512443647688160,9997798701823554083,15213811494609435891,13978576070483425160,801073521652266255,3508831716133167327,15624068055921619423,1036074618943118840,16169644523305222368,1010496266606657635,11473765635318484655,3106904497843994883,6917817353593249996,11236727752996286470,17492760897795572192,76575276878460278,6248688349282693664,7452158601129102949,7739350056832478222,7452181379081974647,7384528942551590759,12816972338101427696,16184562606279962632,14066254216438020848,12882185456270422722,14318829649636274886,7727616099771016882,12683943812230676587,7710333115023363590,459577606800474219,1182598678153278222,1157534923864674406,16212977376237442574,14965180915538335329,16167929631656298162,7268945451063127634,995126978218422752,3316815230425494245,17430441290153027254,1067084495297840385,15789041671372973342,18226075068223346357,16135536396672086240,2720120437828617409,7975699209937797599,2158525358851604959,7739932068530595371,7737301080487579878,1016150299029977535,6945670003053277663,7401296593656417798,6964078013655915534,13169052436168121841,2157472002849617587,12001000052405743996,11249541853708772981,11249425300066428422,12057730957309227487,6681771107882316629,3214477162492653573,923062193460596486,440793318323304112,13047381247899233038,1636232860183564294,30206959724400864,7349974652021641473,5790321803274179040,12712343322068279555,16171051901166245478,3534766401461814960,7733739379991971493,13129454054500195568,6895538067738352230,6248018078200130334,13970098905275964922,13970002237115624282,1067072009045109594,482091997007473422,17351276382352507182,5484809566801607709,2355631142525059551,13969973289523753440,16155256727967752028,16207362087983691441,1288044955579560880,7353821864583564725,25615349694795265,8124748084598431745,14693962346328192819,2178452746401428309,4268122844669091179,16144859310839511975,100783460702019600,15725269040899235086,13182549302182961153,197877733368324108,13763877094237663235,14537667910716576306,101060608]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w14,w50,w4,w2,w5,w1,w0],[w4,w2,w9,w5,w157,w1,w0],[w50,w4,w2,w9,w5,w8,w1],[w2,w5,w3,w157,w1,w0,w22],[w4,w2,w15,w3,w157,w1,w0],[w4,w2,w24,w3,w157,w1,w0],[w4,w2,w5,w3,w498,w1,w0],[w4,w2,w5,w3,w500,w1,w0],[w14,w79,w4,w2,w5,w1,w0],[w164,w2,w13,w5,w1,w0],[w164,w2,w16,w5,w1,w0],[w4,w2,w16,w5,w370,w1,w0],[w44,w14,w4,w2,w1,w0,w6],[w4,w59,w16,w3,w1,w0,w6],[w14,w4,w2,w16,w5,w1,w0],[w14,w4,w2,w16,w5,w0],[w17,w4,w2,w3,w1,w0,w6],[w2,w16,w5,w366,w1,w0],[w2,w16,w5,w1,w0,w22],[w4,w2,w16,w5,w11,w1,w0],[w4,w16,w5,w11,w1,w0],[w12,w4,w16,w5,w1,w0],[w4,w2,w16,w5,w26,w0],[w10,w4,w2,w16,w5,w1,w0],[w10,w4,w2,w16,w5,w0],[w21,w4,w2,w16,w5,w1,w0],[w4,w331,w13,w5,w1,w0],[w174,w4,w2,w266,w3,w1,w0],[w49,w4,w5,w11,w1,w0,w6],[w10,w49,w4,w2,w5,w0,w6],[w49,w4,w2,w5,w1,w31,w0],[w174,w49,w4,w2,w5,w1,w0],[w49,w4,w5,w11,w1,w0],[w10,w49,w4,w2,w5,w0],[w49,w4,w2,w24,w5,w1,w0],[w21,w49,w4,w2,w5,w1,w0],[w49,w4,w2,w484,w1,w0,w6],[w4,w13,w5,w70,w1,w0],[w17,w4,w2,w13,w5,w1,w0],[w17,w4,w3,w70,w1,w0,w6],[w89,w4,w3,w1,w0,w88,w6],[w89,w17,w4,w3,w1,w0,w6],[w34,w2,w15,w3,w1,w0,w6],[w10,w17,w4,w2,w3,w0,w6],[w120,w2,w15,w3,w1,w0,w6],[w17,w321,w2,w3,w1,w0,w6],[w17,w120,w2,w3,w1,w0,w6],[w4,w2,w35,w3,w1,w0,w6],[w17,w104,w4,w2,w3,w1,w6],[w17,w2,w3,w1,w0,w22,w6],[w7,w17,w4,w2,w3,w1,w6],[w17,w4,w2,w5,w3,w1,w0],[w65,w17,w4,w2,w3,w1,w0],[w17,w4,w2,w3,w8,w1,w6],[w43,w17,w4,w2,w3,w1,w6],[w19,w2,w15,w3,w1,w0,w6],[w12,w10,w4,w13,w0,w6],[w12,w4,w13,w1,w0,w42,w6],[w12,w21,w4,w13,w1,w0,w6],[w34,w2,w13,w5,w1,w0,w6],[w37,w2,w13,w5,w1,w0,w6],[w19,w2,w13,w5,w1,w0,w6],[w4,w2,w13,w1,w29,w0,w6],[w4,w2,w13,w168,w1,w0,w6],[w4,w13,w5,w1,w52,w0],[w72,w2,w13,w5,w1,w0],[w128,w4,w2,w13,w5,w1,w0],[w4,w2,w154,w5,w1,w0],[w4,w2,w13,w5,w51,w1,w0],[w4,w2,w13,w5,w170,w1,w0],[w4,w342,w5,w11,w1,w0],[w244,w4,w5,w11,w1,w0],[w4,w13,w5,w11,w26,w0],[w10,w4,w13,w5,w11,w1,w0],[w10,w4,w13,w5,w11,w0],[w4,w13,w5,w11,w1,w0,w42],[w21,w4,w13,w5,w11,w1,w0],[w4,w13,w5,w170,w11,w1,w0],[w277,w4,w13,w5,w11,w1,w0],[w4,w13,w5,w11,w8,w1,w0],[w43,w4,w13,w5,w11,w1,w0],[w12,w10,w4,w13,w5,w0],[w12,w10,w4,w13,w0],[w12,w4,w13,w5,w1,w0,w42],[w12,w21,w4,w13,w5,w1,w0],[w4,w2,w166,w13,w5,w0],[w4,w2,w262,w13,w5,w1,w0],[w10,w34,w2,w13,w5,w1,w0],[w34,w2,w13,w5,w1,w0],[w63,w4,w2,w13,w5,w1,w0],[w4,w2,w13,w5,w32,w1,w0],[w10,w4,w2,w13,w5,w8,w0],[w43,w10,w4,w2,w13,w5,w0],[w10,w34,w2,w13,w5,w0],[w10,w4,w2,w13,w5,w0,w146],[w10,w4,w2,w13,w5,w32,w0],[w53,w2,w13,w5,w1,w0],[w4,w13,w5,w56,w1,w0],[w30,w4,w2,w13,w5,w1,w0],[w30,w4,w2,w13,w5,w0],[w4,w2,w13,w5,w81,w1,w0],[w4,w260,w13,w5,w1,w0],[w4,w2,w13,w5,w27,w1,w0],[w4,w2,w13,w5,w27,w0],[w21,w37,w2,w13,w5,w1,w0],[w37,w2,w13,w5,w1,w0],[w4,w2,w13,w35,w5,w1,w0],[w19,w2,w13,w5,w8,w1,w0],[w19,w2,w13,w5,w1,w0],[w4,w2,w13,w5,w1,w29,w0],[w4,w121,w13,w5,w1,w0],[w4,w2,w13,w5,w168,w1,w0],[w19,w44,w2,w13,w1,w0,w6],[w234,w2,w3,w1,w227,w0,w6],[w234,w178,w2,w3,w1,w0,w6],[w25,w2,w16,w5,w1,w0],[w25,w14,w2,w5,w1,w0,w6],[w25,w14,w2,w5,w1,w0],[w25,w30,w2,w3,w1,w0,w6],[w25,w9,w5,w11,w1,w0],[w25,w12,w9,w5,w1,w0],[w25,w2,w9,w5,w1,w26,w0],[w25,w10,w2,w9,w5,w1,w0],[w25,w21,w2,w9,w5,w1],[w4,w2,w16,w5,w224,w1,w0],[w4,w2,w9,w5,w368,w1,w0],[w4,w2,w333,w9,w5,w1,w0],[w14,w209,w4,w2,w5,w1,w0],[w431,w4,w2,w3,w0,w6],[w4,w9,w5,w11,w1,w39,w0],[w418,w4,w2,w9,w5,w1,w0],[w21,w4,w2,w9,w5,w1,w39],[w134,w14,w4,w2,w5,w0],[w4,w59,w9,w5,w1,w0],[w14,w4,w3,w56,w1,w0,w6],[w14,w4,w2,w24,w5,w1,w0],[w4,w2,w9,w5,w1,w231,w0],[w14,w4,w9,w5,w11,w1,w0],[w12,w14,w4,w9,w5,w1,w0],[w14,w21,w4,w2,w9,w5,w1],[w14,w4,w325,w2,w1,w0,w6],[w14,w4,w2,w59,w5,w1,w0],[w4,w59,w3,w156,w1,w0,w6],[w14,w4,w325,w59,w1,w0,w6],[w14,w4,w59,w5,w1,w0,w6],[w14,w4,w59,w5,w1,w0],[w14,w4,w59,w3,w23,w0,w6],[w48,w14,w4,w59,w3,w0,w6],[w4,w130,w3,w156,w1,w0,w6],[w14,w4,w130,w5,w1,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 497) (nx := stop_x_5) (decHints stop_P 1006 [5863792730137383136,1154617180167039744,16235886864730534144,16279137941640532306,15122954232943416754,411428847205817840,15213161608667405840,13047299005193727000,6031222959592620989,5828701612284394254,1284052654594841406,15122821578851873713,1360105908276879122,17299135469942946574,15122807181364498919,17559640920525115396,26805066989133085,12690498336904966401,72075259269561139,968233589526431248,1004599614333976672,5766808603814948862,16070707491331690975,15123047223313434577,4556997481197334537,1009105404962028991,4256287584420969985,8789849854252676856,2941902918016891334,1392330652376958605,15122808306903658736,7367340135957037596,3314955407208985568,15127834269021443681,1009688347609527603,72075254960381755,2139591551585711390,410109114096237358,1431499659051487504,16075054474497833729,16145411261479128785,436297892672380400,1314834904215592432,2158263672598696160,2878840164164960542,99326019780043008,16275792454594982838,5628919061029974035,16275727654943055675,2162246661224271894,5899499004183316065,6921997861135654401,2160005845954453307,16275846196199809198,17158138152215322124,16206185921249272287,4278438277020344337,5772969314298692735,13901967577474473811,5995870904433893209,13042947157641223605,72149675215098125,6225470370359566614,10589073089748661790,17713184368511283686,17301670743833414941,6692876052147285789,12762551924211203863,15122830334944696307,16269803078441373705,54565716982832624,12690498413294652944,1581290262846354357,15795056337858789422,2158035521985344987,3490794185306895,13075460107492087137,6752394745116483420,13668530520464505845,3458983255952064717,6989599874706627328,12889708795287641888,4268097091864171797,13254620882054903221,1869521126111539477,12745586321913132465,13218371769279307542,11465586177023097619,3726079849582686577,1347336814265759153,411429417866432817,13897827367368589328,76004498795271007,2187343535732185947,15122919044760909232,13780282265946817968,16069130165352182740,63437884570333680,2161430815007700657,17294630778631557519,1165852432991887133,17510803630472957446,945181660475834413,17726976618744833456,16097472245032513581,13094500549434143490,17040554193329]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w14,w4,w130,w5,w1,w0],[w14,w4,w130,w3,w23,w0,w6],[w14,w4,w2,w5,w156,w1,w0],[w14,w4,w5,w11,w1,w0,w6],[w12,w14,w4,w5,w1,w0,w6],[w14,w4,w2,w5,w8,w0,w6],[w28,w14,w4,w2,w5,w0,w6],[w14,w4,w2,w5,w23,w1,w0],[w14,w4,w2,w5,w23,w0],[w48,w14,w4,w2,w5,w0],[w14,w4,w2,w5,w1,w31,w0],[w14,w4,w2,w5,w1,w231,w0],[w14,w4,w2,w126,w5,w1,w0],[w14,w4,w2,w5,w11,w1,w0],[w14,w4,w5,w11,w1,w0],[w12,w14,w4,w5,w1,w0],[w14,w150,w4,w2,w5,w1,w0],[w14,w4,w2,w15,w5,w1,w0],[w14,w4,w2,w15,w5,w0],[w57,w14,w4,w2,w5,w0],[w10,w14,w4,w2,w5,w1,w0],[w14,w21,w4,w2,w5,w1,w0],[w14,w4,w2,w5,w8,w1,w0],[w14,w4,w2,w5,w8,w0],[w28,w14,w4,w2,w5,w0],[w14,w2,w3,w8,w22,w6],[w44,w14,w4,w2,w8,w0,w6],[w14,w4,w3,w1,w52,w0,w6],[w77,w14,w4,w2,w3,w0,w6],[w14,w4,w2,w3,w85,w0,w6],[w4,w9,w5,w56,w1,w0],[w30,w2,w3,w169,w1,w0,w6],[w30,w4,w2,w9,w5,w1,w0],[w53,w103,w3,w1,w0,w6],[w53,w2,w3,w1,w172,w0,w6],[w53,w30,w2,w3,w1,w0,w6],[w30,w4,w3,w56,w1,w0,w6],[w103,w30,w4,w3,w1,w0,w6],[w30,w2,w3,w502,w1,w0,w6],[w4,w2,w3,w32,w1,w0,w6],[w30,w2,w3,w1,w0,w22,w6],[w30,w4,w2,w5,w3,w1,w0],[w30,w4,w2,w3,w8,w0,w6],[w28,w30,w4,w2,w3,w0,w6],[w2,w24,w3,w8,w1,w22,w6],[w117,w2,w3,w8,w1,w22,w6],[w12,w10,w4,w9,w1,w0,w6],[w249,w4,w2,w5,w1,w0,w6],[w4,w2,w9,w1,w29,w0,w6],[w4,w2,w9,w143,w1,w0,w6],[w4,w9,w5,w1,w52,w0],[w77,w4,w2,w9,w5,w1,w0],[w4,w2,w5,w361,w1,w0],[w4,w2,w123,w5,w1,w0],[w4,w2,w9,w5,w85,w1,w0],[w240,w4,w2,w5,w1,w0],[w4,w2,w9,w5,w144,w1,w0],[w4,w351,w5,w11,w1,w0],[w240,w4,w9,w5,w11,w1,w0],[w240,w4,w5,w11,w1,w0],[w4,w9,w5,w11,w1,w26,w0],[w10,w4,w9,w5,w11,w1,w0],[w4,w9,w5,w11,w1,w42],[w21,w4,w9,w5,w11,w1,w0],[w21,w4,w9,w5,w11,w1],[w4,w9,w5,w144,w11,w1,w0],[w116,w4,w9,w5,w11,w1,w0],[w4,w9,w5,w11,w8,w1,w0],[w28,w4,w9,w5,w11,w1,w0],[w12,w4,w15,w9,w1,w0],[w12,w10,w4,w9,w5,w1,w0],[w12,w10,w4,w9,w1,w0],[w12,w4,w9,w5,w1,w42],[w12,w21,w4,w9,w5,w1,w0],[w12,w21,w4,w9,w5,w1],[w12,w4,w9,w5,w8,w1,w0],[w4,w2,w166,w9,w5,w1,w0],[w4,w2,w262,w9,w5,w1],[w21,w4,w2,w9,w355,w1],[w4,w9,w5,w70,w1,w0],[w17,w4,w2,w9,w5,w1,w0],[w17,w4,w2,w9,w5,w1],[w249,w4,w2,w5,w1,w0],[w4,w2,w9,w5,w8,w26,w0],[w4,w2,w9,w5,w1,w162,w0],[w4,w261,w9,w5,w1,w0],[w4,w2,w9,w5,w1,w100,w0],[w4,w2,w9,w5,w1,w100],[w10,w34,w2,w9,w5,w1,w0],[w63,w4,w2,w9,w5,w1,w0],[w4,w2,w9,w5,w32,w1,w0],[w10,w4,w2,w9,w5,w8,w0],[w28,w10,w4,w2,w9,w5,w0],[w4,w2,w35,w9,w5,w1,w0],[w21,w4,w2,w9,w5,w8,w1],[w28,w21,w4,w2,w9,w5,w1],[w21,w37,w2,w9,w5,w1],[w21,w4,w2,w9,w5,w1,w195],[w21,w4,w2,w35,w9,w5,w1],[w4,w2,w9,w5,w1,w29,w0],[w4,w2,w9,w5,w143,w1,w0],[w17,w4,w3,w11,w1,w0,w6],[w4,w3,w32,w11,w1,w0,w6],[w10,w3,w11,w1,w0,w22,w6],[w10,w4,w3,w11,w8,w0,w6],[w241,w4,w3,w1,w0,w6],[w30,w4,w3,w11,w1,w0,w6],[w4,w35,w3,w11,w1,w0,w6],[w21,w3,w11,w1,w0,w22,w6],[w4,w5,w3,w223,w1,w0,w6],[w4,w109,w5,w11,w1,w0],[w4,w5,w3,w11,w85,w1,w0],[w72,w5,w3,w11,w1,w0],[w93,w4,w5,w11,w1,w0],[w128,w4,w5,w3,w11,w1,w0],[w4,w132,w5,w11,w1,w0],[w4,w5,w3,w11,w51,w1,w0],[w38,w4,w3,w11,w8,w1,w0],[w38,w4,w3,w11,w1,w0],[w12,w17,w4,w3,w1,w0,w6],[w12,w34,w3,w1,w0,w6],[w12,w4,w3,w32,w1,w0,w6],[w12,w10,w3,w1,w0,w22,w6],[w12,w10,w451,w4,w3,w1,w0],[w12,w10,w4,w3,w8,w0,w6],[w12,w10,w4,w3,w23,w0],[w12,w10,w4,w3,w1,w31,w0],[w106,w12,w10,w4,w3,w1,w0],[w53,w12,w3,w1,w0,w6],[w12,w30,w4,w3,w1,w0,w6],[w12,w4,w3,w81,w1,w0,w6],[w12,w4,w3,w23,w1,w0,w42],[w12,w4,w3,w27,w1,w0,w6],[w12,w4,w3,w27,w0,w6],[w12,w37,w3,w1,w0,w6],[w12,w4,w35,w3,w1,w0,w6],[w12,w21,w3,w1,w0,w22,w6],[w12,w21,w4,w3,w23,w1,w0],[w19,w12,w5,w3,w1,w0,w6],[w242,w4,w5,w3,w1,w0,w6],[w4,w5,w3,w1,w272,w0],[w72,w12,w5,w3,w1,w0],[w93,w12,w4,w5,w1,w0],[w128,w12,w4,w5,w3,w1,w0],[w12,w4,w132,w5,w1,w0],[w12,w4,w5,w3,w51,w1,w0],[w19,w12,w3,w8,w1,w0,w6],[w19,w12,w3,w1,w0,w6],[w242,w4,w3,w1,w0,w6],[w17,w4,w2,w3,w26,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 497) (nx := stop_x_5) (decHints stop_P 1112 [12695071981606809179,17347916297969786971,3314507604804292653,7350181218944553872,16082371938570072081,14776864475476590610,16073397774845677873,16078182653788684562,5988381456480666626,17316391082039574875,17705532696413679917,1359905668316807469,17803537906230550277,16109707885572739117,734000075293923858,6628474978787258640,16086295068785185503,1309967911873417152,486107431578899295,17633335250139499339,206889755216642056,1359824518093221367,17366162820294184467,17321457629410632237,16069140359298380333,5899523168190461986,14267427814592569375,11686270536262202729,13021513665220399584,16094551918736244997,16145804842321165090,13020006969145951664,1012002661574073172,17358295791841911387,1012735218947132941,16128003753410162917,1234318303454687250,1591106672546376507,1004920716024352272,1018022572765282669,85592652769644767,1015196339078636255,1224997792138662623,1215995766811521333,1225260869790801409,1359805970332385536,14319331005520642,7375589699080271280,7726788694764794128,7716373921734766849,7723407219850439441,230492208144388193,7740392997551257273,99478569053188374,102240705977606369,2167921808600112955,3312136800311840278,7146639425172009153,16099027062571021023,4258209382580361010,1153218437487466859,72076289519383473,1217695605862834911,7652424540080169057,3313226418970554390,3310674487864295363,18103170200161378515,7354631175341554433,18425270672119698944,12813635902588904237,3918430751051954964,1015196342587351345,3823837631629291883,13779715434383096577,6557545771949756423,16094546616610349280,6174523442608538674,76578814658936915,586276813978013982,1009087861349110032,2607005028835348705,16069183619485807327,4912848142497698626,6065768478875136735,12947946934996369515,7145912325193273698,17514045070408474419,3665776362515751981,11494225705761659656,1005351379860685759,2284364617271544732,4254776004247941217,4256429485925141295,1880831287317566394,17420751361441088223,4403360310067569709,3310544921965080801,1207426156097241524,17356680496582766064,11694464012556963347,2280703475486628592,13173591583807175533,12872679898459710063,11885566465319170995,3315013389769449393,16169597986732924929,4818618572277350672,23326139707744030,4544591801256858335,2679061296544615958,13745271192176075265,17436596332509183923,8048473554493191469,5971507495751852574,15050780425494465636,7397167141933527985,75999596420247883,4251680623033507630,3310393988408097787,3310460253843485156,16085472294594523477,12948131637444418784,3310428280122159119,18103081841089118309,11396168499833679344,1013224021024451307,1887]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w65,w17,w4,w2,w5,w1,w0],[w206,w4,w2,w3,w0,w6],[w305,w4,w2,w3,w1,w0,w6],[w37,w2,w15,w3,w1,w0,w6],[w4,w2,w3,w1,w379,w0,w6],[w53,w2,w3,w1,w26,w0,w6],[w295,w4,w2,w3,w1,w0,w6],[w4,w2,w3,w27,w26,w0,w6],[w4,w2,w3,w1,w384,w0,w6],[w72,w2,w5,w3,w1,w26,w0],[w93,w4,w2,w5,w1,w26,w0],[w4,w2,w132,w5,w1,w26,w0],[w4,w2,w5,w3,w51,w26,w0],[w4,w2,w5,w3,w1,w526,w0],[w10,w4,w2,w3,w100,w0,w6],[w57,w37,w2,w3,w1,w0,w6],[w34,w2,w5,w3,w23,w1,w0],[w65,w4,w2,w5,w32,w1,w0],[w53,w10,w2,w3,w1,w0,w6],[w10,w4,w2,w3,w27,w0,w6],[w62,w10,w4,w2,w5,w0],[w77,w10,w4,w2,w5,w3,w0],[w10,w4,w2,w109,w5,w0],[w10,w4,w2,w5,w3,w85,w0],[w72,w10,w2,w5,w3,w1,w0],[w93,w10,w4,w2,w5,w1,w0],[w424,w4,w2,w5,w3,w1,w0],[w10,w4,w2,w132,w5,w1,w0],[w10,w4,w2,w5,w3,w51,w0],[w34,w2,w3,w32,w1,w0,w6],[w10,w2,w3,w1,w0,w87,w6],[w10,w34,w2,w3,w8,w0,w6],[w28,w10,w34,w2,w3,w0,w6],[w63,w2,w3,w1,w0,w22,w6],[w10,w4,w2,w3,w8,w146,w6],[w214,w2,w3,w32,w1,w0,w6],[w148,w10,w2,w3,w1,w0,w6],[w10,w4,w2,w3,w32,w8,w6],[w2,w3,w32,w503,w1,w0,w6],[w148,w2,w3,w32,w1,w0,w6],[w2,w3,w32,w1,w0,w22,w6],[w4,w2,w3,w32,w8,w1,w6],[w43,w4,w2,w3,w32,w1,w6],[w19,w10,w2,w3,w1,w0,w6],[w38,w10,w4,w2,w3,w1,w0],[w19,w10,w2,w3,w8,w0,w6],[w38,w10,w4,w2,w3,w8,w0],[w10,w4,w2,w142,w1,w0,w6],[w10,w4,w2,w3,w1,w0,w173],[w10,w306,w4,w2,w3,w0,w6],[w302,w4,w2,w3,w1,w6],[w62,w4,w2,w5,w1,w0,w42],[w4,w2,w109,w5,w1,w0,w42],[w4,w2,w5,w3,w513,w1,w0],[w33,w4,w2,w5,w27,w0,w6],[w12,w4,w2,w3,w27,w0,w6],[w94,w4,w2,w5,w27,w0,w6],[w37,w2,w5,w3,w23,w1,w0],[w48,w37,w2,w5,w3,w1,w0],[w65,w4,w2,w35,w5,w1,w0],[w62,w21,w4,w2,w5,w1,w0],[w432,w4,w2,w5,w3,w1,w0],[w21,w4,w2,w109,w5,w1,w0],[w93,w21,w4,w2,w5,w1],[w21,w4,w2,w132,w5,w1],[w37,w2,w3,w1,w195,w0,w6],[w37,w2,w35,w3,w1,w0,w6],[w320,w2,w35,w3,w1,w0,w6],[w2,w35,w3,w1,w0,w22,w6],[w4,w35,w3,w371,w1,w0,w6],[w291,w4,w35,w3,w1,w0,w6],[w4,w2,w35,w3,w8,w0,w6],[w28,w4,w2,w35,w3,w0,w6],[w21,w2,w3,w8,w1,w22,w6],[w38,w21,w4,w2,w3,w1,w0],[w21,w4,w2,w80,w1,w0,w6],[w21,w4,w2,w3,w1,w171,w0],[w19,w2,w122,w3,w1,w0,w6],[w19,w2,w3,w1,w29,w0,w6],[w19,w58,w2,w3,w1,w0,w6],[w19,w63,w2,w3,w1,w0,w6],[w19,w2,w16,w5,w1,w0,w6],[w19,w2,w5,w3,w40,w1,w0],[w19,w38,w2,w5,w3,w1,w0],[w19,w2,w5,w3,w23,w1,w0],[w2,w122,w3,w8,w1,w22,w6],[w2,w3,w1,w228,w29,w0,w6],[w2,w3,w8,w1,w29,w22,w6],[w4,w2,w16,w1,w29,w0,w6],[w4,w2,w3,w40,w1,w29,w0],[w2,w3,w1,w29,w0,w22,w6],[w4,w2,w3,w23,w1,w29,w0],[w4,w2,w3,w1,w29,w31,w0],[w58,w2,w3,w8,w1,w22,w6],[w63,w2,w3,w1,w228,w0,w6],[w63,w2,w3,w8,w1,w22,w6],[w38,w63,w4,w2,w3,w1,w0],[w4,w5,w3,w8,w1,w145,w0],[w115,w4,w2,w5,w8,w1,w0],[w115,w4,w2,w5,w1,w0],[w4,w2,w124,w5,w8,w1,w0],[w4,w2,w124,w5,w1,w0],[w4,w5,w3,w8,w1,w52,w0],[w4,w2,w3,w168,w23,w1,w0],[w33,w4,w2,w126,w1,w0,w6],[w33,w4,w2,w5,w1,w0,w173],[w4,w2,w3,w143,w1,w31,w0],[w5,w3,w1,w52,w0,w22],[w4,w2,w5,w1,w86,w0],[w62,w104,w4,w2,w5,w1,w0],[w62,w2,w5,w1,w0,w22],[w7,w62,w4,w2,w5,w1,w0],[w77,w2,w5,w3,w1,w0,w22],[w77,w129,w4,w2,w5,w1,w0],[w176,w2,w5,w3,w85,w1,w0],[w4,w2,w123,w5,w85,w1,w0],[w4,w2,w5,w64,w1,w0],[w128,w33,w4,w2,w5,w1,w0],[w205,w4,w2,w5,w1,w0],[w4,w2,w154,w5,w51,w1,w0],[w245,w4,w2,w5,w51,w1,w0],[w33,w4,w2,w5,w51,w1,w0],[w33,w4,w2,w5,w51,w0],[w4,w2,w5,w3,w367,w1,w0],[w58,w4,w2,w3,w11,w1,w0],[w201,w4,w2,w5,w3,w1,w0],[w17,w4,w5,w3,w11,w1,w0],[w73,w4,w3,w11,w1,w26,w0],[w4,w5,w3,w11,w8,w26,w0],[w4,w5,w3,w11,w1,w162,w0],[w4,w5,w3,w158,w1,w0],[w4,w5,w3,w11,w1,w100,w0],[w57,w4,w3,w11,w1,w0,w42],[w34,w5,w3,w11,w1,w0],[w4,w5,w3,w32,w11,w1,w0],[w10,w4,w5,w3,w11,w8,w0],[w28,w10,w4,w5,w3,w11,w0],[w53,w5,w3,w11,w1,w0],[w241,w4,w5,w3,w11,w1,w0],[w241,w4,w5,w3,w1,w0],[w30,w4,w5,w3,w11,w1,w0],[w4,w5,w3,w11,w81,w1,w0],[w4,w5,w3,w510,w1,w0],[w4,w5,w3,w11,w271,w0],[w4,w5,w3,w11,w27,w1,w0],[w4,w5,w3,w11,w27,w0],[w37,w5,w3,w11,w1,w0],[w4,w35,w5,w3,w11,w1,w0],[w246,w4,w5,w11,w1,w0],[w298,w4,w5,w11,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 497) (nx := stop_x_5) (decHints stop_P 685 [2158725000529633025,16227051103794364471,14245198714106672560,7863175432038079248,4266322502571914652,28892064361167635,17654221912325639995,16094478837814985093,16083404658873212482,1176247644657295170,5971549979437634995,13054900538600251196,16094692086680727029,3524646311522426450,2317681602799525723,1370208289355420475,3310996945418326030,3314298252619365173,3311941653260518981,16091379515256672294,3701979109561209186,2893171750541353185,50492732368293362,4300108568030212619,9600779262039879739,17720443110289652530,11696118037283685933,1007628598392959723,3229326385119974333,4522001474718457683,17519577669764436191,15203359994353481170,6995811660160229356,16178669239029152561,4259864078313001745,9167922111458927327,4256183513952358411,4299306728556683738,4281580866724653838,12258300566987029355,18186344218823910111,5971574095547782941,2176016785165463562,1032366331118411579,13050696006662087995,6189949143727152627,16070503930406003423,18033221247564710418,517334472340821293,3310148418509680112,338084643290144661,17705251028718345051,6561097827804492845,3340352629295616331,16072884351537990475,17294105373190257730,4277326675878950701,2094533564352360474,17560573991542471441,78094870674014613,3310428385334460686,17753703094152749399,4281633580342713885,12745475510874059018,8277363339338136326,1085380769029843735,142738664716219324,4902977550352737,1635851962015985889,3310607177686716640,4281581322523181383,7715025899400257899,16605821201273007601,16574953511912873459,15668831661706321408,17320950891977121265,8277446798470850349,8277441388970684699,1644]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w116,w4,w5,w167,w1,w0],[w4,w5,w167,w11,w8,w1,w0],[w4,w5,w3,w367,w11,w1,w0],[w4,w343,w5,w11,w1,w0],[w4,w5,w3,w11,w1,w378,w0],[w116,w4,w5,w3,w170,w1,w0],[w202,w5,w3,w11,w1,w0],[w4,w482,w5,w11,w1,w0],[w4,w5,w3,w11,w515,w0],[w4,w5,w3,w11,w127,w1,w0],[w4,w5,w3,w11,w127,w0],[w19,w5,w3,w11,w8,w1,w0],[w19,w5,w3,w11,w1,w0],[w4,w3,w11,w8,w1,w29,w0],[w4,w3,w11,w1,w29,w0],[w58,w4,w3,w11,w8,w1,w0],[w58,w4,w3,w11,w1,w0],[w4,w16,w5,w11,w8,w1,w0],[w201,w4,w5,w3,w11,w1,w0],[w4,w188,w5,w11,w1,w0],[w4,w142,w5,w11,w1,w0],[w4,w5,w3,w223,w1,w0],[w184,w5,w3,w11,w1,w0],[w4,w80,w5,w11,w1,w0],[w12,w17,w4,w5,w3,w1,w0],[w12,w10,w4,w15,w3,w0],[w12,w4,w15,w3,w1,w0,w42],[w12,w21,w4,w15,w3,w1,w0],[w4,w15,w3,w158,w1,w0],[w12,w104,w4,w15,w3,w1,w0],[w12,w15,w3,w1,w0,w22],[w7,w12,w4,w15,w3,w1,w0],[w12,w4,w15,w3,w1,w0,w88],[w12,w17,w4,w15,w3,w1,w0],[w12,w34,w5,w3,w1,w0],[w12,w4,w5,w3,w32,w1,w0],[w12,w10,w4,w24,w3,w1,w0],[w73,w12,w10,w4,w3,w1,w0],[w12,w10,w4,w5,w3,w8,w0],[w12,w10,w34,w3,w1,w0],[w12,w10,w4,w3,w1,w0,w146],[w12,w10,w4,w3,w32,w1,w0],[w12,w10,w4,w3,w8,w0],[w53,w12,w5,w3,w1,w0],[w12,w30,w4,w5,w3,w1,w0],[w12,w4,w5,w3,w81,w1,w0],[w12,w4,w5,w3,w27,w1,w0],[w12,w4,w5,w3,w27,w0],[w12,w37,w5,w3,w1,w0],[w12,w4,w35,w5,w3,w1,w0],[w19,w12,w5,w3,w8,w1,w0],[w19,w12,w5,w3,w1,w0],[w12,w4,w16,w5,w8,w1,w0],[w242,w4,w5,w3,w1,w0],[w12,w4,w142,w5,w1,w0],[w4,w2,w166,w5,w3,w8,w0],[w17,w4,w5,w3,w70,w1,w0],[w5,w3,w70,w1,w0,w22],[w4,w5,w3,w70,w8,w1,w0],[w89,w4,w5,w3,w1,w0,w88],[w89,w17,w4,w5,w3,w1,w0],[w4,w2,w15,w5,w1,w86,w0],[w62,w4,w2,w5,w1,w0,w88],[w62,w17,w4,w2,w5,w1,w0],[w34,w2,w15,w5,w3,w1,w0],[w10,w17,w4,w2,w5,w3,w0],[w120,w2,w15,w5,w3,w1,w0],[w17,w321,w2,w5,w3,w1,w0],[w17,w120,w2,w5,w3,w1,w0],[w235,w17,w4,w2,w5,w1,w0],[w129,w17,w4,w2,w5,w1,w0],[w17,w104,w4,w2,w5,w3,w1],[w17,w2,w5,w3,w1,w0,w22],[w7,w17,w4,w2,w5,w3,w1],[w94,w17,w4,w2,w5,w1,w0],[w17,w4,w2,w5,w3,w26,w0],[w33,w17,w4,w2,w5,w1,w0],[w17,w4,w2,w5,w3,w8,w1],[w43,w17,w4,w2,w5,w3,w1],[w206,w4,w2,w5,w3,w0],[w305,w4,w2,w5,w3,w1,w0],[w37,w2,w15,w5,w3,w1,w0],[w4,w2,w5,w3,w1,w379,w0],[w19,w2,w15,w5,w3,w1,w0],[w4,w2,w15,w3,w1,w29,w0],[w4,w121,w15,w5,w3,w1,w0],[w4,w2,w15,w3,w168,w1,w0],[w53,w2,w5,w3,w1,w26,w0],[w295,w4,w2,w5,w3,w1,w0],[w4,w2,w5,w3,w27,w26,w0],[w4,w2,w5,w3,w1,w384,w0],[w19,w2,w5,w3,w8,w26,w0],[w4,w2,w16,w5,w8,w26,w0],[w405,w4,w2,w5,w3,w8,w0],[w394,w2,w5,w3,w1,w162,w0],[w4,w2,w481,w5,w1,w162,w0],[w233,w2,w5,w3,w1,w100,w0],[w10,w4,w2,w5,w3,w100,w0],[w4,w2,w123,w5,w1,w100,w0],[w57,w37,w2,w5,w3,w1,w0],[w34,w2,w5,w3,w32,w1,w0],[w10,w313,w34,w2,w5,w1,w0],[w10,w2,w5,w3,w1,w0,w87],[w10,w34,w2,w5,w3,w8,w0],[w28,w10,w34,w2,w5,w3,w0],[w63,w2,w5,w3,w1,w0,w22],[w10,w4,w2,w352,w5,w1,w0],[w10,w4,w2,w5,w3,w8,w146],[w10,w4,w2,w5,w3,w27,w0],[w148,w10,w2,w5,w3,w1,w0],[w232,w10,w4,w2,w5,w1,w0],[w10,w4,w2,w5,w3,w32,w8],[w148,w2,w5,w3,w32,w1,w0],[w232,w4,w2,w5,w32,w1,w0],[w4,w2,w5,w3,w32,w8,w1],[w43,w4,w2,w5,w3,w32,w1],[w53,w10,w2,w5,w3,w1,w0],[w19,w10,w2,w5,w3,w1,w0],[w58,w10,w4,w2,w3,w1,w0],[w19,w10,w2,w5,w3,w8,w0],[w10,w4,w2,w3,w8,w29,w0],[w58,w10,w4,w2,w3,w8,w0],[w10,w4,w2,w16,w5,w8,w0],[w10,w4,w2,w126,w3,w1,w0],[w10,w4,w2,w142,w5,w1,w0],[w10,w306,w4,w2,w5,w3,w0],[w10,w4,w2,w80,w5,w0],[w53,w5,w3,w56,w1,w0],[w53,w103,w5,w3,w1,w0],[w53,w2,w5,w3,w1,w172,w0],[w53,w30,w2,w5,w3,w1,w0],[w93,w4,w5,w56,w1,w0],[w30,w4,w5,w3,w56,w1,w0],[w4,w5,w3,w56,w8,w1,w0],[w93,w103,w4,w5,w1,w0],[w103,w30,w4,w5,w3,w1,w0],[w4,w2,w24,w5,w64,w1,w0],[w93,w4,w2,w5,w1,w172,w0],[w93,w30,w4,w2,w5,w1,w0],[w393,w30,w4,w2,w5,w1,w0],[w33,w30,w4,w2,w5,w1,w0],[w94,w30,w4,w2,w5,w1,w0],[w30,w129,w4,w2,w5,w1,w0],[w30,w4,w2,w5,w3,w8,w0],[w28,w30,w4,w2,w5,w3,w0],[w302,w4,w2,w5,w3,w1],[w4,w2,w24,w3,w1,w29,w0],[w4,w2,w24,w3,w143,w1,w0],[w94,w4,w2,w5,w81,w1,w0],[w4,w2,w475,w5,w81,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 497) (nx := stop_x_5) (decHints stop_P 1026 [747364485132017670,8277373320343586318,16096170740410968844,1199002850603002482,16145651027951958785,7146632141153647377,13449784414085969584,7775233807168245423,8277359589870746475,16162129795347058719,11796817142770173616,16071145800056373520,17780124195798561520,3312035453793671213,17425472279055359800,16102671004444088365,16927639735815284208,17777596625235877360,16111678199403874349,7336284825466989186,3665755987671653878,9430370691308716136,2126507225679716124,1004706297555907505,17835062920699834735,12118606449983940653,7727006178096513041,16243141412375101712,13164268137788413616,9087690887600849094,1011748294885343967,76761251906784778,14916220705272889614,7349893146413182454,10583195363386786048,10583242526287589392,1009225177641324561,16933831471659147009,4263848072544205612,13899149416519144159,3182984163364828082,10583242590254742331,92655791992067570,13035124902594511327,17796938334108318575,70716172595607249,2252608337754640305,16077764409321401841,17502725854408783762,16111959678781355729,7701682930663684754,7863207081474731510,906032482694881068,3209146720642241247,14852308152410346207,17411724841637306113,15649429863516584237,14097075155875439327,3210210714288008690,15217082661012647408,7201566363581919456,1130794869681156321,13767780291716321537,1639226390679064600,16283674827909901809,18093109107177393136,7030927599400367334,6993528125973918175,13376499284215776182,12748278169550700222,3311200981092317868,11736106571537768346,342202862795617894,2284364316116319022,2157253062502989313,12746232241239793977,12813272788684100534,78282632573727670,1991399429765370335,3311470297275244016,16130255578468384933,11736100704936271010,17998206130565865309,10583312826543169489,3311433115623094800,11736191216831935466,16071990206097198911,5843895480537562530,11033242099824823027,5887012905644920635,3111410106826337018,430408183321965279,11664129611273646815,17998090622007828496,13743314879733766445,16112860651950390462,17365904013369062834,17658633059778512685,8876020281298479917,6124987118655657648,17658983862039524063,17998073519949581101,9884831303792404013,6141417713575255861,6024459449768973023,17456760567820358367,3313157147632843565,12889123041913790395,4310786173058544956,13660226162128711683,6571773240559382835,5971491970722206431,17702293336013878203,13043888727656827437,5995330525541544243,17555839716992204779,13833701252344568621,17559917418531446537,13792887325155384109,437782662643638025,13471674732998099201,17411727202517573648,7201503691267976237,6563346781640585441,4296781687515443681,7051013133050831071,1274883929725077009,10516187574711481265,919812682347720179,1568061275998896863,1640118434448474572,14042096292094001887,16265926465859482377,864715733809029472,106498780611295]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w416,w4,w2,w5,w81,w1,w0],[w33,w4,w2,w5,w81,w1,w0],[w33,w4,w260,w5,w1,w0],[w94,w4,w2,w5,w27,w1,w0],[w4,w68,w2,w5,w3,w27,w0],[w101,w4,w2,w5,w3,w27,w0],[w4,w2,w154,w5,w27,w1,w0],[w33,w4,w2,w5,w27,w1,w0],[w33,w4,w2,w5,w27,w0],[w12,w4,w2,w5,w3,w27,w0],[w94,w4,w2,w5,w27,w0],[w4,w458,w2,w5,w3,w27,w0],[w281,w4,w2,w5,w3,w27,w0],[w4,w2,w154,w5,w27,w0],[w37,w2,w5,w3,w1,w195,w0],[w37,w2,w35,w5,w3,w1,w0],[w94,w37,w2,w5,w1,w0],[w37,w2,w13,w5,w3,w1,w0],[w114,w37,w2,w5,w3,w1,w0],[w33,w37,w2,w5,w1,w0],[w21,w4,w2,w344,w5,w1,w0],[w236,w21,w4,w2,w5,w1,w0],[w4,w35,w5,w3,w371,w1,w0],[w291,w4,w35,w5,w3,w1,w0],[w236,w4,w2,w35,w5,w1,w0],[w4,w2,w35,w5,w3,w8,w0],[w28,w4,w2,w35,w5,w3,w0],[w58,w21,w4,w2,w3,w1,w0],[w21,w4,w2,w187,w3,w1,w0],[w21,w4,w2,w80,w5,w1,w0],[w19,w2,w122,w5,w3,w1,w0],[w19,w2,w5,w3,w1,w29,w0],[w19,w58,w2,w5,w3,w1,w0],[w19,w63,w2,w5,w3,w1,w0],[w19,w2,w16,w5,w8,w1,w0],[w19,w2,w16,w5,w1,w0],[w4,w2,w16,w5,w1,w111,w0],[w4,w2,w349,w5,w8,w1,w0],[w4,w329,w2,w5,w8,w1,w0],[w151,w4,w2,w16,w5,w1,w0],[w4,w5,w3,w506,w8,w1,w0],[w4,w2,w122,w3,w1,w29,w0],[w4,w2,w16,w5,w1,w29,w0],[w4,w467,w5,w3,w8,w1,w0],[w58,w63,w4,w2,w3,w1,w0],[w63,w4,w2,w16,w5,w1,w0],[w164,w2,w16,w5,w8,w1,w0],[w14,w4,w2,w16,w5,w8,w0],[w203,w4,w5,w3,w1,w0],[w33,w4,w121,w5,w1,w0],[w94,w4,w2,w126,w5,w1,w0],[w33,w4,w2,w126,w5,w1,w0],[w19,w210,w2,w3,w8,w1,w0],[w19,w210,w2,w3,w1,w0],[w19,w44,w2,w16,w1,w0,w6],[w19,w181,w2,w3,w1,w0,w6],[w19,w2,w3,w1,w194,w0,w6],[w19,w113,w3,w8,w1,w0,w6],[w19,w38,w2,w3,w40,w1,w0],[w19,w3,w40,w1,w145,w0,w6],[w19,w113,w3,w40,w1,w0,w6],[w19,w113,w3,w1,w0,w6],[w19,w115,w2,w3,w1,w0,w6],[w19,w2,w124,w3,w1,w0,w6],[w19,w38,w2,w3,w23,w1,w0],[w19,w66,w3,w8,w1,w0,w6],[w19,w66,w3,w1,w0,w6],[w308,w4,w3,w8,w1,w0,w6],[w308,w4,w3,w1,w0,w6],[w4,w59,w16,w3,w8,w0,w6],[w181,w2,w3,w8,w1,w22,w6],[w2,w3,w8,w1,w194,w22,w6],[w163,w113,w3,w8,w1,w0,w6],[w38,w4,w3,w8,w1,w145,w0],[w38,w4,w3,w1,w145,w0],[w115,w2,w3,w8,w1,w22,w6],[w163,w113,w3,w1,w0,w6],[w2,w124,w3,w8,w1,w22,w6],[w38,w4,w3,w8,w1,w52,w0],[w38,w4,w3,w1,w52,w0],[w4,w328,w3,w1,w0,w6],[w4,w121,w3,w221,w1,w0],[w400,w4,w3,w1,w0,w6],[w17,w4,w3,w1,w52,w0,w6],[w399,w4,w3,w1,w0,w6],[w66,w17,w4,w3,w1,w0,w6],[w163,w66,w3,w1,w0,w6],[w2,w3,w1,w86,w382,w0,w6],[w279,w2,w3,w1,w86,w0,w6],[w2,w3,w1,w86,w0,w22,w6],[w178,w4,w2,w3,w1,w86,w0],[w199,w4,w2,w3,w1,w0,w6],[w129,w4,w2,w264,w1,w0,w6],[w77,w4,w2,w3,w485,w1,w0],[w176,w2,w123,w3,w1,w0,w6],[w176,w200,w2,w3,w1,w0,w6],[w72,w30,w2,w3,w1,w0,w6],[w4,w3,w64,w1,w383,w0,w6],[w282,w4,w3,w64,w1,w0,w6],[w4,w2,w3,w64,w47,w0,w6],[w67,w4,w2,w3,w64,w0,w6],[w239,w4,w2,w3,w64,w1,w0],[w33,w4,w2,w353,w1,w0,w6],[w128,w4,w2,w3,w221,w1,w0],[w4,w2,w154,w1,w385,w0,w6],[w4,w2,w3,w51,w1,w529,w0],[w177,w245,w4,w2,w1,w0,w6],[w177,w33,w4,w2,w51,w0,w6],[w177,w33,w4,w2,w1,w0,w6],[w4,w2,w3,w497,w51,w1,w0],[w4,w2,w3,w51,w530,w0],[w4,w2,w3,w221,w51,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 497) (nx := stop_x_5) (decHints stop_P 468 [17726100925063283423,7048941826044256016,3255522950762946838,12775918271091367771,12743844906119813909,3311242716890607093,1264717603735265133,9740706438406167387,16075235692627075807,11325978778828912802,6568770217392136027,15194920535870892814,12761162708040397076,3322481005833731507,14284523974961246555,6926782132795924281,12746969646508465998,16347853822378335085,16093161737269481056,7913632940545809618,703881394416119820,6947697625062754079,18207773859951916726,17632400983621286610,17534252771284572205,12962867356978866221,11736231292859891133,16099011824694178617,4277012398418693554,13763241626616988122,16347897397220358914,17735078772943806227,16347891952306420525,7939265728511618547,17329338947990838102,16575747877473311528,8049721636937514931,3319082243018125791,6982181275047964150,3310263248754159630,14693906518213058494,16000714496580455973,4377131474399219954,2670394210635768543,7782232396940372798,1020033288261263115,17559838347353977782,3311008991025165136,3320262192228710038,6943243628555746123,12745298776475427551,15778396534711906821,2453087382167887675,4279227946941734673,15433255588036633311,7124561356503590197,3311518875049326095,8277338038220161031,97761900333698818,4277077534738407259,95752539]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ stop_d_6_7)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 stop_l_6_7)))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 1162 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w2,w139,w36,w3,w1,w0,w6],[w7,w101,w139,w3,w1,w0,w6],[w7,w258,w2,w3,w1,w0,w6],[w7,w218,w2,w3,w1,w0,w6],[w7,w2,w139,w13,w3,w1,w0,w6],[w7,w2,w139,w5,w3,w1,w0],[w2,w36,w3,w1,w76,w0,w6],[w7,w2,w83,w36,w3,w1,w0,w6],[w7,w2,w83,w3,w1,w0,w6],[w7,w283,w2,w36,w3,w1,w0,w6],[w7,w96,w2,w3,w1,w0,w6],[w7,w2,w69,w36,w3,w1,w0,w6],[w7,w2,w69,w3,w1,w0,w6],[w7,w301,w2,w3,w1,w0,w6],[w7,w2,w36,w5,w1,w0,w6],[w7,w2,w36,w5,w1,w0],[w7,w2,w36,w3,w23,w1,w0,w6],[w7,w48,w2,w36,w3,w1,w0,w6],[w2,w3,w1,w76,w0,w112,w6],[w7,w2,w186,w3,w1,w0,w6],[w7,w2,w5,w3,w1,w76,w0,w6],[w7,w2,w5,w3,w1,w76,w0],[w65,w7,w2,w3,w1,w76,w0],[w7,w2,w3,w1,w377,w0,w6],[w7,w20,w2,w3,w45,w1,w0,w6],[w7,w459,w2,w3,w45,w1,w0,w6],[w7,w397,w2,w3,w45,w1,w0,w6],[w7,w68,w2,w3,w45,w1,w0,w6],[w7,w2,w83,w3,w45,w1,w0,w6],[w7,w198,w2,w3,w45,w1,w0,w6],[w7,w198,w2,w3,w1,w0,w6],[w7,w2,w13,w3,w45,w1,w0,w6],[w7,w2,w5,w3,w45,w1,w0,w6],[w7,w2,w5,w3,w45,w1,w0],[w65,w7,w2,w3,w45,w1,w0],[w7,w2,w3,w159,w45,w1,w0,w6],[w7,w2,w3,w159,w1,w0,w6],[w7,w179,w2,w3,w45,w1,w0,w6],[w7,w179,w2,w3,w1,w0,w6],[w7,w2,w3,w45,w23,w1,w0,w6],[w7,w2,w13,w3,w1,w0,w112,w6],[w7,w114,w2,w3,w1,w0,w112,w6],[w7,w2,w5,w3,w1,w0,w112],[w7,w259,w2,w3,w1,w0,w6],[w7,w54,w2,w3,w1,w0,w6],[w7,w55,w2,w3,w1,w0,w6],[w7,w20,w3,w1,w47,w0,w6],[w7,w20,w2,w13,w1,w0,w6],[w7,w20,w2,w5,w1,w0],[w7,w20,w2,w3,w8,w1,w0,w6],[w7,w461,w2,w3,w1,w0,w6],[w7,w254,w2,w3,w1,w0,w6],[w7,w68,w2,w3,w8,w1,w0,w6],[w7,w2,w125,w3,w1,w0,w6],[w7,w2,w125,w1,w0,w6],[w7,w2,w5,w3,w1,w47,w0],[w7,w2,w3,w1,w274,w0],[w7,w398,w2,w3,w1,w0,w6],[w7,w2,w3,w1,w161,w0,w6],[w7,w101,w50,w3,w1,w0,w6],[w7,w217,w2,w3,w1,w0,w6],[w7,w67,w2,w5,w3,w1,w0],[w7,w105,w2,w3,w1,w0,w6],[w7,w71,w2,w3,w1,w0,w6],[w7,w50,w2,w13,w3,w1,w0,w6],[w7,w50,w2,w5,w3,w1,w0],[w7,w138,w2,w3,w8,w1,w0,w6],[w7,w138,w2,w3,w23,w1,w0],[w7,w79,w2,w13,w3,w1,w0,w6],[w7,w79,w2,w5,w3,w1,w0],[w7,w2,w140,w3,w1,w0,w6],[w7,w2,w83,w13,w3,w1,w0,w6],[w7,w2,w16,w13,w3,w1,w0,w6],[w7,w2,w16,w3,w1,w0,w6],[w7,w49,w2,w3,w1,w0,w6],[w7,w2,w15,w13,w3,w1,w0,w6],[w7,w2,w15,w3,w1,w0,w6],[w7,w307,w2,w3,w1,w0,w6],[w7,w2,w13,w5,w1,w0,w6],[w7,w2,w13,w5,w1,w0],[w7,w2,w13,w3,w8,w1,w0,w6],[w7,w2,w13,w3,w23,w1,w0,w6],[w7,w2,w13,w3,w1,w31,w0,w6],[w7,w404,w2,w3,w1,w0,w6],[w7,w2,w3,w1,w160,w0,w6],[w7,w2,w3,w1,w380,w0,w6],[w7,w114,w2,w3,w1,w31,w0,w6],[w7,w2,w16,w9,w3,w1,w0,w6],[w7,w134,w2,w9,w3,w1,w0,w6],[w7,w14,w2,w3,w1,w0,w6],[w7,w2,w24,w9,w3,w1,w0,w6],[w7,w2,w24,w3,w1,w0,w6],[w7,w117,w2,w3,w1,w0,w6],[w7,w2,w9,w5,w1,w0,w6],[w7,w2,w9,w5,w1,w0],[w7,w2,w9,w3,w23,w1,w0,w6],[w7,w48,w2,w9,w3,w1,w0,w6],[w7,w2,w5,w3,w84,w1,w0,w6],[w7,w2,w3,w84,w1,w0,w6],[w7,w2,w69,w5,w3,w1,w0,w6],[w7,w5,w3,w11,w1,w0,w6],[w7,w3,w11,w1,w0,w6],[w7,w12,w5,w3,w1,w0,w6],[w7,w12,w3,w1,w0,w6],[w7,w2,w15,w5,w3,w1,w0,w6],[w7,w2,w5,w3,w1,w26,w0,w6],[w7,w57,w2,w5,w3,w1,w0,w6],[w7,w10,w2,w5,w3,w1,w0,w6],[w7,w10,w2,w3,w1,w0,w6],[w7,w2,w24,w5,w3,w1,w0,w6],[w7,w21,w2,w5,w3,w1,w0,w6],[w7,w21,w2,w3,w1,w0,w6],[w7,w2,w5,w3,w8,w1,w0,w6],[w7,w28,w2,w5,w3,w1,w0,w6],[w7,w2,w5,w3,w23,w1,w0],[w7,w48,w2,w5,w3,w1,w0],[w7,w2,w5,w3,w1,w31,w0],[w7,w2,w5,w3,w84,w1,w0],[w7,w2,w69,w5,w3,w1,w0],[w7,w2,w5,w3,w11,w1,w0],[w7,w5,w3,w11,w1,w0],[w7,w12,w5,w3,w1,w0],[w7,w150,w2,w5,w3,w1,w0],[w7,w2,w15,w5,w3,w1,w0],[w7,w2,w5,w3,w1,w26,w0],[w7,w57,w2,w5,w3,w1,w0],[w7,w10,w2,w5,w3,w1,w0],[w7,w2,w24,w5,w3,w1,w0],[w7,w21,w2,w5,w3,w1,w0],[w7,w2,w5,w3,w8,w1,w0],[w7,w28,w2,w5,w3,w1,w0],[w65,w7,w2,w3,w8,w1,w0],[w65,w7,w28,w2,w3,w1,w0],[w7,w131,w2,w3,w8,w1,w0,w6],[w7,w107,w2,w3,w8,w1,w0,w6],[w7,w2,w16,w3,w8,w1,w0,w6],[w7,w44,w2,w3,w8,w1,w0,w6],[w7,w44,w2,w3,w1,w0,w6],[w7,w2,w3,w40,w8,w1,w0,w6],[w7,w2,w3,w40,w1,w0,w6],[w7,w38,w2,w3,w8,w1,w0,w6],[w7,w38,w2,w3,w1,w0,w6],[w7,w2,w3,w8,w23,w1,w0,w6],[w7,w2,w80,w3,w1,w0,w6],[w7,w2,w3,w1,w171,w0,w6],[w7,w2,w3,w1,w226,w0,w6],[w7,w2,w3,w159,w23,w1,w0,w6],[w7,w3,w23,w1,w52,w0,w6],[w7,w3,w1,w52,w0,w6],[w7,w66,w3,w23,w1,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1162) (nx := stop_x_6) (decHints stop_P 3975 [9761695422915707460,18047131667201885966,9775100890573993952,5150578831052456974,3425027382687203912,16763306509001486882,8593706428176478064,2792483011177226884,3722016358872347183,13435353440142674058,3672782403325829296,3102544133439050487,3653191221309305375,7132262494132823971,8816486707630372778,4908509264660870963,17879046933592759125,6431125928135849347,6525534832240705093,14246489651257967166,17370305642533704263,12861291035719380976,6150638528003053301,2626261650641147227,8012848716459039559,17430546358056576434,12746164171012030440,2513995899545559733,8283026236601477288,3113591685587787554,2513998099442254051,4877664640193217160,17614486400281041716,17940783243535004742,4363971495583851319,4197134144459649715,8265197074142971123,3112746775794070302,12065902834272123199,8825600577275329143,3434259574124393338,3653190671157097912,12699898020436375411,9523409738515264306,18343050625859416823,14194148810303058595,14636210017171272168,2369961159654916323,2886288140338015810,9724754271658253864,6795816343208863027,2488079553696112453,4005657882908880927,5828430596045749695,17488239500716620095,5997235022083124134,5701094712036031295,3652950547326399870,5828593478380958387,16390135780475220819,17449240887877124933,1018696688828462982,2752226185279845443,7807544283044101439,9387896920279562370,1033612295892256456,17822420460589086135,16513905043884281780,4774418672996485153,1141363847268137396,3005115976513671889,11494847600104260732,17991968352003650294,13816819317536132885,17843069183266607330,3679062281594183444,17987247110812397695,8146862398304751383,3687088071921070351,3832056068245762859,17802994216863079989,11496317433944094480,2369961902508805690,2159320957745834152,3620667884008044309,14637882079274504139,4863737943493714659,18156881077195777058,13400499503533082611,3976468255000970051,11476198240939487059,11997487030175064908,4847054848760886138,3328920128768152311,2846805058844358391,2511311240362732162,18048045986164649279,16341015290074920756,10098242646060771445,17830700406510117426,17889566849703133747,14067206944584573602,8608622720137195704,16321294098236148770,8200957556460527794,14649691285647045159,3816656359109288530,18071729930433963239,4500068901841714009,16683575437224211295,4596991698171010290,14651892387889759732,11214793177408129899,9764334325854274367,2486522612208378476,2844155699651887656,7791933414125487166,7790789919117904947,12864184939339375115,2893606801765845056,18037114697662231080,13189761457143894794,2919030368234350448,9404112510807843560,13196280842986619618,801840476791480800,6518856972083341746,16653450399811515706,5813956557589141330,8876409551582488053,2680604223294892846,2890786391219667592,3006196906260442664,12817444282599188914,2441146758897769257,2193890917858048030,8613313758797906468,2620657532727161826,4903167153111051812,2480506496868709090,2607065619098662794,8608061638419034635,12590499837363332003,12914766229987846123,8554564928433940390,4909118104925399915,4909893221931612290,8122042877947294631,1020208425108656039,9830363293371076168,9653585135378527266,9415350115653246828,8684622010886999941,13200967475475054260,8345074941089231074,8606905921837169198,3238338217147164583,9286312079447454391,12838159624081911341,13257673217235107006,8227640235264549795,10102603976178170430,14369714822303347362,5312039881868594775,14347893653776770852,16566242728680052019,14935615447293062977,17881580688943437236,17525563702959091093,2376915054052198429,2488279843529540111,14930373695198698308,16552407237190924229,17437009204030011329,16725793790905274236,17478331475812512500,14694097469751888157,16468809857957257163,6421557551052692976,5085090943264493397,8225713888340484325,3340751549136499781,16105117827685249503,2157922353270684635,16400904742663401369,15230434427908618016,8618467105871713083,15834020600142977711,17723931692186335447,1006607255123388189,11664314298918887416,8578898172464074224,3034847401459234677,16966595409771896311,4311305858178842039,6871848476862254709,7646537509743482363,11664283296693985759,5135365962152123641,3728271098642747253,5715646247428912439,16289786836719457079,2468575661890807939,1222022734311979444,17594798244201636111,3324822148824902944,2701962640593468591,14644538004906453006,5525650811894063347,14623806268028103860,2161076203116745301,16930634228835009803,16743017089730948020,4789514107533862320,16072884360876078519,12816996441970832305,799685766327291125,16083117000386016055,11177362674633734321,16078542207639858984,4675628347777874865,2716852836056097603,3869536784876248562,15922322427539602206,17596747279073522143,6570244652701704101,17527674635105989699,13525069130846364443,3112747290582002491,18227958214020527915,3993416024745319927,6613533506116117171,2157478531321675439,13970021037262364508,3142419568223007416,13597976201736301363,2716337769937762741,3959539270010192351,3799945148561011823,3959728459633342222,16083115355666916323,8298784063371750593,2160173332602696756,11795466779690218716,13793519520099395390,8201581634941427186,8083922780300180135,18060228213424681450,16751005475215106023,7813797612623921336,16751885853353799863,8205754140153548408,10339633485916004263,9190875184950916031,2476168319567628918,16139770204404503007,18094891114849335505,10127642414082204135,16658736719202476011,16865460119471777569,8248104291783878433,3157550685376524046,14018758741952348923,15123065687186655912,17086082891352623909,1094042515856416351,6904545768648547831,2793937926432125751,3616920327055875570,16570662635401851767,2159072361422315999,2158598470450143022,5712783001425928030,8228789163019665904,2158430256375916019,13599946731364177822,18383536445004578494,6154465741255978525,17352896555404136671,4878255961207504157,10168549417371776819,13610404949394403519,2441907633244987186,16078569878952620680,17812497666983853793,16428601421059008781,2159282220017169745,16275898613030436623,2158124660854072826,16079242510310891327,17428705531465266673,18311060757341675703,8014421477963030771,18001414526219527519,18010422295541894429,1095403573664526109,17451397838710217590,18209759509852663325,3895592744267741003,16086279384976006643,6294472468532117233,17676882891314105973,9151364965409750813,6044357731934588606,3681958653781458702,4002728843985342943,17601039536508056483,16369288381370191389,12746122848660042610,14415442838705856306,16080994242946839919,14415446603230736898,2177256716501231527,16080995032684794335,2245945101265490946,1165855129374732978,16115865373373424307,12065193942219355394,1008418808172905183,3656781425630438276,9515526165727425203,13448772851971074859,211923753644994166,11666480802744138359,8554334733111605069,16116750753927463647,17799060978296398338,13231481624738176770,13847989304408069846,18375495583562269407,211971408252305709,16069670507119776479,14916749002340790945,16114744640698542975,13047736977630929938,3314565657117193910,13641172893602675504,15524154270927470271,1359930054729846390,18019710873697697464,16103767120784634157,16077416095781122977,12284194974785781010,17679597744813865531,16103216928942930523,9169068116266415265,157056944001999088,18355108725405065951,9308367665282924589,13790293360640063871,2512817474467989748,17880099152104467254,17679481631552672301,6986703562084278024,12839185653093983989,12058208501592416085,16532979101136188875,8463236569604169200,16094777509728928223,17677721649343053090,8599045342821307673,3678983438046945525,13099823289213137631,13969900311035186780,3311046084996756311,17435860965792805699,6316990420235841599,5582196307170758133,3311049743171383439,10461297605791968115,7569987058429203167,17434862620540206879,17437690891551023583,3312453463349707231,3112903210782632851,17853163904740337438,12767124482517619501,5921656143528981599,3112879578988863317,16336333620177780531,16335464529855262192,16081077922067622513,17489657771307914802,10439247162358305069,17987903795547075378,11249414292990011661,1032083743317102123,18235883380932666675,17525395911993331541,16088034291696489005,2375704740054824498,2375403577044976351,1032224482670910711,3687133563692692787,3311663249555302229,3712142524507706740,7734312146886849205,5927545437818844467,6137899087425786549,1008103589679682019,2176702559881924568,8206621808761581109,3876283521126848346,4818630327660604430,12732310256119128249,16111049389664308816,5310906115997128002,8977348098788610770,16083264637927309860,2374191753219340866,12823877754435793423,4818636866817548043,9382110927119376189,5730572337938453215,1023146007364558711,10342813360121050059,2441835229749632822,2468908140460765832,17658389650340004900,12835508824269078301,4984907832787021296,2886288140338023604,2158706897675820584,8006825469802787679,2536128311996203743,16103947986722236456,2464668624076617713,2442018884529287395,17428786210065479720,14637898580067820344,9547407412935953571,18211633659251501706,10092190671288576269,12019175778614959994,14924507759703125022,16191540898108458698,16190977353788284833,18071715916284436129,11902435646677087533,3313146069774204087,191981519414217653]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w7,w66,w3,w1,w0,w6],[w7,w2,w15,w3,w23,w1,w0,w6],[w7,w62,w2,w3,w1,w0,w6],[w7,w2,w3,w40,w23,w1,w0,w6],[w7,w77,w2,w3,w1,w0,w6],[w7,w288,w2,w3,w1,w0,w6],[w7,w2,w109,w3,w1,w0,w6],[w7,w2,w3,w85,w1,w0,w6],[w108,w4,w2,w3,w1,w0,w6],[w54,w4,w2,w5,w1,w0],[w54,w4,w2,w3,w8,w0,w6],[w55,w322,w2,w3,w1,w0,w6],[w55,w212,w2,w3,w1,w0,w6],[w55,w4,w97,w2,w3,w1,w0,w6],[w4,w97,w2,w3,w1,w0,w6],[w55,w2,w3,w1,w0,w22,w6],[w55,w4,w3,w1,w47,w0,w6],[w55,w4,w2,w5,w1,w0],[w55,w4,w2,w3,w8,w1,w0,w6],[w4,w20,w5,w1,w47,w0],[w4,w20,w3,w8,w47,w0,w6],[w4,w20,w5,w11,w1,w0],[w4,w20,w2,w15,w5,w1,w0],[w10,w4,w20,w2,w5,w1,w0],[w4,w20,w2,w24,w5,w1,w0],[w4,w20,w2,w5,w1,w0,w42],[w73,w4,w20,w2,w5,w1,w0],[w21,w4,w20,w2,w5,w1,w0],[w4,w20,w2,w5,w8,w1,w0],[w43,w4,w20,w2,w5,w1,w0],[w19,w20,w2,w3,w8,w1,w0,w6],[w19,w20,w2,w3,w1,w0,w6],[w4,w2,w3,w8,w1,w230,w0,w6],[w4,w2,w3,w1,w230,w0,w6],[w108,w4,w2,w3,w8,w1,w0,w6],[w4,w20,w3,w8,w1,w111,w0,w6],[w4,w327,w2,w3,w1,w0,w6],[w19,w68,w2,w3,w8,w1,w0,w6],[w19,w68,w2,w3,w1,w0,w6],[w4,w2,w220,w3,w1,w0,w6],[w4,w2,w141,w3,w1,w0],[w4,w2,w125,w9,w1,w0,w6],[w4,w2,w125,w5,w1,w0],[w4,w2,w220,w125,w1,w0,w6],[w4,w2,w141,w125,w1,w0],[w296,w4,w2,w3,w1,w0,w6],[w4,w2,w9,w5,w1,w47,w0],[w4,w2,w9,w3,w1,w274,w0],[w4,w2,w141,w5,w3,w1,w0],[w46,w4,w2,w5,w3,w1,w0],[w46,w4,w2,w3,w1,w0],[w4,w2,w24,w5,w3,w1,w47,w0],[w4,w2,w5,w3,w8,w47,w0],[w4,w2,w5,w3,w1,w273,w0],[w4,w131,w3,w8,w47,w0,w6],[w4,w2,w16,w3,w8,w47,w0,w6],[w44,w4,w2,w3,w8,w47,w0,w6],[w133,w4,w2,w3,w8,w0,w6],[w396,w2,w3,w1,w161,w0,w6],[w311,w4,w2,w3,w1,w0,w6],[w4,w217,w2,w5,w1,w0],[w67,w4,w2,w9,w5,w1,w0],[w67,w4,w2,w24,w5,w3,w1,w0],[w67,w4,w2,w5,w3,w8,w0],[w107,w67,w4,w3,w8,w0,w6],[w67,w4,w2,w16,w3,w8,w0,w6],[w44,w67,w4,w2,w3,w8,w0,w6],[w4,w2,w341,w3,w1,w0,w6],[w4,w2,w13,w267,w1,w0,w6],[w4,w2,w13,w5,w1,w0,w196],[w294,w4,w2,w3,w1,w0,w6],[w4,w2,w267,w5,w1,w0],[w4,w2,w15,w5,w3,w1,w0,w196],[w4,w2,w483,w5,w3,w1,w0],[w252,w4,w2,w5,w3,w1,w0],[w4,w2,w5,w3,w375,w1,w0],[w165,w2,w13,w3,w1,w0,w6],[w165,w2,w5,w3,w1,w0],[w105,w2,w3,w1,w0,w22,w6],[w4,w215,w2,w3,w1,w0,w6],[w211,w4,w2,w3,w1,w0,w6],[w4,w105,w2,w13,w1,w0,w6],[w4,w105,w2,w9,w1,w0,w6],[w4,w105,w2,w5,w1,w0],[w4,w105,w2,w3,w8,w1,w0,w6],[w4,w71,w2,w13,w3,w0,w6],[w4,w71,w2,w9,w3,w1,w0,w6],[w4,w71,w2,w5,w3,w1,w0],[w4,w71,w2,w3,w8,w0,w6],[w50,w4,w2,w16,w3,w1,w0,w6],[w50,w4,w2,w13,w5,w1,w0],[w14,w50,w4,w2,w3,w1,w0,w6],[w50,w4,w2,w9,w5,w1,w0],[w50,w4,w2,w9,w3,w8,w1,w6],[w4,w2,w5,w3,w157,w1,w0],[w4,w326,w2,w5,w3,w1,w0],[w50,w4,w2,w15,w5,w3,w1,w0],[w50,w4,w2,w24,w5,w3,w1,w0],[w50,w4,w2,w5,w3,w8,w1,w0],[w107,w50,w4,w3,w8,w1,w0,w6],[w44,w50,w4,w2,w3,w1,w0,w6],[w19,w138,w2,w3,w8,w1,w0,w6],[w79,w4,w2,w13,w5,w1,w0],[w14,w79,w4,w2,w3,w1,w0,w6],[w79,w4,w2,w9,w5,w1,w0],[w79,w4,w2,w5,w3,w8,w1,w0],[w38,w79,w4,w2,w3,w8,w1,w0],[w38,w79,w4,w2,w3,w1,w0],[w164,w2,w13,w3,w1,w0,w6],[w44,w4,w2,w13,w1,w0,w6],[w4,w2,w16,w13,w5,w1,w0],[w2,w16,w3,w366,w1,w0,w6],[w164,w2,w16,w3,w1,w0,w6],[w2,w16,w3,w1,w0,w22,w6],[w4,w2,w16,w3,w370,w1,w0,w6],[w44,w4,w2,w16,w1,w0,w6],[w14,w4,w2,w16,w3,w1,w0,w6],[w14,w4,w2,w16,w3,w0,w6],[w4,w2,w122,w3,w1,w0,w6],[w181,w4,w2,w3,w1,w0,w6],[w4,w2,w16,w5,w1,w0,w6],[w4,w2,w16,w5,w1,w0],[w4,w331,w13,w3,w1,w0,w6],[w4,w2,w13,w142,w1,w0,w6],[w276,w4,w2,w13,w5,w1,w0],[w4,w2,w266,w3,w1,w0,w6],[w49,w4,w2,w5,w1,w0,w6],[w49,w4,w2,w5,w1,w0],[w49,w4,w2,w3,w1,w31,w0,w6],[w174,w49,w4,w2,w3,w1,w0,w6],[w4,w13,w3,w70,w1,w0,w6],[w17,w4,w2,w13,w3,w1,w0,w6],[w4,w2,w15,w13,w5,w1,w0],[w104,w4,w2,w15,w3,w1,w0,w6],[w2,w15,w3,w1,w0,w22,w6],[w7,w4,w2,w15,w3,w1,w0,w6],[w4,w15,w3,w70,w1,w0,w6],[w89,w4,w15,w3,w1,w0,w6],[w10,w4,w2,w15,w3,w1,w0,w6],[w10,w4,w2,w15,w3,w0,w6],[w4,w2,w15,w3,w1,w0,w88,w6],[w17,w4,w2,w15,w3,w1,w0,w6],[w17,w4,w2,w3,w1,w0,w6],[w4,w2,w15,w3,w8,w1,w0,w6],[w43,w4,w2,w15,w3,w1,w0,w6],[w4,w2,w336,w3,w1,w0,w6],[w4,w13,w5,w11,w1,w0,w6],[w12,w4,w13,w5,w1,w0,w6],[w12,w4,w13,w1,w0,w6],[w4,w2,w13,w5,w26,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1162) (nx := stop_x_6) (decHints stop_P 4042 [1021084711623534450,2821266770749759978,13975326249621856887,17927295930825582786,3931888191163827501,5971568372509070047,2575437936771582797,14641869048561060658,5475451423033105203,16126172628952402891,3770321255533508946,14639093747308868555,4772886664778538871,14645127503462396724,7124457675195031779,4842533166801090417,16301328968914689844,12402340676159832704,13642007123637130564,16105581324137394655,3459573146152041153,16299409084243919396,1019535363382854242,3311465288833307441,17501134326352044086,13970260957610391085,7124413493602430034,7124446144005922308,16178669221925019494,10821571716311182881,156045847588761826,8147609896257276686,16590740205283172930,13127414459505520161,2479025377450533350,8122002455118242527,821763320626341666,7124449086056836594,3414536861830295086,2392276590577847844,1670254921542224642,4283613610271605474,4751896513018477363,4752457759918133471,3111758360375778,12745224376663782370,12889877324148190705,17777596887577092529,10332214122871051821,18330458625353315940,2262613551646508845,8277452748542183092,320564334868035250,652468906432069785,17758501884176555920,3311983207460009773,1670258090408587415,16183454297781641394,23027202310282833,3312362578553790587,7740688164719554727,2356048966923001350,1021880468102056718,969082383068449547,11966232447600242160,16793346566713781921,13371627626867427322,10419364035593898247,7016995252066349791,9430440564117069947,16183671730283244288,6209887604928707345,85013899762937328,1009231686177718606,16152210617036134049,1432279947212550241,306011919485397856,1009138394916062734,3310615979150836447,1210364799103996248,1613096889534842801,12799361180278906638,1373535411500024071,1255121207093559310,13158448725965302635,16607074162130837606,16072891232758139328,12758875113085339778,16212977881214484759,1910335036657307137,8515727673301316534,1111001005366358241,16115669151324507676,12249871185935874946,7399727011159084640,14311367483095748831,12881885589940215401,483547819236581291,5623518213874827973,3310673724398600927,1008950213356679302,969082327348056799,3316536649785415184,1814370567425728619,12782924248172114656,216268107951705606,16288964258994809630,16112534961347177968,2630902824161151330,9413141194590791774,16080857296601527266,4480975174779150994,16078486269866157024,3310816673794236786,7124521060258734055,4758933392505515514,16285353896629371106,2170928541198142210,2630677400580569124,2531218982328608094,1315405212502662698,16150471282962510000,16161499250922959632,363368687383696659,7016940314921142192,1301617122181248224,144150512851386754,401628576668984322,6131052887471563278,8889548980596579841,1576340331327143648,83343123674957334,1009404455185156875,1432298548708245985,12683573551796453717,16168310987601018375,9226507991218424820,9570295270650368,16144009386840494114,10583279906878173360,7734088170043650055,1953272914978976224,16070444379031929088,16068941524293912466,481892210634066066,12687345495904890987,1162491722805026992,80507971705036830,12754241376826233683,3539277358148173319,72164663781622115,2163893722330570323,16548808828363080458,3311236971996669426,3310674181706932391,16071256756753708729,12817483330868284562,16802356725953896455,3310392376142223840,689859219171434679,16071839768753921838,17368745421752695922,12746598079994640685,12889538725849099094,14496507621704142342,7714105010786217456,12902341456142413296,751546663585075894,16161499275348435297,796610128176350898,802664237834641442,11736099283350630972,406132155375894052,17316916067858227935,5345193194990893613,2358110158650556642,4470748616268411615,11736233491780787981,2442989633535090898,10101050752860562468,2603277268546260019,2355966657284923422,5872140459761667586,16165494540174745626,553952249798066613,1216060074538131950,12745304597732896992,12682390196962919174,483681625144241670,271043541903084033,1004356456387996446,13072570990648978202,11109800060713115142,802664237834831536,16293462748377952994,147257652180811952,2594137216911027696,2306125592333663012,4614679847125594370,16151069408696452016,14199527528625865024,3462143046228639824,4470564658981427968,2469064110968474646,4540992150046244,17730115060924354594,3474808657739303469,3687040931236877099,8903634094155543339,1022793311375458704,10505259615391460849,194414758575803907,2135514583810443779,12876689864092721887,8871556972264757762,7003989124860351203,12910428520168120627,193705570484224098,3530870461370992144,8897888538085995187,16083320340078603051,3099412585232690082,434058672983800619,16154459477563858700,16317230235953644595,9129694504159790961,3978772709353748258,12910473467000990519,3728549171309007666,3654366952503053879,3687091781505086131,4289718511681612663,4254531704229882914,4254506831659416371,12876599730093558636,4661428409274385331,1297107140161548866,17369822131671539728,7080891039589874477,1297071946344833248,16096674545506107699,1017851221097055410,4900199372809118209,16230974440023460625,25664738418549120,728000983474004193,13136897527199278000,17371247639873556486,1216054560162855725,650682191943798937,12889127729408086160,585470616647265030,4361163147443110155,17429526509346915040,10028936652660964141,17472609688668635648,536455147678833453,17297224874925928571,5622659337670376237,626808549559951114,14141508635927981552,1027016477167526070,17345680219658314300,18280919557595515693,559868078734555949,17475136103303414274,18280322977479060269,12889021499835157293,54852508290572051,202412445867225823,13757141529708830,13053685858007167711,6247350499628211973,16145001363123910075,16068961215673720593,1021008756490635698,3472441035820959152,12682350817654469403,2355948109277880162,3311611614456890079,8909944683853111100,8907130091775668347,6642235832490125980,8048740690777583638,3485793545625912031,3143798203465552643,229789141123006483,7016996763147640346,16076298356612869621,12685139514231887042,13933061858678453172,16069605857396268828,15727128119421568690,3183465404499931297,153318973049544888,3030409845535855904,16146725527259838906,12767144201288790035,9323907982773012,17474277832237518851,1274766145619201069,3544596793827334926,1373052557415487155,1951378194607686367,12768269088046952881,1216560829052285876,5410143533649699090,1249774328258826043,1518050715830128149,1216537190532833054,1009088122036556320,1153231304340623697,15000945070090246901,13984204689635282958,10321710576259162406,16969981562898370837,3310393335630639585,6175907702456324524,16517852388299979534,7786257304648217522,12817561249359274248,14041943040108631539,17018523326638044429,78168340664703835,4760939360753229328,1302245639571354177,2603715973323279646,306504405719454232,17014070271593626385,88754390863781569,17082450465493090576,13839562622134063360,17658855276080447758,4274226945622482221,18280905694241947729,16069125753659196871,98285276982277074,3538441634015402798,1012992994278387185,3312347906288312065,15781960901736640909,16145686241167343680,15194885521371316242,162693509287002122,366232007895745566,16234351985306033921,216190433171098626,170280421506015248,4471897700935294466,5031579432594929,15194897025428676659,15194967081236774412,16157755323571895742,17430370926295123144,3314051252319421877,4480516195495370526,17853697258030347232,16071030416096685357,17784641458562520290,891496191173131565,1157442765422858256,4017806828197843936,6131337390410494208,5622149157516828497,12794990492920122881,75999403468578589,1005472686887653662,6032610948462379671,4916615456051968782,1034661217070313695,4793277115788627444,9358263525955956959,16347803526402933023,16177244325620158471,1157585492190147089,4470353552965033744,6980661911577570805,5408293596880183302,14920707857269711104,16095688328408330424,16104359841671105762,16009720607414286818,83459825671729378,306264558051403280,17506300026550285023,4552559873285376285,1653629613084308191,17745328271676071761,17582265474717971576,4758986814081269293,17664503408046306015,1216009549107067165,12948265590733144388,16075903095336013843,81311200097344722,13907326824284749840,2572137991268995264,144479448976187195,1009282602651099394,1869802093559087394,16290844425449042655,16320484315346170159,1986614467102460695,1360104688826978645,22766300299616]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w10,w4,w2,w13,w5,w1,w0,w6],[w10,w4,w2,w13,w5,w0,w6],[w4,w2,w13,w5,w1,w0,w42,w6],[w21,w4,w2,w13,w5,w1,w0,w6],[w4,w2,w13,w5,w8,w1,w0,w6],[w43,w4,w2,w13,w5,w1,w0,w6],[w4,w2,w13,w5,w23,w1,w0],[w4,w2,w13,w5,w1,w31,w0],[w106,w4,w2,w13,w5,w1,w0],[w4,w2,w13,w5,w11,w1,w0],[w4,w13,w5,w11,w1,w0],[w12,w4,w13,w5,w1,w0],[w150,w4,w2,w13,w5,w1,w0],[w4,w2,w13,w5,w26,w0],[w10,w4,w2,w13,w5,w1,w0],[w10,w4,w2,w13,w5,w0],[w4,w2,w13,w24,w5,w1,w0],[w4,w2,w13,w5,w1,w0,w42],[w73,w4,w2,w13,w5,w1,w0],[w21,w4,w2,w13,w5,w1,w0],[w4,w2,w13,w5,w8,w1,w0],[w43,w4,w2,w13,w5,w1,w0],[w19,w2,w13,w3,w8,w1,w0,w6],[w19,w2,w13,w3,w1,w0,w6],[w44,w4,w2,w13,w8,w1,w0,w6],[w4,w121,w13,w3,w1,w0,w6],[w4,w13,w3,w1,w52,w0,w6],[w72,w2,w13,w3,w1,w0,w6],[w128,w4,w2,w13,w3,w1,w0,w6],[w4,w2,w154,w3,w1,w0,w6],[w4,w2,w13,w3,w51,w1,w0,w6],[w234,w2,w3,w1,w160,w0,w6],[w4,w2,w3,w1,w227,w160,w0,w6],[w4,w2,w3,w1,w227,w0,w6],[w178,w4,w2,w3,w1,w160,w0,w6],[w178,w4,w2,w3,w1,w0,w6],[w4,w2,w3,w1,w160,w31,w0,w6],[w72,w114,w2,w3,w1,w0,w6],[w406,w4,w2,w3,w1,w0,w6],[w25,w2,w16,w3,w1,w0,w6],[w25,w2,w3,w1,w39,w0,w6],[w134,w25,w2,w3,w1,w0,w6],[w25,w14,w2,w3,w1,w0,w6],[w25,w2,w24,w3,w1,w0,w6],[w25,w117,w2,w3,w1,w0,w6],[w25,w2,w9,w5,w1,w0,w6],[w25,w2,w9,w5,w1,w0],[w25,w2,w3,w23,w1,w0,w6],[w48,w25,w2,w3,w1,w0,w6],[w4,w2,w16,w3,w224,w1,w0,w6],[w4,w2,w9,w5,w224,w1,w0],[w4,w2,w9,w3,w368,w1,w0,w6],[w4,w2,w333,w9,w3,w1,w0,w6],[w14,w209,w4,w2,w3,w1,w0,w6],[w209,w4,w2,w9,w5,w1,w0],[w44,w4,w2,w9,w1,w0,w6],[w4,w2,w16,w3,w39,w0,w6],[w4,w2,w16,w9,w5,w1,w0],[w4,w2,w24,w3,w1,w39,w0,w6],[w4,w2,w9,w5,w1,w39,w0,w6],[w4,w2,w9,w5,w1,w39,w0],[w4,w2,w80,w9,w1,w0,w6],[w134,w14,w4,w2,w3,w0,w6],[w134,w4,w2,w9,w5,w1,w0],[w4,w59,w9,w3,w1,w0,w6],[w14,w4,w2,w24,w3,w1,w0,w6],[w14,w4,w2,w9,w5,w1,w0,w6],[w14,w4,w2,w9,w5,w1,w0],[w14,w4,w2,w59,w3,w1,w0,w6],[w14,w4,w59,w3,w1,w0,w6],[w14,w4,w130,w3,w1,w0,w6],[w421,w4,w2,w3,w1,w0,w6],[w14,w4,w2,w3,w156,w1,w0,w6],[w4,w2,w3,w156,w1,w0,w6],[w14,w4,w2,w5,w1,w0,w6],[w14,w4,w2,w5,w1,w0],[w14,w4,w2,w3,w8,w1,w0,w6],[w14,w4,w2,w3,w8,w0,w6],[w28,w14,w4,w2,w3,w0,w6],[w14,w4,w2,w3,w23,w1,w0,w6],[w14,w4,w2,w3,w23,w0,w6],[w48,w14,w4,w2,w3,w0,w6],[w14,w4,w2,w3,w1,w31,w0,w6],[w4,w9,w3,w56,w1,w0,w6],[w30,w4,w2,w9,w3,w1,w0,w6],[w117,w4,w2,w24,w3,w1,w0],[w4,w2,w24,w9,w5,w1,w0],[w53,w2,w24,w3,w1,w0,w6],[w4,w24,w3,w56,w1,w0,w6],[w103,w4,w24,w3,w1,w0,w6],[w4,w2,w24,w3,w1,w172,w0,w6],[w30,w4,w2,w24,w3,w1,w0,w6],[w30,w4,w2,w3,w1,w0,w6],[w21,w4,w2,w24,w3,w1,w0,w6],[w21,w4,w2,w24,w3,w1,w6],[w4,w2,w24,w3,w8,w1,w0,w6],[w28,w4,w2,w24,w3,w1,w0,w6],[w117,w4,w2,w9,w5,w1,w0],[w4,w2,w335,w3,w1,w0,w6],[w117,w4,w2,w3,w8,w1,w0,w6],[w28,w117,w4,w2,w3,w1,w0,w6],[w117,w4,w2,w3,w1,w31,w0],[w4,w9,w5,w11,w1,w0,w6],[w12,w4,w9,w5,w1,w0,w6],[w4,w2,w9,w5,w1,w26,w0,w6],[w10,w4,w2,w9,w5,w1,w0,w6],[w4,w2,w9,w5,w1,w42,w6],[w21,w4,w2,w9,w5,w1,w0,w6],[w21,w4,w2,w9,w5,w1,w6],[w4,w2,w9,w5,w8,w1,w0,w6],[w28,w4,w2,w9,w5,w1,w0,w6],[w4,w2,w9,w5,w23,w1,w0],[w48,w4,w2,w9,w5,w1,w0],[w4,w2,w9,w5,w1,w31,w0],[w4,w2,w9,w5,w11,w1,w0],[w4,w9,w5,w11,w1,w0],[w12,w4,w9,w5,w1,w0],[w150,w4,w2,w9,w5,w1,w0],[w4,w2,w9,w5,w355,w1,w0],[w4,w2,w15,w9,w5,w1,w0],[w4,w2,w9,w5,w1,w26,w0],[w57,w4,w2,w9,w5,w1,w0],[w10,w4,w2,w9,w5,w1,w0],[w4,w2,w9,w5,w1,w42],[w21,w4,w2,w9,w5,w1,w0],[w21,w4,w2,w9,w5,w1],[w4,w2,w9,w5,w8,w1,w0],[w28,w4,w2,w9,w5,w1,w0],[w44,w4,w2,w9,w8,w1,w0,w6],[w4,w9,w3,w1,w52,w0,w6],[w77,w4,w2,w9,w3,w1,w0,w6],[w4,w2,w3,w361,w1,w0,w6],[w4,w2,w123,w3,w1,w0,w6],[w4,w2,w9,w3,w85,w1,w0,w6],[w4,w2,w3,w373,w225,w1,w0,w6],[w4,w2,w3,w373,w1,w0,w6],[w239,w4,w2,w3,w225,w1,w0,w6],[w239,w4,w2,w3,w1,w0,w6],[w4,w2,w3,w225,w23,w1,w0,w6],[w409,w4,w2,w3,w1,w0,w6],[w4,w15,w3,w11,w1,w0,w6],[w10,w4,w3,w11,w1,w0,w6],[w4,w24,w3,w11,w1,w0,w6],[w21,w4,w3,w11,w1,w0,w6],[w4,w5,w3,w11,w8,w1,w0,w6],[w43,w4,w5,w3,w11,w1,w0,w6],[w4,w5,w3,w11,w23,w1,w0],[w48,w4,w5,w3,w11,w1,w0],[w4,w5,w3,w11,w1,w31,w0],[w106,w4,w5,w3,w11,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1162) (nx := stop_x_6) (decHints stop_P 4322 [21178801627016693,11165462943706252801,434864403902371409,1215989619667963905,78302904358662502,5404386566670928715,3311572014680895563,1292302139780113887,2302147619364883275,1536047440029070513,16073349278000524021,3683383959042785283,1306046100102189280,17382576596360409345,77038209706561597,230017956031172620,63332973061942769,13851688257521320927,1370183975993151504,4272530678349828352,2139591435963445723,2112405769638096926,1432303975666917855,865166169030713360,16168450690605441197,1153217114527514097,2106290698756273073,11100796635131624192,8863430593719410911,4463085236266271153,16069130249167278192,16071099526601900258,17415487867026536707,14772896445338796093,16073069851637202416,12948304148512505875,11592049567439380499,4468612763105234426,4465284246368608283,17379740542853574673,2234131851832738109,4463090183482453509,2158268842904498513,1153203052062236746,2157757613521311200,143561050845742426,7016899655221301983,1431958949387456992,4463089084327992840,6124994534630480785,9081794380117221855,17573063875827392587,1005816474871312701,7353555618185999802,7931928975898697744,7282602142849766367,11592188534994898417,11546655765888114171,432663589125611264,74541249339654166,1420064442108994271,17418502461904135135,16213241387088396336,16076937186056929537,17448034644935971554,15785639022620127805,18087546392181323022,15809379668575924541,1612529464122388955,12700782059193217499,4463279452328091917,4463367260244808018,16096496123706990896,1279288218077566755,18283966745307099443,16130629692903770637,27075680194529571,2584785334944251313,11664263721353326874,7211353445116791241,1613382541571389027,4466202896930550235,16068942216291177922,14186422715574783747,10465786994363538948,16505044888210980336,988224430560828161,1012661049448329548,2161749669642612965,989687867385950211,3737799971730891278,2698262850936389104,3311628401795541032,18298933792700969855,1514122022242075197,14411585312941679616,865825549612760067,8935390416363315248,1157953612638453776,17365900916692094992,9327540022978543677,8954305808565998027,1226068843998286641,2603148705771094065,2166372691821728801,278992348191670363,16073447142848209171,8971877012511532035,2604379782927696596,15142014486861569838,1492014442873746354,580031120567181604,1246107521065685009,2469293363258323891,4901042573659871236,1491220667045228816,1369940065322810187,12745691724679037876,1282151586695300117,4612829514840424996,5900046718526882880,1519316031247992097,5022939871181857075,8391351279483534149,3681486472878952789,1517175516678798097,6581090843646615853,5149216260981372251,12745524595460740215,1289636102705200629,1693776983178670385,2167100257737186839,1473100462656074771,3687906328157704513,3678903308247053377,16226824865712259393,1382907665533112626,1381228165035668147,8156778873244824243,16102396027353528155,1347481648206649395,12779864708724495025,1816040338453904885,3737753575055045599,1734766854233338555,1388255811185242488,3321149724710461745,7787601243866874899,13057401749293489928,11941595225861981621,6561750962961059338,10786135623994847473,15221592464202055683,1023406736234559596,2248386221694104840,16216909284126079825,12948148961738092546,4463315268053041414,4612038825362915571,919542525475402465,19104018850337040,1237104216876515600,1383694786411683605,14068664764281499451,16216905574044929552,70982266345426946,15329355999812985313,5765552347926238398,13020715850224633269,72340087017365524,12683055602191318512,3316836327454083333,76562422042988036,6561844910209883995,13050873459717987152,1157508748188266507,1157054917056446688,1216046932201308432,16192705133680834574,991600188109926402,795736058364954032,818348174672778672,4890728139687157003,1383051312368648454,16073728889423044831,240152124566386499,650125511357328219,10592481810023964432,16094558754153280859,3737712470745896243,8376126051399777791,14042201845231504731,17703949220674732303,4890628271636198461,1011158565114863372,12686009989933498379,6583106235181413808,16070318954492412895,6043590172936089939,6565694127368971699,6576730939122365152,455953544498962523,1171538466960246192,4904069524942229896,16133087870808600848,4684171588603556947,578062925931196994,6918035902737420305,16070318946707624161,15400341589213119827,16865409218683188028,10754021257859281375,1264436107639673823,6043766094954749696,6043567697849212701,6150610653658103295,6563220189937074267,12782305751765171696,17018525077668689332,674232684990415583,6579764921261295029,17317662040024288757,17682221771935135293,17348673930153453117,10826072998094534205,16094558248152753119,6561010044903488355,385994414807727600,6576382207311266527,6575256834114522635,6178767024736809615,13059864632651355569,6557540149138121695,16144003560982819552,1036918377466059601,17300364599688892576,15515990492267468093,12817027996318765852,1017342783579488533,4463314535176106975,14768729259021111351,216648527308381968,13910229536645012305,12790470392163697030,3319347969466121232,1153169200705036555,8349411352107119583,6582870755384562454,16225083776765899489,320845287011330865,3961669563650449,16225081861579633631,2391713848117968368,8349416696179667251,1834054769386135063,1736256488182324755,419082409295863611,7718631114228569025,8349413889696863697,17294070213153602343,16078391758714681149,14356895950402996339,1978170570738070495,6980860968402428481,16662739179137130240,16126817686093803999,17380300331560071299,3124154289278399296,6778675969793275489,4515867093318466,4463124066840338182,17294020623765082327,2166256366762661949,13092273161385279760,2598958608723041045,2158667739163280108,306260236568658139,12687182125168529409,1219353464030867476,4689377586887111483,12731923755219226132,16216070361059548403,1958530484524750288,6706307015155325201,112600510626468189,12824877296396656905,11906937839449674675,12774528448629760256,2219923935436210463,3463290883281981771,5205581932849609648,1383134170512142667,3536223876195365188,16085471592038251283,100792415887962305,16225168949394977043,12744971103596582497,1622385736686698816,105902699018130225,1391859934078910723,4463466358009417531,4463596419518369928,3319154093843537877,4468420793706943251,1204781005629046257,17659115782244720656,6043550324751400987,1421751085107842575,1445708330412749099,3531717180718519316,1166451287517119505,6010927874489138067,115130657388850003,7752587680208230657,12779946266405746361,4464143514501772981,7710417914882547766,4259013212913742699,4281537533236949983,4281581202490211179,8867935098925854943,4463467419636142513,4464424986145447689,4509338938820653332,17776052142409858545,17767790529291045181,17502879947070077245,11027789225359284541,16163974938784434576,16085497833006928018,4251674110275426355,5484821064143813627,6714287677767356731,1216066723581779712,10655456511239361503,18416308623671032605,1517989058886699581,1949515140090165523,1347439586639347968,16171083832181520049,1013316942173179920,12769131195180577067,16214559607890776754,12779831121813770928,6557263751507815954,4255359936526101297,1178322359602758111,1016568727158710297,3537875543748829483,16247366735213039915,4512824671223282,16092769089161744609,13020715940418946753,35185473432186900,1084805662073811035,11808167347414394377,13420147310307836682,9502331342520619232,14573067863626481931,1155104994326586335,1288194686192714000,4464680573731811600,12904132807726642154,11808175440094255973,4464106127667098431,17357027024156286883,7895900627131185469,16075830727218688331,1962995905050184291,16080967455189677023,3653284798420169904,10655341989258715947,3128249790015725412,4551831997141560115,3653193159469830837,3654032649395057331,1153681348858654763,1241654223534546739,1004551976181412063,14538386789429357403,12878552843456953849,4465832361590664034,17488342338740860598,12877396480619137853,16603432563882266099,4464771658706135825,1419397130711070331,1275431232115629883,4263566528419640875,4464871795426696289,5349697011801768202,12987802107086187281,1005765826250236257,17488941158241647371,16111977242982812429,3310903180919505315,5484831619482331948,60303799232715611,11808431891942161905,231007251985022457,194500013422818062,771205172721391934,12191602716642817,409831049544766431,17488238073627960287,16081574716415957821,9710078586575132336,4463068197327409793,12685283421685121303,4972221963888037904,8349474942874554369,7927941885842701810,4760918436172283377,4467885336879387201,51859501042699777,17366851990457763122,1216817094113740861,1189372733739508001,16226470766860894480,9241985888567377969,1442349249157136641,12908179867195814160,15997949241646596352,4258218392114377185,1202849288260862431,1009054029038990303,4505284972919656,16198108588734288280,13126864487893262768,75693945013559572,16085476987255370000,18103896354580009169,1572004076885766145,9684643237329591566,14114000210455756824,14114159601670029585,4494892484918058482,7016899107439602529,1953173319384817468,12771150787687527953,11795222130526720433,1013556280534365105,1013329368333749769,10489335491303575564,265725669615014368,17357032255901995018,17323955817800551485,1360120619276000317,12757308034121814256,16085475524601343251,1157865875706877137,1160434326122324235,10496498685385629454,12761812163605041275,1227514439466359315,4463068858669450207,872306443493159340,12806845294550888929,6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w4,w3,w11,w8,w1,w0,w6],[w12,w4,w15,w3,w1,w0,w6],[w12,w10,w4,w3,w1,w0,w6],[w12,w4,w24,w3,w1,w0,w6],[w12,w4,w3,w1,w0,w42,w6],[w73,w12,w4,w3,w1,w0,w6],[w12,w21,w4,w3,w1,w0,w6],[w12,w4,w5,w3,w8,w1,w0,w6],[w43,w12,w4,w5,w3,w1,w0,w6],[w12,w4,w5,w3,w23,w1,w0],[w12,w4,w5,w3,w1,w31,w0],[w106,w12,w4,w5,w3,w1,w0],[w12,w4,w3,w8,w1,w0,w6],[w43,w12,w4,w3,w1,w0,w6],[w12,w4,w3,w23,w1,w0],[w17,w4,w2,w5,w3,w1,w0,w6],[w4,w2,w15,w3,w26,w0,w6],[w4,w2,w15,w3,w1,w0,w42,w6],[w21,w4,w2,w15,w3,w1,w0,w6],[w4,w2,w24,w3,w1,w26,w0,w6],[w73,w4,w2,w3,w1,w26,w0,w6],[w4,w2,w5,w3,w8,w26,w0,w6],[w4,w2,w5,w3,w23,w26,w0],[w4,w2,w5,w3,w1,w162,w0,w6],[w4,w2,w5,w3,w1,w26,w31,w0],[w106,w4,w2,w5,w3,w1,w26,w0],[w4,w2,w5,w3,w1,w100,w0,w6],[w57,w10,w4,w2,w3,w0,w6],[w57,w4,w2,w3,w1,w0,w42,w6],[w57,w21,w4,w2,w3,w1,w0,w6],[w34,w2,w5,w3,w1,w0,w6],[w4,w2,w5,w3,w32,w1,w0,w6],[w10,w4,w2,w24,w3,w1,w0,w6],[w73,w10,w4,w2,w3,w1,w0,w6],[w10,w4,w2,w5,w3,w8,w0,w6],[w28,w10,w4,w2,w5,w3,w0,w6],[w10,w4,w2,w5,w3,w23,w1,w0],[w10,w4,w2,w5,w3,w23,w0],[w48,w10,w4,w2,w5,w3,w0],[w10,w4,w2,w5,w3,w1,w31,w0],[w106,w10,w4,w2,w5,w3,w1,w0],[w10,w34,w2,w3,w1,w0,w6],[w63,w4,w2,w3,w1,w0,w6],[w10,w4,w2,w3,w1,w0,w146,w6],[w10,w4,w2,w3,w32,w1,w0,w6],[w4,w2,w3,w32,w1,w0,w6],[w10,w4,w2,w3,w8,w1,w0,w6],[w10,w4,w2,w3,w8,w0,w6],[w43,w10,w4,w2,w3,w1,w0,w6],[w28,w10,w4,w2,w3,w0,w6],[w53,w2,w5,w3,w1,w0,w6],[w30,w4,w2,w5,w3,w1,w0,w6],[w4,w2,w24,w3,w1,w42,w6],[w4,w2,w5,w3,w81,w1,w0,w6],[w4,w2,w5,w3,w23,w1,w0,w42],[w48,w4,w2,w5,w3,w1,w0,w42],[w4,w2,w5,w3,w1,w31,w42],[w4,w2,w5,w3,w271,w0,w6],[w4,w2,w5,w3,w27,w1,w0,w6],[w4,w2,w5,w3,w27,w0,w6],[w73,w21,w4,w2,w3,w1,w6],[w37,w2,w5,w3,w1,w0,w6],[w4,w2,w35,w5,w3,w1,w0,w6],[w21,w4,w2,w5,w3,w23,w1,w0],[w48,w21,w4,w2,w5,w3,w1,w0],[w21,w4,w2,w5,w3,w1,w31,w0],[w21,w4,w2,w5,w3,w1,w31],[w106,w21,w4,w2,w5,w3,w1],[w21,w37,w2,w3,w1,w0,w6],[w21,w4,w2,w3,w1,w195,w0,w6],[w21,w4,w2,w35,w3,w1,w0,w6],[w4,w2,w35,w3,w1,w0,w6],[w21,w4,w2,w3,w8,w1,w0,w6],[w28,w21,w4,w2,w3,w1,w0,w6],[w19,w2,w5,w3,w8,w1,w0,w6],[w19,w2,w5,w3,w1,w0,w6],[w4,w2,w122,w3,w8,w1,w0,w6],[w4,w2,w3,w8,w1,w29,w0,w6],[w4,w2,w3,w1,w29,w0,w6],[w58,w4,w2,w3,w8,w1,w0,w6],[w58,w4,w2,w3,w1,w0,w6],[w63,w4,w2,w3,w8,w1,w0,w6],[w4,w2,w16,w5,w8,w1,w0,w6],[w4,w2,w5,w3,w40,w8,w1,w0],[w4,w2,w5,w3,w40,w1,w0],[w38,w4,w2,w5,w3,w8,w1,w0],[w38,w4,w2,w5,w3,w1,w0],[w4,w2,w5,w3,w8,w23,w1,w0],[w4,w2,w5,w3,w8,w1,w31,w0],[w4,w2,w354,w3,w1,w0,w6],[w299,w4,w2,w3,w1,w0,w6],[w4,w2,w188,w5,w1,w0,w6],[w4,w2,w5,w3,w1,w0,w388],[w4,w2,w3,w168,w1,w0,w6],[w4,w2,w126,w3,w1,w0,w6],[w4,w2,w142,w5,w1,w0,w6],[w4,w2,w5,w3,w1,w0,w173],[w43,w4,w2,w5,w3,w23,w1,w0],[w184,w2,w5,w3,w1,w0,w6],[w4,w2,w3,w143,w1,w0,w6],[w4,w2,w187,w3,w1,w0,w6],[w4,w2,w80,w5,w1,w0,w6],[w4,w2,w5,w3,w1,w171,w0],[w28,w4,w2,w5,w3,w1,w31,w0],[w4,w5,w3,w23,w1,w52,w0],[w4,w5,w3,w1,w52,w0],[w66,w4,w5,w3,w23,w1,w0],[w62,w4,w2,w5,w1,w0],[w77,w4,w2,w5,w3,w1,w0],[w4,w2,w109,w5,w1,w0],[w4,w2,w5,w3,w85,w1,w0],[w72,w2,w5,w3,w1,w31,w0],[w72,w2,w5,w3,w1,w0],[w93,w4,w2,w5,w1,w0],[w128,w4,w2,w5,w3,w1,w0],[w4,w2,w132,w5,w1,w0],[w4,w2,w5,w3,w51,w1,w0],[w4,w2,w15,w5,w3,w11,w1,w0],[w4,w2,w24,w5,w3,w11,w1,w0],[w4,w2,w5,w3,w144,w1,w0],[w4,w2,w5,w3,w170,w1,w0],[w4,w2,w5,w3,w11,w8,w1,w0],[w4,w15,w5,w3,w11,w1,w0],[w4,w5,w3,w11,w1,w26,w0],[w57,w4,w5,w3,w11,w1,w0],[w10,w4,w5,w3,w11,w1,w0],[w4,w24,w5,w3,w11,w1,w0],[w4,w5,w3,w11,w1,w0,w42],[w73,w4,w5,w3,w11,w1,w0],[w21,w4,w5,w3,w11,w1,w0],[w4,w5,w167,w11,w1,w0],[w4,w5,w3,w144,w11,w1,w0],[w116,w4,w5,w3,w11,w1,w0],[w4,w5,w3,w170,w11,w1,w0],[w277,w4,w5,w3,w11,w1,w0],[w4,w5,w3,w11,w8,w1,w0],[w4,w5,w3,w11,w1,w0,w197],[w43,w4,w5,w3,w11,w1,w0],[w28,w4,w5,w3,w11,w1,w0],[w12,w4,w15,w5,w3,w1,w0],[w12,w4,w15,w3,w1,w0],[w12,w10,w4,w5,w3,w1,w0],[w12,w10,w4,w3,w1,w0],[w12,w4,w24,w5,w3,w1,w0],[w12,w4,w5,w3,w1,w0,w42],[w73,w12,w4,w5,w3,w1,w0],[w12,w21,w4,w5,w3,w1,w0],[w12,w4,w5,w3,w8,w1,w0],[w43,w12,w4,w5,w3,w1,w0],[w4,w2,w166,w5,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1162) (nx := stop_x_6) (decHints stop_P 4350 [14042425997786529976,796161798780870838,1153115774803214520,14114030285277240076,1432210728974748428,1492012390059061922,2165602358911893761,1492012187771809281,7981468868925631456,16211900889615569888,2107111581930044919,4463077069940599910,12734476218196040,7371616274133892593,797998261896336351,12857000619228140012,16068858948202864115,14898155219687184339,12664035179245987358,7017165768998384290,434830319013597211,27410803697767391,2284415455777109531,18074034993140472354,12784588198334545213,2216019485290078131,11965543745360781548,15266921678422987743,15266921681402593565,1634575728564313598,801559468549469793,7017112955156422459,1274995105222966768,12804032903893869535,76003456474614545,2572137991728132382,16148168695612748977,17410139840808087580,1157671717261344061,121897226500918032,4251663284273483803,16261686761992633841,18090978399161761264,352370447357300961,12689754371998618577,16216900492297179153,16068868638413753857,18103092887479326691,1089784116825420001,17934423530483546908,3157550065525104189,4980448607319520,2164793118085472507,1953173421867008482,1130931476882406913,2440984180420182270,12754685489723858718,4560788490570516,4466361229536784435,17357363543571423196,72599781936057917,6776760611727728385,16419930860018441227,2251222142195547647,16068950204486713606,1169898931836810227,2292859224640813297,5409350999121858784,1169901626421477632,16091699107517752854,1159382096621405683,10321670350293753904,6174740807568715777,1374753420975553619,16095880543816323086,455157079878798819,4465812367676137296,4463802180760961295,7387740046628229311,16083307755947869151,17500765175570324194,5997936943715115883,2288919099645055459,1153448436713283600,7994979303827567419,18392120362604032016,18353258174615852091,76580555124190525,1211254948520575025,1153174481181631200,72868892876279302,2166235687299137009,432632395398644959,351001515904598286,16146497438290544211,5837523565937692688,351017219896116447,5616235120506634261,16094478839615189104,7157687142168466899,3844109113909502687,2160044327304033891,7783592004318258814,1191206800371107413,969364016455442688,10240619325073417014,17679961423266241894,17365666849376665117,5850006904777994317,16078995596057253087,1503960594744877588,3386990046184611316,17365904819742642929,4702994025603354957,16097397022742877407,4949541688486922260,5616285946864405259,1294660652700222688,16275747305650984159,8714780911818459994,2077314005077848320,5617697355275894886,5616077114180911809,351091723955527889,856210938938786892,9331761004919664958,2167130413637820186,1374757819023225823,1382907580469825294,16073348174160401201,7934446310407401667,806391933363637747,3472293892832416735,17387824887998177027,10378729599729681,3319171964712836867,1374463331218443798,16144014886577582658,2162042294685065239,4463264392054759473,4463418240969802157,1225000136702231039,1382902175759536435,15266942310891065521,16077308822045978907,1014176468556518387,1382907580469355743,3917601800854770481,9693556418452590099,3702857085391986534,3765972408581743583,2656953233120091958,4463174859958907701,3675219058905833244,1523588139331817056,17770201185467648768,17358571867711046221,4256184644568195661,16085498052008227139,6994950456834145505,1607246504161841174,2656945754209574686,1252306421141288556,5617735049312346982,3910266005352216274,2656880665192162091,16137046112273821805,2604378451249335844,3809905569971582175,116139764566847617,7351071916813280784,4849799782160529183,4679296422671025730,17721773720148856307,5616959938941423456,18311055831819371139,10614413554365453611,13561710339119789279,16085130763289316857,10246873271764205108,9936030455171287682,17449182321728237802,15993090646349148493,2176702088484310585,798348766680660802,17432412908557688672,16083565906271085645,4629811763411641412,576726694066254402,6922092099398399592,4962689729853555679,5616048315218083943,12920250860516193924,4765349460489880799,4904422060086888464,17374539638539092288,4822263114770805089,4962690901587742193,4962803257941642746,17308389860470289340,14898211328353154365,13898076899029202206,16074830169551162868,3824986218577206852,5408281032560153265,1225262639518036320,17370178012595621392,5615993894422507984,17708399970898653957,1879372978734611517,1009105478234740255,4878391644652001,1208075066135359531,5616799397759992799,7057529780447342977,16069499737249959413,3103854343855544132,5617889649928387403,2391414705982865796,16147058883665408804,3522470300178650130,136038181097824324,1382942915701900094,1360105642125168864,3751836125033139715,1445094102407394067,1382937151315908320,1731080349571818532,32074296061718544,16083203315661471766,9237220540980015956,3459271389185314945,4689145381111328993,1013362765732196659,16073684487043354132,1239352121070013204,16213808245497860916,1157707683365735921,72917481170490591,87061463054876931,16089954553357867793,11530309215365838464,3593929965781089800,5927372503558336992,5622607656247423455,1613781764203954479,6775683257097736770,72328010564451841,96008195148132654,3543771116453363982,5409914363235603168,74293860317335883,9461483709503766894,5409688330957427680,1166463920442831675,16085479403827692213,16212977214053816817,1490978109372042752,1490988352078475595,11794938487937327435,17428833065911429734,7471858814650356666,16140969167131057673,4463483950055154160,16069318785394282632,73882129169842772,2158263583381107006,1010127027590529471,338140829941039361,5404373510835410096,600350163910045979,5617396459102078133,5475063091526759829,338579301463771909,17365965876465697099,337852995078320461,28713416706118835,13797429079224422,927493017854480667,13020193354790669899,339104044185828852,17428682419947786590,16158036181160157279,17374973085122838005,16515228296241283661,206917448611716912,7016893328058998608,9502583453866020336,1387511160237936139,1458624432838677301,3536220818651354142,3652748269528879921,3833455204575161105,4485014336504308023,12162687781691886609,1581853167659463467,1170356645492163807,16334893061739229531,1166766636948173616,1181314404681068801,3393430515817001267,4401393283796581884,17572783940948974639,2656896400637615894,221538403208945211,10105497996640706819,2323280390488712159,3103740091251647711,12912580079715004691,7714953914563636018,1087306907795440607,1237138784218314419,17704031872925897488,17572782048220882509,16080967454851129111,8939070433503919140,4463826663438494517,13116176138988937132,16109162493398693558,1166500419067648004,6582925915100433904,1237130241037919455,12744923133001270064,4400123105512522937,4377992502144863729,554136465543570741,13863171076721965902,16070548279868132048,6015519834601895780,15543812053149627755,12784320452835653555,6922061929338594263,278949055180925718,7710292639282017237,1004446611224030566,9677662115512475788,17759467874796040364,17559996404494407245,1590017010891276333,4749966036562283,16076074817130913553,3310659954135914928,5617684242408277712,8871537128686618294,6920068910572081632,7713932645903949568,343363187982220032,5616106443446214412,3315177288688185846,7350171464579211009,1585292692515351867,7737493534933016603,17306763549827616246,278966303762473062,1036834926850227705,7859820694500242655,3311187724198010650,7443871275030798593,1592150969403536607,1923282292490452238,12012994324877455583,1635096171081251686,10655352988572185318,7594922752775427604,1418881298666413920,8421567586610650650,14361399818262085914,7714128172842579167,16075230993570292959,18043229058995264432,112695660048213837,7399730249564449126,1590305104898736351,6430561289178670699,7354771889238479839,16085630514344126113,1434699611835968448,6934964046170297878,1655140968494396950,5618161054545104374,7726010881781773864,16077193417909210219,17348259587515130642,899448412218351677,7350098952228953868,13114588521487959263,10439362149594367670,7714111665709379808,11822757287622626800,17428974873256944096,8896946758683232573,5617882564304545456,10496319990916660104,17887724536774475009,18231661437973344272,325630792693439501,13237900430965892784,482184852808120934,7744902286080568073,13280542114783817835,13815538110587241695,13898073531842279015,15604756825367439038,7727025007347687334,15353579859038117227,16138734983907950785,17737794307355512980,16084691777186940493,1174645602011519168,13898091124059016688,5210093851206303224,7714105302144601590,16162076561732186219,17356990671872196624,6919411853556734285,1890170028789991088,10727317785012801894,5617878480061904566,1006192433938000761,7740280436314303371,13066579238458335,9893838836142375019,11046750308303638624,2091562001514938464,14156184848753365727,1010688725868285440,1153218805985501291,3311185018999618363,16077763813847400561,10727293997139630740,1156744365282221851,4268035724664501984,742517517747969537,337835398060418271,16074091298003963376,490342139164492708,5620411383670335006,18113498455019487306,11885780526484311542,13352592441873076959,466771232127054048,16072383756166577648,17772596961929463972,5617361248126820260,839041079723385017,3313048045750996830,17573082295917620385,12817466975632546109,17371468383191815123,11880235988914778416,17429406843820814621,16240519351734718013,15077222656789597680,4280124968678743651,17358596660637523814,1593873908335259965,436748966663618998,12770826959076782305,17369822010638540307,13813584669240658765,5616237204486549782,6988210098077229434,5620411383670345312,27303485511886379,17424672629101671647,12781617703624818989,4467451941735185919,13814757260743696650,5426274257695608307,12744953916432954591,338558402953940476,11880223846235660641,17645205792031563532,18086732278770178621,12948904124316601840,10037944106078004767,16139769795992346875,12752837367761452464,3316266833301147151,13840371011510853755,5854099935793824569,2732144705396480]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w4,w2,w262,w5,w3,w1,w0],[w150,w4,w2,w5,w3,w8,w1,w0],[w4,w2,w15,w5,w3,w70,w1,w0],[w4,w15,w5,w3,w70,w1,w0],[w4,w5,w3,w70,w1,w0],[w89,w4,w15,w5,w3,w1,w0],[w62,w4,w2,w15,w5,w1,w0],[w10,w4,w2,w15,w5,w3,w1,w0],[w10,w4,w2,w15,w5,w3,w0],[w4,w2,w122,w5,w3,w1,w0],[w4,w2,w15,w5,w3,w1,w0,w88],[w17,w4,w2,w15,w5,w3,w1,w0],[w17,w4,w2,w5,w3,w1,w0],[w4,w2,w15,w5,w3,w26,w0],[w4,w2,w15,w5,w3,w1,w0,w42],[w21,w4,w2,w15,w5,w3,w1,w0],[w4,w2,w15,w5,w3,w8,w1,w0],[w43,w4,w2,w15,w5,w3,w1,w0],[w4,w2,w24,w5,w3,w1,w26,w0],[w73,w4,w2,w5,w3,w1,w26,w0],[w4,w2,w5,w3,w8,w26,w0],[w4,w2,w5,w3,w1,w162,w0],[w4,w261,w5,w3,w1,w0],[w4,w2,w5,w3,w1,w100,w0],[w57,w10,w4,w2,w5,w3,w0],[w57,w4,w2,w5,w3,w1,w0,w42],[w57,w21,w4,w2,w5,w3,w1,w0],[w10,w34,w2,w5,w3,w1,w0],[w34,w2,w5,w3,w1,w0],[w63,w4,w2,w5,w3,w1,w0],[w10,w4,w2,w5,w3,w1,w0,w146],[w10,w4,w2,w5,w3,w32,w1,w0],[w4,w2,w5,w3,w32,w1,w0],[w10,w4,w2,w24,w5,w3,w1,w0],[w73,w10,w4,w2,w5,w3,w1,w0],[w10,w4,w2,w5,w3,w8,w1,w0],[w10,w4,w2,w5,w3,w8,w0],[w43,w10,w4,w2,w5,w3,w1,w0],[w28,w10,w4,w2,w5,w3,w0],[w53,w2,w24,w5,w3,w1,w0],[w53,w2,w5,w3,w1,w0],[w4,w2,w24,w5,w3,w56,w1,w0],[w4,w24,w5,w3,w56,w1,w0],[w4,w5,w3,w56,w1,w0],[w103,w4,w24,w5,w3,w1,w0],[w93,w4,w2,w24,w5,w1,w0],[w4,w2,w24,w5,w3,w1,w172,w0],[w30,w4,w2,w24,w5,w3,w1,w0],[w30,w4,w2,w5,w3,w1,w0],[w21,w4,w2,w24,w5,w3,w1,w0],[w21,w4,w2,w24,w5,w3,w1],[w4,w2,w24,w5,w3,w1,w42],[w4,w2,w24,w5,w3,w8,w1,w0],[w28,w4,w2,w24,w5,w3,w1,w0],[w4,w2,w5,w3,w81,w1,w0],[w4,w260,w5,w3,w1,w0],[w4,w2,w5,w3,w271,w0],[w4,w2,w5,w3,w27,w1,w0],[w4,w2,w5,w3,w27,w0],[w73,w21,w4,w2,w5,w3,w1],[w21,w37,w2,w5,w3,w1,w0],[w37,w2,w5,w3,w1,w0],[w21,w4,w2,w5,w3,w1,w195,w0],[w21,w4,w2,w35,w5,w3,w1,w0],[w4,w2,w35,w5,w3,w1,w0],[w21,w4,w2,w5,w3,w8,w1,w0],[w28,w21,w4,w2,w5,w3,w1,w0],[w19,w2,w5,w3,w8,w1,w0],[w19,w2,w5,w3,w1,w0],[w4,w2,w5,w3,w8,w1,w111,w0],[w151,w4,w2,w5,w3,w8,w1,w0],[w4,w2,w122,w5,w3,w8,w1,w0],[w4,w2,w5,w3,w8,w1,w29,w0],[w4,w2,w5,w3,w1,w29,w0],[w58,w4,w2,w5,w3,w8,w1,w0],[w58,w4,w2,w5,w3,w1,w0],[w63,w4,w2,w5,w3,w8,w1,w0],[w4,w2,w16,w5,w8,w1,w0],[w4,w2,w354,w5,w3,w1,w0],[w299,w4,w2,w5,w3,w1,w0],[w4,w2,w188,w5,w1,w0],[w4,w121,w5,w3,w1,w0],[w4,w2,w5,w3,w168,w1,w0],[w4,w2,w126,w5,w3,w1,w0],[w4,w2,w142,w5,w1,w0],[w184,w2,w5,w3,w1,w0],[w4,w2,w5,w3,w143,w1,w0],[w4,w2,w187,w5,w3,w1,w0],[w4,w2,w80,w5,w1,w0],[w65,w19,w2,w3,w8,w1,w0],[w65,w19,w2,w3,w1,w0],[w65,w184,w2,w3,w1,w0],[w19,w131,w2,w3,w8,w1,w0,w6],[w19,w131,w2,w3,w1,w0,w6],[w19,w107,w2,w3,w8,w1,w0,w6],[w19,w107,w2,w3,w1,w0,w6],[w19,w2,w16,w3,w8,w1,w0,w6],[w19,w2,w16,w3,w1,w0,w6],[w19,w44,w2,w3,w8,w1,w0,w6],[w19,w44,w2,w3,w1,w0,w6],[w19,w2,w3,w40,w8,w1,w0,w6],[w19,w2,w3,w40,w1,w0,w6],[w19,w38,w2,w3,w8,w1,w0,w6],[w19,w38,w2,w3,w1,w0,w6],[w19,w2,w3,w8,w23,w1,w0,w6],[w19,w2,w3,w23,w1,w0,w6],[w210,w4,w2,w3,w8,w1,w0],[w4,w131,w3,w8,w1,w111,w0,w6],[w4,w131,w3,w1,w111,w0,w6],[w4,w2,w16,w3,w1,w111,w0,w6],[w44,w4,w2,w3,w1,w111,w0,w6],[w4,w2,w349,w3,w8,w1,w0,w6],[w107,w151,w4,w3,w8,w1,w0,w6],[w107,w151,w4,w3,w1,w0,w6],[w4,w329,w2,w3,w8,w1,w0,w6],[w151,w4,w2,w16,w3,w1,w0,w6],[w44,w151,w4,w2,w3,w1,w0,w6],[w164,w2,w16,w3,w8,w1,w0,w6],[w44,w4,w2,w16,w8,w1,w0,w6],[w14,w4,w2,w16,w3,w8,w0,w6],[w181,w4,w2,w3,w8,w1,w0,w6],[w4,w2,w3,w8,w1,w194,w0,w6],[w44,w4,w2,w468,w3,w1,w0,w6],[w4,w2,w3,w1,w194,w0,w6],[w163,w2,w3,w40,w8,w1,w0,w6],[w4,w3,w40,w8,w1,w145,w0,w6],[w4,w3,w8,w1,w145,w0,w6],[w113,w4,w3,w40,w8,w1,w0,w6],[w113,w4,w3,w8,w1,w0,w6],[w115,w4,w2,w3,w8,w1,w0,w6],[w38,w4,w2,w3,w40,w8,w1,w0],[w38,w4,w2,w3,w40,w1,w0],[w163,w2,w3,w40,w1,w0,w6],[w4,w3,w40,w1,w145,w0,w6],[w113,w4,w3,w40,w1,w0,w6],[w115,w4,w2,w3,w1,w0,w6],[w4,w2,w124,w3,w8,w1,w0,w6],[w38,w4,w2,w3,w8,w23,w1,w0],[w38,w4,w2,w3,w8,w1,w31,w0],[w4,w2,w124,w3,w1,w0,w6],[w38,w4,w2,w3,w23,w1,w0],[w38,w4,w2,w3,w1,w31,w0],[w4,w3,w8,w1,w52,w0,w6],[w66,w4,w3,w8,w1,w0,w6],[w33,w4,w121,w3,w1,w0,w6],[w427,w4,w2,w3,w1,w0,w6],[w33,w4,w2,w3,w1,w0,w173,w6],[w4,w2,w3,w23,w1,w0,w173],[w43,w66,w4,w3,w1,w0,w6],[w4,w2,w3,w1,w171,w31,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1162) (nx := stop_x_6) (decHints stop_P 3829 [483773208075791187,7135504698408678918,43927717277275824,1857193745131901291,1493100966527098731,2135754834790957468,341744775324369174,157049506308882702,17396022247382847744,17370384922440739661,78357666579214817,16085630470572108304,12802066542269279156,12781604282417678695,17356976515287023879,8926679889449185761,12739361691975267840,4268025825422151686,93169317376291761,2162268016117239281,5616352734176350209,1490810171054313979,1154242022388469772,16073563532410806091,72837007407059396,1360102897245425158,10727310498611131318,5616270545064560155,12766318808690385212,16213248591917100531,4463617321308639473,17424694007537988087,16130572212370595792,1437456495398482596,8227496059950986497,17556403449115620575,5616848638331264077,7350634819567543644,16070164517806433024,16073753820769814724,3313458415808674244,10727475691242315650,14861312267879198202,1424509519449617119,11808190578899693041,14186211617632042486,72517387283156479,16073862599326499118,16112859192419687876,77358201909935252,11268029172191940085,15339068475943261407,7001712792037547861,1645186038629576991,16074316775047880449,16083673712100907220,476622851979210964,14704724808593503199,5619319014451044102,5617496240588906445,5617609612785419229,17294138202033152198,11808189762645257549,3523278487694925577,6711171716064797919,16579456994366022879,16081799917456002560,2185899576327539363,720855254993674975,16193323532109832494,2185005465294923061,5426291526945747679,1009112062701657856,4464158737572357343,2111614890281263050,16491902580398493920,16145742073802262099,5616029278150856720,7121562106443652941,1159084127058976668,17682596022198865489,16083307291971292173,16108898644242949860,7290881003598275890,16097783982150901605,7182764191384563363,3110635721492673203,17754081652779430739,9430368614058694477,3127004223419315538,3126996521787995699,13897842746541954611,13056795323919413936,16575041217290458674,1366404838598247184,4464164969301927135,6571756771210032785,12271734158498279222,16018724218489148383,16099891454285898975,18439108336484021200,2239378696558393933,5616932182126710256,5618014996227500847,85348687989235495,6922051521853912582,17308447031799509014,1238220783217516861,16091165714445229824,6683849056662566388,351116178936493279,8092388447083237397,11880314480194637296,16080967971474945303,17644927795947590900,8717583352335621896,13164782153251233584,3165553313749659654,2255726435540865835,17374625634056007967,11880218142519427885,13797046301387017720,13784939769680197881,17838503943014927857,2266400434875734845,18371554030986944614,16070355633735677201,2162024757810105363,12559964527128479199,3665740088586666675,4463149891739508489,1878760476789354539,16222069149133768159,17379494252528112881,5696511529834332253,1239247646572620569,3978142106478908203,2136077743693291425,7201701062256373233,17380255947812398074,1346912117679299917,3105600670673150943,4402863657085446931,12811633469479247633,1229585990722576147,423089992162556731,7016711509314125077,16074702626424795873,7354771906062390480,16085630514344126113,7037459066748118480,7471860327657834009,1006015834368342881,5552364491162644813,423170923448219259,15051446754686187191,2332285418859477779,16077319824090020625,16256896267907504133,1242170861617553328,2239154442221858320,16076776519381365049,16086321332510512389,12848192613641034501,6768923641812160817,13910705689872761264,6943974506535652860,6138654508432557535,3589472192683861507,3386813439281225200,9749728262777277937,16070496483882738911,3620315911355768028,98505744409714161,1381262725215229407,4163151192156016427,1015017870333448547,1016446681603255830,3557269842662149654,17488518270102364385,432366485111799053,4308837915933349343,14705684206039789611,5990172265559108433,5618650511972184915,6944657681634484218,8168950343168701198,4773235618500055213,3464116054659765727,12903764093209097742,7593406191828675378,7473295973442629904,7003485965634646827,12799614927481486833,1288076992195551538,17294714501527896373,1374407333330859853,13897918638326079531,1020965486297527127,17979177902062466271,17779109478090715485,5616271314977018205,16132278633884414397,4463365292310987523,1576078543427985250,229702458098736639,3652748269528494891,12933227565938846481,16098982369221096114,17370864107923570036,16073951661279389741,3687158652721345317,16491930961543639339,12779898931025482526,3522572689833352693,5617080762407195315,1252248503462531522,7367380905724633366,7432592389859927595,3905498703329637163,7727599400882790198,3126390078104101734,8310041482533974707,7362063738705147491,7621922759448953567,4417451668932834972,2729008968668958198,6770777614250556921,12912579577236892594,7430664527490178898,10164052285964690911,16605327976582030815,4085854946834999744,17726523136218625333,16096131553502683741,8213583715701227380,17356998243843611804,17500706773163639645,11690771130496126451,8211104317897645926,6931801939981186527,16081018299191591168,17770410227277982416,12974694875947617085,3122461150226538338,17488113829171556355,1032222500427881277,16090039844962511659,3942544045220945282,9465993802555809267,15705423942136706527,15392559388365643257,3687088676233148889,3653311219484537061,3113450460488094507,9574563415351055667,16730308267100470974,3112879756702031189,13255465160988815587,11317084222768984882,2113088393292491563,3881939464031695322,17306017312917544716,2135217200698549085,17560296974003956486,17295051805132022621,18430100840790811725,16126561221214278749,6773278461341333301,12421567549262394900,3313753083433136144,6944584025568667188,7211915631251480334,17320861876651631583,16069177734923197245,17560291824858235717,17373002790084772701,1519436129216971869,5616517600717267203,12687487541729825045,10727319658941394419,1798307540260294162,3122717571499111903,15201043881222074627,16088087083557139935,15808863893471585605,6772767055595441653,1005951826961751971,17295322500326022972,879854522118125901,14529420651384485343,18186625411137462330,16073986844401915453,13672071811386176837,5985623726276414989,94013939430522923,5363423645867523,233627200209117953,433107745151282691,193702063833482030,3653355196405469550,10799698840703071712,3113731031238383072,3652422781019272035,5034856941468988083,432481249492711016,3125506752251835952,5034758362317653555,12695662927454319289,6926081796626320946,7553907795855542198,8008489767195246899,12877480279009261099,8869279482684454162,1377567423420305424,16072808309770477312,5776740933941935604,3697458675570659587,7710444427880346411,3665957261794514143,12683474738227516080,17644821937542209237,3833372730333008670,10727293074535570949,3112879244062031368,3311644787244971232,5863109335518830692,16189101390276472326,4818659414755185394,12688012421889724423,89841031503228420,1648335073887326494,397493184069763413,5502839978152222558,3881854049869231840,5900653593692937733,1006168449299958579,3827555227978276202,6172840387898715006,16155221783377944122,13866548335560629810,847905929923625510,3364845203052605618,5034966256170699534,12839964997222866477,12850425649232027824,3220691706938867246,16558586980593754635,11771844577074173361,16455581464831443685,17526097558703397677,12924764909154989149,12942751996257344925,9809634752025776697,12912438209625218546,4463161647857618425,13339553919688088835,4373893907990950387,2441822881214256607,6770130556785352184,17682642821259851861,3627050526675559245,3611379295596220219,6770417897461809726,3627050326981485429,4059396101707354355,16081854360363672078,12115582543693822037,17500744654526597928,1019189023319903063,16081828363933581875,16072819454095785029,5832971105758882114,14108464674127350560,6187676705238425088,17329994569095318284,488705435823031133,13068880101516532526,12691339517540368568,792645774550064624,14428125879004672224,6788577208903933446,17332146815135572092,14208209071031513949,28250789979206999,4463345467266555707,13092684300461928455,6557368459302139315,5034807784717442545,386733143646100991,2215823918032180703,9269584457725251600,16271770440317333776,17526638747578336000,13924201168371649457,7052882436764709046,1207358184822595807,14042425997786529976,924449542845280438,6971866115090157067,16191115619094355818,6769948616449635506,5426289932784164677,16074857742728036683,199334796118336853,4980448607084350,7304262108709981215,17069854236916016607,17717406285658567425,4256185189982738013,3319827884059476703,2069430499500313363,4255359671815398879,16214416558095697601,7340604931730772164,7340607573165872306,1013327582749211428,1159680348847911243,4522613448835086,15056044763405743025,8457183617331027729,16075070005125146079,17894454138988400724,12696970158244071693,4261286175733505843,8478063713276639,17357154507867369563,16213218275362936141,4984908304104885760,12745524364370112843,16365539047031837460,13289115520341323280,1300251712475411072,813785174351327248,17733878669074204686,12685245378429281885,3325028764018737328,1017851609427301855,1216185152571790047,7791474478910872347,9682165256058581760,16095868573010899680,5034852723853736293,108141508473237513,3535346661557604353,217492965857254163,3554833175229100337,1157760673803931918,7340599244921831440,1012218229992594954,17294598759385248177,2166234930073362625,220134391497621776]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w4,w15,w3,w1,w52,w0,w6],[w4,w3,w40,w1,w52,w0,w6],[w66,w4,w15,w3,w1,w0,w6],[w66,w4,w3,w40,w1,w0,w6],[w278,w66,w4,w3,w1,w0,w6],[w17,w4,w2,w3,w23,w1,w0,w6],[w4,w2,w3,w1,w86,w0,w6],[w62,w104,w4,w2,w3,w1,w0,w6],[w62,w2,w3,w1,w0,w22,w6],[w7,w62,w4,w2,w3,w1,w0,w6],[w163,w2,w3,w23,w1,w0,w6],[w4,w2,w264,w3,w1,w0,w6],[w77,w2,w3,w1,w0,w22,w6],[w77,w129,w4,w2,w3,w1,w0,w6],[w176,w2,w3,w85,w1,w0,w6],[w4,w2,w123,w3,w85,w1,w0,w6],[w200,w4,w2,w3,w85,w1,w0,w6],[w200,w4,w2,w3,w1,w0,w6],[w72,w2,w24,w3,w1,w0,w6],[w72,w2,w3,w40,w1,w0,w6],[w72,w287,w2,w3,w1,w0,w6],[w30,w4,w2,w3,w1,w31,w0,w6],[w4,w2,w3,w64,w1,w0,w6],[w4,w2,w353,w3,w1,w0,w6],[w128,w33,w4,w2,w3,w1,w0,w6],[w205,w4,w2,w3,w1,w0,w6],[w4,w2,w24,w132,w3,w1,w0],[w4,w2,w154,w3,w51,w1,w0,w6],[w4,w2,w3,w51,w1,w385,w0,w6],[w177,w4,w2,w3,w51,w1,w0,w6],[w177,w4,w2,w3,w1,w0,w6],[w245,w4,w2,w3,w51,w1,w0,w6],[w4,w2,w3,w51,w387,w0,w6],[w33,w4,w2,w3,w51,w1,w0,w6],[w33,w4,w2,w3,w51,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1162) (nx := stop_x_6) (decHints stop_P 738 [436312958113097761,5408835684633981198,12862710174787371025,1014630433944841715,17371705128212803915,16204497936705484381,72520685795320337,1491783112893514225,4264457906056929547,12775320230119035615,1883098818057801236,13975708771092730112,6772379057443058193,17752611598924898230,16075420689698774834,15055832690584981074,1166490254280286027,15929556641412827918,4262800625076319025,2672708202993492533,1005346506486785362,13107064044751349074,3612752454601477724,1734766784853368659,1391070302504350120,16085471530316796691,6917776740165619538,5142531336408788993,3612796563332039185,3659471512916587323,14487503621168685859,8493511064902633187,445281824784224756,17881581026230488563,16523132500918495069,3617272438794166835,15549224811191797,96675519008165361,17662579940222054945,1384033411353552429,2067681695833266195,3608248746344216031,3545988273517631507,16270124545117983505,7858202113323643186,1023040534758323679,6769061379291749938,128174448999104679,1382715995567624449,2122848050649169969,135398273601114595,8493526114260491472,2298909420199674142,7268800306485070905,1154523391496233521,12745287070591803648,7268754114616187669,1347336132959253938,15073883384137715742,17368235272763620157,1562758270344836685,15254618839499796811,3540172758241894162,85624536764055936,5214588793482055681,17514862937474405073,5616698878204401757,12733283302764613446,12912124377301365008,12732763652537835284,17319480247912039172,6582913987691366493,6578434535154473779,12866526530526974259,4061667812449759461,25714717833674587]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5)))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 stop_l_7_5)))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 785 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w7,w2,w139,w3,w1,w0,w6],[w7,w464,w2,w3,w1,w0,w6],[w7,w2,w36,w3,w1,w0,w6],[w7,w2,w3,w1,w76,w0,w6],[w7,w2,w3,w45,w1,w0,w6],[w7,w2,w3,w1,w0,w112,w6],[w7,w20,w2,w3,w1,w0,w6],[w7,w119,w2,w3,w1,w0,w6],[w7,w68,w2,w3,w1,w0,w6],[w7,w2,w3,w1,w47,w0,w6],[w7,w101,w2,w3,w1,w0,w6],[w7,w67,w2,w3,w1,w0,w6],[w7,w91,w2,w3,w1,w0,w6],[w7,w50,w2,w3,w1,w0,w6],[w7,w138,w2,w3,w1,w0,w6],[w7,w79,w2,w3,w1,w0,w6],[w7,w2,w13,w3,w1,w0,w6],[w7,w114,w2,w3,w1,w0,w6],[w7,w2,w9,w3,w1,w0,w6],[w7,w2,w5,w3,w1,w0,w6],[w7,w2,w5,w3,w1,w0],[w65,w7,w2,w3,w1,w0],[w7,w2,w3,w8,w1,w0,w6],[w7,w28,w2,w3,w1,w0,w6],[w7,w2,w3,w23,w1,w0,w6],[w7,w48,w2,w3,w1,w0,w6],[w7,w2,w3,w1,w31,w0,w6],[w54,w4,w2,w3,w1,w0,w6],[w55,w4,w2,w3,w1,w0,w6],[w4,w20,w3,w1,w47,w0,w6],[w4,w20,w2,w13,w1,w0,w6],[w4,w20,w2,w5,w1,w0],[w4,w20,w2,w3,w8,w1,w0,w6],[w43,w4,w20,w2,w3,w1,w0,w6],[w119,w4,w2,w3,w8,w1,w0,w6],[w254,w4,w2,w3,w1,w0,w6],[w4,w68,w2,w3,w8,w1,w0,w6],[w43,w4,w68,w2,w3,w1,w0,w6],[w4,w91,w3,w1,w47,w0,w6],[w4,w2,w125,w3,w1,w0,w6],[w4,w2,w125,w1,w0,w6],[w4,w2,w9,w3,w1,w47,w0,w6],[w4,w2,w5,w3,w1,w47,w0],[w4,w2,w3,w8,w47,w0,w6],[w4,w2,w3,w1,w273,w0,w6],[w4,w2,w3,w1,w274,w0],[w4,w2,w3,w1,w161,w0,w6],[w101,w50,w4,w3,w1,w0,w6],[w4,w217,w2,w3,w1,w0,w6],[w4,w2,w185,w3,w1,w0,w6],[w67,w4,w2,w9,w3,w1,w0,w6],[w67,w4,w2,w5,w3,w1,w0],[w67,w4,w2,w3,w8,w1,w0,w6],[w67,w4,w2,w3,w8,w0,w6],[w28,w67,w4,w2,w3,w0,w6],[w436,w2,w3,w1,w0,w6],[w253,w4,w2,w3,w1,w0,w6],[w4,w91,w2,w3,w8,w1,w0,w6],[w4,w2,w13,w3,w1,w0,w196,w6],[w4,w2,w267,w3,w1,w0,w6],[w4,w2,w5,w3,w1,w0,w196],[w4,w2,w3,w375,w1,w0,w6],[w4,w2,w3,w514,w0,w6],[w4,w2,w3,w374,w1,w0,w6],[w4,w2,w3,w374,w0,w6],[w165,w2,w3,w1,w0,w6],[w4,w105,w2,w3,w1,w0,w6],[w4,w71,w2,w3,w1,w0,w6],[w50,w4,w2,w13,w3,w1,w0,w6],[w50,w4,w2,w9,w3,w1,w0,w6],[w50,w4,w2,w5,w3,w1,w0],[w50,w4,w2,w3,w8,w1,w0,w6],[w4,w138,w2,w3,w8,w1,w0,w6],[w43,w4,w138,w2,w3,w1,w0,w6],[w4,w138,w2,w3,w23,w1,w0],[w79,w4,w2,w13,w3,w1,w0,w6],[w79,w4,w2,w9,w3,w1,w0,w6],[w79,w4,w2,w5,w3,w1,w0],[w79,w4,w2,w3,w8,w1,w0,w6],[w4,w2,w16,w13,w3,w1,w0,w6],[w4,w2,w16,w3,w1,w0,w6],[w276,w4,w2,w13,w3,w1,w0,w6],[w49,w4,w2,w3,w1,w0,w6],[w4,w2,w15,w13,w3,w1,w0,w6],[w4,w2,w15,w3,w1,w0,w6],[w307,w4,w2,w3,w1,w0,w6],[w4,w2,w13,w5,w1,w0,w6],[w4,w2,w13,w5,w1,w0],[w4,w2,w13,w3,w8,w1,w0,w6],[w43,w4,w2,w13,w3,w1,w0,w6],[w4,w2,w13,w3,w23,w1,w0,w6],[w4,w2,w13,w3,w1,w31,w0,w6],[w106,w4,w2,w13,w3,w1,w0,w6],[w4,w2,w3,w1,w160,w0,w6],[w4,w2,w3,w1,w380,w0,w6],[w114,w4,w2,w3,w1,w31,w0,w6],[w106,w114,w4,w2,w3,w1,w0,w6],[w25,w2,w9,w3,w1,w0,w6],[w25,w2,w3,w1,w0,w6],[w4,w2,w9,w3,w224,w1,w0,w6],[w209,w4,w2,w9,w3,w1,w0,w6],[w4,w2,w16,w9,w3,w1,w0,w6],[w4,w2,w9,w3,w1,w39,w0,w6],[w134,w4,w2,w9,w3,w1,w0,w6],[w14,w4,w2,w9,w3,w1,w0,w6],[w14,w4,w2,w3,w1,w0,w6],[w4,w2,w24,w9,w3,w1,w0,w6],[w4,w2,w24,w3,w1,w0,w6],[w117,w4,w2,w9,w3,w1,w0,w6],[w117,w4,w2,w3,w1,w0,w6],[w4,w2,w9,w5,w1,w0,w6],[w4,w2,w9,w5,w1,w0],[w4,w2,w9,w3,w8,w1,w0,w6],[w28,w4,w2,w9,w3,w1,w0,w6],[w4,w2,w9,w3,w23,w1,w0,w6],[w48,w4,w2,w9,w3,w1,w0,w6],[w4,w2,w9,w3,w1,w31,w0,w6],[w4,w2,w3,w225,w1,w0,w6],[w4,w2,w3,w1,w0,w534,w6],[w147,w4,w2,w3,w23,w1,w0,w6],[w147,w48,w4,w2,w3,w1,w0,w6],[w4,w5,w3,w11,w1,w0,w6],[w4,w3,w11,w1,w0,w6],[w12,w4,w5,w3,w1,w0,w6],[w12,w4,w3,w1,w0,w6],[w4,w2,w15,w5,w3,w1,w0,w6],[w4,w2,w5,w3,w1,w26,w0,w6],[w57,w4,w2,w5,w3,w1,w0,w6],[w10,w4,w2,w5,w3,w1,w0,w6],[w10,w4,w2,w3,w1,w0,w6],[w4,w2,w24,w5,w3,w1,w0,w6],[w4,w2,w5,w3,w1,w0,w42,w6],[w73,w4,w2,w5,w3,w1,w0,w6],[w21,w4,w2,w5,w3,w1,w0,w6],[w21,w4,w2,w3,w1,w0,w6],[w4,w2,w5,w3,w8,w1,w0,w6],[w4,w2,w5,w3,w1,w0,w197,w6],[w43,w4,w2,w5,w3,w1,w0,w6],[w28,w4,w2,w5,w3,w1,w0,w6],[w4,w2,w5,w3,w23,w1,w0],[w48,w4,w2,w5,w3,w1,w0],[w4,w2,w5,w3,w1,w31,w0],[w106,w4,w2,w5,w3,w1,w0],[w4,w2,w5,w3,w11,w1,w0],[w4,w5,w3,w11,w1,w0],[w12,w4,w5,w3,w1,w0],[w150,w4,w2,w5,w3,w1,w0],[w4,w2,w15,w5,w3,w1,w0],[w4,w2,w5,w3,w1,w26,w0],[w57,w4,w2,w5,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 785) (nx := stop_x_7) (decHints stop_P 11657 [11407071597631407076,16734892580347055690,3670689588507576050,3524251831314788584,16448287092611755912,11761746682746056609,16077920920360223716,6056763742952654144,3641338824550363778,2684390741383479944,8799548935298884580,1098388144356895283,4552659496441949774,13311664645572361799,1029134782829135755,13704342894820859789,17879112701217672697,13533087361724965763,17960281355661851595,5701077516698237864,12962613148890886971,2893610655347749961,16465893784377893506,17364114013158909985,9435574188738554802,12870001603426595183,4159552307106014249,4488312999563381170,16787186272001189019,11207268113768511623,2279135838365410440,1130679560656589042,2180040855623498673,16433912457373941647,14698991749890529016,5349794443117917156,1027680822478212974,4074123670556674698,17888543022547220611,12935449866124975875,2180273463946317371,4747808917578516979,2919021163025220334,9287223916168514488,11179940783924652682,17816874231215892914,3150418328468222598,9404122030814693563,13508471365865800322,13508471224464276407,12160460666581436919,16770242296204787898,9515691559189801078,13492370030046644100,13509593523009647080,11664529431618616247,2919021165743129182,9980225499871869048,8627537578060127018,8588012044991015042,12870023857188926243,16655006485837260841,12160460666581460728,16728660295759175866,17446523716916904512,9404222576324520086,11207815163760085800,9404294444841736994,13184974790558780344,3004476664067553959,2631264057636854683,5562200790545703144,12846751006496778882,2488106333709203497,11180075206985179803,11180329534265408411,4159552298515965083,11180048116987050418,9392811350463054466,11204526729055466124,840638391176079794,2515304932983341640,8223153037148063784,2631272644759253640,9404222606484342795,16970269842934039170,12285625887360071458,11719105866922766519,2337337502118396958,3004634493767590119,9370714443880891403,2893631215687639682,10096582074535715448,8062572591434318386,11173024127030595200,1045695500793540840,2198570825938853514,4028181924683742575,12052228856839529594,11684721690683798088,8218632226020229346,2627615255285625358,9404328022058633844,7636107303443702542,5196646696485888562,1046944529793958120,4677142207091763340,5706078219006949448,3969354020316212336,8206582415690500986,6103518752522761263,14374296078309941103,16840207620768009723,1872161399807151600,14375014441378350455,9038574677688694651,8786776922916190141,17460183030391132495,16841061957275301157,11095686165678507888,11216773182226461055,2880539980352953212,12777239475755204029,14374296406609998409,18320888536065255867,9399579762820641805,11180030754360619650,4159551684335641755,14042912423254014386,8258365230522985510,14392585748987288334,3004634504802040779,4818641456926161823,8611084243163659070,3971683076298143755,11194564323258024119,14552384217074481455,13581675185578063487,8804314052592877127,4554042961242651587,18397731433581321795,14392505519704064887,13525427830681474043,11472026479312822075,9797438736889849714,8824729216499624319,1583709392501109626,9195019971489689827,3926869493096511930,11510090629093979188,14355000593327045753,3652268996419598203,15335686040506426867,12920040988263806452,1517140319294271346,8918445667063656927,1653191459764684732,7275299922112499935,141631354564474975,3134311257242844279,17974393587663431415,13650937991831191356,13578774800806834866,16121896863442652103,4211397046196944753,2176596848595491783,5706745980371825575,12049283646167431996,3700541862595774396,5311684167509887327,8597102449778794270,13434097738146773003,3935897862536802489,14409021753590673587,1124663686256981455,12624705888447307330,13111860096187769077,14959619084980646371,5346018615546721079,13380883347730990078,2637735324420895353,805724180727346075,3611395085145612466,17752941557988307122,11181955963749872460,17537284833122599474,2158419948455281588,13381152114314616585,17917444299097382457,2158229035430760421,11761373196556470857,6870555667404682234,8507133798641000690,17524455445139927615,1023677018890259808,12667292335004422623,4157837526434900407,2159955553946409742,3401680318937318297,9399608567584727607,12653833445159629442,2159955563980665640,3666671864603450297,3692840792409387682,3005260854995144019,16442142731387247395,10135573665891323707,3595142934698371274,1007574198021947166,3595122524744577893,16472810894572533071,16303668599287193137,4478563920087867970,3522407606106991023,16325706852038873058,1980087519126460305,16292666849884223259,12896371934256816561,10025650530722820649,16111987514463635636,16076194744578536720,8255628485755544225,9723469103307469538,17449393066889388466,10025728613408721437,8761640315674896562,8192530794840963355,1955039474218032923,5632154867647898034,14853348916448968232,11664071872577247527,3147767794710027127,16496738083272327422,16306131265998403810,16162062275755106816,13218541781354503713,8434674441889214897,5827582101835276219,141670833957239735,12805946075880994747,12805892020587142001,11664071751953750897,13220912580095843193,14916094527824163249,18280037205987171834,17573681542540036893,2638896229691370269,12817045656503978782,3004150106750393893,2532889820736093966,16333283842131624523,17631630407468497651,12805054125414812445,2356548285557253297,12331051365073203679,12731924683573735906,2170930605725102513,12847400985374679563,16288113486443068960,8650150586210329152,793232454847608944,10067447872901286724,2357283325897025547,13297725076609704114,795730242077130976,801835012519473442,2613144080241277988,11033389805689587890,1949542640276219915,7791424041005474398,2932443356215557899,2489127965037372043,8226259201279337099,14107274162571278713,16263091035926432547,3436135593655026241,4908395966197559102,1027419614541980738,12338774720771244994,2355390331797222370,16288150183288195854,12817880378031948354,16288120657917684512,12817880352256274608,801891551711075872,792668848238244412,12889937809600983266,12547505924621303328,2172735150039464313,2171264662376145419,16323334817490412104,1020109481814110851,16323334817494606472,2173427597709574786,18212360986423415,1980354281596235899,17984876801481734939,17848021993628621597,11180671473797732316,16288289188151503282,3188418460994667137,9404222881266804776,796005865313442690,11203684468292188080,13405944134818802098,813193474336772736,11061043167450161332,833360239873013655,2358674401380016649,6735112286340522162,10942372639365995291,11032682026422073751,18226361309959424887,6510649900957249715,8911421183560947577,8627055989949311930,8194149584148215705,11058511471334365049,2159390122214914967,17849940688246897484,8943575747566197789,14950559432223319734,8750985620349359997,17848293690648301177,16319816584652299293,836432759199836593,12747916112402981922,2358671393025536544,12835464279840918283,801835014823813296,17346265834027266571,3006628616968649757,10096490723843619250,3007773292275750064,11187674905741823246,2164869923423886116,13380797587435717090,9924159139330700425,9503301659236246027,13269900843142382120,13189841670951776809,12232303782793015520,12836555409480726458,12817978092834894377,2585261558564173744,11180230227985442846,13271589304748154360,13380803313795627818,12736126400489720823,8874820920065301248,11181917982360734475,2472126410083906084,2428052004604158619,12837706625683497499,2932446487365857832,8761509639298427058,13227555450361706903,11178578254554165681,1954036337168522018,12844514913234422718,2933009437423733544,8758014918898791051,9287052087310125464,9431244063211264795,8226150347263936194,2578059116502808953,18312165714940768779,1019095721600696070,18313800894888420031,8129524524329302280,16288289188206516121,3450333175795820982,1949540210877457009,11563869501302812898,12732835081193240506,9275198788933847872,12732873203244306946,9275215182079460144,8122103948028645554,1953257629113422009,10507424998691149661,755386179941085369,556117621313542073,15122972896564582297,556117621313506928,723557237609101719,8905691583946481498,8903870568459893143,16077288689238636919,16112042666361578193,16293476440655622609,4908404672161325235,3605991474658849506,796610149652411362,153246014249848360,2644089845863025422,16303633949216612530,2355957790251004480,4662388945449956418,2355957847813131042,2355957700984959499,802215829072375986,795767190349553842,2355957790168702754,7862704807183692299,59867205286879408,2441145425645850850,13754626855062406142,2441148773192953376,2603331428664222750,9404151826938495524,8192531033546322473,18312168393238324260,1020133653061641216,71531687675891236,13227555442160296459,16293490592962474417,2611564716488796592,16288124701340994334,4758912964816437425,12961934819969409202,16303038377763278368,4774451280333616304,2893600402329552578,5172228195083888910,4901113200603545604,14515707437198131424,16072237214423916019,5421226614330071505,8083930686071039036,8680837301963749506,15122824647445782088,2514324836167320071,8897735389079108420,13372283058326937081,8871609102552079863,3112747627274190899,3112747322799527801,13365473660948917043,10923324453911239031,1016542040035916151,8875243752051757535,2159396527842120159,8266805268447099373,11058515346438809977,18239006402065176951,4774345631626408707,4774418198122603586,9378790351604682306,2604250613204681256,4340467823554054184,18239006409326993520,4014873178357660467,12830265264217109275,3324822136742486823,16317229899467252772,8226259201274684482,2428076024391111140,1144548379462615579,10512653747634758289,1018954963980097913,2598053678152737307,16293533214341995278,4774394232718901825,12865416498325694242,2628298541441163928,8678594691923581732,16275876592738662520,8206085715927710832,2181909596273407923,10985097694313344072,4576468519449184264,8395979056033267902,17735210783747411586,1043596278671822365,9833758750779603739,10986663749784939399,8566373816496153055,8761610267247307129,12891466019856326137,2899795351449941936,9404085536427617832,4333520882106073314,1045894798063690207,12803988523380158946,12358484480388215223,16071139423209137090,12734739244300511713,17564574815856065280,12861008659063426589,4340356763979840295,10646757868813691314,16275731736003741704,26491604109457811,4333199642905553330,8028831973748325451,4334998489712298029,865902660874085010,16275741421597629211,10995606985089173918,10427970146242426894,8854603580736725471,5101964911543267508,13301707004308242958,2157837619599132560,8134729197942556670,8882153554209273305,16275774988265175838,8876346311087586193,10914888734989213454,16694859742222088571,12068255646290419184,11826171874353880998,13362952431236865835,10915484669815789943,2159787842249398137,10820790217212297295,8138531851896545759,2356511461823347065,10240605766602867355,2355580390937821368,802430311664235163,1028728101665820851,17474169011553182786,4758963462267830045,13797043400641470274,12741286156687236931,17789852749897191857,2314329723899649821,2860016534037536288,12829950636810476302,2355390331796803104,16288150183288195854,12829381104074694839,796610126374706730,144645201236007707,153318148193534690,8894098261933957299,16319644263886991586,5413804069026414089,618053843263021598,11032413602095759800,5421210389177419671,2328198452101663548,12787727678409943080,10890390110659608752,12973475562330906443,13261836125393172624,3526512072063523601,830563560836514827,826454652491467560,1692212025659820951,10718313610103298843,10498374176706376121,10923368136358291739,1016541497259047287,1980191972350892923,763211816225052443,6890613941189875952,8753188393676380401,1809208422327482263,8753574768346011136,12744938427803549593,9561335583272477702,12805998192138237963,2356579645821858228,795773789131948674,795873254567231666,5467121419732328626,16072814130328898315,2355579413903752945,5066746903507233,90094945392107345,5425447831904256735,17383332715738254849,17461599781341110317,1459216807353856045,206980611507814418,16077876804942362565,16071032462836270594,5507952857668390369,1216233102892335839,793441751449411455,16122937195219714334,558530243174927618,2675720836002933761,1495222701751721729,4747075808675245552,1432156779092660544,3310495384522851392,4612259628493889537,289358483806487044,1010143361358759694,16545663261568249883,1359817698575714289,8953488098305584626,5836685260867572447,16181475323635835471,13947912017610387478,2162010662032826135,888018921971604993,5088681781253136,11614209017948471377,93250771494834911,3310720478957502658,14114363696810039761,5425448869053860864,18410461357975401919,2512747105673806381,12470609140781239810,21110692122749936,2323892730609317041,8133624553908764800,3310216373506940960,6385856168005009490,5425449485735343281,4304052561000577937,10320275294748606545,5457161226737654259,17348587701550166445,9380425328027591213,15328441999905820817,1953154979122321818,1207015213490110897,1945697073343049200,10533339055028026065,16076481638723088898,2512743185153727522,894938294443790,12487095479852641611,4106079046024146251,13490809432417435737,4103781719742328837,3665807608668467583,3665740078623436275,16275896705018269846,16789906347394149886,1359819918473702896,3310287760468926208,3312734936467632243,3665863223958232995,12844899988280651261,1454082424711322409,2315600048449259954,5497771585334939168,16430468476973614153,17334478124049436160,17294421188807697453,2452139689342132781,12837988458476909745,329325946860502057,10880780295971576068,12763772879609202631,2867026812559692980,4646589061570626050,9570355516596238,3468471004550865631,154241357763424770,1009444230591996418,512032798481121762,2162203772505296903,16073349408505269767,1019134351642722354,1714095888833266192,1980478273798619871,2166860499005414155,72955908182708684,12759174594178184257,16218357196471143956,1711672084461182752,90426120158847518,1225004674622505024,5171277286355427106,5409018524925937601,1274995316798894305,8943605919705339057,2470702554365500961,3004504120254271131,3004634472679270834,2899230209442185730,13844633368301650492,343614996347094212,12703611132758215756,3004509746504606281,16115055883550665138,14136220563763673922,3263785798356255455,12836555460323160546,12846511038058406473,2903482692469431081,1307365662524123154,5408835047837018544,12703265319913849088,11180663407843090873,13493592702657374642,5425448740209770820,16220570625234820417,16073667179117094064,1953188135957699394,4264700898018726417,1491220499362683807,12760018415411662864,1442609769056833044,81428884953834004,2149361936330006800,4704869704860217780,1014105623729214164,5313037977594749259,16681534745996624638,4663208522950602930,1320363223063326990,1473879041755009759,8170987612550812383,16101826602038715505,3679973868719798354,16467279578659356225,13555350803287930993,4130609129397696444,7807847031491603955,16191578968649597112,13333767167951280384,815959811191181488,4631309791477630384,11080312992145914112,797212522264220383,4903025517294993587,823628737326090507,1203317680435814144,13333763769238294712,833369961349513392,10384755448763842585,1996388786651631627,8950356639543989435,58330724227689969,2306136934746992651,3679687577300033297,9236303403357766113,1159606664421769951,17705098351209754097,2717283834819388717,171944931277070368,12998196669614239778,410074132647359668,6565692328476290544,13524380256169136144,3310150953864544267,1301825086302511222,2967678718592282962,9668647935685955616,10821570462212022528,3310345494906778624,1441224450947877798,16094551912893465601,16552212069168297056,17391595494617144065,7124414273737949229,1250819115307626504,3313632137282172336,12849425436947405782,13327890717853294661,314005158565545402,10389232606633111554,16094622295194132556,2823178304104485234,382811490396369631,6160743171706149712,16275733861346162011,14992149728822611215,8277596242388736782,16135569390079258100,8277340895602144882,17351536427822165496,5025126289596462893,1004649274615247291,11473820642334151526,10452136612580055836,3535801663698096395,3323621142642421761,1282430105357148895,17429266970597974397,1419580774114461741,3311335081496224692,4265950167226782744,3652760692775247667,12333158124291691187,14254316766160167695,3679261885449047836,16138632991339648467,7506926096334529666,3310705962422600415,2071992056292670967,16083366017367806412,4805678022050126466,4691362131498516923,1820596367182594308,5971513097397033742,2167838568995303702,2266118828156367195,16264800571137031438,6710718729404290480,1445673158776518680,9430515771999613663,17811157726593822748,4265249357415437260,1430442113752052659,1107094896580956467,12759596445631313363,15066017490837527317,3596174825187630871,13515721618876133651,8443672702194790803,3727638756903859217,13489038667858665695,6742338744440525491,10797680904111166175,17409083520858011997,16074492423001346379,16124626030402862082,13245376972484154482,17417722072420547857,10583231770997631277,17359560125523640644,10583204668432939309,16076323306727505209,13526890337111063442,3310912501792320402,13487079305589275525,17490117141904210731,3312850880660356002,16113196531652098310,2159788256742211218,589392047884122397,3310904079328256735,7124525483227799350,16072948440746044921,3311169230416507298,3123859811901562698,13304441965056008927,16473003211312984754,6980401626847765536,16190452758011913290,11076968648135655232,6568977636684333600,9430327025353519839,16075963915681264441,17636111809195670178,307587040573094189,16481837905153700628,13907681455460457985,308323809650871812,4486163856825058052,410076056860361218,16083383609591362271,3312559012407299714,17382118992344309914,6862101251745813805,838477743410805539,1491007582462017937,3004482692662236337,1950070127145201137,3310444874885501211,16197809536880402841,144711140754325776,16874408369767198193,2387207944181925088,158739797241945875,13199470038195503362,16073348169893785856,1577628848549137042,49559046494479547,9012203329480758337,1243276078918767033,1805978097524215323,16265082041816465457,13678169021063693056,579595326244138569,136245983540445362,343612797323620363,5497802506614361102,16071990214725225520,16080997410571760050,63899986009408434,798232388892131300,2386415993597710796,2071958241936553995,13907451006759986380,2529666129316622620,2531619905459003699,4703078610675769723,338578259425025809,797330867473358352,16226470561239275792,1307170963836911920,3612205776776146416,4747090884514881538,16146302979158180867,11031217137556095253,7871064794019784625,12805899464203781370,3310460812194311447,17400552120869176939,11181863977216281389,2512746603790143721,10489045018975637910,11059463525330687263,16077454509306109563,3310441199163198130,15793544979302521803,17400531800839368177,14428458462630968109,9347234126130645894,14506641653918051195,1988013475293896595,13261835058362890619,795743150615923386,1953290632061221692,651535070855270411,11024980115507634320,657808067240067313,1097471980824694672,16262514831808987376,126909038449397521,7188553226908557826,14042054050805236447,16111924565707267590,1953170875184906642,17368346226118024960,3310427317511167021,2964138410268040108,2995617861709464210,17298079943323820265,3310182774960914176,689219007081882242,16076493609820275423,13479803314771799746,4274272235280879891,17369259585272118017,338070975693220653,1375309486952026285,1107604999959986911,1284334168307620849,580709329926279903,12514677274765349089,13062116477768979025,13321683035779912884,10443953235275219204,17429041414777590495,3312711993535795757,15194879081145557033,15194914274613858309,16148530704690447111,707873605933673968,15062585854912377019,779930889702002698,13020372669036593393,16146776992673497620,14784738946549027360,5409350994840333809,6983875970000949984,12830200873953865203,16083305216176298772,1124036997900275666,6221458272127243863,7116495966675269216,6625159313950264139,3313473806098436831,2512744735558202894,12710164061484101114,3310958123615734628,434002386867117886,3311948800086388209,8138666099546080910,12828618308752892639,3311763225296634292,5468178836769648113,2441195287132430150,362065440542169931,8139991718088934736,337863107194871711,12683455990503179440,17334619471042121476,16071393560163737744,17298095206833192674,17295142018746097453,1995522296440704900,12768744063467721659,8869751585500105459,3528766979258259728,1718072457257823729,7007370054047175694,16074423350471245585,9430275176508100834,16270411168525856247,1716629123944749009,16097566428089955380,7149036711419360450,3561453262203969331,3873046627859362527,1374885273559376607,3311749791494504883,17500763229590138975,3103230347348881687,13987656670853523,1265530717334417713,1197726535012651389,14704588955521315551,797331830032503860,3554449606691462159,1288837723911560723,6048582579503961153,3545196242700198193,13236324693291625398,439389042983056135,1953260442582199792,1121945391158374838,16072894137433305844,17524885402307422642,9430281283951799597,7408190434075749879,1783242031320867551,7421701246738981734,2323278034853954527,17586348944381782886,7224903959367496256,13134259147361511522,17465610532028604257,16102671006608351293,18258776149367183490,1098829257346605977,3682523105612533556,7621951073697870635,15491661259000394652,8057854348527615967,3787404407389815775,17488377523614206195,13494770183132423240,5997592954085064179,3121750211432837343,14042130376964592309,5407640275390750496,774633487457562699,17869161678134702559,278974703908961782,16347804130196143615,3310879262824688634,9430535618240372526,2395335561284809801,16297956731354088159,12408757298608136012,4701178779839497008,1431893012192631724,8159942201801170709,4808369648034581184,12736218104557613634,4913464577810767904,441918052334694419,1431878613078774751,6774258483774168587,12817457011277030147,4014874413509771697,4849554223911749891,16074201404009602835,12804625526153821971,4773855046017948465,16071979154526827314,15865610578146933682,644919301996497675,3310149317531197218,17510048257432350194,13527406035394892349,6926573473426699008,298327260688229343,5480323448180705550,5054128474707145184,2687324436994994754,2368953740236669120,3310694240750853902,10583210673412457640,16077291147221999112,1187678178294150947,13525632054447903669,6228723819439919796,2329398289431425247,16112804084443176827,8867026571793276610,16069004265311690619,1706999696401209891,2308547333239937819,16347820523496866048,3310549444207717876,5440613654296850943,1008862250125698015,13262820568259827727,3103741778732191969,4463191741761314635,11069290492007145490,4463877102113976800,1018903191983743186,6295784158267789598,16148501980018564864,16075584434789559796,12924779606527836163,1385720290801163063,8133425278450611123,233623285226224567,1393005877425028017,1273443310948769659,12805899439673408283,12912303577543421975,9092188811394364183,17514521126100344001,278959560194297645,13964760968441552658,1157763613100945436,1431894872267920095,9312863565442396212,3652730576477347635,12788950811799171515,12754644029966188983,3103007642611293378,72817018130003263,4013581496571125547,3653285004579090715,3312310882266723115,13236555512610233339,3682672478265217457,16347813565854593403,12899399133809552152,1531042547071377170,13371234791944033067,13330820761851558807,15739237010170688183,16789577769876956886,11027355753439102896,10410924892234515743,1988261790707419056,3737811791202160137,689065894450981734,16111924548795828624,16173338820988177554,3102552996914980785,16631911111148403579,17791144562020243858,11762822685522619781,18245172545059501023,16070037536661037885,17977123157786620227,17965414455486783313,17965415099731877713,8882292499155246929,16103575109904974815,4465675132789978947,10378834314879668388,17942501306963891168,1114392361775857664,883795917121592208,17599502486305258992,167722893469307871,1050147511588958943,1172411379894581513,8904381412853644155,554254541697976025,3133233297297996574,6992278660975146929,16085630470562251034,34779767694665840,10498331171179464969,16168817597639385089,6043707627528909200,3103146229459086087,1241675986185206709,1005876177987981568,17295396098981027735,11906947128464475453,4463075690120732416,16119577067438464851,4469839125472615491,17369826249690370527,6043745204179027261,18398294192882531837,16075104032509331005,16156168817153479267,7196504075147754992,1011078865422114580,17874506552595912719,7373202338408851005,4391543703756697093,337928167295414277,4463191423465176560,3665664043156108934,3039349845763317255,13131919135157908960,16163666157168144608,580683507790396914,17356920509394312974,16527649147380094525,1144128976139433969,4463364527810806960,4192276071183151606,1504]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w10,w4,w2,w5,w3,w1,w0],[w4,w2,w24,w5,w3,w1,w0],[w4,w2,w5,w3,w1,w0,w42],[w73,w4,w2,w5,w3,w1,w0],[w21,w4,w2,w5,w3,w1,w0],[w4,w2,w5,w3,w8,w1,w0],[w4,w2,w5,w3,w1,w0,w197],[w43,w4,w2,w5,w3,w1,w0],[w28,w4,w2,w5,w3,w1,w0],[w65,w4,w2,w3,w8,w1,w0],[w65,w4,w2,w3,w1,w0,w197],[w65,w43,w4,w2,w3,w1,w0],[w65,w28,w4,w2,w3,w1,w0],[w19,w2,w3,w8,w1,w0,w6],[w19,w2,w3,w1,w0,w6],[w4,w131,w2,w3,w8,w1,w0,w6],[w4,w2,w3,w8,w1,w111,w0,w6],[w107,w4,w2,w3,w8,w1,w0,w6],[w151,w4,w2,w3,w8,w1,w0,w6],[w4,w2,w16,w3,w8,w1,w0,w6],[w44,w4,w2,w3,w8,w1,w0,w6],[w44,w4,w2,w3,w1,w0,w6],[w4,w2,w3,w40,w8,w1,w0,w6],[w4,w2,w3,w40,w1,w0,w6],[w38,w4,w2,w3,w8,w1,w0,w6],[w38,w4,w2,w3,w1,w0,w6],[w4,w2,w3,w8,w23,w1,w0,w6],[w4,w2,w3,w8,w1,w31,w0,w6],[w4,w2,w188,w3,w1,w0,w6],[w4,w2,w3,w1,w0,w388,w6],[w4,w121,w3,w1,w0,w6],[w4,w463,w3,w1,w0,w6],[w4,w2,w142,w3,w1,w0,w6],[w4,w2,w3,w1,w0,w173,w6],[w43,w4,w2,w3,w23,w1,w0,w6],[w184,w2,w3,w1,w0,w6],[w4,w2,w80,w3,w1,w0,w6],[w4,w2,w3,w1,w171,w0,w6],[w28,w4,w2,w3,w1,w31,w0,w6],[w4,w3,w23,w1,w52,w0,w6],[w4,w3,w1,w52,w0,w6],[w66,w4,w3,w23,w1,w0,w6],[w66,w4,w3,w1,w0,w6],[w4,w2,w15,w3,w23,w1,w0,w6],[w62,w4,w2,w3,w1,w0,w6],[w4,w2,w3,w40,w23,w1,w0,w6],[w278,w4,w2,w3,w23,w1,w0,w6],[w77,w4,w2,w3,w1,w0,w6],[w4,w2,w109,w3,w1,w0,w6],[w4,w2,w3,w85,w1,w0,w6],[w72,w2,w3,w1,w31,w0,w6],[w72,w2,w3,w1,w0,w6],[w4,w2,w24,w3,w1,w31,w0,w6],[w93,w4,w2,w3,w1,w0,w6],[w4,w2,w3,w40,w1,w31,w0,w6],[w128,w4,w2,w3,w1,w0,w6],[w287,w4,w2,w3,w1,w31,w0,w6],[w4,w2,w132,w3,w1,w0,w6],[w4,w2,w3,w51,w1,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 785) (nx := stop_x_7) (decHints stop_P 4542 [1133618185188102838,6918219379932347895,1953301056264320635,15365716532928770272,16084392723112416223,4464602007950505075,5766109898551484519,16100640313106714629,16069075733531614321,17296864947375832387,17946709233808695440,7196486184260851005,17323223370031161102,1081025736215814032,1082168891569409801,753191403373793033,12948619084492927967,13434483683690746802,2194343559009841851,12948150962395197883,16080994427584850706,16069173148355050096,15097155602368413555,3737732267175567107,17374680513513733622,8943572514249689629,2157983656869748541,18213546312131064159,325349842499998525,9502428354096389889,16076944474521484791,10970191137081333859,1766501186387751211,3310652378122433247,3145832495694555912,12926222867410181931,3112879264197457458,13489041450518917811,17753281950202978150,7621951404640265930,4014399945475240747,3129830077158907662,18258356135964279775,1006188576837263147,13506540661331850935,15880455532723187186,3139765823892347947,3112053879595543347,12806885701872988203,9502449164110342971,2072414011301526301,63808178377539371,17887720144258368479,3112747290456003551,3112747187374731953,305671590651308851,13095288013787626511,13167416365997446133,17408169515800507186,10655282707915966269,4565266545321644721,1020965876474784533,17490774495240188943,8890215151184849213,1966091902618986422,4464998424379786779,17695732577808408375,14738097913848621373,17489274722604508715,17488619934595820352,16653733852248484672,7085252247627458091,14311430019252411126,6214404349245139817,9502445946291043830,18433991473443318632,11736115635616666413,16140179590361001462,3121145440925562771,3110667940189131440,16080994977807465397,194424122833238419,16088843540446794416,16070299185700844656,16083829747175258419,1010143325654550355,8919728638115156959,193909802102021888,15653937031531655647,18416309494108607455,16080733527525493309,17340615517953454963,3145832485613442877,4196779553778294571,10718572356223959775,3311487958709906928,12889317712655986826,3882150375548911842,194464209271730867,12889355528039579120,16081796421254296370,7655544185236096419,12899072257141282016,3110580153163655986,4108039853376266107,16080994416723962667,12875801241802455459,16162340629265645266,3098532288736015025,6272936705321512963,17335548995382751923,16207611643032192317,17295902703606738995,16175786554964031293,16144889006099971792,17488005924959158961,17357095331403184701,16878914024805292605,16164181209377981152,5544693288258110130,5405161822839832619,12879032556539737056,16184298740671659506,14611014423622333111,16548488503018292,5995698685961429835,18031835920951467963,3698299941187269599,3868377060422913525,34635717851037189,343611471978889229,1022370219429250240,229122705512608480,16401550389083824958,6774281345702953731,3473035282252161795,3473255506699664944,16162350256562910096,16081844109635158833,3593925514888101232,3479890543625056304,2176048183472415488,1962992322974822880,3683385316296638432,13250769535570108213,3106909680165603769,4268834876172246283,9274516779260835851,4661429782858805727,7727597188199603998,16108036635531654111,11212560292780825011,4148905561065383069,16089586739218890227,14645127523679992499,4518200709040944095,11350111057424042419,17884816548153588472,4463600071272502317,11316206603567620016,2442247545502429668,17488567235996982030,144645654988340029,3612946564259152050,14114035782839378604,2498404826592591345,5411949386389304288,2885548174485883682,2357283326318086923,4463564068794905055,17354305276878750252,6646732835316055101,2355577062239961264,795769399485861166,2468168356300210356,9273476802704782093,3646548060560994530,6574680084411458738,16081826650997519330,5556863470294398659,16288180656893009394,12979569996751549616,17294069633886886688,14852295155064671293,9711663505025839330,2357283325897025547,8952582955405413250,16071592107981934091,2355577066534931139,4758909666933059794,8945481734147496178,16099029427346692341,17694459272340723635,271305596652430757,17713184808474624991,16130836070098848829,13852492875724355186,4463432595249815347,17443531299364200396,13907252522617944637,12844868703048703694,2598019312545374384,16083462843243168322,580384363293892547,15192219608472084269,6665054829494198098,13970073951151078896,207108674297863676,16090275348486602759,17010098897049406114,12831410716786098668,17375029752705785923,309657797288292397,1158514830664273922,72854747817644819,3244858878198809872,17306609894623892943,72865739626811165,1495212763733117966,13839611153338863692,5312874425408999694,12824878702974391263,17524556956254813683,4463263708141784753,4464707560956747581,16072798736128609133,17424691974218124291,1029985361886175184,4234708231513494495,5448579231854228396,1239529259005070131,12483402270930576308,17560083825471205908,15136962342064165813,15266961633358110592,1382901074050646428,12754718877796136945,1431895157109493524,16073598518460858644,1239357082475088339,4463642323156353331,4765949968670195952,17560569094677836866,15798060917359808360,13154852818488603451,17230203455702085844,4234812874753663473,11330477826466165939,15267003945494264515,1313715923537754831,16073993039622837298,3752030511763034131,11217412528450224658,12775361614754692593,17539536152171327795,16479035031020573637,18383114488679289650,16075070086781539505,17387047600670184979,3739077382644117053,16950972422140664515,13380813673190110175,5407459425111932153,12733334069637866463,337888650858734777,4734598339242693599,1960386498259927267,12408312241923636723,2464328955540333643,11183086921055486515,1954075708129288420,954959049056262923,16069698353093156033,1314552744732014611,16073597617509057714,3796785324364579811,2449995856068489956,2603331428663951936,153159771296370212,2306091507465192162,4463313799969038366,4818884727835517073,4469439861358457056,162659681146372610,2612690599953973986,2607056556680029250,81682890930467364,1155476628168523810,4773869532955480067,2464068376895560466,8901277045696113636,17884773915213662136,2181681617435374637,4487757534058504059,2316009239291310971,144717875618522158,288829138385650402,3610519263459186948,2370055467599666754,801797139215941700,4684592454467850760,2183917829836030222,17379727280476061728,5679286452281703997,4467311207850708544,3463338820704735402,12771718222274100800,1289167810274727088,17387009697538772530,1161387602706992701,2180077640015089683,4171422948599675585,3616992407197729038,4702039561955670907,3004934575118987699,2638614537839522578,2356702784169652772,17449676902366437195,4464897778451263496,3613209936001164050,4819417037525951266,3323691856512028226,17311907482521773092,1962992243922903613,2171267335043826240,11181910247188996672,1020542584545196466,207730869845107200,16149380501961048578,298327251627148480,8515726361305678606,4471691659578307552,2171099281166041602,2531659754937131041,2315468215206933403,5414215235480010272,4773236171512881954,2584802372308218112,12836158483221229830,1457689782021858089,3728485647043048628,800266678411411787,3608021107333995275,16362786548597535246,4769890674447160497,17343980137969762830,2644583016544905261,3667109753657549603,7788991272988588820,8650838439949442635,4463368160581248506,1491221378099360206,16280929896530161995,12788834817931338225,12757373787351127009,1953170786098656432,13020203508897095243,1950475469983519207,9712095638684729627,9275391613459172142,2254978794630133787,13415651233453553598,1986718519879731979,13034507055880108827,9275077334442225840,13238466462826870795,12804208867850367409,2428040197950023607,5414056887700168978,10956680203345322571,2428023185631445215,2453904005234834929,121889814098219024,17387074341726916123,5414647137978486589,2385530192297832674,11036397618692366382,10956680203345256962,1955039740360753375,17336898757044740610,1955040174688853565,12775387309488071090,1950756930311495155,17369508410125470481,17631889413858520637,5409351052236501380,5410143988295420689,4950039054856032736,3579599819646716704,4703082583641759776,3796816098338529099,5408824272194935577,17650696916261882624,1492012361939115837,72140058668611296,13262837088882057291,339089708408782324,1492011991382888523,5409508414256165153,2860202648238242579,1494601198621233585,6777935120249643999,3543838062430728980,16234088296866728753,1275100866542711329,1238960811074969856,12757311471760303071,3810380708612871344,4831820415212012561,12989704195559017291,64372332108991268,5413576887739134027,4838197253710656690,10516832244563921731,17572820669122712051,5418796045833842488,17527062929257214795,16479581586246573885,16378242414087025457,2315413305526461616,1336154815429553696,2315413304451671218,63615552383541762,4674993896246222368,2170981942861418976,2315941826986169568,3594458218893410816,4464256600351453698,16085091718877029551,13988215773855886225,3619806881649533571,17297942300646569138,17303408171399761725,3522446005732702765,12397886620866031788,2531757106462409644,16477560782186554546,13313075952790838075,2182013688466159808,4463512471007728433,16073879873414836719,2179728884062297891,4846210825960050161,10126564265880863582,6065777173781055688,5556959597969668431,5556954671088677855,1243360533028293939,3598162733501046547,1232598403662942995,76848024813429043,1374152237526585137,1381216613192294705,3681747757696168990,351054349706511122,3531177332592096018,3566342050337210771,4450387464205111582,14707842771257801775,1239579774489400113,3534816716031668529,4260144737346769204,12757311342621179377,1241270781763850679,3680353756250419986,3617570144434458929,3462760200148235314,3606884961619337008,359782255812677172,17718038666683288651,3329291381621089325,2149083450273051615,13912514327397209153,2387398450730418970,1311164537168518931,1374463344284598529,18321221912040104241,12732099620554612994,1289167698159406869,1322778656229966131,5616275588954060210,12789406244322528352,4465272022454524693,1382919854385598771,13683099933121261284,2645877033291526324,4661424285300340747,3312121406966418206,5618527366080159604,17633917866699186080,16162852835070558285,12442376234413507044,12442376098831673316,2182773243478586340]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 209 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w7,w2,w3,w1,w0,w6],[w4,w20,w2,w3,w1,w0,w6],[w119,w4,w2,w3,w1,w0,w6],[w4,w68,w2,w3,w1,w0,w6],[w4,w2,w3,w1,w47,w0,w6],[w101,w4,w2,w3,w1,w0,w6],[w67,w4,w2,w3,w1,w0,w6],[w4,w91,w2,w3,w1,w0,w6],[w4,w2,w3,w1,w0,w196,w6],[w392,w4,w2,w3,w1,w0,w6],[w50,w4,w2,w3,w1,w0,w6],[w4,w138,w2,w3,w1,w0,w6],[w79,w4,w2,w3,w1,w0,w6],[w4,w2,w13,w3,w1,w0,w6],[w114,w4,w2,w3,w1,w0,w6],[w4,w2,w9,w3,w1,w0,w6],[w147,w4,w2,w3,w1,w0,w6],[w4,w2,w5,w3,w1,w0,w6],[w4,w2,w5,w3,w1,w0],[w65,w4,w2,w3,w1,w0],[w4,w2,w3,w8,w1,w0,w6],[w4,w2,w3,w1,w0,w197,w6],[w43,w4,w2,w3,w1,w0,w6],[w28,w4,w2,w3,w1,w0,w6],[w4,w2,w3,w23,w1,w0,w6],[w48,w4,w2,w3,w1,w0,w6],[w4,w2,w3,w1,w31,w0,w6],[w106,w4,w2,w3,w1,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 209) (nx := stop_x_8) (decHints stop_P 2381 [14059994989281211167,3599272418732880379,17518805952385500207,3396269216914423634,18387991137171235582,3439823203643248019,3454537736591571911,17600753147347000264,15834630953098907592,17924265713611785428,16293491419396213553,2368825294183337457,13983099333326828540,13096723566667358658,17359322738257752296,1949648851770777885,13479800619411475339,8006131424274008296,2428183413060198852,18206700871371305499,16767149640866593963,1057097875294579376,1057023262951795380,13511328609330706617,13514613229140806584,12808739510966923704,12364838088071039160,12361162218615319435,13237135608231476764,16769067114386670001,2965970597159944128,1008279509501271854,4506732900957429730,16769919265985694492,12803989606564268864,11090313935427055848,2350630634268059938,10024479652109299023,2281968390502067115,3328030049659185843,10064332534574095144,12361126831842896811,13455269948892875566,10531046194102844088,12329918007902367659,13333909722498800654,13900564188265916919,2428104699946351093,8871716611270602667,13455275476334065775,16771335643097838007,13334748500115272176,8002486698782668984,16767377401137129657,3430506144569922193,16769485862591404838,1984833876230976963,16265061416059866763,16263091035928536513,12335905745374603953,12747632392708758590,12748200290464514282,9852392437344955057,9365501566834107026,10064291361179415170,12361075356661951371,10529604545159080843,1953414312589237695,14119360062139332987,10050656798251266683,17920702028335283214,4819575735796534198,1955039993059806706,1048090667382991026,13310589024005426012,16767377401137129658,2492153829392108531,2606809157861487337,12370133762923672091,14045237036827907211,13454709189227780943,10055210551278615224,11272417008698470059,3362880480147491132,16471829538871933724,1980277816682674865,12340339840868121371,1048120089675475835,1047962393243609268,6854069494101436601,1949649257594869488,3326235010949385867,13730104937812124708,1986565625024211124,2169364694352274462,16641960247073447595,16912880335985589931,12325943109994853824,16912295861326387982,4962196877242615984,12804213467779248351,13455269948825450679,10064326408121607416,14484977972843951243,12808078441829195667,12805901721184212913,18162607461502531505,17483785822580290699,12833888613992899341,13236335186352509928,8867177827237605608,2200883348101630859,8787052533117784617,2427917421318903026,1949683821396565531,1056968287362694827,12329464532913007387,10992068066968017678,16072082148592982265,13308666523016987440,13311154760749594810,13311156951182915770,833833969356435896,12955060754767802809,10678280713261921216,4913673470027772127,6655364896476953787,16087717668608597947,18137175336812868656,628721676959040269,674582392315378091,14001580023400220409,4659520817499063745,4031093160362918463,13963855392849711536,17420425958187963841,10588465321500266425,6678095844941856604,3441386569248462463,10028023968485753596,2620070416837532700,1955043574226941380,12890025732950601564,3004634494014298921,2576688061100495506,14491488549882043452,14005229202704178321,17632915662299094053,1008748816738531635,13508546334424366179,13023075048038341884,13494113743282238539,5731845039241010100,10708926115213122228,17421080208001044831,17710827045006254057,9031400051373793091,14491469793973730587,17420426471609732753,3094475541555818418,17825103826969321284,13018579109100901460,16455042814130817946,12977982423151615472,11305329504569044801,13333914487564602158,13962318366985982400,17525281991453056145,13015958706826896517,14524618747062386635,13520364333157818865,11672709830675659295,13310876589196294939,16108129911975049911,13371672914797853041,11059600132836669841,17357357432364981275,8205379056363077559,5548278472412886477,16101763492643272031,14491628808644236417,1988652122940568001,14409935072152722459,13673415964067821007,13960138345267711425,11672126805745975741,14524614273503306233,13520364333157818865,18257482629758712351,10417353669832468509,17003668019983520879,6853594749911766009,16089424075719412990,8860711180602045841,1941545983885233948,16107961422152765897,13392609882328988561,2007509344666292657,10932410975476521948,1007602561200199964,10596402271080135571,10931056235335200991,2058647628854835579,18415746470011441609,11189673328228174365,17604511779679673156,14145746723651131933,16114739257784513605,11189673328106228272,12943872841052639119,17921408274214297080,6645612932823214621,11528076283803335279,12247435693390482119,3428586913416280396,6866938483119080905,4956967494428990970,1994158923938946062,5027366270448638892,17711185963735866382,4333520631817225434,13009574087879442914,3334284566591585322,12666366316756644319,6646826808387783432,1030954184089544132,3106914970176644123,16469914779850944996,4488453714109734384,1008212971596342299,5695906787991348435,3508672576051594701,14924452895205457675,5683421642596359669,4487207407087541294,16088481144069146050,2932594507244054449,16468289403889474652,13098089096846624192,4774459583271541537,10324981817427640898,6638934924976202828,4333520830558125858,17775430954548732508,5027635708713808026,13041002148589231118,13776756569255123780,11191217335991209465,13098096916836928508,1008578578506518009,13380671396586033139,18066111503650633649,15789049310689082141,13236560623484517839,1953163598145632177,13351827091610344412,14252942396157074932,9292702296388370677,16266383660926328796,5422825728243657968,14758116470481604559,13674553275791557045,12980995889159848369,14250105186456119473,1953195278489916053,14249916283318814146,3326386179085813189,1957292226761044635,2860484151498406690,17327025355583762971,15914624987827126405,13957132829950591580,13005073843268469173,15298117556206099777,13969960418585477069,4674530791072210422,2007554416895049537,1980206676715445115,1993823097436470155,3890202427409529668,2158230643895558092,6907620522334997660,14964368637761270204,14754319853291789370,13957145419894282997,13322789107571679677,1029369695199079240,2157475305538568671,8870689381309146348,12818505797363006235,4989764040581050849,5606350080183360542,122693248867884062]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 28 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w4,w2,w3,w1,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 28) (nx := stop_x_9) (decHints stop_P 46 [2025532359210569710,15510206850404642927,14828136283149115896,10312279913543992317,2069675810493886922,2806146651021840348,13546422907937815695,57662684]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17297305125094490077
def wit : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [10, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [1, 3]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [17, 13]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 3) (p3 := 27) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127602__k13

theorem PEqualNP.Outside.V_meta_127602__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17297305125094490077 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17297305125094490077 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127602__k13.upper, PEqualNP.Outside.V_meta_127602__k13.lower⟩
