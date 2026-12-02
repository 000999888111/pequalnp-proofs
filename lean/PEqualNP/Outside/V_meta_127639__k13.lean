import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127639__k13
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
def w1 : Nat := 12297829382473034410
def w2 : Nat := 17361641481138401520
def w3 : Nat := 18446744069414584320
def w4 : Nat := 18374966859414961920
def w5 : Nat := 14699973487531969536
def w6 : Nat := 14757395258967641292
def w7 : Nat := 280375465148160
def w8 : Nat := 18446686903399861248
def w9 : Nat := 4278255360
def w10 : Nat := 18446742978492890880
def w11 : Nat := 18446744073709486080
def w12 : Nat := 281470681808640
def w13 : Nat := 1085086035472220160
def w14 : Nat := 18446744073692839680
def w15 : Nat := 3746713415867891712
def w16 : Nat := 17361587673788104704
def w17 : Nat := 12297791268933240832
def w18 : Nat := 17361376567555522560
def w19 : Nat := 18446744073456844800
def w20 : Nat := 18446744069414649600
def w21 : Nat := 18446727516610621680
def w22 : Nat := 264913582878960
def w23 : Nat := 12297829379778152970
def w24 : Nat := 18446462603027808000
def w25 : Nat := 1085099229611756544
def w26 : Nat := 4042322160
def w27 : Nat := 3526372316402430192
def w28 : Nat := 18446744072837188608
def w29 : Nat := 18226345803934399728
def w30 : Nat := 18374686483949813760
def w31 : Nat := 65280
def w32 : Nat := 723401728380766730
def w33 : Nat := 4294901760
def w34 : Nat := 12297828652328593920
def w35 : Nat := 18446726485818470400
def w36 : Nat := 11574427654092267680
def w37 : Nat := 17294086455919964160
def w38 : Nat := 71776119077928960
def w39 : Nat := 12297829379609766570
def w40 : Nat := 723578337436019370
def w41 : Nat := 14757394382794312704
def w42 : Nat := 6148895634466620416
def w43 : Nat := 4294967040
def w44 : Nat := 224300372118528
def w45 : Nat := 12297829381891459072
def w46 : Nat := 14699749187159851008
def w47 : Nat := 17361640450346250240
def w48 : Nat := 18446744073441177600
def w49 : Nat := 18446744073456906480
def w50 : Nat := 868082074056920076
def w51 : Nat := 2497847057451721386
def w52 : Nat := 14757395258954271744
def w53 : Nat := 1080880403494997760
def w54 : Nat := 3674993371882992384
def w55 : Nat := 12297641735351828480
def w56 : Nat := 187647121205930
def w57 : Nat := 12249977906276641280
def w58 : Nat := 18446687779573189836
def w59 : Nat := 57421771435671756
def w60 : Nat := 864704322795998208
def w61 : Nat := 3746770586177568768
def w62 : Nat := 14757170082422194176
def w63 : Nat := 17361377598347673840
def w64 : Nat := 18374966855136771840
def w65 : Nat := 4294953984
def w66 : Nat := 225176545447116
def w67 : Nat := 13835269164735971328
def w68 : Nat := 17361657973812822000
def w69 : Nat := 18226332609794863344
def w70 : Nat := 18446462603027804400
def w71 : Nat := 18446744069615913984
def w72 : Nat := 1085102528146640640
def w73 : Nat := 3746993791333039872
def w74 : Nat := 9838263505978427528
def w75 : Nat := 12297829379609766400
def w76 : Nat := 72056494543077120
def w77 : Nat := 9946914504871414282
def w78 : Nat := 14920368394347727872
def w79 : Nat := 2497996591033133738
def w80 : Nat := 18446612136609155072
def w81 : Nat := 4294963440
def w82 : Nat := 1081144286285725440
def w83 : Nat := 2459565876494606882
def w84 : Nat := 3746937716240010240
def w85 : Nat := 6125175870115086080
def w86 : Nat := 18226291996584102912
def w87 : Nat := 18374966859414896640
def w88 : Nat := 18446516410378039536
def w89 : Nat := 18446744072837136384
def w90 : Nat := 18446744073692774400
def w91 : Nat := 281470681805040
def w92 : Nat := 47851476196393130
def w93 : Nat := 9799982325021313024
def w94 : Nat := 13889313184910721216
def w95 : Nat := 17294102948594384640
def w96 : Nat := 18432388630850633676
def w97 : Nat := 18446462603027794944
def w98 : Nat := 18446673709260324864
def w99 : Nat := 67555025218437360
def w100 : Nat := 3526583422635012336
def w101 : Nat := 3746767223218188528
def w102 : Nat := 12297829379609725450
def w103 : Nat := 17723071912712929280
def w104 : Nat := 18374950366740541440
def w105 : Nat := 18446463333172183210
def w106 : Nat := 71776995251257548
def w107 : Nat := 1085350949055099120
def w108 : Nat := 1152640029898506240
def w109 : Nat := 3746770586126266608
def w110 : Nat := 12297829382461893120
def w111 : Nat := 14699973488404319232
def w112 : Nat := 17216961135462248174
def w113 : Nat := 17361588498421825728
def w114 : Nat := 18446744069414588160
def w115 : Nat := 18446744069666246400
def w116 : Nat := 18446744073709538304
def w117 : Nat := 18446744073709551360
def w118 : Nat := 3422604288
def w119 : Nat := 53807350296816
def w120 : Nat := 281470681804800
def w121 : Nat := 3472328296227680304
def w122 : Nat := 3689292520605548544
def w123 : Nat := 3746770586126254080
def w124 : Nat := 6148914326164296960
def w125 : Nat := 14699974363705298124
def w126 : Nat := 14920144093975609344
def w127 : Nat := 18446463633819894000
def w128 : Nat := 18446473641093696010
def w129 : Nat := 18446744072635858944
def w130 : Nat := 251723520
def w131 : Nat := 3435973836
def w132 : Nat := 16492674420480
def w133 : Nat := 16557098929920
def w134 : Nat := 263882790727680
def w135 : Nat := 281251638476748
def w136 : Nat := 3689348595698578176
def w137 : Nat := 4611404544524353536
def w138 : Nat := 12252792698994076170
def w139 : Nat := 12297829379609722880
def w140 : Nat := 12297829382304563200
def w141 : Nat := 14699973488353017072
def w142 : Nat := 14700027294882266352
def w143 : Nat := 14703351238792891404
def w144 : Nat := 14719114078010526788
def w145 : Nat := 14920355200208191488
def w146 : Nat := 17361658038237331440
def w147 : Nat := 17581771474371280896
def w148 : Nat := 17654379923751630080
def w149 : Nat := 18374966859163299840
def w150 : Nat := 18374966859431673600
def w151 : Nat := 18389322083230547712
def w152 : Nat := 18442520853841248000
def w153 : Nat := 18446462602775101440
def w154 : Nat := 18446475797167279104
def w155 : Nat := 18446743854666219468
def w156 : Nat := 4026593280
def w157 : Nat := 4278190080
def w158 : Nat := 186916976765440
def w159 : Nat := 278107722415344
def w160 : Nat := 281470681743360
def w161 : Nat := 281470681795584
def w162 : Nat := 1085366410937368320
def w163 : Nat := 3526582391842861056
def w164 : Nat := 4919131752989213764
def w165 : Nat := 12150897202622933152
def w166 : Nat := 12297642465496268970
def w167 : Nat := 12297829379620907690
def w168 : Nat := 12297829379743942656
def w169 : Nat := 14757395258967591948
def w170 : Nat := 17207390840222969548
def w171 : Nat := 17361641481138339840
def w172 : Nat := 17361641481138388992
def w173 : Nat := 17361656943020670720
def w174 : Nat := 18226067696211984384
def w175 : Nat := 18226080890351520768
def w176 : Nat := 18422817605466914560
def w177 : Nat := 18446463697991762160
def w178 : Nat := 18446479095702163200
def w179 : Nat := 18446744069430313200
def w180 : Nat := 18446744069667225600
def w181 : Nat := 18446744070235631856
def w182 : Nat := 18446744070286934016
def w183 : Nat := 18446744073441181440
def w184 : Nat := 18446744073456845040
def w185 : Nat := 18446744073708568320
def w186 : Nat := 18446744073709547520
def w187 : Nat := 61680
def w188 : Nat := 730144440490
def w189 : Nat := 38113539793578
def w190 : Nat := 264913582878720
def w191 : Nat := 48038393173158570
def w192 : Nat := 71777214293606400
def w193 : Nat := 71777214294589440
def w194 : Nat := 768438411859724970
def w195 : Nat := 1080933180053143296
def w196 : Nat := 1085102592571146240
def w197 : Nat := 6124988953138320640
def w198 : Nat := 6125026336533673728
def w199 : Nat := 6148952804770739968
def w200 : Nat := 9946912262898485248
def w201 : Nat := 11577242446809702570
def w202 : Nat := 12297829236444146312
def w203 : Nat := 12297829379777497600
def w204 : Nat := 14699973484109417472
def w205 : Nat := 14699973487531969740
def w206 : Nat := 14700030657841659648
def w207 : Nat := 14846905667382070794
def w208 : Nat := 15046755950319947984
def w209 : Nat := 17361376567555522800
def w210 : Nat := 17361517305043910656
def w211 : Nat := 17364456273855836410
def w212 : Nat := 17365598692207165440
def w213 : Nat := 17721934948970067440
def w214 : Nat := 17940362863843014904
def w215 : Nat := 18374966855388368640
def w216 : Nat := 18374966859163238400
def w217 : Nat := 18374967890207113200
def w218 : Nat := 18422818335611355050
def w219 : Nat := 18432107379212156928
def w220 : Nat := 18442521884633399280
def w221 : Nat := 18446740710750158064
def w222 : Nat := 18446744069414636544
def w223 : Nat := 18446744069414645760
def w224 : Nat := 18446744070840678144
def w225 : Nat := 18446744073541058560
def w226 : Nat := 251662080
def w227 : Nat := 855703296
def w228 : Nat := 2863311530
def w229 : Nat := 4026597120
def w230 : Nat := 4042326000
def w231 : Nat := 4243651824
def w232 : Nat := 1030792151280
def w233 : Nat := 57170309689584
def w234 : Nat := 225176545446912
def w235 : Nat := 262559940800204
def w236 : Nat := 280375716806400
def w237 : Nat := 280379491680000
def w238 : Nat := 280379507408880
def w239 : Nat := 281470681755888
def w240 : Nat := 72000419450047488
def w241 : Nat := 720856316012199680
def w242 : Nat := 723577650241251850
def w243 : Nat := 723578337436019210
def w244 : Nat := 1085086035472223232
def w245 : Nat := 1085086035472285440
def w246 : Nat := 1085094831565244416
def w247 : Nat := 1085099281151364108
def w248 : Nat := 1085102592571149312
def w249 : Nat := 1085349918262947840
def w250 : Nat := 1085367506153045760
def w251 : Nat := 1152657617789583360
def w252 : Nat := 2497958477493340160
def w253 : Nat := 2497995860888693248
def w254 : Nat := 3526529615284715520
def w255 : Nat := 3746770585305219072
def w256 : Nat := 5497853135693827148
def w257 : Nat := 5787213827046133840
def w258 : Nat := 5832250510525092080
def w259 : Nat := 6124988953306136320
def w260 : Nat := 6124988953708754688
def w261 : Nat := 6148820867675914240
def w262 : Nat := 6148820868257480704
def w263 : Nat := 6148820870370754560
def w264 : Nat := 6872211557990727680
def w265 : Nat := 8646629811587842048
def w266 : Nat := 11529495424217972480
def w267 : Nat := 11574438692158220970
def w268 : Nat := 11596770073971261680
def w269 : Nat := 11719107999768421026
def w270 : Nat := 12297652773417781770
def w271 : Nat := 12297818344407081120
def w272 : Nat := 12297827140500105376
def w273 : Nat := 12297829379609725440
def w274 : Nat := 12297829379788638890
def w275 : Nat := 12297829382473025536
def w276 : Nat := 14178673876263027908
def w277 : Nat := 14699973487531917312
def w278 : Nat := 14699973487532756172
def w279 : Nat := 14699973487545338880
def w280 : Nat := 14754017507706719424
def w281 : Nat := 14757170082422194380
def w282 : Nat := 14771750482783227084
def w283 : Nat := 17361376567555571712
def w284 : Nat := 17361393124654452480
def w285 : Nat := 17361464872083148880
def w286 : Nat := 17361658038221602560
def w287 : Nat := 17582039750896841472
def w288 : Nat := 18014673391583296000
def w289 : Nat := 18085043209519168250
def w290 : Nat := 18226345803934396656
def w291 : Nat := 18374702976624234240
def w292 : Nat := 18374910784321932288
def w293 : Nat := 18374966855136706560
def w294 : Nat := 18374967589559402410
def w295 : Nat := 18378908608601456640
def w296 : Nat := 18384537154654240546
def w297 : Nat := 18432332555757604044
def w298 : Nat := 18446462598985482240
def w299 : Nat := 18446462599001210880
def w300 : Nat := 18446462599605190656
def w301 : Nat := 18446462602776084480
def w302 : Nat := 18446462603027746560
def w303 : Nat := 18446462603027804160
def w304 : Nat := 18446500716567536298
def w305 : Nat := 18446614378582084106
def w306 : Nat := 18446639212082995360
def w307 : Nat := 18446650250148907530
def w308 : Nat := 18446650250148939776
def w309 : Nat := 18446686899104907264
def w310 : Nat := 18446686903147216896
def w311 : Nat := 18446686903348546560
def w312 : Nat := 18446731983376610560
def w313 : Nat := 18446744069414646000
def w314 : Nat := 18446744069666307840
def w315 : Nat := 18446744073692835840
def w316 : Nat := 18446744073709486320
def w317 : Nat := 18446744073709547760
def w318 : Nat := 65520
def w319 : Nat := 16776960
def w320 : Nat := 168471210
def w321 : Nat := 202165452
def w322 : Nat := 872349696
def w323 : Nat := 4076925696
def w324 : Nat := 4278251520
def w325 : Nat := 4293984240
def w326 : Nat := 4294902000
def w327 : Nat := 4294963200
def w328 : Nat := 17587891077120
def w329 : Nat := 57170309677056
def w330 : Nat := 70364449226496
def w331 : Nat := 224592429894724
def w332 : Nat := 264226388111440
def w333 : Nat := 268276542272256
def w334 : Nat := 269380348867840
def w335 : Nat := 280375465144320
def w336 : Nat := 281406257299440
def w337 : Nat := 14355223815585792
def w338 : Nat := 48037663028718080
def w339 : Nat := 57421917464559854
def w340 : Nat := 57646071807790284
def w341 : Nat := 66991920646062284
def w342 : Nat := 66992066674950382
def w343 : Nat := 67555029497610480
def w344 : Nat := 67818908009165040
def w345 : Nat := 70369817935872250
def w346 : Nat := 71776119077994240
def w347 : Nat := 71776265106817058
def w348 : Nat := 71777214294654720
def w349 : Nat := 147117584998378154
def w350 : Nat := 220411399490178816
def w351 : Nat := 578721382704613384
def w352 : Nat := 633891319966337228
def w353 : Nat := 723671108729634570
def w354 : Nat := 778571665642490574
def w355 : Nat := 864971504121609984
def w356 : Nat := 864972599338270464
def w357 : Nat := 922126094231669964
def w358 : Nat := 1012762419733073422
def w359 : Nat := 1084258154755919628
def w360 : Nat := 1085086035472281840
def w361 : Nat := 1085086038693497856
def w362 : Nat := 1085099281151364096
def w363 : Nat := 1085102592571150080
def w364 : Nat := 1085102592571207920
def w365 : Nat := 1085153036962053360
def w366 : Nat := 1085310335844338688
def w367 : Nat := 2497808943911927808
def w368 : Nat := 2521771846362145314
def w369 : Nat := 3038287259199220266
def w370 : Nat := 3074316605982386858
def w371 : Nat := 3399987921526140672
def w372 : Nat := 3472328296240263408
def w373 : Nat := 3472329120861401328
def w374 : Nat := 3675217672255110912
def w375 : Nat := 3689292520618917888
def w376 : Nat := 3689349690864709872
def w377 : Nat := 3689573991233679360
def w378 : Nat := 3746713415867904240
def w379 : Nat := 3746713415867956992
def w380 : Nat := 3746713419290509056
def w381 : Nat := 3746749287434756256
def w382 : Nat := 3746751529407676938
def w383 : Nat := 3746769490960921344
def w384 : Nat := 3746770585305231600
def w385 : Nat := 3746770586176598784
def w386 : Nat := 3746770586177634048
def w387 : Nat := 3746994886532988672
def w388 : Nat := 3746994886549700352
def w389 : Nat := 4611474908956868352
def w390 : Nat := 4957412933946328268
def w391 : Nat := 4973456131449242624
def w392 : Nat := 6124988955822716160
def w393 : Nat := 6125164874998805760
def w394 : Nat := 6129774027743515904
def w395 : Nat := 6147507294877799760
def w396 : Nat := 6148895637161493504
def w397 : Nat := 6148914326745872128
def w398 : Nat := 6148914328859178240
def w399 : Nat := 6148914689871971328
def w400 : Nat := 6196671613727866880
def w401 : Nat := 6196766167348019200
def w402 : Nat := 6845575888801652480
def w403 : Nat := 8102099357864587376
def w404 : Nat := 8499699873710669824
def w405 : Nat := 8574984534393648896
def w406 : Nat := 9259542123273814144
def w407 : Nat := 9800020438561106602
def w408 : Nat := 9857404096456984780
def w409 : Nat := 9982943301898766858
def w410 : Nat := 9982943851646192138
def w411 : Nat := 10091594850547567628
def w412 : Nat := 11596945995831746800
def w413 : Nat := 11721359833942368938
def w414 : Nat := 12249790989299875840
def w415 : Nat := 12249978636421081770
def w416 : Nat := 12259548055487031808
def w417 : Nat := 12295013902560832000
def w418 : Nat := 12295014589755599520
def w419 : Nat := 12297679848891622058
def w420 : Nat := 12297791853048793088
def w421 : Nat := 12297793510906169866
def w422 : Nat := 12297828695278266890
def w423 : Nat := 12297829379609757696
def w424 : Nat := 12297829379620907520
def w425 : Nat := 12297829381891467946
def w426 : Nat := 12297829381900371968
def w427 : Nat := 12297829382472378880
def w428 : Nat := 12297829382472993290
def w429 : Nat := 12297829382473034240
def w430 : Nat := 13473135045719503088
def w431 : Nat := 13835339529185197824
def w432 : Nat := 13892690936171643084
def w433 : Nat := 13902824189954408688
def w434 : Nat := 14700011601071763114
def w435 : Nat := 14700029562624999168
def w436 : Nat := 14738254668480695304
def w437 : Nat := 14757170666537746568
def w438 : Nat := 14757320200119126024
def w439 : Nat := 14757395255531667456
def w440 : Nat := 14757395258765475840
def w441 : Nat := 14757395258966854656
def w442 : Nat := 14757395258967641088
def w443 : Nat := 14757432788391882478
def w444 : Nat := 14757451334060670924
def w445 : Nat := 14766965554206919918
def w446 : Nat := 14771525306237779968
def w447 : Nat := 14902075604643794638
def w448 : Nat := 14974187289504055296
def w449 : Nat := 15914838024376868060
def w450 : Nat := 15948653659115814912
def w451 : Nat := 15982393049595305420
def w452 : Nat := 15986934255957377024
def w453 : Nat := 15987177248027172096
def w454 : Nat := 16095807897365105664
def w455 : Nat := 16204198715729174752
def w456 : Nat := 17050888365133589664
def w457 : Nat := 17149969068787297792
def w458 : Nat := 17197782431443897344
def w459 : Nat := 17207128280282169344
def w460 : Nat := 17216923606038006988
def w461 : Nat := 17294086456188334080
def w462 : Nat := 17294089754454848256
def w463 : Nat := 17361377254750290080
def w464 : Nat := 17361393124654452720
def w465 : Nat := 17361394091022094320
def w466 : Nat := 17361588498421825536
def w467 : Nat := 17361605609571536976
def w468 : Nat := 17361640793943634000
def w469 : Nat := 17361641274979971264
def w470 : Nat := 17361641481138401280
def w471 : Nat := 17361643723111330554
def w472 : Nat := 17361644844097781760
def w473 : Nat := 17361658038237315072
def w474 : Nat := 17364192047467724970
def w475 : Nat := 17365863670214492160
def w476 : Nat := 17506321826814554866
def w477 : Nat := 17582035357162008576
def w478 : Nat := 17582038655696892672
def w479 : Nat := 17582039746819977984
def w480 : Nat := 17582039750913490944
def w481 : Nat := 17723287416992023552
def w482 : Nat := 18062513142518968320
def w483 : Nat := 18062524867779689130
def w484 : Nat := 18082228416801733360
def w485 : Nat := 18084954904823073290
def w486 : Nat := 18226068727004135664
def w487 : Nat := 18226331579002712064
def w488 : Nat := 18229723503655714032
def w489 : Nat := 18229723555194535152
def w490 : Nat := 18229723555195321596
def w491 : Nat := 18299682198731982848
def w492 : Nat := 18299756965522689024
def w493 : Nat := 18374686483949875200
def w494 : Nat := 18374779942438196480
def w495 : Nat := 18374862405810298880
def w496 : Nat := 18374966855136768000
def w497 : Nat := 18377781652132396810
def w498 : Nat := 18379188984066604800
def w499 : Nat := 18379189048491048960
def w500 : Nat := 18398611856975790080
def w501 : Nat := 18413248040372076424
def w502 : Nat := 18422818335600869130
def w503 : Nat := 18437172829282500352
def w504 : Nat := 18442240478376099840
def w505 : Nat := 18442294285726396656
def w506 : Nat := 18442521884633333760
def w507 : Nat := 18446462598732840960
def w508 : Nat := 18446462598749552640
def w509 : Nat := 18446462602155393024
def w510 : Nat := 18446462602759372800
def w511 : Nat := 18446462603011031040
def w512 : Nat := 18446462603027804928
def w513 : Nat := 18446463697372053504
def w514 : Nat := 18446463697976033280
def w515 : Nat := 18446474328288463530
def w516 : Nat := 18446500132451983906
def w517 : Nat := 18446515585744318704
def w518 : Nat := 18446518678120772352
def w519 : Nat := 18446519773084791024
def w520 : Nat := 18446519773320721152
def w521 : Nat := 18446519773337432304
def w522 : Nat := 18446556061516134144
def w523 : Nat := 18446649520004508160
def w524 : Nat := 18446650250148904960
def w525 : Nat := 18446686902578826240
def w526 : Nat := 18446687779573189632
def w527 : Nat := 18446689145372790282
def w528 : Nat := 18446727513188020464
def w529 : Nat := 18446727516593909760
def w530 : Nat := 18446730879570014976
def w531 : Nat := 18446738211079188480
def w532 : Nat := 18446742975070286592
def w533 : Nat := 18446742978240245760
def w534 : Nat := 18446742978492829440
def w535 : Nat := 18446742978492887040
def w536 : Nat := 18446743124521778978
def w537 : Nat := 18446744069431296000
def w538 : Nat := 18446744069431361280
def w539 : Nat := 18446744069682954240
def w540 : Nat := 18446744071411103488
def w541 : Nat := 18446744072850505728
def w542 : Nat := 18446744072850557952
def w543 : Nat := 18446744073127919616
def w544 : Nat := 18446744073457827840
def w545 : Nat := 18446744073525064960
def w546 : Nat := 18446744073658171392
def w547 : Nat := 18446744073692778240
def w548 : Nat := 18446744073693757440
def w549 : Nat := 18446744073708503040
def w550 : Nat := 18446744073709489920

def s0_T : Nat := 2170205185142300190
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16]
def s0_QM : List Nat := [1,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3,4]]
def s0_d_1 : List (List Nat) := [[w112,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w1,w112,w2],[w6,w112,w2],[w112,w2],[w83,w6,w2],[w164,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [14]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 5 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w1,w6,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 5) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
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
def s1_d_1 : List (List Nat) := [[w74,w36],[w32,w83]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w74,w1,w2],[w83,w1,w2],[w36,w1,w6],[w32,w1,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 4 [4112]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w1,w6,w2]]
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
def s2_d_1 : List (List Nat) := [[w6,w455],[w449,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w6,w112,w2],[w83,w6,w2],[w36,w6,w2],[w257,w6,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w1,w6,w2]]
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
def s3_d_2 : List (List Nat) := [[w1,w6,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 4485090715960753726
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,16,32]
def s4_QM : List Nat := [1,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 5 3 8 4681 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w6,w476],[w447,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w6,w112,w2],[w83,w6,w2],[w6,w2,w289],[w32,w6,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w1,w6,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [12816]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 7957419012188434030
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32,64]
def s5_QM : List Nat := [1,16,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w1,w276],[w269,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w36,w1,w6],[w32,w1,w6],[w1,w94,w6],[w50,w1,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w1,w6,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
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
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3 : List (List Nat) := [[w1,w6,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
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
def s7_d_2 : List (List Nat) := [[w1,w6,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 210546495264129772
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(3689348814741910323,4,[0,2,3],false),(12297829382473034410,4,[1,2,3],false)]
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
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5,6,7,9],[0,1,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,32,64,128,512]
def s8_QM : List Nat := [1,2,16,256,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[1,0,2]]
def s8_d_5 : List (List Nat) := [[w1,w6,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 12 [16248426576077525984,1]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 255020220199601034
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s9_B s7_B s7_L (by decide +kernel)
def s9_Z : List SliceD := [(1085102592571150095,3,[0,3,1],false),(12297829382473034410,3,[3,2,1],true)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,128,256,512]
def s9_QM : List Nat := [1,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_3 : List (List Nat) := [[w92,w6,w2,w4],[w1,w6,w490,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 2 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w1,w6,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 2) (nx := s9_x_3) (decHints s9_P 4 [801]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 574780672900204538
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (1085102592571150095,4,[3,0,1],false) := mkSlice (w := 0) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(1085102592571150095,4,[3,0,1],false),(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(1,0,2)]),(1,[(2,0,2)]),(2,[(1,0,1)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,32,64,128,256,512,1024]
def s10_QM : List Nat := [1,4,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 6 6 127 9 7 128 72624976668147841 9223372036854775807 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,6,3,4,5,7,8,9]]
def s10_d_2 : List (List Nat) := [[w74,w211,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [6]) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 1 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w1,w6,w211,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 1) (nx := s10_x_2) (decHints s10_P 1 [3]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 1 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w57,w1,w6,w2,w4],[w1,w6,w2,w4,w218],[w92,w1,w6,w2,w4],[w197,w1,w6,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 1) (nx := s10_x_3) (decHints s10_P 12 [20135631000609]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 4 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w1,w6,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 4) (nx := s10_x_4) (decHints s10_P 17 [1432312302232740321,1966638]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 770127287490185904
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(1,[(2,0,1)]),(0,[(0,0,2)]),(1,[(0,0,2)]),(1,[(2,0,2)]),(0,[(3,0,2)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[4,5,7,9,11],[0,1,2,3,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [16,32,128,512,2048]
def s11_QM : List Nat := [1,2,4,8,64,256,1024,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 10 10 2047 5 11 2048 17600780175361 36028797018963967 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,10,11,18,12,13,14,15,16,17,2,3,4,5,6],[7,8,9,19,20,21]]
def s11_d_2 : List (List Nat) := [[w164,w2,w288],[w164,w213,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 2 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w1,w6,w2,w288],[w345,w1,w6,w2],[w1,w6,w213,w4],[w412,w1,w6,w4],[w6,w2,w483,w4],[w194,w6,w2,w4],[w418,w6,w2,w4],[w395,w6,w2,w4],[w99,w53,w1,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 2) (nx := s11_x_2) (decHints s11_P 2 [50]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 9 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w36,w1,w6,w2,w4],[w1,w6,w2,w289,w4],[w32,w1,w6,w2,w4],[w257,w1,w6,w2,w4],[w57,w1,w6,w2,w4],[w1,w6,w2,w4,w218],[w92,w1,w6,w2,w4],[w197,w1,w6,w2,w4],[w1,w6,w37,w2,w4],[w1,w6,w2,w4,w220],[w99,w1,w6,w2,w4],[w53,w1,w6,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 9) (nx := s11_x_3) (decHints s11_P 42 [4263502786766506753,102176521884205328,1445673798447102821,64]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 12 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w1,w6,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 12) (nx := s11_x_4) (decHints s11_P 24 [16188619204261183758,772851894539321362]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 772942080207620794
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,4,5,7,9,11],[0,2,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,16,32,128,512,2048]
def s12_QM : List Nat := [1,4,64,256,1024,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := [[w1,w6,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 791519712142691068
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,4,5,6,7,9,11],[0,1,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,16,32,64,128,512,2048]
def s13_QM : List Nat := [1,2,256,1024,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w1,w6,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [110]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 2930762177393207468
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (14757395258967641292,4,[2,3,0],true) := mkSlice (w := 2) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s14_B s7_B s7_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(14757395258967641292,4,[2,3,0],true),(18374966859414961920,4,[0,1,2],false),(71777214294589695,3,[0,1,2],false)]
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
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(0,0,1)]),(2,[(0,0,2)]),(2,[(2,0,2)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(2,[(2,0,1)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,5,7,11,13],[0,1,4,6,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,32,128,2048,8192]
def s14_QM : List Nat := [1,2,16,64,256,512,1024,4096,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 11 11 1023 6 10 1024 1127000493261825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[1,2,3,0,11,12,13,15,17,18,8,21,7,14,16,20],[22,23,37,5,19,24,4,6,10,25,29,30,31,32,39,40],[9,26,27,28,33,34,35,36,38,41,42,43,44,45,46,47],[48,49,50]]
def s14_d_2 : List (List Nat) := [[w50,w1,w207],[w50,w165,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 1) rfl rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 2 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w50,w74,w36,w4],[w59,w74,w36,w2],[w36,w6,w2,w148],[w256,w1,w5,w2],[w50,w36,w1,w5],[w352,w1,w6,w2],[w32,w50,w1,w5],[w1,w6,w207,w2],[w354,w1,w6,w2],[w411,w1,w2,w4],[w50,w27,w1,w4],[w50,w1,w5,w29],[w50,w27,w1,w5],[w165,w6,w2,w4],[w165,w5,w6,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 2) (nx := s14_x_2) (decHints s14_P 4 [21828]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 15 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w406,w1,w6,w2,w4],[w1,w6,w2,w214,w4],[w351,w1,w6,w2,w4],[w403,w1,w6,w2,w4],[w74,w36,w6,w2,w4],[w50,w74,w1,w2,w4],[w59,w74,w1,w2],[w32,w36,w6,w2,w4],[w256,w1,w6,w2,w4],[w36,w57,w6,w2,w4],[w36,w1,w94,w6,w4],[w50,w36,w1,w6,w4],[w36,w1,w5,w6,w2],[w59,w36,w1,w6,w2],[w1,w276,w6,w2,w4],[w32,w1,w6,w2,w497],[w32,w1,w6,w2,w148],[w1,w6,w2,w148],[w32,w1,w94,w6,w4],[w32,w50,w1,w6,w4],[w32,w1,w5,w6,w2],[w59,w32,w1,w6,w2],[w390,w1,w6,w2,w4],[w1,w6,w2,w484,w4],[w258,w1,w6,w2,w4],[w369,w1,w6,w2,w4],[w50,w1,w94,w2,w4],[w269,w1,w6,w2,w4],[w50,w1,w5,w2,w4],[w50,w1,w5,w2],[w51,w1,w6,w2,w4],[w1,w6,w2,w29,w4],[w27,w1,w6,w2,w4],[w51,w1,w5,w6,w2],[w1,w5,w6,w2,w29],[w27,w1,w5,w6,w2],[w194,w1,w6,w2,w4],[w357,w1,w6,w2,w4],[w201,w1,w6,w2,w4],[w1,w432,w6,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 15) (nx := s14_x_3) (decHints s14_P 97 [13520549579935789584,522427113804965120,2572219910508926763,5404636322657305346,6595240252507488786,2355400350507933803,2788010768293686235,8224]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 40 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w74,w1,w6,w2,w4],[w36,w1,w6,w2,w4],[w32,w1,w6,w2,w4],[w57,w1,w6,w2,w4],[w1,w94,w6,w2,w4],[w50,w1,w6,w2,w4],[w1,w5,w6,w2,w4],[w1,w5,w6,w2],[w59,w1,w6,w2],[w1,w6,w37,w2,w4],[w53,w1,w6,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 40) (nx := s14_x_4) (decHints s14_P 233 [230265371734838832,304428041616687987,12939091808488733104,4146561450281470772,2864537217571663878,14640107330751838604,4306193489034621387,14714422244542395571,9308525700296883,2369029589681889403,13970301337100071441,81366329040307395,1228923875246288834,7718609135392133408,275332142955437083,9231833947566001182,5562541518803874272,2166809841288356371,2387215459644420898,14754081]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
theorem s14_n_5 : 11 = s14_d_5.length := rfl
def s14_d_6 : List (List Nat) := [[w1,w6,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 11) (nx := s14_x_5) (decHints s14_P 26 [12714527249311019060,49843819626141699]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 7 := lowSearch s14_B s14_l_6 (by decide +kernel)

def s15_T : Nat := 3241515293398019324
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s15_B s5_B s5_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,4,5,6,7,10,11,13],[0,1,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192]
def s15_QM : List Nat := [1,2,256,512,4096,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w1,w6,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [110]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 3381691970726276846
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s16_B s3_B s3_L (by decide +kernel)
def s16_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s16_QM : List Nat := [1,16,256,4096,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := [[w1,w6,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 4539134736135503614
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def s17_QM : List Nat := [1,256,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 15 12 4 16 18764998447377 281474976710655 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w1,w6,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [110]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 9865848474609289450
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s18_B s6_B s6_L (by decide +kernel)
def s18_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,5,6,7,11,15],[0,2,4,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,32,64,128,2048,32768]
def s18_QM : List Nat := [1,4,16,256,512,1024,4096,8192,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w1,w6,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [78]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 9867537350239750384
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s19_B s7_B s7_L (by decide +kernel)
def s19_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [16,32,64,128,2048,32768]
def s19_QM : List Nat := [1,2,4,8,256,512,1024,4096,8192,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := [[w1,w6,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 9870352142957185274
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s20_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3 : List (List Nat) := [[w1,w6,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 12154274953883855020
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,8,32,128,2048,8192,32768]
def s21_QM : List Nat := [1,2,16,64,256,512,1024,4096,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := []
def s21_d_3 : List (List Nat) := [[w1,w6,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 12154837912427341998
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s22_B s6_B s6_L (by decide +kernel)
def s22_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,5,7,11,13,15],[0,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,32,128,2048,8192,32768]
def s22_QM : List Nat := [1,16,64,256,512,1024,4096,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,15,13,14]]
def s22_d_3 : List (List Nat) := [[w1,w6,w214,w4],[w1,w6,w2,w501],[w405,w1,w6,w2],[w358,w1,w6,w4],[w1,w6,w457,w2],[w342,w1,w6,w2],[w1,w445,w2,w4],[w1,w144,w2,w4],[w1,w6,w211,w4],[w1,w451,w2,w4],[w408,w1,w2,w4],[w1,w6,w213,w4],[w1,w6,w29,w4],[w359,w1,w6,w4],[w59,w54,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 15 = s22_d_3.length := rfl
def s22_d_4 : List (List Nat) := [[w74,w1,w6,w2,w4],[w1,w6,w112,w2,w4],[w83,w1,w6,w2,w4],[w164,w1,w6,w2,w4],[w57,w1,w6,w2,w4],[w1,w6,w2,w4,w218],[w92,w1,w6,w2,w4],[w197,w1,w6,w2,w4],[w1,w5,w6,w2,w4],[w1,w6,w2,w4,w96],[w59,w1,w6,w2,w4],[w54,w1,w6,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 15) (nx := s22_x_3) (decHints s22_P 22 [12734501373467439617,47464941894401]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 12 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w1,w6,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 12) (nx := s22_x_4) (decHints s22_P 18 [12195194145238696737,65018635]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 12320910682756000508
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s23_B s7_B s7_L (by decide +kernel)
def s23_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,8,16,32,64,128,512,2048,8192,32768]
def s23_QM : List Nat := [1,2,256,1024,4096,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_3 : List (List Nat) := [[w1,w6,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 12460524401540771052
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def s24_QM : List Nat := [1,2,16,256,512,4096,16384]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := []
def s24_d_3 : List (List Nat) := [[w1,w6,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 16918593107414149834
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def s25_QM : List Nat := [1,4,16,32,256,1024,4096]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := []
def s25_d_3 : List (List Nat) := [[w1,w6,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 17220338886723170042
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := fun _ h => by cases h
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def s26_QM : List Nat := [1,4,256,4096]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 15 12 4 16 18764998447377 281474976710655 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := []
def s26_d_3 : List (List Nat) := [[w1,w6,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 13487485802769100
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,10,14),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (3689348814741910323,6,[0,2,4,3],false) := mkSlice (w := 0) s27_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s27_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s27_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (71777214294589695,5,[0,1,4,2],false) := mkSlice (w := 0) s27_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (1085102592571150095,5,[0,1,4,3],false) := mkSlice (w := 0) s27_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s27_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (47851476196393130,4,[4,1,2],false) := mkSlice (w := 1) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (67555025218437360,4,[0,1,4],false) := mkSlice (w := 4) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SliceProp true s27_R s27_T (217020518514230019,4,[0,4,3],false) := mkSlice (w := 0) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_9 : SliceProp true s27_R s27_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_10 : SliceProp true s27_R s27_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_11 : SliceProp true s27_R s27_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_12 : SliceProp true s27_R s27_T (16557098929935,3,[0,1,3],false) := mkSlice (w := 0) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_13 : SliceProp true s27_R s27_T (23925738098196565,3,[1,4,2],false) := mkSlice (w := 0) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_14 : SliceProp true s27_R s27_T (4919131752989213764,3,[4,3,2],true) := mkSlice (w := 2) s27_B s7_B s7_L (by decide +kernel)
def s27_Z : List SliceD := [(3689348814741910323,6,[0,2,4,3],false),(12297829382473034410,6,[1,2,3,4],false),(17361641481138401520,6,[0,1,3,4],false),(71777214294589695,5,[0,1,4,2],false),(1085102592571150095,5,[0,1,4,3],false),(6148914691236517205,5,[1,2,3,4],false),(47851476196393130,4,[4,1,2],false),(67555025218437360,4,[0,1,4],false),(217020518514230019,4,[0,4,3],false),(723401728380766730,4,[1,3,4],false),(3472328296227680304,4,[0,3,4],false),(11574427654092267680,4,[1,3,4],false),(16557098929935,3,[0,1,3],false),(23925738098196565,3,[1,4,2],false),(4919131752989213764,3,[4,3,2],true)]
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
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(0,[(0,0,3)]),(0,[(2,0,3)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(1,[(1,0,3)]),(1,[(3,0,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(3,2,3)]),(0,[(2,2,3)]),(0,[(1,0,3)]),(1,[(0,0,3)]),(0,[(1,2,3),(0,0,4)]),(2,[(1,2,3),(0,0,4)]),(7,[(0,0,2)]),(0,[(1,2,3),(3,0,4)]),(0,[(3,2,3),(2,2,3)]),(1,[(0,0,1),(1,0,3)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,3,6,7,9,11,13,14,15,16,17,18,19,21],[0,1,4,5,8,10,12,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,8,64,128,512,2048,8192,16384,32768,65536,131072,262144,524288,2097152]
def s27_QM : List Nat := [1,2,16,32,256,1024,4096,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 33 33 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[6,8,5,14,7,0,2,12,11,9,10,1,22,28,19,24],[37,23,27,38,34,35,36,39,40,69,18,20,33,47,48,52],[54,65,82,90,97,15,21,29,46,49,50,51,53,55,56,57],[58,59,60,62,66,73,74,75,76,80,81,84,88,95,96,99],[110,111,13,17,41,42,43,44,45,61,67,71,72,77,78,79],[83,85,86,87,89,92,93,16,30,63,64,68,70,91,94,98],[113,114,3,4,25,26,31,32,100,101,102,103,104,105,106,107],[108,109,112,115,116,117]]
def s27_d_4 : List (List Nat) := [[w371,w1,w6,w4,w0],[w34,w6,w2,w217,w0],[w76,w34,w6,w2,w0],[w338,w76,w6,w2,w0],[w34,w6,w47,w4,w0],[w38,w72,w34,w6,w0],[w202,w6,w47,w4,w0],[w72,w202,w6,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 1 [204]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 8 = s27_d_4.length := rfl
def s27_d_5 : List (List Nat) := [[w1,w208,w4,w0,w58],[w1,w6,w208,w4,w0,w10],[w1,w2,w4,w296,w0,w58],[w1,w6,w2,w4,w0,w536],[w347,w1,w6,w2,w4,w0],[w1,w6,w2,w4,w503,w0],[w1,w6,w453,w2,w4,w0],[w368,w1,w6,w2,w4,w0],[w235,w1,w6,w2,w4,w0],[w1,w459,w170,w2,w4,w0],[w235,w1,w170,w2,w4,w0],[w341,w1,w6,w2,w4,w0],[w339,w1,w6,w2,w4,w0],[w1,w6,w285,w4,w0,w10],[w1,w6,w2,w294,w0,w10],[w135,w121,w1,w2,w4,w0],[w106,w121,w1,w2,w4,w0],[w1,w113,w4,w96,w0],[w1,w6,w2,w4,w219,w10],[w135,w1,w6,w2,w4,w10],[w135,w38,w1,w6,w2,w4],[w1,w2,w4,w151,w0,w58],[w1,w6,w113,w292,w4,w0],[w106,w1,w6,w113,w4,w0],[w1,w6,w113,w4,w0,w10],[w7,w1,w6,w113,w4,w0],[w106,w247,w1,w6,w4,w0],[w106,w1,w6,w2,w0,w10],[w7,w106,w1,w6,w2,w0],[w416,w6,w2,w4,w151,w0],[w394,w6,w2,w4,w151,w0],[w417,w6,w2,w4,w152,w0],[w34,w6,w18,w2,w4,w0],[w1,w6,w2,w217,w0,w10],[w22,w34,w6,w2,w4,w0],[w66,w191,w6,w2,w4,w0],[w34,w6,w2,w30,w0,w10],[w76,w1,w6,w2,w0,w10],[w76,w1,w6,w2,w0],[w34,w1,w6,w47,w4,w0],[w72,w34,w1,w6,w4,w0],[w34,w6,w47,w2,w4,w0],[w34,w6,w47,w4,w0,w10],[w34,w6,w47,w4,w0],[w232,w34,w6,w2,w4,w0],[w72,w34,w6,w4,w0,w10],[w72,w34,w6,w4,w0],[w38,w34,w6,w2,w0,w10],[w38,w34,w6,w2,w4,w0],[w34,w6,w2,w4,w0,w10],[w1,w6,w468,w4,w0,w10],[w188,w1,w6,w47,w4,w0],[w188,w72,w1,w6,w4,w0],[w124,w6,w2,w4,w0,w155],[w136,w124,w6,w2,w4,w0],[w124,w6,w47,w4,w0,w10],[w72,w124,w6,w4,w0,w10],[w38,w124,w6,w2,w0,w10],[w202,w6,w2,w4,w0,w10],[w1,w6,w47,w4,w0,w155],[w72,w1,w6,w4,w0,w155],[w1,w6,w469,w4,w0,w10],[w136,w1,w6,w47,w4,w0],[w72,w136,w1,w6,w4,w0],[w1,w6,w47,w4,w0,w10],[w422,w6,w2,w4,w0,w10],[w38,w72,w1,w6,w0,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 8) (nx := s27_x_4) (decHints s27_P 126 [9372326043396010769,18300341342769601,1382638140770099202,11209494863378748209,843422912849119664,13310489421506853191,2501099279267709618,9635618196631696409,12801987560642314937,4805622592444666765,139]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 67 = s27_d_5.length := by decide +kernel
def s27_d_6 : List (List Nat) := [[w1,w6,w208,w4,w0],[w1,w6,w2,w4,w296,w0],[w1,w6,w2,w4,w0,w516],[w1,w6,w452,w2,w4,w0],[w83,w1,w2,w4,w0,w58],[w83,w1,w6,w2,w4,w0,w10],[w38,w83,w1,w6,w2,w4,w0],[w36,w1,w6,w2,w4,w0,w10],[w1,w6,w170,w2,w4,w0],[w1,w170,w2,w4,w0],[w258,w1,w6,w4,w0],[w1,w6,w2,w4,w0,w523],[w400,w1,w6,w2,w4,w0],[w1,w6,w460,w2,w4,w0],[w1,w6,w2,w4,w176,w0],[w55,w1,w6,w2,w4,w0,w10],[w1,w6,w443,w2,w4,w0],[w1,w6,w285,w4,w0],[w1,w6,w2,w4,w294,w0],[w56,w1,w6,w2,w4,w0,w10],[w56,w38,w1,w6,w2,w4,w0],[w121,w1,w2,w4,w96,w0],[w121,w1,w2,w4,w0,w58],[w121,w1,w6,w2,w4,w0,w10],[w1,w2,w4,w96,w0,w58],[w1,w6,w2,w4,w96,w0,w10],[w38,w1,w6,w2,w4,w96,w0],[w1,w6,w2,w4,w219,w96,w0],[w1,w6,w2,w4,w219,w0],[w1,w6,w2,w4,w0,w155],[w135,w1,w6,w2,w4,w96,w0],[w135,w1,w6,w2,w4,w0],[w337,w1,w6,w2,w4,w0],[w1,w433,w6,w4,w0],[w1,w6,w2,w4,w0,w518],[w1,w6,w446,w2,w4,w0],[w122,w1,w2,w4,w0,w58],[w1,w6,w113,w4,w0,w58],[w1,w6,w113,w4,w0],[w247,w1,w6,w4,w0,w58],[w1,w6,w2,w30,w4,w0,w58],[w1,w6,w2,w4,w0,w58,w10],[w7,w1,w6,w2,w4,w0,w58],[w38,w1,w6,w2,w4,w0,w58],[w1,w6,w2,w292,w4,w0,w58],[w106,w1,w6,w2,w4,w0,w58],[w106,w1,w6,w2,w4,w0],[w122,w1,w6,w2,w4,w151,w0],[w1,w6,w2,w4,w151,w0],[w122,w1,w435,w6,w2,w4,w0],[w122,w1,w6,w2,w4,w0,w10],[w7,w122,w1,w6,w2,w4,w0],[w1,w6,w2,w4,w0,w35],[w108,w1,w6,w2,w4,w0],[w1,w6,w2,w4,w152,w0],[w1,w6,w18,w2,w4,w0,w10],[w1,w6,w2,w4,w217,w0],[w22,w1,w6,w2,w4,w0,w10],[w191,w6,w2,w4,w0],[w1,w6,w2,w4,w297,w0],[w1,w2,w4,w297,w0],[w344,w1,w6,w4,w0],[w38,w1,w6,w2,w4,w0],[w1,w6,w2,w30,w0,w10],[w34,w1,w6,w2,w4,w0,w10],[w34,w6,w2,w4,w0,w10],[w34,w6,w2,w4,w0],[w188,w1,w6,w2,w4,w0,w10],[w124,w6,w2,w4,w0,w10],[w1,w6,w2,w4,w0,w10,w155],[w136,w1,w6,w2,w4,w0,w10],[w136,w1,w6,w2,w4,w0],[w1,w6,w47,w2,w4,w0,w10],[w1,w6,w47,w4,w0,w10],[w1,w6,w47,w4,w0],[w232,w1,w6,w2,w4,w0,w10],[w72,w1,w6,w4,w0,w10],[w38,w1,w6,w2,w4,w0,w10],[w38,w1,w6,w2,w0,w10],[w1,w6,w444,w2,w4,w0],[w1,w6,w2,w4,w0,w10],[w7,w38,w1,w6,w2,w0],[w38,w415,w1,w6,w2,w4,w0],[w38,w1,w6,w282,w2,w4,w0],[w1,w6,w282,w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 67) (nx := s27_x_5) (decHints s27_P 1276 [16216944536727983074,5622586877626159559,1814857388963061794,63744254189635094,842280199574860546,3039683518654374491,7005194219575841319,13921486344149315606,12914638180897929905,3005045603995694003,2317061498421949115,5179246234883486739,1612634753656030019,4850060429523907040,288295312736329219,16145406731579679758,153931757238885904,1374461965619823134,16147200249048204822,8134129002112618023,13903457999662878515,1374211423028121856,9728388752707294739,3601542365615096034,2153301168536629270,233632412545254142,4818900118870765873,176775700527721692,16257995823056425230,8206017099353755955,11592806619852189921,16260809625246598049,3707359901261102128,13894751710608556080,3467051752290980628,1163934694697775888,1180331468128718960,12695682684844182800,12919529225130675761,1153238172784066870,3691943661342299745,12903764229554838860,16145406733727512369,1385384780180233744,1022653282605470483,16228089120551868001,2167094735781573377,4026566831860028179,8998750874070759737,11647684185995828557,1383644222123675185,11620645020088616730,5030805562385958864,4815213625410183408,158590521457050443,76617364875194400,3877053359629028147,1017534250789946115,3702347138813931571,1207926979422060919,1445110130690359738,4853269585069118,16215494144996578324,7440194266606920008,1161974084830414336,11314836983971319918,3809489038993266176,16437579001158033460,4306413075482058241,215613205620220209,16157722999161504564,2170137015215988241,8205683204258207200,1364714138110964192,1011850997407809567,2246132714886902651,16055591074511581874,9572487249530591,8878759233520644987,3166297404774034179,12475009486096320,18239340723104124674,9910471118819237745,17510149320440056095,18095359893300195185,1961351933382349874,1396453572030296591,15110451072026554800,1125298272643139227,4909189271678685072,5301966102403172166,17326645465896286615,2180184358153722946,9664588594877747612,17358052717078677791,16160903175015035968,14775254693498581,102229421485921971,1448401172198982268,141597336631378148,1402660318134861936,8409125621447406407,1154244222534226227,1]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_x_6 := toC16 s27_d_6
theorem s27_n_6 : 85 = s27_d_6.length := by decide +kernel
def s27_d_7 : List (List Nat) := [[w83,w1,w6,w2,w4,w0],[w36,w1,w6,w2,w4,w0],[w57,w1,w6,w2,w4,w0],[w92,w1,w6,w2,w4,w0],[w55,w1,w6,w2,w4,w0],[w56,w1,w6,w2,w4,w0],[w121,w1,w6,w2,w4,w0],[w1,w6,w2,w4,w96,w0],[w54,w1,w6,w2,w4,w0],[w1,w6,w2,w4,w0,w58],[w122,w1,w6,w2,w4,w0],[w1,w6,w37,w2,w4,w0],[w99,w1,w6,w2,w4,w0],[w1,w6,w18,w2,w4,w0],[w22,w1,w6,w2,w4,w0],[w1,w6,w2,w30,w4,w0],[w1,w6,w2,w4,w0,w10],[w7,w1,w6,w2,w4,w0],[w38,w1,w6,w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 85) (nx := s27_x_6) (decHints s27_P 1027 [3396385259722705710,16317369255971398088,802295916891351728,13251013012197783010,626178061093572181,16288150208101212875,16321294092766077568,6981154613226250419,986392092873920542,2689179633518071335,2355992898792744478,2355995097753718542,9818048269633325918,1011058368735616516,2670107080305706116,16285264751327323662,4073802869106270720,16176933993067966944,1021688066416875664,16297416686681067045,16288149910876856832,9291894155330685073,16316607457580324867,1288704723038121667,2450556392295162620,823631731280437771,286893030629193865,9372501324515020952,16258277359593066624,2189283373021716736,14043737551894971267,4887635265858645589,158435433943203927,5790554142832329264,11817697542524503376,6492526693925853697,10177589239278325774,157065265085021727,4470334032028229712,136759456075484943,1878248022444672302,12903834746775477770,2522898953435036467,16964590121545557251,3391669709960244053,12493301381721162225,17309817173876526525,2522863665356742449,17078513330598010549,3547170630418220029,6825457517568508684,1103935657256001806,5773298204139511920,16145406730505937152,1360105169024475635,1518295678703240750,1014451304003405102,651119795148689428,1157706708329497569,1310006549038588176,10995697787895550480,1153763820944300184,1252811453359855647,72375851398995478,1225227115575238945,7773645655629192726,1009490244049069793,16149424341781585931,8349761741779935728,3386995017834282157,17294402209330773507,292083661924327472,1099708010940349486,1948900784235278340,1998783503781608772,4544616767700448543,17621530974745531376,4707376808510877987,17658332874128385014,4593115332011691872,3314946219888938503,14801957593766823215,3404160447606165355,17960099300601889398,1685582210837956515,12703262589361124623,4931473508644685580,4901970133859921159,17295528259261592688,98]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_x_7 := toC16 s27_d_7
theorem s27_n_7 : 19 = s27_d_7.length := rfl
def s27_d_8 : List (List Nat) := [[w1,w6,w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_8 : LevelN true s27_T 8 s27_d_8 := levelStep_fast (nl := 19) (nx := s27_x_7) (decHints s27_P 40 [13452452247922393269,6219674154500668336,1106213533657183691,14279909219161784571,14667459]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 9 := lowSearch s27_B s27_l_8 (by decide +kernel)

def s28_T : Nat := 210807079519973356
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (3689348814741910323,7,[0,3,2,4],false) := mkSlice (w := 0) s28_B s14_B s14_L (by decide +kernel)
def s28_Z : List SliceD := [(3689348814741910323,7,[0,3,2,4],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[2,3,5,6,7,8,9,10,11,13,14,15,18,19,21,22,23,25],[0,1,4,12,16,17,20,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [4,8,32,64,128,256,512,1024,2048,8192,16384,32768,262144,524288,2097152,4194304,8388608,33554432]
def s28_QM : List Nat := [1,2,16,4096,65536,131072,1048576,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_7 : List (List Nat) := [[w1,w6,w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [7678]) s28_cfg (LevelN_nil true s28_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 8 := lowSearch s28_B s28_l_7 (by decide +kernel)

def s29_T : Nat := 255174151827525514
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s29_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (281470681808895,4,[0,1,3,2],false) := mkSlice (w := 0) s29_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (1085102592571150095,4,[0,3,1,4],false) := mkSlice (w := 0) s29_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (12297829382473034410,4,[4,3,2,1],true) := mkSlice (w := 1) s29_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s29_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (12249977906276641280,3,[4,2,1],true) := mkSlice (w := 9) s29_B s7_B s7_L (by decide +kernel)
def s29_Z : List SliceD := [(18446462603027742720,5,[0,1,2,3],false),(281470681808895,4,[0,1,3,2],false),(1085102592571150095,4,[0,3,1,4],false),(12297829382473034410,4,[4,3,2,1],true),(14757395258967641292,4,[0,2,3,4],false),(868082074056920076,3,[0,3,4],false),(12249977906276641280,3,[4,2,1],true)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_6
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,3,7,8,9,10,11,15,17,19,23,24,25],[0,2,4,5,6,12,13,14,16,18,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,8,128,256,512,1024,2048,32768,131072,524288,8388608,16777216,33554432]
def s29_QM : List Nat := [1,4,16,32,64,4096,8192,16384,65536,262144,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 7 7 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,3,6,1,4,2,5,8,11,7,9,10,12]]
def s29_d_4 : List (List Nat) := [[w1,w6,w214,w4,w0],[w74,w1,w62,w2,w4],[w374,w1,w6,w2,w4],[w201,w6,w2,w4,w0],[w53,w1,w6,w2,w30],[w340,w1,w6,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [38]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 6 = s29_d_4.length := rfl
def s29_d_5 : List (List Nat) := [[w74,w1,w6,w2,w4,w0],[w32,w1,w6,w2,w4,w0],[w1,w5,w6,w2,w4,w0],[w1,w62,w6,w2,w4],[w53,w1,w6,w2,w4,w0],[w1,w6,w2,w30,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 6) (nx := s29_x_4) (decHints s29_P 27 [1471003827685570393,143053316896779]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 6 = s29_d_5.length := rfl
def s29_d_6 : List (List Nat) := [[w1,w6,w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 6) (nx := s29_x_5) (decHints s29_P 38 [1157444973140186137,5827729043588011589,2062040303698]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_l_6 (by decide +kernel)

def s30_T : Nat := 575053351783956474
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,25,27),(2,0,4),(3,0,8),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s30_B s10_B s10_L (by decide +kernel)
def s30_Z : List SliceD := [(18446462603027742720,6,[0,1,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,20,21,22,23,24,25,26],[0,2,16,18,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864]
def s30_QM : List Nat := [1,4,65536,262144,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 511 23 9 512 (ofL [18049651735527937,144397213884223496,2256206466940992,262657]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_6 : List (List Nat) := [[w1,w6,w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 1 [9214]) s30_cfg (LevelN_nil true s30_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 7 := lowSearch s30_B s30_l_6 (by decide +kernel)

def s31_T : Nat := 768621231437689072
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,14,15),(1,12,14),(2,0,4),(3,6,14),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (14757395258967641292,7,[0,2,4,3],false) := mkSlice (w := 2) s31_B s14_B s14_L (by decide +kernel)
def s31_Z : List SliceD := [(14757395258967641292,7,[0,2,4,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[4,5,6,7,12,13,15,17,19,21,23,25,27],[0,1,2,3,8,9,10,11,14,16,18,20,22,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [16,32,64,128,4096,8192,32768,131072,524288,2097152,8388608,33554432,134217728]
def s31_QM : List Nat := [1,2,4,8,256,512,1024,2048,16384,65536,262144,1048576,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_7 : List (List Nat) := [[w1,w6,w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_7 : LevelN true s31_T 7 s31_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 1 [8702]) s31_cfg (LevelN_nil true s31_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 8 := lowSearch s31_B s31_l_7 (by decide +kernel)

def s32_T : Nat := 12144146527644331244
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s32_B s22_B s22_L (by decide +kernel)
def s32_Z : List SliceD := [(17361641481138401520,6,[0,1,3,4],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[2,3,5,6,7,10,11,13,15,19,23,27,29,31],[0,1,4,8,9,12,14,16,17,18,20,21,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [4,8,32,64,128,1024,2048,8192,32768,524288,8388608,134217728,536870912,2147483648]
def s32_QM : List Nat := [1,2,16,256,512,4096,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,1073741824]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_6 : List (List Nat) := [[w1,w6,w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 1 [6654]) s32_cfg (LevelN_nil true s32_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 7 := lowSearch s32_B s32_l_6 (by decide +kernel)

def s33_T : Nat := 16927623405005111244
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,18,22),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (71777214294589695,4,[1,0,4,2],false) := mkSlice (w := 0) s33_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s33_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s33_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (17361641481138401520,4,[1,0,3,4],false) := mkSlice (w := 4) s33_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s33_B s7_B s7_L (by decide +kernel)
def s33_Z : List SliceD := [(71777214294589695,4,[1,0,4,2],false),(1085102592571150095,4,[0,1,3,4],false),(6148914691236517205,4,[1,2,3,4],false),(17361641481138401520,4,[1,0,3,4],false),(217020518514230019,3,[0,3,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_4
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[2,3,6,7,8,9,10,11,12,13,14,15,17,19,21,22,23,25,27,29,30,31],[0,1,4,5,16,18,20,24,26,28])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [4,8,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s33_QM : List Nat := [1,2,16,32,65536,262144,1048576,16777216,67108864,268435456]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 5 5 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[2,4,5,3,0,1,6]]
def s33_d_3 : List (List Nat) := [[w261,w6,w2,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
def s33_x_3 := toC16 s33_d_3
theorem s33_n_3 : 1 = s33_d_3.length := rfl
def s33_d_4 : List (List Nat) := [[w261,w6,w2,w4,w0],[w1,w6,w2,w0,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 1) (nx := s33_x_3) (decHints s33_P 2 [34]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_x_4 := toC16 s33_d_4
theorem s33_n_4 : 2 = s33_d_4.length := rfl
def s33_d_5 : List (List Nat) := [[w1,w6,w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 2) (nx := s33_x_4) (decHints s33_P 10 [77175750729952]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 6 := lowSearch s33_B s33_l_5 (by decide +kernel)

def stop_T : Nat := 3673380383995524864
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,11,15),(3,0,8),(4,4,20),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (14757395258967641292,9,[2,5,0,4,3],false) := mkSlice (w := 2) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (4294967295,8,[2,0,3,1,4],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (12297829382473034410,8,[2,5,4,3,1],false) := mkSlice (w := 1) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (1085102592571150095,7,[5,0,4,3,1],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (17361641481138401520,7,[5,0,4,3,1],false) := mkSlice (w := 4) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18374966859414961920,7,[1,4,0,5,2],true) := mkSlice (w := 8) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (2863311530,7,[2,3,4,1],false) := mkSlice (w := 1) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (3689348814741910323,6,[2,5,0,3,4],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (3435973836,6,[2,0,3,4],false) := mkSlice (w := 2) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (9838263505978427528,6,[2,5,4,3],false) := mkSlice (w := 3) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (12249977906276641280,6,[1,4,5,2],true) := mkSlice (w := 9) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (13889313184910721216,6,[5,0,4,3],false) := mkSlice (w := 6) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (4278255360,5,[4,1,0,2],true) := mkSlice (w := 8) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (868082074056920076,5,[5,0,4,3],false) := mkSlice (w := 2) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (4919131752989213764,5,[2,5,3,4],false) := mkSlice (w := 2) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (5787213827046133840,5,[5,4,3,1],false) := mkSlice (w := 4) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (14355442858917939,4,[5,2,4,0],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (217020518514230019,4,[5,0,3,4],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (1080880403494997760,4,[1,4,0,5],true) := mkSlice (w := 8) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (2459565876494606882,4,[5,2,3,4],false) := mkSlice (w := 1) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (14757395255531667456,4,[3,4,0,2],true) := mkSlice (w := 34) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (1145324612,4,[2,3,4],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (1347440720,4,[3,4,1],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (2290649224,4,[2,3,4],false) := mkSlice (w := 3) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (2694881440,4,[3,4,1],false) := mkSlice (w := 5) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (2852170240,4,[4,1,2],true) := mkSlice (w := 9) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (150117696964744,4,[2,5,3],false) := mkSlice (w := 3) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (176609055252640,4,[3,5,1],false) := mkSlice (w := 5) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (211930866303168,4,[3,5,0],false) := mkSlice (w := 6) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (4629771061636907072,4,[5,3,4],false) := mkSlice (w := 6) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (9259542123273814144,4,[4,5,3],false) := mkSlice (w := 7) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (286331153,3,[2,3,4],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (572662306,3,[2,3,4],false) := mkSlice (w := 1) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (11038065953290,3,[5,3,1],false) := mkSlice (w := 1) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (13245679143948,3,[5,3,0],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (4785147619639313,3,[2,5,4],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (19140590478557252,3,[2,5,4],false) := mkSlice (w := 2) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (868082073854803968,3,[3,4,0],true) := mkSlice (w := 34) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (1080880403243335680,3,[1,4,0],true) := mkSlice (w := 40) stop_B s7_B s7_L (by decide +kernel)
def stop_Z : List SliceD := [(14757395258967641292,9,[2,5,0,4,3],false),(4294967295,8,[2,0,3,1,4],false),(12297829382473034410,8,[2,5,4,3,1],false),(1085102592571150095,7,[5,0,4,3,1],false),(17361641481138401520,7,[5,0,4,3,1],false),(18374966859414961920,7,[1,4,0,5,2],true),(2863311530,7,[2,3,4,1],false),(3689348814741910323,6,[2,5,0,3,4],false),(3435973836,6,[2,0,3,4],false),(9838263505978427528,6,[2,5,4,3],false),(12249977906276641280,6,[1,4,5,2],true),(13889313184910721216,6,[5,0,4,3],false),(4278255360,5,[4,1,0,2],true),(868082074056920076,5,[5,0,4,3],false),(4919131752989213764,5,[2,5,3,4],false),(5787213827046133840,5,[5,4,3,1],false),(14355442858917939,4,[5,2,4,0],false),(217020518514230019,4,[5,0,3,4],false),(1080880403494997760,4,[1,4,0,5],true),(2459565876494606882,4,[5,2,3,4],false),(14757395255531667456,4,[3,4,0,2],true),(1145324612,4,[2,3,4],false),(1347440720,4,[3,4,1],false),(2290649224,4,[2,3,4],false),(2694881440,4,[3,4,1],false),(2852170240,4,[4,1,2],true),(150117696964744,4,[2,5,3],false),(176609055252640,4,[3,5,1],false),(211930866303168,4,[3,5,0],false),(4629771061636907072,4,[5,3,4],false),(9259542123273814144,4,[4,5,3],false),(286331153,3,[2,3,4],false),(572662306,3,[2,3,4],false),(11038065953290,3,[5,3,1],false),(13245679143948,3,[5,3,0],false),(4785147619639313,3,[2,5,4],false),(19140590478557252,3,[2,5,4],false),(868082073854803968,3,[3,4,0],true),(1080880403243335680,3,[1,4,0],true)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(0,[(0,0,2)]),(0,[(0,2,4)]),(0,[(2,2,4)]),(0,[(0,2,3)]),(0,[(2,2,3)]),(1,[(0,2,3)]),(6,[(0,1,3)]),(0,[(0,0,4)]),(1,[(0,0,2)]),(6,[(0,0,1)]),(0,[(2,0,4)]),(1,[(0,0,4)]),(6,[(0,0,2)]),(0,[(0,0,3)]),(0,[(2,0,3)]),(1,[(2,0,4)]),(6,[(2,0,2)]),(0,[(2,0,1)]),(1,[(0,2,4)]),(6,[(0,1,2)]),(0,[(0,3,4)]),(0,[(3,3,4)]),(0,[(1,3,4)]),(1,[(2,2,4)]),(6,[(2,1,2)]),(0,[(2,3,4)]),(0,[(1,1,4)]),(0,[(3,1,4)]),(0,[(1,1,3)]),(0,[(3,1,3)]),(3,[(0,3,4)]),(27,[(0,0,2)]),(10,[(0,1,3)]),(10,[(3,1,3)]),(1,[(0,2,3),(1,0,5)]),(5,[(1,0,4)]),(5,[(2,0,4)]),(2,[(0,3,4),(2,0,5)]),(10,[(3,0,3)]),(1,[(0,2,3),(2,0,5)]),(5,[(0,0,1)]),(2,[(0,3,4),(1,2,5)]),(10,[(1,0,1)]),(1,[(0,2,3),(1,4,5)]),(6,[(0,1,3),(1,2,4)]),(5,[(2,0,1)]),(5,[(3,0,1)]),(1,[(0,2,3),(2,4,5)]),(10,[(3,0,1)]),(6,[(0,1,3),(2,2,4)]),(1,[(0,2,3),(0,0,4)]),(1,[(1,0,4),(0,2,3)]),(5,[(1,1,4)]),(1,[(2,0,4),(0,2,3)]),(1,[(3,0,4),(0,2,3)]),(5,[(2,1,4)]),(1,[(2,2,4),(0,2,3)]),(6,[(2,1,2),(0,1,3)]),(10,[(1,1,3)]),(3,[(3,2,3)]),(1,[(2,2,4),(0,0,4)]),(0,[(1,0,3),(1,1,4)]),(0,[(1,0,3),(3,1,4)]),(1,[(2,0,4),(2,2,4)]),(0,[(1,1,4),(3,0,3)]),(0,[(3,0,3),(3,1,4)]),(0,[(1,3,4),(2,0,1)]),(0,[(2,0,1),(3,3,4)]),(1,[(0,2,4),(2,2,4)]),(0,[(1,3,4),(1,1,3)]),(1,[(2,2,4),(0,0,5)]),(1,[(2,2,4),(2,0,5)]),(0,[(3,3,4),(2,0,5)]),(0,[(3,3,4),(1,1,5)]),(0,[(1,1,3),(3,3,4)]),(8,[(2,2,3)]),(8,[(1,2,3)]),(0,[(1,1,3),(0,4,5)]),(0,[(1,1,3),(3,4,5)]),(6,[(0,1,3),(1,0,2)]),(6,[(3,0,2),(0,1,3)]),(6,[(0,0,2),(0,0,1)]),(6,[(0,1,3),(2,0,2)]),(6,[(2,0,2),(2,1,2)]),(6,[(0,1,3),(0,0,2)]),(6,[(0,0,2),(2,1,2)]),(6,[(0,1,3),(2,0,4)]),(3,[(3,2,3),(0,3,4)]),(10,[(2,0,1)]),(10,[(0,0,1)]),(10,[(0,0,3)]),(3,[(0,3,4),(2,1,5)]),(7,[(3,0,4)]),(7,[(1,3,4)]),(22,[(0,0,2)]),(0,[(1,0,4),(2,1,4)]),(0,[(2,0,4),(2,1,4)]),(0,[(1,3,4),(3,3,4)]),(0,[(3,3,4),(2,3,4)]),(0,[(1,3,4),(0,2,5)]),(2,[(0,3,4),(1,2,5),(0,0,6)]),(0,[(1,3,4),(0,0,5)]),(0,[(1,3,4),(3,0,5)]),(1,[(0,2,3),(1,4,5),(0,0,6)]),(0,[(1,3,4),(0,0,4)]),(1,[(2,2,4),(0,2,3),(1,4,6)]),(0,[(2,3,4),(1,1,5)]),(0,[(2,3,4),(3,1,4)]),(1,[(2,2,4),(0,2,3),(2,4,6)]),(0,[(2,3,4),(2,1,4)]),(0,[(1,1,4),(2,3,4)]),(0,[(1,1,4),(3,3,4)]),(0,[(1,0,3),(0,1,4)]),(0,[(3,0,3),(0,1,4)]),(1,[(2,2,4),(0,2,3),(0,0,4)]),(0,[(0,0,3),(2,1,4)]),(0,[(1,0,3),(2,1,4)]),(1,[(2,0,4),(2,2,4),(0,2,3)]),(0,[(2,0,3),(2,1,4)]),(0,[(3,0,3),(2,1,4)]),(0,[(1,3,4),(3,1,5)]),(0,[(3,3,4),(2,0,4)]),(0,[(3,1,3),(1,4,5)]),(3,[(2,0,2)]),(11,[(1,0,3)]),(8,[(0,0,2)]),(0,[(1,3,4),(2,0,5)]),(11,[(0,0,3)]),(6,[(0,1,3),(2,0,2),(2,1,2)]),(6,[(0,1,3),(0,0,2),(2,1,2)]),(9,[(1,2,3),(0,0,4)]),(6,[(0,1,3),(1,2,4),(2,1,2)]),(6,[(0,1,3),(2,2,4),(2,1,2)]),(11,[(2,0,3)]),(8,[(2,0,2)]),(22,[(2,0,2)]),(0,[(1,3,4),(0,2,5),(0,0,5)]),(0,[(1,3,4),(3,0,5),(0,2,5)]),(0,[(1,3,4),(3,2,5),(0,0,5)]),(24,[(0,0,2)]),(0,[(1,3,4),(3,2,5),(3,3,4)]),(10,[(1,0,1),(0,3,4)]),(0,[(1,3,4),(0,0,5),(3,3,4)]),(0,[(3,3,4),(1,3,4),(3,0,6)]),(8,[(1,2,3),(0,0,4)]),(6,[(0,1,3),(1,2,4),(0,0,5)]),(5,[(1,0,1),(3,4,5)]),(8,[(1,2,3),(3,0,4)]),(0,[(3,3,4),(2,3,4),(2,1,4)]),(8,[(3,2,3),(2,2,3)]),(8,[(0,0,3)]),(11,[(0,0,1),(1,0,3)]),(10,[(0,0,1),(2,3,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[8,9,10,12,13,14,15,20,21,22,23,28,29,32,33,34,35,36,37,38,39,40,41,42,44,45,46,49,51,52,53,54,55,57,60,61],[0,1,2,3,4,5,6,7,11,16,17,18,19,24,25,26,27,30,31,43,47,48,50,56,58,59,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [256,512,1024,4096,8192,16384,32768,1048576,2097152,4194304,8388608,268435456,536870912,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,17592186044416,35184372088832,70368744177664,562949953421312,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,144115188075855872,1152921504606846976,2305843009213693952]
def stop_QM : List Nat := [1,2,4,8,16,32,64,128,2048,65536,131072,262144,524288,16777216,33554432,67108864,134217728,1073741824,2147483648,8796093022208,140737488355328,281474976710656,1125899906842624,72057594037927936,288230376151711744,576460752303423488,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 192 192 268435455 36 28 268435456 (ofL [72057594306363393,4503599644147712,281474977759232,17592186109952,1099511631872,68719476992,4294967312,72057594306363393,4503599644147712,281474977759232,17592186109952,1099511631872,68719476992,4294967312,72057594306363393,4503599644147712,1048576]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[27,38,10,35,11,26,3,45,28,12,22,6,7,69,29,31],[15,4,133,2,81,17,96,37,63,25,30,94,126,91,0,114],[70,13,33,61,60,19,85,88,98,67,51,80,82,66,74,128],[58,65,132,24,71,180,115,84,77,73,76,112,139,48,72,140],[206,39,42,123,131,138,207,208,83,197,199,200,204,75,195,198],[203,363,55,78,175,201,205,216,259,336,338,339,362,390,18,32],[46,59,95,144,182,209,210,212,218,241,251,258,299,300,303,309],[326,333,337,372,377,40,43,141,142,185,192,193,196,211,214,215],[217,231,238,244,248,252,253,263,266,267,301,325,340,364,365,367],[370,375,376,379,385,387,388,389,395,1,44,52,53,62,109,117],[136,172,194,202,213,220,221,225,234,237,239,245,246,247,249,256],[257,262,264,269,270,273,274,275,276,277,278,280,281,284,288,291],[295,298,302,306,308,312,317,318,319,320,322,323,324,329,334,335],[342,356,357,361,368,373,380,382,384,386,393,394,422,423,8,21],[41,64,87,162,219,222,229,230,235,240,242,243,250,254,260,261],[265,268,271,272,279,282,285,286,287,289,290,294,296,305,313,315],[316,321,327,328,331,341,343,344,351,353,358]]
def stop_d_4 : List (List Nat) := [[w12,w1,w5,w175,w3],[w12,w168,w5,w2,w0],[w252,w254,w4,w0,w3],[w12,w84,w1,w2,w3],[w17,w5,w16,w0,w224],[w12,w15,w17,w2,w3],[w199,w5,w16,w0,w3],[w12,w17,w5,w16,w3],[w65,w199,w5,w2,w0],[w7,w1,w5,w472,w3],[w12,w1,w5,w16,w309],[w7,w1,w5,w473,w3],[w7,w25,w61,w1,w3],[w7,w42,w5,w172,w3],[w12,w1,w5,w284,w3],[w12,w102,w5,w2,w0],[w13,w23,w5,w0,w20],[w12,w273,w5,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [17]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 18 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w5,w2,w491,w4,w0,w3],[w5,w2,w103,w4,w80,w3],[w85,w1,w5,w16,w0,w3],[w17,w5,w210,w4,w0,w3],[w7,w1,w5,w210,w80,w3],[w7,w246,w1,w5,w80,w3],[w7,w13,w1,w5,w98,w3],[w12,w1,w5,w2,w98,w3],[w330,w1,w5,w2,w0,w3],[w1,w431,w5,w2,w0,w3],[w12,w137,w1,w5,w2,w3],[w9,w13,w1,w5,w0,w129],[w1,w5,w2,w0,w24,w129],[w1,w5,w145,w0,w10,w3],[w7,w1,w5,w145,w0,w3],[w1,w5,w145,w0,w3,w14],[w9,w1,w5,w145,w0,w3],[w1,w5,w175,w0,w3,w14],[w9,w1,w5,w175,w0,w3],[w22,w12,w1,w5,w29,w3],[w23,w5,w29,w0,w10,w3],[w26,w1,w5,w29,w0,w20],[w12,w1,w5,w2,w174,w3],[w159,w12,w1,w5,w2,w3],[w12,w1,w5,w2,w154,w3],[w333,w1,w5,w2,w0,w3],[w356,w1,w5,w2,w0,w3],[w12,w1,w5,w2,w147,w3],[w168,w5,w2,w0,w14],[w12,w1,w5,w2,w0,w71],[w1,w5,w2,w0,w24,w71],[w1,w5,w2,w0,w512,w71],[w1,w5,w18,w287,w0,w3],[w12,w60,w1,w5,w18,w3],[w1,w5,w2,w479,w0,w3],[w1,w5,w2,w0,w530,w3],[w12,w77,w5,w2,w0,w3],[w77,w5,w2,w0,w24,w3],[w1,w5,w2,w24,w88,w3],[w1,w5,w126,w2,w24,w3],[w7,w239,w1,w5,w2,w3],[w12,w1,w5,w2,w0,w181],[w7,w91,w27,w1,w5,w3],[w43,w79,w5,w2,w0,w3],[w79,w5,w2,w0,w3,w20],[w12,w79,w5,w2,w0,w3],[w79,w5,w2,w0,w24,w3],[w34,w5,w69,w0,w10,w3],[w1,w5,w487,w0,w10,w3],[w1,w5,w69,w0,w3,w117],[w43,w1,w5,w69,w0,w3],[w1,w5,w69,w0,w3,w20],[w12,w1,w5,w69,w0,w3],[w1,w5,w69,w0,w24,w3],[w12,w100,w1,w5,w0,w3],[w100,w1,w5,w0,w24,w3],[w12,w1,w5,w2,w0,w89],[w1,w5,w2,w0,w24,w89],[w84,w17,w2,w4,w0,w3],[w17,w46,w16,w4,w0,w3],[w84,w1,w16,w4,w0,w3],[w7,w84,w1,w2,w8,w3],[w252,w84,w2,w4,w0,w3],[w254,w84,w1,w4,w0,w3],[w84,w1,w2,w0,w3,w14],[w9,w84,w1,w2,w0,w3],[w7,w1,w46,w16,w8,w3],[w12,w1,w46,w2,w8,w3],[w253,w73,w5,w2,w0,w3],[w163,w73,w1,w5,w0,w3],[w379,w1,w5,w2,w0,w3],[w17,w5,w16,w176,w0,w3],[w17,w5,w2,w0,w8,w224],[w198,w17,w5,w16,w0,w3],[w15,w17,w16,w4,w0,w3],[w7,w15,w17,w2,w8,w3],[w15,w17,w2,w0,w3,w14],[w9,w15,w17,w2,w0,w3],[w7,w17,w5,w16,w8,w3],[w17,w5,w16,w152,w0,w3],[w195,w17,w5,w16,w0,w3],[w7,w17,w5,w16,w0,w3],[w17,w5,w16,w0,w3,w14],[w9,w17,w5,w16,w0,w3],[w7,w25,w17,w5,w8,w3],[w7,w25,w17,w5,w0,w3],[w199,w5,w2,w0,w8,w3],[w12,w17,w5,w2,w8,w3],[w65,w17,w5,w2,w0,w14],[w61,w17,w2,w4,w0,w3],[w17,w5,w172,w4,w0,w3],[w17,w5,w2,w0,w224],[w17,w5,w2,w4,w0,w19],[w17,w5,w2,w0,w3,w20],[w12,w17,w5,w2,w0,w3],[w17,w5,w2,w0,w24,w3],[w7,w42,w5,w16,w2,w3],[w7,w42,w5,w16,w8,w3],[w42,w5,w16,w152,w0,w3],[w195,w42,w5,w16,w0,w3],[w42,w5,w16,w30,w4,w3],[w7,w42,w5,w16,w4,w3],[w7,w42,w5,w16,w0,w3],[w7,w42,w5,w16,w3],[w42,w5,w16,w0,w3,w14],[w9,w42,w5,w16,w0,w3],[w119,w7,w42,w5,w2,w3],[w7,w25,w42,w5,w8,w3],[w7,w15,w1,w5,w16,w3],[w7,w15,w1,w16,w8,w3],[w7,w73,w1,w2,w8,w3],[w12,w15,w1,w2,w8,w3],[w9,w25,w1,w5,w0,w28],[w7,w1,w5,w2,w8,w19],[w7,w101,w1,w2,w8,w3],[w272,w5,w16,w4,w0,w3],[w365,w1,w5,w4,w0,w3],[w7,w25,w1,w5,w16,w3],[w7,w1,w5,w16,w309,w3],[w329,w7,w1,w5,w16,w3],[w12,w1,w5,w16,w8,w3],[w7,w1,w5,w16,w507,w3],[w7,w160,w1,w5,w16,w3],[w12,w1,w5,w16,w0,w3],[w12,w1,w5,w16,w3],[w1,w5,w16,w0,w24,w3],[w240,w25,w1,w5,w4,w3],[w7,w25,w1,w5,w3,w116],[w65,w7,w25,w1,w5,w3],[w12,w25,w1,w5,w8,w3],[w65,w25,w1,w5,w0,w14],[w25,w61,w1,w4,w0,w3],[w25,w1,w5,w0,w3,w20],[w31,w25,w1,w5,w0,w3],[w7,w25,w1,w5,w3,w11],[w12,w25,w1,w5,w0,w3],[w25,w1,w5,w0,w24,w3],[w7,w109,w1,w2,w8,w3],[w7,w1,w5,w2,w310,w3],[w233,w7,w1,w5,w2,w3],[w396,w5,w2,w4,w0,w3],[w7,w61,w1,w2,w8,w3],[w7,w1,w5,w172,w8,w3],[w7,w248,w1,w5,w8,w3],[w65,w12,w1,w5,w2,w0],[w12,w1,w206,w2,w8,w3],[w65,w12,w1,w5,w2,w8],[w1,w5,w2,w0,w24,w222],[w44,w12,w15,w1,w2,w3],[w7,w15,w1,w141,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 18) (nx := stop_x_4) (decHints stop_P 88 [3544683925625901363,5693941339774857486,17518851880587837200,17951089693786330417,17362537175259680586,18306853160850038587,13057924195403559920,9646980790924299001,17403873645966785233,17600368584704503121,2283871602323092497,3]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w7,w163,w15,w1,w5,w3],[w7,w163,w73,w1,w5,w3],[w7,w350,w73,w1,w5,w3],[w253,w15,w73,w5,w2,w3],[w163,w15,w73,w1,w5,w3],[w15,w388,w1,w5,w2,w3],[w45,w5,w2,w0,w24,w28],[w45,w5,w2,w0,w522,w3],[w45,w5,w2,w0,w540],[w260,w45,w5,w2,w0,w11],[w45,w5,w2,w4,w308,w11],[w262,w45,w5,w2,w4,w11],[w397,w45,w5,w2,w0,w3],[w383,w45,w5,w2,w0,w3],[w7,w45,w5,w2,w0,w11],[w13,w23,w5,w4,w0,w28],[w43,w161,w1,w5,w2,w0],[w7,w1,w5,w283,w97,w3],[w7,w244,w1,w5,w97,w3],[w1,w5,w2,w0,w97,w20],[w7,w13,w1,w5,w35,w3],[w9,w13,w1,w5,w0,w48],[w12,w40,w5,w2,w0,w3],[w40,w5,w2,w0,w24,w3],[w12,w1,w5,w2,w86,w3],[w9,w123,w1,w5,w2,w0],[w12,w1,w5,w2,w0,w19],[w12,w1,w5,w2,w19],[w1,w5,w2,w0,w24,w19],[w259,w1,w5,w2,w0,w19],[w140,w1,w5,w2,w0,w185],[w130,w123,w1,w5,w2,w0],[w385,w1,w5,w2,w0,w19],[w107,w1,w5,w0,w3,w14],[w9,w107,w1,w5,w0,w3],[w12,w1,w5,w18,w21,w3],[w133,w12,w1,w5,w18,w3],[w245,w1,w5,w2,w0,w3],[w7,w249,w1,w5,w0,w3],[w81,w12,w1,w5,w2,w0],[w102,w5,w2,w0,w14],[w12,w1,w5,w142,w2,w3],[w22,w12,w1,w5,w146,w3],[w200,w5,w2,w0,w10,w3],[w23,w5,w78,w4,w0,w3],[w13,w23,w5,w0,w10,w3],[w7,w13,w23,w5,w0,w3],[w26,w13,w1,w5,w0,w20],[w7,w91,w1,w5,w63,w3],[w7,w1,w5,w2,w311,w3],[w382,w23,w2,w4,w0,w3],[w23,w5,w2,w0,w20],[w1,w5,w2,w0,w70,w20],[w26,w1,w5,w68,w0,w20],[w43,w61,w1,w5,w2,w0],[w7,w75,w5,w2,w0,w11],[w12,w1,w5,w2,w0,w114],[w12,w243,w5,w2,w0,w3],[w12,w1,w5,w2,w0,w184],[w1,w5,w290,w0,w3,w117],[w386,w1,w5,w2,w0,w3],[w7,w1,w278,w2,w0,w19],[w107,w1,w52,w4,w0,w3],[w6,w485,w4,w0,w3],[w12,w1,w6,w284,w4,w3],[w12,w102,w6,w2,w4,w0],[w13,w23,w41,w4,w0,w3],[w13,w23,w6,w4,w0,w20],[w76,w424,w6,w2,w0,w3],[w76,w75,w6,w2,w0,w3],[w1,w6,w464,w4,w0,w3],[w12,w273,w6,w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 18) (nx := stop_x_4) (decHints stop_P 60 [6131387968962670815,1239355973140804065,13065218561242370835,1239356042040512967,8942511900834476307,13905725114734993723,6703]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 222 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w381,w1,w5,w2,w4,w0,w3],[w266,w1,w5,w2,w0,w3],[w1,w5,w454,w2,w4,w0,w3],[w36,w1,w5,w78,w4,w0,w3],[w139,w6,w2,w4,w0,w312,w3],[w27,w1,w5,w4,w0,w128,w3],[w1,w5,w2,w4,w128,w8,w3],[w1,w5,w2,w4,w0,w527,w3],[w7,w1,w5,w2,w128,w3],[w93,w5,w2,w103,w4,w0,w3],[w1,w5,w2,w492,w4,w0,w3],[w1,w5,w2,w103,w4,w8,w3],[w241,w1,w5,w2,w0,w3],[w1,w5,w2,w4,w0,w225],[w7,w1,w5,w2,w103,w3],[w32,w5,w2,w4,w0,w80,w3],[w32,w27,w93,w4,w0,w3],[w1,w5,w2,w481,w4,w0,w3],[w32,w1,w5,w86,w4,w0,w3],[w401,w1,w6,w2,w4,w0,w19],[w57,w1,w5,w2,w4,w0,w19],[w1,w144,w2,w4,w0,w19],[w1,w6,w2,w4,w105,w19],[w85,w268,w1,w5,w2,w0,w3],[w27,w85,w1,w5,w2,w0,w3],[w85,w1,w5,w2,w0,w8,w3],[w17,w5,w2,w4,w0,w3],[w55,w5,w2,w4,w0,w80,w3],[w1,w430,w5,w2,w4,w0,w3],[w55,w1,w5,w16,w4,w0,w3],[w56,w1,w5,w16,w4,w0,w3],[w17,w5,w2,w4,w0,w80,w3],[w1,w5,w210,w4,w0,w80,w3],[w246,w1,w5,w4,w0,w80,w3],[w7,w1,w5,w2,w0,w80,w3],[w7,w1,w5,w2,w80,w3],[w7,w265,w1,w5,w2,w3],[w7,w27,w93,w1,w2,w0,w3],[w7,w1,w5,w2,w0,w304,w3],[w1,w5,w2,w4,w0,w543],[w51,w1,w67,w18,w4,w0,w3],[w22,w51,w27,w1,w4,w0,w3],[w7,w51,w27,w1,w2,w0,w3],[w51,w100,w1,w4,w0,w3],[w51,w1,w5,w16,w4,w0,w3],[w51,w1,w5,w2,w4,w0,w19],[w13,w1,w5,w4,w0,w98,w3],[w1,w5,w2,w0,w98,w10,w3],[w7,w1,w5,w2,w0,w98,w3],[w7,w1,w5,w2,w98,w3],[w1,w5,w2,w0,w98,w3,w14],[w9,w1,w5,w2,w0,w98,w3],[w7,w137,w1,w5,w2,w3],[w137,w1,w5,w2,w0,w3,w14],[w9,w137,w1,w5,w2,w0,w3],[w13,w1,w5,w4,w0,w3,w129],[w7,w1,w5,w2,w0,w3,w129],[w9,w1,w5,w2,w0,w129],[w1,w5,w145,w4,w0,w3],[w13,w1,w67,w5,w0,w10,w3],[w7,w13,w1,w67,w5,w0,w3],[w13,w1,w67,w5,w0,w3,w14],[w9,w13,w1,w67,w5,w0,w3],[w389,w1,w5,w2,w0,w3],[w12,w1,w67,w5,w2,w0,w3],[w1,w67,w5,w2,w0,w24,w3],[w7,w1,w5,w2,w29,w8,w3],[w9,w1,w5,w2,w29,w0,w28],[w1,w5,w29,w4,w0,w35,w3],[w1,w5,w29,w4,w0,w3,w48],[w1,w5,w175,w4,w0,w3],[w22,w1,w5,w29,w0,w3,w14],[w9,w22,w1,w5,w29,w0,w3],[w23,w5,w29,w4,w0,w3],[w26,w1,w5,w29,w0,w10,w3],[w26,w7,w1,w5,w29,w0,w3],[w349,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w546],[w1,w5,w2,w174,w0,w3,w14],[w9,w1,w5,w2,w174,w0,w3],[w159,w1,w5,w2,w0,w3,w14],[w9,w159,w1,w5,w2,w0,w3],[w231,w7,w1,w5,w2,w0,w3],[w43,w1,w5,w2,w29,w0,w3],[w7,w1,w5,w2,w486,w0,w3],[w1,w5,w2,w29,w0,w3,w20],[w31,w1,w5,w2,w29,w0,w3],[w12,w1,w5,w2,w29,w0,w3],[w1,w5,w2,w29,w0,w24,w3],[w61,w1,w2,w29,w4,w0,w3],[w7,w1,w5,w2,w154,w3],[w1,w5,w2,w0,w154,w3,w14],[w9,w1,w5,w2,w0,w154,w3],[w355,w1,w5,w2,w0,w3],[w7,w1,w5,w2,w147,w3],[w1,w5,w2,w147,w0,w3,w14],[w9,w1,w5,w2,w147,w0,w3],[w168,w5,w2,w4,w0,w3],[w7,w1,w5,w2,w0,w3,w71],[w1,w5,w2,w0,w71,w14],[w9,w1,w5,w2,w0,w71],[w168,w5,w2,w4,w0,w71],[w399,w5,w2,w4,w0,w71],[w1,w5,w18,w4,w0,w71],[w1,w5,w2,w0,w10,w71],[w7,w1,w5,w2,w0,w71],[w323,w1,w5,w2,w0,w71],[w60,w1,w5,w18,w0,w3,w14],[w9,w60,w1,w5,w18,w0,w3],[w1,w5,w2,w478,w0,w3],[w43,w60,w1,w5,w2,w0,w3],[w60,w1,w5,w2,w0,w3,w20],[w1,w5,w2,w287,w0,w3],[w12,w60,w1,w5,w2,w0,w3],[w60,w1,w5,w2,w0,w24,w3],[w1,w5,w2,w480,w4,w0,w3],[w60,w61,w1,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w305,w3],[w77,w5,w2,w4,w0,w305,w3],[w404,w77,w5,w2,w4,w0,w3],[w77,w5,w2,w4,w0,w8,w3],[w15,w77,w5,w2,w4,w0,w3],[w77,w5,w2,w0,w10,w3],[w7,w77,w5,w2,w0,w3],[w77,w5,w2,w0,w3,w14],[w9,w77,w5,w2,w0,w3],[w1,w5,w2,w4,w88,w8,w3],[w15,w1,w5,w2,w4,w88,w3],[w1,w5,w2,w0,w88,w10,w3],[w1,w5,w2,w88,w10,w3],[w7,w1,w5,w2,w0,w88,w3],[w1,w5,w2,w0,w88,w3,w14],[w9,w1,w5,w2,w0,w88,w3],[w1,w5,w126,w2,w4,w8,w3],[w1,w5,w126,w2,w10,w3],[w1,w5,w126,w2,w0,w3,w14],[w9,w1,w5,w126,w2,w0,w3],[w7,w1,w5,w2,w0,w3,w181],[w1,w5,w2,w0,w181,w14],[w239,w1,w5,w2,w4,w0,w3],[w27,w17,w5,w2,w4,w0,w3],[w7,w27,w1,w5,w2,w8,w3],[w7,w27,w15,w1,w5,w2,w3],[w27,w1,w5,w0,w21,w10,w3],[w7,w27,w1,w5,w0,w21,w3],[w27,w1,w5,w0,w21,w3,w14],[w9,w27,w1,w5,w0,w21,w3],[w7,w27,w1,w5,w0,w3,w49],[w91,w27,w1,w5,w4,w0,w3],[w1,w5,w2,w4,w505,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 222) (nx := stop_x_5) (decHints stop_P 684 [5845587740419236147,11592020448167203043,5719359892753859383,2386402088110405456,16092174082062496529,2328173051881863328,4454963089878224433,2531552590971347787,11192258194793771315,8570696519503328435,12335908702257356627,18425265775719814388,14002599108215290080,12746218347261191041,17388205624792822585,2680220377503716320,12921763990867104021,2031461069019486260,2241699914942891039,3594312440730291988,16232414626426003219,13051171209698415088,18090767267659662259,4752721755784290240,1302982580788198159,2262760933974675487,1294944901859836410,12896672428482312889,2175541239911610927,17564869001156180907,2383830627204281238,3609974802136255307,4726931549294229267,3608284988286759503,12796220898449000478,18243821734678631223,1374496248300771738,12745651974772601137,5412792866510675476,17379702600952255665,3536305454239244714,1238836325582450974,1491030887709416047,4731944096644141371,1261434375193575905,6643338445133525272,16284187157203550691,16203698775532966194,2243212085413660400,16075907908114783874,1012731661973140192,17379755265240391547,17993843894474067922,1383056637560748486,1374507275933323795,1239355295773569867,16227329357349265631,5624416580824804913,1742351125873365777,9286793332417933166,7273754630630479125,11591999443025392913,1004655771283037725,1130954590396873614,8038203762112835829,13]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w12,w27,w1,w5,w2,w0,w3],[w27,w1,w5,w2,w0,w24,w3],[w79,w5,w2,w0,w10,w3],[w7,w79,w5,w2,w0,w3],[w79,w5,w2,w0,w3,w14],[w9,w79,w5,w2,w0,w3],[w79,w5,w2,w4,w0,w3,w11],[w1,w5,w69,w4,w0,w10,w3],[w1,w5,w69,w0,w10,w3],[w7,w1,w5,w69,w0,w3],[w1,w5,w69,w4,w0,w3,w14],[w1,w5,w69,w0,w3,w14],[w9,w1,w5,w69,w0,w3],[w1,w5,w69,w4,w0,w3,w11],[w100,w1,w5,w0,w10,w3],[w7,w100,w1,w5,w0,w3],[w100,w1,w5,w0,w3,w14],[w9,w100,w1,w5,w0,w3],[w7,w1,w5,w2,w0,w3,w89],[w1,w5,w2,w0,w89,w14],[w9,w1,w5,w2,w0,w89],[w227,w1,w5,w2,w0,w3],[w1,w5,w2,w0,w10,w89],[w7,w1,w5,w2,w0,w89],[w227,w1,w5,w2,w0,w89],[w17,w46,w2,w4,w0,w8,w3],[w17,w46,w2,w4,w0,w3],[w84,w1,w2,w4,w0,w8,w3],[w84,w1,w2,w4,w0,w3],[w1,w46,w16,w4,w0,w8,w3],[w7,w1,w46,w2,w8,w3],[w1,w46,w2,w0,w8,w3,w14],[w9,w1,w46,w2,w0,w8,w3],[w73,w1,w5,w2,w0,w3],[w43,w1,w46,w5,w2,w0,w3],[w1,w46,w5,w2,w0,w3,w20],[w387,w1,w5,w2,w0,w3],[w12,w1,w46,w5,w2,w0,w3],[w1,w46,w5,w2,w0,w24,w3],[w17,w1,w5,w16,w4,w0,w3],[w17,w5,w2,w176,w0,w8,w3],[w198,w17,w5,w2,w0,w8,w3],[w15,w17,w2,w4,w0,w8,w3],[w15,w17,w5,w2,w4,w0,w3],[w15,w17,w2,w4,w0,w3],[w17,w5,w16,w2,w4,w0,w3],[w17,w5,w16,w4,w0,w8,w3],[w17,w5,w16,w4,w0,w3],[w119,w17,w5,w2,w4,w0,w3],[w25,w17,w5,w4,w0,w8,w3],[w25,w17,w5,w4,w0,w3],[w7,w17,w5,w2,w0,w8,w3],[w7,w17,w5,w2,w8,w3],[w17,w5,w2,w0,w8,w3,w14],[w9,w17,w5,w2,w0,w8,w3],[w17,w5,w2,w4,w0,w3,w116],[w65,w17,w5,w2,w4,w0,w3],[w17,w5,w2,w176,w0,w3],[w198,w17,w5,w2,w0,w3],[w17,w5,w18,w2,w4,w0,w3],[w22,w17,w5,w2,w4,w0,w3],[w7,w17,w5,w2,w0,w3],[w17,w5,w2,w0,w3,w14],[w9,w17,w5,w2,w0,w3],[w17,w5,w2,w4,w0,w3,w11],[w33,w17,w5,w2,w4,w0,w3],[w1,w5,w471,w4,w0,w8,w3],[w1,w5,w467,w4,w0,w8,w3],[w189,w1,w5,w16,w4,w0,w3],[w42,w5,w16,w2,w4,w0,w3],[w42,w5,w16,w4,w0,w8,w3],[w42,w5,w16,w4,w0,w3],[w119,w42,w5,w2,w4,w0,w3],[w25,w42,w5,w4,w0,w8,w3],[w25,w42,w5,w4,w0,w3],[w7,w42,w5,w2,w0,w8,w3],[w7,w42,w5,w2,w8,w3],[w15,w1,w5,w16,w4,w0,w3],[w7,w15,w1,w5,w2,w8,w3],[w15,w1,w16,w4,w0,w8,w3],[w7,w15,w1,w2,w4,w8,w3],[w7,w15,w1,w2,w8,w3],[w15,w1,w2,w0,w8,w3,w14],[w9,w15,w1,w2,w0,w8,w3],[w45,w5,w2,w4,w0,w8,w3],[w25,w1,w5,w4,w0,w3,w28],[w7,w1,w5,w2,w8,w3,w28],[w9,w1,w5,w2,w0,w8,w28],[w40,w5,w2,w4,w0,w8,w3],[w82,w1,w5,w2,w0,w8,w3],[w366,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w8,w19],[w7,w1,w5,w18,w2,w8,w3],[w101,w1,w2,w4,w0,w8,w3],[w7,w1,w5,w2,w8,w21,w3],[w22,w7,w1,w5,w2,w8,w3],[w1,w5,w95,w2,w0,w8,w3],[w7,w13,w1,w5,w2,w8,w3],[w1,w5,w16,w4,w0,w221,w3],[w25,w1,w5,w16,w4,w0,w3],[w7,w1,w5,w16,w2,w8,w3],[w1,w5,w16,w152,w0,w8,w3],[w195,w1,w5,w16,w0,w8,w3],[w1,w5,w16,w30,w4,w8,w3],[w7,w1,w5,w16,w4,w8,w3],[w7,w1,w5,w16,w0,w8,w3],[w7,w1,w5,w16,w8,w3],[w1,w5,w16,w0,w8,w3,w14],[w9,w1,w5,w16,w0,w8,w3],[w57,w1,w5,w16,w4,w0,w3],[w1,w5,w16,w30,w4,w0,w3],[w7,w1,w5,w16,w4,w0,w3],[w7,w1,w5,w16,w0,w3],[w1,w5,w16,w0,w3,w14],[w9,w1,w5,w16,w0,w3],[w272,w5,w2,w4,w0,w8,w3],[w7,w1,w5,w2,w8,w221,w3],[w421,w5,w2,w4,w0,w8,w3],[w119,w25,w1,w5,w4,w0,w3],[w119,w7,w1,w5,w2,w8,w3],[w7,w25,w1,w5,w2,w8,w3],[w25,w1,w5,w498,w0,w8,w3],[w25,w1,w5,w462,w0,w8,w3],[w25,w1,w5,w30,w4,w8,w3],[w7,w25,w1,w5,w4,w8,w3],[w7,w25,w1,w5,w0,w8,w3],[w7,w25,w1,w5,w8,w3],[w25,w1,w5,w0,w8,w3,w14],[w9,w25,w1,w5,w0,w8,w3],[w25,w1,w5,w4,w0,w3,w116],[w65,w25,w1,w5,w4,w0,w3],[w7,w25,w1,w5,w4,w0,w3],[w7,w25,w1,w5,w0,w3],[w25,w1,w5,w4,w0,w3,w14],[w25,w1,w5,w0,w3,w14],[w9,w25,w1,w5,w4,w0,w3],[w9,w25,w1,w5,w0,w3],[w25,w1,w5,w4,w0,w3,w11],[w109,w1,w2,w4,w0,w8,w3],[w7,w1,w5,w2,w8,w3,w49],[w1,w5,w2,w4,w0,w310,w3],[w233,w1,w5,w2,w4,w0,w3],[w23,w5,w2,w4,w0,w8,w3],[w26,w7,w1,w5,w2,w8,w3],[w240,w1,w5,w2,w4,w8,w3],[w1,w5,w2,w0,w8,w3,w20],[w31,w1,w5,w2,w0,w8,w3],[w7,w1,w5,w2,w8,w3,w11],[w33,w7,w1,w5,w2,w8,w3],[w7,w1,w5,w2,w0,w3,w116]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 222) (nx := stop_x_5) (decHints stop_P 927 [12797507064822631922,15052522425687194366,1005725749884040068,17641959513444770766,5562872649110119398,12614124537540990259,13785769126526923662,4824675591552048688,2177578256186793803,2167325379884429439,3594210113161072981,9156182041246255902,1374496054874026257,3537945917968487198,1377566106287421425,16365539196568396113,14929182020752080656,17668944408041370933,5962578667415860507,9174768354384146655,3328230102515275764,17633848684176150069,5860656415680307015,6329053989918231538,10457270214677059598,13337710514619342779,5418695756264641748,13553574625655540811,17329698528588437839,2999642651234828071,8643422781976593653,6689239219161120597,3691602945387486799,17553773466448253781,10518473142190296848,18388076302736030799,9198594677815099348,18127543888242264059,6651318618338197340,1115621568810114908,16715813009971362234,3278506172255679203,5448220558903476095,9795955976841048207,11185723153487215743,5420562836504918451,2178354495500800739,4157837663039468347,12746096440045253263,11172950409375628281,11212638624308203743,9166148219388705983,4157837553087483448,1387408797012860851,13339443292165345779,1124226388688104447,18156720254943621601,2157700169420633231,10528837376714788690,1437687385804574523,17487722940860398428,17708381699691588365,17679365991511177997,16074462590549278520,9017322190568028832,17653353061940346707,17651266047773831395,6019044632489344280,12696175094657004465,1526775107915723591,3549461120023736632,17670353705360249487,9868381788735811372,2036122994318521219,5245314293258465759,17919114781340005439,15296749635759069965,17875929428796313082,12745063040013094823,13811886500322804725,10589158945123686654,13464495643354870239,1115500661933320439,13915132785833312020,12745096429527637126,11753818673362248693,5544742009877619117,16265014905219931377,9458458476844012529,3724797480954469171,1006617960895844145,10592382422529511259,14481658067285691208,9641783611699572552,12744980205378507512,2202217304639395829,18415073109199609723,12745040798638202851,4600691589264430066,3456792605919934542,9250140715050354825,7421848315194020600,17757459194654998079,16428638290304712675,13708682356926479227,4542435544063483383,17521804359776592885,11825873853060603689,2036153945928512049,13528752752614904635,3554917980774178587,3836895306008883643,142671047316379]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w65,w7,w1,w5,w2,w0,w3],[w7,w1,w5,w2,w68,w8,w3],[w7,w1,w5,w63,w2,w8,w3],[w7,w1,w5,w2,w8,w3,w20],[w7,w1,w5,w2,w8,w3,w116],[w65,w7,w1,w5,w2,w8,w3],[w12,w1,w5,w2,w0,w8,w3],[w12,w1,w5,w2,w8,w3],[w65,w1,w5,w2,w0,w8,w14],[w65,w1,w5,w2,w0,w14],[w1,w5,w2,w0,w24,w8,w3],[w61,w1,w2,w4,w0,w8,w3],[w39,w5,w2,w4,w0,w8,w3],[w1,w5,w2,w64,w0,w8,w3],[w275,w5,w2,w4,w0,w8,w3],[w1,w5,w172,w4,w0,w8,w3],[w248,w1,w5,w4,w0,w8,w3],[w275,w5,w2,w4,w0,w3],[w423,w5,w2,w4,w0,w3],[w9,w1,w5,w2,w0,w222],[w44,w15,w1,w2,w0,w3,w14],[w9,w44,w15,w1,w2,w0,w3],[w44,w101,w1,w2,w4,w0,w3],[w44,w1,w5,w2,w21,w10,w3],[w44,w13,w1,w5,w2,w10,w3],[w1,w5,w2,w4,w0,w519,w3],[w44,w109,w1,w2,w4,w0,w3],[w43,w44,w1,w5,w2,w0,w3],[w1,w5,w2,w0,w520,w3],[w44,w12,w1,w5,w2,w0,w3],[w44,w1,w5,w2,w0,w24,w3],[w44,w61,w1,w2,w4,w0,w3],[w43,w15,w1,w5,w2,w0,w3],[w7,w15,w1,w5,w2,w3,w182],[w7,w1,w5,w2,w0,w3,w182],[w425,w5,w2,w4,w0,w3],[w15,w45,w5,w2,w4,w0,w3],[w7,w15,w1,w5,w2,w3,w28],[w9,w15,w1,w5,w2,w0,w28],[w1,w5,w2,w477,w4,w0,w3],[w15,w23,w5,w2,w4,w0,w3],[w15,w1,w141,w2,w4,w0,w3],[w26,w7,w15,w1,w5,w2,w3],[w15,w73,w1,w5,w2,w4,w3],[w7,w73,w1,w5,w2,w0,w3],[w15,w1,w5,w2,w0,w3,w20],[w31,w15,w1,w5,w2,w0,w3],[w7,w15,w1,w5,w2,w3,w11],[w7,w15,w73,w1,w5,w2,w3],[w7,w73,w1,w5,w2,w3],[w15,w73,w1,w5,w2,w3],[w7,w15,w1,w5,w63,w2,w3],[w7,w15,w1,w5,w2,w3,w20],[w15,w1,w5,w206,w2,w0,w3],[w12,w15,w1,w5,w2,w0,w3],[w12,w15,w1,w5,w2,w3],[w15,w380,w1,w5,w2,w0,w3],[w15,w1,w5,w2,w0,w24,w3],[w7,w45,w5,w2,w0,w3,w28],[w9,w45,w5,w2,w0,w28],[w260,w45,w5,w2,w0,w3],[w45,w5,w2,w4,w0,w308,w3],[w262,w45,w5,w2,w4,w0,w3],[w45,w5,w2,w0,w10,w3],[w7,w45,w5,w2,w0,w3],[w45,w5,w2,w4,w0,w11],[w9,w1,w5,w2,w0,w21,w28],[w1,w5,w95,w2,w0,w3,w28],[w26,w13,w1,w5,w4,w0,w28],[w9,w13,w1,w5,w2,w0,w28],[w23,w5,w2,w4,w0,w28],[w1,w5,w2,w4,w0,w70,w28],[w26,w7,w1,w5,w2,w0,w28],[w161,w1,w5,w2,w0,w10,w3],[w43,w1,w5,w2,w0,w28],[w31,w1,w5,w2,w0,w28],[w7,w1,w5,w2,w0,w513,w3],[w7,w1,w5,w2,w0,w28,w11],[w7,w161,w1,w5,w2,w0,w3],[w1,w5,w2,w0,w24,w28],[w1,w5,w283,w4,w0,w97,w3],[w244,w1,w5,w4,w0,w97,w3],[w1,w5,w2,w0,w97,w10,w3],[w7,w1,w5,w2,w0,w97,w3],[w7,w1,w5,w2,w97,w3],[w7,w1,w5,w2,w300,w3],[w1,w5,w2,w4,w0,w528,w3],[w361,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w0,w532,w3],[w118,w1,w5,w2,w0,w20],[w13,w1,w5,w4,w0,w35,w3],[w7,w1,w5,w2,w0,w35,w3],[w7,w1,w5,w2,w35,w3],[w9,w1,w5,w2,w0,w35,w3],[w9,w108,w1,w5,w2,w0,w3],[w13,w1,w5,w4,w0,w3,w48],[w7,w1,w5,w2,w0,w3,w48],[w9,w1,w5,w2,w0,w48],[w120,w1,w5,w2,w4,w0,w3],[w1,w5,w78,w37,w4,w0,w3],[w7,w13,w1,w5,w37,w0,w3],[w9,w13,w1,w5,w37,w0,w3],[w7,w1,w5,w2,w178,w3],[w203,w5,w2,w4,w0,w3],[w7,w1,w5,w2,w0,w3,w115],[w9,w1,w5,w2,w0,w115],[w53,w1,w5,w86,w4,w0,w3],[w40,w5,w2,w0,w10,w3],[w7,w40,w5,w2,w0,w3],[w40,w5,w2,w0,w3,w14],[w9,w40,w5,w2,w0,w3],[w1,w5,w86,w4,w0,w21,w3],[w1,w5,w86,w4,w0,w3,w49],[w1,w5,w2,w86,w0,w10,w3],[w7,w1,w5,w2,w86,w0,w3],[w1,w5,w2,w86,w0,w3,w14],[w9,w1,w5,w2,w86,w0,w3],[w1,w5,w2,w0,w3,w314],[w130,w1,w5,w2,w0,w3],[w82,w255,w1,w5,w2,w0,w3],[w160,w82,w1,w5,w2,w0,w3],[w123,w1,w5,w2,w4,w0,w3],[w7,w1,w5,w2,w0,w3,w19],[w1,w5,w2,w0,w19,w14],[w9,w1,w5,w2,w0,w19],[w140,w1,w5,w2,w4,w0,w19],[w123,w1,w5,w2,w4,w0,w19],[w1,w5,w2,w0,w10,w19],[w7,w1,w5,w2,w4,w0,w19],[w7,w1,w5,w2,w0,w19],[w1,w5,w2,w0,w19,w185],[w130,w1,w5,w2,w0,w19],[w107,w1,w5,w4,w0,w3],[w1,w5,w18,w104,w4,w0,w3],[w1,w5,w18,w0,w21,w3,w14],[w9,w1,w5,w18,w0,w21,w3],[w162,w1,w5,w2,w0,w3],[w7,w1,w5,w2,w173,w0,w3],[w1,w5,w2,w173,w0,w3],[w250,w1,w5,w2,w0,w3],[w12,w1,w5,w18,w2,w0,w3],[w12,w1,w5,w18,w2,w3],[w1,w5,w18,w2,w0,w24,w3],[w101,w1,w5,w2,w0,w10,w3],[w7,w101,w1,w5,w2,w0,w3],[w101,w1,w5,w2,w0,w3,w14],[w9,w101,w1,w5,w2,w0,w3],[w43,w1,w5,w2,w0,w21,w3],[w7,w1,w5,w63,w0,w21,w3],[w1,w5,w2,w0,w21,w3,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 222) (nx := stop_x_5) (decHints stop_P 771 [12253724708668379957,17626871227746613683,3224466402220943885,16283183318624894239,13900845955413047103,17784457435146171387,2093902202022261122,1449617140267220879,6826822746254482385,716511136447265679,1405496029575722559,12745094530969834035,18425265443451827224,2175486220911591753,17527464595081270033,1248694842655984711,12761429764795052857,3859636854424127929,5827993351288361241,1418969103027368241,1025359694622277939,1808071089356677973,4060546158029175753,14770627144827765557,2158795552299930931,2007392531640440997,5899518793549303228,16256644440316122619,16073664696625822449,3536646302874868817,3595312799319137779,14072584406366894862,8156307125846620956,16091684853612728117,2175553840874394465,18288867082942427617,1630054698940565021,1376209909600039281,16226885008706704142,10583900165104538416,3536203225375952657,11438107172139343633,8867008730973344030,3711435644422462961,3328462634235764529,4841899040544612831,16226804676149977393,3391546837962951152,13971046972517194769,1809908423070323442,17371532073565754126,1238792405283633426,1374637135609671955,1707199692734145310,3594210113160615198,1373921078689194286,6143280335667729247,1577981656488418387,10462163289719781134,6850838712821035489,17357213370343038484,1665753080704129805,1749072179438375393,17660935586178342385,16236917107333599657,17983118870489920849,11093176665167159683,2167743339734441457,7347446208590531231,1300999393110858047,6130104708219016462,1302042036844976156,868660167344999470,1228384559316280818,2157678994359218655,1257031091432133094,3572866908306795294,431618191]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w31,w1,w5,w2,w0,w21,w3],[w7,w1,w5,w2,w21,w3,w11],[w81,w7,w1,w5,w2,w0,w3],[w12,w1,w5,w2,w0,w21,w3],[w81,w1,w5,w2,w0,w14],[w1,w5,w2,w0,w24,w21,w3],[w102,w5,w2,w4,w0,w3],[w255,w1,w142,w2,w4,w0,w3],[w1,w5,w142,w2,w0,w3,w14],[w9,w1,w5,w142,w2,w0,w3],[w384,w1,w5,w2,w4,w0,w3],[w22,w1,w5,w78,w4,w0,w3],[w22,w13,w1,w5,w0,w3,w14],[w9,w22,w13,w1,w5,w0,w3],[w22,w12,w1,w5,w2,w0,w3],[w22,w12,w1,w5,w2,w3],[w22,w1,w5,w2,w0,w24,w3],[w200,w5,w78,w2,w4,w0,w3],[w200,w5,w2,w4,w0,w3],[w391,w5,w78,w2,w4,w0,w3],[w26,w1,w5,w78,w4,w0,w3],[w1,w5,w78,w2,w0,w10,w3],[w7,w1,w5,w78,w2,w0,w3],[w1,w5,w78,w2,w0,w3,w14],[w9,w1,w5,w78,w2,w0,w3],[w1,w5,w95,w2,w0,w3,w183],[w1,w5,w2,w0,w3,w183],[w229,w1,w5,w2,w0,w3],[w1,w5,w95,w2,w0,w3,w11],[w7,w1,w5,w2,w0,w3,w180],[w13,w23,w5,w4,w0,w3],[w26,w13,w1,w5,w0,w10,w3],[w26,w7,w13,w1,w5,w0,w3],[w43,w13,w1,w5,w2,w0,w3],[w7,w162,w1,w5,w2,w0,w3],[w134,w7,w13,w1,w5,w0,w3],[w13,w1,w5,w2,w0,w3,w20],[w31,w13,w1,w5,w2,w0,w3],[w7,w13,w1,w5,w2,w3,w11],[w1,w5,w2,w286,w0,w3],[w12,w13,w1,w5,w2,w0,w3],[w156,w9,w13,w1,w5,w0,w3],[w13,w1,w5,w2,w0,w24,w3],[w1,w5,w2,w4,w0,w521,w3],[w109,w1,w5,w2,w0,w10,w3],[w7,w109,w1,w5,w2,w0,w3],[w109,w1,w5,w2,w4,w0,w11],[w1,w5,w2,w4,w0,w177,w3],[w7,w1,w5,w2,w4,w153,w3],[w7,w91,w1,w5,w2,w4,w3],[w7,w1,w5,w63,w0,w3,w49],[w7,w1,w5,w2,w0,w177,w3],[w7,w1,w5,w2,w153,w3],[w7,w91,w1,w5,w2,w3],[w1,w5,w2,w4,w0,w311,w3],[w236,w1,w5,w2,w0,w3],[w23,w5,w2,w4,w0,w307,w3],[w263,w23,w5,w2,w4,w0,w3],[w23,w5,w2,w0,w10,w3],[w7,w23,w5,w2,w0,w3],[w1,w5,w141,w2,w0,w10,w3],[w7,w1,w5,w141,w2,w0,w3],[w378,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w0,w70,w10,w3],[w7,w1,w5,w2,w0,w70,w3],[w1,w5,w2,w4,w0,w525,w3],[w237,w1,w5,w2,w0,w3],[w7,w238,w1,w5,w2,w0,w3],[w26,w7,w1,w5,w68,w0,w3],[w26,w7,w1,w5,w2,w0,w20],[w26,w1,w5,w2,w0,w20],[w1,w5,w2,w30,w0,w3,w20],[w7,w1,w5,w2,w0,w3,w90],[w9,w1,w5,w2,w0,w90],[w167,w5,w2,w4,w0,w3],[w61,w1,w5,w2,w0,w10,w3],[w43,w1,w5,w2,w0,w11],[w39,w5,w2,w0,w10,w3],[w1,w5,w111,w2,w0,w10,w3],[w75,w5,w2,w4,w0,w3],[w9,w1,w5,w2,w0,w20],[w7,w1,w5,w2,w0,w3,w223],[w1,w5,w2,w68,w0,w3,w20],[w31,w1,w5,w2,w68,w0,w3],[w230,w7,w1,w5,w2,w0,w3],[w7,w1,w5,w2,w0,w3,w114],[w7,w1,w5,w2,w0,w114],[w132,w1,w5,w2,w0,w3,w20],[w7,w242,w5,w2,w0,w3],[w7,w1,w5,w2,w0,w3,w184],[w31,w1,w5,w2,w0,w20],[w7,w75,w5,w2,w0,w3,w20],[w7,w75,w5,w2,w0,w3],[w7,w1,w5,w2,w0,w20,w11],[w75,w5,w2,w0,w3,w20],[w1,w204,w5,w2,w0,w3,w20],[w1,w5,w2,w0,w20,w11],[w7,w61,w1,w5,w2,w0,w3],[w7,w39,w5,w2,w0,w3],[w7,w1,w5,w111,w2,w0,w3],[w12,w1,w5,w206,w2,w0,w3],[w190,w12,w1,w5,w2,w0,w3],[w12,w1,w5,w2,w146,w0,w3],[w133,w12,w1,w5,w2,w0,w3],[w12,w1,w5,w209,w2,w0,w3],[w9,w274,w5,w2,w0,w3],[w9,w1,w5,w2,w0,w303,w3],[w9,w1,w5,w2,w299,w0,w3],[w9,w1,w5,w2,w0,w302,w3],[w9,w1,w5,w2,w301,w0,w3],[w9,w167,w5,w2,w0,w3],[w1,w5,w290,w4,w0,w3,w11],[w1,w277,w5,w2,w0,w3,w117],[w61,w1,w5,w2,w0,w3,w117],[w31,w61,w1,w5,w2,w0,w3],[w39,w5,w2,w4,w0,w11],[w1,w5,w111,w2,w4,w0,w11],[w39,w5,w111,w2,w4,w0,w3],[w39,w5,w2,w150,w0,w3],[w39,w5,w2,w64,w0,w3],[w1,w5,w111,w2,w64,w0,w3],[w1,w204,w5,w2,w150,w0,w3],[w1,w6,w2,w4,w524,w35,w3],[w1,w6,w2,w4,w0,w531,w3],[w139,w1,w6,w2,w4,w0,w186],[w7,w13,w1,w6,w4,w35,w3],[w13,w1,w6,w4,w0,w3,w186],[w120,w54,w1,w2,w4,w0,w3],[w377,w1,w6,w2,w4,w0,w3],[w9,w13,w1,w6,w4,w0,w48],[w13,w1,w6,w4,w0,w48,w11],[w120,w13,w1,w6,w4,w0,w3],[w1,w6,w2,w4,w0,w514,w3],[w228,w120,w1,w6,w2,w4,w0],[w251,w139,w1,w6,w2,w4,w0],[w39,w143,w2,w4,w0,w3],[w1,w143,w2,w64,w0,w3],[w203,w6,w18,w4,w0,w3],[w40,w41,w2,w4,w0,w3],[w40,w52,w2,w4,w0,w3],[w12,w40,w6,w2,w4,w0,w3],[w40,w6,w2,w4,w0,w24,w3],[w123,w1,w6,w2,w4,w0,w3],[w110,w6,w2,w4,w0,w19],[w1,w52,w2,w4,w0,w19],[w12,w1,w6,w2,w4,w0,w19],[w12,w1,w6,w2,w4,w19],[w1,w6,w2,w4,w0,w24,w19],[w259,w1,w6,w2,w4,w0,w19],[w140,w1,w6,w2,w4,w0,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 222) (nx := stop_x_5) (decHints stop_P 625 [15500819379306834204,7417845430515347681,1216838138961427217,16269800193089679635,7345627140298642608,11470139874893502303,3725517108471336733,17667536902130365758,1752628096168328169,13145766190769189189,4014873517493064055,13898443668793487157,2168785659852693012,12758948152199298579,8914306325450191331,1857156185108143995,1230322308848255377,13301678334825330969,2166820448436011239,1380909429588107131,8655341108436384526,9930297618481619173,16363690566157692686,3968718564578365968,3390681324601815409,1900271313635827484,2278560900714651953,12617625371847805155,3535907224920756672,11471198034875063647,1016600621499880223,1805411695317817711,1014173252870934034,17432285365834096115,1373058100580960285,1014173162462843217,1240426759756788043,3680340514605997407,1385165306537456353,1014175340543730462,16365537763123211801,3279147279551307249,1490428906972625899,12760036060909648654,1814408917303761851,16365539219620449550,13939754397569588817,11421655398887658187,2157540339142521311,1373933108194384137,12768005011780243835,1809869914475011614,2158227934741126929,1518010291304128456,3823014097659826513,1825419190468809491,3675371560602505969,2166759259596554465,11465619503991616095,1539982657857723577,9066733756160]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w192,w140,w1,w6,w2,w4,w0],[w123,w1,w6,w2,w4,w0,w19],[w34,w6,w2,w4,w0,w19],[w1,w41,w2,w4,w0,w19],[w7,w1,w6,w2,w216,w0,w19],[w7,w192,w1,w6,w2,w0,w19],[w427,w6,w2,w4,w0,w19],[w1,w441,w2,w4,w0,w19],[w1,w278,w2,w4,w0,w19],[w107,w1,w6,w4,w0,w3,w14],[w9,w107,w1,w6,w4,w0,w3],[w1,w52,w18,w4,w0,w21,w3],[w12,w1,w6,w18,w4,w21,w3],[w102,w6,w18,w4,w0,w3],[w133,w12,w1,w6,w18,w4,w3],[w245,w1,w6,w2,w4,w0,w3],[w7,w249,w1,w6,w4,w0,w3],[w81,w12,w1,w6,w2,w4,w0],[w102,w6,w2,w4,w0,w14],[w360,w1,w6,w4,w0,w3,w11],[w102,w6,w2,w4,w0,w11],[w22,w13,w1,w52,w4,w0,w3],[w22,w12,w1,w6,w146,w4,w3],[w13,w23,w6,w4,w0,w10,w3],[w7,w13,w23,w6,w4,w0,w3],[w26,w13,w1,w41,w4,w0,w3],[w26,w13,w1,w6,w4,w0,w20],[w13,w1,w169,w4,w0,w3,w11],[w376,w1,w41,w2,w4,w0,w3],[w7,w91,w1,w6,w63,w4,w3],[w23,w436,w2,w4,w0,w3],[w23,w6,w2,w4,w0,w545],[w23,w438,w2,w4,w0,w3],[w23,w6,w2,w4,w0,w225],[w23,w6,w2,w4,w0,w8,w3],[w23,w6,w2,w4,w0,w28],[w23,w5,w6,w2,w0,w10,w3],[w398,w6,w2,w4,w0,w3],[w23,w41,w2,w4,w0,w3],[w23,w6,w2,w4,w0,w20],[w23,w125,w2,w4,w0,w3],[w1,w6,w2,w4,w0,w70,w28],[w1,w41,w2,w4,w0,w70,w3],[w1,w6,w2,w4,w0,w70,w20],[w26,w1,w6,w68,w4,w0,w20],[w76,w1,w6,w2,w0,w3,w538],[w319,w76,w1,w6,w2,w0,w3],[w409,w41,w2,w4,w0,w3],[w1,w41,w2,w4,w0,w88,w3],[w426,w41,w2,w4,w0,w3],[w39,w41,w2,w4,w0,w3],[w39,w6,w47,w4,w0,w3],[w1,w6,w68,w4,w0,w3,w223],[w1,w6,w465,w4,w0,w3],[w1,w6,w63,w4,w0,w114],[w7,w38,w75,w6,w2,w0,w3],[w7,w75,w6,w2,w4,w0,w11],[w76,w1,w6,w2,w0,w3,w20],[w7,w1,w125,w2,w0,w3,w20],[w75,w6,w2,w4,w0,w11],[w7,w346,w1,w6,w2,w0,w3],[w31,w76,w1,w6,w2,w0,w3],[w7,w1,w205,w2,w0,w3,w11],[w110,w6,w2,w4,w0,w541],[w410,w52,w2,w4,w0,w3],[w1,w52,w2,w4,w0,w517,w3],[w1,w52,w448,w2,w4,w0,w3],[w420,w52,w2,w4,w0,w3],[w1,w52,w466,w4,w0,w3],[w362,w1,w52,w4,w0,w3],[w234,w12,w1,w5,w2,w0,w3],[w12,w1,w5,w281,w2,w0,w3],[w190,w1,w6,w146,w4,w0,w3],[w12,w1,w6,w2,w4,w0,w114],[w133,w1,w6,w209,w4,w0,w3],[w12,w243,w6,w2,w4,w0,w3],[w12,w1,w6,w2,w4,w0,w184],[w12,w1,w94,w5,w2,w0,w3],[w12,w50,w1,w5,w2,w0,w3],[w12,w1,w5,w6,w2,w8,w3],[w12,w15,w1,w5,w6,w2,w3],[w12,w1,w5,w62,w2,w0,w3],[w66,w12,w1,w5,w2,w0,w3],[w1,w94,w5,w2,w0,w24,w3],[w50,w1,w5,w2,w0,w24,w3],[w1,w5,w6,w2,w0,w24,w28],[w1,w5,w62,w2,w0,w24,w3],[w66,w1,w5,w2,w0,w24,w3],[w364,w1,w6,w4,w0,w3],[w139,w1,w169,w2,w4,w0,w11],[w196,w1,w169,w4,w0,w3],[w348,w1,w6,w2,w0,w3],[w31,w1,w205,w2,w0,w3],[w39,w279,w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 222) (nx := stop_x_5) (decHints stop_P 253 [17645447615759652112,5268638027144575261,16071820898853680628,4818064526804369,17897034928384020959,3548117284156465081,17357333529501970707,1225260646804781341,14816676876450389776,17382637948614180013,2159636411340986653,1374480762774352025,13899017996331072286,63335970143161143,1005957688355205136,1711616258349284331,1239355802090856753,74751256029011731,6846334202625786081,5827995597015686653,4786243690828032,13339096405579108831,1023690412434038832,1209530933177487819,14492005155185988063,17055484259100794353,7219138335581451331,91127177908705]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ (stop_d_6_3 ++ stop_d_6_4)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 stop_l_6_4)))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 694 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w1,w5,w2,w4,w0,w306,w3],[w1,w6,w2,w495,w4,w0,w3],[w266,w1,w6,w2,w4,w0,w3],[w264,w1,w5,w2,w4,w0,w3],[w1,w5,w456,w2,w4,w0,w3],[w36,w1,w5,w29,w4,w0,w3],[w36,w1,w5,w2,w4,w0,w8,w3],[w13,w36,w1,w5,w4,w0,w3],[w7,w36,w1,w5,w2,w0,w3],[w1,w6,w18,w148,w4,w0,w3],[w1,w6,w2,w4,w0,w312,w3],[w334,w1,w6,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w128,w3],[w7,w1,w6,w2,w4,w128,w3],[w57,w6,w2,w103,w4,w0,w3],[w1,w5,w2,w103,w4,w0,w3],[w241,w1,w6,w2,w4,w0,w3],[w1,w6,w2,w4,w0,w225],[w7,w1,w6,w2,w103,w4,w3],[w32,w57,w6,w18,w4,w0,w3],[w56,w32,w5,w2,w4,w0,w3],[w1,w5,w207,w2,w4,w0,w3],[w32,w93,w5,w2,w4,w0,w3],[w32,w27,w1,w5,w4,w0,w3],[w32,w1,w5,w2,w4,w0,w8,w3],[w32,w1,w5,w18,w4,w0,w3],[w7,w32,w1,w5,w2,w0,w3],[w353,w1,w6,w2,w4,w0,w3],[w57,w1,w6,w2,w4,w0,w19],[w1,w144,w18,w2,w4,w0,w3],[w22,w1,w144,w2,w4,w0,w3],[w1,w437,w6,w2,w4,w0,w105,w3],[w331,w1,w6,w2,w4,w0,w105,w3],[w1,w6,w18,w2,w4,w105,w3],[w22,w1,w6,w2,w4,w105,w3],[w1,w6,w463,w2,w4,w0,w105,w3],[w332,w1,w6,w2,w4,w0,w105,w3],[w1,w6,w2,w474,w4,w0,w3],[w92,w1,w6,w2,w4,w0,w19],[w56,w55,w5,w2,w4,w0,w3],[w85,w55,w1,w5,w2,w0,w3],[w85,w268,w1,w6,w2,w4,w0,w3],[w85,w1,w5,w6,w2,w0,w3],[w85,w1,w5,w2,w0,w3],[w1,w5,w458,w2,w4,w0,w3],[w367,w1,w5,w2,w4,w0,w3],[w93,w55,w5,w2,w4,w0,w3],[w27,w55,w1,w5,w2,w4,w0,w3],[w55,w1,w5,w2,w4,w0,w8,w3],[w7,w55,w1,w5,w2,w0,w3],[w1,w6,w2,w482,w4,w0,w3],[w1,w5,w434,w2,w4,w0,w3],[w189,w1,w5,w2,w4,w0,w3],[w56,w51,w5,w2,w4,w0,w3],[w56,w27,w1,w5,w2,w4,w0,w3],[w56,w1,w5,w2,w4,w0,w8,w3],[w56,w7,w1,w5,w2,w0,w3],[w1,w5,w2,w4,w0,w80,w3],[w265,w1,w5,w2,w4,w0,w3],[w27,w93,w1,w2,w4,w0,w3],[w15,w93,w1,w2,w4,w0,w3],[w7,w93,w1,w5,w2,w0,w3],[w1,w5,w2,w4,w0,w304,w3],[w1,w5,w450,w2,w4,w0,w3],[w51,w1,w67,w2,w4,w0,w3],[w51,w27,w1,w5,w2,w4,w0,w3],[w51,w27,w1,w2,w4,w0,w3],[w51,w1,w46,w2,w4,w0,w3],[w51,w1,w5,w2,w4,w0,w8,w3],[w51,w15,w1,w5,w2,w4,w0,w3],[w51,w15,w1,w2,w4,w0,w3],[w51,w1,w5,w18,w2,w4,w0,w3],[w22,w51,w1,w5,w2,w4,w0,w3],[w7,w51,w1,w5,w2,w0,w3],[w370,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w98,w3],[w137,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w3,w129],[w13,w1,w67,w5,w4,w0,w3],[w1,w67,w5,w2,w0,w10,w3],[w7,w1,w67,w5,w2,w0,w3],[w1,w67,w5,w2,w0,w3,w14],[w9,w1,w67,w5,w2,w0,w3],[w165,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w29,w4,w0,w8,w3],[w1,w5,w2,w29,w4,w0,w3,w28],[w1,w5,w37,w29,w4,w0,w3],[w22,w1,w5,w29,w4,w0,w3],[w26,w1,w5,w29,w4,w0,w3],[w1,w5,w2,w174,w4,w0,w3],[w159,w1,w5,w2,w4,w0,w3],[w231,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w29,w0,w10,w3],[w7,w1,w5,w2,w29,w4,w0,w3],[w7,w1,w5,w2,w29,w0,w3],[w1,w5,w2,w29,w0,w3,w14],[w9,w1,w5,w2,w29,w4,w0,w3],[w9,w1,w5,w2,w29,w0,w3],[w1,w5,w2,w29,w4,w0,w3,w11],[w413,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w154,w3],[w1,w5,w2,w147,w4,w0,w3],[w1,w5,w2,w4,w0,w3,w71],[w1,w5,w2,w4,w0,w71],[w60,w1,w5,w18,w4,w0,w3],[w60,w1,w5,w2,w0,w10,w3],[w7,w60,w1,w5,w2,w0,w3],[w60,w1,w5,w2,w0,w3,w14],[w9,w60,w1,w5,w2,w0,w3],[w60,w1,w5,w2,w4,w0,w3,w11],[w77,w1,w5,w2,w4,w0,w3],[w77,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w88,w3],[w1,w5,w126,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w3,w181],[w27,w1,w5,w2,w4,w0,w8,w3],[w27,w15,w1,w5,w2,w4,w0,w3],[w53,w27,w1,w5,w4,w0,w3],[w27,w1,w5,w4,w0,w21,w3],[w27,w1,w5,w4,w0,w3,w49],[w27,w1,w5,w2,w30,w4,w0,w3],[w27,w1,w5,w2,w0,w10,w3],[w7,w27,w1,w5,w2,w4,w0,w3],[w7,w27,w1,w5,w2,w0,w3],[w27,w1,w5,w2,w0,w3,w14],[w9,w27,w1,w5,w2,w0,w3],[w79,w1,w5,w2,w4,w0,w3],[w79,w5,w2,w4,w0,w3],[w1,w5,w69,w4,w0,w3],[w100,w1,w5,w4,w0,w3],[w1,w5,w2,w4,w0,w3,w89],[w1,w5,w2,w4,w0,w89],[w1,w46,w2,w4,w0,w8,w3],[w1,w46,w5,w2,w0,w10,w3],[w7,w1,w46,w5,w2,w0,w3],[w1,w46,w5,w2,w0,w3,w14],[w9,w1,w46,w5,w2,w0,w3],[w1,w46,w5,w2,w4,w0,w3,w11],[w17,w1,w5,w2,w4,w0,w8,w3],[w17,w1,w5,w2,w4,w0,w3],[w17,w5,w2,w4,w0,w8,w3],[w17,w5,w2,w4,w0,w3],[w189,w1,w5,w2,w4,w0,w8,w3],[w42,w5,w2,w4,w0,w8,w3],[w15,w1,w5,w2,w4,w0,w8,w3],[w15,w1,w2,w4,w0,w8,w3],[w1,w5,w2,w4,w0,w8,w3,w28],[w1,w5,w37,w2,w4,w0,w8,w3],[w53,w1,w5,w2,w4,w0,w8,w3],[w1,w5,w18,w2,w4,w0,w8,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 694) (nx := stop_x_6) (decHints stop_P 4415 [6137275049867160363,4767945403150581683,1589192540996093250,3738112034820485343,3738112019786839092,3481057597732029252,4909864153891618819,1256803703391659314,16102354339964998455,3683401621040076656,1239967311551800386,12912961649208145351,3874314217899424575,4770457970070459211,12988681372589761204,6071626033364385714,4908421601805405685,6643409659754521139,6133394933546337107,16161682111404569568,1004325750284484889,3315348675340023830,3765886729118232067,3474264536215728864,6671816706308845571,9507366562164957428,17886101179458457157,4942434453644583681,16160041848638370015,3721958945248567345,6124931640524403504,16150717872015101442,6003885038509426547,6018765491233477163,16308453584722534212,5886751545056424784,1117167401068352375,8147994703337480280,12823167600098877235,16275451675309790481,1009651033753984513,1095222493099880671,11808473567708848949,1216836885165398490,5828539947117584691,3120486783572304755,1306393828643451410,15956556205996065316,3612418047594083507,18424843120943774239,3619784946815022000,4689008289730243420,1018571168970654478,4598707112375571523,2252348793147376819,2540789102761938757,12759922412735906068,6345306178931806810,18001421267227663151,3727610720161031040,17668467928625978930,2536056770522755920,235367920286650851,86428223955604382,1288070111378145765,11615366273616093408,1306854923819488530,5828063506996453713,2453919822261658337,374989768962742801,720611129315822110,16145405823781188849,146962931264651810,4684026590698447105,1165893405669068307,432677657261446481,1009616785505190158,3618698505124635153,3616639205995934498,2486975331298488867,4542143266501811,3765927587927311603,6004233989259512610,3693870000903508819,13491583487234559800,3841355111955555051,13514939129094425397,2534734109666032472,2540386522842058979,11200754789747278606,3522435120154686643,5828592380044071748,5922835205635060915,8296248661212633843,1904762209069839283,6123122788943348515,2525995076571571116,2898117153364058675,63933363346717490,4314504807001752366,4698694987167971089,3850880399878267924,3522994907162665803,16388902149307908785,2585940358868474704,5990697037633304638,5997442583852298802,2531933020906205749,6004180469483250462,16299410112754355762,17559799730537706032,3662270719568434074,12849705786587279570,16203699373510630177,16085084684995871408,6139139817726669536,1716149699763829170,3549982548366074737,1248404197619338789,1005768607817618231,12329636819917844302,4844495876559974626,13551114897030060867,12950861260908642259,1971856318658182618,12912861735239886117,14210323350959177297,2545440890299497676,1018723576996671715,16203720621751911299,2491540854651441971,5828707896176882211,6006335982878793955,18406457148422406706,3693795504642270154,5923830486597301295,2531959032882797395,3823034027210026069,6158480509439914908,3684540713477923887,13321893236264612780,1451321490146856435,12804211213239262002,2176278963444495427,4265819234111271765,8060835362986647775,2531959653543050717,1026169100288996131,2532057271130870581,3617273665475704099,5931859851099658946,14218464243879924146,3523357468450313525,3608530831369094453,1736110113304928083,12912433876069987779,14088119603833217843,2171741877584047921,1378718402431774515,8147948149900718370,12818278302358901043,2531925359319708594,1346949139228266011,17542914815975692111,3672388895073039350,3968077063444427336,16308400945935102754,1383138834426970960,1375832641667151153,8147877117550076195,4031251171353110513,5409197747239723297,1229000077560951825,9163546453372451627,13813941178337608370,16075614203335799314,1522057305398317440,17505799675374068097,3329342378313913105,12624465165185855969,10634392372503634686,12847399354318840707,2283059018146591924,1014646857323647103,1454122265838817611,3684826171845980481,17357180762917495089,3656662442344243511,18100848926350512931,4590156705445253971,4809760509697311540,4271668593406225323,15128736227222334459,3750989283394991341,5382683652070259699,3704197684831441725,14193239723061983300,3112932867402577791,12988688150329537332,17142104597662744810,12332754993426941421,1217121624622574388,16308566985541987125,8437633631463785296,3112869390276097367,8149057032877719857,1909398666515884868,12759299044881928994,13254341828196504855,9033162195240246289,6723742565310456193,15265110474910586248,2453963388525725683,9501890667554816979,9476456665088261759,6795666319468656668,5413578238405940616,16234092044372917970,5727254137656577520,13797788956867092188,17569617622676371384,2369897538145611163,17334233543588724018,1374480935436500471,17111417658443374350,8149118012095971309,4691263252825476891,3617555029944139581,3761474441611784994,3874322954664016654,3765488826471920459,16434902838524582670,7819137511719450672,3968079407686426098,4698173960004915762,3727840645299244609,10366156865990258965,2387240675691925811,1447644710344791060,2157528301137018734,12760992154828017986,3545478473592803668,1248092978463585041,3765883482972147707,6409432726070473499,2158100468690142228,1261404756160602514,14322687030886515787,5236428805994792070,2892420639099209860,17446810302103492034,13988067747451472372,17525795272776996885,3946063390270000929,3711497303957436478,18428505151308540920,9455323067337380381,17632670823107142840,5256065243570483485,3472802124611941553,2254918804727526579,3545226750092579826,5418825344845885811,10318467196251091491,3681537750703477555,17371353306456388401,1378651429038928669,4554021242622063393,3545090600025011508,3696066885024822033,1238827109069403101,1240515057120567091,12174139343127097675,12766348235116854515,1499481186808045074,5409187209185447694,4846956203232207651,17939754765063897313,1665788286938001969,3117409400011314545,3580735834418443608,3130306381378555429,17389875154016081176,17373957253691395964,16073674676789908353,1249783059068099137,431377620078238159,7202416734930682177,1467486545568153921,1382063100208062273,1373894995308843822,12808029211835151025,4476377863532262323,4675148928161641459,1238843062817513857,2382790235062669359,1018114512514633491,16785445233090231761,15195464092376700623,11463939041676565981,3616693424303648276,3694108622017409571,9569922437682573793,2029427236877062968,7203569237790538489,2382896986436268959,11461119891633123598,1016197092195421968,16275247220034445847,4474114124994778290,3322476809491977631,11461131987804426466,1238907141219733265,2369753355762397459,1392213933054705970,6004233864523998033,16380528505361085267,5988434775786083154,12358751702710688565,14937657848374855763,11897934979156533052,13097908030651309555,3834029130336448052,1960527858802897973,15356697890584277427,440775922786652639,7052448666608418511,3320016803036482387,3736566235641287960,12922293053832901393,11472532005180224817,1519791010200096279,1238861610656806065,16250709251594457883,1234304130564065776,3537315087768692255,1392548180026151198,3833041936347935057,17379920177203845905,2157657364150743845,11476846773080773094,1665752304993822009,17669090522434983263,3703962180787590019,6146662717375980837,7633977285908386253,5847345040295514341,5562936017291672985,2538129490232686431,14953044954406925091,3717736839245693757,17670921192518214111,16090036714693407619,5426075809729948241,17387074267534111051,5411249863617432572,12246618284967676791,3680347302461771339,5418879220914975511,1288921548995109667,8511224072785229747,16084451111818443971,7052572273976161905,11183806522216996627,3728261270480293157,2535865317958149019,16388901560478151438,12902022189799912370,11471991630477871924,1126166044725419516,18275490729423036218,2518563735891238889,11597763127697071931,11599600949457320435,14419960168978292979,5469654722084293427,4576184107514704611,3518433970260352499,12953511358731957067,11499365096268706739,2158239325030140734,12949172408129895193,12939368644875072439,13083483809366645561,17633723254719771828,3083155809175991712,15247837839797211347,14218093658592309472,10511323593552800858,18428327116435693052,2157481166349793565,1032057868014182170,1139683026730547634,17415672191240674173,1032262516416723485,11518507047027313804,17661698648504661342,6458689124926874922,2157676851436669723,13664448807870521274,13917091617493961561,4693616209817770008,5877725185313452835,12816975287990476699,71653441933777]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w1,w5,w2,w4,w0,w8,w21,w3],[w22,w1,w5,w2,w4,w0,w8,w3],[w13,w1,w5,w2,w4,w0,w8,w3],[w1,w5,w16,w2,w4,w0,w8,w3],[w1,w5,w16,w4,w0,w8,w3],[w1,w5,w16,w4,w0,w3],[w1,w5,w2,w4,w0,w8,w221,w3],[w119,w1,w5,w2,w4,w0,w8,w3],[w25,w1,w5,w2,w4,w0,w8,w3],[w25,w1,w5,w4,w0,w8,w3],[w25,w1,w5,w4,w0,w3],[w1,w5,w2,w4,w0,w8,w3,w49],[w26,w1,w5,w2,w4,w0,w8,w3],[w1,w5,w2,w30,w4,w0,w8,w3],[w1,w5,w2,w30,w4,w8,w3],[w7,w1,w5,w2,w4,w0,w8,w3],[w7,w1,w5,w2,w4,w8,w3],[w7,w1,w5,w2,w0,w8,w3],[w7,w1,w5,w2,w8,w3],[w1,w5,w2,w0,w8,w3,w14],[w9,w1,w5,w2,w4,w0,w8,w3],[w9,w1,w5,w2,w0,w8,w3],[w1,w5,w2,w4,w0,w8,w3,w11],[w33,w1,w5,w2,w4,w0,w8,w3],[w1,w5,w2,w4,w0,w8,w3,w116],[w1,w5,w2,w4,w0,w3,w116],[w65,w1,w5,w2,w4,w0,w8,w3],[w65,w1,w5,w2,w4,w0,w3],[w419,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w3,w222],[w44,w15,w1,w2,w4,w0,w3],[w44,w1,w5,w2,w4,w0,w21,w3],[w44,w13,w1,w5,w2,w4,w0,w3],[w44,w1,w5,w2,w4,w0,w3,w49],[w44,w1,w5,w2,w0,w10,w3],[w44,w1,w5,w2,w0,w3,w14],[w9,w44,w1,w5,w2,w0,w3],[w44,w1,w5,w2,w4,w0,w3,w11],[w33,w44,w1,w5,w2,w4,w0,w3],[w407,w1,w5,w2,w4,w0,w3],[w15,w1,w5,w2,w0,w10,w3],[w15,w1,w5,w2,w4,w0,w3,w182],[w1,w5,w2,w4,w0,w3,w182],[w322,w1,w5,w2,w4,w0,w3],[w15,w1,w5,w2,w4,w0,w3,w28],[w15,w1,w5,w37,w2,w4,w0,w3],[w26,w15,w1,w5,w2,w4,w0,w3],[w15,w1,w5,w2,w30,w4,w3],[w7,w15,w1,w5,w2,w4,w0,w3],[w7,w15,w1,w5,w2,w4,w3],[w7,w15,w1,w5,w2,w0,w3],[w7,w15,w1,w5,w2,w3],[w15,w1,w5,w2,w0,w3,w14],[w9,w15,w1,w5,w2,w4,w0,w3],[w9,w15,w1,w5,w2,w0,w3],[w15,w1,w5,w2,w4,w0,w3,w11],[w45,w5,w2,w4,w0,w3,w28],[w45,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w21,w3,w28],[w13,w1,w5,w2,w4,w0,w3,w28],[w26,w1,w5,w2,w4,w0,w28],[w1,w5,w2,w30,w4,w0,w3,w28],[w1,w5,w2,w0,w10,w3,w28],[w7,w1,w5,w2,w4,w0,w3,w28],[w7,w1,w5,w2,w0,w3,w28],[w9,w1,w5,w2,w4,w0,w28],[w9,w1,w5,w2,w0,w28],[w1,w5,w2,w4,w0,w28,w11],[w1,w5,w2,w4,w509,w0,w3],[w161,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w97,w3],[w1,w5,w2,w4,w300,w0,w3],[w118,w1,w5,w2,w4,w0,w21,w3],[w118,w13,w1,w5,w2,w4,w0,w3],[w118,w1,w5,w2,w0,w10,w3],[w118,w7,w1,w5,w2,w0,w3],[w1,w5,w2,w4,w0,w35,w3],[w108,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w3,w48],[w13,w1,w5,w37,w4,w0,w3],[w7,w1,w5,w37,w2,w0,w3],[w9,w1,w5,w37,w2,w0,w3],[w1,w5,w2,w4,w0,w178,w3],[w1,w5,w2,w212,w4,w0,w3],[w1,w5,w2,w4,w0,w3,w115],[w53,w1,w5,w18,w4,w0,w3],[w7,w53,w1,w5,w2,w0,w3],[w9,w53,w1,w5,w2,w0,w3],[w40,w1,w5,w2,w4,w0,w3],[w40,w5,w2,w4,w0,w3],[w1,w5,w2,w86,w4,w0,w3],[w82,w1,w5,w2,w4,w0,w3],[w82,w1,w5,w2,w0,w3],[w1,w5,w2,w4,w0,w3,w19],[w1,w5,w2,w4,w0,w19],[w1,w5,w18,w4,w0,w21,w3],[w1,w5,w18,w4,w0,w3,w49],[w1,w5,w18,w2,w0,w10,w3],[w7,w1,w5,w18,w2,w4,w0,w3],[w7,w1,w5,w18,w2,w0,w3],[w1,w5,w18,w2,w0,w3,w14],[w9,w1,w5,w18,w2,w0,w3],[w271,w1,w5,w2,w4,w0,w3],[w101,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w0,w21,w10,w3],[w7,w1,w5,w2,w4,w0,w21,w3],[w7,w1,w5,w2,w0,w21,w3],[w1,w5,w2,w104,w4,w0,w3],[w1,w5,w2,w0,w21,w3,w14],[w9,w1,w5,w2,w4,w0,w21,w3],[w9,w1,w5,w2,w0,w21,w3],[w1,w5,w2,w4,w0,w21,w3,w11],[w81,w1,w5,w2,w4,w0,w3],[w270,w1,w5,w2,w4,w0,w3],[w1,w5,w142,w2,w4,w0,w3],[w1,w5,w2,w291,w4,w0,w3],[w1,w5,w2,w4,w0,w3,w313],[w22,w13,w1,w5,w4,w0,w3],[w22,w1,w5,w2,w0,w10,w3],[w22,w7,w1,w5,w2,w4,w0,w3],[w22,w7,w1,w5,w2,w0,w3],[w22,w1,w5,w2,w0,w3,w14],[w9,w22,w1,w5,w2,w0,w3],[w267,w1,w5,w2,w4,w0,w3],[w1,w5,w78,w2,w4,w0,w3],[w1,w5,w95,w2,w4,w0,w3],[w1,w5,w95,w2,w0,w3],[w1,w5,w2,w4,w0,w3,w180],[w26,w13,w1,w5,w4,w0,w3],[w13,w1,w5,w2,w0,w10,w3],[w7,w13,w1,w5,w2,w4,w0,w3],[w7,w13,w1,w5,w2,w0,w3],[w13,w1,w5,w2,w0,w3,w14],[w9,w13,w1,w5,w2,w4,w0,w3],[w9,w13,w1,w5,w2,w0,w3],[w13,w1,w5,w2,w4,w0,w3,w11],[w109,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w0,w10,w3,w49],[w7,w1,w5,w2,w4,w0,w3,w49],[w7,w1,w5,w2,w0,w3,w49],[w1,w5,w2,w149,w4,w0,w3],[w1,w5,w2,w4,w0,w49,w11],[w1,w5,w2,w4,w153,w0,w3],[w91,w1,w5,w2,w4,w0,w3],[w23,w5,w2,w4,w0,w3],[w1,w5,w141,w2,w4,w0,w3],[w1,w5,w2,w215,w4,w0,w3],[w1,w5,w2,w4,w0,w70,w3],[w1,w5,w2,w4,w298,w0,w3],[w26,w1,w5,w2,w30,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 694) (nx := stop_x_6) (decHints stop_P 4474 [16087618395454569275,1446139348208878769,1563276017486339572,4806813784710445492,13515829860577554911,16112505015106401417,14266101622151584433,14492004225512239375,2160236948885443039,16085201959927130935,2160797495706121633,16087136809364766619,4679453180572860081,17396350889220849905,15274726363100027933,13610123337932816145,1085715084470856474,15272005038253258481,12747088186469060369,17373396020358758650,3103737891741438419,13969955974234894817,17400815980664069621,12951577449190231069,2158264220387122687,1924315506081526923,17638616288202973083,2160815085265739554,18103097765513626076,17014032876880638431,12816977487015829320,2159337342117822713,2161606737339874184,16072934819948890122,4403942993854460369,17890620903147229663,13335036411424759069,18322816820517346807,4322114217621273348,18103339360177862907,2159397479194263780,16124008440706699194,13627320420043454929,13750017278122709471,17417455485758594951,2158369783228206621,5628929660266942766,6781844995582924721,17891708358560654145,6116903362842316118,3850352406575296991,6396126473025413599,16094772092178936611,2658006840920193489,3580095869759988146,3661954172941736859,8042085003164854706,3004527371183769797,11184938024584475731,17452074307019553203,5340692481211243037,5412749172939238133,12816994379628917215,17569069369855319551,16113349468559224093,16275936614289701601,16084675558888432540,8012637381425315297,12890290542916530981,2159954974785903417,7202104573911741226,16083110286897488351,13970072714332814497,17014033976398716400,2157754046578217439,2157490163787771742,2635133367015190303,13447549607175893579,13535746662643408372,12788952034900565785,13021240032216554999,15272233668993481145,8498819252875106161,12814088648276482971,1026207046123985177,2159179012940345906,4159559437285888398,15056151862589555167,18215268147939893042,13969904212727798301,7862712866112806386,7574481802627043807,16140089562622718391,1663954846731278817,11465594799082412913,1937075061358976843,11218218169532947957,13771435716331958751,6466237843482931679,16077271438032182603,1346824555354788370,1302118755179893790,2159403020001260097,2242221769775452136,1378684026601995441,12775604995372429597,16275747168167466257,1022828256771830044,2570468117083067170,1005743329497018643,3382730068151546871,5626985162397655329,1302138365954363407,5886508938748957265,4162264167197070687,4684551754282775822,16077901192137807147,17567790265289011970,3819860699011891245,6194435146172990175,15641446076236241025,3471696855727693020,3313755684194222815,1492856476444806000,207109831785945931,12931239163245368,3680348004999351627,5418850895832240919,3683154185522393635,3310395827196730865,206944654960440080,2537000844916505819,3828678855165743667,12921730258466714897,1031702657084040500,9011240807575934092,13589627250592694501,16100739825486529247,1311053443241856258,16090830134227767634,1523009499547180546,206938044650058005,1518857726759869727,1545136084362793297,3310447951424446321,1527052263029591073,4696679716723307073,7002521362664592095,1006804253279135029,12633478992156146840,17574014613100151601,13585076549622444826,7346920401622252595,11614212873510437349,17668612570840642083,2158160263823876141,3311650430650086730,3313544175782065585,1359867658628161489,6139410005295816511,9621191779269877235,5972680262944828917,3311053869090558803,16105875980816347921,13304160288020071954,14344374607572335385,4250203028869491659,13304160290611142348,17360185315125374452,2003190488822981165,3312709516166051097,16092930276549663042,3612938844425286946,8300551356731204063,16085065524300269329,12780865874998194434,5411658654391807476,6779903239143954195,1015318582673154783,1246108737615409431,3311015521741902307,1414743757100544898,2158133771855180145,12889707934949176234,17560148411018197779,3310551933133111853,3234198058660491730,8210675584852078964,4805396737167765780,3665702365715051231,3320053284165848594,16073753524763156852,12840066221335253042,12795029058640492315,10439098887609442078,6418117025520818453,1599586137967615761,5409158714279137810,3538904421105545507,15089607365742162225,2512742751630475574,11664089604268633590,16121495318093180412,13516197450322396210,3545356749462445557,1378420419809325281,2383269716418564401,1671243462492627233,1833859989386426670,8319014313242267937,1428188050549255667,1217978705475411443,5412782712335246047,3539023223639722769,1815759194923932849,12745592533568118590,6103845572122390801,13065677349874516289,1249556598382204084,5418186677098324533,16480097588816949474,3665740078546990272,4310422247011824826,14064162310072769294,3665706703316587563,16078699690244366142,16221153476734037554,5988438756665266513,2571365331222217011,5844771546842747731,1447785093400696593,4806487880242447071,16254031061738623199,1459974494702743026,3522150128936910110,2175840379536125710,301177344061807672,3536235772739712307,17452074445292449265,1766880829915015995,17592224193996255531,3312189577351095341,4818618677461787524,3858515202795467033,1518068564074112066,16072312786414425457,2067517206999153218,1964377639057691411,16077318793295110433,17371950708874681666,4806553850940089389,3311241093824200930,3310359835653909348,2176415309305416709,3613543994578051892,17533419634151402995,16226560575626527789,1374496454199271745,11830377414900392497,1526141800978182369,4819222218646233379,2679070092671717905,2532115016385110305,16293480370681231553,3544637806788915472,1243347617513287153,2387155471283458361,2401876493161803249,1446072269675827489,1447435448482020884,1382913009324723745,2383003656042779435,3626206395971527454,1765942750566282065,3738578326349813518,6137827816671158577,1288893138656637153,3823894880105672994,1392548180026151198,3545761049052787537,3546607870205571857,1490994202767389525,3986493893378381870,16075971462843355871,2572385195060959826,3103513466975103779,16097322963643339819,2500390344000191314,16100675719813936398,3314458972344155474,1013909231919833862,1382063237145432611,3320336081807945235,16073737255215313427,3834024761778967138,3836963387518489873,1521676917246451473,2387841391213817329,7124432067992070933,7124428624834293269,17370966579196326167,1662188967028729389,2030868694723156657,1765781698380770897,17373398259034092005,17388927376458622509,16273244865563702829,1248049248950693360,12989987909192800271,2184372122540070218,3976100621223817951,14208277777155715553,1015313312748581185,17388980962973986328,15948054482048415021,5129020623646195991,16235917430745854177,17519621730417566035,6281945617439245869,2676015692492778997,5971546491210358611,16538716130500527422,13516812535858605553,1304232855924641368,1862749896308626610,16074456566426951454,8515727319789083280,8587785119279968481,17403929819064249841,3310454818070435629,2387437385629622566,3310568974379573011,12745610193613689606,16075332892823064087,2464089274863981426,1023499576065207075,2464396115400909819,3543016938177565763,4259826785110946071,18190847822745699039,3181834705358018349,9835070135244290092,9421782299174466271,3206872456384137233,2534439315670266591,3618690714234799139,9381616511436205554,8277396454559841823,10968567437798507916,4782315045588053496,1347195594730320946,5414649654418018610,5436961522310428594,3222622390565423995,13913783945501552113,16075512521650875890,4696263940922701442,17835062958231856017,2531915985444743213,16133914713846128507,1043449122756476450,3186347263088727825,1018117055912772319,2513344471811415857,8867940889051443474,9430275146443186497,3540411924015156758,3536230679412220706,3797525497555661699,12330435633744141483,4914309213114172127,9430441060133704053,1301877916219609659,1382062137867243026,9430275049060962865,6346154676665063452,3122409810608329745,16489980556113904312,9430511428824219920,2456729093376844319,2168502263949133025,2536128097210741538,9351892324627284786,16076874699028678724,2434492433858659761,13898472502278952114,14191090026164661778,1290331810141113841,1458622651819922143,9430277181991457503,1258740571607798555,4485447648410357983,5842103444158227266,12919478450599965747,3623477899360678835,10444098439042641394,2180183088237466340,1662702735894389809,17642902067548970865,16107456083611576621,2874179623261698450,4915416438200807988,5108061851733920819,4842551932303397699,3311081870576534339,5922809878299522034,10583244250860301811,13237743063324837821,8867930374955672339,1234303927796495585,3103385953598542559,8875198683141956276,10583256007456815915,12696455784608894534,6320717014635261431,1262553085627028770,888776022586945733,1519212820621226741,17348082480862232773,5971546757940722221,4932250096526888064,17772012617609129460,3857665078361029165,5716640199466870149,3312494344555061130,5425467883102854954,8149184037554590431,16072356470904567569,16103663838748457378,8928436776437075600,14391994638086638715,5971546757940910352,3312311316157351857,11736235193515919833,17524108111449304572,1256811848770758957,12768513613660403639,17400637891128949527,3310907172532381997,1014191963439565962,2161062476263862596,16077362158841722174,11736173995369558241,12889163561246010878,9332042178628190704,9647134719597418449,4688830013788739601,16078733653565182257,5417258898730906290,2588309414150156769,17547011380274722851,3312489784259705389,2558545634391513195,2166814244355642145,8147876015623975188,1203269316741500529,12745592533465714200,4085573227520340242,3311608429589828629,7723098501813719707,8436000030942361615,3738514920269107477,5843157948571328065,12889170253480990196,5827593106621652867,3536294615350915356,8148061956879363571,3725518314355290801,3310484456752865759,17487806292513222947,17567185285435951661,3968077478729210669,1359994095704871474,12356561408940576277,13813349208280207669,1239353225448142775,1374461531492848147,3133136599285571858,3687868389645595528,12976122532960842107,3617167714238199943,2531991751025473458,1243346797878702933,8887049859074565411,1707200784243167611,451]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w26,w1,w5,w2,w0,w10,w3],[w26,w7,w1,w5,w2,w4,w0,w3],[w26,w7,w1,w5,w2,w0,w3],[w7,w1,w5,w2,w30,w0,w3],[w1,w5,w2,w30,w4,w0,w3,w90],[w1,w5,w2,w4,w0,w3,w90],[w157,w1,w5,w2,w4,w0,w3],[w9,w1,w5,w2,w30,w0,w3],[w1,w5,w2,w30,w4,w0,w3,w11],[w1,w5,w2,w0,w10,w3,w11],[w33,w1,w5,w2,w0,w10,w3],[w43,w1,w5,w2,w0,w3],[w7,w1,w5,w2,w68,w4,w0,w3],[w7,w1,w5,w63,w2,w4,w0,w3],[w7,w1,w5,w2,w4,w0,w3,w20],[w1,w5,w2,w4,w0,w3,w20],[w31,w1,w5,w2,w4,w0,w3],[w9,w7,w1,w5,w2,w0,w3],[w7,w1,w5,w2,w4,w0,w3,w11],[w33,w7,w1,w5,w2,w4,w0,w3],[w158,w7,w1,w5,w2,w0,w3],[w7,w166,w1,w5,w2,w0,w3],[w134,w7,w1,w5,w2,w0,w3],[w7,w1,w5,w2,w68,w0,w3],[w132,w7,w1,w5,w2,w0,w3],[w7,w1,w5,w63,w2,w0,w3],[w7,w1,w5,w2,w0,w3,w20],[w1,w5,w2,w0,w3,w20],[w31,w7,w1,w5,w2,w0,w3],[w31,w1,w5,w2,w0,w3],[w7,w1,w5,w2,w0,w3,w11],[w33,w7,w1,w5,w2,w0,w3],[w12,w1,w5,w2,w0,w3],[w156,w9,w1,w5,w2,w0,w3],[w226,w9,w1,w5,w2,w0,w3],[w157,w9,w1,w5,w2,w0,w3],[w1,w5,w2,w0,w24,w3],[w31,w9,w1,w5,w2,w0,w3],[w1,w277,w5,w2,w4,w0,w3,w11],[w61,w1,w5,w2,w4,w0,w3,w11],[w61,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w87,w4,w0,w3],[w1,w5,w2,w0,w3,w11,w117],[w31,w1,w5,w2,w0,w3,w11],[w33,w1,w5,w2,w4,w0,w11],[w33,w39,w5,w2,w4,w0,w3],[w39,w5,w2,w4,w0,w3],[w33,w1,w5,w111,w2,w4,w0,w3],[w1,w5,w111,w2,w4,w0,w3],[w33,w1,w204,w5,w2,w4,w0,w3],[w33,w1,w5,w2,w150,w0,w3],[w33,w1,w5,w2,w64,w0,w3],[w1,w5,w2,w64,w4,w0,w3],[w1,w5,w2,w64,w0,w3],[w1,w6,w2,w4,w0,w515,w3],[w74,w1,w6,w2,w4,w0,w35,w3],[w139,w1,w6,w2,w4,w0,w35,w3],[w228,w1,w6,w2,w4,w0,w35,w3],[w1,w5,w6,w2,w4,w0,w35,w3],[w54,w1,w2,w4,w0,w35,w3],[w1,w62,w6,w2,w4,w35,w3],[w66,w1,w6,w2,w4,w35,w3],[w1,w439,w6,w2,w4,w0,w35,w3],[w131,w1,w6,w2,w4,w0,w35,w3],[w13,w1,w6,w4,w0,w35,w3],[w1,w6,w2,w30,w4,w35,w3],[w7,w1,w6,w2,w4,w0,w35,w3],[w7,w1,w6,w2,w4,w35,w3],[w1,w6,w2,w293,w4,w0,w35,w3],[w9,w1,w6,w2,w4,w0,w35,w3],[w1,w6,w2,w4,w0,w35,w3,w11],[w160,w1,w6,w2,w4,w0,w35,w3],[w1,w6,w2,w4,w0,w35,w3,w186],[w1,w6,w2,w4,w0,w3,w186],[w327,w1,w6,w2,w4,w0,w3],[w328,w1,w6,w2,w4,w0,w35,w3],[w1,w6,w2,w4,w0,w3,w539],[w7,w108,w1,w6,w2,w4,w3],[w108,w1,w6,w2,w293,w4,w0,w3],[w9,w108,w1,w6,w2,w4,w0,w3],[w1,w5,w6,w2,w4,w0,w3,w48],[w54,w1,w2,w4,w0,w3,w48],[w1,w62,w6,w2,w4,w0,w3,w48],[w66,w1,w6,w2,w4,w0,w3,w48],[w131,w1,w6,w2,w4,w0,w48],[w13,w1,w6,w4,w0,w3,w48],[w1,w6,w2,w30,w4,w0,w3,w48],[w7,w1,w6,w2,w4,w0,w3,w48],[w9,w1,w6,w2,w4,w0,w48],[w1,w6,w2,w4,w0,w48,w11],[w1,w6,w2,w4,w510,w0,w3,w48],[w120,w1,w6,w2,w4,w0,w3,w48],[w120,w1,w6,w2,w4,w0,w3],[w7,w13,w1,w6,w37,w4,w0,w3],[w9,w13,w1,w6,w37,w4,w0,w3],[w13,w1,w6,w37,w4,w0,w3,w11],[w251,w1,w6,w2,w4,w0,w3],[w39,w6,w37,w2,w4,w0,w3],[w1,w6,w461,w2,w4,w0,w3],[w1,w6,w37,w2,w64,w0,w3],[w1,w280,w2,w4,w0,w3,w11],[w1,w6,w2,w4,w0,w3,w549],[w318,w1,w6,w2,w4,w0,w3],[w1,w6,w2,w4,w506,w0,w3],[w138,w62,w6,w2,w4,w0,w3],[w66,w138,w6,w2,w4,w0,w3],[w138,w6,w2,w4,w0,w3,w11],[w33,w138,w6,w2,w4,w0,w3],[w1,w143,w2,w4,w0,w3,w11],[w33,w1,w143,w2,w4,w0,w3],[w131,w1,w6,w2,w4,w0,w127,w3],[w1,w6,w2,w4,w0,w127,w3,w11],[w1,w6,w2,w4,w127,w3,w11],[w33,w1,w6,w2,w4,w127,w3],[w1,w6,w2,w4,w0,w127,w3,w316],[w1,w6,w2,w4,w0,w3,w316],[w326,w1,w6,w2,w4,w0,w3],[w1,w6,w2,w4,w0,w3,w548],[w1,w6,w2,w4,w295,w3,w11],[w1,w62,w6,w2,w4,w0,w3,w179],[w66,w1,w6,w2,w4,w0,w3,w179],[w1,w6,w2,w4,w0,w179,w11],[w1,w6,w2,w4,w499,w0,w3],[w343,w1,w6,w2,w4,w0,w3],[w99,w39,w6,w2,w4,w0,w3],[w99,w1,w6,w2,w64,w0,w3],[w7,w1,w6,w2,w4,w178,w3],[w1,w6,w2,w4,w0,w3,w550],[w1,w6,w2,w4,w0,w3,w544],[w7,w1,w6,w2,w212,w4,w3],[w203,w6,w2,w4,w0,w3],[w1,w6,w18,w4,w0,w3,w115],[w7,w1,w6,w2,w4,w0,w3,w115],[w9,w1,w6,w2,w4,w0,w115],[w1,w6,w2,w475,w4,w0,w3],[w40,w5,w6,w2,w4,w0,w3],[w59,w40,w6,w2,w4,w0,w3],[w40,w54,w2,w4,w0,w3],[w40,w6,w2,w4,w0,w10,w3],[w7,w40,w6,w2,w4,w0,w3],[w40,w6,w2,w4,w0,w3,w14],[w9,w40,w6,w2,w4,w0,w3],[w40,w6,w2,w4,w0,w3,w11],[w1,w6,w2,w4,w0,w3,w314],[w130,w1,w6,w2,w4,w0,w3],[w82,w1,w5,w6,w2,w0,w3],[w59,w82,w1,w6,w2,w0,w3],[w82,w54,w1,w2,w4,w0,w3],[w160,w82,w1,w6,w2,w4,w0,w3],[w1,w5,w6,w2,w4,w0,w3,w19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 694) (nx := stop_x_6) (decHints stop_P 3319 [16076921444597031441,5844596929018535602,9355367179057238561,16220908203349580049,1662183551642310577,13898702405863484915,3589284099920158513,17602465499624371609,16075531658242845741,17423951883033843906,13493679443433971229,3324564208668040988,2560382364315927263,1417558531170819890,1409931390410240567,16077317144031663297,1302995706706009026,2072464180327342450,3536189175147402003,4121843905034531601,3684561849860439587,16947779558864334321,15641373222041620971,1521009280833941783,1302137064580323598,14042031284304292785,1248307974004465439,1014732774689804731,3321775918034325013,18194278748731978137,8083397903889330552,1842362771549455071,1809905690498527967,2453952944645522143,17369875939561914563,2531272657955167277,2437255621392404971,16234369659750261025,16265609991285386743,1234315811568299504,3544932007989842194,3536224090385080625,1671885718180409825,11039329301980651747,2455441538604213555,8151013059938087219,3612786929569964323,3522408886175937057,2574689056317412283,3522432985304544035,2432932135770501667,3612981062209876766,4054048304666975294,2167137479435735775,9476493195026219491,6714291806009346076,724502849968611555,7795151410136211935,2369886069178585637,16083239573638364722,3331459980433684434,9712156510530697272,14060733031120077582,3682880228913130993,5919194396200198623,2019914980827934201,18140146062445556447,5561366732774313728,16074397735286592223,16131099952935771346,16140371042901372626,13496222179167973410,18243510466867872479,13524624945336100283,13518593439110707995,18338406700619457247,16069116019948646707,16110856767830464786,9430278980028404194,14041961658400825105,11221020712185179672,16414826775867797793,13490975908176998944,1382852706890094051,3544668387596358367,14784738196606497812,13491574006042715067,10240608394800107795,13337184755169439219,2168380824574156571,17437143845726621977,3148352668400954925,3312927349391171259,4314975365600829361,9845677167767446239,1031580884607467976,17532000922457232281,6607033014980795949,2186597545249414677,12641091751593844265,3312365500607284419,10440098398687387534,11237746612437065403,16082105746952155855,3310747019662717937,3312523830647044402,10583187742341128087,16985778700180663793,2009413785544155537,16347816933108618003,1015893853647794461,3612135090902085907,3310689082176254257,16254301624273408510,16290007010929479984,10583794686075204368,12911284743525555985,17910544093572667886,18015207127772798908,11183246674328375853,10583309788214648590,10551542195474279922,10583794686661550482,1374463283919249169,1293341444044593470,1382374123229704651,3311257190875207660,3311012419936068431,1672934718404878911,17613464830924999729,16073822256541851462,2387977405025091010,3543123311629381907,12798876858771968290,17371213754743726382,1805408461202079533,12762852657553191355,1237977461112774347,1421760554708560818,1805410960015306225,4474030321027642686,5842595131456561429,17500792520898174738,3310450402287095320,2175610123166213471,1402087689440924497,4103306155631280465,1377561729618612533,1661288277186953951,18234924352399152407,17500735324199943981,5900035621429128698,16292349939634200862,3312134971119190864,8011325195700854541,6034592539109207069,1004741619428155921,1521007081324146970,13046388389485547089,1941859691891994907,1519143887297461779,3536224090646058270,1374478672775581203,3833426610863858478,3760858843481182517,1742357667537088991,12806845436670451221,4265173433757799707,8116469525217559363,17726804751455434513,3493735524268560173,6949378680148667890,2532206126168015664,1734504023533847224,1311126076310826024,14628551420912669073,3545198433080619491,14644777496678904931,17294492034593279001,1149226049918755885,3993958812087822,16072790777348161580,3683384840247166786,3311043890231907121,2306476271525966724,7001200623685275651,14381806799476056432,8177563788405628695,4689110333067817695,144398870967762417,1448524166400653042,3319177118923948051,560576202436305276,149203591542018366,72954941021552990,3578746379470659635,2540332640549732657,2387773990324736459,1305500810791751153,652477704340330770,3823891647855582977,3320455705421615892,16866325911032765972,11592163877218168309,17294671253181796595,7278906614893658173,72393647026407702,1374460746048865247,15289141498757585214,16999701152192655585,18082504125584154,10448632685923468257,220131131767460719,10011748498224202544,16084307075023249921,10011787706762131203,17317148708522230751,16074804955404369709,17438271051854595,2450521290070622262,16249055560850239744,2167603740447694336,1864505721596281088,1153227031720353822,2395356523809085664,3823019384793784353,1216008324491641873,2386348237320623072,1432163236050764050,7926918174993551665,216786322540474881,225796670191370510,10453764250860060688,1234306366009716787,149199398830846227,12728017118411460865,1198254373351588611,1302157800137362945,1015598158262767921,12794794655529184793,11546650074465309468,1495503068809859457,1015843680878526540,81647595006595328,1842501112965366334,1157447168304353335,1448524166400675856,3319190309337890835,1302631287337598473,1216009480368659970,16956355581500784656,1157462560644930027,1238789034216522265,2337649750570962452,11385966384844243456,6129856579346964754,135475232419738385,11546652330155838992,16150154635423854081,16150154627993432368,1445966724069198354,1216008325779500548,2369243066162812384,2175274976384901153,1370114844293925377,12903152878860894464,17294105835399756547,220677488246829117,12699571704293294561,16149367166930575616,16069865000798314514,1009053706935800914,1014808409092980770,16144862885103870490,1288877231891882515,1878335523835150350,1239955775016743221,84215100284908373,1373936402807393808,6004196686213226033,6004190364021379347,3544862121116389651,17389208093410284257,5844550673052562733,207480048788574289,45338367306621726,3544334020082065203,1824766078984655009,1158855645370118449,63578426385120784,4463082692626428208,4474980297797075440,135457655282013664,1157602336865059086,1445990906105633968,1013875073758597136,1801687241384465152,216701811186282768,3331733680239612675,1239955757870350817,1306905913662311957,3522133840563876145,3544634933961220386,11608668152666325777,1391923124546433299,852216641]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w54,w1,w2,w4,w0,w3,w19],[w131,w1,w6,w2,w4,w0,w19],[w7,w1,w6,w2,w4,w0,w3,w19],[w1,w6,w2,w4,w0,w19,w14],[w9,w1,w6,w2,w4,w0,w19],[w1,w6,w2,w216,w4,w0,w3],[w1,w6,w2,w4,w0,w19,w11],[w140,w1,w6,w2,w4,w0,w19],[w320,w1,w6,w2,w4,w0,w19],[w1,w5,w6,w2,w4,w0,w19],[w59,w1,w6,w2,w4,w0,w19],[w54,w1,w2,w4,w0,w19],[w1,w440,w6,w2,w4,w0,w19],[w321,w1,w6,w2,w4,w0,w19],[w1,w6,w2,w4,w0,w10,w19],[w7,w1,w6,w2,w4,w0,w19],[w1,w6,w2,w216,w4,w0,w19],[w1,w6,w2,w4,w0,w19,w185],[w130,w1,w6,w2,w4,w0,w19],[w192,w1,w6,w2,w4,w0,w19],[w107,w1,w6,w4,w0,w3],[w1,w6,w18,w104,w4,w0,w3],[w1,w6,w18,w4,w0,w21,w3,w14],[w9,w1,w6,w18,w4,w0,w21,w3],[w81,w1,w6,w18,w4,w0,w3],[w1,w6,w18,w149,w4,w0,w3],[w34,w6,w18,w2,w4,w0,w3],[w1,w41,w18,w2,w4,w0,w3],[w162,w1,w6,w2,w4,w0,w3],[w7,w1,w6,w2,w173,w4,w0,w3],[w1,w6,w2,w173,w4,w0,w3],[w110,w6,w18,w2,w4,w0,w3],[w1,w52,w18,w2,w4,w0,w3],[w250,w1,w6,w2,w4,w0,w3],[w12,w1,w6,w18,w2,w4,w0,w3],[w12,w1,w6,w18,w2,w4,w3],[w1,w6,w18,w2,w4,w0,w24,w3],[w1,w41,w2,w4,w0,w21,w3],[w1,w6,w2,w104,w0,w10,w3],[w43,w1,w6,w2,w4,w0,w21,w3],[w7,w1,w6,w63,w4,w0,w21,w3],[w1,w6,w2,w4,w0,w21,w3,w20],[w31,w1,w6,w2,w4,w0,w21,w3],[w7,w1,w6,w2,w104,w0,w3],[w7,w1,w6,w2,w4,w21,w3,w11],[w81,w7,w1,w6,w2,w4,w0,w3],[w1,w6,w2,w104,w4,w0,w3,w315],[w1,w6,w2,w4,w0,w3,w315],[w324,w1,w6,w2,w4,w0,w3],[w1,w6,w2,w104,w4,w0,w3,w11],[w1,w52,w2,w4,w0,w21,w3],[w12,w1,w6,w2,w4,w0,w21,w3],[w81,w1,w6,w2,w4,w0,w14],[w1,w6,w2,w4,w0,w529,w3],[w1,w6,w2,w4,w0,w24,w21,w3],[w1,w6,w171,w4,w0,w21,w3,w11],[w1,w6,w2,w87,w4,w0,w21,w3],[w81,w1,w6,w2,w4,w0,w11],[w102,w6,w2,w4,w0,w3],[w393,w1,w6,w2,w4,w0,w3],[w1,w6,w2,w4,w0,w3,w547],[w1,w6,w2,w496,w4,w0,w3],[w22,w13,w1,w6,w4,w0,w3,w14],[w9,w22,w13,w1,w6,w4,w0,w3],[w22,w34,w6,w2,w4,w0,w3],[w22,w1,w41,w2,w4,w0,w3],[w22,w110,w6,w2,w4,w0,w3],[w22,w1,w52,w2,w4,w0,w3],[w22,w12,w1,w6,w2,w4,w0,w3],[w22,w12,w1,w6,w2,w4,w3],[w22,w1,w6,w2,w4,w0,w24,w3],[w1,w6,w95,w2,w4,w0,w3,w183],[w1,w6,w2,w4,w0,w3,w183],[w229,w1,w6,w2,w4,w0,w3],[w1,w6,w95,w2,w4,w0,w3,w11],[w7,w1,w6,w2,w4,w0,w3,w180],[w13,w23,w6,w4,w0,w3],[w26,w13,w1,w6,w4,w0,w10,w3],[w26,w7,w13,w1,w6,w4,w0,w3],[w13,w1,w41,w2,w4,w0,w3],[w43,w13,w1,w6,w2,w4,w0,w3],[w7,w162,w1,w6,w2,w4,w0,w3],[w134,w7,w13,w1,w6,w4,w0,w3],[w13,w1,w6,w2,w4,w0,w3,w20],[w31,w13,w1,w6,w2,w4,w0,w3],[w7,w13,w1,w6,w2,w4,w3,w11],[w1,w6,w2,w286,w4,w0,w3],[w13,w1,w52,w2,w4,w0,w3],[w12,w13,w1,w6,w2,w4,w0,w3],[w156,w9,w13,w1,w6,w4,w0,w3],[w13,w1,w6,w2,w4,w0,w24,w3],[w187,w13,w1,w6,w4,w0,w3,w11],[w13,w1,w6,w2,w87,w4,w0,w3],[w1,w41,w2,w4,w0,w3,w49],[w1,w6,w2,w149,w0,w10,w3],[w1,w6,w2,w4,w0,w533,w3],[w7,w1,w6,w63,w4,w0,w3,w49],[w335,w1,w6,w2,w4,w0,w3],[w7,w1,w6,w2,w4,w0,w177,w3],[w1,w6,w2,w4,w0,w177,w3],[w7,w1,w6,w2,w149,w0,w3],[w7,w1,w6,w2,w4,w153,w3],[w7,w91,w1,w6,w2,w4,w3],[w1,w6,w2,w4,w0,w535,w3],[w1,w6,w171,w4,w0,w49,w11],[w236,w1,w6,w2,w4,w0,w3],[w23,w6,w2,w4,w502,w0,w3],[w392,w23,w6,w2,w4,w0,w3],[w23,w6,w2,w4,w0,w307,w3],[w263,w23,w6,w2,w4,w0,w3],[w23,w5,w6,w2,w4,w0,w3],[w59,w23,w6,w2,w4,w0,w3],[w54,w23,w2,w4,w0,w3],[w23,w62,w6,w2,w4,w0,w3],[w66,w23,w6,w2,w4,w0,w3],[w23,w6,w2,w30,w4,w0,w3],[w23,w6,w2,w4,w0,w10,w3],[w7,w23,w6,w2,w4,w0,w3],[w38,w23,w6,w2,w4,w0,w3],[w54,w1,w2,w215,w4,w0,w3],[w1,w6,w2,w4,w0,w534,w3],[w1,w5,w6,w2,w4,w0,w70,w3],[w59,w1,w6,w2,w4,w0,w70,w3],[w54,w1,w2,w4,w0,w70,w3],[w1,w6,w2,w4,w0,w70,w10,w3],[w7,w1,w6,w2,w4,w0,w70,w3],[w1,w6,w2,w493,w4,w0,w3],[w237,w1,w6,w2,w4,w0,w3],[w26,w1,w41,w2,w4,w0,w3],[w7,w238,w1,w6,w2,w4,w0,w3],[w26,w7,w1,w6,w68,w4,w0,w3],[w26,w7,w1,w6,w2,w4,w0,w20],[w26,w1,w6,w2,w4,w0,w20],[w26,w1,w125,w2,w4,w0,w3],[w1,w6,w2,w30,w4,w0,w3,w20],[w7,w1,w6,w2,w4,w0,w3,w90],[w7,w1,w6,w2,w30,w0,w3,w20],[w1,w5,w6,w2,w4,w0,w3,w90],[w54,w1,w2,w4,w0,w3,w90],[w9,w1,w6,w2,w4,w0,w90],[w167,w6,w2,w4,w0,w3],[w76,w1,w6,w2,w0,w3],[w34,w62,w6,w2,w4,w0,w3],[w66,w34,w6,w2,w4,w0,w3],[w34,w6,w2,w4,w0,w3,w11],[w33,w34,w6,w2,w4,w0,w3],[w1,w41,w2,w488,w4,w0,w3],[w373,w1,w41,w2,w4,w0,w3],[w1,w41,w2,w4,w0,w3,w542],[w1,w41,w2,w4,w0,w3,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 694) (nx := stop_x_6) (decHints stop_P 2994 [1391917197794809109,1014736279383695649,5914139903202560,1414440431677080033,243439580473384865,14627974168816065043,2395336293865631217,279505755698435345,293823673739968769,1923408263515275521,16212981833623724288,233651043598905345,1157707682500645633,16149366264930767107,1009335447996944661,6963374394665074945,4472004750060941594,6440955613253602821,5836947147139257311,1215993752688123985,3960325003345950,10465786206008706385,16506162462145714257,5265651381615792,1247801928060305633,1238017886280552933,16235780006206330133,1248307786117370194,1923318576351039573,2187262940658601137,207447148382393617,726169225105641493,4463437883765626158,16146777271331787185,4468104222388322576,18186343780230175233,1431863279010305581,74931777307753980,11601571776224891307,1431896312468409872,14627974224650639895,17383315853761981937,4472092092513195281,4701178779839500304,16212988007414759649,16076919452437044992,12760194291340287842,2287844072603401722,15077473078344544528,16431152291798450657,1314481673049742849,1670259617782965215,17470271138567396868,4773235141222085181,2467395845562107841,76565682507940096,1014503990380990782,11543290998490733024,75999412214890512,112872158189919745,1279090400309678398,17357249965395782421,207535987564327229,135598375638871562,2161975516967555088,82598470515277825,7434863289886246206,15861115770334396501,11615366248989292000,16259931586596379153,16258242529736080880,1860300023545405730,17357290151687033771,3620314526527856957,77708053029991137,1013311024528429072,14114693746369698256,16106893161323765776,17298620924347519763,14632649962174833213,4701183935297483211,18046732879752246241,2531869155307516477,1031695236867523396,14447596537587307283,16109377202305106050,9384921643387785074,4640046849061027,16154658326552379414,3312978081190457394,18019186895926975544,3535343511049291821,72340237515887633,3576721083825614593,11736663615968641329,3765627459118070801,1043448783454385019,2306230523024773907,2584944424827323103,1153732541500558873,733548540652728592,14033269460859555344,1153204772666618930,7458769128536432656,220694739470581856,76011591916650512,16361596198081007982,264026900678090769,1766219405430096186,1160258752724613937,4532247145471744,17368714301429321777,9079788041922462269,725888999658385683,293878683674927406,16145740099425132894,3310322065191419417,17448034599520428008,75999347535378477,1302068130922696193,1303068717861771283,2424873547654576915,17789635578348351793,1194262111035970109,1156901596006715424,63359554880738063,13343585360229359361,74893318818304835,1374461867035052801,2166249073417654555,1013874008809017360,1801687241384465152,3310675523988959504,1414425161508286953,723514359695990689,11560353904273787402,12727980941399465998,4463100904261485027,18017215363786465266,17411724347112354365,4463352270429623101,6396011022409136675,17679180852129511507,4465408441032394896,262017542304927763,4463148791901466625,10473734400795078786,2539456944293974032,18048788967186489094,12250638747005040141,11109800578801156931,76748183673310220,12912422294693872144,1662163697222236092,12737384506264877937,7024344186727004951,10593556669921419024,16070754618996043258,625719574177753891,3535907561838678785,1249905130664615697,1648335059586911768,2381845724809912334,216702188389405152,3593964028181556720,3968005595729158174,2162024713753136643,1260410050233610975,16155274985072692739,17488285842288140304,17356897015976782637,16104891921532474173,3535854059249333170,1360107841302430737,16146495448395538478,3311050698138852915,1014169816174441371,1158464353548361491,3535341170190260752,1369155585350566174,3534826767360930783,4179527904618839089,1025601553955872816,13899149943181801411,1024463432570707623,4254228197520126257,16154429485864058928,11546006169326968593,4268210877841278922,220139695683707616,3475147095394358026,1381223493864251155,1239531389308842259,1374569593673331383,4759724324389221139,3547448033118642433,12930875850287604497,1385766266107804467,12759607262506455867,2167273419482869267,229942043188531987,1216024757018832947,220678456982168432,8147921241361486602,3675785821219389923,1009736517061640240,13914455021251991297,3310641872102481687,1418948565733151179,11601560789231464763,222333543652393217,3737727317183959818,14068597482866570015,218354217746906621,3314723951607002032,80502809723735553,1005676148980658451,74893569853428074,1879149008221573377,77406721881997569,9949645611116748816,3134923267051569987,13943567909235426184,1526178296294020246,1739583464637663825,2526906629871878150,2566421504902513631,3722154792330658563,16365521927039615328,3801846447487548929,3737760169675337731,5846866338193189662,17501290783710505745,16115079991978581037,16100725175639807682,16227018379788949442,16274602778233683441,3737721715252206768,1172025524206239762,3965801506804501,74619193584201217,3547361920096112898,3751838330163116304,2383269866742420786,86428301494671841,16074191568030990608,14041995420226165698,2152809764432982300,4890792510161805342,136523051853692405,216504847563764398,225796670191436046,3823896052062289936,3535907559835710211,1157458158572012817,217591358307819546,1009106075418427694,1023514351257137713,1306351830716404497,4890713585724153649,1014173982428894488,1234304165272818451,12760018349847023123,13623724301440097982,968798328801]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w33,w1,w41,w2,w4,w0,w3],[w1,w62,w6,w47,w4,w0,w3],[w66,w1,w6,w47,w4,w0,w3],[w131,w1,w6,w47,w4,w0,w3],[w1,w6,w47,w4,w0,w3,w11],[w33,w1,w6,w47,w4,w0,w3],[w72,w1,w6,w4,w0,w3,w11],[w1,w6,w2,w87,w0,w10,w3],[w43,w1,w6,w2,w4,w0,w11],[w39,w6,w2,w4,w0,w10,w3],[w43,w1,w5,w6,w2,w0,w3],[w43,w1,w62,w6,w2,w4,w0,w3],[w43,w66,w1,w6,w2,w4,w0,w3],[w158,w1,w6,w63,w2,w4,w0,w3],[w166,w1,w6,w63,w2,w4,w0,w3],[w7,w1,w6,w2,w4,w0,w3,w223],[w134,w1,w6,w68,w4,w0,w3],[w1,w6,w2,w68,w4,w0,w3,w20],[w31,w1,w6,w2,w68,w4,w0,w3],[w230,w7,w1,w6,w2,w4,w0,w3],[w7,w1,w6,w2,w4,w0,w3,w114],[w7,w1,w6,w2,w4,w0,w114],[w132,w1,w6,w63,w4,w0,w3],[w132,w1,w6,w2,w4,w0,w3,w20],[w7,w242,w6,w2,w4,w0,w3],[w7,w1,w6,w2,w4,w0,w3,w184],[w31,w1,w6,w2,w4,w0,w20],[w7,w75,w6,w2,w4,w0,w3,w20],[w7,w75,w6,w2,w4,w0,w3],[w7,w38,w1,w6,w2,w0,w3,w20],[w7,w1,w6,w2,w4,w0,w20,w11],[w75,w6,w2,w4,w0,w3,w20],[w75,w6,w2,w4,w0,w3],[w9,w1,w6,w2,w4,w0,w20],[w1,w6,w2,w4,w0,w20,w11],[w7,w1,w6,w2,w87,w0,w3],[w31,w7,w38,w1,w6,w2,w0,w3],[w31,w1,w6,w2,w87,w0,w3],[w31,w1,w5,w6,w2,w0,w3],[w31,w59,w1,w6,w2,w0,w3],[w31,w54,w1,w2,w4,w0,w3],[w7,w76,w1,w6,w2,w0,w3],[w7,w1,w125,w2,w0,w3],[w7,w1,w6,w2,w87,w0,w3,w11],[w7,w193,w1,w6,w2,w0,w3,w11],[w7,w39,w6,w2,w4,w0,w3],[w1,w125,w2,w4,w0,w3,w11],[w110,w62,w6,w2,w4,w0,w3],[w66,w110,w6,w2,w4,w0,w3],[w1,w52,w2,w489,w4,w0,w3],[w372,w1,w52,w2,w4,w0,w3],[w1,w52,w2,w4,w0,w526,w3],[w375,w1,w52,w2,w4,w0,w3],[w234,w12,w1,w6,w2,w4,w0,w3],[w12,w1,w281,w6,w2,w4,w0,w3],[w190,w12,w1,w6,w2,w4,w0,w3],[w12,w1,w6,w2,w146,w4,w0,w3],[w133,w12,w1,w6,w2,w4,w0,w3],[w12,w1,w6,w209,w2,w4,w0,w3],[w12,w1,w94,w6,w2,w4,w0,w3],[w12,w50,w1,w6,w2,w4,w0,w3],[w12,w1,w5,w6,w2,w0,w3],[w12,w1,w62,w6,w2,w4,w0,w3],[w66,w12,w1,w6,w2,w4,w0,w3],[w9,w274,w6,w2,w4,w0,w3],[w9,w1,w6,w2,w4,w0,w303,w3],[w9,w1,w6,w2,w4,w299,w0,w3],[w9,w1,w6,w2,w4,w0,w302,w3],[w9,w1,w6,w2,w4,w301,w0,w3],[w9,w167,w6,w2,w4,w0,w3],[w1,w94,w6,w2,w4,w0,w24,w3],[w50,w1,w6,w2,w4,w0,w24,w3],[w1,w5,w6,w2,w0,w24,w3],[w1,w62,w6,w2,w4,w0,w24,w3],[w66,w1,w6,w2,w4,w0,w24,w3],[w1,w6,w171,w4,w0,w3,w317],[w428,w6,w2,w4,w0,w3,w11],[w1,w169,w2,w4,w0,w3,w11],[w187,w196,w1,w6,w4,w0,w3],[w1,w6,w2,w87,w0,w3,w117],[w429,w6,w2,w4,w0,w3,w11],[w1,w442,w2,w4,w0,w3,w11],[w1,w6,w470,w4,w0,w3,w11],[w363,w1,w6,w4,w0,w3,w11],[w31,w193,w1,w6,w2,w0,w3],[w1,w205,w2,w4,w0,w3,w11],[w39,w6,w2,w4,w0,w11],[w39,w6,w2,w4,w150,w0,w3],[w39,w6,w2,w64,w4,w0,w3],[w39,w5,w6,w2,w4,w0,w3],[w59,w39,w6,w2,w4,w0,w3],[w54,w39,w2,w4,w0,w3],[w33,w1,w279,w2,w4,w0,w3],[w1,w5,w6,w2,w64,w0,w3],[w59,w1,w6,w2,w64,w0,w3],[w54,w1,w2,w64,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 694) (nx := stop_x_6) (decHints stop_P 1700 [1783887513393373713,16146845115910286867,1216056566097817732,48143975815097232,10441615162643845128,6943452445718545,4472096484734636523,1157683600798977560,112872599020706481,578724938250060334,76562353323311361,3319224497004740878,207584569804722400,1153221536558166288,2216579281171951617,16074805065736526142,1518175135347056578,1288052448757149957,4149012938861175040,16076932240829912034,10455612280459280272,5906767749641210315,3315546531789070129,17798508515602330369,955852740834114861,17338859543626379312,655570357362576685,11627500383510659841,4184179434181337393,2175766923242911505,1369376741989036768,1009713219800073121,219906585558986241,3994392134021390,14528044441235345,4184179473609920995,16073365775654772510,10377345971390529120,17379690104664174897,4454868215785442605,16402412282452353374,17599487973679508977,6043572580947874783,17317430266762116594,133722449199234349,12759563133244010955,2175552741493681683,1417009505338856353,12903126490582065569,1886473955098966835,6043578010145332762,279666147764316691,15842324364774019857,16076919594141605658,1157493342694609634,1373880465132355865,16110593984271748657,4841705058113500499,16409772559585980723,14644776985894793489,13488528897181061395,1374043056237523249,16109413113569468603,4468137325083095379,10602949011636617699,2369366216364027872,135985413683540193,16347841249368277310,5842102071578395444,2522033455993066976,4265772175175312163,12746162424692732211,1238835216708144691,3617431615633046323,12903110024982769970,1306350730704762810,4464440637119520561,1707341316448186773,2534211435977826609,12807308369898615499,14662339109463247644,3968079401806812127,14641619632066966306,1977387221035823393,3804613814296729035,13904087546034279391,4463487441483218418,2441582087155683334,16079607623013621521,2478069481444604386,7196490169354249183,96332547352695188,7367322452885556171,5495744304922774731,17717789520513195844,5500652131916412477,16090400761531753439,13599949190709168739,4693760429484981179,1374463284046192436,13703874434428955470,2081471171389399265,1801736593981047184,3310427308651589104,1013311226948616702,16217231297117953712,14630224982129459524,17679322266567730143,7196679319982822973,16096955499856919516,2995795254181467291,17596707974531644594,16177229893623608893,16861773877431103506,726118660384494336,1157458201521709328,1257594199624056858,3737732677857952019,2166921772838297107,32614821489479192,1014000269888954384,16099837263920304864,3534939648814871411,16260212623452213777,1301876325160640928,16253739097624613169,12326670070802464432,63491168350096145,76000310683242942,3666371238104731649,1301876325160874975,6043635074624207118,16253850861519908374,6858407226525147536,16275451675309790481,1265280534865539073,1720464466349645587,1382907992497790465,1153451048323117791,1153169161819533313,1374531857370271795,3978174989295899441,63331969369375061,16226771896985587733,6004271582419215184,5994593552696677651,16235849259328689461,2383900987487236401,1270260378149794066,16363053082396159507,3823010738990161425,5842104758704345905,16212991762851150626,3583479029997576496,16227279940123435283,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4)))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4)))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 696 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w402,w1,w6,w2,w4,w0,w3],[w1,w6,w2,w4,w0,w306,w3],[w264,w1,w6,w2,w4,w0,w3],[w36,w1,w5,w2,w4,w0,w3],[w13,w36,w1,w6,w4,w0,w3],[w7,w36,w1,w6,w2,w4,w0,w3],[w1,w6,w2,w148,w4,w0,w3],[w1,w6,w2,w4,w0,w128,w3],[w1,w6,w2,w103,w4,w0,w3],[w32,w57,w6,w2,w4,w0,w3],[w56,w32,w6,w2,w4,w0,w3],[w32,w1,w5,w2,w4,w0,w3],[w32,w1,w6,w18,w4,w0,w3],[w7,w32,w1,w6,w2,w4,w0,w3],[w414,w1,w6,w2,w4,w0,w3],[w158,w1,w6,w2,w4,w0,w3],[w57,w55,w6,w2,w4,w0,w3],[w57,w1,w6,w18,w2,w4,w0,w3],[w22,w57,w1,w6,w2,w4,w0,w3],[w1,w144,w2,w4,w0,w3],[w1,w6,w2,w4,w0,w105,w3],[w1,w6,w2,w4,w500,w0,w3],[w92,w1,w6,w18,w2,w4,w0,w3],[w22,w92,w1,w6,w2,w4,w0,w3],[w56,w55,w6,w2,w4,w0,w3],[w85,w55,w1,w6,w2,w4,w0,w3],[w85,w1,w6,w2,w4,w0,w3],[w55,w1,w5,w2,w4,w0,w3],[w55,w1,w6,w37,w2,w4,w0,w3],[w7,w55,w1,w6,w2,w4,w0,w3],[w1,w6,w2,w494,w4,w0,w3],[w56,w1,w5,w2,w4,w0,w3],[w56,w1,w6,w37,w2,w4,w0,w3],[w56,w7,w1,w6,w2,w4,w0,w3],[w93,w1,w5,w2,w4,w0,w3],[w51,w1,w5,w2,w4,w0,w3],[w1,w67,w5,w2,w4,w0,w3],[w1,w5,w2,w29,w4,w0,w3],[w60,w1,w5,w2,w4,w0,w3],[w27,w1,w5,w2,w4,w0,w3],[w1,w46,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w8,w3],[w44,w1,w5,w2,w4,w0,w3],[w15,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w3,w28],[w118,w1,w5,w2,w4,w0,w3],[w1,w5,w37,w2,w4,w0,w3],[w53,w1,w5,w2,w4,w0,w3],[w1,w5,w18,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w21,w3],[w22,w1,w5,w2,w4,w0,w3],[w13,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w3,w49],[w26,w1,w5,w2,w4,w0,w3],[w1,w5,w2,w30,w4,w0,w3],[w1,w5,w2,w0,w10,w3],[w7,w1,w5,w2,w4,w0,w3],[w7,w1,w5,w2,w0,w3],[w1,w5,w2,w0,w3,w14],[w9,w1,w5,w2,w4,w0,w3],[w9,w1,w5,w2,w0,w3],[w1,w5,w2,w4,w0,w3,w11],[w33,w1,w5,w2,w4,w0,w3],[w194,w1,w6,w2,w4,w0,w3],[w1,w6,w2,w4,w0,w35,w3],[w108,w1,w6,w2,w4,w0,w3],[w1,w6,w2,w4,w0,w3,w48],[w13,w1,w6,w37,w4,w0,w3],[w1,w6,w37,w2,w30,w4,w0,w3],[w7,w1,w6,w37,w2,w4,w0,w3],[w9,w1,w6,w37,w2,w4,w0,w3],[w1,w6,w37,w2,w4,w0,w3,w11],[w33,w1,w6,w37,w2,w4,w0,w3],[w1,w280,w2,w4,w0,w3],[w1,w6,w2,w4,w504,w0,w3],[w336,w1,w6,w2,w4,w0,w3],[w325,w1,w6,w2,w4,w0,w3],[w1,w6,w2,w4,w220,w0,w3,w11],[w138,w6,w2,w4,w0,w3],[w1,w143,w2,w4,w0,w3],[w1,w6,w2,w4,w0,w127,w3],[w1,w6,w2,w4,w295,w0,w3],[w1,w6,w2,w4,w0,w3,w179],[w99,w1,w6,w2,w4,w0,w3,w11],[w33,w99,w1,w6,w2,w4,w0,w3],[w201,w1,w6,w2,w4,w0,w3],[w1,w6,w2,w4,w0,w178,w3],[w1,w6,w2,w212,w4,w0,w3],[w1,w6,w2,w4,w0,w3,w115],[w53,w1,w6,w18,w4,w0,w3],[w7,w53,w1,w6,w2,w4,w0,w3],[w9,w53,w1,w6,w2,w4,w0,w3],[w53,w1,w6,w2,w4,w0,w3,w11],[w40,w1,w6,w2,w4,w0,w3],[w40,w6,w2,w4,w0,w3],[w82,w1,w6,w2,w4,w0,w3],[w1,w6,w2,w4,w0,w3,w19],[w1,w6,w2,w4,w0,w19],[w1,w6,w18,w4,w0,w21,w3],[w1,w6,w18,w4,w0,w3,w49],[w1,w6,w18,w2,w4,w0,w10,w3],[w7,w1,w6,w18,w2,w4,w0,w3],[w1,w6,w18,w2,w4,w0,w3,w14],[w9,w1,w6,w18,w2,w4,w0,w3],[w1,w6,w18,w2,w4,w0,w3,w11],[w271,w1,w6,w2,w4,w0,w3],[w1,w6,w2,w4,w0,w21,w10,w3],[w7,w1,w6,w2,w4,w0,w21,w3],[w1,w6,w2,w104,w4,w0,w3],[w1,w6,w2,w4,w0,w21,w3,w14],[w9,w1,w6,w2,w4,w0,w21,w3],[w1,w6,w2,w4,w0,w21,w3,w11],[w81,w1,w6,w2,w4,w0,w3],[w270,w1,w6,w2,w4,w0,w3],[w1,w6,w2,w291,w4,w0,w3],[w1,w6,w2,w4,w0,w3,w313],[w22,w13,w1,w6,w4,w0,w3],[w22,w1,w6,w2,w4,w0,w10,w3],[w22,w7,w1,w6,w2,w4,w0,w3],[w22,w1,w6,w2,w4,w0,w3,w14],[w9,w22,w1,w6,w2,w4,w0,w3],[w22,w1,w6,w2,w4,w0,w3,w11],[w267,w1,w6,w2,w4,w0,w3],[w1,w6,w95,w2,w4,w0,w3],[w1,w6,w2,w4,w0,w3,w180],[w26,w13,w1,w6,w4,w0,w3],[w13,w1,w6,w2,w4,w0,w10,w3],[w7,w13,w1,w6,w2,w4,w0,w3],[w13,w1,w6,w2,w4,w0,w3,w14],[w9,w13,w1,w6,w2,w4,w0,w3],[w13,w1,w6,w2,w4,w0,w3,w11],[w1,w6,w2,w4,w0,w10,w3,w49],[w7,w1,w6,w2,w4,w0,w3,w49],[w1,w6,w2,w149,w4,w0,w3],[w1,w6,w2,w4,w0,w49,w11],[w1,w6,w2,w4,w153,w0,w3],[w91,w1,w6,w2,w4,w0,w3],[w23,w6,w2,w4,w0,w3],[w1,w6,w2,w215,w4,w0,w3],[w1,w6,w2,w4,w0,w70,w3],[w1,w6,w2,w4,w298,w0,w3],[w26,w1,w6,w2,w30,w4,w0,w3],[w26,w1,w6,w2,w4,w0,w10,w3],[w26,w7,w1,w6,w2,w4,w0,w3],[w26,w38,w1,w6,w2,w4,w0,w3],[w191,w1,w6,w2,w4,w0,w3],[w7,w1,w6,w2,w30,w4,w0,w3],[w7,w1,w6,w2,w30,w0,w3],[w1,w6,w2,w30,w4,w0,w3,w90],[w1,w6,w2,w4,w0,w3,w90]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 696) (nx := stop_x_7) (decHints stop_P 9349 [7413517683616777698,16288127908328467970,15717004019277554277,2188800416846883032,2336116979122701794,17581967072181749424,11830410532102037429,2370624198657073077,16149913704939282534,635008538134501920,2368905536488868638,2514739570734719008,792886932926374112,16149452928683215056,16509635367884103275,14990949949101882977,1513123398321049096,12877701057970121580,10863561889773581311,16304687201490749435,12844876831380162251,16319558146352431610,14153952661497624257,2193942283503657542,16144954826967483910,6946242662179931745,2183981171443916846,17428964238522466784,12817919862443999501,1017925880190252106,4476666205296646923,140229523113284064,2171314518823591970,306313107128123499,7714114340003914212,9725453035186335851,3607138044831879667,721155408274366991,513131107370533374,4890979572189885534,6926543571321618496,17303358298273095712,17501171905459789905,288424854182682737,5832197115744487022,16478939318463782880,16150154684292677633,14186550963781689376,3395151927982465791,2369170483876710923,12707889473893631582,12731688288533810693,12836871794373843744,18087549408925916704,1009456135991593731,12685239243651418971,2718732007290314240,63716701783334914,2504831652958298146,3017449141798297733,16439301786314083104,17358155139145570032,10440593963675083793,2504842391486346482,2247932027911544359,16453043749035391036,137121392938130981,16211936156195882078,2661663526759948353,136327297254803680,16190387655903667230,2525962071764037684,433240580721664603,3481317744609112290,805878299251049442,17452064549399400667,4674771726983242450,11592298564274901216,4477105808041095392,424004677107864032,6576860804596216350,2170777193180191515,6782615539540495195,12817907743209022043,6510522053515653125,423907569927324130,16007394936798194186,409833821090079323,795730731355480155,5782100409530233008,12685265768856554245,6558842702480663040,169735673053316420,2352491282758501810,12682786490935869472,6471760990539812357,12685074041484222688,2451747146698444976,5779719214641054240,6560056566893129952,11941957958829884848,1094638983318974944,17705252880352681475,2008620765563510797,13506046975252758751,11953217128349018869,4477985658110880375,1005518501095343440,17302308442446568206,7196997407993692358,16287841999147556608,12734681871457910847,16293461532162630125,2171268549904174595,419081073098493920,6558842910014442254,6566296013885203547,16168023121578867440,11941957546542040496,2163328720184549408,16155010961282977877,4470333562428370849,2450556768391012874,49786033354592304,12347478495930112778,16153864239399701167,17514232893631342001,6588209558867533872,1017851783959150626,6134576646365164256,2317066969970422240,12851881500288791051,11579566279151136293,16285629801618866362,135771055095155203,12929306913011528274,1004830908143129681,4448906321669924510,17460459075293723355,3864181951168180950,6782456913102642725,16082834920458292656,6089628774774562016,15776828635260005252,2832518868506202338,17794710855624884478,2172766047054025298,3327648981137709189,3593925554622264615,11546703742294167471,2172200884256267168,16144877700101824544,16149436445942287904,360851692617141794,3325223170220367365,16287516551378052384,5783994241538777613,16311476983945224704,16167093660054347265,5702085091939721392,1970411907761419046,6285021955719713459,3399690499050133303,12906796729974603308,8310029671272120115,16293589540865696371,12828318075214533873,16166615471890629637,2331463502249648195,2715919065508698926,12252920205161943891,5787699337626706443,2319408921656042208,12745800481089725230,2675998134224240048,12906790629975140687,16078328042900111793,1953211484403874048,1954035465655366079,8278307655881389026,12894634434671358434,3979580198951695137,2442986929498299943,1955097868719836958,2500540354544742882,14433811129566688094,12830318894337953274,5184538313138241057,2247924173699019579,2825787211561253885,2442986709248134942,1959601468346842910,5184542241503638307,14099709142099510323,2180500546335845434,7778193417643864499,1965569566096431987,1959544186695954660,4806101850260189619,3671351462830011435,9165655591899576255,1966684676952915770,14407829812730870779,4322114217606964260,13041083096210553851,2006337905356389953,17866312903782035896,4342605780002534884,12389653370668065828,15583775352762429668,17572721166659823859,15635364232096354267,4734484490355871310,4764228844262862638,10307879610076754148,12890179826802433605,4734097926076496703,16436785910343906078,10528837719724137714,2590436141294971123,12835789678807677003,12746369983717255970,3115412470249701601,3111126299015503630,17505974498053649079,4912067213608189949,18434129595810886735,15131393258766204406,17415952038872854975,2241404728214500125,17594231085229847224,3593664369250755357,17568316723122320055,14930260915844522781,9363291622558371605,10312056726952759733,6004245116831347293,5886683358409151315,3106106355077090843,7706140121646184143,16263916622540643189,1953170607455287152,3581236028995482015,17693157132142459576,1005240871716647949,5953570385134342132,955310350286003019,16929270352875412511,18000786684124495629,9580175795729450013,995560301615772173,1048269016973279003,4603226039640857371,13771756370396176887,12461846765836104145,3140449286815020447,5499422588981105119,15921602499450851807,15159644029468041695,8788995428213726705,14535475409725554639,13009853423978857416,13123228698219846953,15119532990588314041,2159932619270250353,6193332546251988247,12804916931546165683,10095693101532126002,8192526246470594995,12410446006258942691,13957529570433055427,3581236057081781049,8205465792636234701,8501902518520249014,8205339992281373123,8022243130075296954,4603238959669203550,14146571987227203783,4353563221909752315,11526714719342802236,11885482536261476189,8860134473555987445,13099940321455659973,18311384427077245825,2011404482232654707,6378658141134278879,13602548228494348511,9808267700649262239,6848563012549173151,17714942075533270525,17307305998156522765,8218632261963081757,17415673544832446898,1953279871616490481,16073507457344279271,1346983734399627665,10511282310031158036,17503124030060305908,2819789417809934621,16688402842812443969,10804493885265278128,2529669361771339595,3754624614592115491,12914902814839452084,2157701082218623409,3330191121096317913,1959544242354730807,10624802630292058925,16715424416797684025,4114634139240364337,14058884193740288887,4767952250939317827,2173322421957832498,12876682067696595748,3792557738932444658,3117250379300416299,17429566849466113524,6784973633093820954,4774345685820752100,5305767088460259086,215652774495510286,4049122209447539428,16481518720899098929,11664092329142066725,3122618476076210477,2157996773909605157,11337054791175710202,1969504141972792597,1020999568440024875,12370531718077206340,13046413089722931893,1953984662658490594,16080994676206907871,13218314174609617841,16088188406687548082,12817036406500275633,2159390118039958198,1923563781476179851,4293353166039921119,12952268629973089275,4777388877280967567,16081878952820584974,13009385682375689777,16115302224877268545,4488488901247103121,16941964316431987167,13969963786006671839,16081409848747377217,1005641781340926657,1006655800506234021,3117735717898581157,12877974823734784526,3106091948199244465,1029567154076430910,13190528376851576619,17488676622696395002,16106494113751175472,13014264014559059024,1925477668804772530,3110653309225340401,1748157705305846244,10286749160379826655,1734116612778352401,2158389845112983032,4733534090793378845,2158299403291730510,16455341533939057741,12818635371570346864,9170801446879574867,16093175524485320265,1008685228939410768,13555263013591577813,15122819630480880100,5827475200774315511,2160551204866617549,16095251400565514189,2626916291140549968,9287674904011088100,3333143242192846543,4487469650834018783,1017250367711759943,4819378559002993119,4676775036473970242,5135759298756141535,7934769884472418791,12745952076151593771,16080985042593713777,1021083591962179809,16665362506252476895,12746360310132064955,2159330197170953722,4806101850253223721,16100901344409154603,16131363887246154721,17546880659873013473,2676318724443714472,17565715536576650739,4840107921433114909,2935816960589976034,2159248296188568031,2851607454996881167,2590096718899044126,8930725895661886965,10089738613028680335,10511281043343538015,12817098433182178804,17959836146356461054,17954095368549432605,2157754834418097949,1960248650881229439,11465588732931732147,2159249397343187499,2854422204931760047,14025086597229381374,2157839122574209833,16292601316635439992,18094892320691985906,1017243475344474591,17718003288606892511,2159795837976240754,17446948115917692911,6049631983604863021,17582861293230097119,17726976768044322861,3427289859652284461,15200213832765191415,3148705475691995890,17671928084683290815,9808270202513618461,1881931325690281887,2157437387634767663,17429457717811077100,18015207144301784605,18050153520173133869,4578462966188425179,12817002299614759673,12474407751024123386,206934831028642279,3114085425034962732,3395137043519062857,3503768185350255513,6859315600013996943,2499252496755455869,16074404659034447662,17357505311687998417,2463034562123587357,3312907896748167655,16069175496934291936,2821239263246283026,18122246474676250407,16096420114243665899,8687970861725907569,15122889765393915662,2370900149750537712,17482708685775961073,10511251825405484837,1467911460064530041,1842325388178677531,16102582113359633905,4695869106976355297,17230198168568000991,1518521300951892703,3313789366226202098,1359839087883902833,2819849817748885112,17417004352724348407,3312783849965990189,17666236314614569937,17376333087812693789,16650421281742647597,5874963717996752369,5900030477811801886,2159179011805050136,9308367478369476607,1960249125876670695,410709571811675618,2716362948521342768,7053300169541821998,3042797496800519680,6782527028695425054,16081800128949624992,13980782665854091616,5921653252091413943,9413050308951933024,9836475046861600812,2368691211902460639,12839191488142541234,2512733715877093480,13992103510301368940,2512776398321485318,1009417953175809534,7116024820319596018,8949547393920921614,3312332873239047671,16149944412195184483,2368931750007070786,8133645160419442720,16149437268498608096,10605396648502644817,57195353843379696,10165083845542988318,11677739417414248666,16077396079026509242,3665767443216596018,12019881865661066749,4687677683020141071,3312087767549296923,4818576886691325460,16073664764844367634,16076198108589003842,17367642539099297090,9524540653539775277,162236119024271590,459437822861262914,12707801375524455862,4900448945256588293,462783204527447616,3310356894111162214,3310332930304024724,16285931175999086772,3468299892651462145,3621702455677562352,2440966530247429641,3765904428966613006,7134831437160920675,2513921367937704454,18312444432632127919,3311151976560194093,667341830804902708,5144855992321847522,3918980511915507764,2499254678146005250,12911242970441917214,3522508920628048183,10162936669354077681,1570438106422841229,1311355692758873137,7018702880410374512,4818589236317052689,7016620601281351948,117376174232178784,3477012206095229470,16169644558720635360,76015023598603811,8149067816437829950,4612815208836890880,2162257915669644258,3026510067422856196,4629946974397795582,16285295545203704800,508345263380627519,2873367894159141422,16285057131816710286,2442109899969003599,5035766418426552350,17413731313516667006,2594144165923136813,4746827138156740670,2801414960920396800,13857576409348182304,2387190918177625230,159083874952966624,76000451948835074,16086332190790393857,17562414933913875538,3313063992751958602,4926990642859663205,7789938845501046310,16304796768579496219,18314333384351080341,13240732454733481482,16107484823639946369,459472740909484626,17294946409042151008,11336368456067953965,16104015945459228537,4477105842401284194,279819472444866784,7124428529757978878,2368935382739258881,14079060843063282430,1277229104194006518,1036019649726716692,11102889166705327648,1216703083030901001,17028416211259557633,17369822016795822869,7124414356684518701,2389002464010375538,7124431969748967185,12326670100866848982,1301646257759982612,16073384513637515522,17294071059302975330,1156901601412154925,16069175527499981535,1824766544422442834,1257032977216442848,288795610491785223,12745317653629895694,4477106680493907973,424039861479948768,2158453484335269374,2179746636182447242,3311799529596005856,9079785852923666598,1009525427435954911,11664111945904160258,16150154684309446217,3311236854508871712,1213207666498789574,73661645141958686,11940643892205673262,300087900690604767,4630828398461973568,4903873961575596238,17366447794679710720,1231503536656746285,1155736323128431126,3315984178495578847,17585428512035003910,2306375301722323485,243252517060468768,229124222472031750,3472308479265399302,17357055680130850850,16078853455152731693,3522393255511731361,4836338265994192640,256744100573754932,3968536738260726754,11664080554778111473,3314898064763925037,2163699443072631045,176448603298344433,76002865919951406,76000658337063214,144728732979248641,16149946609757608718,364234177646747760,16166671442470001550,5828759757103433136,16186961659665134048,12889402213568368721,16084375128768535301,392621671332143009,7124800598665699413,11562761104809459808,8277346284557857503,1960670163352893962,459932338377409347,13199471559118627118,229123944371138035,3311095729984056835,16083246101879185367,3832621623360306802,1216077877177878117,5801444465414582275,71110777366569040,7063246343134777281,5860223111880635904,17390083301712233183,5886562173627742253,6919323458046287972,1173238216275681286,13936439561487774204,2049946049203855135,71107652546924546,17501076460255445105,17336657286739456166,16120685400764229677,973586057891108017,7347673326240526421,17335163108412547168,17551336065773607213,613297714307746093,2181345166956159228,3312362471513146080,16114407752775295081,10583333825514698898,7718593655841713674,71499050253156836,16193024444507414647,173157619526140014,361787569986203918,15649429324085452565,17369822058590262356,10448361228421097773,2162009381483396609,1122204810198516449,1873864707870335711,16152004890692952225,12817116025300779858,9430289143542187353,4471456199503064564,2387248710986764508,6566195210243727130,14658390023336504817,12326821800188824337,2453920923433709041,536233482466195985,1414938497625760001,434058732604940046,1486996022390677761,12988762856107647711,128121628471132218,11736100347952784912,10893628271034961942,17423242858140531730,1259340083390167837,10583193143188292319,752909280711040537,1009954554832246174,8575003421413605633,16214669361554659856,292175690176990721,16149943839001281038,1010408169415041056,12817033501452504580,3463233059030048332,16166563674514655802,38290005795220610,16161246735331437701,3310194116521910980,7115735987359187594,3215588348364194336,3316976450169053919,2739036022129730271,16121248368430211104,16139526641140411554,12470682360774849,16068878793034620675,289373468259585698,217052783097262894,13970023382536880942,2594111748084604481,16175010049255539712,2333823115601380416,3311020035173179251,3311142080998308395,11545872581247381722,13860678576122767914,3182951965158072066,5047962176273309484,17384673206013714220,11685721756204632365,16069617599903877794,12063786542661346738,721185215979118380,4924138591447528138,12889032366645141727,732729916961467896,16078734276717772848,1005641781340927328,3310476929120919382,1919318643474080153,9261021374930424177,11181864892976615432,16657595303411206,201715162735652337,13487701443343944238,410159644672026368,5526725277451944490,1302299913450807422,289406879742822930,288518116949908270,4630828397421786176,4903868670175887406,17370658837992702976,11581901379992644397,2315096615272332810,16150149254099247840,10233779727120785442,8943572020176150619,71500370112708835,3459239783625171875,9444925863473299935,16207098230962425824,17875629152060825712,725539000710966301,17302285165971824667,17429050267837463341,7557148890095446317,16149428609843539936,3310359991866629697,1009103188988398108,76000588233522690,16075649459293196289,1446847548315737281,3319680780617199108,16163477199882421808,3318520237499932720,11533725301869675592,17014033976395827729,2406626379078754440,11606375343834190242,72662334125273367,1157508864440734479,16076356569807133872,877622352660219330,14041943267036169734,1153315190297779990,7688842322927575296,1013337141402473984,11606375341251957538,16081809812964028897,1215989568350589378,437377001914949648,5621640779565916446,16145423218886500449,148062129344274499,409932983295674254,16437577769201562718,3476851345403928065,12899913786637615195,1026828291413323269,4900730364398653919,2360695600422465088,12406847163843412003,4890979583307558387,11748944749116055616,12889372820320214794,12707768758113796357,17600071743338186165,4660733325208739101,306249447652737760,1304405692025532686,1155736323128804063,434144794982719495,11738137986785565542,4629704846088759904,4631741402680672320,4637306507134436784,136238562160333279,11537835273836544735,54079343320817824,1011340693565541390,15122819612860766988,4990501717529658711,3311236857255169093,16072397924726472956,1050146870646514386,5622186488555128094,751307246668849164,16072787427491775790,17929357127571803586,16086305101833411869,3028621129650274514,2454082881474452130,2315589769374404876,13880180538555174048,17349942603170242304,17349942600564256029,11646524193285381421,11556343050205408753,15194864492650482336,14042119848377519274,17602425657156567211,6920350837577319949,866611836977279146,3612918492924420666,16116237780298831633,1007911175504918624,1880996311728185222,5971960074655089375,1360311585139122256,16070389451716587744,811456371488742865,16068964222913874526,14326758611230783442,9718945214974529024,5751904968579554801,4469278235813232961,63858540359532033,3310196389015724064,9531919193698721822,1657606550940676832,16347853358790280049,1017242036126015236,652464494521475551,144236331658117422,16347818191598067202,11601452058137595320,4612813031502578432,16430327839269707646,17356943349812297762,17383336028011542829,6998875562969374253,16347838923341308257,11533738501632626950,612792885137444832,16189928274565077086,7530826720021061146,16149421050701103072,2341836751848357952,11564731418604875248,16172954466864790780,310189882589712320,521856866039553854,16455623022418462222,16347788462354865665,513129600330627592,18018452847940844046,17162649587139923501,17430743312087526906,2246719755926834989,16085519960665939771,16099919015030535410,8011329735636184770,8120191953728434911,117971421018239159,11606800585962226593,2158142430021038566,7797634893276713358,12170416030872936723,1160304668800201958,11646556237789664274,16186116146421436833,27198206997695138,17500858280199532022,5340038289387872140,28710861584089322,29836785619986950,11601041738149334534,16581869061766382559,16175322504542333440,4674769788895973615,17302970368915660880,16160006310138482749,6858402224499458160,16168039253946217811,13699370094176707120,8075201363581681160,17500965131475029505,81643245408294166,2477579447115379423,8142800708562848273,1923350272300114143,18171445334079833055,72356666586564118,3476209792167566094,15853248703493495914,3612899780394429939,13402889378695425520,15853801002930713674,4463436932769185894,11965498776262390112,18041666321044595167,648677581714662925,98522867373826065,81645438865306335,1360210498921972894,3314930873736892640,1009525414550646273,6774889427354750466,5989228825224580610,16149404550492446803,3954322651835736097,16164037193820480259,1009372086402936871,2315659578712269603,819900572447485984,1144005922071579390,6004158469033100625,1698021851243870432,361798708595929312,6705962730560445742,16073348172298102224,13852497482746821379,4691567003123123536,72078347589669297,10393728557574522384,1572069647393578256,8142666460257442578,14711040]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w157,w1,w6,w2,w4,w0,w3],[w1,w6,w2,w30,w0,w10,w3],[w9,w1,w6,w2,w30,w4,w0,w3],[w1,w6,w2,w30,w4,w0,w3,w11],[w34,w6,w2,w4,w0,w3],[w1,w41,w2,w4,w0,w3],[w1,w6,w47,w4,w0,w3],[w72,w1,w6,w4,w0,w3],[w1,w6,w2,w4,w0,w10,w3,w11],[w33,w1,w6,w2,w4,w0,w10,w3],[w43,w1,w6,w2,w4,w0,w3],[w158,w7,w1,w6,w2,w4,w0,w3],[w7,w166,w1,w6,w2,w4,w0,w3],[w166,w1,w6,w2,w4,w0,w3],[w134,w7,w1,w6,w2,w4,w0,w3],[w7,w1,w6,w2,w68,w4,w0,w3],[w132,w7,w1,w6,w2,w4,w0,w3],[w7,w1,w6,w63,w2,w4,w0,w3],[w7,w1,w6,w2,w4,w0,w3,w20],[w1,w6,w2,w4,w0,w3,w20],[w31,w7,w1,w6,w2,w4,w0,w3],[w31,w1,w6,w2,w4,w0,w3],[w7,w38,w1,w6,w2,w0,w3],[w9,w7,w1,w6,w2,w4,w0,w3],[w7,w1,w6,w2,w4,w0,w3,w11],[w33,w7,w1,w6,w2,w4,w0,w3],[w1,w125,w2,w4,w0,w3],[w1,w6,w2,w4,w0,w3,w537],[w38,w1,w6,w2,w4,w0,w3,w11],[w110,w6,w2,w4,w0,w3],[w1,w52,w2,w4,w0,w3],[w1,w6,w2,w4,w511,w0,w3],[w12,w1,w6,w2,w4,w0,w3],[w156,w9,w1,w6,w2,w4,w0,w3],[w226,w9,w1,w6,w2,w4,w0,w3],[w157,w9,w1,w6,w2,w4,w0,w3],[w1,w6,w2,w4,w0,w24,w3],[w31,w9,w1,w6,w2,w4,w0,w3],[w1,w6,w2,w4,w508,w0,w3],[w1,w6,w171,w2,w4,w0,w3,w11],[w1,w6,w2,w4,w0,w3,w11,w317],[w187,w1,w6,w2,w4,w0,w3,w11],[w196,w1,w6,w2,w4,w0,w3,w11],[w1,w6,w2,w87,w4,w0,w3,w11],[w1,w6,w2,w87,w4,w0,w3],[w1,w6,w2,w4,w0,w3,w11,w117],[w31,w1,w6,w2,w4,w0,w3,w11],[w193,w1,w6,w2,w4,w0,w3,w11],[w33,w1,w6,w2,w4,w0,w11],[w33,w39,w6,w2,w4,w0,w3],[w39,w6,w2,w4,w0,w3],[w33,w1,w6,w2,w4,w150,w0,w3],[w33,w1,w6,w2,w64,w4,w0,w3],[w1,w6,w2,w64,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 696) (nx := stop_x_7) (decHints stop_P 2916 [4674982969882976992,16167128873784332512,2163189153458499695,2323822352701346067,7926868874184646112,16151000011116817922,7037072825134625,11038361170627204915,4548057479000490035,4463404841513885986,16144880347978871248,16164355111863125338,1009256046869220794,3450320885425120035,12687730033213219760,3047516079050014195,3360462537900613406,3040279333376599522,4463546703141339902,17417884558123328081,18271911958827196733,17950554214738393645,16111032358745931053,16574089032892282643,11618713957168004641,16581736719250278764,11318636309573623333,4630509795474948832,16285581599150572034,135673275744273411,4463540839889376223,16069141101341052961,14271327870761507936,6980557522678660593,17366174917603709212,1009088895331131709,133737040345030417,161550012707344641,16150239977262969057,16163507101911539746,1215990432457035810,1653347820280943583,17367310702951133521,1215991553510658365,1482160512002220590,207835189758466964,431818475935695138,2157824820914207921,2585008127782085247,11109800967633214644,16076019028852551153,13003034436636707,2317451322504306908,23149049140191792,17452066701347500834,730460559042019373,2307571299761664514,990795092600281906,2171742014937367072,11673928514770170419,11664432003380689458,8286656437181095430,2440986322571797418,3467807585179140610,167568884839097600,135673275405184514,16202893935302806026,4464177935005441840,9384921348394161010,3690402008868611632,1174645645738377951,586557582685515265,2584960684540353566,5765455512965627385,3461160361998097912,661468408256000480,16168782483574957023,17297660823281348658,15149541952539633197,3593929965513324800,17455374924983188976,220116953709097891,9995215863685463536,2584788037100505784,6980317627221610510,3459677098861248574,17428919622722467086,17730108099556027897,1386538047825379379,16348027795851655644,14627957592862821826,17455381663219453899,13344473575791279601,17357841535436976445,17499584093663212349,17298150444353314560,14196436583490577152,3737725595672435725,2367595146817703477,15788984437055370016,15824999406868814609,13407242701753236986,1081129768156584717,67860770498485744,11290541630386343883,12772520579308655067,3310631907605171377,1590157962593022301,12762552083390928400,81587136800616733,1197316598140967201,3684857079927779346,4463979550562517047,2584808779513697203,3617480199229354298,17370633902434237881,3580822403487482685,17393184341317334036,12840852226291127101,15794987221304548925,4463933418674142643,16073787072253648867,4374063071264456499,15194895153625962769,17334664126404959766,2184774616687318077,14068670414118200032,5845637287613140489,3459172697632268318,3468774480080274035,1414444966164312985,8588807858621189667,16298775756600893219,8133313009561501856,1599867969339457553,2389005085957567455,17307388264955697939,16113930039734507277,11736190770284982640,1156792730437627390,2534176249073234689,10439359950301184991,361769970364976649,5899956365081849347,16091369240070971422,16145651322755874801,157065245389619858,1947050641746565890,278951795127112117,135673429302845447,2315659587153707999,153124724363371232,5843707833687801872,3315214771528405433,2369000058252169217,508916653766730242,4890715744719734672,419117344363720198,1301564345487266142,4252240411600424450,16085578303517375402,16077330648149506115,8120192046420959650,1946397432619955682,12962103263481119711,2196705343771524593,3311468297579262434,2194909013933743964,16163490394491908064,2440986321991245395,508350215495753952,16078415822481917392,16446570022635158851,16068935689567461147,16286391064420352339,16070248786205456272,4463714040953488211,7295254027110838869,3016245807500484428,12889119811981991710,12478902558857637365,1810125545638051257,3568326393930584321,4463512798980333873,1374463289020322213,1265952267935256851,2004910035842555667,1089329132516546110,17373853680189824786,4842529186977581,3310481146302765329,1018127649184211424,15798085515679620913,1374442435897135505,3535326916819091475,2203930049024896497,17431474454330416875,16112717643177125181,7196521925888151651,10705542011277933521,12889137404189427995,10851032781703359992,10921958684960528016,8730554458009448080,6718828666729664529,1374463310243500433,3310481186980716051,136679255328416017,431784698373800974,161568737025984258,18163193291532666638,2067465267923951902,1013335221594036913,1851787662219313887,3908545034380828432,13691401367881582097,16074156654379223057,1215989503944950627,13487700410674118672,1469263786153154049,5626513122305109073,1198364289460854954,62256485129433360,1161390372108109329,1157671463908547088,107530107175834848,17383332977517348881,11529497680717899325,18352470941163761680,8133238354558928653,1157714346089910292,7196503797653246478,1805404491558547735,11601733421026632462,10453957814583890691,1951203999378509297,5120015607092081475,10453777285298720243,12334782002642354529,15840072427773963761,1159062418806239491,16263410797298708786,11438783588672017872,74419203718852273,1282137627997358961,17011522504443939787,7196488393255941601,1806261353153687835,2584817824020764942,129220215725469968,2385275985812069904,3310651342840729307,3737809693063713137,1805413195588767261,17613316374339911710,1225383779321894461,1363211813266460176,16090820985905148178,14284838653003699267,16590686944960777753,3311562988056485856,15998212294657249665,16163665494441722337,4463314578930458704,10367539495912529927,1665774758044819280,361822751488335985,12713855292413708846,11614204494028474368,382866707572014581,9668648769129220951,16073978121051730656,4463261228771771715,4463313662526583014,16202561779129143542,1518242136839151632,78778158359540703,16202559482088251678,149428235762351600,1536032303963046158,1153451048323453663,1155792192836537857,4521410320936970,8349449622200064817,4463367547168894453,5842016785762480999,1221651912040972385,2395353156386644703,9529594803716131,10380829790810734641]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 204 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w36,w1,w6,w2,w4,w0,w3],[w32,w1,w6,w2,w4,w0,w3],[w57,w1,w6,w2,w4,w0,w3],[w92,w1,w6,w2,w4,w0,w3],[w55,w1,w6,w2,w4,w0,w3],[w56,w1,w6,w2,w4,w0,w3],[w1,w5,w2,w4,w0,w3],[w1,w6,w37,w2,w4,w0,w3],[w1,w6,w2,w4,w220,w0,w3],[w99,w1,w6,w2,w4,w0,w3],[w53,w1,w6,w2,w4,w0,w3],[w1,w6,w18,w2,w4,w0,w3],[w1,w6,w2,w4,w0,w21,w3],[w22,w1,w6,w2,w4,w0,w3],[w13,w1,w6,w2,w4,w0,w3],[w1,w6,w2,w4,w0,w3,w49],[w26,w1,w6,w2,w4,w0,w3],[w1,w6,w2,w30,w4,w0,w3],[w1,w6,w2,w4,w0,w10,w3],[w7,w1,w6,w2,w4,w0,w3],[w38,w1,w6,w2,w4,w0,w3],[w1,w6,w2,w4,w0,w3,w14],[w9,w1,w6,w2,w4,w0,w3],[w1,w6,w2,w4,w0,w3,w11],[w33,w1,w6,w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 204) (nx := stop_x_8) (decHints stop_P 1784 [1108947894505354891,1037236247197706422,7453191715127455551,13123080183909583630,2261072985744682600,136819889345028339,13164037541528264946,7714256347512353734,1084922491201565198,7713274639558960831,13309933400829397774,8025005113799510888,7740388036591532216,13122938726229811014,7401303608609106790,13105671392987625067,16301944070055562024,17442031661673263712,10042476462708154960,1084957542292528990,2207874224040896700,17429526540984775650,2171263566503435170,4340377301021318667,16315176003881857506,17357650253679856480,7965472521240765078,2715489548254242994,5701031427238637374,13106070899726284211,17802548507831742944,6589037899652217968,1106589968856692150,796727922266152485,10070320246164523870,6582979473216118622,4499362288594122511,12707757036330229259,801837232485949621,4565396312487485618,13140294182169689099,3102799160696747701,10042476376183468062,4506909105439928158,12967470517905689355,12969028971450465087,16203703017084531696,135307757867086368,17429126318786791154,17451996379373252109,17509166261919212113,14626476964592120565,16203826174829512271,18221810339957167865,16933375317718818790,17892790258928123439,17964621359342378759,11889273338368225847,5980603472675862002,12898043210360054338,1012732290081645160,4327504185604050418,4766865948292829942,17605402530468263215,5183896520051532882,1035897598903840998,2192443015092658699,9164579909488550847,1006413525811257126,7341583235496600306,3325274062533847915,2788821506388640316,18006072349071992502,1018008004335821524,10028998536667997887,2171794682820424418,13780493839350444255,1021049439348788776,1005395761924399627,17587416311754781715,6784081465360782093,12817925599397922809,2598131940723517430,1039196753073595918,1038933994658773439,12889982895073155851,7740388528180321061,6981255064840007494,7401221146658574178,3103506990433771627,13123742220180007152,2242337883684585320,3521584025372864353,16575206216383396866,4643016254485300979,501033103703408751,7401223706386775652,6967264228901359390,5256799159916269358,17316936451570467046,157871560048190221,13165743830300819919,7711763841925798758,410406369418093023,6795420867245072475,7739073319489942635,13144708680453701478,7720285422352764678,16620411232165357234,17358756112597466880,17736900354851406621,2586780259881903660,2157477570466608678,2188824284220155443,446101751843457839,8020821974452668191,17588513774162243393,4895446233679553558,8295056778446909919,1004369720055298703,3593708841605163875,2586953009992885946,17358756316926358123,12776538299939318620,12707801375524479206,11403324564112623109,13165823495594824182,13515133941695706726,7853872721178693382,1039031756861181706,1038966679460831414,819171687549070178,7739073408137456414,6968870408332986614,16190469181647546038,801894387646068401,7745336698715062027,13142181777649487662,9443468865387768304,17358742262336857062,822864349427197596,2191529744070829598,17618941508960399583,5201903070763516685,17344460272024559115,6188154929601027939,4540232120731304530,6712950454447259175,445667617265746050,6126636372879958772,6947653470353974000,10596392542733596336,1020558102731187184,1005884960559984816,2319338396933294995,5899437116144946674,5899436228003028745,10097607758960086570,17477381537503782898,2443418036961719581,14480268421907996446,16079736206612361826,13614989952321297745,11371559501030869474,17073744742041133234,3899539354541763343,7394801308232060572,7449480913546033055,12857511018326327071,17734914716645858800,2246749936137538342,2481250775686131243,13989165145266963163,5917161184255801577,11468132293430604095,2170787736593582577,16079805833082761823,2577358757495701089,1019696852938174238,2409952527483088422,4477985955048983310,2162258158051460432,135712668174393097,2554067689117648223,2431705007698807630,4550555499981860142,5696193582690741800,2747724356727807487,2164909948245535534,2356058933394844146,10579747931963919115,6875754620721382100,10781498695719753399,3143396127063831007,3323852285862349582,4480273153366471179,2164910001643388719,8716030644719855231,6858084060526082703,2373362583253748515,6840040889549721099,5710826853337144843,3743000540263450620,16191917351958541263,8205395561266224624,5899597992804851567,10804664050641149438,14264623736063131295,12839566872394457266,8655338706356085216,311945600860020491,482002833713979220,6848552277967740678,578147450971349181,4903845138406629200,9159770809567546869,15920257716120813319,63246311025738847]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 25 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w1,w6,w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 25) (nx := stop_x_9) (decHints stop_P 46 [13217936284825108270,10079329406482592248,4752111007927156319,9726120438694649404,18329458047909491999,5742927558479712176,16569674963957564146,252871019134559]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 3673380383995524864
def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [12, 2]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [15, 7]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 11]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 8) (p1 := 11) (p2 := 15) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127639__k13

theorem PEqualNP.Outside.V_meta_127639__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3673380383995524864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3673380383995524864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127639__k13.upper, PEqualNP.Outside.V_meta_127639__k13.lower⟩
