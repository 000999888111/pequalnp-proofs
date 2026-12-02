import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127232__k13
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
def WT : Nat := 0xfffffffffffffcfcffffffffffffcecefffffffff5f5c4c4fffffffff5c4f5c4fffffffff0f0c0c0fffffffff0c0f0c0fffffffff000f030ffffffffccfcccfcffffffffccccfcfcffffffffaaaaaaaaffffffff33330202ffffffff33023302ffffffff33003330ffffffff30003030ffffffff0a0a0808ffffffff00ff000affffffff00fc00fcffffffff0000ff30ffffffff0000ff0affffffff0000fcfcffffffff00003330ffffffff00000f0cffffffff000000f0ffffffff00000030ffffffceffffffcefffffafafffffafafffff5c4fffff5c4ffffccccf0f0c0c0ffffcc44ffffcc44ffff3333ffff0202ffff3302ffff3302ffff0f3fffff0f00ffff0f0fffff0ff0ffff0202ffff0202ffff00ffffff000affff00ceffff00ceffff00aaffff00aaffff0033ffff0030ffff0000ffffff0affff0000ffffceceffff000030300000fffcff00fffcff00fffaf0f0fffaf0f0fff5ffc4fff5ffc4ffcfffffff00ff30ffcfffcfff8aff8affcfcfcfff00cf00ffcfccccffcfccccffccffcc0f0c0f0cffccccccfffcccfcffc0c0c0ffc0c0ccffaaf0a0ffaaf0a0ffa0ffa0ffa0ffa0ff55cc44ff55cc44ff550000ff550000ff33ff33ff02ff02ff33ff02ff33ff02ff23ff22ff23ff22ff0fff0ffff0fff0ff0fcf0fff0fcf00ff0f0f0fff0c0f0cff0f0f0fff000f00ff0f0a0aff0f0a00ff0aff0affaaffaaff08ff08ff0aff08ff050000ff070000ff03fffcff03fffcff03ffccff03ffccff02ff02ff02ff02ff00ff33ff00ff30ff00ff00ffffffceff00ff00ff00ff30ff00ce00ffffcecefcfcfcfcccccfcfcfcfcfcfc0000fcfcfcfcfc00fcfcfc00fcf0fcf0fcf0fcf0fca0fffefca0fffefafafafafac8fac8facafacafac8fac8fa0afa0afa0afa0afa0afa00fa0afa00fa00fa00fa00fa00f5f5f5f5f5f5c4c4f5f5f5f5f5f4f5f4f5f5f5c4f5f5f5c4f5f5f500f5f5f500f5f500f0f5f500f0f5c5f5c5f5c4f5c4f4f5f4f4f4f5f4f4f4f4f4f4f4f4f4f4f0fff0fcf0fff0fcf0ffc0c0f0ffc0c0f0f5fffaf0f5fffaf0f5fafaf0f5fafaf0f3f0f3f000f000f0f0fffcf0f0fffcf0f0f0f0fffcfffcf0f0f0f000300030f0f0f0f000003030f0f00030f0f00030f0f00000f00f0000f000f000f0f0f0f0efefeeeeefefeeeeeeffeeeeeeffeeeedcdcdcdcdcdcdcdcd0d0d0d0d0d0d0d0cfffcfffcff0cff0cfffcfffcf30cf30cfffcfcfcfffcf00cfcfffff00003030cfcfcececfcfcececfcf3030cfcf3030cecececececcceccccffcccfccffccccccddffeeccddffeeccddeeeeccddeeeeccddccdcccddccdccccfcccf00000000cccdcccccccdccccccccffffccccfcfcccccfffeccccfffeccccffceccccffceccccffccccccffccccccf0f0ccccf0f0cccccfcecccccfceccccccfcccccccfcccccccccffffcececcccccccfffcfffcccccccccffceffceccccccccccccfcfccc44cc44cc44cc44cc00cc00cc00cc00c8c8c8c8c8c8c8c8c4c4c4c4c4c4c4c4c0ccc0c0c0ccc0c0b0b0b0b0b0b0b0b0aeaeaeaeaeaeaeaeababfefeababfefeababeeeeababeeeeabababaaabababaaaaabaaaaaaabaaaaaaaafffeaaaafffeaaaaaafeaaaaaafeaaaaaaaaaa20aa20aaaaaaaa0000aa0aaaaa00aaaaaa00aaaa0aaa0aaa00aa00a2a2a2a2a2a2a2a2a0a0aaaaa0a0aaaa8c8c8c8c8c8c8c8c754575457500750055f555f555005500505055505050555045f545f545f445f444444444444444443c3c3c3c0f0f3c3c3a3a3a3a3a3a3a3a33333333333302023333333300300030333333330000330233333333000030303333330233333302323232323230323031310000313100003000300030cc30cc2a2a2a2a0a0a2a2a2a2a0a0a2a2a0a0a0fff0f000fff0f000fff0ccc0fff0ccc0fff00000fff00000f3c0f3c0f3c0f3c0f0f0f0f0f0f0f0c0f0f0c0c0f000c000f0f000a0f0f000a0c5c00540c5c00540c4c00440c4c00440c0d0c0c0c0d0c0c0c0c00040c0c00040b0b0a0a0b0b0a0a0afa0afa0af80af80a0affce0a0affce0a0a0a2a0a0a0a2a0a0a0a0affffcece0a0a0a0affceffce0a0a0a0aaaaa0a0a0a0a0a0a0a0a2a2a080808080a0a080805f505f505f405f4050505050504050403aa030203aa03020303cccc0303cccc0303030003030300030003000300030002aa020202aa02020202020233330202020202020000020200fff5f500fff50000fff0f000fff00000ff30ff0000303000ff00ff00ff00ce00ff00ff0000003000ff00cf00ff00cc00ff00cf00ff000000ff00cf0000000000ff00ce0000000000ff000000ff00ce00fa00fa00f800f800f033f300f033f000dd00cc00dd00cc00cf00cf0000000000cc00fc00cc00fc00cc00cc00fc00fc00ab00aa00ab00aa00aaaaaa00aaaaaa00aa22aa00aa22aa00aa000200aa00020055aaaa0055aaaa00550050005500500050005000500050003333330002330200333333000033000033003300020002000ffff0000ffff0000a000a000a000a000500000005000000030000000300000000ffff0000fcfc0000ffff000000f00000ffce0000ffce0000ff300000ff300000ff000000fff00000f0f0fffff0f00000f0c00000f0c00000ccfc0000ccfc0000cccc0000fcfc0000333300003030000033300000333000000f0c00000f0c00000f0a00000f0a00000a0a00000a0a000000ff000000f0000000300000003000000000ffffffce00000000ffffff0a00000000ffff00ce00000000fffcfffc00000000ffceffce00000000ff30ff3000000000ff00fff000000000f5f5c4c400000000f0f0c0c000000000f0c0f0c000000000cfcfcece00000000ceffcece00000000ccffccce00000000ccfcccfc00000000ccccfcfc00000000aaaaaaaa00000000333302020000000033303330000000000f0f0c0c000000000f0c0f0c000000000aff0ace0000000000ce00ce00000000000a000a000000000000fff0000000000000ffcc000000000000fcfc0000000000003030ffffffffffffff0affffffffffceffceffffffffff00ff30ffffffffcecececeffffffff8a8a8a8affffffff30300000ffffffff00ff00f0ffffffff00ff00ccffffffff0000fff0ffffffff0000ffccfffffffafffffffaffffff30ffffff30ffffff00fffffff0ffffcfcfffffcfccffffceceffffce00ffffccccfffffcfcffff3333ffff3030ffff3330ffff3330ffff0000fffffff0ffff0000ffffffccffff0000fffffcfcffff0000ffff3030ffff0000ffff0030fffc0000fffc0000fffa0000fffa0000fff5fff0fff5fff0fff3fff0fff3fff0fff0fffcfff0fffcfff0fffafff0fffafff0ffc0fff0ffc0fff0ccc0fff0ccc0ffcfcfcfffcfcf00ffcfcfcfff0fcf00ffccfffcffccfffcffccffccf0c0f0c0ffabaaaaffabaaaaffaaff0affaaff0aff8aff8aff88ff88ff33ff33ff30ff30ff33ff30ff33ff30ff00ffffff00ff30ff00ffffff00ff0aff00ffffff00ff00ff00ffceff00ffceff00ff00ffffff0aff00ff00fffcfffcff00ff00ffceffceff00ff00ff30ff30ff00ff00ff00fff0ff00cc00ff00cc00fdfdfdfdfdccfdccfcfdccccfcfdccccfcccfcfcfcccfcfcfcccfcccfcccfcccfc00ff00fc00ff00fafafaf0fafafaf0fafaeaeafafaeaeaf5f5f5f5f5f5f5c4f500f500f500f500f2f2f2f2f2f2f2f2f0f0fafaf0f0fafaf0f0f3f3f0f0f3f0f0f0f3f3f000f300f0f0f0f0fffffcfcf0f0f0f0f0fff0fcf0f05050f0f05050f0c0c0c0f0c0c0c0f0a0f0f0f0a0f0f0f0a0f0a0f0a0f0a0f000f030f000f030eeeeeeeeeeeeeeeeeeeeeeeececececeeeeececeeeeecececfcffcfccfcffcfcceffcececeffcecececececeffffcecececececece00ce00ccffccffccfcccfcccffccceccffccceccefcceeccefcceecceecceecceecceeccccccccfffffcfccccccccccfcfccccccccccccccccccfccccccccccc08cc08cccccccccc00cc00c5c5c5c5c5c4c5c4c5c5c4c4c5c5c4c4c4f5c4c4c4f5c4c4c4c4c4c4f5f5c4c4c0f0c0c0c0f0c0c0aeafaeaeaeafaeaeaabaaabaaabaaabaaaaafafaaaaafafaaaaababaaaaababaaaaaaaaafafafafaaaaaaaaaaafaaafaaaaaaa00aaaaaa00aaaa8a8aaaaa8a88aa00aa00aa00aa00a0a0a0a0a0aaa0aa8a8aaaaa8a8aaaaa8a8a8a8aaaaa8a8a8888888888888888505050505050505044554444445544443b3b0a0a3b3b0a0a33333333333333023333333333333030333333303333333033330000333330303303330333003300330033003330333030ff303030ff30303030000030ff00cc300030303000303023232222232322220f3f0f3f0f300f300f0ffcfc0f0ffcfc0f0f30300f0f30300f0f0c0c0fff0ccc0f00ff000f00ff000c0c0f0e0c0c0f0e0aff0ace0aff0ace0aaa0a0a0aaa0a0a0a0a0a0affff0a0a0a0a0a0a0a2a0a2a03f303f303f003f00303303003033030023302020233020200ffffff00fffff000ffffaa00ffffaa00ff333300ff330000ff303000ff303000ff00ff00ff000a00ff00ff00fc00fc00ff00ff000000f000f500c400f500c400aa00fe00aa00fe00330033003000300033000200330002000fffaa000fffaa000ffcfc000ffcfc000f000c000f000c0000ffff000030300000ffff00000a0a0000fffa0000fffa0000cfcf0000cf00000000fc000000fc00000000fffffff000000000ffffffcc00000000fffffcfc00000000ffff303000000000ff0aff0a00000000cfcf00000000000033333030000000000a0a0a0a0000000000ff00ce0000000000ff000a0000000000fc00fc000000000030003000000000000000f0fffffffcfffffffcffffcfcfff00cf00ffffceceff00ce00ffffcece00000000ffffcccc0f0f0c0cffffc0c0ffffc0f0ffffaa0affffaa0affff8a8affff8a88ffff0fffffff0ff0ffff0f0affff0f0affff0a0aff000a00ffff00ffffff0030ffcfcfcfffcfcfccffcfcfcfffcccfccffccffccfffcfffcffccf0c0ffccf0c0ffcc0f0cffcc0f0cffab0000ffab0000ff0fff0fff0fff00ff0fff0fff0cff0cff00ce00ff00ce00ff000000ffff0000ff000000ffcf0000feaafefefeaafefefcfd0000fcfd0000fcfcfcfcfcccfcccfcecffeefcecffeefca8ffaafca8ffaafca8fcfcfca8fcfcfc00fc00fc00fc00fafafafafaaafaaaf5f5f5f5f5f5f500f0ff0000f0ff0000f0f0fffff0f0fff0f0f0fff0f0f0fff0f0f0f0f0f0f0c0c0f0f0f0c0f0f0f0c0f0f00000f0f000f0cfcfcfcfcffccffcaaaafffaaaaafffaaaaaaaaaaaaa0a0aaa8aaa8aaa88aa8855555500555555003b3b3b3b3b0a3b0a3300333033003330313131313100310030333030303330303030303030ff30fc0f3f0f3f0f000f000f0f3f3f0f0f3f000f0a00000f0a00000c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0affff0a0aff0a0a0a0a0a0a000a000a0a08080a0a0808030203020302030200fc000000fc000000540054005400540030000000ff00cc0000ffff0000ff0a0000fffc0000fffc0000ffcf0000ff000000f5f50000f5000000f0f00000f0000000cccc0000ccccffffffffffffffccfffffffffffcfffcffffffffff00fff0ffffffff33333030ffffffff0f0f0c0cffffffff0f0c0f0cffffcfcf00000000ffff0302ffff0302ffff0054ffff0054fffefffefffefffeffcfffcf00000000ff00ffffff00fff0ff00ff00fffffff0ff00ff00ffffffccff000300ff000300ff000000ff0f0000fcfcfcfcfffffcfcfcfcfcfcfc00fc00fafaf8f8fafaf8f8f0f0c0c0f0ffc0ccf0f00050f0f00050f0c0f0c0f0ccf0cccfcfc0c0cfcfc0c0ccccfffcccccfffcc0c0f0f0c0c0f0f0c0c0c0c0f0f0c0c0c0c0c0c0c0f0c0f0c0c0c0c0c0c0c0ccaaaaaaaaaa00aa00aaaaaaaa8a8a8a8a8afa8afa8af88af8333333330000000030ff30ff3030303030303030ffff303030303030300030003030303000003030303000003030000022022202220222020f0f3f3f0f003f000c0c0c0c0f0f0c0c0afa0afa0afa0afa00ff00ff00ff00f000ff00ff00ff00cc00ff003000ff003000ff000f00ff000000f0ffff00f0fff000f000c000f000c000ce00ce00ce00ce0000ff0a0000ff0a0000cece0000cece0000aaaa0000aaaa00000000cfcccfccffffffffffff3030ffffffffffff00f0ffffffcfffffff00fffff5f5fffff500ffff0f0cffff0f0cffff00fcffff00fcffaa0302ffaa0302ff030000ff030000ff00cf00ff00cf00ff000f00ff000f00fdfdccccfdfdccccfcfc0054fcfc0054f0f50000f0f50000afafafaaafafafaaaaaaaa0aaaaaaa0a33330030333300300fff0f0f0fff0f000f0f0f0f0f0f0c0c0aff0a0a0aff0a0a00fff0f000fff0f000cc00cc00cc00cc0055ffaa0055ffaa003300300033003000000000cecececeffffffffffff0a0affffff0affffff0affabffaaffabffaafcfdfcfcfcfdfcfcf5c4f5c4f5c4f5c4f3f3f3f3f3f0f3f0f0f0f0f0f0f0f000f0f0f0f00000f0f0ccccffffccccffccccccccccffffccfcccccccccccffccfcaaffaaaaaaffaaaaa0a0a0a0a0a0a0a045454545454445443333333333333300333333330202020230303030333330300f0f0f0c0f0f0f0c0f0f0f0a0f0f0f0a0a0a0a0a0a0a0aaa0303fcfc0303fcfc0000ffff0000fff00000ffff0000ffccff00ffaaff00ffaafca8fca8fca8fca8f000ff00f000ff00f000f300f000f300eeceeeceeeceeececcffcceeccffcceec0c0c0c0c0c0c0c0afafaeaeafafaeaeaaaa8888aaaa88880f000f000f000f0000ffffff00ffff0000ff00ff000a000a00ff000000ff00f000000000ccccccccfffff0c0fffff0c0ffff0f0fff000f00ff8aff8aff8aff8afcfcfffefcfcfffefcfcccccfcfcccccf0f0fcfcf0f0fcfccacacacacac8cac833333333333033303030000030ff00000f0ff0f00f0ff0f00f0f3c3c0f0f3c3c00af00aa00af00aa00000000ffff0a0a00000000ffff00f000000000fcfcfcfc0000000000ff00ccfffffffffffffff0ffffffff33303330fffff0f0ff00f000ffff0303ffff0300ffff0000ff0f0000fffafffafffafffaffaafffeffaafffecfcfcfcfcfcfcf00cfcf0000cfcf0000ccffccfcccffccfccccccfcfcccccfcc0c0f0c0c0c0f0c0c0a0aaaaa0a0aaaaa0a0a0a0a0a080a08000033330000330000000f0f00000f0000000000fff0fff000000000ffccffccfffffffffcfcfcfcff0f0f0fff0f0f00aafaaafaaafaaafa3300330033003300020202020202020200ff00fc00ff00fc0000ffff0000f0f0000000f0000000f000000000ffffcece0000000030303030000000000000f0f0ffffffff0000f0f0ffff8a8affff8a8affceffceffceffcef0f0f0f0f0c0f0c0cccccccccc0ccc0c0303030303000300ffffccfcffffccfcffff3333ffff3300f5f50000f5f5000033023302330233022222222222222222ffffffff00f000f0cccfcccccccfccccccccccccfcfcfcfcbabababababababaaaafaaaaaaafaaaaaaaa8a8aaaaa8a8a00ff00ce00ff00ce00ff00aa00ff00aa0000ffcc0000ffccfffff0f0fffff000ffffccccff00cc00ffcfffcfffccffccffcf0000ffcf0000ff55ff00ff55ff00ff0fff0cff0fff0c33333333303030300f0f0f000f0f0f000a2a0a2a0a2a0a2a00ff000a00ff000affffaaaaffffaaaaffafffaaffafffaaf000f0f0f000f0f000ff00ff003000300000ff000000ff00ffff00ffffff00f0fcfffcfcfcfffcfcf3f3f0f0f3f3f0f0f000f000f000f000ccccffeeccccffeeaaaafefeaaaafefe0fff0fff0ff00ff000f0f0f000f0f0f0fffffffffffff0f0f5f5f5f5f5c4f5c455550000555500003333020233330202cfcfcfcfcfcfcfcc0000000000ff00f0ffffffffffffccccf5f5c4c4f5f5c4c4ccddccccccddccccababaaaaababaaaa0f0c0f0c0f0c0f0cffff0000fffff0f0fffcfffcfffcfffcf0f0fffaf0f0fffaf0f00000f0f00000ccccfcfcccccfcfcaa8aaa8aaa8aaa8a00aa00aa00aa00aa0000fff00000fff0ffffffff00300030fffffff0fffffff0ffffceceffffcece33330000333300003330333033303330ffffffaaffffffaaff0fcc0cff0fcc0cff03ff00ff03ff00ff00fffcff00fffcf0f5f0f0f0f5f0f0ffccccccffccccccf0a0ffaaf0a0ffaa3333333333023302ff00fff0ff00fff000000000fffff0f0aaaaaaaaaa0aaa0a0f0a0f0a0f0a0f0affffffccffffffcc8a8a8a8a8a888a8800000000ffffccccffffffff00003030ff30ff30ff30ff30ff00ff00fff0fff0fc00fcfcfc00fcfc0a0a2a2a0a0a2a2affff0030ffff0030f0f0f0f0fffff0f000000000ffff0000ff0fff00ff0fff00afafaaaaafafaaaaffffffffff0aff0aff00ff30ff00ff300f0f0f0f0f0f0f000f0f0f0f0f0c0f0caaaaaaaaaa88aa880f0f0f0f0ff00ff000ff00ff00f000f0cfcfcfcf00000000cfcfcccccfcfccccaaaaaaaa0a0a0a0a0055000000550000ccccccccffffccccc0c0c0c0c0ccc0cc0000303000003030ffffffff0a0a0a0a0303000003030000fff00000fff00000ff000000ff000000fafafafafaf8faf8f0fff0f0f0fff0f0f0f00000f0ff000033333030333330300000ffaa0000ffaaffffffffff30ff30ccfcccfcccfcccfcff0fff0fff00ff00ffff3030ffff3030f5f5f5f5f500f500000f0000000f0000ffffffffccccccccaaaa0a0aaaaa0a0afffffcfcfffffcfcf0c0f0c0f0c0f0c0ccccccccccfcccfc00ff00cc00ff00cc0a0a0a0a0aaa0aaa003000300030003000fc00fc00fc00fc0000000000f000f0ccffccccccffccccffff0000ffff00f00000ffff0000ff00ffffffffffccffcc00000000f0f0f0f000ff00ff000000000000fcfc0000fcfcffaa0000ffaa0000f0f0c0c0f0f0c0c000ff00f000ff00f0fffffffffff0fff0fcfc0000fcfc0000ffffff00ffffff00ffffcfcfffffcf00cececececececece3333333333003300ff0aff0aff0aff0affffffffffffff00fffffffff0f0f0f0ffff0a0affff0a0aaa0aaa0aaa0aaa0aff0f0000ff0f00000f0f0c0c0f0f0c0cffffffffffff0000ffffffff30303030ffcfffcfff00ff00ffff00f0ffff00f0fafafafafafafafaf0f0f0f0f000f000ffff0f0fffff0f008a8a8a8a8a8a8a8a0000f0f00000f0f00f0f00000f0f0000fff0fff0fff0fff0cfcfcfcfcf00cf00cfcfcfcfcfcccfccffccffccffccffcc00ff000000ff0000fffff0f0fffff0f00f0f0f0f0f000f00ffaaffaaffaaffaa00f000f000f000f03030303030303030fcfcfcfcfcfcfcfcffffccccffffcccc0a0a0a0a0a0a0a0affffffffff00ff00ffffffff00000000aaaaaaaaaaaaaaaaff00ff00ff00ff00ccccccccccccccccffff0000ffff0000f0f0f0f0f0f0f0f0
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
def s0_T : Nat := 3327647950551526958
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32]
def s0_QM : List Nat := [1,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 := dS 4 [0x4203]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s0_P 0 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 9114861777597660798
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16,32,64]
def s1_QM : List Nat := [1,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 6 2 4 1365 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,5,10]]
def s1_d_2 := dS 100 [0xe820315d2033b2f203eb2f203449d1831b2f4034ed2f0341c2f034e9035ad21934fb2f2342de2f342dd2f3426ae3a7eb9e03]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s1_P 0 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 15 = s1_d_2.length := by decide +kernel
def s1_d_3 := dS 80 [0x284204c0e4204420184449d20497e4204742044201945ad4204ca2f420455d420442b9e04a7e4204]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 15) (nx := s1_x_2) (dH s1_P 0 18 [0xdddd2ddddd1ddddd0d]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 12 = s1_d_3.length := by decide +kernel
def s1_d_4 := dS 4 [0x4203]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 12) (nx := s1_x_3) (dH s1_P 0 12 [0xdddddddddddd]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 12442509728149187756
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32,128]
def s2_QM : List Nat := [1,2,16,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 := dS 4 [0x4203]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s2_P 0 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 211109453807616750
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32,64,128,512]
def s3_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 := dS 5 [0x42034]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s3_P 0 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 264027556895392682
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(1085102592571150095,3,[0,3,1],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,32,128,256,512]
def s4_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_3 := dS 5 [0x42034]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s4_P 1 1 [0x0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 772942080207620794
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,3,4,5,7,9,11],[0,2,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,8,16,32,128,512,2048]
def s5_QM : List Nat := [1,4,64,256,1024,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_3 := dS 5 [0x42034]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s5_P 0 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 787579002338282222
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32,64,128,512,2048]
def s6_QM : List Nat := [1,16,256,1024,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3 := dS 5 [0x42034]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s6_P 0 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 792082670686178046
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,4,5,6,7,9,11],[0,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,16,32,64,128,512,2048]
def s7_QM : List Nat := [1,256,1024,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 := dS 5 [0x42034]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s7_P 0 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 2305315235579174910
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(3689348814741910323,5,[0,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,12],[0,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,4096]
def s8_QM : List Nat := [1,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 15 12 4 16 18764998447377 281474976710655 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_5 := dS 5 [0x42034]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s8_P 1 1 [0xdee]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 3381129012182789868
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,5,6,7,9,10,11,13],[0,1,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,8,32,64,128,512,1024,2048,8192]
def s9_QM : List Nat := [1,2,16,256,4096,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_5 := dS 5 [0x42034]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s9_P 1 1 [0xaee]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 3385632680530685692
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,4,5,6,7,9,10,11,13],[0,1,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,8192]
def s10_QM : List Nat := [1,2,256,4096,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_5 := dS 5 [0x42034]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s10_P 1 1 [0xcee]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 4611193429701836798
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,12,13],[0,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,4096,8192]
def s11_QM : List Nat := [1,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 7 13 3 8 78536544841 549755813887 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_5 := dS 5 [0x42034]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s11_P 1 1 [0xeee]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 12316407014408104684
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s12_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 := dS 5 [0x42034]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s12_P 0 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 16918030148870662856
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s13_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 := dS 5 [0x42034]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s13_P 0 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 2870524213080762
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,3,11),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (281470681808895,4,[0,2,3,1],false) := mkSlice (w := 0) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (12297829382473034410,4,[4,3,1,2],true) := mkSlice (w := 1) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (14355442858917939,3,[0,2,4],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(281470681808895,4,[0,2,3,1],false),(71777214294589695,4,[0,1,2,4],false),(3689348814741910323,4,[0,2,3,4],false),(12297829382473034410,4,[4,3,1,2],true),(14355442858917939,3,[0,2,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_4
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,4,5,7,9,12,13,17,19],[0,2,6,8,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,16,32,128,512,4096,8192,131072,524288]
def s14_QM : List Nat := [1,4,64,256,1024,2048,16384,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 5 5 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[4,3,0,2,7,6,1,5,9,11,12,13,16,20,21]]
def s14_d_3 := dS 54 [0x72f0108440ae308440213f14bcd32d008432d25ae1432d40b23f4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s14_P 5 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 6 = s14_d_3.length := by decide +kernel
def s14_d_4 := dS 181 [0x22d42035d1d403151b401085400be1085403080a5d84030851b42015420c0d15e820315bcd403085420ae315425ae315efd32d401532d401085bcd32d201532d44c2f01532d419e015419e0315e7e40108532d7201532d55d2015]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 6) (nx := s14_x_3) (dH s14_P 5 10 [0xd48d54dddd]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 21 = s14_d_4.length := by decide +kernel
def s14_d_5 := dS 138 [0x420310a6d842031642031686384203164203b816efd403154031085420310862842031642018316bcd42031632d4201532d420316e7e4201574203165ad42031655d420316]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 21) (nx := s14_x_4) (dH s14_P 5 52 [0x4a3ad2d01a022e0dd2dd22a20a4d0e0dd1d9ddddd15171dd1e0d0d0010dd]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
theorem s14_n_5 : 17 = s14_d_5.length := by decide +kernel
def s14_d_6 := dS 6 [0x420315]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 17) (nx := s14_x_5) (dH s14_P 5 41 [0x20d22dd20dd02d0dd2e0d3d31d121dd1d61d1d3d13]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 7 := lowSearch s14_B s14_l_6 (by decide +kernel)

def s15_T : Nat := 243194371344695294
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (71777214294589695,6,[1,0,2,4],false) := mkSlice (w := 0) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (14355442858917939,5,[0,2,4],false) := mkSlice (w := 0) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (361700864190383365,5,[1,3,4],false) := mkSlice (w := 0) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (1229782938247303441,5,[2,3,4],false) := mkSlice (w := 0) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (18446462603027742720,4,[3,2,0,1],true) := mkSlice (w := 16) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SliceProp true s15_R s15_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SliceProp true s15_R s15_T (3689348814741910323,6,[3,0,2,4],false) := mkSlice (w := 0) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_7 : SliceProp true s15_R s15_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s15_B s8_B s8_L (by decide +kernel)
def s15_Z : List SliceD := [(71777214294589695,6,[1,0,2,4],false),(14355442858917939,5,[0,2,4],false),(361700864190383365,5,[1,3,4],false),(1229782938247303441,5,[2,3,4],false),(18446462603027742720,4,[3,2,0,1],true),(1085102592571150095,6,[0,1,3,4],false),(3689348814741910323,6,[3,0,2,4],false),(6148914691236517205,6,[1,2,3,4],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_7
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(1,1,3)]),(0,[(3,1,3)]),(5,[(1,1,3)]),(5,[(3,1,3)]),(0,[(1,2,3)]),(1,[(1,1,2)]),(6,[(3,2,3)]),(0,[(3,2,3)]),(1,[(3,1,2)]),(5,[(1,2,3)]),(2,[(1,1,2)]),(7,[(3,2,3)]),(5,[(3,2,3)]),(2,[(3,1,2)]),(7,[(0,2,3)]),(1,[(0,0,2)]),(2,[(0,1,2)]),(1,[(1,0,2)]),(7,[(2,2,3)]),(1,[(2,0,2)]),(2,[(2,1,2)]),(1,[(3,0,2)]),(0,[(1,1,2)]),(6,[(1,0,1),(1,2,4)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(6,[(0,2,3)]),(2,[(0,0,2)]),(1,[(0,1,2)]),(2,[(1,0,2)]),(6,[(2,2,3)]),(2,[(2,0,2)]),(1,[(2,1,2)]),(2,[(3,0,2)]),(5,[(1,1,2)]),(7,[(1,0,1),(1,2,4)]),(2,[(1,0,1)]),(2,[(2,0,1)]),(6,[(3,2,3),(1,1,4)]),(0,[(3,2,3),(1,1,4)]),(7,[(3,2,3),(1,0,4)]),(5,[(3,2,3),(1,1,4)]),(0,[(0,1,3),(1,1,3)]),(1,[(0,0,2),(1,0,2)]),(7,[(0,2,3),(1,2,3)]),(3,[(2,1,2)]),(2,[(3,1,2),(1,0,3)]),(1,[(3,0,2),(1,1,3)]),(0,[(1,0,2),(3,1,4)]),(5,[(1,0,2),(3,1,4)]),(0,[(3,2,3),(2,1,4)]),(1,[(2,0,2),(1,1,3)]),(1,[(2,0,2),(2,1,3)]),(1,[(3,0,2),(2,1,3)]),(5,[(0,1,3),(1,1,3)]),(2,[(0,0,2),(1,0,2)]),(6,[(0,2,3),(1,2,3)]),(3,[(2,0,2)]),(1,[(3,1,2),(1,0,3)]),(2,[(3,0,2),(1,1,3)]),(2,[(2,0,2),(1,1,3)]),(2,[(2,0,2),(2,1,3)]),(2,[(3,0,2),(2,1,3)]),(5,[(3,2,3),(2,1,4)]),(0,[(0,2,3),(1,2,3)]),(5,[(0,2,3),(1,2,3)]),(2,[(2,1,2),(1,0,3)]),(0,[(1,0,2),(0,1,2)]),(0,[(1,0,2),(3,2,3),(2,1,5)]),(5,[(1,0,2),(3,2,3),(2,1,5)]),(2,[(0,1,2),(1,1,2)]),(1,[(3,1,2),(2,0,3)]),(1,[(2,1,2),(1,0,3)]),(1,[(0,1,2),(1,1,2)]),(2,[(3,1,2),(2,0,3)]),(1,[(1,0,1),(0,0,1)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,22,24,25],[0,21,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,4194304,16777216,33554432]
def s15_QM : List Nat := [1,2097152,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 81 81 511 23 9 512 (ofL [18049651735527937,144397213884223496,2256206466940992,262657]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[2,1,13,18,3,4,10,15,21,33,25,37,32,20,36,34],[24,6,26,38,5,22,8,51,48,60,7,52,44,30,42,64],[16,63,43,45,41,65,71,77,88,29,49,56,61,75,108,110],[55,78,87,98,103,109,19,35,46,76,79,83,85,90,91,133],[143,343,95,113,151,154,171,11,12,17,50,62,68,84,86,89],[92,114,115,117,120,121,130,140,142,147,160,167,203,233,234,242],[339,344,359,70,74,81,82,94,99,100,104,107,112,116,122,123],[126,132,136,137,139,144,149,161,162,165,166,168,169,176,197,222],[227,291,301,335,351,364,31,69,73,93,97,101,111,118,124,127],[134,135,138,141,145,146,152,155,159,170,172,178,180,189,190,193],[196,198,202,232,246,253,257,271,296,299,303,323,337,357,366,378],[382,411,420,23,96,106,119,125,128,129,131,150,157,163,164,177],[179,182,184,185,186,187,188,205,206,209,223,229,230,241,251,256],[260,261,262,263,265,284,285,286,293,297,300,304,305,310,311,313],[317,320,321,322,329,333,336,353,358,360,363,373,379,387,407,409],[414,425,431,28,53,54,57,66,105,148,158,174,175,181,183,191],[192,214,215,218,220,221,228,236,237,239,240,243,244,245,249,264],[266,267,270,272,273,276,277,280,281,282,283,288,292,294,302,306],[307,319,328,331,332,338,345,346,347,355,356,361,362,365,369,372],[380,381,383,384,385,386,388,389,390,404]]
def s15_d_1 := dS 6 [0xaf2f12]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_1 : LevelN true s15_T 1 s15_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s15_P 81 0 []) s15_cfg (LevelN_nil true s15_T 0) rfl rfl (by decide +kernel)
def s15_x_1 := toC16 s15_d_1
theorem s15_n_1 : 1 = s15_d_1.length := by decide +kernel
def s15_d_2 := dS 76 [0x61da0d13ead483c37bebd48345e1848318fad3c37b183cd335e1848318313f6fd3bf2f485fd3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 1) (nx := s15_x_1) (dH s15_P 81 1 [0xd]) s15_cfg s15_l_1 s15_n_1 rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
theorem s15_n_2 : 9 = s15_d_2.length := by decide +kernel
def s15_d_3 := dS 906 [0x44d4a0d1418fad7ce141867d6ce14401a503f4db2f01a342b2fa0d314b6e418fed4c841a91d4c873d1a344a0d50d14ea41a50d418d1850d1440d78d1a3405d1833c41882eb814418a1d3c4b2d1833c435e4183456d41ab8418ebeb8143c2f067d14401a403f4cb2f01a34ead488ce1498d485ce142ae2f35a44d2f035a4e5e29ed48478272d5a47883d05a4ca0a9d5a417d0c4814261d0c143a261d1411d20c5a435d0483c4281d483c4c2d0483c445e20484f9d25ab8452e48b814eae48b814f9d1835a4780ebd484982f0a0d140a0d67d14780183cd4022e67d1456d01a484d9e1836fd4022e485fd4ea042e14ea072e48462d182cd484c8ebd3484c8a0d4814c81833cd4eac81a4847861d1814ea61d1814892f61d31461d98d31411d32e3147811d185a411da0d481411d183e2e4ea11d99d14dbd182c4847b1804d147bb3d48147b18483c418483c02d49c18483c432e48b814ead48b814db7b18484ebd48b81498d48b81418483cc1d47b185a484185ab8c1d44c18483c442e18b81418fadb8146a7b18484183cdb8141867db81418483c4b47b1a184841a48b84b41872e48b841848b86fd41848e2eb841848b85fd499db84fd145ad98d31429e2f35a43d2f035a4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 9) (nx := s15_x_2) (dH s15_P 81 59 [0x7bdb00fe3c02fe02fe01fedbdacb7cebeb14fe8cdb13fedb2cfe2bfe18c15fe13fedcb03c3c7b7cda13c7c0ebd8c14fedcbd3c3c102fed13fe01feddbd7c7cdd050fcb]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 98 = s15_d_3.length := by decide +kernel
def s15_d_4_0 := dS 1468 [0xdbc8248b85c825a48b85261d48b815c8261db815c8204db8159c11d2b81511d25ab8152dbd48b815d0e248b815032e348150ead3481581d18348150ebd34815098d3481572d1834815f9d183481501835ac1d5db78018485780185a4850a0d48140a0d184815780a0d4815780b3d48157b78184815042e183150183fad15018a1d48156a7801848501833cd15018367d1501891d481556d01848157801a1848501a3484b501872e34850183486fd5018348e2e50183485fd5099d34fd15ea4c04815ea01a4815ea70e04815ea099d48150182cd481560e0184815dbc8183485c81835a48578c81848156ac8183485c81a183485eac818481561d1831461d1834815c861d18315c818304d157bc81848159c11d1831511d1835a157811d18481550e11d1831511d99d18315ea11d184815dbd1834815d0e18348157b1848147b1848b81522d1848b8151848b8102d518483c1418483cb8159c1848b815db1848b8151848b81c1d5185a48b8154c1848b8156a1848b8151848b814b51a1848b81570e1848b81550e1848b8151848b84fd1599d1848b815481dead3154c2d81d315592f472d315472d98d315272d34815ea2f272d31576e403154098d31597e83d0315db4281d35db4c2d0354281d35a54c2d035a54bd4203578281d481578c2d04815db2074d4852074d5a485e62f2035a5dbd4d20485d4d205a485d4d59d04815,0xdb20304d52035a04d57b261d015c820c48152d2f034815db3a204853a205a4853a37d048153ac824815261d316857811d205a511d20c481511d235a6853a11d2481520dbd2c4850eae34815ac2f0348152035a63e5202c4863e50d2f034815ec2f0348152035a7de5f4e78204857820489ce578205a77d5c8235a77d5261d377d157b2004d157b20c48157b35d0481535d048b8156ed048b8157b20483c520483c02d59c20483c5281d48b815c2d048b815db7b20485272d48b81583d048b81520483cc1d5f9d248b8157b205a485205ab8c1d522dc8248b85c82483cb85]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4_0 : LevelN true s15_T 4 s15_d_4_0 := levelStep_fast (nl := 98) (nx := s15_x_3) (dH s15_P 81 282 [0x5bfe2bfcd15afed18fe3bfed052fe39fecb5c3c3c7bbc4dfe3bc06feda106fe614c3c4dfed31fe7bfe01efe59fed30fed30feac1dfe0a51fe10fe51fed0c2ffe3afe2efe0cd9c88d0d33febefe30fe757fe54fe066fcb51fe0a0a38fe3d9cacd18fe2efedd35fe2afe17fe0e2afe0e1a112afe1abcbc93155fe7afe08fe62dfe37fed34fe4ffed16fe1a1a1cfe203fed15fe36feebd8c09fe14fed02fe13fed61bfedfb32fed61a1aacd2efe1afed22dfed1bfe03fed7cfe1d4efed4efe4efe1e0add004efe0a5c5c882d718fedd0dab32fed0d70a0aac2efe2dfe03fe84c0e3d00e2d14c77660e899231fe24c7bfe2ffe0a850fe04fe1a9ddd77ddd0a88dd33d9c7dd88d66ddd1a99dd22d15fe6dd99bbfeddfbfbbafeddabab4abfb13fed0048fcbd1b10cdd1]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_1 := dS 1481 [0x815784a0db815784b3db8154c41833c5418a1db815b2d183b8156a7b418356a78418b8541891db81573d183b81541833c4b556d418b8157b41a18357841a18b8541a3b84b5ea4c4b815ea41ab8154182cdb81560e418b81520a1dfad15b2d20a1d1531e4091d15401891d15f62f2091d152091d67d1576d73d031575e2031520367d156a420a1d56ab2d20354201aa1d5b2d201a35d9d42035c8418a1d15c8b2d183156a4a3d18354a3d1a1835882f401a356a69418356941a18356939d1831587e59d03159c59d031523d59d0315d4d2074d15281d488ce1581dead34815281d74d4815672fc2d04815692f034815c2d074d4815c2de9e34815c2d81d34815db281d3485dbc2d034859c272d315272d485ce1572d98d34815272da9d48159c83d0315c62f83d031583dd9e031576e03481583d0a9d481583d9ed3481583d72d348154bd203c1d54bd2035a5d4d205ac1d5f9d2035a54bd203154bd203485281d35a485c2d035a485272d35a1583d035a15db7829ed485db78272d485db7883d0485dbe5e2048578272d48157883d04815db78205a57820a9d5a578205ac1d57835d04815db200c485200c5a48500cb3d4815db78ca048578ca05a4857817d04815ca0a9d48157bca04815ca00c481578261d015261d72d3155bd261d015261d18315792f61d031561d052e315052e34815782004d1518d2004d155bd2004d15,0x183ebe158b2f018315401a34cd5462d1834cd5ab2f0183159b2f01831540a0d82d15401a3f3e578401a82d5c84a0d3156ac8418fed56ac841891d56ac873d18356ab6e41835c841891d15c873d183156ac841a35eac841a3520ec841835c84183ace5c841a382d5c84b3d315c805d183157841850d156a418350d541a18350d5ea41850d1518350d04d15c8478d1a35c841a34b56ac840d1835c840d1a183518dc8183157b40d1831540d18350d1540d78d183157b41850d157b4b3d3157b05d1831505d183b81581e183b8157b41833c541833c02d522d78418b85784183cb854a0d18b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4_1 : LevelN true s15_T 4 s15_d_4_1 := levelStep_fast (nl := 98) (nx := s15_x_3) (dH s15_P 147 158 [0x5efedb35fe42fedbdfe60fe0cfe5ffedfa0cfebb5ffe4addfa1bfe41feda0d41fed021fe5c40fefa40fe21fe05c88b80dd5c29fe2bc7c7cda5c3ffe7b03ffe704c29fe7cd31fe9d50fe183fe3efed08fed08fe2dfe3dfe91a16fe11fe16fed2c04fe20fe03fed2c15fe1ddbd5b0d2cd0daeada135dfed0a0a0bfe19fed1ecb0cddea3afe38fe81fe3cfebcfe0afe81fe3cfeead81fe1c3cfe6addeabffeea13bfe11ffebcbffe1ffe1dbc9da91d1afe5bfefc0a19fe3efc19fecb58fe7b7b]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_2 := dS 736 [0x17d68e031568eca03154caee2f31505dca031517d40c3154ca81d31578cbd201540dca031518d29e031540d29e031540d20e03f1540d35d031518d2050d1540d20a1d15c8437d31505d35d031522d435d03522d05d2035435d033c505d2033c5862f42035d6e39d03154c39d0315e1d39d0315694a3d31540a0d4815582f0a0d3150a0d82e31574a0d31501882e31517d4b3d3157b4a0d31540a0d10a5bb2f01831544dcbd183157844d41815418a1d7ce15018a1dfad154a3d18a1d15272f018315492fb2d18315b2d0bae1815b2d018a1d15b2da3d183156a40b3d356a44d418356a4018a1d56ab2d018354c4091d1540a0d91d1541891d6ce1501891d67d15478d1891d154c73d0315682f73d031573d022e31575e01831573d018fed1573d01891d1573d78d18315401ab3d3544d41a183556d401a35d9d4034b5d9d401a356941a34b5d9d40315d9d401835401a18a1d5b2d01a1835401a91d1573d01a315ea44d41815ea401a0a5462d1832cd5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4_2 : LevelN true s15_T 4 s15_d_4_2 := levelStep_fast (nl := 98) (nx := s15_x_3) (dH s15_P 174 45 [0x1ffe21fe7c06fe3ffe3c7bfa7b02e00fe05fedb00fe84feda42feda00fe61fe0d285fed1a1a05fe1a43fe05fed1edb20fe1cfed2cdfa0cfe5ffe17dfe]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4 : List (List Nat) := (s15_d_4_0 ++ (s15_d_4_1 ++ s15_d_4_2))
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := (LevelN_append s15_l_4_0 (LevelN_append s15_l_4_1 s15_l_4_2))
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 375 = s15_d_4.length := by decide +kernel
def s15_d_5_0 := dS 1507 [0x9d48167820481c1d67b78204816200c481578200c481678ca04815dbc8203486c82035a48678c8204816261d0315261d034816c8261d031620304d152034804d16c820304d167bc8204816d62f2034816203413f4816db203486862035a486863a2048153a204816867820481686c8234816869c11d2031611d2035a167811d20481611d2348168620dbd34816852f203481620348163e6d0e2034816662f2034816f4e20348162034817de6203489ce169c20377d162035a77d1678204877d16c8234877d1611d234877d167b2048157b2048b81622d2048b8162048b8102d620483c1520483cb8169c2048b816db2048b8162048b81c1d6205a48b816c8248b81511d248b8159c01834816db018348160183481c1d601835a48167801848154c018348166a0183481601834814b601a183481670e0183481650e018348160183484fd16099d1834816ea0184815c8183481511d18348151848b8149c42074d164281d3159c4281d3164c2d03159c4c2d03169c6ad203164281d348164c2d0348164272d315483d0315db9c420364272d34816483d0348169c42035a642035ac1d6db78420486784205a486784ca048169c78204816786ad204816db23d20348623d2035a4867823d2048162074d481523d2074d48169c203114d6db2034814d62035a14d52035a114d62035a4814d6d4d204815d4d2048114d6782048114d6,0x401a183086694183156941831086c84183108623d4ca031623d4281d31623d4c2d031623d6ad203167842074d1620374d1c1d6459d0315d4d459d03169cd4d20316459d03114d64ca03114d6d4d23d2031620374d114d69c2074d48169c2e9e34816281d348152081d348169c281d34816c2d0348159cc2d034816db9c20316db9c203486db20a9d4816db29ed34816272d348152072d34816db272d3481683d034815db83d0348169c2031c1d6db20348c1d6d4d20481c1d6f9d20348162035ac1d52035a1c1d62035a48c1d69c2035a486db2035a1620348d13f16db7820485db7820481678205a48578205a48167820a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_0 : LevelN true s15_T 5 s15_d_5_0 := levelStep_fast (nl := 375) (nx := s15_x_4) (dH s15_P 81 931 [0x80feccfe6ccbfe792fe7d2bd377d2b770dd362fe1cfe0a22fe2b7ffed22fe88d22771b1bd880e1f0a0a8ffe0e0fc9fedd45fe30d9f0e311e31e6d145fe6686d0d86fe7efe77cafec9fe61fe55fe0d5f0d36fed3b00dd1bd7785fe1b1bd34fe889c1d0d33d43fe1bfe0a88771b1bd0d0f0a0e89c1d8ffe370cff8800d0a8efe8dfe0ddd0e3fbd09cd0e065fe8cfe221afe32867fe0e3d33d0e2d167fe7cfe7766d8afe53fe0e80e9d244fe219fe267fe66fe64fe0a0e85e933fe89dd89fe9918fed86fe17fe0e7d1dd0a88fe09fe0e8d1d33d8bfe7d032fedd88c4fe61fe43fe052fedddd0011ddd43fe22dd00dd1e03b3b7efe17fe7dd0d21fe3afe0a09fe88dd0d41fe3d7732fed40fe8858fe55fe1bfe052fedd82fe5cfe39fe336fe31e100dddd1dfe1afe3d335afe5cdd1d6d1a38febcdd1d99d10afe624cdd3bfe1dfe157fe31fe9906febbfe7bfedd10fbbafe7dfebefeddabab14b5bfefb3bab30fed1efe0154feac10dddd56fe4b35fe4b11dd004e1ddd200ddd200dddd1bfe1afe2d1e2ddd3b00ddd3bdd2e01e3bdddddddddd3e0dddd3e1dddd0c0c1bd1b1b04fe01b51fedada8a8a03fedad1ea334ffe04fe316fe03fe9b55dd50a0add0a55dd556a6ad10fedd15fe0a10fe0c0cddead0c9b19b38a3a3d1d0ba14feeaea02fe10e4dd3e711770e801fe883deaea1e8eaea88302ff2cfedd3312e30ebad1baba84,0x3bf6efedd2200e22e5ad05a5a940e047fedadae2fe9bbabadadadba2bfe19efebadea47fe33e2fe47fed00d02fe77e1fe8a9cfe771b03af9bfedffe99feeb1b31b1bd0e1bd771b0c3f1c1fe1b0adf99fed01be0fedefe98fe8c8a9b8a8a0c2fd8adc1fe98feddd10a3ddfedbfe9afe14feddd5fe6a0e8dcfe4d9fe103f881cbcfe6dfed97fe0fff1c0e0acffe1cd0e1cd6c6c0e0a1cc6fe10cfe1c5ffe102f97fe1cd01cd8fed96fe0fef6a10fe10fedd6ac5fe10fe6ad0cfe6cfe96fe6addd1eaea701feeaea01fed7febabad6fe63fe42fe733dddea0cead8ffeea8bfe2eea41fed94feead2cfe0ceaea02fedd6bfeea88dd886a21fe65fed4fe6a6afe3a6bfedd6adaad6bfe6a3d1daa6a6bfecafe8efe0e3a40fe0fcf94fe118cfe0f8f3ad3fed94fe80e3ad6a6a344d1fe6ad0ba3dfe68fe225fe9323fe1ddd10e346fe30dbf368fe20e6d13313efe68fe693feddd3efe11d9bdd0e188fe3afe92fe65fe08dfec4fe58fe91fe08cfe39fed0fe23fe46fe0e2d6c0acbfe0e6c0a6c2e0add6c0a0a05fe0addd0a0ccf87fe889c37fe1dc3fe]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_1 := dS 1476 [0xf401831640cf2f1831644d41831544d418310a64c40bae18164018a1d1540183a1d164c4018a1d164c4a3d18316b2d0183154cb2d0183166a784018366a401830a66a4c403166a4c4018366a4018fed16401891d154018391d166a401891d166a478d1831673d0183156a73d01831656d40183164c40314b66a401834b669418314b678401a1836401a1830a6401a34b5401a314b6401a1834b64c401a183640183e13f166a401a316ea401810a6ea4c40316ea401a316401832cd16d4e40183164018314cd660e4018316562f401831620e4018316401831f3e640183ace1678401882d164c40382d16401a382d16ea401882d1678c8418316c8418310a66ac8418356ac8418316c841a1835c841a18316eac8418316c8418382d167bc8418316418350d15c8418350d16c8478d18316c8418314b6c840d183157b4183157b4183b81622d4183b8164183b8102d641833c1541833cb81678418b8154c4183b8166a4183b8164183b814b641a183b816ea418b815420a1d154c420a1d164c42a3d3164c4bc0316b2d203154cb2d2031642018a1d16b2d201831642091d1573d203156a4c420364201891d1673d20183164c4201a364201a34b66ac8421836c8421a18364cc8418316c84bc18316c840d2183166ae1d401836e1d401a1836c8e1d4183164a3d18315e1d4a3d183164c40310866a40183086401a3085401a31086,0xc8eb423167b42050d167b420c316435d03157b435d031605d203157b05d20316435d03b81605d203b81646ed031581e2031522d7b4203646ed03b81681e203b8167b42033c642033c02d622d78420b86784203cb8678420cb816784ca0b81622dc8423b86c84233cb8678c842b816c84250db816c840d23b816e1d40d20316e1d420a1d16e1d4bc0316e1db2d20316c842a3d31640a3d314b64c694031639d203156939d2031639d203108640d203108669e1d4031640a3d3108640a0d31540a0d183167840a0d31640b3d3154018b3d3167840b3d3167b7841831678401810a6782]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_1 : LevelN true s15_T 5 s15_d_5_1 := levelStep_fast (nl := 375) (nx := s15_x_4) (dH s15_P 298 780 [0x72fbb99bdfe18efdfafe1ad74febbbbd1abbbbdbbbb0e1a99bb147f05dfebb0bfef4fe1fafebb193fbb18df4a1d94a4a18cfdf9feddf3fe4a4a146f11fe11fed5dfe11fe4a170fddf9fe4ad0189f144f099f622fafa69ffefafa9ffefefe5a5af5fea9fe5cfed171feb1fe76feddb1fedddfafaa8fe2c1efa0afefafad4afefad6efe2cdfafa6ffed994bfefad99d76fed5ba7fe5afe66db0fee7fe3bfe75fe15bd6613ef0d59fea5fe044d1d22da6fe1dfe1a995b660d1af2fea5fe0e90db1fe62f1fe99f5fe1a5fed11dd1a1aaffe0e139fe73fe3d28fe33974a38feaafef0fe4a15efdd2a4bfe4ad5ad4bfe4a2d0d5ab0feaffe4a4bfe2a57fe2a2a71feeffe160f4afe0e2a15dfd4afe90e2ad56fe162f4b11ddd0e2ab7ffe27fe3eefe82d0d00d227fe2dd11d20e7d02201cfe27fe7edfed4a4a244ecfe4ad15addd1cfe00ddd8b0e0aafe71fe221afe23826fe2d0e2d10e3d026fe7cfe7660d72fe53fe0e8990d2ebfe319fe226fe1e9eafe145f1a93e833fe98ddacfe8818fedde8fea9fe1100ddda6fe33da7fe5c0e6d0ddd1abc0e9d0d22dd1a8fe64cddde7fe99a6fe131fedd11dd1e14b4b0e5bda2fe15b13bf2c2cfa229a9a7b7ba1fe7bd0e6fea2fe2e5fea1fe8b1e5d1a1addd1e5d11fe4a4adddd70fe1a11fed2c2cfadd2c29a2a2d0d15a8b8b0a0fefafa6ffe00e4dd5e6000e99ffe1e92dfafa99fafa992,0x27fe22fe29fe2207fe68fe4dfe33dada2207fe0c9f1b5f1da1b8f332b2b156f22fe1b4f7bd01b7f1b5f60c8f1b6f1b4f155f71e51e1a0e52e0add1b3f10c7f154f026fe67fe29fe29fe4dfedddebfe44fe72feacfeabfeabfeda8afe89fe5562fe62fe2b0e0b8fe1b1ffa2b8fe01b0f0e7b5a5a7b7bd5a127fd5a5a1b0fb8fed00d1a1a7f1a196f173f12fe0e1a0e12fe2e1a3ffe1adddd12fe1a176fbb49fe9984fe0d14ef183fe1a7f61a8f12fe77fe628feda66d266dada177fe18bf2abfe3efe1a07feec3dfed07fe973fe13378fe0d15b60d9978fe219af18aff8fe0e202e20e7d0d7765b6043fb6feb5feb3fee4fe5b5bd25b5bd5b5b665be9fe05efe5bc0feb3fe11a1f5b19df6ffe6d9a9a19cf198ffbfe48fe9a9a14af8b8bd5efed9afbfeddd0e8fe82fedaafe11ad11ab4fe2192ffdfeda0fedfcfe1]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_2 := dS 508 [0x78435d03167805d20316400cb3d31617d4031517d4ca03164ca0b3d3164ca01931687e4ca03164cafd2f0316784ca0101d67817d403167b4ca03164ca00c3169c4ca0316784281d316784c2d031646adca0316784ca010a6cbd2031544dcbd203167844d42016cbd20310a67851e42016c84ca0316c8420c316c8435d0316c805d203167842050d1620350d04d16c8420a1d16c8b2d203167840d2031640d20310a640d203881618d2031518d40d2031640d20304d16d6e40d2031640d20e2f031618dc820316c840d231e23f67b40d2031640d20350d164c40d2031640d2bc0316437d03153a437d0316437d0316864ca0316863ac842316c840d231686]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5_2 : LevelN true s15_T 5 s15_d_5_2 := levelStep_fast (nl := 375) (nx := s15_x_4) (dH s15_P 441 137 [0xfaf1123fe7b1c4f11c3f07fe0f7f226b7fedadb7fedad1a1ab7fedadad1d2feda1c3f1107fe25fe99dad66d93fe3ada1c2f4eb1bd8c0e11c1f2b772b2b1a5f078fe1c1fd28feda1c0f28fe46fe3328feda1bcfaefe0073fe23fe2201bbf22feadfee4fe5b1baf48fe0023fe8bd33769fe7bd69fe8bd0a0a69fe2b2bd15cf2b1bbf0e0eefe22fe88bd8edfe77d2a2bd41b9fdada0e690fe11b9f45fed0]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5 : List (List Nat) := (s15_d_5_0 ++ (s15_d_5_1 ++ s15_d_5_2))
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := (LevelN_append s15_l_5_0 (LevelN_append s15_l_5_1 s15_l_5_2))
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 351 = s15_d_5.length := by decide +kernel
def s15_d_6 := dS 948 [0x7b784203174200c316784200c3174ca0315784ca03169c7842031746ad203167846ad203177842010a644d42031644d420310a751e42031651e420310a778c8420317c8420310a77bc8420317420350d16c8420350d174cc842031742bc0316c842bc031740d20315c840d203163a4203163a420316877842031687c84231686eb420316eb420316877b4203167b4203b81722d42031622d4203b8174203102d64203b8102d742033c1642033cb81778420b816c8423b816c8e1d420317e1d420316874ce1d420317420a3d316e1d420a3d317694203166942031087c842031087e1d40310867840183164018310a64c40183166a40183164018314b6401a18316ea40183164018382d16c84183154183b8154c4203164c420183176a4203166a42018317420314b642018314b74201a3164201a18317c84218316e1d40183164018310867823d42031723d420310a79c23d420317420374d1623d420374d17d4d420316d4d4203114d7784203114d723d203114d69c2034816db2034816203481c1d62035a481678204815c8203481620348168611d20348162034877d162048b815018348159c4203169c42034817db420316db4203481742031c1d64203481c1d742035a1642035a481778420481623d203481620348114d6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 351) (nx := s15_x_5) (dH s15_P 81 1979 [0xa335efe1ffe7a38fe2e8a1cfe3a64feaa44fe03fe7ad00d0afeddd01e8ad8ad1dd66fe63fe8bfe8afe0e6a0a0a85fe3ffe0a0a6a57fe2e6a7ffeaa66fe3a63fe0e6a0e0d100d0bfeddd01e6ad6ad166fe6a44fe7add65fec6fec5fe01fedaa87feaa77d03cfe0e7aa56fe4eba7efe64fe63feddd7ad6ad89fe88fe0e3a1e83e3a43fe84fec0fe5bfe5cfe0d03a05fe8e3a55fe08fedd87feddc2fe33dfe382fe35afe38e136fe2e10d08fed0e31efeddd32e1d0e1ddd21e020fe003bfe0037fe201e233fe0200ddd0afeddd5cfe11efe2d1e2020fe1e200d0bfe3cfeddddd3e6d60020fe0d0e009cf0e03e600ddd3b0e0d0006fe0e080fe3b01e3b18fe03bdddd8e006fe0e3b1dddddd00dfb2e0d006fe0d3e00efbb9feb9fe01bf00dddddddddd3e0d2e00e1d2e001ee117fe00e1ddddd2e10e0dddddddd1d1e1d2e0d6e0d102e12e3eb7a7a338a8a3a2ffe7d1e3d3d01e8ad8adbabadac2ffe6b0e7d1daa50e6a0a0a6a6a0a0a50e0a6a6a0a0a556a6a6e0ad0a551e6ad6a5579fe79fe0e155d59c4ffe8c79fe1e8d1d0e3a00e5aa551e7ba5517757a55aaaa777a52efe6b7a77a2ffe1e3a7e83e3a1e814fe02fe1ecc3e3a883a3add550fecccc16fe13fe101cccc5d5d33113304fe6b2bfe6b12e33e10e6b50e30e1d16b6bdd0e6b5d5dd7a3e01e41e01e7aaa51e7ad7ad11e01e400eb7a2eaaddddddd3eaadaa7e03e400,0xeddd10ba4fecdfecad1e9ad9ad0dddda3fe48fe1a1ae0fedffe1e4a99fe1a1e4a54fe4a4a0ba3fe11d6efeddd12a48fe0e4a0e1d2e4ad4ad0a3fe4ad147fe1a4fecadde5fea2fea1fe6691fed0bdafe0b0b98fe63e5a35fe5a5add70fe48feddd12af11ffcad1e3fed14addefeddfe1e2a97fe1e96e2a34fe5e2a1ddd119dfe1117f0e4b96fe14b1e119fe10e4bdddd19dfe3e14e4b0ddddd19dfe1dd0e1d0e1116fab3e11eab011028f027fd2d225fedddafedd2dd24e033fe6e026dfeddd21d25fed222e0d0e0ddddddd2e10e0dddd4e1d1e1be017fe14e00e224fe22caca229a9a96afe1e2d2d66d2d1e9ad9ad0d4fe6afe22d665a5ad1a554a0e52e1a1e4a1a1a551e1ad1a554a4a4edc6e4ad4a55d5d2fecffe23fedc1d0e90e2a44d551e6520e5650e60e5a5506625d3fe2ca69926afe1e92a2a992a2a1e969fe0e7f3e95e2a993e2add5d1fe4cfe4cfe0eef92fe0104cfe4cfe5d5d22cefe246fe2e200e25e02e250e2dd0e20e0d05d5d11dca3e11e43e11eca0b51ecadcad01e43e124feca2e0bddddd11dd3e0bd0b113e4114404fe145fe4d090fe10e3553a7a09feeb88d4dd100e7ad7a09fe31e71e8a0e7c7fe1e7d1e703fe7a0e78a8a0515fe109fe7ac7fe5533baba33c8fe0e301feaa0e310e3551e31ebadbad0e8ad1e355c8fe2cfebabadeb0552bfe6a4deb0e0d500444e0ebd008efe8dfe44fe64fe08fe7,0xfe23e75e2dbfe721e70cfed77220573fe113f042fe1b2fe27fdfe25fe295fe9afcfe2a2d4afe0d12204e21e5aadfe0e25a5a95fe0e21e5a0593fe195fe25ab3fed2bd2b5e0effe8becfe8b2b8bd8b7e02bdd0cfed2b1e08bdd8b00f7fe00f0fe00d9fe0d0fed42fe0d002bdd2b0f7fe8bdd8b0e05576fe0e3661e383fe6310e355223e6d6d11e35576fe3efe66d553dfe86d00d5f6fe50e020fe3e0df6feca5566caca669a9a2a2a3e61eca551e9ad551226dfe30e21efe23974fe2d3d1e2d2d11e3d3d0f4fe74fed8fe59fe7766d0d51a0e50e0a1a1a1e0a1a1a551a1a4e0a6e1ad1a551e0ad0a55d54bfeaffe10df1dfe0e80e9d0d0e530e52551e63e76625f3fe3210cf3afe274fe1e93e87e9d7fe895e858fe98dd5b0fe8828fe99d6fe39fe5d5daefe33e19afe3133110e350e3d01d335d5dd200e21e037fe20e00e250e2d0e20dcefe04afe1adfe4d00e2552aca6cfe24fe99dd4d02a2a3e6dca6cfe2607fe3e6d1e6cdfeca0e63e9a150ebf06cfeca07fe552227fe2e291fe5a0e20e5a4e25522d5e5ad5ad05527feccfe024fe44d5546fe4a24fe44d1e1d5446e124fed1149fe171fe134f1121f9cfe0e39afe131e136fe10e30e149feddd9efeddde3fe06dfe3d5e31149fe1d0e1d6efe47feda9fee6fea0fe1dd3e79bfe70e12e71177a8fea7fea4fe70fe6ffee1fe25fecacad5fe29a9a7dfe1e9a2a70fe11d9ef,0xacfec3fe375fe278fe9fffe1d3d0883e6b4fe36675fe21e626fed661e362fe64e315f2fe172fe86fe075fe361a3f1e1198fecf8feec9e1ecdd26fedec0e2f9b0d8f9b3e1ec9bd9bd9bd9b11b6fe11f1fe1dd72fe1161fe17afe0e1b6feecddec0e19b1a2f19ff9b08fe8ad34c3a45fe3d1d01e3882eaa2e31eba90fe3aaaa334c3152dfebad04c31177fe50e149feb5fe53e1d77fe2551e2eafe70e20e74e2551e21e7d7d0d55e9fe77db5fe7a77557a7a778a8a02e7a3e71e8a55d550aefe9cfec2fe1fffe3190f0b4fe2d10e3559bfe9718ffdcfe41fe2b2fe3fefe8d2d0d100e2d2b2]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_x_6 := toC16 s15_d_6
theorem s15_n_6 : 100 = s15_d_6.length := by decide +kernel
def s15_d_7 := dS 121 [0x78420316420310a6c8420316420316864203b816e1d42031642031086c0e4031540183154201831623d4203164203114d632d20315203481542034816]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := levelStep_fast (nl := 100) (nx := s15_x_6) (dH s15_P 81 475 [0xe160fe0e121fe0ffe5dfe0ffe0e106fece137fe1152fe6b30fe6b1e19c101fe11e36b5e160fe10ffe0ffe0afeddd0ffe0ffe3e1d1d0e16b6b04feddd6b6b0e160fe11d3e1dd771ffe57740fe55706ee180fe11dd778c5775c5572e11e700ef1e1d0efed0efe0e00bfe3e01efe0059fe0dfe56fe1e20dfe1e054fe017fe6e050fece00efe0efe0afeddd0efe0efe00bfe00dfe0dfe34feddd0dfe0dfe3e0d0d3e0dd661ffe566d5560bfe00d7e0dd6653fe5661dfe551e6009f04ee07afe7e0ddddddddd2e10e0d2e01e10007ee135fe0101ee04ffe18e01e1dcadca4e105fe9e109fe3e41e17e4ae1caca34fedddcaca105fe6e4ce1dd0b0b53fe50b0bd550b1e105fe11dce132febe41e17e41e19e01e1be405e1d1d1dddd1dd1d5e0d0116e016fe9e01e1dddddddd5e1d2e06e1d0e1d8e11e09e41e107ee0d7ad7a5e05e46e0ac3e02cfe3e08e47a7a04feddd7a7a5e06e4ac1e0ddaaaa8c5aaaad55aade0de43e0ac00d6e02bfe9e01e11e09e17e019e0ddddd2e10e0d0d0d0d00e1d02ee1d11ddddddddd2e102ee003ee13e0d0e4d0e41e1ae08e4]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_x_7 := toC16 s15_d_7
theorem s15_n_7 : 15 = s15_d_7.length := by decide +kernel
def s15_d_8 := dS 6 [0x420315]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_8 : LevelN true s15_T 8 s15_d_8 := levelStep_fast (nl := 15) (nx := s15_x_7) (dH s15_P 81 36 [0xd1d1d0d010d1d4d2e10d4dd4d4d4000fd4dd1e02e4]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 9 := lowSearch s15_B s15_l_8 (by decide +kernel)

def s16_T : Nat := 264304625235722152
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (1085102592571150095,6,[0,3,1,4],false) := mkSlice (w := 0) s16_B s9_B s9_L (by decide +kernel)
def s16_Z : List SliceD := [(1085102592571150095,6,[0,3,1,4],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,5,7,8,9,10,11,12,13,14,15,17,19,21,23,24,25],[0,1,2,4,6,16,18,20,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,32,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,2097152,8388608,16777216,33554432]
def s16_QM : List Nat := [1,2,4,16,64,65536,262144,1048576,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_6 := dS 6 [0x420315]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s16_P 1 1 [0x1fee]) s16_cfg (LevelN_nil true s16_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)

def s17_T : Nat := 264304917293498348
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (1085102592571150095,6,[0,3,1,4],false) := mkSlice (w := 0) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s17_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (723401728380766730,5,[1,3,4],false) := mkSlice (w := 1) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (2459565876494606882,5,[2,3,4],false) := mkSlice (w := 1) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (6148914691236517205,4,[3,1,2,4],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (4222189076152335,3,[0,1,4],false) := mkSlice (w := 0) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (1085086035472220160,3,[0,3,1],false) := mkSlice (w := 16) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_9 : SliceProp true s17_R s17_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_10 : SliceProp true s17_R s17_T (3689292520605548544,3,[0,3,2],false) := mkSlice (w := 16) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_11 : SliceProp true s17_R s17_T (3689348814741910323,6,[0,3,2,4],false) := mkSlice (w := 0) s17_B s9_B s9_L (by decide +kernel)
def s17_Z : List SliceD := [(1085102592571150095,6,[0,3,1,4],false),(12297829382473034410,6,[1,2,3,4],false),(723401728380766730,5,[1,3,4],false),(2459565876494606882,5,[2,3,4],false),(71777214294589695,4,[0,1,2,4],false),(6148914691236517205,4,[3,1,2,4],false),(18446462603027742720,4,[0,1,2,3],false),(4222189076152335,3,[0,1,4],false),(1085086035472220160,3,[0,3,1],false),(3472328296227680304,3,[0,3,4],false),(3689292520605548544,3,[0,3,2],false),(3689348814741910323,6,[0,3,2,4],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_11
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[(0,1,3)]),(0,[(3,1,3)]),(1,[(1,2,3)]),(11,[(3,1,3)]),(1,[(3,2,3)]),(3,[(0,1,2)]),(0,[(3,1,3),(1,2,4)]),(3,[(3,1,2)]),(2,[(3,1,2)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,5,6,7,8,9,10,11,12,13,14,15,17,19,21,23,24,25],[0,1,4,16,18,20,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,2097152,8388608,16777216,33554432]
def s17_QM : List Nat := [1,2,16,65536,262144,1048576,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 20 20 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[3,10,7,2,1,4,14,0,11,12,5,9,13,8,16,6],[17,22,23,15,18,19,21]]
def s17_d_4 := dS 46 [0x4cab3d3154ca0c31532d20c31532dca031532d992f2315]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s17_P 20 0 []) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 5 = s17_d_4.length := by decide +kernel
def s17_d_5 := dS 111 [0x420c31578420c3164ca0315784ca031642d1e3154cc2f03155b2f20315172f2031532d782031632d20310a632d203113f1632d2031323f6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 5) (nx := s17_x_4) (dH s17_P 20 38 [0x1a1a7aba1a1a21a8a6adcaaa6ad011221e12211001e4a002d0dd2]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 12 = s17_d_5.length := by decide +kernel
def s17_d_6 := dS 41 [0x78420316d3d420316420310a64202c31632d20315]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 12) (nx := s17_x_5) (dH s17_P 20 102 [0x12121e68a9a22111e9d9d21e6d6d00a000a121e12210e230e2d0e200e1d0e1d0a10e02e190e151e3a3e11e2a7a2a55a5a594e25e80e5d50a0505d5d55e3de0d0ad0a4e31e0]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_x_6 := toC16 s17_d_6
theorem s17_n_6 : 5 = s17_d_6.length := by decide +kernel
def s17_d_7 := dS 6 [0x420315]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := levelStep_fast (nl := 5) (nx := s17_x_6) (dH s17_P 20 11 [0xdddd5e702ee0d9e4]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 8 := lowSearch s17_B s17_l_7 (by decide +kernel)

def s18_T : Nat := 791221727311625208
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s18_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (2459565876494606882,5,[2,3,4],false) := mkSlice (w := 1) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (6148914691236517205,4,[2,1,3,4],false) := mkSlice (w := 0) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (16557098929935,3,[0,3,1],false) := mkSlice (w := 0) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (1229782938247303441,3,[2,3,4],false) := mkSlice (w := 0) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SliceProp true s18_R s18_T (3689292520605548544,3,[0,2,3],false) := mkSlice (w := 16) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SliceProp true s18_R s18_T (14699973487531969536,3,[0,2,4],false) := mkSlice (w := 10) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_8 : SliceProp true s18_R s18_T (14757170082422194176,3,[0,2,3],false) := mkSlice (w := 18) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_9 : SliceProp true s18_R s18_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s18_B s10_B s10_L (by decide +kernel)
def s18_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false),(2459565876494606882,5,[2,3,4],false),(6148914691236517205,4,[2,1,3,4],false),(16557098929935,3,[0,3,1],false),(217020518514230019,3,[0,3,4],false),(1229782938247303441,3,[2,3,4],false),(3689292520605548544,3,[0,2,3],false),(14699973487531969536,3,[0,2,4],false),(14757170082422194176,3,[0,2,3],false),(3689348814741910323,6,[0,2,3,4],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_9
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[(3,1,2)]),(0,[(1,1,2)]),(9,[(1,1,2)]),(0,[(3,1,2)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(9,[(2,0,1),(1,1,2)]),(0,[(3,1,2),(1,0,1)]),(0,[(0,1,3),(1,0,3)]),(9,[(3,1,3)]),(0,[(1,0,3),(3,1,4)]),(0,[(2,2,3),(1,0,3)]),(1,[(3,0,2),(1,1,3)]),(9,[(3,1,3),(2,2,4)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,4,5,6,7,8,9,11,12,13,14,15,17,19,20,21,22,23,25,27],[0,1,2,10,16,18,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,16,32,64,128,256,512,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,33554432,134217728]
def s18_QM : List Nat := [1,2,4,1024,65536,262144,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 24 24 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[3,1,7,8,4,6,2,5,0,9,11,10,14,19,27,15],[22,24,29,34,20,25,26,31,32,33,12,13,16,17,18,21],[23,28,30,35,37,38,39,40,42,43,62]]
def s18_d_2 := dS 8 [0x79dbed13]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s18_P 24 0 []) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 1 = s18_d_2.length := by decide +kernel
def s18_d_3 := dS 36 [0x80e79d01429d79d01469bed31462dbed3084]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 1) (nx := s18_x_2) (dH s18_P 24 4 [0x7a6a7ad]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 4 = s18_d_3.length := by decide +kernel
def s18_d_4 := dS 160 [0x2d1e19315d3d69403569479d015694064d1580e690315479d01085400cd084400cd308586e4030856929d031529d62d030850bed31085d3d7030850d2d3108580e03108570399085dcd72035765d0315]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 4) (nx := s18_x_3) (dH s18_P 24 22 [0x6b4a6a6a7dbaca00e300ba1d7add1]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 18 = s18_d_4.length := by decide +kernel
def s18_d_5 := dS 350 [0x4ca0315420d1e31644d42031640371d15d3dc8420364289d0154289d031642050d154bc03154200cd154200cd31642041d15452d03155b2031586e4203164088d31507d20315420379542032954bb0315892031540cae315b0e20315d3d403085402c30856940315694031086d8403085462d0308519d403108629d0310856a4031540314b519d4018316d3d720316720310a6719d203167203b81670310857018315720319967207ae3167203c916]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 18) (nx := s18_x_4) (dH s18_P 24 156 [0x25e05d4e0223e024e026e0221e09b02e49a01ee0fa01ee03e40dee022db200228a5b111e00e2024e02200d2e0220e01e3add22aad33aaea01d214a301e30011e3dd6e03a0d0e04bda3e03111e2d33d114ad2e02e4330e20e022003b8a2b11d2e0dd0ca11001e1dd0d1]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 43 = s18_d_5.length := by decide +kernel
def s18_d_6 := dS 120 [0x78420316d3d420316420310a64202c316c8420316d8420316420316864262d031619d420316384203164203b8164293d031640310854018315720315]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 43) (nx := s18_x_5) (dH s18_P 24 369 [0x22e00e22e0222e010e2d227711002330c30033fb0e535a5aea5a220e03d1e377110e3000e32d220e04e521e2ada2a0e00e238e0eb020e3101d020e01b00610e0dae0dd00d21e01100d2077114e0cb333e0dd00d21e010e4d0e4d600e12e033035e01339a333e0336e0d222e0bb01e4144d3e4d061010e020209ab9fa8b0b0330e0220e9771160222e03e4d0e0d00e20e010e2d0e2d600e10e0330e00e290e200a22e0a21e1a8a1a0e0222e092e02e4144d3e4d0610100e12e2d33d0dd09a200d00d0d2201e1d7e17b1e103300d3d331e21e0d220de14a1e10dd2e0d0d00e1d6e1d1006d6d6d64e1]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_x_6 := toC16 s18_d_6
theorem s18_n_6 : 15 = s18_d_6.length := by decide +kernel
def s18_d_7 := dS 6 [0x420315]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := levelStep_fast (nl := 15) (nx := s18_x_6) (dH s18_P 24 22 [0xdddddddddddd0e1d6e1d8e1d6e]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 8 := lowSearch s18_B s18_l_7 (by decide +kernel)

def s19_T : Nat := 791225043026378492
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s19_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (2459565876494606882,5,[2,3,4],false) := mkSlice (w := 1) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (6148914691236517205,4,[2,1,3,4],false) := mkSlice (w := 0) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s19_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (4222189076152335,3,[0,1,4],false) := mkSlice (w := 0) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_6 : SliceProp true s19_R s19_T (3689292520605548544,3,[0,2,3],false) := mkSlice (w := 16) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_7 : SliceProp true s19_R s19_T (14757170082422194176,3,[0,2,3],false) := mkSlice (w := 18) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_8 : SliceProp true s19_R s19_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s19_B s9_B s9_L (by decide +kernel)
def s19_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false),(2459565876494606882,5,[2,3,4],false),(6148914691236517205,4,[2,1,3,4],false),(18374966859414961920,4,[0,1,2,4],false),(4222189076152335,3,[0,1,4],false),(3674993371882992384,3,[0,2,4],false),(3689292520605548544,3,[0,2,3],false),(14757170082422194176,3,[0,2,3],false),(3689348814741910323,6,[0,2,3,4],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_8
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(0,[(0,1,2)]),(8,[(0,1,2)]),(8,[(3,1,2)]),(8,[(0,1,3)]),(8,[(3,1,3)]),(0,[(1,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(8,[(0,2,3)]),(0,[(1,2,3)]),(0,[(3,2,3)]),(0,[(3,1,3),(1,0,1)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[(3,0,2)]),(1,[(0,0,1)]),(1,[(0,0,2)]),(8,[(3,1,3),(2,2,4)]),(1,[(3,1,2)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,4,5,6,7,9,10,11,12,13,14,15,17,19,20,21,22,23,25,27],[0,1,8,16,18,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,33554432,134217728]
def s19_QM : List Nat := [1,2,256,65536,262144,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 27 27 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[4,7,1,5,2,12,6,0,17,13,32,9,18,21,25,27],[31,40,3,11,16,22,30,33,34,35,36,38,42,43,45,47],[48,52,59,8,10,14,15,19,20,23,24,26,28,29,37,39],[41,44,46,50,51,53,58,62,63,66]]
def s19_d_3 := dS 42 [0x206f2f14478df1e34293daae146a4050d471850d14]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s19_P 27 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 5 = s19_d_3.length := by decide +kernel
def s19_d_4 := dS 342 [0x20c1931520aae315201950d154bc89d0154bc050d15efd40f1e3540379813f5f92f4201508e293d01569479d015694064d15479d010854064d108590d031085489d010854050d108507d031085403b1d154037908589031085e92f40315b0e03108540a0d3156a784035c8489d1815c841850d156ac84035401850d157ca0315201f2f31572050d157bc031576903156a7031570314b57c8183157075d308570fbd31524d7201570399085]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 5) (nx := s19_x_3) (dH s19_P 27 13 [0x3cddd4a32cd5a5a2d2]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 40 = s19_d_4.length := by decide +kernel
def s19_d_5 := dS 478 [0x4200c3164ca031544d42031608e2031540371d154289d015c84289d01642050d15c842050d164bc0315c84bc03164200cd1542041d15452d03155b203154088d31507d203157819d42016420f1e31642037954203791642032954bb031589203154293d010a6d92f42031640cae315b0e203151b4031086400be31086784031086402c31086694031569403108644a031086c84031086462d03108619d4031086384031086403b81086493d0310867840183166a4031540314b5ea4018316c8418315c84018316462d1831578720316720310a67c820316720316867031085701831572075d316720319967203c916]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 40) (nx := s19_x_4) (dH s19_P 27 245 [0x21d11311b1c1324113cc0e614d44111e04a7b1e02b34aec0e3ac35c330bd6c03dc0e51faba1dd200e11e0111e01e11e0111e0221e00c9c1e08bd2103033d330031e00e36b20e11e0111e035b1e0dd020e11e0fb4b1e0aa311eaba22dd0e1dd15d219add15d2d1d1d2d1d23bd1d117a113a3ada3a2e10e23e15110aeb001e100dd0e511d06adb0d21e1010e02dd46a0d2d20a22d0aca5a22ddd0e01e2d2dd0d]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
theorem s19_n_5 : 57 = s19_d_5.length := by decide +kernel
def s19_d_6 := dS 120 [0x78420316d3d420316420310a64202c316c8420316d8420316420316864262d031619d420316384203164203b8164293d031640310854018315720315]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 57) (nx := s19_x_5) (dH s19_P 27 394 [0x10e3fc33bc0e32b2a2afa2a00e303d020e3d0e3422314e0111e013e02e14220e0330e10d11038b4e612e8d14ea8011338e0aa7b0e1202d010e0cb00422e0101056b551b4c1dabb00d0d3d3d0111e5d1d24224101e11e011d0e0d2e020e1d0e1d400e21e03110e0150e1012117a3e611e90a9011054e09a5b000b011202d011e0d042020d2e0ab8c1e0d110e00e3112422003000e34b330030e0dd00d13e020e3d0e3d400e200311036e037c0e31e08a8a1e0d1e0d112e01a3b1a1a0e0202d0129b1e0d0420200e2d11dd11ddd17a1dd11dddddae26a1e2d1101d1d0e1d10dd11d2e0de2ca1e2d0d0d0d2e00e2d6e2d22d4d404d44e2]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_x_6 := toC16 s19_d_6
theorem s19_n_6 : 15 = s19_d_6.length := by decide +kernel
def s19_d_7 := dS 6 [0x420315]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := levelStep_fast (nl := 15) (nx := s19_x_6) (dH s19_P 27 22 [0xdddddddddddd0e2d6e2d8e2d6e]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_l_7 (by decide +kernel)

def s20_T : Nat := 12144234419855097052
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,5,13),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,4,6,7,10,11,12,13,14,15,19,23,27,29,31],[0,1,5,8,9,16,17,18,20,21,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,8,16,64,128,1024,2048,4096,8192,16384,32768,524288,8388608,134217728,536870912,2147483648]
def s20_QM : List Nat := [1,2,32,256,512,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,1073741824]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_4 := dS 6 [0x420315]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s20_P 0 0 []) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def stop_T : Nat := 736965509995510520
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,0,16),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (12297829382473034410,9,[4,5,3,1,2],false) := mkSlice (w := 1) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (4294967295,8,[0,4,1,2,3],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (71777214294589695,8,[0,4,2,1,5],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (3689348814741910323,8,[0,5,2,4,3],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (281470681808895,7,[0,5,3,2,1],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (6148914691236517205,7,[2,5,4,1,3],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (65535,6,[0,2,1,3],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (858993459,6,[0,2,4,3],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (1095216660735,6,[0,2,1,5],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (187647121205930,6,[3,5,1,2],false) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (18446462603027742720,5,[2,3,5,1,0],true) := mkSlice (w := 16) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (43690,5,[1,2,3],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (572662306,5,[2,3,4],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (730144440490,5,[1,2,5],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (23925738098196565,4,[2,4,1,5],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (1229782938247303441,4,[2,5,4,3],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (5787213827046133840,4,[1,3,4,5],true) := mkSlice (w := 4) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (11574427654092267680,4,[1,3,4,5],true) := mkSlice (w := 5) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (18374966855136706560,4,[0,4,1,2],false) := mkSlice (w := 40) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (18446462598732840960,4,[0,3,1,2],false) := mkSlice (w := 48) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (52428,3,[0,2,3],false) := mkSlice (w := 2) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (65280,3,[0,2,1],false) := mkSlice (w := 8) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (50529027,3,[0,4,3],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (286331153,3,[2,4,3],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (855651072,3,[0,2,4],false) := mkSlice (w := 8) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (876173328588,3,[0,2,5],false) := mkSlice (w := 2) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (1095216660480,3,[0,2,1],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (280375465082880,3,[0,2,1],false) := mkSlice (w := 40) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (844437815230467,3,[0,4,5],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (71776119061217280,3,[0,2,1],false) := mkSlice (w := 48) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (3674993371027341312,3,[0,2,4],false) := mkSlice (w := 40) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (3689292519746568192,3,[0,2,3],false) := mkSlice (w := 48) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (47851476196393130,6,[4,1,2,5],false) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (2863311530,6,[1,4,2,3],false) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (2459565876494606882,6,[5,3,2,4],false) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
def stop_Z : List SliceD := [(12297829382473034410,9,[4,5,3,1,2],false),(4294967295,8,[0,4,1,2,3],false),(71777214294589695,8,[0,4,2,1,5],false),(3689348814741910323,8,[0,5,2,4,3],false),(281470681808895,7,[0,5,3,2,1],false),(6148914691236517205,7,[2,5,4,1,3],false),(65535,6,[0,2,1,3],false),(858993459,6,[0,2,4,3],false),(1095216660735,6,[0,2,1,5],false),(187647121205930,6,[3,5,1,2],false),(18446462603027742720,5,[2,3,5,1,0],true),(43690,5,[1,2,3],false),(572662306,5,[2,3,4],false),(730144440490,5,[1,2,5],false),(23925738098196565,4,[2,4,1,5],false),(1229782938247303441,4,[2,5,4,3],false),(5787213827046133840,4,[1,3,4,5],true),(11574427654092267680,4,[1,3,4,5],true),(18374966855136706560,4,[0,4,1,2],false),(18446462598732840960,4,[0,3,1,2],false),(52428,3,[0,2,3],false),(65280,3,[0,2,1],false),(50529027,3,[0,4,3],false),(286331153,3,[2,4,3],false),(855651072,3,[0,2,4],false),(876173328588,3,[0,2,5],false),(1095216660480,3,[0,2,1],false),(280375465082880,3,[0,2,1],false),(844437815230467,3,[0,4,5],false),(71776119061217280,3,[0,2,1],false),(3674993371027341312,3,[0,2,4],false),(3689292519746568192,3,[0,2,3],false),(47851476196393130,6,[4,1,2,5],false),(2863311530,6,[1,4,2,3],false),(2459565876494606882,6,[5,3,2,4],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(3,[(2,0,2)]),(2,[(2,0,2)]),(1,[(2,0,3)]),(0,[(1,3,4)]),(2,[(1,2,3)]),(0,[(3,3,4)]),(2,[(2,2,3)]),(0,[(1,2,3)]),(0,[(1,0,3)]),(2,[(1,3,4)]),(0,[(1,2,4)]),(3,[(1,2,4)]),(1,[(1,3,4)]),(0,[(3,2,4)]),(3,[(2,2,4)]),(1,[(2,3,4)]),(3,[(0,2,3)]),(0,[(3,0,4)]),(0,[(1,0,4)]),(3,[(1,2,3)]),(2,[(1,1,2)]),(3,[(2,2,3)]),(3,[(3,2,3)]),(0,[(1,1,4)]),(2,[(1,2,4)]),(3,[(1,1,2)]),(0,[(3,1,4)]),(2,[(2,2,4)]),(3,[(1,3,4)]),(3,[(2,3,4)]),(0,[(1,1,2)]),(3,[(1,1,4)]),(0,[(2,1,2)]),(2,[(1,1,4)]),(2,[(2,0,2),(1,3,5)]),(3,[(2,0,2),(1,4,5)]),(1,[(2,0,3),(1,4,5)]),(3,[(2,0,2),(1,3,5)]),(3,[(2,0,2),(2,3,5)]),(2,[(2,0,2),(1,4,5)]),(5,[(2,0,3)]),(5,[(1,3,4)]),(5,[(1,2,3)]),(2,[(1,3,4),(2,0,2)]),(1,[(1,3,4),(2,0,3)]),(5,[(2,0,4)]),(5,[(0,0,2)]),(3,[(1,2,3),(2,0,2)]),(2,[(2,0,2),(1,1,2)]),(5,[(2,0,2)]),(3,[(3,2,3),(2,0,2)]),(2,[(1,2,4),(2,0,2)]),(3,[(2,0,2),(1,1,2)]),(5,[(2,0,1)]),(3,[(1,3,4),(2,0,2)]),(5,[(1,2,4)]),(3,[(2,3,4),(2,0,2)]),(5,[(2,2,4)]),(5,[(1,1,4)]),(3,[(2,0,2),(1,1,4)]),(5,[(2,1,4)]),(5,[(1,1,2)]),(2,[(2,0,2),(1,1,4)]),(5,[(3,1,2)]),(0,[(1,3,4),(3,3,4)]),(2,[(3,2,3)]),(0,[(3,2,4),(1,3,4)]),(0,[(3,0,4),(1,3,4)]),(3,[(3,2,4)]),(32,[(1,1,2)]),(13,[(1,0,1)]),(0,[(1,3,4),(1,1,2)]),(2,[(1,2,3),(1,1,4)]),(2,[(2,2,3),(2,0,5)]),(0,[(3,3,4),(1,2,5)]),(3,[(0,2,4)]),(0,[(3,3,4),(3,2,5)]),(0,[(3,3,4),(0,0,5)]),(0,[(3,3,4),(1,0,5)]),(0,[(3,3,4),(3,0,5)]),(0,[(3,3,4),(2,0,5)]),(0,[(3,3,4),(1,1,5)]),(2,[(2,2,3),(1,4,5)]),(2,[(2,2,3),(2,4,5)]),(0,[(1,2,3),(3,3,4)]),(0,[(1,0,3),(3,3,4)]),(0,[(3,3,4),(1,2,4)]),(0,[(3,2,4),(3,3,4)]),(0,[(1,0,4),(3,3,4)]),(0,[(3,0,4),(3,3,4)]),(0,[(2,0,4),(3,3,4)]),(0,[(3,3,4),(1,0,2)]),(0,[(2,0,2),(3,3,4)]),(0,[(1,1,2),(3,3,4)]),(2,[(2,2,3),(1,1,4)]),(0,[(1,2,3),(0,4,5)]),(8,[(0,1,2)]),(2,[(0,2,3)]),(8,[(3,1,2)]),(1,[(1,2,4),(3,3,5)]),(0,[(1,2,3),(1,1,2)]),(3,[(3,3,4)]),(2,[(3,3,4)]),(2,[(2,3,4)]),(0,[(1,0,3),(1,0,4)]),(0,[(1,0,3),(0,4,5)]),(1,[(1,1,2),(0,3,5)]),(6,[(0,1,2)]),(0,[(1,0,3),(1,4,5)]),(0,[(1,0,3),(2,4,5)]),(0,[(1,0,3),(3,4,5)]),(1,[(1,1,2),(3,3,5)]),(6,[(3,1,2)]),(3,[(0,3,4)]),(0,[(1,2,4),(1,1,3)]),(7,[(1,1,2)]),(32,[(3,1,2)]),(13,[(3,0,1)]),(0,[(1,2,4),(3,2,4)]),(1,[(3,3,4)]),(2,[(3,2,4)]),(33,[(1,2,3)]),(12,[(1,0,1)]),(3,[(2,2,4),(2,0,5)]),(1,[(2,3,4),(2,0,5)]),(0,[(3,2,4),(1,3,5)]),(0,[(3,2,4),(3,3,5)]),(0,[(3,2,4),(1,0,5)]),(3,[(2,2,4),(1,3,5)]),(1,[(2,3,4),(1,1,5)]),(3,[(2,2,4),(2,3,5)]),(0,[(3,2,4),(1,1,5)]),(2,[(0,2,4)]),(0,[(3,2,4),(3,1,5)]),(0,[(1,1,2),(3,2,4)]),(3,[(2,2,4),(1,1,4)]),(0,[(1,0,4),(3,0,4)]),(0,[(1,0,4),(3,3,5)]),(2,[(1,1,2),(3,3,5)]),(3,[(2,2,3),(2,0,5)]),(0,[(3,0,4),(1,3,5)]),(0,[(3,0,4),(3,3,5)]),(0,[(1,1,4),(3,1,4)]),(0,[(1,1,4),(1,1,2)]),(33,[(2,2,3)]),(12,[(2,0,1)]),(2,[(2,2,4),(2,0,5)]),(0,[(3,1,4),(1,2,5)]),(1,[(0,3,4)]),(0,[(3,1,4),(3,2,5)]),(0,[(1,1,2),(3,1,4)]),(3,[(2,3,4),(1,1,4)]),(0,[(1,1,2),(0,4,5)]),(6,[(0,1,3)]),(8,[(0,1,3)]),(0,[(1,1,2),(1,4,5)]),(0,[(1,1,2),(2,4,5)]),(0,[(1,1,2),(3,4,5)]),(3,[(1,1,4),(3,2,5)]),(6,[(3,1,3)]),(8,[(3,1,3)]),(0,[(1,1,2),(1,3,5)]),(0,[(1,1,2),(3,3,5)]),(3,[(1,1,4),(1,2,5)]),(5,[(2,2,3)]),(3,[(2,0,2),(1,4,5),(1,1,4)]),(2,[(2,0,2),(2,4,5)]),(0,[(3,0,4),(0,3,4)]),(0,[(0,0,4),(0,3,4)]),(0,[(3,1,4),(0,2,4)]),(1,[(2,0,3),(2,4,5)]),(2,[(2,0,2),(1,4,5),(1,1,4)]),(3,[(1,2,3),(1,0,2)]),(3,[(3,2,3),(1,0,2)]),(5,[(2,0,3),(1,1,5)]),(5,[(2,0,3),(2,1,5)]),(5,[(2,0,4),(2,0,3)]),(0,[(1,0,4),(0,3,4)]),(5,[(2,0,2),(2,0,3)]),(5,[(2,0,1),(2,0,3)]),(0,[(1,0,2),(0,3,4)]),(0,[(2,0,2),(0,3,4)]),(5,[(2,0,3),(1,1,4)]),(5,[(2,1,4),(2,0,3)]),(7,[(2,0,1),(2,3,4)]),(5,[(1,3,4),(1,1,4)]),(2,[(2,0,2),(3,3,4)]),(7,[(2,0,1),(1,1,2)]),(5,[(2,0,4),(1,1,4)]),(3,[(2,3,4),(1,1,4),(2,0,2)]),(5,[(2,2,4),(1,1,4)]),(1,[(2,0,3),(3,3,4)]),(2,[(2,0,2),(3,2,4)]),(3,[(1,1,4),(2,0,2),(2,5,6)]),(5,[(1,1,4),(3,3,5)]),(0,[(3,2,4),(1,3,4),(1,1,2)]),(11,[(1,0,1)]),(0,[(1,3,4),(1,1,2),(3,3,6)]),(0,[(1,3,4),(1,1,2),(3,4,6)]),(3,[(1,1,4),(0,2,4)]),(0,[(1,1,2),(3,3,4),(3,2,6)]),(11,[(3,0,1)]),(0,[(3,3,4),(1,0,5),(1,0,3)]),(0,[(3,3,4),(1,0,3),(1,1,5)]),(0,[(1,0,4),(3,3,4),(1,1,6)]),(3,[(1,1,2),(3,2,3)]),(0,[(3,3,4),(1,1,5),(1,2,6)]),(0,[(1,2,3),(1,1,2),(3,3,4)]),(0,[(1,0,3),(1,0,4),(3,3,4)]),(0,[(3,3,4),(1,0,3),(0,4,6)]),(0,[(3,3,4),(1,0,3),(3,4,6)]),(0,[(3,2,4),(3,3,4),(1,1,2)]),(12,[(3,0,1)]),(0,[(1,1,2),(3,3,4),(1,5,6)]),(0,[(1,1,2),(3,3,4),(2,5,6)]),(0,[(3,3,4),(1,1,2),(1,3,6)]),(0,[(3,3,4),(1,1,2),(3,4,6)]),(13,[(0,0,1)]),(0,[(1,1,2),(1,2,3),(0,4,6)]),(3,[(3,2,4),(2,3,4)]),(2,[(3,2,3),(3,3,4)]),(13,[(2,0,1)]),(0,[(1,2,3),(1,1,2),(3,3,6)]),(0,[(1,2,3),(1,1,2),(1,4,6)]),(0,[(1,2,3),(1,1,2),(3,4,6)]),(3,[(1,1,4),(0,3,4)]),(11,[(1,0,2)]),(3,[(1,1,4),(0,0,5)]),(12,[(0,0,1)]),(0,[(1,0,3),(1,0,4),(3,3,6)]),(0,[(1,0,3),(0,4,5),(1,0,4)]),(0,[(1,0,3),(3,4,5),(1,0,4)]),(3,[(0,2,3),(2,0,5)]),(11,[(0,0,1)]),(11,[(2,0,1)]),(3,[(1,1,4),(3,2,3)]),(3,[(2,1,4),(3,2,3)]),(11,[(2,0,2)]),(11,[(0,0,2)]),(11,[(3,0,2)]),(0,[(1,0,3),(1,1,2),(3,3,6)]),(13,[(0,0,2)]),(13,[(1,0,2)]),(13,[(2,0,2)]),(13,[(3,0,2)]),(11,[(1,1,2)]),(0,[(1,1,2),(3,2,4),(1,3,6)]),(0,[(1,1,2),(3,2,4),(3,3,6)]),(2,[(1,1,2),(0,2,4)]),(0,[(3,2,4),(1,0,5),(1,3,6)]),(0,[(1,1,2),(3,2,4),(1,0,6)]),(11,[(2,1,2)]),(3,[(1,1,4),(2,2,4),(2,3,6)]),(0,[(3,2,4),(1,1,2),(3,4,6)]),(0,[(3,2,4),(1,1,2),(1,4,6)]),(0,[(1,1,2),(3,2,4),(2,5,6)]),(0,[(3,2,4),(1,1,2),(1,3,6)]),(0,[(3,2,4),(1,1,2),(3,3,6)]),(0,[(3,2,4),(1,1,2),(0,4,6)]),(11,[(0,1,2)]),(0,[(1,0,4),(1,1,2),(0,4,6)]),(0,[(1,0,4),(1,1,2),(3,4,6)]),(2,[(3,2,4),(1,1,2)]),(13,[(0,1,2)]),(13,[(1,1,2)]),(13,[(2,1,2)]),(13,[(3,1,2)]),(0,[(3,0,4),(0,3,5)]),(0,[(1,1,4),(1,1,2),(0,4,6)]),(0,[(1,1,4),(1,1,2),(3,4,6)]),(0,[(1,1,2),(3,1,4),(1,2,6)]),(0,[(3,1,4),(1,1,2),(3,4,6)]),(3,[(2,3,4),(1,1,4),(3,2,6)]),(2,[(0,2,4),(2,0,5)]),(1,[(0,3,4),(2,0,5)]),(1,[(3,3,4),(1,2,5)]),(2,[(3,2,4),(1,3,5)]),(1,[(3,3,4),(1,1,5)]),(6,[(3,1,3),(2,2,4)]),(2,[(3,2,4),(2,3,5)]),(2,[(3,2,4),(1,1,5)]),(7,[(3,1,3),(2,2,4)]),(0,[(1,1,2),(3,3,5),(1,3,5)]),(0,[(1,1,2),(1,3,5),(0,4,6)]),(0,[(1,1,2),(1,3,5),(3,4,6)]),(0,[(1,1,2),(0,4,5),(1,4,5)]),(2,[(0,2,4),(1,1,4)]),(0,[(1,1,2),(3,4,5),(1,4,5)]),(0,[(1,1,2),(1,4,5),(3,2,6)]),(0,[(1,1,2),(2,4,5),(1,3,6)]),(0,[(1,1,2),(2,4,5),(2,3,6)]),(0,[(1,1,2),(2,4,5),(1,2,6)]),(0,[(1,1,2),(2,4,5),(1,0,6)]),(0,[(1,1,2),(2,4,5),(3,4,5)]),(0,[(1,1,2),(3,4,5),(1,3,6)]),(0,[(1,1,2),(3,4,5),(2,3,6)]),(8,[(3,1,3),(2,2,4)]),(0,[(1,1,2),(3,4,5),(1,2,6)]),(0,[(1,1,2),(3,4,5),(1,0,6)]),(3,[(1,1,4),(3,2,5),(1,3,6)]),(3,[(1,1,4),(3,2,5),(2,3,6)]),(2,[(3,2,4),(1,1,4)]),(2,[(1,1,4),(0,2,5)]),(2,[(1,1,4),(3,2,5)]),(0,[(3,2,4),(1,1,2),(3,1,5)]),(0,[(3,0,4),(1,0,3),(0,3,4)]),(34,[(2,2,3)]),(0,[(1,0,3),(1,0,4),(0,3,4)]),(5,[(2,0,4),(2,0,3),(1,1,4)]),(2,[(2,0,2),(3,2,4),(1,1,2)]),(2,[(2,0,2),(2,4,5),(1,1,4)]),(2,[(2,0,2),(3,2,4),(1,3,6)]),(2,[(2,0,2),(3,2,4),(1,1,6)]),(2,[(2,2,3),(2,4,5),(1,1,6)]),(7,[(3,1,3),(1,2,4)]),(3,[(0,2,4),(1,1,4),(0,0,6)]),(2,[(0,2,3),(1,3,4)]),(2,[(3,2,4),(1,3,5),(1,1,2)]),(11,[(0,1,2),(1,1,2)]),(3,[(1,1,4),(3,2,5),(0,0,5)]),(3,[(1,1,4),(3,2,5),(0,0,6)]),(2,[(3,2,4),(1,3,5),(1,1,5)]),(2,[(3,2,4),(2,3,5),(1,1,5)]),(11,[(3,1,2)]),(12,[(3,0,1),(1,2,3)]),(13,[(3,1,2),(2,0,3)]),(5,[(1,1,4),(0,0,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,4,5,6,7,9,11,12,13,16,17,18,19,20,21,22,23,25,27,33,35,36,37,41,43,44,45,49,51,52,53,57,59],[0,1,2,8,10,14,15,24,26,28,29,30,31,32,34,38,39,40,42,46,47,48,50,54,55,56,58,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,16,32,64,128,512,2048,4096,8192,65536,131072,262144,524288,1048576,2097152,4194304,8388608,33554432,134217728,8589934592,34359738368,68719476736,137438953472,2199023255552,8796093022208,17592186044416,35184372088832,562949953421312,2251799813685248,4503599627370496,9007199254740992,144115188075855872,576460752303423488]
def stop_QM : List Nat := [1,2,4,256,1024,16384,32768,16777216,67108864,268435456,536870912,1073741824,2147483648,4294967296,17179869184,274877906944,549755813888,1099511627776,4398046511104,70368744177664,140737488355328,281474976710656,1125899906842624,18014398509481984,36028797018963968,72057594037927936,288230376151711744,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 359 359 2147483647 33 31 2147483648 (ofL [2147483649,8589934596,34359738384,137438953536,549755814144,2199023256576,8796093026304,35184372105216,140737488420864,562949953683456,2251799814733824,9007199258935296,36028797035741184,144115188142964736,576460752571858944,1073741824,4294967298,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,7]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[28,13,29,12,11,25,22,27,31,16,20,30,149,102,21,8],[128,90,233,177,51,154,283,23,192,5,244,32,130,190,33,63],[56,186,53,38,34,54,249,47,59,43,253,36,7,3,277,114],[14,139,46,298,152,184,52,2,147,308,26,258,79,228,18,44],[185,297,91,57,195,312,48,74,191,187,164,264,189,1,260,326],[80,167,266,291,296,161,188,321,159,115,113,111,265,151,137,180],[24,108,166,49,295,41,62,73,110,134,45,61,97,183,271,307],[285,127,160,231,324,66,83,84,106,238,37,246,107,163,58,157],[165,172,179,68,290,50,169,330,19,140,168,250,60,72,125,142],[178,42,232,309,269,276,55,82,100,278,182,117,174,129,273,93],[274,40,69,143,193,302,96,116,202,345,35,39,92,103,105,175],[305,306,0,320,344,17,71,136,150,156,343,87,217,226,259,220],[239,270,282,328,133,162,194,331,67,75,76,77,120,155,221,222],[332,132,254,284,219,371,65,206,316,346,121,141,218,70,88,89],[196,198,315,361,368,387,395,505,81,144,197,224,287,294,352,353],[470,484,511,86,95,119,317,367,393,463,487,504,675,677,747,6],[9,85,99,112,173,245,267,304,310,311,366,370,412,451,455,474],[488,499,712,714,733,899,1241,1340,78,146,225,243,335,365,369,374],[376,403,411,444,461,469,471,472,495,531,535,568,589,633,679,692],[803,847,902,910,1134,1148,94,98,118,171]]
def stop_d_3 := dS 92 [0xf9e1c164f2d4023e468d07964fc039f94fdda8014f7e039f9461e039f94f0d039f9440e40f946bd79864723e6864]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (dH stop_P 359 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 11 = stop_d_3.length := by decide +kernel
def stop_d_4_0 := dS 1394 [0x94df96501988f96515d088f9652801c39154039f94de5201939f9555d4039f95403994df9561ea803915498039f95f0da80391515d2039f9501e403915457d03908540e4a8015403908f95c6e21916542a802ce54202ce654bba80f95e8071d6b9509de82065e8088f965e82039f85e8039087cd5e803908685e8039e5d085e82039f95ea4a80f95401839f9553d710d265710d071d65980fe2f1657983ba6553d7285d657071d85d6553d233d165033d71d16553d726cd657071d6cd6553d751d165b62f7016551d07f2f1657980a2e657981e2f1657983ba55751d0a2e65798f3d165798b0d165dc798165d8787986579841d165f2d53d7265f2d7071d6553d726c7d57071d6c7d57982c6865f5e720653a79816538703d1653877cf86538b8e9816538f6d9816575dd98165385dd9816538798fb6538798f865763d981655dd98016538728bf85387988b153872f830d538798130d55dd51d016538727d1650dd72686572096d65798079652033d7965f6d207965751d07965720903f6576d2f07965387296d65387987965387273e65387982965d5e7206572b1d68657a80303f157caa80153872f9651b7a80157a83086853a72808657088f965f6d280391572039f9579803915728390868570399b085fa7086865387297d65282f72065208bc9f859808bc915765da8015765d0391578720d3e570883de6570881d3e5,0xb82f00d2165392f00d216547c096d65980197965498096d65201c796586d980796563d8998165892096d6589980796523b1c165e0e408865457d071d6545d2fa80f95d72f4a80f95f7ea803f95f0da803f95f0da80383e5f0da80cbe154a80383e5420913fb954039f99a5fca803f95fca803915a801c315a809f2f3154caa80f95caa80191542a80c03f538f0da801538fca801542a801ce54201ce65f6e403f951b4a80f951ba8019154a8064d153a4a800854a80b1d1540]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 11) (nx := stop_x_3) (dH stop_P 359 35 [0xda9fea9fe16cf16af0eda9fe5d5a9fea9fedaa9fed16bfd16afda9fed4168f11dd14ba44cbcb]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 := dS 494 [0x53d10d42ed6510d40513f6542ed096d6553d10d403d6510d4033e65403d096d6509d403d0654033e6b9509de9d206553de9d26b95e9d071d6b954023e6b959808f2f16568d094d16558a81c31568dfb036568d03f865f0da803f8568d0ab165f0da80ab1553d0b26b950b071d6b95fcf9e016501c71d165201c603f6558c8e1c31549d93d1c165498039f8509d4980657868d016509d0b2065f2da62f4071d5f2d584071d5f2d420a03f5f2d49802c558fdd9816558fdd216538428bf854033ef865387cfb1965384988b153868d016538983f2f165da2f980165fdd980165385868d16563d7c1916538498fb095380b2f865380b98165]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 11) (nx := stop_x_3) (dH stop_P 368 7 [0xdae4fed0edbdfee3fe]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ stop_d_4_1)
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 stop_l_4_1)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 200 = stop_d_4.length := by decide +kernel
def stop_d_5_0 := dS 1481 [0x10866fa73086856787201cb67870c0d085673c0d086856720397d6656d720166ea7d901663a7218166ea721686638a5d72166387d918166387214b667208be166f8d208b1667203c3d5c6776d2ad0166728fbd36856767e03166208b399b967205be166b5e720166208b39959624d208b1667239e01660fe72031600e78720667872053e6678208b996672ca09966a8ebc0399563a72099663872996866713d270d35678713d20661b720996624d72008665bd24d70085655e720166708899086672813d368567a751d031677a2f03156767e031562002ec9166720c9f8667980c9166720c9ba6672b0c91662033dc9166aa208bc916208bc91b9658208bc916208bc912a6d9208bc916208bc919a6720c91b7d685e720166765dd90166765dedd016672a80c91672865d0166765dcc0316720c91cb672033de667279e01661fe7203167cae9016672e9079667bbe901662bd7270d316972f7201567203be1667206be1667203103f16f72f72015626d7203167270d3f1d56720ff2f31672031d3e644ee4d72016a72fe4d7201626de4d72016e4d7201c3e6e4d7a72016e4d72016644e72031626d720b2e16720b2e1c3e678720f1d66afe720316cfe720316e4d7201567e970d308561b7e90166787e900866ecd7870085670d5d10866721e088166759e088166ccd708816670881f1d66ea7e90166387e9181667e91832956,0x66d728329567aa2f2329567a80316b631d728316b672870d308567cdd0308567a80310861b728016678728008667280c30856728392d0856e0d72831a9631d72830856728308543d67a72830868672830868663a7283085677ed30868563872810866728329085672830802d561b728b815672888162a67a8088166728881a96672888168663a72888156728239168672823912a672803994d1672a803916720391cb666d72803916728cc30868672803910867f8e0314967270d31496728308684967bc0314962dd720166387219b66708819b667203919b67cc039b086fa7216866fa70]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 200) (nx := stop_x_4) (dH stop_P 359 86 [0x114179fe6fe3dcbcb22fe22fe0e4177fdaafedd0d1fe09bfed34d0d0e3d1fed44e4fe34400e4fe4daafe4cbcbaafe3cbcbd4cbcb4bdfe1d80fe41d17afee3fe80fe16cfdd7a16bfd9ad168f1a9fe167fd41d0d0]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 := dS 1429 [0x63a720916677ad031567237d01660dd72016638710d2166387582fb663872f86538721f866387582f866387587c16638798165387298166387589816675863d216638720f86638798016638721b4d6638700d2166382033d1663875828b16387582130d638751d01663872f8566387981566d838726b9638721b8d66d6d387216638721a7d66aa38726866387eb21667582079667d92079667207969a67208b79666ee720796672079630d690e720796666d720796638758279667207962a678ad032956726ae3295678ad031563875822966720ab29667d9bb016672bb1686671ad70d30856208ae31667200fd1663dd7201661b7d90166766e201668ee720316e6d787206678720a4d66787d90086677bd20086672064d166728d231563a72008663872086866720b1d166723b1d68567d1d30868567270dd2d35678720d2d66208ae315673ad08816672088f866798088166758d0881667088185d66741e0881667d908b8816751d0881667d9088130d6754d0881663bd7201667eb088166e6d708816670881a4d667088086b9670881a4d56708808659670880868663a7088085673b01086670d2d8816620dad8b16670dad10866748d2a803672a803f967a898031666d7a8031672a8312a67203f9667a80319a67203f9567872a8016728ca016672a831a9672a8316863a728216638728169a63872a816672832995d56,0x7ec231567a751d016678729ad066787a0e2066aa09d7206678720f86678798016679bd2016678720ba667872b0166c9d7872066b9d7872066782033d16630e787206678751d01667582f3d1667d9ca0166798e201667bd208b16606e7201668a7983166e8d7201667582b0d166f7d7203c3d67203c3d667202fd166dc758216679831a9662fe7bc0316d87983166d87983156d87875826678720b8d66758241d166727d03166f2d7202c6677ad031667202c6c7d67983168667201fd1664dd720166aa3a720663a758216]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 200) (nx := stop_x_4) (dH stop_P 378 146 [0xd1a3f1a6fd2fe1d1a5fd1a4fd1a3f1a2fd1155fdacfedd61d2fedde8fed1dd18af007afed7afe194f190f18ef182f180f9c9c199fe7fed80fe18ff18dfdd181f17ffdddd192fdbefe9c188fd80fe187f1dddd185fd7afe17afe7afedd1d0ddd9cd01d4c0d0cdd1dd9c0141d0177f17dfaafe017df11d1431e01100aafe2a2a4174f9bfeb4fed0b17afe5feb4fe0017bfdcb04e6fe177f80fe154fd80fe]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 := dS 1477 [0x6e420166fa4008686642d2084d65fa42a80f9642a8bd2f016fa420f96642a8084d542a8084d664203980d54bba80154bba801664bb0391542d20391542092ecb55821931cb67820191cb642079cb54a80881cb642084dcb5e88c03e5d56e8202c6b96e8203f866aa78e820663ae8201663858e82166e8207965e82a803f96e8203f966e8203f956e8a8088166e82a80a8d1610ee8203916e8203917cd6e82039168658e8203916e8203912a60b2fe8203916e82039a13f16e8cc0308686e80391085e820391e5d6e8cc03e5d086e820a8d3916e82a803916e820391cb6e82084d65e820a8d1cb62019397d66ea420f866ea58219166ead90191663842097d6626e4201664a80183f96ea4a8015ea4a801664a801839167270d31afd678c031d0d626d78c031678c031933f678c0703f15678c03623f56710d202c66703d031661dd720f866720abf86677cfb036677c03f866798094d166b8e9803166f6d9803166798fb036679803f8667980ab166da7983166e8d720ba6675823ba66720eed62a67983162a67ec231667202c85d662033d2c166293d033d166207ae33d1667202c6cd667208b3f8679808b3167203f830d679803130d6751d02c166751d93d0166962f751d0166f8d751d0166776d51d01667a7203f8638723f8567a79803168a79831563879831567cc9803167a720f8667a7980166da798315675823ba56,0x4a803086863a2840086690d283086856384a8010862840b1d166457d08816658281988166284088f86648d4a8088664088f9654a8088f9662a2f4a801664a8094d166a801988166284a8088f96284088f96615da80881664257d039162842039f8600d284039162861e0391548d42a8039642039f95420391f9642a8039f964a803994d164a898039162842039f9640e28403916284039087cd66928403916284039086864a8039108678420e3e540881e3e56c420397cd6f4d203915c5e420654071d9b65e4e420391610e420399b640399b085420b13f15fa58219166fa420f866c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 200) (nx := stop_x_4) (dH stop_P 424 274 [0xecfe4e6fe177fd22feb6fe5d200e2e5fe1d4febfedd221bff1d3fd6ffe1c8f51bef163f175f1a175fd55eafe531e56ffe56ffe9ffed9ffe1cef9ffe1b8f174fdd9ffe0e59ffe1c6f49ffe1ccfd0d5dd1b8f1bafdd4fedd71bdf4ecd1fe7ce9fe4d55d00221e06ffe6ffe1e8a00221e06ffe5000e7551e4e4fe8a55001c5f0efe0efed1aafe46a6a1e2a1c4f21c2f552556ffed3fe5d05001d00e5005d05005500550022665500255001c0fdd1e2a1baf1bffd51bdfe9fe45d0550e9fe40e5d5d51bbf331bbfd55d51e2abdfe511b9f1b8f5d0e050d0ddbefe19af7afe199f9bfed3198f3197fb4fe194fe7fe80fe1b4f1a5fd1a4f17efdddd3d0fedd190fe3fe18ff16cf18ef18df0ddd7afe80fe80fe9bfe1dd1a8fd]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 := dS 1499 [0x1d166420b1d6866420b1d29668920b1d1662c5d1c3156d901c3156201c88166201988f866428edfb066428ed0f86642094df8669801988166498088f8664988ed016658d019881660bd90881664088a3e65423b0f8664983b016623b19162a6423b0823f6634df0e2016623b1c315634dd908816610d408808665840881a4d64aed0881660b0881086644a0886b967dd408816644a088659690d0881086643b0086b9643b008659643b008686643b008c8d6634d3b01086634d088108664257d02c662801c316648d2a801936c72f42a80f964a803f94de62a80193f9655d4a803f964a89803f96a898019316f0da80315f0d4a8031642a802cb9620193f96642039f9664a803f99a64a803919a6fca80315fc4a80316a8019319a6fca80316649803f966f0da80316615d2a803f9615d203f96620193f95649803f956f0da803156fca80315615d203f9567842a80f96782a80191642a8ad2f0164caa80154caa801663a42a80163800d2841663828fc01663848d42a8063842a80f96384a8980163855d4a801642a8cd2f01638420f966384a8019a642a8079542a807966755d28329564a803f96b601e403166457d030866f6e4a803164a80308f9629d4a80316a801931086d7d4a803164a80308b96e0d4a803164a803085961b4a80151b4a801661b4a8015601e403156784a800866457d030856694a80316284064d166,0x38584987966384980796642b0796521d2079658ad019329568ad019315638584273e6638584982966385821929663842073e6638498029664209ab2952019ab296642d207965582bb1916642bb0f866d9bb0191663858892f866385889981665863d892166388920f866388998016658892079664b2f892079668dd8920796689269d0796689bb69d016624ae19316621ae1931661b0b20166d5e420657858420a4d67842aed066780b2008666921931d0d66921920d156e0e420366787dd42066e0e42035628d29ae315628d219315690d270d308561b90d201667890d20086690d28d23156772f420166d940b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 200) (nx := stop_x_4) (dH stop_P 472 189 [0x181fd7fed55001eca155f180fea17ff50e01e2a1f5fd7afe1f4f80fed7fe1d0d17ef34fe551f1f201117df1e11f2f0efeb4fe20e01c5f0cbdea025500d000efe45cb1cb0d3fedb7fe15fe45dd1dbf1d1fd164f164f1ccf1ecfb4fe0b551dff55d51cbf5d5db4feb7fedd1d4f9ffec0feebfec0fe1e6f0d1e5f551def55d5db4feddebfe164f1d3f51e2f1e1f0e5dd4fe517bfd1ecfe5154f154f1def0e5d1c2fd2e517afead0b55d550e0500501d05519ffe41dbfd4fed5fed1c6f01d9f3435d179fdd4fe51edfed]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 := dS 1536 [0xc3d6dc58498166dc58219166dc4980166d8785849866d878498066182f420655849841d166498041d1665b98031666bd5b206527d0193166f2d53d42066f2d4071d657ad019316653d4206c7d64071d6c7d5f2d584202c6f2d4980316498031a7d649802c6866f5e420653a584981663a49801663a0b2091663a584209163a0b201667ad01931563810d403d16638403d01663858427d16638d7e42f8663890e42f866385886d2f866385847cfb66385847cf86638584297d6626e584216638584ad981663858f0d981663858498fb663858498f86638d7e4981663890e498166385886d981663858f0d21665863d47c1665863d4981663863d4981665863d86d21663810d42f86638742f866382019f866385ad42f86642096df8663886d20f8663858219f86638587c191663847cfb0663847c0f8663874981663898019166385ad498166384ad98016638f0d9801663886d9801663858981916638498fb066384980f8665863d21916663d47c016663d4980166380b21b4d66385842fb09638584209f86385849809165863d420916384209f8663849809166380b5821663800d49816638a82f00d216638f6d00d21663800d21916638201c166d83810d426638585b216638427d01660dd42068663858421a7d6380b2168665842096d665847c079664980796558498079660b20796500d4207966fc20796538584296d66,0x4980c2e166f6d20c2e16653dfc20166fc071d165201c2c166872f201c166205f2f1c1665821c31662091c3166293d01c166c8e01c316676d201c1664a2f01c31662c2f01c316649d01c316600d21c31662c5d1c3166d901c31667a49803f8649803f866acd49803f864cc9803f867a4980f866ec4983156584983ba56582193ba5649803ba5642b0a2e65582b193156ec491e3156ec212e3156ec21931560bec231562091c3156aa784980667898019166784980f8669bd47c01669bd4980166782b01916678ec42016aa780b206678201c1665847cf3d16658498f3d166498f3d01660b2ca016658498b0d16658219b0d1664980b0d166ac9803166f7d20193]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 200) (nx := stop_x_4) (dH stop_P 503 184 [0xb16c552e725d0e6cf0fedd215f85fe214fdbad0d6fd51a8f2266ddd89fe51a6f1a5f1a4f515df1a3f15df001a2f20e01a1f20df11d2220ef22caca1a0fca2e20e10e2ea19ffea0e2ea2219ef4cdd20cfd01e15df22d2fe4ce8fe19af5209fdb8fe206fd1f5f01ad7afe9c7afe7afed7afe9c165f200fd89fe199f1fafd80fedadfe80fe80fed5d1dff197f5d80fe1f6fdb8fe194f5e7fec1fe0200fd89fe192f5b8fed1fef1fdfdd197fd197fd1f7f3eaacfe518af019fe11fafc1fe89fed2e5188fd0e5d03e19fe51186f770e51a186fd2]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 := dS 808 [0xb7e8c03e5d56ba2f40315610d42ed02c6603d019316610d403d02c66403d0d2e166403d02c6b96e9d202c6b96420d2ef866403d03f866427d0ab16627e420f8662019abf8667cfb0193667c0193f86647cfb0ab6647c0abf866420ab97d6649802c6b969801994d166f0d980383e66f0d980cbe1669801c316658f0da8031658981c316698fb0193661dd4980f8664a89803f86498094df866980193f8664ad9803f866f0d9803f8664a8980ab1698019ab1664ad980ab166f0d980ab166498fb0ab664980abf86676d4980f866f0d203f866f0d20ab166ec4983166da420abf86da498fb036da4980ab16ec42fb036ec4203f86ec420ab16ec4980316e8d2019ba66584983ba66582193ba6649803ba664071dba6540613f165582b19316621d9803166ec491e3166ec212e3166ec422e2f036ec4203723f6ec420d03f16ec491e0316ec219312a6ec219316642090abf86498fb09036498090ab164071db4d650b202c6b960bec231660b203f8660b980316653d42085d664071d85d65293dcad1916653d00d4216600d4071d166420b03f166]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 200) (nx := stop_x_4) (dH stop_P 537 79 [0xddd166fddd5dddddea165f212fd0bdd1ebf1eafb7fe15fe220f521df521bfddeffe21dfeffedd521bfddb5feda9ffe96fe0b01b4f0e22e0221e0b8fe111e0210fdd1fef1fdf1b3f511521b2f34fe6c2516c5]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := ((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ (stop_d_5_3 ++ (stop_d_5_4 ++ stop_d_5_5)))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append stop_l_5_3 (LevelN_append stop_l_5_4 stop_l_5_5)))
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 829 = stop_d_5.length := by decide +kernel
def stop_d_6_0 := dS 1588 [0x1677282c9b815772865d031577280c9881577203c91497720c9c0d15772018c916772e9aad315772e970d31577269e0315778ce903157721e2031677ee72031677203160ee77259e031677e903169a7721e2031577872e901677279e031577cae903157725de9031577e9bc03157752de9031577e9088d31573872e9016772e903795772e90329577bbe9031572bd60d7203172bd72031672bd72031a9772031023f5772033be15772031ede67ccd720316772036be15726d72031626d720315726d72031f1d7720315643f772031c3ef1d760d7203f1d577203f1d55977a72031f1d772031f1d67e4d720156e4d7201f1d57e4d7203157720b2e1f1d57787203f1d577203f1d0a577c8203f1d577203f1d6857713d031f1d5720d2d31f1d5726d72e90317e4d72e90157ecd7872015772031423f578fe72031577203150ee7262f720315772031f23f57720d5d166720d5d156772e90d5d1677e90316b67e0d7e9031577e90315e2d760d7e90308577e9030855977a7e90310877e903108671b7e903157787e90308577e903080a577c8e90308577e903086857ecd70310857703d5d10857e90d2d310857b6d7e9031577e903159a7c4d7e9031577e903101d577e90881667e90881567ccd70388157703881f1d577a7e90183177e90183167e7d7e9031576a7e903157ea7e9031578a7e9183157d87e9183157387e9183157,0x720315533f772dc2f03157bfe72031577203151ee724d72010bd5775a2f203157aa720c9167720c916b97720c910bd6775820c9167da720c9167720c9162a772090c91677d920c9167720c9169a7208bc9166aa720c9157720c9165977d920c9157208bc91567720c915b978a720c9167720b0dc915772031a930d7720c91a967d8720c9167d8720c90a5772041dc9157dcd72036857720c916867c6d720c915722d720c9157d872c9b81577d1d20c9157720316b30d7720c916b6785e72031577203080bd57720c910867720c9080a57765d20166765d201567765dedd03157720315c33f772031923f57720c9d5d167b6d720c9157720c9159a7c4d720c9157720c9101d5784e72088157720881530d770c9881085772820c9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 829) (nx := stop_x_5) (dH stop_P 359 316 [0xd0d0019df6c49fe0e4d7ad2fe0e136fe1d6c1b0fede8fe0e36fe1d3b0fed4afeb2feb2fe36fe36fe19af002afe2afe150f195f33199f33d7a198fdd3e7add11dd10e41419a9a0e0663e1001e1d03196f0d6c1d0fedb0fe192fb0fe33110e3bfe6c3a2e6c194f3d1dfe1dfe6c03900192fd190f009ad3d9a9a999a190fd1e0befe44182fd1feabfe44e3fe30187fda1dfea8fe1d0330ffe16cf7a37a7a01e5feaafe118ef18cfdd39bfed10100e1fee1fe168facfe0118af2ad01167fd0dabfe00187f0abfed00ddada16bf0186fd8a8a179fd17dfe6fe3abfed0d17cf177f31d3117bf0d3179fd17af0e5fe16af2a2adddd0ddd3dd9bfed4e0bdfe9bfed39bfe1dfe14fed3d1e400b0fed0fe6c6c002a2a336c6c00e343dda1e4feaafe1d0feddbdfeda02fed1d991dd16bf16af3e01e3d0d0a9fe168f0ddd]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 1579 [0x857728275d36857728075d308577280fbd315772075d3149772075d39b57d8d08d72031772035be157728c2f03157b5e720315779a2f20315708d720311bd77270d3995678c039956728c03995708d72039959700e720316734e72031677203161ee77203153e677203996b97208b31996700e72031577203153e5708d72031677203161bd77203996597208b31995724d72016624d72015675bd24d72015734e7203157720315833f77239e0315724d7201996778720996672ca0399577203995b9724d720990a578a08d720317720392d99577bc03995672bc03995731d720399577a72039968772039968673a720399577eb203995738720199673824d72015738723996857720329995760d713d20357713d20355977a713d20317713d20316778713d20357713d2030a577c813d20357713d2036857cee7203157720315d33f77203f03f15726d72031997e4d72019957e0d720399577203995e2d708d7203085772030851bd77a72039908772039908671b7203995724d72030857713d0399085720d2d3990857713d031085720d2d31995755e720315772039901d577208819967703889908577282399685772813d031577280399085772031994977203999b5772031123f57726c2f0315730e72031577203130d597751d03156751d031530d7751d2031577d8e031530d7208b31530d7751d03c9157dcd72035597,0x72031dce5772031a6d67a4e72031577a720314b7720314b6756d7203157ea720166720314cd5772183192d57721831a96731d721831577a72183168772183168673a72183157ea723168573872181663872314b57721832956721831295772038be157f8d7203159772031523f57751d03155c7aa720315c705e7203167f8d7201667d920315c7208b315c67720315cb9746d720315c7dc720315c7f8d72031a97754d20315c7d872035c59772031f5d5c73872015c677203145d5c772032955c772ad203167776d2ad0315772031a23f577203013f1575fe7203157720315ce2d77203085c59772ad0310857720315c9a77208815c677282315ca977282ad031577280315c6b7720315c4977eb2075d357720fbd36]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 829) (nx := stop_x_5) (dH stop_P 422 279 [0xe61c9f0d3fed01c6fd0e03a3a0a9fe0e42e01160e0d4fe001c6fd0d1d00d3fed000ee1fe0168f1e03a3ad1e0110167f1c2f11030d1c1fdababa2e42eda0d010d004400e407fe01bffdad1dfe1dfe1910da4e3001bef1bef22fe22fe30e22fed0e22fe3abfe111bbfabfe1baf003e11aef182f5e11b5f031bbf0e9c1bafd07a301b4f7a41e9fed1b8f1b3f1036c6c0d440d04411b9fd111abfd95fe113e41a9f1b7f11331aaf9bfe0e9cdd39bfe11dd001adfe5fed95fe1e16c111b2fd94405e1d91001b0f01affd0111aff3e1d100d1adf1a9f0d1a7f18fe18fe134330e01acf1abf1a8fddd001a9f0d01016af1a8fd1a7f4d0e152f3344151f001d0e1dfe01dfe0e14fe83fe3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 1533 [0x20316cb772a803157787282016772820c3157728ca03157707e20315772823192d57728231a96731d72823157728231543d77a72823168772823168673a72823157727ed316857387282166728232956728231295772823152a772823102d577280316b67728316856b77283b8156b7e0d728031577280315e2d760d728030857728030855977a72803108772803108671b728031577872803085772803080a578a72831085772831085a97769283108577284a3108577c828030857d872831085772830868567283108685772803086857387283108577283b81085772803159a772803101d57728088166728088156772838815a97728388168577282cc31687728203916728cc03108772031cce5774e7203149772031499cd7e3d7203167203149cb77872031497720310a4977c82031497720316849760d720314977203149597720314967728231684977280310849772847d030857728bc031577247d03149772031d0d672020d15694e72031577203159cd77a720319b7720319b672dd72031573872319b57723b819b577038819b57728039b085772cc0319b7720319b497fa720166fa72316857fa703108577203112d6720380d567203180d5772031cb6720315cb7720316de5778720c0d157723c0d16857703c0d1085778c0183157a5d7203167720316cfd772183162a77d901831677d901831577872018167,0x2033d388157c4d720355977203158de77292f203157b4e7203157720315dfd71b720101d577202f2f3157aa720881677208816b9772088101d67758208816772088162a77d90881667208b88167720881630d772088165977d908815677208b88157720881a967754d03881573bd720315772088168673a720881577eb03881577203158fd7720315cd57723b016672031c8d577038808559770881086670881085671b7088108577038808685773b031085770d2d388157720dad166720dad1567720315443f772031d23f5770dad31085772088d5d167728270d31577288c031577cdd2031577ddd2031672823162a772803169a772a8031672a8031677]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 829) (nx := stop_x_5) (dH stop_P 458 584 [0xe621af0b7fed0219f0d001d0f218f0212f1e3f211f1e2f0d00b0b0dff011e0210f1e0cbcb58fe058fe1effedd1d00443e1010e01212fbffe210f20ff16af11a8f20dfd0fe11d1d0e400dd1cefd2a2adda011e020df00d82fe03bfecbcb000e14fed6c0c1fe4edfe60e22fe61f7f1e43e033601e6f208f3b8fe15fe206f0d6f3204f00201f1e0dd00e31def0208f01f6f4e0d0e7fe0b0bd0d1fef1d0300d1e5f15fe6202f044d3001faf901f4fdeafe0cbcb0203f00d7fe22fe22fed0e22fe01f2f66b7fedadfe1f0f4eefe41eef4200f01edf1e3fd1d0fd1ecf1e2f01ebf10d01eafd1e01d4f00154f09a9a3e02a2a000e6d3e0d00d01e9f0d6fe66d33d41f1f3322fe22fe33ddeefe0e22fe1eef0e22fe1f5f1f4f1edf1eafd1bffe3dc0fecbd41ccfcbdd6fe4cbd3deefe303402fe02fecb4402fe02fedd33dddd6fe441dbfecfe4d5dfe111cef1cbf330ccf153f1e45dfe0ccfdddd993cbcb0d01e3f00d1e01d3f004e30b7fe30d0dd1e1f1dbf00d0d0d5fe0d1e0401d2f0d0d2e033d1e3dd441d1f30edfe0d9a9a6600e6eafe0b6fe0d0e00e6ecfe4d3b6fe302fe22fe22fe4b6fecb0d008a8a002a2a11ebfe001d4f1d3fd0dd02fe1d1f0ccf40d0d01d0f0bffe2a2a33000e44e051fe51fe0d1cef4cbcbdd3cbcb009a9a002a2a66eafe3e0190fbabad01ccf0401cbf3dd661c5f1d0315fe69efe9efe6001c8f1c4f5e0,0xe0fe30d9003f0fe00e4d0215f0e101d033d600d01e6f1e0f0fed1e021df21bf33e3fed6efe6efede3fe020efe0feda0d0d0e4effe014fe0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 := dS 1539 [0x6720315b7d7720310de577d90316b677208b316b764e720315731d720316b77eb03156b77d1d03156b7777e203685754ee0d72031772030fd1577092f2031573dd72031577204f2f3157e0d72031e2d77270d3085672070d30857746e2030857e0d720308597e6d7203167d7d7203167720316dfd772031a4d677203086b977d90310867e6d720315772031a4d57e0d7203167720316e2d772030865977d903108571b7201661b7201567762f1b720157d7d7203157720315ade7766e2031571b720108677872008667200c3085777bd20308577203085b971b720080a5772031b3e57720312de57720392d0857725d0310857e0d72031a97754d03108577a769203177692031677203159fd7720364d1576c769231577203108d0d772020d10857724a314b57d876923157752d031085731d72030857720308543d77a72030868772030868673a7203085776923086857724a30868577eb03086857724a3168577eb03108573872010867387230868577203b1d1577203195d57720329085772030802d571b720b8157723b80868577d1d031085760d720d2d357720d2d355977a720d2d317720d2d316778720d2d357720d2d30a57720315543f77203c13f1577c820d2d357720d2d3685726d72031087e4d7201085772031ece577f82f203157b9d72031577d903159a72033d31562033d3159a772033d3157f6d203159a7,0x738d20356aa387201673872016b973875821663875820167387209166387d92016738720169a7387208b167387201630d738720ab16738720162a738720165973875821567d838721663872168663872168567387eb2315738720168677203ba5672031ba5772b03156720796566d72037957387207966f7d7203295772032958cd77abd203295772032995d5754e720329577200f2f3295766d72032957f7d72031577203158cd772032955977abd203157ffe72032957387202966387201296772bb016672bb31685772031fce57c9d7203157758d20315722d720355977203159de7c4e7203157747e203157d8723b855977eb23b81577d1d231685772031b7d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 829) (nx := stop_x_5) (dH stop_P 549 479 [0x1e124bf11f2fe00dd024ff441100df2fedddd1c5fddd254f253f11241f23cfd3cfe9c9c01d0d9c249f3cfe9c36fe00d0e0150f3e02afe2afe1c4f1c5f0248f23af335bfed0b8fed85fe33247f66fed0e4afe6efe246f6efe6efe2afe4afe4afedd00e49fe244f07fe036fe004423bf9c36fe03240f1afe61e19fedd1d0e42e011d010e04e1ddd10024afd3fe122af0e11aff442e116fe11d0f239f110e4d00e11e0caca00e1dfe1e1d0240f03e1d0d02e12e0dddd4e10242facfe0d0cd01e1001140d014e00e1010d1fdfca1fcfd09afe9afed001d016fe16fe0011d0112e02e1016fe0e10239f331e1d2e03a3a11018afd10030227f40e0197fbaba3314fe14fe1adfe00e3abfe11236fabfe235f001e160e9afe1e1d9afe226f182f119afed1fe66c1fe9afe33231ff0fe03236f1235fd7a330230f216f041215f234f22ff440300214f0d10d0441effe1d94fe1f5f94fe11acf1194fee4fe1e40011196f233f3319bfe1dd39bfe0e1dd00d94fe111f4f94fe225fe5fe1194feaafe01e122ef0d7fed001f2f01f1f011022df10d22cfd1041f0f9afe9afe0eefe01eef022bf022af212f1edfd211f1ecf1102fe00d3fe22af1eaf229f01bffe1d228f1cef0dd1101e9f0d6fec0fe00227fd44d225f196f020ffdcb083fe83fe14fe0ea8fe983fe14fe]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 := dS 1489 [0x3130d9a7208b31630d7729ad031577a0e203157aa720365977203f85672031f857798031567298031577203f8567798031567da758231577203ba56772b03156772031b4d5772093152a77203185d5766d7d903157741e2031572033d315677208b31597720316cd57720fae3157751d031567aa78720667875820167da7872016778720162a77872090167787d92016778720169a7787208b167787201630d772f3d0166711e20315772ca0166798e20315777bd2016606e7203157aa72035b9773ad20315772002e31578a758231677203192d67e8d7203157737e203157720315de57720b0d16672032fd1577203c3d5672031c3d5746d7203167dc720166758231a967720931a9677208b31a9746d72030a57754d203167720311de577203bbe1577a8ebc031577bc8d2f03157d87270d356d872036b97d87582316772031b8d67720316bfd7d872036597d87582315772031b8d57d87872066d872035b9772031f5d67720315bfd772041d16672041d156731dd3d72035772031fd1577209e031574dd7203157d3d7203543d7757e203157d6d7203167f2d7203167720316c7d772031a7d67aa720368677582316867720931686772031a7d5731d720316772031643d7aa7203685772093168573a7201663a7201567f2d7203157720315bde77237d031573a720168677a7eb203177eb203167720315afd77203abe157,0x72031f867758203f86775820ab1677587c03167798031667298031677589803167da758231677203ba6672031ba6772b03166c9d7203167dc720162a775823162a7758d20316772093162a772031b4d677203185d67720cad3167741e203167b9d7203167700d2031677d903169a72033d31662033d3169a772033d3167f6d203169a7aa7208b3177208b31b97720316cd67758208b3177208b312a77d9208b3177208b319a7720fae316730e7203167aa7203130d77203130db97f8d7201630d7758203130d77203130d2a7751d03166751d031630d7751d2031677d8e031630d77d9203130d7720]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 829) (nx := stop_x_5) (dH stop_P 613 580 [0x78f0d278f0d220f0606d400257f40d21ff6021efda01dfe287f03256f0315fe9efe9efe383fe83fe14fe14fe286fd14fef4fe255fd11e0fee0fe14fe7a30d19efda83fea8fe19df6efe1156fe9fed2fe40d254fd6efe6efede8fe19afbcfe21df0199f83fe7a198fe0fe30a8fe285f01c2f49fe10cbf29efda1c1f0253f0d49fed00291f1a6f284fd252fdd29df83fe83fe1dfe1dfed0d21cfda0da1dfee0fe021bf01c1fe0fee0fe0e4d4dfed4e9d15fed9274f9d90d1e90e0b9000b0bd251fd294f927ef277f250fd293f292f6d06d83fe83fe1dfe14fe1b9f14fed1e100231fd1b5fdfcfefcfed273f1d94fed283f1d1d94fed19fe19fe27dfd1f3fe100caca0e022ff231f1282f33d1d95fe331b5f11b3f0e6efe280fd1d94fe1c2f149fed0110dff014e02e1331100d94fe11203f94fe0e11b2f11281f18ef94fe18cfd122ef6efeda1e127ff18efd95fe3e1d0d27cf27df00d01e1d5e00ebaf3fed66d0e61c0fcaca040d278f0e69a9a1e14e611d0d614fe021af06601b1fd44e10e611424ff4dfe11273f44d271f4dfe30272f24ef604631144d09d0e01e1d2e00e116fe16fe09166001e4d4e01e1330e126bf26af0e6f2fe4dfe033dd026bf10d2afe2afe26afd3024cf269f24bf00268f155f44d267f04040d10d040d1dd01122bf200fd4fe11b0f11333e16fe219f265f1133010d19fe19fed00e124af218f219f0,0x4028df7afe260f25ff17afe2b9f2b7f2b2f36fe04d032b1f25efdd0315fe295f80fe28cf80fe2b0f2acf275f26cf25df80fe258f80fe80fe020af80fed2a4f2a2f80fe1a1f15fe15fedd25cf003080fe221f37a25bfdd80fed2acf0d2aef27cf2abf66d0d5e01a0f07fe07fe27df028af066289f3e019ff1dfe1dfe288f0f3fe2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 := dS 1520 [0x12957ddde820316e82a80316e82a803167e820316cb7e82a80315728e80308685728e808816628e803e5d085728e820a8d167e82cc031687e8203915e82033916e8cc031086e82cc031e5d7e82cc03a8d1728e8203916e3de820316e8203149cb7e8203168497e82031e5d497e8203a8d1497e820314967e8203149dde7e8bc03156e8247d03e5d57e82031d0d6e82020d156e82039be5d57e82031cde6fae820166e8203112d6e820384d56e820380d56e82031cb6e820315cb7e820c0da8d157a5d20193167420397d66498031662019316cfd7420183f86742b03166420397d5649803156498031567aa78420186778420ced167420a0d1664204be166a5e4201666a48c03566a784206642091d16656d420166d9d420356ea58420167ead940166ea1ed420167ea7420167ea201916642b031566a4bc03563a42018167ea4201686738a5d4201673858421816738d940181673842014b6742018796666d4203295774218329574a80183164a801831674a80183157ea2840166284018391666d72aad315771ad270d315771ad2031577add8c0315776dd8c0315778c0ded315774ed8c03157788e8c03157382f78c0315778c69e03157c82f78c03157788e20315766d78c03157482f7203157aa7207be167720e1e3167729ad031677a0e203167aa72036b97710d20316773ad20316772002e31677582fb03677203f866,0x2842084d66420384d49642cc0380d6420380d496e8420380d5715d20380d56284bb01664bbcc031642d2cc031642d2031496e3d4201cb65842031cb77b2f42031cb7742031cb7201931cb642031633f6784201cb642020d156384201cb642079c0d567840c0d0856403c0d08685742a8031cb7e842031cb715d2031cb62840881cb6420c0d3916e3d420c0d16fa4201cb6420c0d84d56e88c03156d3de82035597aae8203167e820316b9758e8203167e8203162a7aae8203157e82031659778e820166e820315b97e8203192d57e82031a96731de82031577ae82031687e8203168673ae820315738e820166e82037956e82032956e8203]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 829) (nx := stop_x_5) (dH stop_P 698 694 [0x221a1a502ee3ffe0e20e00e20e5eafed2e20e51e070e077c4fe58e0d1e700551ccf2a004771cbf65227052eaf5de3ffe1e0d0e53e04e71e00e54eba0e0555e655003772e9f58e0d1e7000e5d1132e5f030ad2e3f5d03356031e0ad500e595fe95fe11330e00e595fe95fe0e62e4f00d0d0e0332e2f56e00e2a00d62e2a7e050055d00e32d0f554e055dafe00505d03052def560e5d305502fe2d5f5dfe1e0d4e51e302d2f95d2cdf02a2a2daf2d5f45dd550d0d0d00e32d4f7e35da2d3f5ddadda7e30e50a0a1e05e5da2d1f0e02e5d3e3d50a0a2d2f33ddd5055053e0501e5d0d2e00e31e600e62cdf00e600552e9ae05500330e02cef54e00e2a3e0d62e2a1e00e0a3e02cdf00d012ccf14fe14fe15fe1e2d8fe0e51cafdbefc9a9a7a2cbf27e1dfe22995efc0a00068f1e0220e1226e02e4224e022e60e12e6226622e00e50e01e52e4226e022581c9f3a2e20e1a2e0d9fe5d057721c8f2c9f1e09a9a511d03a0d9a9a000e9a0e3ace0d4fe00501c6f0e11c5f1dfc5d001c4f0539fed3fe2b557700e50e050553e00e3a0e0111e52c5f5e05d02c3f0551e052c4f0056600dd4e055050e30e055d033e00cf1fe4d61443dcb61132a12bdf0cd33d131d3a11d1e0c0e160290f0328ff049fe0e4d263f7afe7afe40d223f40401a3f262f144dfe2b8f2b3f296f7afed7afe261f7afe259f0e7afe222fc3fec2fe7afe1a2f9c9c,0xe52e00e2add002e9f72e52e02cef2a02e2a002e9f1e7001e6d1e4a1e64e00e2a1e0dd6e01e6d1e4a5e6d1e4a1e61e06600d24e67d5]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 := dS 1546 [0x3294968920314964209be15642070d31497420343e56e3d4201665842031497ac2031496e3de8420317e3d15d203166928403149728403086849742a80314970ed20314964bc031496082f42031642031e3e66c78420666c408816642031d0d6420003f156e72f420316742031d0d7201931d0d6f4d42031d0d738e2031d0d64201cd17fd64201cd1d0d6b72f42020d1642020d1fde6742020d157201920d15642031fde67a42020d1642020d16642020d17fd642020d1d0d6f4d42020d15738e2020d156f4d20317fd6f4d2031d0d6f4d201cd156f4d2020d1566c4203916e842031d0d715d2031d0d642cc020d1642020d1496e842020d15715d2020d156f4d2cc0316f4d20314962dd4201664202c9b66c5e42035640371d9b56a6e4203563842019b678920319b57408819b664203919b64cc039b0862019319b4974201cd9b56429d2f0316427d2f0356c7e2031496fa58420167fa42016867fa4010866fa4030868574203bce5674203112d720193112d642d4203112d758e203112d6fa42084d66420384d12d642031033f67a420380d6420380d667420380d572019380d56fa42080d6642033fd80d6420380d12d642d420380d5758e20380d56fa423b166fa4bb01664bb033fd16fa42d2016642d2033fd1642d203112d642d20384d5642d20380d56fa42a8016fa42a80167fa4203916e84203112d715d203112d6,0x2840329085728890310857284030802d571b2840b8157aa28408816728408816b9758284088167284088162a74a8088166284a808816284a808816728408816cb7bdd40881664a808815672840881a967284088168673a284088157a2d2848816628403158fd72840315cd572843b8816610e284203917284203917cd72842039168758284203917284203912a728403994d1642a8039162842a803917420391cb628420391cb769284cc0317284cc0308687284039108628408839164202be1664209be14964f8e031496201931499cd7e3d7420317e3d2019316e3d42092e36e3d420343e642092e3496420343e4962019310a4975b203149607d2031496420379496420]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 829) (nx := stop_x_5) (dH stop_P 758 786 [0xbd0b0b2c3f0e0b35fed0b0b1def4e0b5d500e572c3f2d0f0b5e70b770e01e1a773eba1ddfba0550b002cffba30afec309f1dbf7c2d5f400d55d5d0e5d1e3d5fe8a8a2e52e8a2fff0e5d775332d4f352e35533000e50e0551ffe001ffe1ffe5e00e14e01e266221d9f8a9a9a09a0e60622662eef1e2663e22eef3e2661e2667e0c4fe1e77e01e2663edfe1e21e60e20e14e60b5523352e09a9a0e6068ecfe40edf61e520b0b50a0a1e055b6fe8a5e09e2307f26e0306f3e0d26e0303f1e21e0d3e2101ee01e28a008a08a8a1e0227e0229e04e24e02a002a02a2a0e26e08e24e0229e0225e022be05d0055050e00e8a551ffe1ffe002fef73e0304f8a02e8a0e00e8a1e62fef1e4a1e64e00e2a1e6d04e8a1e00e20e5ebfe2a4e20e51e2303f24e0302f3e0d22e03e2d2ae0551d4f0e51e27e01d3f2a0e5d75d50e7c000e8a4e52fff5ecec5ec51e8a1d2f0e8a3e55e8ad50e8a1d1f8a229e03e6d1e77e0d5d050efe0efed2faf1d0f46a6a770e52faf2a2abffe2a30e7444e56a6a0e5d1cef46a6a1e09a009a09a9a1e0550040e72e9f1e72e02f9f2a02e2a002e9f1e75e04e24e01e2a02a2a55002f3f1e72a2a6e02f3f1e77e0559e055002f0f7ae02f0f1e70055002eff1e72f9f54e02a2a002eff1e75e0d62e2a1e05d05002f5f52e05cd02f2f1e05d050b2f4f22f1f550040e52f3f1e70e02f0f002eff9a02e9a0e00e9a,0x1e9f1e4acbcbd6fe4a6ac0fe6a20322d02d5d0381e6f3b553e0d2d2d0dd0e01e5fd0e5d050052e02eaf0e05d032eaf02defd3b2eaf0e03b0e53e02b7fe31e3f6a01e2f0995e0900e50058e04300f2dcf4055301f700530bfd770305f42dbf405309f1e1f7c002daf40b2d9f0b5d051a051e0f0b2d8fba55005d1e5d531dff35535fe1e530ff0e532e50044d301fddd0e50b0b70b0b308f0b0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 := dS 1568 [0xb01086643b010856743b0308685743b0308c8d5734d3b031085743b0881086734d0388108574257d03167284203f86700d2840316728fc0316648d42a8036e4e42a8031742a803f9642a8031f974a8980316aa42a8031742a8031b9742a80312a748d42a803674203f96642a803f96742a80391674a80319a64a803169a74a898031672842a803f97284203f9674203bce66284203f85728fc03156742a803159748d42a803574203f95642a803f9574a898031574a803159a7284203f957aa7828420677842a80167842a80167284ca0166e6e42016642031a33f64257d0315742a8031a9742a80316873a2842016738582842167382840169a73842a80163842a80167284207966284032995d57728423295755d284032957e8420329574a80316b64a80316b6731d2840316b7284070d30857cdd4030856d7d2840316728403086b974a80310864a80310867e0d28403167284030865974a803108571b28401661b28401567d7d28403157782840086628400c3085728403085b97284031b3e572840392d085728ac0310857e0d284031a977a692840317692840316728403159fd72840364d15790d284a310857692844a315790d280310857d8692843157285b031085731d2840308572840308543d77a2840308687284030868673a2840308576928430868572844a308685747ed030868573828401086728403b1d157,0x54d40881664203f2e5597420f2e1664200ce1665b20881663bd42016642003e166eb40881663aeb408815742031233f6a2dd940881674208e2f881674208880d6642d2088166aa423b0167423b016b9758423b0167423b0162a7f0e423b0167423b016597423b016867423b01c8d6734d23b016634d2031c8d57fc23b03157423b0101d67f0e42088167d943b088167c92f42315634d203159a734d203101d5734d208816634d20881567e6d408816640881a4d664088086b96c4d40880866584088108674090881086740881a4d5640880865966940881086744a0388559744a08816644a088156744a088108671b44a08815790d03881085740880868663a40880856a2d40881086743b0308559743]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 829) (nx := stop_x_5) (dH stop_P 804 962 [0xffe6ffe312f6ffe310f8dfed0e6ffe8dfe8dfe2c6f8dfe363f20bfdd8dfe0a034df6ffe5311f058dfe337f55343f4e53b55d50e35fe30ef0020afd55d5d400b0050ad4405333f6705208f1496fe5320f54e2340f0e231ff28207fd1235df8dfe35cf31ef356f04d00b35bf31cf35fe3e53b533ff5005d5d55d5d206fd0b0b0d3b3b31cf5d535fed30df31af2f8f6ffe22c6f2e1fd319f8dfe22f6f22e0fd0e24e00efe299c3f7fe52e0a0b0b5331f14496fe556e2205fd6ffe6ffe19ffe8dfe33bf351f01e5d0ad00d6ffe22dffd2e5f10e507ef055d0e5cdfecdfe5cdfe5204fd5cdfe0e055d5534af1e52cdfe532cf50b12349f55203f2add0e50e6a2e5002e29e0232bf5660e0b5202f348f00405328f201f327f200fd2002e4f10e572e3f9c0ddb8fefc33ff35dd0325f0e0d00d033ef53e0d002f2f2e01d70dfc1fef0b33df022f1f00e52e00e2add00c4fe72e52e02e2f2a02e2a1fdf0e4a33cf01d13e50b566000e5d50e0b1faf0b3b3b0badfe99c1fe7c7c1e51f7f2a3e5334f0ad0ad333f700330f5e532af55328f325f5d55d50e3308f5d0b0b1f6fdd55d32ff32cf44332f0a8a8a331f7d55d32ef0e41f5f2add0e580e5dd551f4f2ad0e50e6a4e5d7fe7c7cd41f2f0e41f1f3ecd329f8d11febb326f0e22fe441f0f44eefe7c7c1eef7c7c327f1edfd6a2fafd1ecf0e4abb18fed7c7c1ebf1eafd1324f55d4a4a,0x21af33e81e0812e82e03e813e03e41e73e00e40e01e83e082fe82fe22219f2a2e76a6a0e5880e51e6a4e0218f2a1e81e00e26e0530e6500e70e01e73e00e70e01e71e058fe58fe000e70efe06fe06fe370f06ad14fe14fed2fbf0d037bf0b6ad015cf0e436ff2a2a36efcb6a6a36dfd0cb1e036cf1e01e51fe15bf53d0b0b2b50180e14fe2379f32e0cb960cb0e0d0036bf1e01e51fe82fe82fe660e72f0fe5bfe1e210e50e05e2322e7377f2007264fe64fe216f64fe0e2333e23e72e1d22374f7370f11215f10e22e00e22e011d0efe0efe2d55239fe302001206fe06fed15e22e0a77264fe64fe214f64fe5e25e71e01fe22372f736ff11effe12b2000e6a372f6ad0e6a0d000e36e06ad2022ccfeccfe6a6a371f120d2e2334e202e122110e202faf36ef11212f11e0211f10e22e706a226a6a36ff46ad06a6a36ef0efe06fe2b1e6a36df0e5cbcb210fcb36cfcb6ad44d5cbd1dcb0050e6a236bf10dd0e6ffe4339ff6fe5321f8dfe22fcf22e6f9c347f3b30d6f81e0a346f50d6fd35af357f2e530e5345f550e4313f0e596fe96fe596fe520cfd596fe1e56ffe2e5301f6ffe6ffe0b0b5d6ffe344f6ffe556]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 := dS 1597 [0x20d10857424a036b977dd4203167424a0365977dd420315778424a066420be2f356424a035b97424a70d30857e0d424a035971b424a016778424a008671b424a00a5728d42315628d424a315724a9ae314b5728d420315724a19314b57e0d90d20315790d20315e2d760d90d203085790d2030855977a90d203108790d203108671b90d20315790d203101d577890d203085790d203080a5790d24a314b5790dc820308573a4200866694bc308685790d24a3086857a6e4203685769424a3685790d20308685790d24a316857e6d38420167384201a4d67385842108673842091086738d94010867386942016738420086867420b1d166420b1d15674203b1d6857420b1d1086738420b1d16738420195d67fcd420166fcd420108676942032957384202908674203b1d2957892030868573889201086789203b1d15789203195d578920329085742031333f6420b1db8157d1d40308685736e203159a700dd9403157fc2c5d03157d9fc03156201c3159a7201c3881571b0ad420157192f203101d5710d420881673ad40881660ad420881675842fb0886742088f8665842088f86758428ed01675842094d1674980881665849808816742088ba6642b08816621d208816658d40881660b208816658d94088167d94090881674088185d6643ed0881660b2088156742013e166ac20881664203223f5665e420166420fbe166,0x742031b7d7201931b7d60b20316b67d82f20315e2d7e0d8bd4203171ad4070d308574204ae31674201ae3167b92f420316710d42030867d7d584203175842031a4d742aed0316796e42031670b203108674200fd1664202ae31673dd4201668bd4203167e0d5842031742aed0315796e42031571b584201671b420901671bd9401661b5842015742c9e016642031143f6e6d784206678420a4d66785842008677842090086778d9400866449d00c3085710d42030857420203f15669d94031674203ae3167a92f420316769d94031574203ae315742064d1666942064d167694270d308571b694201677869420086742064d108676928d4231576c6921931576942031d0d729d42031d0d720193108d0d76942020d15729d42020d1572019]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 829) (nx := stop_x_5) (dH stop_P 896 601 [0x539ef770376f00773a1f039df375f1e210e70e20e0a8236f01fe77002258235f5afe2e20e1a04a4a20a0a991cdfe18857258d100234f5bfe0e852252e2ae0231f34fe2200e5d1e239ff200551e64fe230f2e64fedd885520058d12222ff34fe2e83e5cb022661a1a30100389fe89fe801e72e2b1e1a329f1a22df0c2b2b1a78556a6a50e6a000e2b539cf39bf396f39cf50d039bf50d07cd1374f399f373f11337c1372f00ecefed7e02ecb3e0d395f0a258394f11e0556a6a393f150e2392f397fd22cf396fdcbd00394f0393f371fdd0d01e2001e8327f822bf13e26acb2a6a0326f50d01e87fe1390f550e0c2022af138ff2faf1a1a0a87fe001e2b38ff00d2e99fe0e2b324f99fe0c0c229f0c1a1a1e4a0d1228f00e6a0e2bf9fe738df0c2b55001e46e00e2b0c0c0f9fe170d1038df0170d12e01a227f7c7c14fe9883fe355338cf0b0b283fe83fe38bf0e85339ddd937af1ea378f801a1a0e5223f5bfe1e72e051e6a0efe388f5896fe51e82fcf37ff881e2321f8222fd59fe1387ff8fe8384f0dd14fe14fedbfe0b5d14fe14fe553b3b1e537ef03b3b3e50e0221fd553b5dd502e70e01e73e00e70e01e75e00e70e01e75e0220fd3e81e077fe77fe19fe0e0381f00375f1e082fe82fe0082fe82fe85839fe553d30e00e24e5002521ff5bfe3e8d28e0663e41e73e00e40e01e73e0226622660e70e44e60e70e0221e0,0xba070baba0baba664f1fe460d7701a1ad707517aea1a378f1a1a27539ff2377f087fe]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 := dS 1531 [0x4b5d03ba567a42b0316742b031572b019315642b0387d5642b03ba5621d42b0315718e2b0315621d20387d5621d203ba5621db5d0315621d2b0315638420ba66894203ba5786d203ba563842b01668942b0315786d2b031563821d201664b5d03145d6584207966420907966d942079664207969a638584279663858420796738420979664207962a6da420796642b03795621d20379564207945d664e8e0315638bbd20166f7d20193295748ad0329566b2f42032957201932958cd7ac2032956ac42032957abd20193295748ad031565b20329563858422966385842029673842092966420ab2966384202995d6742b03295621d203295621d42032957bbd2032956fa4207966fa420296642d4203295742037912d642032912d6894203112d786d203112d63842080d6689420380d5786d20380d563842d2016642d203795642d2032956aa42bb01675842bb0167d94bb016642bb016867edd4bb016642bb0796642bb029668dd4203295742bb012967eb89203157385889216638588920167388920916638fa2f89201678920ab16638892016867388920193e673889269d016789203ba56892b03156892079658920795668dd89203795789269d0379573889207966892032995d578dd89203295789269d032957892032993e573889202966fa892016689203112d68920380d56892bb016689bb69d03157d1d4203916,0x38a5d58421673858498166385842981675863d42166385863d42167385842fb06738420f866384201f8673858420f867385847c01673849801663842980167385849801675863d4201673842091b4d67380b209166385842091638584209167384201b4d67380b201663800d421663800d4201673842c5d16638fc20166384209ab1638420912a6385842f85673858498156738420f8567384980156738ac20166d8384206b97d8385842167384201b8d67385b20166d6d38420167384201a7d67aa384206867385842168673842091686738eb4201674203ba6674203ba5720193ba5655d4203ba5721d4203ba5718e203ba5642093ba564b5d0387d56]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 829) (nx := stop_x_5) (dH stop_P 932 849 [0xc9c0bfe0724ef0eead0e01e46e0f2feea0bfe0d00fe3c8f024cf1e06fe24bf10ddeaead06fe06fe24af1e59e3afeca3e3afe07ee01e29a3e1dfe0dee070e070ecaae070e0773bcf5ae070e0773bbf7ce0eaea7070eaea00eaea249f9c001eeae2feead0e799fe99fed5d5d01e9c07707b7bea00e7b0e07b7b4e0d02e19fe72e51a5248f34fe34fe1a1a2e5051a0e51e34fe3e7d5502e1a1e51a2e01fed501fe247f01fe77007d1ad3e700fe00fe0241f9c9ce2fe0d03a8f9c00fe7077005e711e06e7ea0e703e1a3e4c240f4c701e700771bfe70e099fe0e03bcf0e03bbfca02eca00d1e71e0d62e07fe6e76e62eca0e61e070e077117e03baf2223ffd1e02223dfd3e07d1ad0e72e1a22023cfd1d0dea2270e03b3f2e76e05e7d701eb3fe1e1a23bfdf9fe579e0550040e7c4fe1e72e03b1f2a02e2a1e7001bfe1e799fe76e0c4fe1e77e070e0772a2aae070e0773b1f54e01e117f00d62e2a1e0771a0d5d02050023afd3e00e150239f663e01e1a0e51e00e1a552e02e3a1e1a0e10e1a74e01e7007d1ad779c9cd7036fe36fe1d0d3a8f3cfe75e00e4afe2eca1e71e01e1a9a71eb2fe3e13a5f117f117f3a4f2a5e01e1d7701e11e1a2e12e0ca77d6e1003a6f3a5f02e15e61e4a770e6dd771e12e74e00e10070e077112e01177007ffe1e7114e09a9a5e01a1a0e11a1a2e01e5ffe03a4fd055770e00eba1e50e1a4e01eba,0x7dfcddd3d3f3d6fdd1a1add3bef3b7f3acfd3f2f3f1f9cd1a0e23d5f00fe2dd0e73b8f0721ad00fe23abfd3d8f262f9c0bfe3e7f3defea00fe0bfe3d4fd7261f259fddd59fe59fee2fede2fe3b5f0eea2fcf3aff3aafd77260f1eea3d7f25ffd13e6f3ddf3c6f2025efdddfc3c5f3dbffc3d3f0343f3d1f1a25df258fddddd35fe35fe3c4f53bdf3b4f2e53a9fd0701a25cf185fe2e53d6f25bfddd03c3f3daf3d5f25afdeaea000fe2dd03d9f3d2f00d002afe2afe7e0dd770d1e0d03d2f9c7d0d20257f0e7bd003c7f001e4afe77fe77fe3c2f19fe6e00e2afe2e1addd3e1a22347f1a256fdfc185fe3c1f278e01e7346f1a85fed333c0f0e7552e1a3e03b3f0e72e070e03e7251f0e0efe250f0e0a70e01e46e0d24ff40bfe113cbf9]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 := dS 1525 [0x3ba56ac2b03156ac20b0d166ac25da9e03157dc4b5d0316f7d4203c3d64203c3d6674203c3d5720193c3d5655d4203c3d574202fd166dc1ed420167dc7420167dc2019166dc420eed66dc420c3d664249e0166dc58421665849831a967dc58420167498031a967dc42091660b20931a96758420931a970b2031a967dc420b0d16d810d420367d85842ab167d8584983167d8498031674e8e03166d8584983157d849803157d878584266d8785842067d87842096678420b8d66ffd7842066d86bd420664201be16695e420166584241d1665842041d167420941d16631e42016642031b33f65b42031d0d748e2031d0d65b42020d15748e2020d156784252d066585b203167d8785b20666bd5b2035638d5b203565b2041d1665b2041ddbe1575b2031d0d65b2020d1565b52d99e031574203f866427d03166f2d4202c6647ad031664202c6c7d65842ab1686758498316867f2d584203175842031a7d749803168670b209316867584209316870b203168674203f856427d031564201fd1664dd4201660b209316857aa3a420663a58421663a584201673a42091663a4209016747ad031564237d0166d83a4206616e38d42035738d4289e03574289e03685738deb42035716e42036857eb4088d368570dd4201663810d421663810d4201673842bad166385842fb66d6d385842167385842f8663858421f867385847c166,0xaa78584206778420f8667858420f867785847c0167784980166785849801679bd420166589bd420167da78584201778420ba667842b01667821d20166c9d7842066aa784209067784209012a778584209017780b20166780b2090167b9d78420667800d4201677842c5d016778fc201665842f3d1665842f3d016742f3d09166d942f3d0167420dae16656e2f3d01665842ca016742ca090167d94ca0166478e20166403d03156aa10d420357403d0315b97e9d20315b978a5849831678a49803167e8d420166ac4203ba5728e203ba56ac42b0315728e2b031565842b0d16658420b0d1674209b0d16617e42016676d425d016658ac203167ac2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 829) (nx := stop_x_5) (dH stop_P 1022 838 [0x2f15fe1e2008827dfca4e20e1a7e07221a1ad0227cfd720ebad22e00e13e0332e0772233d5e02e29e00e20e68827bf421fbe2668827af1afecaca2d1e1afe6caca64e20055f3fe4c11e1afe02ee79fe1e2662e26e61eca20e620eca2e62e11a1a6e6788420f0e72d56278fd78841efeaea6b6b5d5277f2ce63ccf4ea7ea07741df541af41cf275f5419f418f15fe0e24e05274f90b1e08dea0e277b3fe220273f9c0d127b3fe26e0118f223e01e8272f2e9c0024e0d0e20e00e24e0417f104e12e24e02662eca4e61e07221a1ad02271f9c9c221a1ad22e02e200ee0500883e02e3a3cbf12240d20e022e011417f2200d24e02e200ee07e0bfe1e23caf0e5270fd0e2410f22d21e8d28caca26ffca221bfe0e20e12e22e70e526efd2240cf2e2ea22d0e2d2826df4ceaea06fe06fe40bf15df5d2740ff03c8f06fe06fe40efdd40af5d26cf409f019fe408f006fe407f003c7f1e0bfe22993e212e20e4c1e826bf4c2e278826afca4e20e1a22269f10e72e8d222e8408f788d0e72408f27268f9c9c88d71afe1afe0e2408f0088d2afe22d1e0267f2afed1e2afe22266fd2e20e1a50e1a265f3a20e023e03e102e73c9f264f1e4c0e70e0551e1a0e73eff1ad1e7223ccf7263f9c0bfe0dea276e00e73d8f70bfe3fff3f9f1e700fe00fe3c8f0bfe1ad00fe3d4f3d7f773fef3f8fdd3bff3b8f3adfd22700dd1afc1e1a3f3f1a,0x8432f1277b7b14df0e20e528df9c2e2ea88eaea8430f2ea28cefe85429f1a42ffd541cf2e528cfd5535fe0e5427f0e541df5d8428f542ef0e2eaea228bf9c4e20e52eaea2dd1cdfe42cf1e2005528afca2e20e1a0e20e5289fd2e20e5220088112e20e1a22288f1e4c0e840cf2242bf10e013efd15ef010d19fe019fe19fe39df95fe95fe1177fe77fe0e019fe19fe426f95fe95fe0019fe19fe0e02258287f01fe1e8001e52125195fe2120e095fe10e00e20e70e5895fed2e20e50022000eea20e7dd0283f9c9c270d2016e01e501e150223e04e22e01e1cdfe121a2850058d122282f34fe2e80e51e1a118e01e5995577425f27ef5423f42]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 := dS 1536 [0x31675842fb0903758420903f875842090ab1758498090317584209312a7420903f86749809031674202cb4d6642093ba66aa0b2031670b20316b970b203162a70b2093162a70b582031670b2031b4d670b2090803f1670bd92031674202c85d664203a3e6655d43ed031674293d0cad16720cad19316700d4202c16700d4293d016700d420c2e16700d49803167f6d00d20316736e203169a70b203169a700dd9403167fc202c16658fc203167fc20903167fc293d0166201c316600dfc203167fc2c5d03167d9fc03166201c3169a7403d031567d8d5842fb03720193f856d8d584203f8747cfb035647c03f856acd49803169801931564ad9803156f0d9803156acd584980317498fb035649803f856498031f857429803f85720193f856747cfb03567aa498031574980315b974980316597acd49803167dee49803167498031e33f6798019315674ad98031567f0d98031567498fb0356749803f8567da58498315758ec423157da582193157da4980315758423ba56584203ba571ed4203ba5720193ba5677a42b01665842b031571ed42b031572b019315670b2031b4d57ec423156ec4209315720912e3152a7ec4203157209193152a7420903f8574980903157aa0b2031570b20315b970b203165970b2093152a74203a3e560bd92031570b203159a7fc20903157201c315677842a1e06678429ad066aa09d42066,0xd6d4980316749803f866498031f8675849803f8674980ab166584980ab16758f0d203167429803f86742980ab167da58498316758ec423167da5842fb037da584203f87da58420ab17da58498031758ec420317da49803167e8d420ba6658423ba66584203ba674293d0ba6676d420ba664202cba66420b0d87d66420b0dba664b5d0387d664b5d03ba664b5d0b0d16642b02c1665842b0316742b93d016642b013e16676d42b016642b0387d6642b03ba6642b0b0d1665821d20316721d20387d6621d203ba6621d20b0d16621db5d0316621d2b03166420eed62a6584983162a749803162a758d20193167ec423166ec42093167ec420316ec420312a7ec42]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 829) (nx := stop_x_5) (dH stop_P 1075 751 [0x6e00e70e01e75e00e22e00e24e02e24e02e24e077221a1ad0e24e02e24e02e24e00e26e00e24e06e2ea0e263e83e4c2adf4c420f541ef2acf382f09a9a2e277221a1ad7245dfd2742cf6e0dd0e0d0d67d06722abfd1221a1a53d8f06fe06fe461f3d7f462f2006fed714fe14fe460f3d6fdd5673d4f0efe245cf9c3d3f0a545bf15fe1e241bf24e0d1e02e24e042bf077fe19fed66d3d2f2afed77fe77fe0d19fe003d9f02afe2afe381f601e23a0f0e52d0e2d552aaf34fe2e22e0380f1e012c7f458f9a9ad2dd0d516c77516c714fe14fe454f3453f3d1f3b5d15fef5fe3cff6cdb4fef5fe445f16a8fe7a6bc7a0e1a83fe34e72d2e2d0e580e6c450f715ff44df5223357755344cf7a3220e70e250e15bf6c44bf22baba42afddddd3cdfd7a7a443fdd38afdd369fd7445f23359efe9efe770e53444f9efe9efe2e7283fe443f2e85ba33ddd1e0a3e4dfe8dfe8dfe0e89fe0e9cefecefe9ffe899000e50e0a02ee15fe1e51e91e7bfe5440f0a0550e92e5991e5dddd0e7bfe90efe8dfe9c94dfecefe52e0a0550a0a0b0b1e15fe0e0a350f0ad43cf43df27721a1ad0e145f294f543af0b590b0e4a77221a1ad02293fd77266d00e3afe6600d24e6d55266500e1dfe0e788d2434fd2bcfe6292fd1885bcfebcfe299c590b061e19fed4e0bc9553433f0b0bba9d38bfba0e74e06e70e850e8290f2e01fe28ef10e7272e83e1,0x40efb5feb5fe35fe89fe43efb5fedb5fe3ddfb5fe8dfedb5fed2b2fddd0a5430fb5fe3f8f5b5fe47ef81e0a477f460ffcfc0bd552b1fdddfc460fdd533f4fb4fe44df5fbfe547bfb4fe58dfe2f8fe8dfed384f9cd0b0b00e0b553d471f425f47af277221a1ad7478f96fe476f479f8dfe475f7d0477f0b474fdd3b473f0dd0d0d2b0f546ff423f3b546bf15fe1e200882affd2e20e1a221e8007221a1ad0722aefd7221a1ad2e26e020e00e22e04e24e0d1e02e24e02e24e00e26e02e26e02e24e02e24e0d1e07d5221a1a50e2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 := dS 431 [0x42070d31afd748c031d0d6b7e8c031566ddadd40315744ed0ded31571a2f8c0315610d420d2e16710d42ed03167403d0316610d403d03167aa10d420367403d0316b97e9d20316b9758427d031671dd420f86610d4203f8671dd58420f8675827e4201675842fb0ab67d6d420ab167420abf866420ab1f86758420abf86747cfb03665847cfb036747c03f8665847c03f8675847c0ab167a5d4203f867a5d420ab16758420397d67aa498031674980316b97498094d166f0d9803166584a898031758498094d16758f0d9803167498fb036658498fb0367]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 829) (nx := stop_x_5) (dH stop_P 1162 254 [0x52c2f222c1f8a0e5d114a2fd1ecb0eea49bf01a49efd1a801a51e0a404f2e52bbfd55d405f49af5d077ea770ad19fed403f522499f3b3b0e20e0a2baf163f2e2ea88ea3eff2d8d0efe0efe8489f2ea21a5498f35eaea706fe06fe0bfe494f47ff06fe0bfe13d0e0efe0bfe479f462f0bfe0bfe9ffe9ffedf8fe2b9fd1eea0bfe462feaea493f47efcefecefe3e7f2e89fe96fe96fe2b8fd89fe89fe3fff89fe494f859ffe9ffe883e6f162f882b7fd3fef96fe162f493fb5fe1a0dd0fc96fe259feb5fe04492f0fc3fdf122d85432f535fe0ad5535fe35fe1e537ef5531cf2e533552b6fd551e0a3e1f0e5361f355f1e5b4fe5d5df5fed15fe15fe35fe48cf5488f5483f035fe5487fdbfe33fafdd5484f5480fb4fe0a0a478f461f3def6e52b3fd1e53f9f461f547ffb5fe96fe]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5))) ++ ((stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)) ++ ((stop_d_6_9 ++ stop_d_6_10) ++ (stop_d_6_11 ++ stop_d_6_12))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5))) (LevelN_append (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)) (LevelN_append (LevelN_append stop_l_6_9 stop_l_6_10) (LevelN_append stop_l_6_11 stop_l_6_12))))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 1840 = stop_d_6.length := by decide +kernel
def stop_d_7_0 := dS 1644 [0x315c6b7720310855c08720388155c08728203155c08720183155c0872075d3685772075d30857720fbd31577282075d3150872075d183150808d720315708d72031995087203151bd7720319951bd0860d7203995772039955977a720319977203199677203199560824d720315724d720319950872031990bd50878720399577203990a578a720319950872031995a9087c8203995772039968577203199685083872031995087203b8199508720319956b08713d203157713d2031995087203199f1d5087e1d203995772039908577203199085087203881995087282031995087201831995087203c915590884e720315772031530d77203c91530d08dcd7203157720310bd577203c910bd508720c9166720c91567720c910a578a7203c915087203c915a908d87203c915087203c9168508720c9b81577203c9156b087203c9108508765d2031577203c9d5d1508720c988157728203c91508720183c9150860d72e903150872e9031559087a72e9031772e90316772e903156087872e903150872e90310a5088a72e903150872e90315a9087c82e9031508d872e903150872e90316850872e962d0315083872e903150872e903b815082bd7203157720315ede773a2f2e9031508ccd720315772031f1d5772e9031f1d508ecd72031577203d5d15772e903d5d15087e903156b77e903108577e903881577e90183157,0x7282031677282031560878728203150872820310a5088a728231577282315a977c8282031508d8728231577282316857728203168508387282315772823b815772803156b7728031085772803881577282cc031716d7203157720314967203154977282031497728247d0315086c7203157720319b5772820319b508fa72031577203c0d15760d72018315087201831559087a720183177201831677201831560878720183150872018310a508e7d7203157720315a6d76a7203157720314b57ea7203157720382d1578a721831577218315a97d8721831577218316857387218315772183b8157728018315705e72031577203155c1bd08720315c597f8d72031577203155c30d08720315c67720310a55c08720315ca97d87203155c08720316855c08387203155c087203b8155c0872ad20315772]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1840) (nx := stop_x_6) (dH stop_P 359 2658 [0x6c0dddddd31e2dfe998efed0e6c0e8efe1c4f8efe00e2dfe0e10e2dfedbbfebbfedd3d49fed10311d9ad0efdfe0990991abf4419ef182fddda1ddadad4da1a0f4419df3abfe181f1dad2fe11e3bfe2e3180f3bfe3bfe3d0feda336eda3bfe6e31b6f3bfe1aff3bfedddd11a5fe8fe11e3bfe188f3bfe186f10e54fe08fe08fed08fe17ff3bfe3bfed1fe3bfe08fe08fee3fe1e7a2e30e7a3ddaacfeda41aaf1a6f41187f3175f08fe185fe4fed1196f18ef117dfda1ddadad1dabefe11195f39bfe17cf33a9fe2e3d2e31a9f330e93dfe91194f17bfda33dadada0fea0fe168f10133d2a0e92feda1e7fe92fe0e917af91321fe33da0fedbbfebbfe167fdd10133d2a0efefe001e9d33d3d1eda30eda1dad11dad19e30eda11a0fdada1acfedadad0e3dada2e3dada0dfe0dfe68fedad0edaaafedada2efe2eda21feda1dad00116eda4dddd44ddddadaddddd1befe1d1dd21fe21fe24fe24feddd68fe68febdfed24fe21fe21fed3d3bfe1dadaa6fea3fe3bfe3bfed3bfeda179f1eda3efe1eda44dad127feda3116eda4dd44dd13bfe3bfedd3bfedada27fe27fe37fe37fe8efee6fe6c6c0027fe27fed1dada6c00e3abfe3175f3d994fafa1eda0e34eda1e3dddd33ddd9bfedd99dd0e41e0dfe1da1dadd1b1bd2e0dfe1e3dddd3bfe3bfedd3bfe3399dd6c6c1e3bfeda3bfe3bfe0e02e2dfe1e3ddd9d9d9d9d9d9ae1b3e3,0x4e9d92e50feddd911441e91122bf9d9222fe7fe20cf0e900ee1dd0e1d2e1d2e1991993221f1a0f3121bfdddddddd68fe212f20bf68fe4dd44fafa11210fd1133121fe192f3a4ea6fe68fe192f214f3a6fea6fed4dadad1192f68fe211f441e11e344da0e1990dfe1e10ea6fedddd31e0dfeddd20ffdecfe9932e4d1e68fe20df20af68fed0e0dfe0e10e0dfe30e0dfed311dfa1d0befe01dd3bdfeda0fea0fedd3d4d10311d0c7f0ec8fe09909946cadfe44204f1fdf11d6fe1ebffcfe0e6c1caf6c6c43fe43fe7a6c16cd1e6c1144006cd4e6cd1adfe149fedda7cfe7cfe0e1cfebcbc49fe1e5fddd3acfe3d349fed5fe7cfe1c9fd0e7a1cfe1cfe46c6cda7ad8efea7fe1d2e11e0f6c6c1146cd416c4e1006cd2e6c4dd46c0e1d2e1d3befe31ecfe2e16c6c1f4fa5fe1d1d149fe49fe1e7a116cd11dddd11e3f1dff10e4b0e1db0fedb0fe1b0feb6fe11d4f6cb0fe188fbffe6cd4feb0fe1c1fb0fed5e7a2e13e7a11dd6fe49fe1d1dada3e49fe6c7a49fe49fe119949fec0feb7fe49fe66deafe49feb0fe1d9f49fe1d3f187fd4e7a2e1d0e191e16c11991e2f111cbf1ebfe12e81fe1e1d10411d9a14466d99ddd111dcf2e1d2e1d1d9916fe16fe99d9d92e4bd93e4bd91c6f0e93e136cacfe33d1eafedd6cbefe6c1dd11cbfd3e6fe1c8f6c6cdd6cd8efe6c6c1c5f8efe46cd446cd1e6c11333bfe3bfe6c3a4e6c3dda6c,0xba3e72fe1dad17ada4116eda0e6cdadad36efe13e7ad276fd1244f0e4dda2e7cfe4499abab4426ff7cfed264f26cf31a6f37cfe263fd0e7a40e7a44da1adfedadad2eabd9d9d1e5f3eabd933262f0e93e4d5e4d2e4990e4d10144d4d0c9f1440993d0e3265fd3261f1e344dad11dad10e30eda36eda1e3267f3264fdad5fe993eda260f0eda2e31edad1a0fdadad1219fdd34da0acfedadad11c9fd33dd3d2e3d2e399399440e199110e40e10e911d9125df25cf92e10e9441e144da0e19933442e10ea3fe25bfa3fe9910dfe10e0dfe441e11e46e1d3030443e125afa3fe1e0dfe10e0dfeda0fea0fed3d4d1d10310c8f9903319c8fec8fe0e4245f236f4d4421afbafebafe0e4252f0e41123efd14e400221fd32e4252f24efdada0e4252f4dadad1adfe14244f1e4d31a0f34219f2e4d4da0e43e1229f19ef3e4da2e1d90e1dd19911dada1e4d0e4f1fe4243f11990e421bf228f19df42e65fe1e1da9e1231f227f3d2fe31218f0e1da7e414dddd1d6c6c44241f23bf3e123af6e1230f22df1226f3e8fe31f0fe120efd7a0e12e7a11d23efadfed4dd44f1fe1d4240f14dfa11dd0e122cf11215fd1a5fea5fe114dd42e1c1fe0e100210fd31e1d1c1fe237f1a5fea5fe6c6cc1fe1e1d42e1225f196f3e46c0e1991d991d6c6c4e1d0e1990e120ff224f195f190e10e81fe11d3e4d2e4995e1223f194f44defe0e11e9dd11,0xe6330cff1e3003320fe6610d6e00e36dd6d6029ffd0d0d01e6d0d2e08e3dfe3e69dfe33259f9dfe209f9dfe09dfed3fe00e31e3dfe0e612aff66dd66129ef660d5e6be39dfe25ff0e3000e6d000e6d2e01e32b3f02a6f6e0339dfe00e3002fe02fed3d4d002efe0cdf667e021fe21fe40e6d0e62efe010e0d4e024fe24fe04dd0e6ddd129df0e0102fe02fe0e0dd4e02fed3131258f208f2efe2efe02fe02fe009ddd1000ccf00d600d0d27fe27fe40e6d660e400dd5e037fe37fe04400dd0440d0e0d1e0d4e0d4e013001c2f3efe3efe1e6990093d4091e6961028ff3e0287f4e07e3d0fe3306e3293f0d0d01028ef1128cf0e010e0d0286f283f3e0d7e01c1f73fe73fe1e30e3fe3909040291f40e690289f6d3d1e0990091091e095e01e316cf6610d2e09e30e699669966d3e69e9669e03a3a016bf1e699e0331134d90e6ddd99199282f994cfe9e900d600284f3e03a3a016af0e6440d7e03311340944093e091e09e9000e61e3a9fe0e6d003e30e69693d0e3be65e9661e00e41e00ea0fe0168f6694e03a3ad900ddd9000e4331e910d992e02fe992fe5e900d600d0e00ebbfe0167f1e6dd4e03a3a09092e099339e05e9000e69000e693e03e1b3e30e427afdada4e4da1dad10e46edabafebafeda4410e65fe1eda1e4276f27ef204f0cbf499271f44267f4266f490e40e65fe44daddadaf3feda7cfeda273f3eda0e,0x332f4f00d0c4fe2e8f2e0d02dbf00d9fe3e0dd0029ffd00102adf11c3fe0e014e0d4fe330d6f00e3662e5f02eff662ccf02e3f2c9fd029ef0402b8f4663d02d9f42bef01129cf0d5f0d3d01d102e4f002cbf2d8f42bdf1029df0e00d4f000e32d7f003e60d3f0e30e6d2e05e30e62edf62e5f3d0e63dfe3dfe2e32d6f3d8fe0e33e60e3262f90e32d3f42bcf0002fe02fef5fe02fe0cdf661e00e62d2f0040e6444e00d2f000c7f6602fe5e033002a2add00ddd2e4f0002fe2e2f02fe02fe90e02fe2d1f2d0f02fe02fe2c7f442c6f2b7f4d5dfe10102a4f29bf993325cf20cf990ccf0d1f00992cff9942bbf5dfe000ccf00d600e62cef2e02abf3e00d0f09a9a1e6dd5e033002a2a0d0d2e02e1f02cdf6e02aaf3e03301c6f99baba0e32dff32ccf3d4e6d6d47e6933260f2e3dddd33ddd2cbfddddd99dddddddd442c4f2b6f0e4f5fe9112b5f2a8f1c2fe29af339925bf20af2e30d0d00dd1e0d0d6e02a9f17e09001c4f2e30d001e3d01e3d003e640f4fe4e020fe1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 1561 [0x6850872031543d77a72031687720316867720316856083a72031573a72031685088a7203168508d872036857d872031685087eb2031577eb2031685087262d03685772088d315738720315590838720166387201567d8387231573872316857387203168508da720315772031545d772037956387203795736d720315772032956720312957387203295738720312950872bb031577203b8155908c6d72031577203152a722d72031577203102d57d8723b8157723b81685738720b81577d1d203157720316b67720310a56b08720316856b087203b8156b087e1d203685775ed203157720a3d3157777e203157e0d7203157e0d7203108508720315e2d772031085e2d0860d7203085772030855977a72031087720310867720310856081b72031571b7203108508720310801d50878720308577203080a578a720310850872031085a9087692031577692031085086c720310850872031084b508724a03157724a031085087c82030857d8720310850872030868577203108685083872031085087203b8108508720d2d3157720d2d31085087203108f1d508720388155908b6d72031577203159a7720388159a08c4d72031577203101d57720388101d5087208816672088156772038815a9087203881685087a2d203157723b031577038810857720dad3157720388d5d150860d72820315087282031559087a72820317,0x7d92031677203169a77208b316772031630d7aa7203157aa7203156087203156b90872031659775820315775820315608da72031560872031562a08720903157720903156087d92031577d92031560872031569a087208b31577208b315608720315630d087872016672f3d031577200c315772ca0315777bd203157720315b978a72031678a720310a5087203192d578a7203192d5087203b0d1577225d0315746d7203157dc720315772031a967720310a5a9088a72031a97754d2031577bc0315672bc0315760dd8720357d872035597d87a720317d87203167d8720315608d878720357d872030a57d87c82035706d7203157720315f5d7720341d1577252d0315731d720315731d72031]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1840) (nx := stop_x_6) (dH stop_P 763 3129 [0x5dfe17bf33d02d2f301e02fed1dd01e02feddd340f111e4d0d0344f33ef44d0e02fe102fe02fe307f2d1f2cff0e02fe33333fe7fe1102fe17af00e02fe9d11d312d0fd0282fd2cefd0d01dc2fe3190901dd009dd32cdfdddddd4268fd443311edfed1dd21fe21fe24fe24fea3fe305f11e0dfe211f191f0dfe24fe24fea3fea3fedada110dfe0dfe191feffe177fd4dadad1212f191f0dfe40f6fe4327f1318f30bf6e01cef0e3e5fe3010d9e0dada0d0e0d1f6fe130e8ffe9090d0e32ccf3ddd9acfefad93264f8ffeeafe0e3175f403308fea2fed2dfe1d8e01ccf110174f40d419e0dada0d04dd400e1d19090112cbfb9fed9befe9120ff11cbf11b9fe9bfe10031efa4fe1d1d1331e08fe110d11d0d010312f00c3fe0030df0d5e08fe30af08fe1e1d9fe2e08fed82fed82fe182fe20ef1304f082fe188f2fff00e10e08fed1fe08fe08fe1331d6e3008fe331130315f366d5e3309f112c9f3d1c9f382fe263f3303f187f0e3e4fe6990e0dd3d8fed990e0dd12a4f9d3307f2c7f5e040d440d6e00e19e900d60e00e6440d5e0306f3e037fe37fe27fe027fe1d1e33e101e1dd1d2e133001dc2feddbdfe120df300fe6fe11c8f1100dd040d440d7e0d0e00d8f0d8f2dfe0e027fe37fe37fe009dda6c0062def42baf6630d3d01d102edf662dffdafe402aff442b9f66302ecf0e02dcf3e0102aef6e0330d7f3e306e3d0e6,0xd32e1f441e1441e11e02fe2e00e102fe3e1382f441e10e4002e1006e49e04e11e45e1443e12e02fe6e9442e1d3e49e11e68fe1e168fe68fe110e436ff435bf1e32e0f3d4421cf0e3184f437cf0e411368fd009903e4dada268fd9437cf378f4330e437cf0e3d1f6fe1436ef90901e42dff3d91a0f94267f421bf0e3abfe4d330e41e166441e12def333cf19ef0e3182f4432e1dd1331e1d14e3d0e4361f436df11434ef66402e43330bfdafe34219f4266f33bf19df0e3181f04e1359f028ff0134df0e101e12dcf333afdad2feda1218f0e3180f3e410e4dddd1d1e336bf365f3e1364f1e1358f028ef0134cf345f1d08fe0e12e08fe30af108fe2dbf08fe339f6ce8fe6c1f0fe1b6fe1108fe17ffd368ff6fed4dd44361f1d436af14d344309f11dd1e133ffa4fea4fe2dafa4fe1216fd0e1a4fe17ef4dd42e1322f09900e1dadaedfed9d1322f360f308f000e100322f1e1d411e0441e12d9fa4fe338f196f11a4fe17df4401e1d01e1d1d004e1d1e1340f0044103e12d8fb9fe1ecfe337f195f1ebfe11b9fe17cf2d7fd0d01d3d46996d4434efd3dfe3dfe2d6fdd351f990e5dfe49d4433119d0e95dfe5dfe0e19e9355f934af2d5f00e5dfe1d04d02fe02fe1d350f24fe009352f346f663e0347f1e64400e3de024fe24fe21fe021fe0d349f0e5dfe2d4f13a1fe111e0441e12d3f5dfe4400e102fe1330e1334f194f11,0x99348f9001102fe443e1d96e01150fe19441e11e48e12e00e45e0321fe01101b0f3b2f64039df4439cf1d1d1dd03b3fd013b0f03aff3acf1d0d010345f12e8f00283f00d85fed85fe185fe22df1e1085fe1aff0abd0d403a8f13a6f10399f398f1e100c3fe0397f002e1661d1d5e63aef4e685fe26ff611444e6466444e60e11e6d60e10e44e00e14e04e100e1dd2e1d282f1344f0e122bf442e116fe1992a4f396f11d091116fe13e01cfe1cfe661100dd3e030e0d0e0bcbc00e6139df13e3cfece6416626ef43fe43fe5e1d417e47e16e46e01e48e10d1aef011d60e10e00e100111e61efe16e00e11e0111e61efe1efe6e00e16dd67e16fe1e613e16fe2e6d0d2e02e7f00281f0e6d26df6d39af110e16fe1e10d1adf04dd661d66de1016fe1d0342f010341f12e6f280f2e1d22af0e100d60e16fe3e0111e6116e00e1d11016fe1101100d600d0e6440342f1e03e64e03a3a131001acf4094392f1f9fe6e01defbaba9910d9e0dada44100d99160e3cfe3e9d990e02e5f8e91d6e01ddf1140d41ae01e14d9400e190e11e9d9901340f2e4f8e91d0e48e00e11dcf14e01100440e11e91e192e191d9133ef38cf6e90e690e00e9005e10e0d0dbfe033df1e04400dd0440d9e01dbfbaba90013110e08fe1e3136ef2e32e8ffe4430291f066d4e32e3f3dd5fe36c1a6f38ffe1d9f0e3185f31f6fe13d93d0e9afed32e2f3090,0xfe315f2eff289fd1e5fabab443cfeb7fe446991d1001e61e40e05e3d2e335af3314f2e60e3dfe446d116d5e6272f3392e35e17e47e11e45e1f5fe995dfe4e4234f6e1d9d9113e45e15dfe5dfe02fe02fe1e45e1f5fe995dfe0e1233f1139395dfe91b2f9114411661e412e61e42e1d60e1610e43dff43e3f43e6f9fe0e6271f1e44e612e63e14e01e411e48e04e41d443e0f1e1d010e03b0f6e01e3f11d0d0101e13dcf6e01e13dff1d44d0446d03ddf0403def013dbf0e1d4142e01e41e15e00e116fe16fe01d111e415e01e2f1e18e04e144113e93e03bef100e1001e6446648e00e404e4613ddf66d2e4be62e4270f0e40d03e1dd0e1de02e11e1f11665e00e644097e0350f1e03a3a131001b1f0e43ccfd44994644385f4f7fe2eef288f944232f44990e4113c6fd13e400f8fed01e49961e49466d99143cbfd2e466d990434ef2edf8e907e101e13c2f028ff0134df2ecf287f2e1231f5e410e4ddddd100443c8f3c3f4e11e16fedd0e10113aff13acf113c1f028ef0134cf1312fc4fe286f2e1230f11dff1193c6f9d4dd4d443c7f16fe16fe9d443aef11dd1e10e099134bf1311f2eaf285f122ff90e14dd40e11e16fe990e100313fd01e10d9916fe90e16fe110e4661e00e42e01e14e05e1dd3adf38df02fe384f02fe346f02fe310f994f8fed0e602fe11313fd15dfe5dfe02fe02fe9925ef22ef4cfe4cfe993131,0x99660e41e93399dd9e90dff41bf93fcf3f1f3b1f001144d133d6d03cfe3cfe1d90fe3dbc00690fe9417f002e63c9f00661166440d8e0bcbc1cfe01cfe66d03f0f694110661cfea2fea2fe2e336cfa2fea2fe3294f001ea2fe44371fd10e300990332df3278fa2fe1eaf33d31b7f9d93332df08fe388f317f00110e3003332df3d7a6efeda7fe0e7a1ea7fe44247fd111e6efe3eff1cfe1cfebcbc6efe387fa7fe316f1b7f0d07a7a6efe7a7a242fa7fea7feb8fe7abcbc0d8f0d8f6efe6c6c11447a7ab8fe7a277f1e9f6c6cda49fed3b8fe7ad2e1dddd13e0f1e1d94fed94fe0e1364f112f4f94fe293f94fed95fed95fe0e123af2e194fe95fe1b6f94feab5e1405f5e1403f2e1401f1e1d41441e14e4ae05e12e40e05e144994e1363fd9902f3f6e911d411e44e100990441e12f2fa4fe0e1239f11d91b5f9a4fe1b4f11d41e1362f1e48e100d1b5f0447e1d1e44e190903dff1d0f6fe01361fd9adfe94276f1f1fe1d6fe111e4d7e0c0fe4411000ffe01103fbf1e03f7f5e01e3103f8f14e4044dd13f8f003e40e0d035ef0435df2f0f28af2e4235f44100e42e90fe0110d0e0d90fe01ee014001e6f48fe48fe000e344035ef1e05e635cf2e05e31b3f0e43f3f43eef4e6275f3e49916d6e61e4663f2f63cfe6e6274f9a9a0e01e3cfe1166dd6695e6331140e01e3cfed13cbf0e4d63e3cfe44d0d0441e63edf0291f03c,0x33409fa2fe3b8fa2fe08fe08fe43ef08fe08fe372f08fe08fe31bfa2fe08fe08fe295f001377fd11e31e08fe0298fd008fe43ef434f427fa2feeefe3383fe08fee9fe7ad7a00d1375f12e3408f8ffed0297f03b7f8ffe43ef08fed2e08fe2f9f08feddd7a1baf7ad7a433f426f8ffe1eef3308fe1b8fdd6efe6efe407fa7fe7a7a1f2fed110e6efe1e7add3b6fa7fe1cfe1cfebcbcdda7fe31afe9fe0d07a7a425f7a7a248f7a7a1edfa7fe7a425f7abcbce0fe0e7ad124bf1ddf3fed7cfe49fe49fe406f7cfe1cfe1cfebcbcdd3b5f7cfeddd01baf08fed0dd7cfe319f425f7ad2e7a1cfe1cfe0e45e13caf427bf11ecf7e13fff3e4009900371fddada247fd913fff1422f441e10e4113fff1e41e12e4d2e40e11e40e11e403cbf03e3f13b2f14036ef4436df1318f47a244f4412f204f1243f11ebf11b1feb1fe0dff0e93e2f9b1fe0e91e00e190e499dd]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 1582 [0xa0d3157420b3d315742018315b908e7d420316742031dce5742034be157462f4203157a5e420315742031a6d6754d40315a6d7e7d42031a6d760d6a4203576a420355976a7a4203176a42031676a784203576a42030a576a7420315086a201931573ee4203157420315433f7420391d1576a4c420357a4e4203157420315743f77a420314b7420314b6756d42031576942314b57eb40314b572019314b576a42034b574201a34b57ea420166ea4201567ea742031508ea2019315724e4203157420315733f7d4e4203157420314cd57ea420181679fe4203157420315cfd720e420315742031f3e57a2d42382d157d1d40382d1572019382d157ea42082d157420183192d508ac201831574201831a9608e7d42031a9754d401831576ac84203574bc01831575b2018315731d42018315087a420183168084201831686083a42018315086a42036857ea4203168508eb4018315707d20183157384201816738420314b508420183795742018329574201831295088920183157ea420b8157d1d401831577a2840183172840183167284018315608e7d284031572840315a6d76a284031572840314b57ea284031572840382d157284cc0183172840183149728e8018315772aad315672aad031577270d315672070d315778c03156728c03157746e203157aa7203167720316b97758203167da72031677203162a7720903167,0x8ae8203157e820315a97c8e8203157d8e8203157e820316857e8262d0315738e8203157e8203b81577a28e82031728e820316728e82031560828e820316850828e803156b728e8031085728e8038815728e820315dde0828e82031e5d50828e8203a8d1508e82cc031628e82cc031716de8203157e82031496e82031549728e82031497e8247d031576ce8203157e820319b579dde8203157fae8203157e8203c0d157420df2f3157420ded315748c0183157aa420183160842018316b908a5d420316724e4203167420316cfd7420ced3167584201831608420183162a08d940183167aa4201831508420183165908a5d4203157a5d420315608420ced3157420ced315608d940183157d940183156087842018167420]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1840) (nx := stop_x_6) (dH stop_P 1092 2252 [0x67e06e1c0e01e53e92e06efb1e50e300335e602e60e0a000e5fafe5e050e0dd2e013e0665056d016e04e0a003e3003e52e9337e600ee02e50e90e00a3e54e95515590e500d6be00e52e91e04e50e92e013e01e53e3d01e30e01e545e6001e0a1e050e00e36e01e51e92e04e35e17e45e14e46e01e48e10d1c0f0111e45e14e4ce000ee16e43e8f5e14e437bf3e1d999afe4e4251f9e19afe91bff90e11e41e65e12e43e8f167e137afd9902fef999afe5e95e17e45e11e45e1dddd4e4250f6e1dddd111e44e1009901e45e12fdf3299f30e124ff11d91bef93d1bdf32e1379f1e4ce100d1bef0447e145af0e440ef2e13d0f3bdf11320f439f430f11f6f2e145af0e10eabd003d4fd00377fd07af2fed7a1145af1d114e41efcfed03d2f03e7f13bcf1d0375f01373f131ffd7a24bf7a438f42ff1249f11f5f110dff0dff40dfb1fe44df0447f03e6f3cff3bbfb1fe3bafb1feb1fe00b1fe31df0011d3d4fddd10eb1fe0eabd3cfe3cfe447f08fe08fed298fddd0436f42dfb1fed7fe12fe12fe0ffe0ffe12fe12fe6640cf0d7e01f2f1cfe1cfe0ffe01100dd003f7f1e008fe0e0d0e0bcbc0e0d13d2f13f2fd3cfe90fe90fe40bf3cfe447f12fed0445f03b3f3cfed0297f0e03cfe31cf2faf296f0ffe0ffe12fe12fe435f42cf3cfe1f1f0ffe0ffe6640af0e0d003cef3b9f1e012fe010d1140e018e01f0fbcbc1cfe01cfe,0x3e03febe25e60e03fe5e60e03fe0e67e2d1e201ee00e3a2e01e6009947bf55482f551e2990e0a899290f03fe7e269fe69feecec2e0a118e299555e94e22b0e5ec1e3a28ff3ade2483f21e3a2e22b475f0e22e581e3a28ef3a22d1e2990e51a9928df3a8e2990e1a3e3a3e511e94e24e92eaa09ee4ffe2e21e92e00e3a62e5d550e90e01e7d77050479f0d6e17fefafe1e17fe9a9a77d2e3a28cf47ef47df3a01e9a40e79a9a10e51e3a5e17fe0e53a3a02e73e64a4a5e61e9a669a9a5e740e72e6d9a9a591100e3a0e0d60e03a00e9a4e60e3a0e00e3a04ee02e27e0d002e9a9e2ae61e9a0e65e02e26e03e3a00ee71e3a24e583e3a28bf3a57700e50e050fafe4e0550e0330e3ade02e24e07eba7e2992e53ebafa1e9229e02e28e03e3a7e299555e93e011e05e70e92e02efb1eba0e3a2e04e90e01e9665e00e3a1220e028af000e344227e06e32e61e30e650289f006e60e38e05533e54e98e09fe003e6001e947bf02e3a3e52e0ad6e5991e54ebb3e9000e64422ae05e966288faffeaffeecec1220e050287f47af001220e0479f150286fd0099285f000e3a2e21e94e0118e0d50284f2b2b0e3a25523e54e96eaa001e67e55e03e9d77010475f1d0e0d4e01e0e3f283f00e3f0033474f50e032fe5e0d282f2b5293a00d604e0a4e0553e00e3a2e00e64a4a22be0d10281f0d002b2b0e3a221280f000e64a4a09ae03e96,0xa0e0a9e502fe02fe006e50e2efe55d2efe2efe663e01e2a30e6d1e0a6e021fe21fe0e0d60e50030e6d0e6d0e5d55e00e2a3300dd6e55e06e50e3efe00d1e04e0aae00e3a1e00e3a0e0554e0a5e3a99555e9552e0a486f6e533550e3a1e5051e3299f348bf73a3a305500a068f52202771501e0a478f2e5298fd0010e5d551155440e588d557a1150e21e0226e03e2488f6e048ff0e07a1103e2487f4e23b722e81e58121227a27a297fd6648af00e5221140e0102ee07a12e0481fac477f00e6f5d033b3b0e0afe565220e072500296f1e0a22e5480f1e5476f53383fe83fe295f0e5f00e5d0e5000e50665502e03fe22027711e59900110a0a440e5d2e50e41e9d52e90a001144224d00661166442203ee0910e0655110665536e51e3294f355fbfe0e5000e532e702d5522d1485f550e3a0e088533fe2e50e33fe1e3a293f3a30e5489f03e3a00e500d6e200ee00e3a0e06e25e3a99555e9522021500e21e0226e01ae2488f0e09e3ce70eec2e0a81e03fe292f03fe19e2d2de01eba0e03e25e66e24e63e03fe22487f22ae69a9a6e28e9a1e215e2d1e211e23361e23e52e3291f35e23e94e09fe004e6333e1a221e60e22e61e21e6d1e53e24e603fe03fe6e22e67e02e28e07e03fe1e2485f23e0226e03e21e3a484f6e03e3a00d22e01e25e01e52e25e00e3a8e03a0591100e3a0663e03a0e03a4e6994e3a00ee00e28e0,0x5e650d2e0be30e699669966d1e6be32e501e51e90e0a3e50e91e5dfe4a1f53e9661e056e698e01eaefe2a2a003d90e6ddd990e01e9503e02fe5e9664e502e0aae01edefe21fe0defedefe00d6006e6d500dd7e01e91fe2a2a003090a0a09ce03e9555e00d7f0d7f0e56e02e304e3d0e60e0a1e02e54b2f4e04b0f000d6f0d6fdd00497fd4e549bf0074fe74fe3e02e35050ad0496f0304a3f0661994b3f02fe4aff4a6f5dfe001003e5330e51e34e62e31e0a6e590e5d9954b1f61fe61fe4acf1e0a4a1f7e51e33e0ad0a2e00e50e01e574fe5e01e353e34a2f350d4abf4a5f21fe21fe2a2a4a0f49df21fed504aaf4a4f0e27fe6c6c495f9a2e50d2e07e3dd7e3dbe30e0adad55dad001ee3d031e55e60cff0cff0e54e020fe1e60e31e020fe2e0a6e00e31e0ad60497fd2e50e60a0a0d2e0de3dfe0e20fe0a0a9dfed559dfed02e20fe2e3dfe8e0a0496f660d5e6be320fed0e3001e0a5e09dfe9dfe32e0a6e00e3550e01e0a3e500995e5d1e5d112efe2efec9fec9fe667e030e6d2e0a74fe0e0d4e00e2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := dS 1581 [0x3149760d6c4203576c420355976c7a4203176c42031676c784203576c42030a576cc84203576c420368576c403881576c420317fd72ee420315742031d0d6420315d0d76c42031d0d76c4201cd15742020d156420320d1576c42020d1576c424a31576c452d031576cf4d2031576c42cc03176c420314976c4247d03572842031d0d72842020d15728452d0315728f4d20315794e42031574203159cd77a420319b7420319b672dd4203157d3d42039b574202c39b57d842039b574262d039b5738420319b5084203b819b5084038819b57284039b085742cc0319b7420319b4976c42039b579dd420314979dd42039b572842031cde7284088d315728c7e203157fa420166fa4201567fa4203168508fa40310857fa42033fd1714e42031574203112d642031512d7fa4203112d7fa420384d57dfe4203157420380d564203180d57fa420380d57fa423b3157fa4bb03157fa42d203157fa28420167fa42cc0317fa42031497284203112d728420384d5728420380d57284bb031572842d203157572f4203c0d177fe420315742031cb6420315cb74203c0d1cb7162f4203157420316de5778420c0d1574203c0d16850838420c0d157403c0d108572842031cb728420315cb082840c0d8815742cc03c0d174203c0d1497fa420c0d15760de8203157e8203155977ae820316e8203166e8203156778e8203157e820310a57,0x2840881662840881567284038815a9082840388168508a2d284388157a2d284031572843b3881572842cc03168082842039162842033917284cc031087284cc03881716d420316742031cce5742032be15716d425d0315716d0ed20315728425d03157280ed20315715e4203149774e4203149742031499cd74203f13f1497e3d420316e3d420314974203149cb77842031497420310a497c842031497d84203149742031684974262d03149738420314974203b8149715e420315760d420314974203149597e3d42031574203149678a42031497e3d28420317284203149cb08284203168490828403149a6d72840310849728403881497284203149608284031496b716d4203149728447d030857284bc031574247d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1840) (nx := stop_x_6) (dH stop_P 1219 2733 [0xb1e6d1e4a1e640e54e8f53e05c664e3f004e2fda02e9a004cef1e7001ffe664e9f0e54e7f25e04e1f9dfe00e31e01e0a5e0500e9a5c5c3e0a6e049afd00d9a1e0d601e0a4e00e2a40e6d0e65e2a4cdf4e0499f2a02e2a001e0a5e050d0e6d3e0a6e0498fd00d2a1e0d601e0a5e099d64e00e8c5e01e0a5e099d0e6d3e0a6e01e27fe1e2a2e55e00e56eba000eba5c774d0f1e70e24e05c2e24e07eba1e2d5c5c4daf2e5cd0e0afe522004d8f1e5c00ee0afebaba22d52250e5c0029ffddba01eba01ee291eba2206601eeba29efba43e74cff1e74cef4e07e5770e02e24e040e2d5e2dcfe7e02e2abe20e6a004e51e2a29df2a55d2e7000e54d6f5529cf0e2ad0e5002e5420e6a0e07004d5f29bf00d60e01e700d0e72a2a9e01e1a44ae5d4e5d3370e2a29af2a0e0a1e02e54d1f5e0503bd3e54cef005c5c3e0497fd00dba0e05050a3b4a22066496fba00d0a4e01e55e02e56e03eba5c2e4ad1e4a8eba0e00eba5c5c4e7d2e75e07e5772e0d1e71e0d0e52a2a5e034e560e5bafebafe0e33e5009901e3d0e51ebafe6e0a04c3f0a0a4c5fd0a0a09664e0a3e65fe112e504bff2e09e35e72fede37abe3d5d50e34c4f2e74fed0d0504bef004bcf1e74fe01ee08febe7a1e54fe3e7a00d54c3f535d2e31e74fe0a0a9090304c1f0667e37e7a1155d0a1e5000e5a5fea5fe110e0a2e50992e51ea5fe35d9e509004e53e81fe11,0x8e0d1e04e24e0aaaaae0663e0d5ae0d2abf6a6a0e2a2d2a0e6a0e02aaf5e5d24e51e02a9f2a0a0a6e5aa332a8f0eaf512f0a6e588e50e7c006e0ad50eec4e5d1e5ec53e8af4fe8a5ec2e29e522007e52252a6fd229e00e2ad7e0663e05500d0e0a6e050df9dfe00e300667e0d58e01e0a4e00e2a40e633e0a6e049cf2a02e2a661e01e0a3e00e50e044e0a1e2a7e01e0a4e00e2a40e6d3e0a6e00e53fe2e2a1e7d7705050bf04e17fe50af3e17fe6e58fec3fe5e58fe444edf774cef79a9a11503f554fcf52a2a63fe4f7f01c4f6f04f4f2e58fe2e71e64e0a0e9a669a9a5e70e9a116e6d509f2a4f426a6a2913e0ad2e7d2a2ac2fe2a40e0a447e542fe0e5004edf1e70040e54fbf0e55c62e04f5f004f3fda02e9a1e05c2210e2d23e0fbfe00fafa02e9a1e27e5c0e60a0a221e02e64e53e6220a0a2250e5c002a2fdd9a01e9a00ee25e6de9a0e6004cef1e7000e9a502f0e54faf25e04f2fd00d9a1e0d1e70040e6d0e638fe554cdf3e04f1f2a02e2a1e040e2d0e238fe22dcfe3e0fafa02e2a1e2d22d3e20e60a0a222e08e38fe3e6220a0a2252e2a2a1fdd2a01e38fe03ee26a6a0e2a225e56e2a2a0f2a00d1e700d0e6d0e62a2a4e04f0fd00d2a1e0d1e75e015e0d1e700d66e013e0d1e700d0e6d0e6d0e5d55e00e2a00e52e00e58fedd004cef72e52e049bf58fe058fe58fe2a00330e04eaf1e539fe004e4f1e00e9,0x952e2a1e70e07e700525e5d0e52b3f2e8a1e268a8a1e2113e64e2667e260e268a8a5e2116e65e03e21e2a52ef4e072fe72fe06e8ad4e253ef26e053df1e0d0e252ff2e21e2a52df4e07a7a02e2a00d22e01e21e017e0519f4e26e010e211be01e60e02e517e0517f554e24e032217e01e2d26e01e219e0227e0ddfe1e2535f0e052cf4e0528fda02e8a1e0d1e210e0d4e0fafa02e8a1e2d2252ff3e20e60a0a221e02e64e53e62262e8a77002b2fdd8a0055000ee2de65e8a0e6227e041e2534f0e052bf4e0527fd00d8a00227e0d0e2d0e2510f22dcfe3e0526f2a02e2a1e2d22d3e20e60a0a221e02e64e53e62262e2a77002b1fdd2a0055040e2d4e2d0e2d3e201ee05e2a0e0227e0d0e2d2e213e0525fd00d2a00227e03e213e0227e00e22e011e0227e0d0e2d2e2d0e0d4e00e2a003e6d061e52e60e8a551ffe0e0521f2e050ff1e651dfda02e8a227e041e25c0e0520f4e051cf9dfe00e31e0221e01e51e013e050ef3e5001e0a5e0501e8a33e0a6e049ffd00d8a1e01e0a5e050d0e6d3e0a6e049efd00d2a00663e01e0a5e0993e50e8b5e01e0a5e099d0e6d3e0a6e01e21fe1e2a4e20e52b0f8a6e2001e8a2e52e8abe20e7c664e0a1e8a2aff8a5e20e6a004e53e2a2aef2a01ee251bf25e2a51af220e6a0e0516f6e5514f551e2a2adf2a22d4e20e52acf2a4e238fe2e20e6a1e52e2a2e28e038fe28e01e2d5e2d2,0xa7a02e3de20e7c004e51e8a2c3f8a1eba5c6e2d0e26e06eba4e03e20e35e0542f2e26e00e3001e0a4e03e32e50e35e01e0a5e052e3542f3e0a6e05e35e21e61e25c0e2d27e67337e20e52c2f8a4e200254cf330e5d53e8ace20a0a22665e0a220a2c1fdce27e61e8a0e62e5221e01e55e09a9a2250e5c002c0fdd9a01e9ad22d225c4e0f25e629a9a63e24e0f227e6222e6d0e2d1e26e623369e24e0f20e5c1e2549f2204a220667e85e3ffe2bff3ffe1e24daf4e20e52bef8a6e2521e52e8a00ee00fe22005e52252bdfd4e701e52bcf8a6e70e21e0edf541f53e8a4e22e02e28e0d9dfe00e300de2550e203e81e0ecf2bbf0ecf6e702e0abe0d8a8a30e8a004d8f0e76e6d0e7d27e0d9dfe00e3004e7de0770e05e24e6ddfe2e210e2d26e62e8a6e20e52baf3ddfe8e2002d02e33e8a1e21ce20a0a220e67e32b9f34e254af221e65e9a4e63e5c10e2d3e28e9a1e01e5c9e2d21e5c1e2d2201e36601ee32b8f3002e633be20e33e0d302e3555e0501e51e5c4cff4e04a8fd00d9a1e601e60e9a1e5c0e65050a543f4a664a7f3ffe05544f2b7f40edf004a6f0ecf003e53350e635e61e0a6e5d0e5d1e0ebf2b6f0ebf0e3541f7e530e53e0a4d1f0a2e00e50e01e0a5cae01e65050ad2204664a3f3005e5330e566337e60e0332e26e0d302e3551e0a2e5aa2b5f2e8a4e5bb4e50a2e590e5f5fe4e8a541f0a6e56a6a0e54a1f,0xd5d550e5b1e5d0d050571f056ff0e056cf0ae86fed9fe1e86feddd04d1fdd5553df0514f5510e02a2a0e34b2f0e86fe3009e0a0572f0e0a1e32c9f3d6e0a0e63fe0e0a990dd8fe32990dd02c7fbb2200d0a0bee0d0d001e9fb003e0ad0a2e05ae0569f05560f2c6f7c0024aff45dd550d0d0d00e355ff2e3d2e346df9e32c5f7e38a8a524f0513f58a8add4edf0dd1ffe1ffe1e346df04aef34a9f6e30e50a0a1e00e5051e355ef3e01e3000e31e51e1ffe5c701e1ffe4edf004d0f001ffe3e04adf302e34e5d0e5d3e3d52e32c4f8a8a2e52e8a512f4e530e0a4acf352e3551e05e0ad0330e0551ffe6e02e0a0e24e010e25c7e255df4e07]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 := dS 1689 [0x1085671b408810857694038810850844a038815744a038810850840388086857a2d4038810850843b031085743b03881085082842070d315082848c03157add4203157cdd4203157ddd42031628ddd420317aa284203160828420316b908582842031608284203162a0828403169a742a8031642a8031672842a803172842a803160814e4203167420316cb728420316cb08bdd4203167aa2842031508284203165908582842031508284031569a0842a80315742a803156082842a8031508bdd4203157bdd4203156087828420167284200c31508284ca03157e6e420315707e420315728420315b908284203192d50828ac2031572842031a9608285b20315731d28420315082842031543d087a284203168082842031686083a2842031508427ed0316850807d282031573828420167284203795728420329572842031295082889203157284203152a08284203102d5082840316b672840316856b0828403b8156b08e0d284031572840315e2d760d284030857284030855977a28403108728403108672840310856081b284031577828403085728403080a578a28403108508284031085a90869284310857692840315769284031085082844a3108572844a03108508c8284030857d828403108508284030868572840310868508382840310850828403b8108508b6d2840315728403159a7c4d2840315728403101d57,0x65e42031574203fbe157b6d42031a97420881a96754d40388157d842038855908d8420881674203f2e15742030ce1575b203881573bd42031573bd4203168508420303e157420303e168508c4d4203685742088168673a420881573a42088168508eb40388157eb40388168508a2d4203155908a2d201931579ee42031574203158fd7a2d4203158fd08952f4203157420315cd57a2d420315cd508a2d4203159a08a2d4203101d508a2d42088167a2d420881560842038815cd508fa42088167faa2d423157420388112d742038880d5742d203881574208882d167423b03155908423b0166423b01567423b031685083fe4203157420315243f7e52f420315742031c8d57423b031c8d50834d23b03157423b03159a08423b03101d508423b088167423b08815608423b382d1574203881c8d50834d2038815740388085597c4d4038808574088108664088]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1840) (nx := stop_x_6) (dH stop_P 1405 2640 [0xff664a4a116e04bafd00e10e050580f2e6f4a771e2a2204b9f1000e657ff5e0997ffe0e654ef664a4a0515f6e01e53fe9a9a009902e5f3b4a29ba9957ef2e4f4a26a009102e50e33e5335566332e3f3dd0e543e530e599d32e2f7c7c992e1f95efe0e0a5a0f3594f332e0f330e0a334e0a59bf0a1e93e0a4e5955332dff8a8a4e0a334e52def333e0a0e1a1e0a3e5d1e2ad554e0a598f359ff0a589f0a0a33dafe8a8a0e0a443e0a0e1a0e0a4e5593f0e5588f1e32dcf2a2a7e534e0a5331e0ad55d1e359df1e559af2e5592f0e5587f582f2e2a2dbf2add0e515e550af1e530e559bf5d55598f5d359cf0ad51e4a55dd1e557df2a2a2daf2a1e51a0e5d2e51e91e5d0a0e52d9f8a8a5e0a4d6f551a2e0a2e5d332e5d6e557ef55332d8f2a446e50e1a0e52d7f44d55dd0e399d5589f2d6f0e7c0a0a3e50f2f0f2f6e558efbbbb88dd58cf0e9561f545fbbbb97bfe7bfed339d1e9aaaa9558ef5585f2d5f0f2f69fe0ebb81e0a6e558ef50cfe1e0f1fd0f1f7e5d55584f0ebb2d4f0f1fd31e7c1e52d3f0e8a4e5bb2e0a1e5aa0e2aaa55d2d2f0e40eaad0e2add33ddd57ef55dd332d1f2cff0e0f0f44560f544f4bbdbb11509f4d5f884b3f0f0f0e952d0f1e7cd2cef0e4ad55dd377955dd2cdf4a6a6a6e04e0a000e92e04e590e553fe53fe532ccf348df3e530e50a0a00ee02e50e90e00a5e5955992cbf2a5510e56a6a0e5,0xe013e07a7a00e10047724c6f2a2a33552701e0a0559ff0a42205c3f2210a0a4c5f100b0b549f912fe55d33580033d48cf5bef50b5d51e1ffe0a0a0b05b5f066005e1ffe11d2d2d0e0a3e0b992e3b5a9f1e0b59ef0e1ffe3b3b46ff0e3b48dfd3e0b2f5f4e0b00b001144220b0bd3b5a8f573f48cf0e5d3050a051ffe0543f066246ff4b4f0b001e0a3e050466113e0a6e0fafa00e100665050a1e1ffe0667a1d50033fe0e559af533fe33fe0e52f4f0e2add554daf20e553ef551e2a80e54c4f2a52e2a330e00e55b9f555b8f03e2a0599f992f3f4226a6a9155d0a50a2e590e52f2f2e8a6e51a1a13e500d21e02e8ad7e2dcfe4e0fafa02e2a2e22e52f1f2a4e24e2a1e6a1e52e2a05598fd22042214c3f105596f2f0f420e7c0e04c2f4000e3595f5e092e3548f6644226e05e3660e05572f2effd23664c1f4000e658bf5e09940e6552f6644226e01e53fe353fe005a7f58af2eef42664c0f4057c7c8a8a99589f2edf7c7c2669405588f2ecf6a004bff4425b3f0e05587f571fc4fed26a0050bf14bef1d586f570f2eaf4a221174bdf10056a6a2a2a0e020e9583f12e9f003e0a3e01e8a551f3e0a8e02e53fe2e2ad00d0582f1e02e8f01ee1fe0dd004d8f70010516f2e04bcf85fe00e100335aef54e04e4f1e00e2a2e17fe00d601e0a4e04e8a550f0e65e2a4d7f4e04bbf2a02e2a000e6d3e02e7f0d00d01bfe0e654,0x1e6ad00dd1e01e6a000e39e0dd022bbbb6a6ad10e2334e204e1d22d5e280e10e20509f5e0f11307f10d6a220e6ad00e6add1e6ad770eaffe1e6ad2e7cbcb306fcbdcb00d50e6a2d135a6f992fef454cf66a6a915532e590e52fdf5e37e53313e54ccf352e3001e0a2e04e8addfe3e0a6e0fafa02e2a3e562e0a5a5f1e5ec52fcf1e8a6e0a4e2a001e2a2e52e2a2e5221e02e51e5cce32fbf5e31e23e5c9e3554e0330e02e0a6e04b8f305e35bcf57cf5d2f772714caf2a2a33552700a07ef055a3f57bfd2205d1f227714c9f15b2f057af0f8f3b4dff50cfac4c8f12fe5d033586050579f2faf3b5d0f7724c7f0ffe00551e31e5d555b1f0e5d50d6f2f9f0f7f492f1e55cbf5caf2e530e55bbf1e1ffe5505b4f005b0f1e1ffed5ddd51e1ffe44565f1ffe1ffe3b3b5d0f1e3b5a2f552e1ffe3e3b471f2e3bd3b3b6e41fe2f8fbe41fed5d50b0b5baf1ffe3b0d05aff1ffe0011d2d2d10e1ffe0e4d03b3b22e3bdd0e3b5a1f3b3b578f1ffe3b3b470f0e3b492fd3b3b1e41fe2f7f4e41fe50055d00e3564f1e5577f4e0500e41fe2e54eff001ffe1ffe1e05c4d4f0471f004b7f41fe02e41fe5d0305576f0554d4f04eef1ffe2470f4b6f41fe0e24e05c2210e2d0e255df1e048ff007a7a00e1007e254af3e2ac0e0afe4dff220727e85ecbfe2f6fcbfe60505575f3b4d4f00724b5fcbfe0e0a1e02e5574f3e0503b3b3e54,0xd4e2334e06e0c4e27e2b222b2b4e856df83e0c30ef0c100820fcf0b96320fbf0e6a0b02b2e0d005e4f0056ff3e0d330188039fe1e03002e32fe82fe1100b0b0a0a7700e63fe0e6a0e080e24e71e04f7f001e72e0550e030e70afe0e710e560af53e01c00609f82fe00e1de05faf007e0a0afe0a4e0226e0550e07e0ad0a4e0226e0550e07e0ad0a4e0555e00e2dfe0e09e79b5e01e79b4e0550e0603f4220e65e3f65fe1d6ad6ad0d06a0602f023fed1e39fe6a6a0601f6a6a9b4f7f04e39fe5e2fbe39fe6e51fe30df2e51fe600f5e51fe0666ad2e623fe25fe25fe3e615e65e1f1e60e51fe2e6d5005e0fcb913e02e28e0fafa00e1009e2ae6220e6225e02e28e0fafa02ecbbe20e2a0e03e81ecb30cfcbd1005dff5fffcb00d60e01e6cb0d5e05def3e02e37fe39fe0b5337fed5f9f35fdf2b585f8f160e39fe6a0d004f7f1e0d0e39fe1882e0d005ddf0056cf0e00e63fe3e39fe51fe51fecb1e05f7f082fe101066039fe00a0a770a0a63fe63fe5f6f11e0d3e00e2b0e0870e6a260d0cb0d0e0dd5e05dcf5e03e2dfe002dfe2dfe9e0a6e15eef2e21e4a225ecf0a5e3f1130bf13e25f2f0e24e00e24e011d0e2d20e1d112e31e5b8e1d2e1d22d5edf53df225ebf5e9f0e15e6f115e4f50af555e2f5ddf02ee130af1e11e2d5e21e1d226e33e0a0e14e0a220a0a5eaf120a5e1f3e1309f16e0a5e8f1211308f124e52bd2,0x55618f62e52e65c66440e5d1e54e61e9a7e7617f66e0222e0770e01e4a24e05c28e05e72e3d1e7d3e733661e8616f73e31e2572f2e3315f35e0ad1e71e9314f31e514e50e083615f226e82e01e83e03e8614f0e0613f3e053df0e0300612f102e12bd32203e2bd8ae01e26a6a4e00e0c0e07e0ad0a1e02e3a3e00e3a0e042203e1d84e0115e00e2dfe0e02dfe2dfe55611f1e7313f2a4e0a38fe2e50e6a0e51e2a8200232203e6a610f84e02e6a0e02ecb0e050083e22e124e038fe28e07e8d8588d80880e18811881150bf602f8860ff1e831e85e6f8811571f81e1312f12e70e090e75e5f10e1a570f1a11311f11e735e1a00e260ef1a2025e0ad0a0e51e9310f1e2a4e50e01e8d50224224422000b0b0e0c3e94e0b8e0c2e02e0c3e02e26e00e13e9be29220b0b4e856ef3e0bfa20e0b30ff0b0b9300b0b25e030e2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 := dS 1697 [0x8508d869423157d86942031508d8424a3157452d03108575b2031085731d42030857420308543d77a42030868742030868673a42030857694230868576942030868508424a3086857424a036857424a030868508eb4030868576942316857424a316857424a03168508eb40310857384201086738420108560838694203150838420308685084203b1d1574203b1d108508384203b1d15084203195d57384203195d508fcd4203157fcd4203108508420329085738420329085088920310857388920310850825e420315725e4203108508a52f420315742033ce15742033ce10850842030802d571b420b81571b420b81085084203b8086850838420b8108508d1d40310857d1d403b810850842031ece57425e2f031574206e2f3157b9d420315700d420315700d4203159a0842c5d0315742c5d03159a08d9403159a7fc203159a7b6d420319a700d4203881508fc20388157c4d420355974ee42031574203158de7423e2f031574207e2f3157b4e4203157420315dfd71b420101d570ad42031570ad4203101d50842b1e0315742b1e03101d508c4d420301d570ad4203881508aa420881674208816b97c4d4208816742088101d675842088167da4208816742088162a74209088167d940881664208816597b6d42088167584208815608420908815608d9408815678a420881674203713f157420313e157ac20388157,0xe0d42031a9754d403108577a69420317694203167694203156088a6942031508aee42031574203159fd7694203159fd08420364d15769420364d1508694bc03157e0d694203150869420315e2d0860d6942030850869420308559087a694203108086942031086081b6942031508694203101d5087869420308508694203080a508420364d108508694bc031085086c694231576c69420315084203108d0d742020d10857f4d2031085760d424a0357424a0355977a424a0317424a03167424a031560878424a0357424a030a574fe4203157420315343f742034ce15790d24a03157e0d424a031508424a0315e2d0860d424a0308508424a0308559087a424a0310808424a031086081b424a031508424a03101d50878424a0308508424a03080a508424a314b57424a0314b50869424a03150842034ce10850890d2031085790d24a03108508c8424a0357c8424a030]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1840) (nx := stop_x_6) (dH stop_P 1562 2228 [0x22000e0a0e01fe4e581e01fe326f01fe6e704e0a38fe38fece0fa02e2ade73e02e3a5e92e4a20e0a801fe01fe324f01fe8e4a990e83e01fe5e292200e582e01fefa29f6fe01fe1e2631f1e5811322f1e12e2b9951e932235e2b0e896e0c0d0e56e6a1e60e6ade0fa02ecb22956a6ad12e200221e01e10062df0e500e2b6a6a6e787608f771e157cf8320f11e7101f77331e787005f5f0e83881e15e741e733e70e1d770877607fd1e833e85f3f10e1a57bf81e131ff12e74e01e75f2f14e03e713e09e15e711e50e1d55055fdf7714e581e131ef10b1e3b0efe0efe70708850cf606f620f1e3b5f1facac57af3b31df100f0011d8d8d139fe39fed0e3d0771e3bd5d082fe1182fe2e72e01e73e07710e7d0e730e061bf2e030e0d0e0d82fe00e1003e7618f770e0afe0e70afe0afe2e7ac0e707605fd71e0afe3e81e2579f81e0fff31cf0fff25fe25fe06fe007708800ac01880030e039fe1e061ff005f0f1e0574f1e032e0d082fe10102e71e5b2e7d77d588560cf555fbfae98fe31bf1e98fe33885f5f5d550e30e5bd858574f583355e741e0a43e710e0a77080a0a603f5e85eef2e0a2e3318f10e70e01e73e04e74e05e30b0b770e10fe0a0a86330a667730e10fe660a3d1ae4a772e3317f34e81e1a0a2e70e01e73e08e761bf6e061af302e38e78e0224e01e0b0e07e0ad0a4e04e51eba0e07e7d34e0225e03e2dfe00,0xe17fe582f17fe3e1345f13364af647f646f0645f644f643f00e1641f0e150af5717fe17fe63ef167761a1a4a4a33649f60a0ad0e0c642f90c20d344f1648f2509f863ff11a1a3221e63e2bdd5e2bd93a3a2b2b639f4a3e8bfe3e2b581f8bfe3e0c343f0c008bfe8bfed6a6a0d2b2b640f2639f7763df0cde291e3a0e24e583e3a342f3ad2b527763cf3a00d775e60e6a0e37e0fafa02ecbd0e8bfe770dfe16e238fe38fe7e2d22016e811580f83e1341f10dd22017763bf167760e1a6e190901d2e4a01e157ff93fe3e0dfe110dfe0dfedd0d01d771771e96e7990e1a6e0c000e6a227e030e2d5e2dcfe6e01e2a1a1a3220e26fe0e301ee04ecb0e01a1a36a6a0e2334e22e1003e81e157ef811340f13e21e1a57df1a1133ff1dcfe0e7000e70e25020e1a001a0638f833efd011e0a7e5955d1e2a33df2a30e0a446e50efb1e1a4a4a6a6a9e20e01fe0e72202e0a81e01fe330f01fe004e65c3e0abe0fa02e9aae4a2eba1e93eba5e94e720e5832ef01fe8e7990e83e01fe0b3b1e27700950e91e0b442210e14fe0e20e3b48df593e0bfa99022636f50b914fe14fe53329f001e2000e64422de0fa02e14fe2295514fe14fe635fd35e2d0e2634f2332df332e857e2922dd2e51e3329fd3001e50e805e3003b0e501e0b512dfe7e0a84fe1e79555fef6e532e2dfed4e4a20e0a8327f01fe01fe8e70e85e00e28e03e01febe29,0x9e28e61e22fe0e64e7ae02ecb0e0663e0652f1e622fe22fe00e11fede02e24fe66df3220a3664f22fe22fe0a0a69fe69fe0e7c69fe353663f3556a6a662f1d1300d0a0a30a7c7c661f10e22b2b356a6a660f166cf066bf0e22b2b3643f15e9f56a6a65ff1d66af2275e8f51a65efcbcb222b2b0e6a2b25865df1d556a6a65cf12120d55256a6a65bf11e2d2d520e5265afd5d259352fd93a654fbb258ef990c026a6a90e6a0e1a0e6a6dd6dd00ddd0d0dd9090659f653f22fe11fe0ecb1e11fe5e7f58df11fe3e0dfe110dfe0dfe0d656f9659f11fe58ffcb11fe15e07e60e06a0cfe0cfe0e6a0e56a6ad120cfe0cfe21e82b3e855258cf8351f0e0c90c54e24e01e215e08e2050e24e8b5e3a350f3ade2922014e81e158bf83e0dfe113e2426641e81e758af844f7fe44e2ecec0e80e30e2337e244663e81e7589f81134ef401eec3e10e2020eec1e1588fec1134df1ae2331e2658f2e2111e2110e2064bf17e85e6f18587f81134cf0e1d2e20e010e1a1e15e5f1a1a586f1a1134bf15e2111e1a113e23e82e2654f8dbb2654f585f834af107fbbbb0811e2552654f3e8226a8cbcbd106f661e06a6a517fdae00e106f0e0d05584f818349f106fd15e255222a2a348f105f1e81e2aaaa3e23e80e2b0e22e91e2556a6a3e81ecbdcb6a0520347fcb91ae290e521e2a346f1e8a7e533d77d1e1add64cf0475f0164bfd17fe0e1,0x1e2331e8594f0e335bf3ddfe3e204e8be295521e335af30e0a447e53322593f0e10cf359f5e0c0e210cf10cf8e18fe2b3e69fe2e2b64cf2bd0eccfe592f0eccfe358f0cd22d5e2b683f7682f0e2ccfeccfe6e0c69fedbbd229322317718fe18fe90c0a221e96e2990e86e18febe292269fe69fe2e8591f83e18fe357f18fe39985e73e2bd1e70e9772b2b2e1a590f1a3e0c356f0c02bd0991a71e2bbbbb1e91eaffe4e2b0e56a2e93880e0a2b6669fe69fe0e7c0a0a20e6adbb31bb0a01e7c0e25000e6a680f2b67ff0e25edf5001167ef6a6ad11a1a0e5002b2b00e6ad56a6a1a6a6a02212b2b501e6a00e2b01d72b1a7755657f56a0ebb2888e5669fd288355fd5569fe67bf2b678f90c666fde2d22050e26e588a22d52354fdde2d22050e26e582a22d52353fdde2922050e26e580dfe0dfe3ea1fe6a6a331e26a6a6e60e6a0e60e6a360e6a0e7c66ff6673f6642e611e65ecf5e62e6a06a6a0e302ee072fe04e22fe02e66ad66671f4e6a0e0d2206a6a0e30e0644f006a6a3e05ebf8e07a02ecb6a66ff6ad7c7cd22032233665eaf7a100d7cbe00e22fe6a6a0e00e6ad026ad0e6a0e01106ee01e20e37e02e7cfafa02e22fe]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 := dS 1605 [0x15c7d73a420102d5747e420315722d420302d578a420312a7ac203b8157c6d42031a97dc420b8157d84203b855908d8420302d575b203b815722d420368573a420b8157eb4203b81508c6d3842015738420152a73842079b85738420b82957388920b8157d1d42031685087d1d42031508d1d2019315755dd1d403157d1d421d2f031742031b7d6420315b7d7d1d42031b7d7420310de574203b81b7d758420316b60842090316b608d940316b67420315f33f75b203156b764e420315731d420316b7eb403156b73842016b67420315043f742032956b789203156b7bee4203157d1d403156b742bc2f03685745ed20368570a2f5ed20315742030fd157424e2f031574202ae31573dd42031578bd42031578bd420315e2d0842c1e0315742c1e0315e2d08e0d42031e2d78bd420310850842c1e0310850842070d30857e0d420308597e6d4203167d7d4203167420316dfd742031a4d674203086b97584203108608420903108608d940310867e6d420315742031a4d57e0d4203167420316e2d74203086597584203108508420903108508d9403108571b4201661b4201567d7d4203157420315ade742c9e03157420ce2f31571b420108670ad420310850842b1e031085087842008664200c308574203085b971b420080a5742031b3e57420312de57420392d0857425d0310857ac20310857b52f420315742031c23f57,0x420329545d7384201296736d42032957fa38420167fa42037957fa42032957384203112d738420380d573842d20315742bb016642bb0156742bb03168508fee4203157d52f4203157edd4bb031573842bb016742bb03795742bb03295742bb0312950889203155978a892031578920315a97d8892031578920316857388920166388920156738892031685083889203193e5083889269d031508da89203157892031545d78920379563889203795736d89203157892032956892031295738892032957fa89203157892bb03157c6d742031508c6d2019315742031fce57427c2f03157c9d4203157dc420152a758423152a758d4203157d8d420312a720193152a7c6d420312a722d420355975ee42031574203159de7426ed03157c4e42031574203]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1840) (nx := stop_x_6) (dH stop_P 1673 2371 [0x68df264efd22012315f0f53d17e2694f1e268cf1e2688f55264df21e110f372f110f3314e50e41e85222e50e2371f34fe22114e2332200990e59110e2117e238e287fe2922087fe6e85eff20a3e87fe370f87fe3e4699f7723e85a0f0e336ff31ae2d22002d08e41e211e2d1e213e2d220721e80e52e336ef31e10e33e244e21e1422673f1a17e85eef1a1a59ff0e336df1d0b693fac23b1d2291233522d22012530dfe1de2685f5521e336cf30e0a446e58851e1d22d1e1d6e33fe59df2e33fe6e136bf5e130e25afe5afe3e1692f272644f701ee1d4a4a226e26fe59cf83e136af5afe5afe5e232e20e1a2e4a2e859bf85afe5afe368f5afe5e20990e86e5afeae4a2204e581e5afe367f5afe00d22e030e2d7e2dcfe9e0fa02e2a6e25e3a1e7552e3a5e95e2680f2266cf10e24e583e1365f1331e133fe33fe0e2643f2e1631f2b0e2500e2b00e6a0e291e6a256a6a0dfe1d0e2d2d22d67ff53ef22671f66bfd2e33fe0e159af2e33fe6e1364f9e1101fde15e2670f6e20113e42e20599fd11363f10e2339e2d2266ff1e83e4a598f811361f1220e12266af222e58360f4e1de218fe290eec1e8597f81e18fe35ff18feae22b2b0eec0e581e03fe35ef03fe3e235e20016e822596f81135df49e20052e215e51e335cf3de2922046e822595f33e0dfe11222e50e22e6ddfe2e210e2d25e61e8a6e238e27e6220e22fe0e6,0x4e53e2a389f2a4e7de0770e00e0b70b0b223420e14fe56626fe26fe2233553d33e20e33e2377233388f1e34e859e27e60e03fe0e69e28e61eda0e622f8fe8a7e20e7c0e51e8a3e299661e85a7f844385f437e1a5e21e9384f8a8a4e0a0e36e71e626fe26fe1e61e9a0e63e70e9a446e69e28e61e9a0e6be2ae6220e69e78e64eda331e05c2e28e01eba5e71e9dbfebaba4e0a0e3444e18e0442e10e0118e0443e13e86e49e02e10e01fe6e23e01fe69df2e4a220a0a04e0a1a3e01fe380f01fe004e6ddfe3e0abe0fa02e8a0a69cf4e0aecec0e0a77221e93eec5e92269bf2e270e51a5afe5afe37ef5afe0e25afe5afe6e299004e5afe18fe69af0e29950e95e18fe117700e896e18fe6a8f0e50e7c008e7cde0fa02e22fe22957c7cd31e26a8f1e50e337cf333e2d18fe0e2500e18fe30e7c0e291e7c357c7c0dfe2e122660eec1e1a681f666ef6111e41e1d0eec5a6fec1137bf37af0e13e242266df2e80a0a3378f39e2690f2e52651f0e25f5f55377f5bfe1e21223322002d0e57a114e26a2f7723e85a4f8113f113f376f113f3e269df2202d0e8110e87a112e269bf3e2d220721e80e582e66fe7a27a375f66fe6e23222e87fe3e64fe68ff1e26a1f2686f22064fe2650f25e85f4f283e64fe374f64fe0e2333e242e21e1d22675f1a17e85f3f1a1a5a3f811373f1dd696fac68ef264ff3b5f1fd22686f122335695f,0xe00e1003e61efe1efe6e00e11e77e16fe0e64a4a3e16fe1e64a4a0d1e03e67761efe1efe1116fe16fe4e1efe00dd06e7de1016fe77063cf77063bf3e11efed0e100d0e76e6116e00e100d1e7007ffe0e6d0e610e7d75e00e9a00d2e1a4a4a063cf1e03e64e02e45fe00dba07911990e0b00ba2e0ba0baba990e4c0e02eba6e09e20e4c1e20e7b0e03e81e4c395f4c6e4a5e02e84e02eba3e299394f4c8e7992e81e4c0e24e6baba4e60e24e1a17e90e1a4e599393f3eba5c4e0a2e1a990e51eba08ee0afe11ee0ffe223e9baba4e03e199392f4c4c8e70e81e00e2ae01e4cbe29220e02e82e4c391f4c4e75e84e01e3a2e02e3a4e4a2271e899390f4c6e21e7b02e26fe118e21e93e83e91e21e91e81e92ecc0e1a2e59938ff2a2a1e85e51e6a0e51e2a3e20e90e14e0223e96b6b6e04e7ce03e9225e9338e023e96e66e6b99f9fe913e20e90e16e042200e1ce03e13e22e90e18e00e24e90e1a2e98ecc9938df00e2aae62e00e74e6baba8e61e11e61e14e0661e00e13e0663e04e11a099638f38cf420e6a0e02a9936acf911001a5000ecb0e2a0baba2e2a0e01eba6abfba008e2a4e05599550e92eba1e53e90e2a1e0ad00e0a0e00e0a00eba0e56e05c1e0a1eba1e26e5c0a0a220a0a222e0ce0afebaba220a0a2250e5c0038bfddba01eba00ee20a0a1eba2200eeba38afba001e0a3e05032e0a6e00e1ababa0be20e6a0,0xe70e1776c8f77002e60e1bfe6e0d102e11e7001e76ddf0e76dcf73e04f6f0e06b2f117f00e58fe00db0e74d8f0e710e76d6f0e763fe1e06d3f85fe00e13e0d1e70040e66daf0e638fe554d7f3e06d2f2a02e2a00d1e7001bfe0e66d9f0e68bfe74e06d1fd00e11e04d8f0e76e6d0e7d27e06b1fd00d9a1e0d0e76e60e2a0e38fe7e06b0fd00d2a1e0d0e76e6d0e7d73e05e93fe1e9ad1a1a5d1a1a0506cdf030e1a9a9a10e51e3a1e17fed6e17fe4e4f2e17fe4f6f17fe17fe6e5ffe397f9e5ffe01e0a1e64e26fe32e0a0e1a6ccf6e61e9a0e6d2b2b0e3a250396f007e62e29e0fbfe002e9a0e26e02e28e03e3a55d1a1a3e0a662e1a0e6fbfe1e53e1a10645f1e01a1a3e01e5ffe2e1a6cbf5006caf6c8f4e04f6f1e06aff5ffe05ffe5ffe3a1e0d1a1a4e0a6e01e0a4e02e3a00d2e1a4a4a226e00e4a7e0d10d2b2b0e3a220e700ee4a770e63e1a3e65fe11003e62e78e01ec7fe9a9a009e79e65e9662e16e618e05e1677666e11e911d990163ff3e11e7dd77d0106c1f01e1a1063ef2e0d7785fe185fe6c0f12e28fe0085fe6bff0d0e77ffe7ffe6bcf16b8f776b3f71e1006b2f06aff000e14e79e6770e67ffe5e70e7ffe6bbf14e611d0e116fe1d73e16b4f1d6b9f6b5f0e09efdada6aef2a003e610e7d73e093fe0e0d001e9a9e79e60e43fe667665e1dd4e11e64e12e66e13e6776ae100dd0e0d60e01e73e61efe16,0xbe2ae6220e69e72e10cc770645f770641f6e1398f1771e10]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 := dS 1572 [0x3a42016867ac2031685731d42031a9746d4203685731dd8420357d84203543d7d87a4203687d842036867d83a4203574252d036857d85b20368575b203168577aeb420317eb4203167420315afd74203abe1577aeb4203168083aeb4203150838d42035638d42036857eb4262d036850842088d3685707dc0e20315707d49d203157aa384201673842016b973858421663858420167384209166384209016738d942016738420169a738420ab16738420162a738420165973858421567385842015738584201560838420915678a3842016738ac203157384201a967d838420167385b203157384201686738420168560838eb42031508da42031a97da420387d574203ba5642031ba57da4203ba57da420b0d157da42093157da4b5d0315742b03156422b03157da42b03157da21d203157da38420167384203ba5738420b0d1573842b031573821d203157362f42031578a4203145d78a2f4203157d8d4203145d738420145d67da4203145d742079653842079663842079567da42037957420379545d704e4203157420315133f736d42041d157429c2f0315736dbbd20315736d384201673842041d15738bbd203157f7d4203295742032958cd78a420329574203295a97abd4203295742032995d57f7d42031574203158cd74203295597d842032957abd420315738420296638420295673842032995d508da42032957,0xeee4203157472f42031577a5b203165b2031665b20315678a5b2031575b20315a9760dd85b20357d85b2035597d87a5b20317d85b203167d8785b20357d85b2030a57d8c85b20357d85b203dbe1508d85b299e03150806d5b2031575b20315f5d736d5b2031575b20341d1576c5b2031575b252d0315731dd3d42035742031fd1574209e0315746d4203543d74dd4203157d3d4203543d757e420315731d4203143d7d6d4203167f2d4203167420316c7d742031a7d67aa4203686758423168675842031686084209316867420903168608d6d420315742031a7d5731d420316742031643d7aa42036857584231685742093168574209031685083a4201663a4201567f2d4203157420315bde74237d03157]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 1840) (nx := stop_x_6) (dH stop_P 1759 2701 [0xbdfd00d9a1e0d0e76e66f3f0e76e0f27e01e46fe1e9a1e2663e211e27e61eca003e69a9aae054e82e65c7e4a4e61e9a007e65c26e06e77e6770e61e76f2f76e63e09a9a4e0d3e01e1d6f5f6f6fd1e1d99fed99fe3e15aef99fe474f99fe6e13a8f9e1dd77d01e11e1a2e12e06e13a6f5e1476f5f0d7caca1cc1e199fe99fe6ddf06cbf099fe06bcf16b8f6e14e77e63eca66caca2e71eca6f5f666f2f661eca4e66bbf162e100d61e00e71e61bfe72e08bfe0e0d0e0dca02eca06eca4e7d77ae63eca0e6001e61bfe1bfe2e030e0d0e0fafa02ecabe28e61eca0e6001e216e05e85e02e84e02e3a003e66def16e00e170e077111e06e1acc7713e06f0f105e1663e03e719e0d0e76e61e16def17e05e16e4a2662e84a3a5fd4e20011038fe0e8d0e8d11200ee4a220e63e81224a3a4fd003e62e28e0dd00e100be2ae6220e64e72e82a2a3a3fd6e7001100e8117de2642f22056e8225adf83e119f3a2f119f6e4a2661e8caca39efca2e21bfe3e2000eca30e8d0e81ecabe20e06fe0e63e81eca39dfca2e21bfe1bfece4a220e63e81e139cf14e26e65e19e0d102e14e70e81e2a39bf2a4e0a38fe3e51e6a0e51e2a1e7dd77d010ecc1e1a706e2f2e06e88fe399f5e88fed0e71bfe1bfe3e1006dcf06caf006b3f0e88fe104e79e6770e61bfe5e70e1bfe114e6d640f5776b7f119f003e641e2118f0038fe0e0d0e0dd00e100,0xeac70eac3e1a1eb2fe3b4fb2fedb0e70e9a40e76e3f2e7ac2e1a6c2fb2fe70e35e7ac7ac77d703e1a1e11ef3b3f11ef33e76f6f0e700fe00fe2e1a6e4a770e4a663e1a1e13b2fcaca1e73eca0e7112e1a2e72e26fe1e36fe664a774a4ad1ad7e7226e60e14e95e66b96964a774a3b1f36fe0e10fe4a4ad6d0e0efe24e77e677ce672e030e70e46e016e74e0724f85fe00e10035e0d0e75e6440e76ebf27e01e91fe191fe006e75e6770e60e25fe66446e61dd010e03b0f00e11e46e0d77014e0720f10ae100d6006e61e16e7f17e05e1d77dd100dd0e101171af0475f0164bf1e13aff3acf0e1443e1cc0e150bf6cdf6c1f167763aef1e06fed3adf58856c7f2a6a6a2a2a001e66b6b4e035e03e61bfe22e0712f0e070df0e0709fca02eca4e1bfed3e20e64a4a222e04e86e02eca2200fe00fe77003abfddca00dca003ee27b7b0eca2204e86eca3aafca003e611e2713f00711f0e070cf0e0708fd00dca1e05e617e05e6d1e219e06fef22d0e2d23e0fbfe00707fda02e9a1e2d2248ff3e20e60a0a222e04e0a6e02e9a225577003a9fdd9a0055005e85e05e89e06e9a003e6d0e2d23e00e9a706fd00d9a1e03e6d0e2d23e0d0e0d001e9a72e0db1e76f5f71e04e1a10e7705f0e710fe0017fe0e0702f0e06fff85fe00e1000e9a00d0e75e61eca0e1bfe7e06befd00dca000e61e08e617e0d0e76e66f4f0e76e1f27e06,0x2241e80e60e22e63e21e13e20e9440e24e60e10e01e21e16e61e2752f4e24e0221e19e0d22e010e01e20e16e03e1661e0552e1884e02e20e91e50fe4e011be21e9113e85e91e5ec53c2f7e2a1e6a0e53e8a58e0a71af53e860ff58853c1f2a2a7e8611f551e2a0e6a0e51e2abe241eec4e83e8a3c0f8abe70e6a6e51e2a3bff2a0e200188260ef010e822002a2a1e12e41e01e66e06e13bef9e44e100dd01e11e45e174ef9902e96e174dfdd74cf74df0441e0d00e12e6d6e037ee11fe4e771df3bdf10e40e711776d0f4e771ff700651f701e1db0e7d8e7d7d77d7077723f13e1a1e13bcf141e70eca0e40e7112e1a1e71e1a71a64ff79e36fe10fe732f731fd7ddd7d1addd1a1e36fe1e76f9f776e6f72e1a6c6f2e36fed6bd707732f731f07722f71cf7005b2f1a477f1a36fe3bbf3baf2e36fe0011d71ffddd0e717fe17fed478fddd01e36feac00b06fdf0efe6f8f6e5f0eea50cf6cff6c5f36fe6bd6b1e7ac732f731f70d01e1a7064ef2e06e4afed5e4afe72af77729f776f7f776e4f77b7b0013e06c4f2e4afedd00729f707071bf0ac010d9e03b9f01e4afe00d085fe101025fe25fe0e06fcf7b003e7bdbdb3e04e1a64df1a476f3b8f121f121f1e1a651f1a10478f1a00e1a1185fe336fbf51a1a550e1a6cef1e1a31e1a0e9a3e7d7d77d705e1a5b1f1a2e120fd785fe3b7f120f31e731e76faf0e7552e1a5e7d7,0xe2443d6f41bfe6e70e80e1a2e5993d5f3e8a6e50e7c0e51e8a3e21e91e80e9445e271ff2883d4f9c22d220eea33220e00fe30e8d0e87a116e2d0e2764f0e27723e807fe07fe3d3f07fe2e2719f0e275cf22020e12230e8d0e87a7a20e15e275bf3e2d0e2ea0e27725e81e1afe3d2f1afe4e22e06fe5e7b763f2777b7b71ef25e83e2afe3d1f2afe3e2759f3e21171df1883d0f0e1719f1e210e2002e87e2758f2e21eb3fe4e8760f0eea20eea0e2d8ddd757fb3feb3fe760f2ea71cf23cff125f122112248d5e2756f2e2118f118f0e2760f77227b7b06fe21e8d124f755f00d0071bf2704413cef124fd12299222eead1e20e31e930e8d53e922ce7b0e06fe2777b7b5e83e19fe3cdf19fe5e240e290e27723e8443ccf41ae2d221e7b2e81e41e213e2d1e213e22e40e27725e81e43cbf44e22e13caf0e11bfe4e2002e8be21e891eea0e24e96e206fe06fe277227b7b88d19fe06fe07b7b7003c9f19fe91d2e1dd22dd1752f1e11e80e1658f115b3f847af86e13c8f5e130e2caca1e1cc5e11a1a611f7753f1a1a1e18e290e4a224a215e83e13c7fcaca5e234e20e1a4e4a2273e8caca3c6fca2e21bfe2e2021eca9a9a0e8d0e8fafa22ecabe206fe06fecaca275e81eca3c5fca22dce2990e1a0e50e1a3c4f2e3a3e2752f1e21122113e81e13c3f1227ecc88de21e9443e83e45e21e91e80e9443e202e84e21e9442e24e6,0x7e02e28e03e03fe1e53e04e76e03e3ace16e09e13e72fe1e40e1be40e1445e1d2202e1720f1e11e84e1612f3e01e7a9e13e7a09e44e292204220667e84e7a0e4003e62e28e05e49e28e64e41e10e22e612e2668e2661e46e22e62e12e02e28e04e41e2773f4e26e03e21e1770f6e00e100d20e01e25e011d6e2002e18e011001e4001e93e011d102e176ff10ecafedada76cf2a1e00e28e00e4be28e63e4244003e66e7f16e00e17e2d1e2ae03e1d00227e040e2d2e210e0d4e012bf12bf0662e05e85e00e81e02e47fe00d2240e8443daf42e72e83e07fe0e4c6e23e4c75cf4e4a2200fe00fe0e4c5e1a3e4c3d9f4c3e1a5e518fe18fe0eec3e50e83d8f2e03fe3e21e91e1afe2e62275bf4e200fe00fe2e1a993d7fca0e24eca1bfe2e20e06fe2e1a1eca5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 := dS 1593 [0x203157372f420315776d425d03157ac203166ac20310a578aac2031678aac2a9e03150806dac203157ac203192d57daac203157ac203b0d15716dac203157ac225d0315742032fd15742fc2f03157d8ddc420317dc742031508dc20193157dadc420317dc420eed3574203c3d5642031c3d57dc4203c3d574249e031574203c3d5a9746d4203167dc420166dc4201a967584231a9675842031a9608420931a9674209031a974209031a9608efe420315746d42030a578adc4203174203b0d1a978aac2031a9754d4203167420311de574203bbe1574bc0314b57d842070d357d8f52f420357d842036b97d858423167d85842031608d84209316742031b8d6704e4203167420316bfd7ffd4203167d842036597d858423157d85842031508d84209315742031b8d57ffd4203157d87842066d84200c357d86bd420357d842035b97d8ac203157d838d42035706d420316706d420392d5742031be157425c2f0315706d71e203157d8420392d57d871e20315795e420315742031f5d678a42031f5d76a2f4203157d8d42031f5d7d84203f5d59706d42031f5d7d8bbd2031576fe4203157420315bfd742041d16642041d156731e42031575bd42041d157d842041d167d842041d0a57d842031d0d7d842020d157d8f4d20315760d4252d03574252d0355977a4252d03174252d03167784252d03574252d030a57c84252d0357,0x4203185d5743ed203157420cad315758d942031508d9420903150800d42031560842c5d0315608584203159a08420903159a08fc2031567aa78420667858420167da7842016778420162a7784209016778d942016778420169a742f3d0166420dae315756e2f3d0315711e420315711e4200c3150840c2f200c31508449d200c3150842ca016617d4203157478e203157aa42035b9710d420315710d420315b90842bad0315742bad0315b9083ad42031578a584231678a584203178a58420316088a420931678a71e2031574203192d67e8d4203157d3d420392d5737e42031578a4203ba578a42b031578a21d2031574203b0d12a7062f4203157420315de57420b0d16617e42031578a420b0d1678a0ed2031574225d03167c52f4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 1840) (nx := stop_x_6) (dH stop_P 1909 2453 [0x28e01e20e7b446e07a7a02e2afe0e1440e22e41e266883e3f445e210e2112e83e20e01eea0e20efe8d5e2770223e2f0e9c266d90b7222e0222e09e213e0117e275ef9e20efe0efe22eaea2663e81e9c3e1f9c3e23e6114e2446e0fafa02e19fedd22d00e82e02e13e0f07ee1d0e2d0110053ef0775f00773f2e1cccc781f16e21e92e16e0d20e01e22e48e0772f104e14e29223dff175ef6e2112e86e2005e48e05e4001e6004e48e0771f104e12e23e007fe07fe5e21e07fe780f6e07a7a02e4001e6446e019e2d1e2ae01e07fe1e05e84e03e03fe4e02e03fe1e00e28e00e44e26e6448e04e2005e48e05e41e277ff226e65eca1bfe1e26e61eca0e01afe1afe7e2d8e201e4665e81e43def4002e66e46e00e1a4e50e63e8addfe26e54e61e8a007e6ddfe3e23e04e20e62e24e60e02e46e04e22e02e28e05e13e02e2ae01e4cae291e4c0e0662e82e4c3ddf4c0e14c4c0e2303e1dd22d07e15e877bf00613f3e0ae13dcf5e17e21e4c8e204a220e4c5e81e13dbf100d24e030e2d7e2dcfe6e01e2a115e01e2dcfe5e0220e44e26e03e215e0770f102e12e200116e04e22e02e28e076efd00d8a004e22e02e28e076dfd00d2a004e22e02e28e03ecafe00550e0a7e60e5661e50e0a868662e0a6e61e00e54e01e3a2e04e03fe02e68866775f54e01e85e3a613f3e02e84e02e3a00d0a8e01e8001e2882e588be08e60e02e5,0xe22e60e4a2e6caca1e21bfe26e61eca2d4e1bfed3e20e64a4a22627724e81e1a2e62eca2272e1afe3f5fddca66dca60e2caca02ee71e1afe2264e86eca3f4fca1e2798f228e61e1bfe10e26e62caca622797f2e29a9a6e21e64e1a2e62e9abe2ae6220e6220e44e7266883f3f43e21e1afed0e20e42e81e41e2796f794f22792f672264e81e69a9a22d2eca3f2fdd9a61e9a0edb0e6b11d22d21e1afe0edb66618f6d6629a9a66e25e6220e62e6b444e65e2d226e8790f0e23fe0e7221a1ad0acdac2790f723f1f12df022442233d5e2d4e2790f4a4a668814fe14fed12cf0060e0dbdb6e00e12cf0e00e6d0e64a663f0f12cfd4222e61bfe1bfe0e26e61eca3e2993eef1afe1afe6e70e81e00e22e678ef5e02edb2e05fed4e27e00e90e62fe1e23e31e0a665e8616f0e1a53edf331e85c5e8618f0e51550e30e51e3be20e7c666e51e8a3ecf8a0e05c5cae577662e57eba3ebfba1e0a47bf5e5991e5883e91122113e23e8f64e14e611661e21e40e14e80e42e2d1e2723f1883e7f176bf5e210e2112e81e2786f223e8000eea0e2d8d3e277ef1e277785f02722f23e6f9c9c2240dac77df774f12fe71e2784f2e2016e05e277cf1e011e06e276bf222e0efe3eea783f1e200ac22eaea2721f25e81e9c3e5f9c2e24e022719f22780f1e030e0d0e07a7a02e07fe5e277ff4e2ac2e1afe0e20725e81e1afe3e4f1afe1e2782f,0xe1a53fef8e34fe2e1a990e51e34fe221e8007221a1ad5e27adf1e24a4a05e90e42e95e005fe9020723fcf12ff42233d907acf7a8f12fe4a2e24e05e27abf1e013e03e62e28e05e47e27b2f25e07fe41e20e4007725e81e43fbf422d4e200fe00fe2e1acaca3faf5eca1bfe2e20e7b2e1a1eca2e24e01e21bfe26e03e73f9f8a9e70e7c0e51e8a003e62e28e07a7fd00dca1e03e62e28e07a6fd00d9a1e03e62e28e01e56fe1e07fe0eba78ef2e26e0224e04c4c4e2ae01e4c9e20e7b0e03e81e4c3f8f4c0e24c4c0e20e07fe0e24c4cdd22d0722002e05fe5e87aaf0061bf3e0ae6bfe3f7f5e6bfe00d21e02eba5c3e28e01eba2e24e04e26e07a5f6bfe06bfe6bfeba1e03e67e2be30e0a0e01e84e561bf3e02e87a9f6e02e34e03e03fe8e03e03fe1e55e04e77e0fbfe002e9a00d24e03e21e0fbfe1e00e22e42e56fed22042200724f1e56fe5e80e56fe61af3e09e7a1e60fe3e7ace00fe220e03e80e81fe0e07fe2e26e056feae27a5f5e06e37a4f3001e40e28e00e4ce23e40e03e82e4244003e640e2d23e030e0d0e00e07fe49e2d2ce00e48fe0073e0548f2e26e00e305e85e02e82e05e3d7e279df4e2770e62e1a2e1afe3f6f4c3e7668e70e61e03fe2e62e03fe3e01e27e05c1e279bf9a9a2117a0f911990e9c6679af61afe1afe2e69a60e9a1e65eca79ffca66990e9a6e61e00e22e678ef1e0d3e00e9a22799f1,0x48cf17a62e791e14fe220e14fe7a100b905523353b5514fe14fe7ddfd36e21e34e2922d3224a4a2634f29e35c4f36e7ad7d8f227cbf1e85bcf848bf82e140ef0aee1d727782f88690f2d881e19cfe9cfed1dea27d0f27c9f786f2785feaeacdfecdfeea68ef40df9c7b7c9f1eead2d0e733fe33fed5d5d81e9c23fe0eea7c2f7c1f1eea7bcf1eeaddeaea0e2d22008840cfca2e22e1a1ecad227b7b233fe0e8d0e8dca26eca7b2f2e2d21e4c2e2ac0e27caf275e81e4c40bf4c79df21e4c4e20e1ad7b7c9f22d784f207b7bacd1782f201e7b227b68df585840af19fe19fedd2e19fe25fe0e7b7c0f00e7b25fe25fe4e7b7bbf0e853e868cf0e85409f34fe34fe1e8690f5534fe34fe0e8580e51e34fe30e57bff0e57baf55333e34fe22d21e01fe1e2d22d252e81e582e01fed201fe408f01fe331e01fe4e20e51e1dd22d03e123fe0e225fe06e1d2200e12e05b8f007bef006e1405f2e17bdf5e100d604e0a3e02e3a1e00e3a2e0dce28e02e15522e599404f3e8a5e51e6a0e51e2a51e26a6a00e2125068bf99125cb92e1d22d1e130e2323e15b8f21a27b9f1ad2e33fe3e15b9f2e33fe9e1403f9e11a1a950e92e18fe4e2b220e1a6e0c00d3e1a4e7c0e3ce0fa02ecb3e27b7f23fff116e70e80eea1e0efe92eea68af994e0efe75ef291eea0e23399d53e9d0e27b7b88d00221e7b4e06febe0fa02e19fe0e2921d152e80,0xe29e522024e53e5bfe416f34fe02e8004e6440e8d28e0fbfe1e01e9afa02e9a1a6e80e1a0e54e84e93b3b8855833550e3b885d30883b3b14fe14fe0b2e7636f3b01e0b220e14fe]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 := dS 1350 [0x5d5842031608498031664298031675849803167584298031608da58423167da58420317da5842031608da420387d674203ba6642031ba67da4203ba67da420b0d167da4b5d0316742b03166422b03167da42b0316721d203166da21d203167c9d4203167dc420162a758423162a7584203162a08da420312a758d4203167aa420903160842090316b90842093162a742090312a7420903162a08584209031758420903160842031b4d674209031b4d608da4209316742062e31670b2031660b2090316758d942031608d942090316084203185d6743ed203167420cad3167b9d420316700d420316700d4203169a0842c5d0316742c5d03169a08584203169a08420903169a08d9403169a7fc203166fc203169a742a1e03157420e1e3157429ad0315710d42031560842bad0315608aa420365975842fb03574203f85642031f857584203f8575842031f85085847c03157498031564298031575849803157584298031508aa584203150858420315b9085842031659085842fb0356084203f8567584203f856085847c031560849803156742980315608584980315608da58423157da58420315084203ba56742b03156721d203156742031b4d574209031b4d50842062e31570b20903157aa420903150842090315b90842090316590842093152a7420903152a0858420903150842062e3156080b20315670b2090315608,0x420ef2f3157e82f2aad031571ad42031571ad42070d31508add48c031576dd48c0315748c0ded315744ed8c031576dd420315744ed203157aa4207be16742a1e03167420e1e3167429ad03167aa42036b9710d420316710d420316b90842bad0316742bad0316b9083ad4203167aa584203160858420316b9085842fb0367d6d58420316084203f86642031f867584203f8675842031f860858420ab1675847c03167a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 1840) (nx := stop_x_6) (dH stop_P 2017 2797 [0xf9fc0e9d35fe0e7bfe935fe35fe2efcd599dd99fcfc0e35fe1e93b3b2e900b3b3b0b955d0e0b99211248803fac0b777b7beaea0e20e7b21a1a802f1e0efe0e24a4a1eea2233801f0efe2e71e7b0e06fe2804f7faf6e21e59fe4e29227e6f59fe2259fe726f27e89c2299c2259fe41dfd59fe1e2728f7e6f59fe2259fe1259fe87f9f0b2e1a00883d814fe14fe35fe55d5d535fe5d2e35fe1efc0afcfc7f5f97e5f35fe7b3f793f35fe725ffc53b55bff5d535fe0a0a0b90b935fedd35fe41cfddd0a0a1e0b2240e0a3b53b53b53b0a0a17a35fe7f8f97b4f795f727f7e5f35fe0efcddfc35fe30e4a77221a1ad1e27f4f5e27ebfd2620241bfd04a4a266dea7f3f3b7eff90b7e8f6e21e1bfe4e2d2d22713f204a220667e8ca22d4a224a41afd9e2d4e2d2204a220667e89a22d4a224a419fd6e21e7ffe4e292204a220667e83e7a1e1cfebe20eca0e03e81e19fe418f19fe0e27b7b007ecf19fe004e0a9e01e14fe2e02e675af00661e76fe19fe19fe0d8e02ebc21127e4f2afe2afe677eaea7b7b0e2ea2217e3f11e06fe0e24a4a0e7b20e06fe7e2f15e2d2d4a24a27e1fd64a77d299417fd9ba60790f6ac99290b006fe06fed6214fe14fed0a0a1e14fe220e14fe50e0d19fed19fe77fe2afed2e77fe1e76fe19fe19fe90977fe77fe078ff0667dff07def077fe06aaf076fe61cf7e7a1166d0791f6977fe76fe76fe0661,0x557e81887a442fd1e27c6f2e5270e22e58440f66fe3e20e01fe331e5250e83e66fe0b0b7c5fd1e272ef772df7824f81ef2e3b5d9f0e3b43ff9efe022eaea220e1d0e3d0e20e3bfcfcd02e9efe7a7ad0b0b0e781ef59efe818f02335343af667c4f01e272cf1e00e3b7b7b220030e01ce07a02ea8fe60e73b30e53a8fe817fd30b0b73b12fe81cf0522335673b3553bc81bfd31e233e2d770e2816f283fe43ef13af14e851e20e37c3f0e2d2d22d5225572bf77d2816fce84fe5d8f2e84fece7ad3e7a3e233e2d22d72d2e81e580e343afd6e704e71bfe1bfece0fa02ecaae72e257703e94e78ae79900e50e8424f2e01fe7b7f0e0efe2e700eea0e7b0e0bfe1a1ad62e790e7b0eea0e06fe7a1e1444e4a77188422f6e12e70e8eaea70e9791eead0efe991e0efe4eea0e41e959feea9810f139f99809f53e91e27e0bfe1e59fe922ea1e0bfe5e81e0bfe5c5f9981e59fe9c2292e9c421f9d0e7bfe99c96e29eea22eaea22ea4e86e9c420f9c0bfe0bfe20e9220bfe0e9d59fe9959fe59fe0bfe0bfe2991eea90e59fe1e980ff899808f806f3e91e20eea20efe0efe8807fcffecffe80e9881a0e90090e0bcffecffe899dcefe99d899660e31e9fc0b2e91e0a7efc0e35fe0a0a787f950efc55d1e35fe6e5993e0b90b50efc9941ff9d99d0b55d9550e00e0b7e5990b0b3b1e0a7e5990b5541ef3e0bfa52e0bfcfc35fe0e9788,0xe56fed220722006fff1e56fe5e80e56fe623f3e07e7a3e1cfe3e7a2e26e022d0e2d0e2d1e0d0e0d0e00e1cfe1e27ccf4e727288449f1afe3e21e1afe79df220eea72e81e1afe3e2796f2794f0e263e81e79fe448f79fe13e2d2e20e1a1e2796f1e23e80e13ff2837f7221a1ad0794f2837f72447f13ff07221a1ad2e24e06b6b4e00afe3e01e0a1a55e8622f0e1a5446fd51e85c5e8618f551e0afe3b3b0afe0afe0e81157cbf277241832f2afe2afe25fe77eaea7b7b06fe13ef0e27ea2441831f11e2792f3e2d2d2837f7288bcfebcfe82ffbcfe667caf0837f0729f1e0ddae00ebcfe0066837f772d72445fbcfe830f0ffe7c9f00760f732f01ee0dd00e25fed0837f7b7b3b0d60d731f0bea282ef12fe7bd25fe25fe20d5e21e06fe5e7bd220e07fe0e0730f25e81e2afe444f2afe06fe000e2734f10006fe282df2afe2e24e01e2d227abf0013e01e0a0e3b02e530e015e055e0550e0d2afed2afe0e77fe7c8f2e76fe82ef0d02afe075ff0072ff1e76fe82bf081ff02afe069ef00e76fe621f3e0be7a1ebc3e7a667c7f0e0d00761f733f1e0d02afe0d000e77fe76fe76fe8e0d2ebc1a620f0b0b3b8858533550e3b1a1a561ff35d360880e3b05e21e34fe5e5bfed0e5220251a6e561ef551e5bfe443f5bfe660e80e03e861df2e02e810e8d88110e005fe5e048ff2e0d007a07a10101a1a8e8db1a1a0afe0afe2e1ad,0x89fed8d8d89fe0ecffe0e3d088fc3bfc1e147f742f5d5d3b50eadea23fe8fc0d5d50e35fe7d4f3efc85ef842f835f578af762f55738f0efc553b3b55d3f5c9f1e50efcd0e5822f53bae15fe450f5e15fed15fe1e0a737f552e3b2e50efc330e53b3b8853b3b553b2e51efc627f1e53b53b5544ff3e15fe7a52e15fe35fe35fe7d3ffc865f860f843f838f78bf765f741ffc736ffcfc3bdfcd44ef15fe15fed835f838fd5ddddd51efcdfcd5842f843f0e3b1e15fe740f3b3bea628f3b3bfc626f12fed5d5d3b3b53b221e8007221a1ad1e285cf227adf3e2840fd27d0f6e0dd00edbd220d3e03b3e083efd06207244df145f7221a1adea85bf7acf3b851f84af12fe83cf2e26e0223afe22857f1e0855f0e084df0e0849f07fe02e07fe1e20e1bfed0e2858f0dd22833f072200705f00d05e8d00625f3e0ae3afe44cf5e3afe9e27b2f23e07fe7cff1e2d1e27b7b0e07fe227727e85e07fe44bf07fe2e26e0220e07fe856f00833f00854f0e084cf0e0848f3afe03afe3afe07fe004e26e022d0e2d221e07fe7abf00853f0e084bf0e0847f143f00e6bfe002e26e00afe22d0e2d0e2d1e01dfe00846f142f00e3001e27f0f710f27cef0e2d0d22052200702f00d05e884ef00d3e0ae1dfe44af5e1dfe0e0a0e04e8110e061bf3e06e8d0e0624f7e06e1dfe2e26e022d0e2d0e2d1e0300845f1dfe00e1dfe001e20e7ffe7cdf2,0xfe757701e1afe45df1afe1e77daf2e5870e00fe6e66fe331e5850e82e50e845cf2e66fe4e488cf7718845af4e12e70e888cfea0e0efe1ee2fe0e278dfeaea74af7749f0eea6a3fea62ff459f9c03eea0bfe0bfe887f1eea0e4d0e233d5d5d01e9cd0efee2fe0e277b7b221a1ad1e06fe1e2748f1e0ea5e7b0e06fe7b7bae07a02e2afe06fe14ef0e27ea2441d11e0a1a53e862ef0e1a5458f5bfe5bfe7e80e34fe5bfe5bfe0e1a580e51e5bfe7d8f2772248877fea23fe777b7beaea0efe14df0e277b7b221a1a876f0efe0efe7863f783bf747f773df3eea96fe96feea62cf456f0e9c7b83bf0eea0e4884f0e00fe0bfeea0bfe87ff96fe87ef5870f586ff96fe1e9c746fea22883f886ef763f0bfe0bfe23fe73bd11e20e59fed3e0bfe22836fd22eaea73cf1e0bfe5e80e0bfe62bf0bfe0bfe5daf8490f8ae4dfe455f5e4dfe7e21e0efe3eea7d7f21e0bfe0eea22eaea22ea73bf27e85e9c454f9c59fe59fed0bfe2862f283af22745f0bfe73af0bfe0bfe8dfe8dfe0bfe62af453f4dfe836f83af0eea1e0bfe882f0bfe880f0e287df887cf87af86df867f86bf81e4dfe0efeea7d6f0bfe1e2744feaea2eaea881f886cf1e0efe7861f7839f78cf766f0eac7ea0b0bd628f452f149f25fe25fe839f44ddddd1eea773387bf879f86af866f869f31e149f0b0b7d5fcffe808088743f1a739fcffecffe1e3b451f147f00d,0x4e0aae00e3a2e0441e14e48e05e1550a2e59946af5e8a6e51e6a0e51e2a56a7f9946bf4d66a6a550a2e5893f0e5469f4e8ad26e56a6a0e5d2a52e2a1a1ad0e8468f2e18fe4e2b550e81e0c552e0a486f555e3a881e5892f51e3a467f3a1a2e81e1ad54e7c0e32e1a550e8466f1ecbd82ecb1a1a950e92e18fe4e2b550e86e0c02e82e04e80e37e0111e01ecb7a02ecb0e21e12e72728845ef111e210e7272e81e11e77dbf6e7005e00fe3afe1e7db0007fe07feae07a02e07feae7db771afe1afe4e700fe2200]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ stop_d_7_6) ++ (stop_d_7_7 ++ (stop_d_7_8 ++ stop_d_7_9))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))) (LevelN_append (LevelN_append stop_l_7_5 stop_l_7_6) (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 stop_l_7_9))))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 1477 = stop_d_7.length := by decide +kernel
def stop_d_8_0 := dS 1618 [0x8882d1508423b03157423b03881508403881085760d28420315082842031559087a284203172842031672842031560878284203150828420310a5088a284203150828420315a908c82842031508d82842031508284203168508284262d031508382842031508284203b8150828403156b7284031085728403881572842cc031716d420315716d2842031508420314964203154972842031497284203154908284247d0315086c42031576c2842031508420319b5728420319b5089dd2842031508fa4203157fa28420315084203c0d157284203c0d1508e820315628e820315760d42018315084201831559087a420183174201831674201831560878420183150842018310a508e7d4203157e7d4201831508420315a6d742018315a6d084c42018315086a42031576a4201831508420314b5742018314b5084201a1831508ea4203157ea4201831508420382d15742018382d15088a420183150842018315a908c84201831508d842018315084201831685084262d01831508384201831508420183b81508284018315760d72031577203155977a720316720316672031567787203157720310a578a7203157720315a977c8203157d872031577203168577262d031573872031577203b81577203156b77e1d2031577203108577203881577282031577201831577203155c772075d31577203199577203c915772e903157,0xd84203156b08420316856b08384203156b084203b8156b08e1d4203685745ed203157420a3d3157e0d4203157e0d4203108508420315e2d742031085e2d0860d4203085742030855977a42031087420310867420310856081b42031571b4203108508420310801d50878420308574203080a578a420310850842031085a9086942031576942031085086c420310850842031084b508424a03157424a03108508c842030857d8420310850842030868574203108685083842031085084203b8108508420388155908b6d4203157b6d42038815084203159a7420388159a08c4d4203157c4d42038815084203101d57420388101d508420881664208815678a420388150842038815a908d84203881508420388168508a2d4203157a2d4203881508fa42038815084203]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1477) (nx := stop_x_7) (dH stop_P 359 7811 [0x11e4bdd4e4b1e30d310d1d0b7fe0b6fe0d2e04e1bd1b2e13e1b1eef1e1b332dfe1bff312dfee8fe1d02dfe2dfe16cfdfa00e4b185f4b1e10e1b168f1b1b3dd3d30dd3d0d03d0d66dd0dd00d0d000e1bd2e1bd2e1bd2e1bbffe0e1bababd3d0ddd6334dd0dd4010d0d0101e1bbffe6653fe1bef31b9f53fe19af53fe053fe184f01e353fe0e1b3e3dd3d30dd3d0d033d0d93349d0d94010d0d0166d0d669d0d900d0d00ce1bbffe1b1bd1e1b0e391bdf31b8f9199f909abfe91e1b4e30e1b167f1b1b0efadda441b5fd440eabd44dda7cfe7cfe196fd7cfe7cfe0eabdab447cfed43e44fe2eabdab44dd47cfedd7cfedda33d1feda330eabd3443d47cfe3d3d3d2e3befa43efa1e49e14e48e17e4d5e129fe42cfe7e4d5e1a3fea3fed0e4da3feda3fe3efa7e1fa443efa44dddd0e4d4d440efad41dd4dd11e7fed11d11d144dd41e29fe1e4d429fedd11dd1468fed4dd68fe68febdfed68fe68fed468fedd1168fed1d68fed68fe0efa2e46efa113efa49fe1d0e49fed6cdd49fe49fe11d6cdd111e4bdd3e4bd110efa49fedd49fe1dd13e30fe2e4bd4b4b49fe8efed8efe18efed1d6c8efe8efe16cfd8efe8efe0e4bd4b4bd8efed8efe4efa2e12efa113efa3dd3d33bfedd3d3bfed3bfe3dd3dddd3bfedd3bfe33d00ffdda334dd00ffdd400ff3bfe3bfed00ffdd100ff3e40fe2e1bd2e1bd2e1bd2e1bd1b1bcefa4e33efa,0x1d3f0e6aefe1c6f44aefe29fe11aefe18cf1e10aefee6fe044d0d6444bfe255f254f11245f0d02e130c0fe0d0303e4ddd93e4255f29fe254fd41dd4dd1123bf90e116fe1116fe0e4d94e4dd4251f1124bf24af239f91402fe234f4dd02fe02feedfe902fe02fe232f402fe216f215f1102fe205f11f4fd7fe91d2f902fe491c5f41e4bfe1e4e9fe44bfe1a6f1a5f119acfe1e102fe9177f91e49e18e4d2e12e4be129fe6e46e04434d4e48e129fe429fe40defee5fe061d11e4bdd4e4b1e61d0dd10e4bf1fe4b4b2e610214f2e01f2f001d1f0e691fe1c4f6191fe1a4f10e4b1e1091fe175f046d0d640d4d1d0dddd114bf1fe1e4b30b7fe0d0301e190fe1d0e90fed0d990fe90fe11d0d9117e4bf1fe4b4b90901d0d93e1d1e4b90fe0233f010effe1d030b6fe032e01f1f001d0f0090fe9d3fe9191a3f13e57fe2e4b18af4b1e109174f02e34422cf6e38ffe8ffe20df3e3d3448ffed4331ecf3d5fe3e3446d48ffe6d601ee31f0f4e3fa3d1fe3e31c1f344da1a2f48ffedabefeda3e316af1b1b1e49e16e4d3e13e1b448e1b2e4be1d0e4d0e41b6e419ef6e11e1b44fa4d2e4dddd0e4d4d41e3d41dd4dd1120afd11d11d144dd4ddc0fededfedddd4ddd11dd140e1b3e46e1b202f1b1beefe1e1b330dfe1c0f4dd0dfe0dfebdfed0dfe0dfe1bbf40dfe19dfd2fe110dfe188f1e10e1ba9fe1b1b31d0e3d0dd3311d0dd1,0xf2e4bdddd1267f25af1124ef1e4bd08fed08fe108fe227f10e4b208f4b4b1fcf08fe1dff08fed7ad7a17a1b0f10e4b191f4b1e108fe7a17ff7a0e1dd44f3fed44abab11d5eab3e4b442e4bdd249fd23dfdddabab278fab270fabab44266f259f11f2fe1e4bdd3320dfd33abab08fe3236fabab443226f40e4b207f4b4b1fbf31def3dd7a7a196fd7a7aabab7a7a1c9fabab447a1aff40e4b190f4b4b1e37a17ef35e4d42e17e4265f5e14e4222f3e11fafa4fe1ddfa4fe4e41abf6e1a4fea5fe17dfa4fe2e46e1d0e4d0e430e4d0e4fa0e4d1e40e1d08ee144277f26ff411245f123bf1e1264f5e14b9fe235f411b9feb9fe20af3e1221f3e1adfeb9fe1dcfb9fe481fe1c8f41181fe81fee7fe3e11aaf2e118ff2e1b9fe81fe17cfb9fe4eabdab440d40eab26ef60e40256f1e01e6443220f2e0c1fe00ebfe000eab44c7fe1a9f40c7fe18ef01e3c7fe17bf3ab26ef644262f0dd4410249f0d0102e31ecf0d03e326efababd64425cf93e4d63cfe3cfe23df93cfe3cfe0eabdab443cfed3e4d0eab446949696d633d5fe60e33dfe0eab44321ff43cfe3206f31f7f661d4f663e5cfe2eabd4feab4491a8f43cfe918df91e3917af39e16e4263f6e14e4218f3e11f6f995dfe2e4be14bfe441b1b1e4dd8e41a7f6e15dfe9179f944fa42cfe1e4d4d44d41dd4d11d1440e60e4d4255f254f0e124cf023af01e6440f0fe2e01f5f,0xc4f1c4a4a04fe04fe0a0a090d32fe2e05e0ad3efbc2fe1efb26fe26fe04fe04fe0a0a97bfe940fa949fa00e1c00b6fe9d991efb1e0a5e55e0a1e1cd000e1c5efe1e02acf00c2fe3e07e9000e3444efe4efe1e07e64e3ebfe031e650d2e06e3d302e30e699669966dae3d660e3994efe4efe00fe00fe04fe04fe6e6d91e34e68e31d4f1e90e53e0ad0e544e52e92e50ebb3e90e0a4e53ebbaa9941e91ebbd53e9661e00e6444efe4efe2e058e01ec8fe1d3f0c8fe3e692e00cfe5e0d900e3003d90e6ddd990e044efe4efe44994eaa0e9d00af994499d911e950e9d95eaa9aa90eaa5e91d2f1e9661e01e68e53e64e58bce0551e0d093030e0d600e64a4a0d00ee01efdfe1d1f0fdfe3e6d500dd1e032fe5e0d900e3003090a0a092e0904fe04fe4a4a0910e1c0efb4e1cd001c1c7e0d01efb5e05e91d0f1e91e0ad30dd3e5d0d0e0ad0d0e5d0d01e60a0a092e00e302ee6cfebffe1e6cfed66d66e54e3d0e6cfe304be16e426af5e14e422af3e1b8fe31e2f34e41b3f3e11e3bafe182f34ae1dd1e4dd1e41b1b1e4dd1e4fa0e4d01ee411f3fe3e428bf0e4fcfe3e4262f425cf5e4269f0e41124ff23ff1443322cf7e4229f411320ff11fef31e1f34465fe65fe1b5f3e41ccf2e41b2f41165fe198f11e365fe181f32e1268f25bf40e4b113228f41e4b1fdf31e0f3472fe1b1f41e4b1e372fe180f33eab4bbeabd1d10eab27e,0x5e3a0031fe31fe2e50e31fe1e3a1ddf3a0e0a2e5d01e3ad51e3a0991e52e3a35d9e54efe4efe40e3a2cef55d8fe551e3a2e5f556e3a090e052fe52fe6e50e52fe5e3a1dcf3a4e3d3e20e32c0f30a0a4efe4efe2e0be32a8f01ee31dbf6e3c4fe340a2e2f0d0a40102d0f0d01007ee3000e3c4fe3e0a8e02a8f0e03e30e02e0a2e0ce3c4fe33d649dafe942e0ad619d9fe9160e3d3e23e30a0a4efe4efe5504fe04fe6dde3f4fe09ee3d5fe5e3007e51e3d66336e52e32bff1e6f4fe3e67e9551e0a2dff555e3a990e50ebb3e90e0a4e5aa99aa992bdf52e96d5d0a0ad22d22d55d551e62bef502b7f4efe2e0be8b2a6f1e8b664efe4efe66e3a1d9fdd3a01e8b46d0d640aa2d6f53a3a2cef0d01e3abe8bfa51e3afa0661e01e6d552d6f59e02a6f4e0554e62e53a3a3e02e533049d0ad942e0a2d6f8b5d22d22d53a3ad8fe92e3a0a0a4efe4efe0adbb994efe4efe552b2f951e0ad7eaac3fe2eaa0a4efe4efe93a3afa93a3afa96e3aedfe9d991eaa1e0a5e51e0a1e3ad552d5f3e5bb1e92b5f55c3fe0e50eaa7e9661e01e61e3ad2e51e64e58b05ee04e3a0e01e4a1e1cdd4e1c0e64a4a02b6f00e1c2adf00be8c2a4f1e8c6604fe04fe63a3a065f52e065fecfedd065f01e8c46d0d64045d0d5401c2c4f0e1cbe8cfa54045fa0e0d601e61e50e1c2c4f6e02a4f4e0554e63e513e02e53301e0a49d0d94049d0d9407e1c2,0xe44d6d0ddd64044d5d0ddd540fb330f042fed01cd0fafad6e27fe00d601e0a4e00e27fed0e6d4e0a0e9b330f4e030cf27fe00e27fe0030e6d0e6d0e5d2e542fe00d00d53fe00e3000e9b1e4a44d04fed0ddd04fe4045d0d5403e9bd2e9b330f8c4a4a04fe04fe4a4a0d09b9bfbfb2e9bd1e9b4efbd03eefb04ee3efe1e3f5e3efe3300dd6e57e00e51efbc2fe2e0d3e00e3efe000e3efed4a00d04fe3e51e9bd009b3e030bf3efe00e3efe003dd3d374fedd3d74fed74fe3dd3dddd74fedd74fede1b9efa1e40fe3efa1e0ad30dd2e50e60a0a0d2e00e1bd2e1bd2e1bd2e1b2a0f00e353fed0a0a53fed5553fed00e1b1e353fe1e1bd3d3d0ddd633d5d0d5d074fe74fed0d074fe01e1b2a0f02e33e53e0a2eaf555e3a66332e54e31e2f334e5d01e3ad51e3a09901e3d33e3a6e0a02f3f0a0a2fdf068f0a40a0a2e2f0a0adafe0a0a44e0a2e9f0e0a40e0a04fe04fe19090e6336e0a8e31e1f33e3a2e8f02dcf53a3a3e1c0e3a02baf2e08e32abf332abf06ee31e0fbe31c05ee3d5d50e32f6f2e1cd5d0d5d03a3a2e7f02dbf51e3a2d4f1c2ccf4e1cd0d0502b9f002b3f1e1c0e3dce5b2aaf5b5b2aaf3e5b04ee73fe1dff73fe73fe301e300d52f3f535d2e31e1c0a0add52d0f4efe0d9fe4efe5dd00e32f2f302edf350e344efe4efe112d3f1c61e1c9090302c1f36633dd9e32a9f32a9fce31def355d0a0e54e0a2e6f55,0xcd5c30e09fedddd5cdd5cde09feae20fe1ebf5e20fef9fe33d640a36df0a4633d3d0e3d65c5c33df4efe5c5c335c5cd332e27e3d309fe330a0a4efe4efe00fe00fe04fe04fe624ee31eaf5e31e0ad60335fd2e50e60a0a0d2e00e09fed2e09fed2e09fed2e09fe2a1f0e09feae20fe1e9f6e20fe2e338bf5374f0360f535ef05c5c346f0331f05c01e09fe2a1f0313f20fe311f5e20fe08e0a0334f660d5e62e3f4fe63e09fed2e0a30a0e65e3666e3d6632e0a00fe00fe04fe04fe2e6312f362e3550e01e0a4e5bbbbaa2e0ad1e5bb552ebbd0e5d6fe4ec9fe40e0ad0e0a373f0e543e5bbbbaa1e5310fc9fe50e4556d5d0a0ad22d22d55d551e6d50d4efe2e08e8bd3e0ae21fec0fe5e21fe44d6d0ddd640aa35ff511d0f7fe0ddd0100cfed08bd0fafad6e21fe663e01e0a4e00e21fed0e6d0e6d5535ff57e030ff21fe00e21fe0030e6d2e0a9b0e0d0e00cfe00d00d53fe00e30040040ad5d0a42e0a35ff8b5d22d22d51533af5155d55d0a0a4efe4efe0a452eaa55d4efe4efed55dd504eeaad3eaa04ee2efe1e6f5e2efe0e0a9e5aaaa000e0a1eaac3fe2e5d1e5aa0e51e2efe1e5f0e2efed0e0ad0e0a40e5d5535df3e5aa0e530ef2efe50e2efe55663e01e0a4e00e06df40e6d66440e5d56e030df06df00e40030e6d65e58b00d00d53fe00e3008b001e0a1e9bdd4e9b0e60a0a0d2e04e8cd7e8cae27feb7fe5e27f,0x4fd7fe2e92fe443b7f23a0f2394f4bbdbb4dbfe20aa4401357f338f1aaaa99324f931df1e92fe90a0a4e502e0a3e02e0a2e02e0cfe35bf3e0d053fe30355040e639ff66440e5366f4e51e0cfe8b8b001e0cfe1e0f6fedefe00e41e0d6003e63c4f3e01f2f01ebbfe0db0e639ef664a4a0365f01e9b337f4e0322f91fe00e13e6d500dd3e01e8c342f0e0d53fe00e3000e9b6e8c30d0a0a0d9e03daf03c3f1efbc2fe6e01efefe1f1f0fefe009905fe05fe0039df04fe04a4a0364f05efe7e0321f900e1003e33d8f6e33c1f2e3d32e51e3f4fe3e30a0a6d556d502ee31f0f6e3f4fe4e338ff336e50e331cf3e3d0ad0e0ad5d0a1e3d35dd3d553bff55d55d50a0add3ddd5c3fe5ddd5ddd55dd504ee61feeefe1e61fe443b4f0a0a392f0a334438cf55c3fe545438df55362f5455356f5336f550e331bf0e61fe352e0ad0d0e0ad0d551e9bdd4e9b1e30d0a0a0d0dd00c2fe0d2e002ee6dfe1eef1e6dfe3b3f0a0a391f0e0a382f0363f552e9bc2fe03e9b333f0e9b0e331af0e6dfe302e50d2e07e3dd7e3d2e3d2e32a2f01ee31edfbe345375f0361f5401ffe1ffe347f0332f01ffe00e309fe309fe332a2f3316f3315fde3d3e20e30a0a4efe4efe2e00cee31ecf5e309fe09fef9fe345380f0d54010354f0d0101e3d3fafad6e3001e0a4e03e3f9fe3e0a6e0314f302e309fe09fe6e50e3d00d305e3dddddd5c33efd5cd5,0x33f4f2e9bd0d0503e7f003e3f1e9b0e5bd2e5b3d4f3e5b3bef9b3e5b2aaf0e5bae54fe1fcf7e54feddddd033efd335fdd045387f036bf5409b9b359f9b348f4e9b1e5b2aaf032cf7a31ff3e54fe37a0e0d53eff535d2e31e9b0a0ad03def0303ecf3661e33c1fd3e5b3dcf1e33d3f333bdf9b0e32a9f6e31fbf0e3ddd354f2033df2334fdd00e33b2f30398f3390f0e342211358f9b61e9b0e32a9f32bf331ef2e355d0a1e5002e0a3d1f1e531fe0e51faf07cf531fe40e0a3a4f1e0af8fe0e54551e9b339f0e531fe0e532afa5fe50e42e0a2e505d01e31fed0e553fe335d55455d5545535d9e503ddf0e052fe51e52fe3bff2e53d0f1e552fe0e51e07bfadfe07bf552fe44553a3f255155f7fe5533af5510e5385f0e543e552fe0e5329f81fe50e455004e63cff3e0c1fe06e3397f6644226e0328f300e31e650d2e03e33adf0e0d3000ee30e653e9f6603def66d1e63e3f4fe60e09fe2e33cef33bcf0e62e31f7f69e30e09fe442200fe00fe04fe04fe2e6327f362e32e503e0a3c8f1e590e51f6f07af9940e0a3a2f1e0a384f0e543e5bb0e5326f950e42e0a4e5aa51ebb38cf0e553fe335aa55661e053e63c7f3e01f5f01ea0fe040e63a1f660e400367f27e0325faefe00e43e6aa4e01e8b370f0e0d53fe00e3004006e8b3dd0e6ddd03ddf0e00e5050aa3dbf1eaac3fe91eaa3c6f3c5faaaa3bbfaaaa9aa1e92fe1f,0x357f942afdd5eaa414f1aa0e10eaa3bbfaa5e1205f1083f2bd2b7e32fe909090903e32fe9e5efe3b9f4e5efe083f97bfe92b97bfe90e32fe00204f9d991e5efe083f083fd0dd083f083f2b2bd0dd2b2b5e32fe1c2c7f00e5efe5e32fefa93039fa0083f0d02b0d0e0dd0e0432f002c7f3e0413f3e03baf2e097bfe0e0304fe04fe0a0a0d042fe5e00e5efe2e32fe2dfe3307e0ad1e04fed0e034bf00556e0550e030e0ad0e0a10e5d0e51c00fb1e01c00d2dfe00e300de0a9b1e0d04fe04fe8c3e02c7f0e041ff00559b8e05500550e066ad61e63fedd4e63fe1e66a0d01e63fe0036d0d6306a6ad0dd1e6a3e42fe9b34bf04e42fe412f03ee42feae37fe203f3e37fefad9e37fe60d06a0d0e0dd1e034bf00d000e4a04fe04fe0a0a0d032fe6e0411f3e03b8f1e0103e42fe0e37fe1e0d02dfe30301e0a0e1d12e30e0a338e1d6e1dd0e1dae11e3223d382f55dd0e1d11d356f55dd0aee1202f1e134e562e0a3d7f1e530e5b8fe4e339bf1e0a38af0e543e530e532ff353e33e5005d01e3d552e3d55455d554556e0a03eff0a0a3fcf07ef0a0a03e9f0e61e33d8f4e0a3d6f0a330a30a0a2e31fef0e340a0a380f0a0a36df0a0a40a0a1e339af1e0a389f0e0a40a0a104fe04fe130e0a32ef30a2e32e503e8f2e00e33d5f331e9b2e32abf9e31fdf7e345388f036cf5405e9b1e32abf332df3320fce39b05ee3dd1e3d5d50e,0xa222e0be33c2f01ee320ef6e3477f340a473f0d0a405e3d043ef0d0429f002ee3477f6e0a45cf36e01e0a4e01e30e03e0a6e33e05e3477f33d545fafe5452e39e2bfedd354f5d9fe5dd0e30a0a2251e2bfedde33c1fae3fadce320df5e33e0a1e3d0a0a33e0a2e32e5bd550438f55423f2ffeae53e3d52e320cf30e1d9e10e4a2200e1446f3e1be8afe3c0f1e8afe0ae120bf5e135d0d5301468f6e1d043bf0d0427f0de13e0a0e1468f2e5464f0aae041bf16e00e10e03e0a47e09e135d0ad532e0a468f5e1d13e4a04fe04fe0addf7fe5d8fe5dd5e11e0a8e13bff2e52fe04ee120af5e17e0a1e1d552e1463f04fe04fe31fe1e5d550437f55422f18e552fe5e1209f1d1d1331e5b11dd11dddd144ef445f1436f359f433f42ef42cf421fd5e5b41af5b1e13bef2e5bae97fe208f1e97fe1e3112e73311dde3d35b1e340e0a11d04fe04fed33458f3451f330a0a881435f358f0a0a42bf420fd01ee3419f31e13bdf09ee3207f5e37e7d2e04fe4e0224e01e30e03e7d00354f00d00429f9e0d302e33e7d04fe04fe43ef04fe04fed9fe04fe04fed0e04fed04fe04fe339e7d04fe04fe1e304fe04fe33904fe04fe6d04fe5e3223e1a3bcf6e3206f31d42203e1d81e0114e0115e00e10e0304fe04fe310d00f7fe00d00427f6e0382f001e8bd102e1304fe04fe3004224dd543bf90d8fe95dd04d103e1d81dd5e1aa1e10119,0xe50cfe54adf55d0dfe50e3555e0a8b1e0a8b00ee5bb2d9f5954b8f54b7f50e249df8e5aa7e4ffe21bf4ffe6d6ad7c6d60dd0d6a6ad6a6a1e64b2f6a4aef049ff4a3f49ef2e008af08afd0d608af08af44b2f6a3e0cfe1e6a493f0d06a6a8b378f08e0cfe416fde0cfeae24fe21af3e24fefad9e24fe6dd6dd00ddd0d0dd4b6f378f50d5d4b1f24a4f24a2f3223bbbbd444b1f1e0cfe11492fd0e508af0cfe0e6a1e0cfe415f3caf3c9f0e0cfe6a6a3e0cfe3e24fe219f24fe24fedd0e24fe30dfe1e49e11e4bb384f55dd1e13e46e13c8f2ebbae4218fbe40cfe5e1aa4433ae4de2d2d22d20445e81e13c7f8b3e4f0fe2e43e8baa220e8baa223e11e8bd0e8d423e4d2d3e2dbfe24eaad22d22d22488f0e2122114221e4dddbfe22ddd1499f485f142eaad4eaa42eaa414faaaa3c6f2eaa02ee7dfe216f1e7dfe1eaa5e48b224eaa6e200ee1d2922d2d0e421e4d23eaa0e40e81e13c5faa9e4215f4604fe04fe60e1a0e1dd4e1d02b2f01d11484f12e4a01e13c4f8c3e1214f13223dddf7fe50d5ddd01e1d1d11484f113356f54a1e8cd1d2e14a04fe04fe4a1e1a3223dd9d50d8fe59dd01e1d11a0e1dd5e1484f190901d0e1d112e4a0efbdd3efb113c3ffb7e1effe15e0a40a0a473f0a0afafe0a0a44e0a474f0a0a7e145df4e4a04fe04fe044ff1440f0a0a42df3e341cf13e1a0a0a6e320ff2e31e087f3e20e3452f30a0,0xe1d224fcf22fafe22d220e3d22d224e44f3f23e1d443e32e24fdf23e141e1d22d32234e6f224c9f4249bf1d23e3441e5b7e8419f133d3fce3226f35e1dd4e10e4a224a4e1487f11be31fe3d2f2e31fece1225f5e135d2d5326e146df1d548df04fed5493f04fede17e2d21e146df2e54f2f114d8f554bcf122486f225e5418f0e531fe5e1224f11e21e12e31fe2e548cf5492f9e15e0a11e0a8afe5e546df54e1d55d4d7f554bbf10e218e587e1223f15e4d46e11e44d6ff8fe554c8f4baf1e13e46e13d1f2e31feae4222fbe4091f5e1d443ae40e1d3e2113ce1d4e142240e1488f114d5f385f554c7f4b9f1e142e52fe152fe52febe13d0f2e52fe02ee1221f5e1de233224e5f22046e8223cff4e3220f322d22380f22d224c6f221e4d4e23e3d0e8d322e322d224e4f22dafe22d0e2d225e44aaf02ee2332233922642d24e309fe09fe5e8223cef8e321ff30eaffe2bd69fe2bdd2e2b9d969fe94b0f4aff4a0f92b2b49af92b9ebb3ccf4ebbae55fe21ef5e55fe69fe69fed9dd69fe69fe2b2b1ebb1e2b48df9dd2b2baa2d9f92ebb44d0ebb5e55fe69fedd69feddbbbbddd2bd2bdd4d2f54d1f2d9f594b6fbb24a6f24a5f69febb0e2b1ebb417f3cdf3cbf0ebb3e55fe21df55fe32230cfe0cfe4b6f44ebb148cfd0e50ebb0e4d30dfe330dfede2d5d5378f5050e26e58b3ea1fe21cfa1fe30e0ad0e0aaa55aa5510e5d0,0xe40e6366380f66d6638e24e6d462e42eecd22dafe221eecd224403ee2922ec4422443e8d25eaa3dbfaa5e4234f49e7d04fe04fe0e626fe26fe9e604fe04fe0e6366354f66d6632e6440e7d1e74e6dda60e3663e7304fe04fed04fe04fed9fe04fe04fe37e76e26fe04fe04fe05504fe04fe2bfe2bfe3e1ad04fe3efb3daffb5edffe233fdffe3e49e11e44e101eeaace1232f9e1d5e151df2e1aa3e11e49e17e451df4e15e49e8bce4dbe15e8bae1231f7e1fadde1be4de11e4ae109eeaa04ee1230f5e16e4504f6e44eaf2e400fe00fe04fe04fe2de33d9f03ee322ef6e3513f6e310a4fcf2d0a12d0a4e4f2d0a4c6f202ee40e3513f2e0a50ff9e2324def0a0a4c2f4248e80a0a6e322df3556e33e20a20a29e4513f6e3d515fafe5150e3503f3e4dd380f5dafe5dd4e45504fe04fe54de33d8f09ee322cf5e352e3d0a0a1e301ee2d55d4ddf554c1f422e46e58e322bf4e39e11e34dcf38af554cdf4c0f1e13e36e13d7f01ee322af7e4338e1d1133be1ae3d5e44f3f2e4502f0e210a0a110e44aaf3e44dbf389f0a0a4ccf4bff11a1a14339e42e341cf333d6f07ee3229f6e3de14e8f4daf388f52dcf54cbf4bef0e14a9f7e1337e13d5f07ee3228f03ee30e1de3d5d2d5d20e1d113e34fef4f8f7e14f5f5e1d22d4e7fdcfe387f52dbf54caf4bdf0e14a8f0e149cf1e1d2e5b1e17e5b41af10e5b3d4f2e5b06ee1227f7,0xde21e648e60]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 1514 [0x420315a92a0842031a967420310a5a9088a42031a9754d420315754d420315a908420315a9a6d084bc0315642bc0315760dd8420357d842035597d87a420317d84203167d8420315608d878420357d842030a578ad842031508d8420315a908d8c842035706d420315706dd842031508420315f5d7d8420315f5d0836dd842031508420341d157d8420341d15086cd8420315084252d03157d84252d0315085b203156d85b20315731d420315731d420316850842031543d74203168543d087a42031687420316867420316856083a42031573a4203168508420316802d5088a420316850842031685a908d842036857d84203168508eb4203157eb420316850842031684b5084262d03685742088d315707d203156384203155908384201663842015678a384203150838420315a908d83842031508384203168508da4203157da384203150842031545d73842031545d0842037956384203795736d420315736d3842031508420329564203129573842032957384203129508fa384203150842bb031573842bb0315088920315638892031574203b8155908c6d4203157c6d4203b815084203152a74203b8152a0822d420315722d4203b815084203102d574203b8102d5088a4203b815084203b815a908d84203b815084203b816850838420b8157d1d4203157d1d4203b815084203b882d1508420316b67420310a56b08,0x42aad0315742070d315748c03156428c03157aa4203167420316b97584203167da42031674203162a7420903167d942031674203169a7aa4203157aa4203156084203156b90842031659758420315758420315608da42031560842031562a0842090315742090315608d94203157d942031560842031569a087842016642f3d031574200c315742ca03157420315b978a42031678a420310a50806d8a420315084203192d578a4203192d508da8a420315084203b0d1578a4203b0d150816d8a420315084225d031578a4225d031508ac2031568aac20315746d420315746d420315a908420315a943d08dc4203157dc420315a908]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1477) (nx := stop_x_7) (dH stop_P 1322 6349 [0xe82e1a3def991a39fa232fa90e05fe4a4a2290e6b9923df9d0e7bfe97bfe93e71e05fed7705fe3e7542f1e753af77ac5e96b6b7e1a7e90e1d9e10e4a2200e153ef3e14e86e0ae123cf5e132d0d2301546f00ee13048bf0d0305e13e70e1546f103ee00e10e03e71be01e132d2d232e2546f5e1d4e14a4a224a1e1540f5e11e1ad1a32d8fe231a0e1488f3e13ddf991a04ee123bf5e17e71e1d772e153df2e7115e9117e1a7e91e05fed9e7be0770e03e723fe9e0d900e1003e70e05fe0e6b4e05fed7705fe05fe3e7d61e6b3e7990e72e96b6b7e1a7e91d42241e1d14e011ae01e123af00e14a7709919e0d102e19774a004224ae1d103e1d95e1911e912e911d9901485f536f99aa5e1239f1e92e7d0d3e70e64a4a091e10e64a4a0484f6e0ae7efef1fe4e7efe2e6d77d74e12e0d0e7efe101e0a6e9b0a0a1a1a0a0a0d2e00efb51ff2efb483f551e9b2efb2acf026fe26fe1a1a0a2a2a094f52e094f237fdd094f00d1efb33d0a520f0ddd0a301548bf0d5101e9b3efb9b9b2efb2c6f0fa1a3031afa02e1a01a8e00e1a482f0efb2c6f5e01a1a0e09905fe0e1ad1e1a01a137e00e9110de731e02adf1e032fe7e02c6f02efb9e92bfe2bfe5e5b2e23344503f5e36e2bfe42e2bfed22d333b2f32edf0e342255524f1e2bfed03ee33dcf09ee3236f5e322355155fafe55306ee226fe26fe5526fe5225242e85e585e4235f4,0xccdd4ecc0e64a4a3ecc538fcccc1e64a4a0d6e0ae1efe242f5e1efe1bfe1bfed0d61bfe01e1cc538f1ecc38fe38fe57bf056ff038fe055ef1efe55cf5e1efe09e7d7be10cc0e10e70494f770490f6e1241f11e73e1d7711e7118756ef755df172e100d60e01e73e6d0e7d73e00e8c34af0e055bf09ef00e27fe00db0e6d0e610e7d0e7337f0063fe1e0d91fe00e1000e8c1e0a1e1cdd4e1c0e60a0a0d2e035d0523f5303a3ad0495f53a3a7e1c3e8cd6e8c3e1c342f2e8c34af8c8cae45fe240fde45fe00d0e1a3e64a4a0494f1e03e65e01e45fe2e6d500dd3e01e8c34af000e8c55af45fe045fe45fe3a007ffe1d17e4b7ffedd7ffe1dd11e4b7ffe93fe521f93fe193fe48ff11e4b3dff93fe2aef93fe7efa3e30fe3efa1e71e4bdd4e4b0e64a4a0d10e4b537f4b4b1e64a4a048ef1e03e6774a4a91fed14b4b4e30fe0091fed07ffe7ffed0d67ffe0d1d1d0ddd7114b537f1e4b93fe93fed0d093fe01e15e747754df77549f7744e754ef7711ae4a770541f0e177117e1a5e123ff11e27eeb0e05fe543f24a4a220053bf1eeb4e85e03eba2270eeb0023efddba0baba099f005fe54ff21254df0d2101eeb3e05fe3eeb30520f0d030fa4a3034afa00e05fe54ff6e753bfce0770e03e737e02e26fe11054ff05fe05fed212549f212e2d9e6bd23fe99545f0e05fe4a4a2200fe00fe53af1e6bd1a32d9fe231a1ad0e05fe1,0xedb40e758cf1e74e656bf960e33e6d61e14e024cf013e61e1586f17e056af100e13e6101e1591f6e0d1000ee1677660e1dd7e100e1991d02b2f01499f1e124bf24af0e142244e10ecc19911aa357f575faa569f1566f2e11e27eeb0edbd64a4a222e04e86e0ae46fe249f5e46fe6b59df611d2597f0ddd21005fed010fed033d0354f0ddd030fafad6e46fe00d66e00edb59df0e6599f0e7581f27e0563f46fe00e46fe1e610e7d0e7d0010fe008c0e0d0e0d91fe00e1000edb59dfdbdbd612588f212e201ee6bdbdb6b6b2edbd0edb4a4a2261e6bd636523f6366d0edb1e81e1a2e604ee43fe248f5e43fe3e71e6b53af2e7d772e64a4a6e60e43fe0e61edbd660edb598f0e7580f1e74e6562f43fe60e43fe665e1d417e45e11e47e13e2f8bfe2b1f8bfeae1247fde1dd4e11e64e1539f112e62e16e0ae1246f5e146d0d6401efe11efe11539f1e18bfe8bfe57cf0570f08bfe0561f1560f06ee11e65e14e86e0ae1245f5e136d0d6301efe1efe57ef11d1e130f7fe0d030fafad8e1d0e76e60e157ef17e055ff100e13e61efe77d0013e0d105e11bfedd1bfe7ecc1bfedd1bfe14ecc1bfe38fe522f38fed38fed38fe1ecc3e1f38fe2b0f38feae1efe244f5e1efe1bfe1bfed2d20e1bfe0e1d0e157ef06ee14a4a224a7e1d1cc4e11e8d738fe38fe495f238fe38fe1138fe38fe491f4e13e0f82aff808ee1243f5e11e71e,0xae50fe255f4e50fe2e62e10e01e100dbfe0d00d2e50fe4e403ee14e86e1254f2e43e12e8d122e11e0ad0a5d81e50a0a880a0a88555b4fddfe50eaa525f2eaa49df2eaa442f2eaa2b5faaaaae4cfe253f6e4cfe0eec527f5d0a1eec8b5aaaa1e2a44af5d52a2aaaaa2a2a2eaa2d8f55e4cfe3e8d8d880e0aaf550e85cef220eaa2d8f2e84a1f0e8441f991e4cfe252f4cfe91e82eecdbfe88aaaa0e8449f81aa1aaaa0e91194e21eec2b7fde24a0f1e90e29882d8f24eaa9e93e49e11e48e1dd5e150fe3e4d996e00e15cdfce1251fbe11e49e17e4de14e4d3e10cfe0cfe8b01e0cfe3e4ce135bf2e0cfe04ee1250fde17e45e11e45e13e4fdf5fedbefa5e1be75c0f2e4a77660e15e1a1e124ff1477597f77588f7743e71e1587f2e712e1a56df172e1d1d1dd5a7f5c1fdd15b8f5b6f1d17fed17fe117fe49cf13e3f17fe2b3f17fe6e28fe24ef5e28fe13fed5a7fddbdb59cf159bf1592f584f57ff2e117fe359f57df577f571f17fe568f2e28fe112e7dbdb11d0edbddd653af7d6dbdb5bbf65b9fdbdb4a4a65b5f11e1adbdb17fe6524fdbdb4a4a649bf2e600ee28fef2fe5e28fe2edb53af72edb5a7f659ef2edb4459af77583f71e166358f6576f66567f0e28fe1600d0e76e01edb5a1f66440e758df27e056cfc7fe00e35e71eeb5a5f6e0d91fe00e1000edb6eeb3e71e6b53af2e7d773e627e6770e6ac0e65b3f661,0xd11d110e644d15d8f212e04e81e03e622442211aefed12e29fe00aefed044d0d2445d7f5d8f211d0d02e1fffefffed0d0fffe01e16e45edf0e4d4e45e0f0e45def0e400fe00fe7720e4526f2e44abf42e1a3eaf82bbf8ce425ef6e45f9f6e4125e5f2d2125e4ecec527f2d8ecec8e45f9f2e25def7e2994422445e83e425df42237e20e42e81e45f9f44d3e4d212549f2120e45ecf0e4d9e45ddf0e400fe00fe772d8ececdafe2ecec4e44aaf42e1a3e9f99804ee425cf5e422e4d220e45dff225ddfae2443e9447e87e95dcf04ee15dcf5e15d6f5d2fecec2dcf2ecec0e14a9f3e13e8fec2bafec00ee125bf03ee40e1be4d2d2d2d2d2e15dbf110e45e7f5e2f8e15eccdd22dd2e15dbf2e15b6f1e11e85d5f8322dbf2380e14a8f2e1445f113e7f82b9f804ee125af7e1d225e5f22549f22d220e4d22d220e4d21e14e21e42e25e6f24e11eccd2922d2d4220e422115b5f1de89e1259f6e1dd7e14a4a224a4a5daf4e153df111e1a0e14a7f2e1444f113e6f1a2b8f1ace1258f5e132d2d2322e14ecc548f6e13244af7d2375e11e25daf1e2d21e1548f20ecc3e12211995d1f221a122443f3e1257f11e24e1cc2e21e12449f2aa1e15e20e153ef22540f3e2548f25e13e9117e87e9ce2990e422443e81e4256f42247e242e8d422e42be4d221e4d61e4ce20e40e22e9449e87e94d2d22d22d22d22540f220e61e41e04e86e,0x41e1540f4e14e86e0ae1264f4e12e82e1540f4e1621f2e100385f0618f0060af2e13e2440e21e02e462ef1e28e0611f400e31e21e4632f49e0d4000ee402e45ddfae21e60e45e61e466448e24e6610f422e41e12e41e01e66e06e1263f9e45e150fede45e100384f0617f00609f2e15d0f1d14e4dae42e04e46e0ae4262f6e462af44d410597f0d0100e430380f0d030fafad6e44e21e01e462af1e28e0606f400e41e2d3e243e0d405e462afde4d212627f2120e4dce4d4e400fe00fe772d632529f2366d4e41e1a2e604ee4261f5e402e45ddf2e2d7e22e6445e61e4662e4d2244e24e6605f422e44e22e03e20e1595f6e0604f100e13e2586f1e213e0d109e132d0d2309e1dd6e1595f14a4a220ae1591f1e11e1a1e1d03044cf0300d0e12e004ee1260f5e13e21e1540f2e2d1e2d2e2be01e10e03e21e1595f0015e0603f102e14e22e03e6dbfe24e00e8b377f0e0602fcafe00e21fe0040e2d0e2367f2210e0d0e04aef1e0daefe00e1000e8b6d5d0a0ad60d80d55d551e6d505d9f82e035d0529f5301e8baa51e3ad044cf01e3aae8b4adf3e5370f2e8b377f8b8bae47fe25ffde47fe660e08806e85e00e82e01e47fe2e65d9f84e01e8b377f000e8b601f47fe047fe47fe3a001e4d41dd1e144dd4429fe5d7f115b7f53ff14fffe528f44fffe4acf11fffe44bf13ebffffe2bcffffe9efa1e29fe3efa4d1d44d22d22,0xb2e2d2445ecf22e4dd7e6b42e6bdd5b3f22ddd1e42200fe00fe5b9f1e6b832233651f8332edf232e80e6b451f1a1a3ecf32c1f304ee75fe270f1e75fe1e322d22122549f2213e2d21e4be21e422449226249e85e426ff41e2d22545f2e22e4222e04e86e0ae62fe26ef8e62fe3e25b3f0d001e30e033d0e62fe404e3d32e50e30a0a88551a1a58e34e9f2e3450f2e32bffce326dfce33e09fe154ecf5d51515454f5d5156e32ecf6e33e83e1a1e62e32ecf20e09fe3e877660e3667e309fe4e80e1a4e64e32c0f05ee237e62ecf24e39e95e17e45e11e45e138cf4dffdbbae126cfde17e45e15e4de11ebbaa5bbbb5e4de138cf0ebb2bdf0ebbde126bf07ee13e40e12e60e12e66e126afbe45e16638af261df6660ff3e48e1d9e1d113e463af2e4643f3e45ddf4e416541f15e41644ff2e6ae4269fae45ddf4e462bf0e410e21e166389f261cf6660ef2e46e15dcf7e16e06e1268f9e40e1ce45dcf9e130388f061bf030614f160df00ee40e1d11e463df5e1dd22d00e15dbf1e15b8f1e11e84e144ef3e0ae1267f5e1d2d0d2d015dbf4e1626f1622f3e130387f061af030613f160cfce163af23e1d3e40e20e41e1d2d22d204220e422667e85e1266f1d22597f22627f22d220e4637f2262ff2231e21e1625f22112e8612f126e1d412e42e00e46e06e1265f9e45e1dbe45e100f8fe0619f0060bf2e1ccccd1e1d4e12e422,0x40e2d2e225fe0030e0d0e0dc7fe00e4000eeb8e05fed0e05fe12d0d2101eebd05fe4eeb5aefebeb0e05fe653f24a4a220ebeb05fe05fe2eeb5a5f1eeb0e1a4a4a220d0baba456f036e004ee48fe274f5e48fe1eeb545f6e2d2e2ae00e48fe0e0653f3e21eeb5aef00eb5e066df48fe048fe48feba1e03e67e22e33aff0e066cf302e3397f7e231e0d30ce3d32e50e30a0a882e05e315d04f0f51010d0456f01000ee34eef33d2e33adf2e33affce3273fde300336e85e02e84e01e33e82e03e33aff000e366bf302e34eabdab4456fed40eab44639f5e1f456fe5baf544f56fe0e34434edf456fe3455f33edf32c2f39efa1e44fe3efa4eabd3e20eab652f20e4222e04e86e00eab442200fe00fe7700eab1e3c7fed3ab652f244d0d24456fe56fed0d056fe02e3d0d03e36e465ef2e4655f6e45dff400fe00fe7724e400fe00fe772e6ae4272f00ee45fdf412656f2d2125e4364ecf2d6325e421e45fdfae2ae61e466448e26e64e45e0f3e25fdf20e4ae23e40e20e99e87e95edb65dfdb6b4e4a654f0edb4a4a2260e6b542f766d0edb4a4a221e1a1e63e9a2271e6b6271fdd9a69a9a0b0f60edbd4edb11d2656f2ddd2126b554f0e6b3edb32454f6d236fa21612fa6654f3e20e6b554f2e265cf22ce6220e61e6b5b3f221e6b40e2d1e26e624460e6b543f22545f9e2554f24e6b23fe1e90e20e97e87e96b6beb5b3f22e6,0xe34fff331e2ffe2e32f8fce3284fae35e2ffe15506f5d5155e3d82fcf5d83f6f53479f6e36e81e32e1a0a0ad88d38826fe26fe2ffe0e3479f23e5b52af4e8459f0e1a2f7f5e3283f6e34e2ffe3e83e30e1a2fbf83f5f223e3087f087fce24e34e2d22dd22d3224a4a288479f28e33faf3e3d26e3282f3d2e1dddd163df1e1d33fed33fe0e14f5f113f4f33fe2f6f33fe6e127ef5e113fe5e169bf5e1694fbe1d419e49e15e4de17e46e03f1f030d030ae127df3e1fad07ee1ce463cfce15e463cf8e17e44f4f3e1dd322f4f23d3f3f99d04ee127cfde1d417e45e15e4de13f1f2d1a2f4f2d1a3e49e13f2f2e31fede127bf02ee1d6e4de1dd597f2549f2dd2e463af5e1d832fafe2384e44f3f3e13eff82f3f804ee1f3fe5e10e22e42eebddd0545f2d0422005bbf1eeb5e80eeb458f3e0ae60fe278f5e60fe3eeb6b545f2ebeb44637f0686f2442eeb67cfeb67af0eeb2e33b2f0678f033674f7a672f3e60fe47a09e21e40e00fe220e03e81e4277f422122597f2267df2216e210fe10fe2e8673f422e4005e60e4636f49e0670f402e462ef5e243e0d4005ee4636f2e4d44d21267df2122d00ee4632f0e400fe00fe7721e4d7ecec4f0f2ecec0e44eff400fe00fe7723eef82c3f804ee4276f5e4ce20e421e40e03e81e4275f4221e4636f2243e242e866ff422e4003e65b3f3e20eeb5aef6e066ef0b5f00e46fe005a1f22,0x1de89e128cf4e15e4d6e42e13e42e15e4637f45ecf0e46c6f226b3f1643f2e15c0f1e14433503f442e80e1502f2e145df113fcf32fdf304ee128bf5e11e23fe7eac23fe23fe68af1e23fe0efe0efe642f641f5eaf90efeacac5bef2eac23fe3b0e23fe0efe0efe3b501f3b1eac3fbf993bae12fe28af5e12fe0e23fe5eac11d0efe5eff9dddd0efe0efe0eac5e23fe6b553f933d3b2fcf9dddd3b3b5e12feacacd0efed0efe23feead2e23fe1eac0efeac6bef26bdf553f296b0fac68bf2689f65bf265af23fe225bff75bdfacac6a9f3b6a5f3b23fe3b52cf23feac45bf5e12fe289f12fe10fe10fe6b0f0e23fe6eac11d2d2d10eac1e23fe0e233d2fbfddd37a117a6e21edb4e2d2d25adf204a220667e85e1cfe288f1cfe6b226b2210e2d0e205fe2210fe230e8d0e8d7a20e122eb2ebebde2db220e05fe5e223fe553f2926b2f26b1f4a224a4a2be89e0ffe287f0ffe1e25fe7e10fe2e25fe658f606fe06fe640f05e9f5e8f02e10fe1e25fe3e10fe1e06fe63ef0dd06fe06fe5e10feeb5adf1e606fe06fe0500f6e03f6f030d030aebc286f3ebcfad9ebc00d06fed06fe25fe7bd2e25fe1e10fe06fe10fe6b0f5adf20d2d25fe688f20659f2657f0225bcf7610fe10fe23fe23fed0e25fe6e10fe122114e25fe226a8f06a4f025fe052bf010fe45af3f5f3d35ebc285fbcbcdd0ebc17a1e37e2ffe0e30a0a8851e2ffe8,0x2facac408f3b301f3bae12fe296f5e12febc6eff6eef11dea5f8fdddddeaea3eac13fe13fed0eac6b6f8f6f7f5b5bd3b305fddddd3b3b5e12fe1e20edb6a0f2eebddd6f6f26ebf0722005a7f1eeb5e80eeb461f3e0ae1cfe295f5e1cfe6b6f6f211d2646f0ddd21067cfebd0bc6ebf05b5bd0401f0ddd030d7ad6e1cfe6f6feb2d2125f6f212e265dfd6b6b0e05fe69ff2e6b6f8fac6f7fddd26f2f6f1f6f0f72200fe00fe5c1f1e6bd80afe0afe303f23880afe220afe2e80e6b460f1a1a407f8300f804ee0ffe294f5e0ffed7bd7b0e25fe69ef2e10fe6eff6eef6ebf0ddd7b648f05f1f5f0f005c6f10fe5c5f2e10feacdd7b7b644f0dd1e7b0e25fe4e10feebd06e6f06dcf07b0508f00e10fe45ff3e03fef030d030aebc293f3ebcdd9ebc1e80e369df2e2ffed88d588555c4f1e2ffe0e5b6dbf3e5b507f3e5b45ef2ffe3e5b2fff5b5bae8cfe292f3e8cfe4e5b1550ef5d5152e34e2ffed8305f5d83fef55b6dbf57a81e37a50e3d21250cf212e24e369cf2e2bfedd401f2303f2ddd22d522555c3f1e2bfe6dbf5b5bdde5b406f2e5b5e6afeddce6afe291f1e6afe1e32e4be17e45ebf3e11e45e13fdf82fef8ae128ef03ee1691f9e4d75eff2d763ef238506f2d832ae1691f23e16d3f3e40e20e41e16c8f226b5f422442717e85e128dfbe11e22e41e7272e85e13e2691f2ce43e21e9cfed22d6c7f226b4f4224277,0x5e19e49e15e4de17e46e040ef030d030ae129ff29ef5e1fad07ee1ce464dfce15e464df8e17e4510f3e1ddecec309f9ecec410f99ec04ee129df29cf01ee17e45e11e45e1ddddae129bfde17e45e15e4de140ef5d8309f5d85e4de140ff0e3308f0e3de129af06ee171df12e46a2f5e1717f226f4f0e15f4f0e15caf1e11e84e1466f1140af8307f8ae1298f9e171df4e113fe13fed0e1d75f8f2d7644f23850ef2d8328e171df11d1e17e45e9cfedd646f25f6f2dd716f226f3f164bf2e15c9f1e1d83250cf232e80e150af2e1465f11409f8306f804ee1297f5e1deadea0e23fe6a1f2eac708f707f706f6f8f6f7f6eff6eefea64af649f5f3f5f2feaea5c8fac5c7f2eac6e7f3b3b6ddf3b3bea3b509f3b0eac46]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 292 = stop_d_8.length := by decide +kernel
def stop_d_9 := dS 195 [0x60d42031574203155977a420316420316642031567784203157420310a578a4203157420315a97c84203157d842031574203168574262d031573842031574203b81574203156b7e1d42031574203108574203881572842031574201831577203156]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 292) (nx := stop_x_8) (dH stop_P 359 1261 [0x5a1edc1b6f8cabfe8cae30fe9bfe5e30fedbdbdddddbdbd5ad5adddddd5a5adc202f1edc8c8c1a4fddd8c8cd30fed6e30fe05fe5ad0e05fedddd05fe05fe5a5adddd5a5a7edc202fdcdc05fedd05fe5add3e5ad1edc05fefbadfefb5afbd5fe5addfbfbacfedfbfb1edc1b5ffb182ffb04ee57fed1fe5e57fe2e2c44d7fe6e2c2bfe2bfeb6fe3e2cd2c442bfed42c2c1b0f2c195f3e2c44dd42bfedd2bfe01ee2c1b4f09ee3e4fe5e31e49e5a6e4d3e5a3e3c5a5a8e3cce4aafeae4be5ad0e5ad0e5a3c7ec6fe2c2cdddd0e2cd5adc5fe1e2cd2c5add2cdd5a5a1d2fd5a5ad5a5ad5ac5fec5fedd2cdd1a9fd190fdddd5addd5a5add5ac5fe0e3c3ec5fe6e3c1c4f3c3c1b3f2e3c06ee67febdfe1e67fe1e3c2c5ad0e2cdddd2c2c5a5adddd5a5a1edcdd4edc1e2cdd2c5add5add1a4fdacfeddd1edc4e3cd3c2e5a3e3c1b2f2e3c04ee71fed0fe1e71fe1e3c2cdd2cd2c9bdd2cd9bd9b2cdd2cdddd9bdd9b0e3cd2e3cd2e3cd2e3c181f0e3cae40fee3fe7e40fe13fe13fed2cdddddd2c2c004fddddd004fd9b9bdddd9b9b1e3c181f3cd40fed6e40fe2cdd2cd2c1cdd1cd1cd1c2c2cdddd2c2c004fddddd004fd1c1cdddd1c1c2cdd2cdddd1cdd1cce3c181f3c3cd3e3c04ee70fe16cf1e70fe1e3cabddabdab4bdd4bd4bd4babddabdddd4bdd4bab1bd1bd1bd1b4b1bd1bd1bd1babfadfadfadfa4bfadfa0e78fe1bfadfa,0x17bfae46e5ad0e5ad0e5a3c0e5ad9e40e5ad08ee5a4426bf258f45a5a21af5a208f1e5a24bf5e5a452fe1fdf45a5a52fe52fe1d2f3e5ad6fe3e5a1bdf52fe198f52fe04ee117af5e14e13fed13fe44ebd40e13fe257f13fe0e424af231f4eb224f206feb0e2c442cc0fe4eb2c1cef2ce9fe2cbefe2cae44fe179f5e44fe5cfe257f13fe44247fddd44ebeb220fdddebeb2e2c1b0fddd2c2cd44fed6e44fe257f13fe13fedd44239fd3e4dd6b6b20cfd6b6b0e13fed13fe446bd3e4d0e13fe44249f230f46b223f205f6bdd2c2c195fd0e2c09fe0e13fe442c1e6f46b2ceafe2c1bbf2c188f2c04ee5cfee6fe1e5cfe1e39e5a6e4248f6e5a4e41dff3e5a1bafbb187fbbae4177fae4be5a4bfe5a5a3c3c1e5addae4d5ad44d45add5ad5a5ad5a44dd44d5a22ff22ef0e5a222f204f5a48b1fcf448b1def5a5a8b1ccf5a1b9f8b186f8bae29fee5fe5e29fe44dddd444bfe22ff22ef5a5a21afddd2e5a8b8b1a9fddd8b8bd29fed6e29fe44dddd3e422ff29fe22efd45add5add5a5a208fd0e5acc5a5acc44dd3e4dd5a22af5a5a221f203f5a4aa1fbf4ddaaaa190fdaaaac1fe5aaa1ddf1dcf5a5aaa1cbf5a1b8faa185faa04ee4bfe175f5e4bfe1e49e5a8e4d2e5a2e4be5a29fe3e45e5a1b7f0cfe184f0cfe5a5a3c5adde4174f3e4d0e440fe6e4db5ad5a1edcdd4edcdbdddb5add5a0edc202f0edcdb8c1faf8c5a8c1dbf,0x4be5a6e4251f5e5a4e41f1f3e5ad3fe2c19ef2cae4180f6e4ae5ad0e4d0e43c3c1e4dd0aee45a5a26df3e427bf0e49cfe3e4247f4239f5e4250f0e45a5a227f20ff5a442c2cd7fe7e41f0f45a5a2c1d9f5a1c2f2c19df2c04ee417ff5e42e5a24ff237f5a0edc5a5a2ceefe5a1edc1c1f2cd2fe2c6e117ef1e040f1e33e13fedcbe13fed5ad5a0e13fe271f2edcdddd5a24ef236f5a5a226f1edcd5bd5b5a5b1eef5a0edc1d0fdcdc1c0f5be8fe5bae2cfe17df5e2cfe0e5add5a5a26dfd5a5a13fe13fe5a5ad5e13fe3edc442edcdd220fd20cfddd13fe13fe26cf13fe259f13fe13fe44f2fe235f5a5a225f1edcdd2c2cb6fed2c2c13fe13fe5b2c1fef13fe13fe442c1edf5a0edcbffedcdc1bff2c19af2c08ee2cfe17cf1e2cfe1e35e5ad42e5a7e424cf5e5a4e41e9f3e5a1bef31fe199f31feae4]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 22 = stop_d_9.length := by decide +kernel
def stop_d_10 := dS 7 [0x4203156]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 22) (nx := stop_x_9) (dH stop_P 359 46 [0x13fedd13fed13fedcdddcddcddc13fedd13fedddddcdddc13fe3cd3cd3cd3cdc3cd3cd3cd3cae78fed6e]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 736965509995510520
def wit : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 2]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 6]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [14, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [16, 7]⟩, ⟨.or, [17, 15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 16) (p1 := 24) (p2 := 25) (p3 := 29) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127232__k13

theorem PEqualNP.Outside.V_meta_127232__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (736965509995510520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (736965509995510520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127232__k13.upper, PEqualNP.Outside.V_meta_127232__k13.lower⟩
