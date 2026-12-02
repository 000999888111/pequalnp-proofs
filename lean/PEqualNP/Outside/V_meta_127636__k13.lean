import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127636__k13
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
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17361641481138401520
def w3 : Nat := 18446462603027742720
def w4 : Nat := 18374966859414961920
def w5 : Nat := 723401728380766730
def w6 : Nat := 18374686483949813760
def w7 : Nat := 17654379923751630080
def w8 : Nat := 11574427654092267680
def w9 : Nat := 1085086035472220160
def w10 : Nat := 17361376567555522560
def w11 : Nat := 6124988953138320640
def w12 : Nat := 17294086455919964160
def w13 : Nat := 1080880403494997760
def w14 : Nat := 3689292520605548544
def w15 : Nat := 12249977906276641280
def w16 : Nat := 18446687779573189836
def w17 : Nat := 18374910784321932288
def w18 : Nat := 12297641735351828480
def w19 : Nat := 9838263505978427528
def w20 : Nat := 4919131752989213764
def w21 : Nat := 18085043209519168250
def w22 : Nat := 48038393173158570
def w23 : Nat := 14699973487531969536
def w24 : Nat := 17723071912712929280
def w25 : Nat := 17578393774649966592
def w26 : Nat := 1081144286285725440
def w27 : Nat := 18446727516610621680
def w28 : Nat := 868082074056920076
def w29 : Nat := 67818908009165040
def w30 : Nat := 5787213827046133840
def w31 : Nat := 868294004923223244
def w32 : Nat := 5497853135693827148
def w33 : Nat := 17578658688232845552
def w34 : Nat := 18442505391958978800
def w35 : Nat := 768438411859724970
def w36 : Nat := 17654204001891144960
def w37 : Nat := 1080863910820577280
def w38 : Nat := 18422724877122972330
def w39 : Nat := 723578337436019370
def w40 : Nat := 6845575888801652480
def w41 : Nat := 18377781652132396810
def w42 : Nat := 18229723555195321596
def w43 : Nat := 11577242446809702570
def w44 : Nat := 17293822573129236480
def w45 : Nat := 6148820867675914240
def w46 : Nat := 17072280789786094828
def w47 : Nat := 17365598692207165440
def w48 : Nat := 18229670572478745804
def w49 : Nat := 11574438692158220970
def w50 : Nat := 14757432788391882478
def w51 : Nat := 18374779942438196480
def w52 : Nat := 17294102948594384640
def w53 : Nat := 6510615555426900570
def w54 : Nat := 6872211557990727680
def w55 : Nat := 18085032171453214960
def w56 : Nat := 17197820544983690922
def w57 : Nat := 17216961135462248174
def w58 : Nat := 18084767257870336000
def w59 : Nat := 18377512271783528970
def w60 : Nat := 18422818335611355050
def w61 : Nat := 1152640029898506240
def w62 : Nat := 9838338564826909900
def w63 : Nat := 13889313184910721216
def w64 : Nat := 14757170082422194176
def w65 : Nat := 17940362863843014904
def w66 : Nat := 187647121205930
def w67 : Nat := 723390690314813440
def w68 : Nat := 280375465148160
def w69 : Nat := 17721934948970067440
def w70 : Nat := 1085099281151364108
def w71 : Nat := 17654110543402762240
def w72 : Nat := 225176545447116
def w73 : Nat := 578937728797297868
def w74 : Nat := 768614333720210090
def w75 : Nat := 1083689698654292490
def w76 : Nat := 17651002172490708212
def w77 : Nat := 720586935663331840
def w78 : Nat := 8608424273594762308
def w79 : Nat := 11719107999768421026
def w80 : Nat := 17339035178468679840
def w81 : Nat := 18374950366740541440
def w82 : Nat := 12249790989299875840
def w83 : Nat := 264913582878960
def w84 : Nat := 17723336826295808240
def w85 : Nat := 9838301035402668714
def w86 : Nat := 3674993371882992384
def w87 : Nat := 5787390436101386480
def w88 : Nat := 17361652519204354810
def w89 : Nat := 17654390918867910400
def w90 : Nat := 18014673391583296000
def w91 : Nat := 18446473641093696010
def w92 : Nat := 2459565876494606882
def w93 : Nat := 12153149036796881064
def w94 : Nat := 12297818344407081120
def w95 : Nat := 18084778295936289290
def w96 : Nat := 3472328296227680304
def w97 : Nat := 8574984534393648896
def w98 : Nat := 8608349214746279936
def w99 : Nat := 6125175870115086080
def w100 : Nat := 12658122850304700330
def w101 : Nat := 18062524867779689130
def w102 : Nat := 18158790778715962368
def w103 : Nat := 18419899089289257120
def w104 : Nat := 18446475848706886668
def w105 : Nat := 12610271374108307200
def w106 : Nat := 12659337080509235200
def w107 : Nat := 12659524727630441130
def w108 : Nat := 17510262536618963712
def w109 : Nat := 18084954904991541930
def w110 : Nat := 11596945995831746800
def w111 : Nat := 13527405908887011328
def w112 : Nat := 47888859591746218
def w113 : Nat := 1085097073538173450
def w114 : Nat := 14916149568230969088
def w115 : Nat := 18302009641510227148
def w116 : Nat := 18374702976624234240
def w117 : Nat := 18446639212082995360
def w118 : Nat := 18446650250148948650
def w119 : Nat := 360293467831665920
def w120 : Nat := 11574515958619894000
def w121 : Nat := 12295003594639319200
def w122 : Nat := 12297791853048793224
def w123 : Nat := 12731870419501494448
def w124 : Nat := 13474975696904305408
def w125 : Nat := 14902075604643794638
def w126 : Nat := 15987159432502824140
def w127 : Nat := 17654326047681856512
def w128 : Nat := 768473596231821994
def w129 : Nat := 1085350949055099120
def w130 : Nat := 12948869965690413216
def w131 : Nat := 14123503939001304064
def w132 : Nat := 14178673876263027908
def w133 : Nat := 17361553176610775200
def w134 : Nat := 17940365071456205562
def w135 : Nat := 18082217421685453040
def w136 : Nat := 18226345803934399728
def w137 : Nat := 18422799643913678506
def w138 : Nat := 11038065953290
def w139 : Nat := 47851476196393130
def w140 : Nat := 57646071807790284
def w141 : Nat := 67555025218437360
def w142 : Nat := 922126094231669964
def w143 : Nat := 1085311212017667276
def w144 : Nat := 2497847057451721386
def w145 : Nat := 3746713415867891712
def w146 : Nat := 6124895494649937920
def w147 : Nat := 11577253441925982890
def w148 : Nat := 12249940522881288192
def w149 : Nat := 12587190073825341102
def w150 : Nat := 14700029562624999168
def w151 : Nat := 14757245141270676548
def w152 : Nat := 17005851681654631424
def w153 : Nat := 17294033679361818624
def w154 : Nat := 17294091953478104320
def w155 : Nat := 17524350579108937728
def w156 : Nat := 17678035916428738560
def w157 : Nat := 18082228416801733360
def w158 : Nat := 18422537230001766400
def w159 : Nat := 70644695842880250
def w160 : Nat := 144680345676153346
def w161 : Nat := 361695345157406720
def w162 : Nat := 634106824245431500
def w163 : Nat := 720856316012199680
def w164 : Nat := 1012762419733073422
def w165 : Nat := 1080877104960113664
def w166 : Nat := 5497844305241064516
def w167 : Nat := 8102099357864587376
def w168 : Nat := 9857478863247690956
def w169 : Nat := 11529390970613309440
def w170 : Nat := 11574251045037015040
def w171 : Nat := 12252616777133591050
def w172 : Nat := 12655291564912844960
def w173 : Nat := 12659513689564487840
def w174 : Nat := 17725886662480691200
def w175 : Nat := 17798319190000555264
def w176 : Nat := 17867750050775891968
def w177 : Nat := 17940239237504338056
def w178 : Nat := 18216212550151634124
def w179 : Nat := 18446726485818470400
def w180 : Nat := 269380348867840
def w181 : Nat := 2825787833715210
def w182 : Nat := 216176080698999552
def w183 : Nat := 578721382704613384
def w184 : Nat := 720762857523816960
def w185 : Nat := 723666641963645690
def w186 : Nat := 723671108729634570
def w187 : Nat := 864704322795998208
def w188 : Nat := 922337200464252108
def w189 : Nat := 1083695196212432650
def w190 : Nat := 1152654100211371212
def w191 : Nat := 4340410370284600380
def w192 : Nat := 5832426432385577200
def w193 : Nat := 12898506148373639936
def w194 : Nat := 14757397466580831950
def w195 : Nat := 16927600444109941482
def w196 : Nat := 17294098181180684970
def w197 : Nat := 17361429550272098352
def w198 : Nat := 17364467268972116730
def w199 : Nat := 17506321826814554866
def w200 : Nat := 17510259238084079616
def w201 : Nat := 17721757996317431040
def w202 : Nat := 18288217367648193740
def w203 : Nat := 18374742559042843392
def w204 : Nat := 16492674420480
def w205 : Nat := 47862471312673450
def w206 : Nat := 57421771435671756
def w207 : Nat := 360381428761908480
def w208 : Nat := 578900199373056682
def w209 : Nat := 624499145610799786
def w210 : Nat := 633891319966337228
def w211 : Nat := 723618074473451214
def w212 : Nat := 1148682818829742320
def w213 : Nat := 3038287259199220266
def w214 : Nat := 5642533481369980494
def w215 : Nat := 5832250510525092080
def w216 : Nat := 6124970261440644096
def w217 : Nat := 6149008514797120170
def w218 : Nat := 6510516212833320960
def w219 : Nat := 6845471435196989440
def w220 : Nat := 6845564893685372160
def w221 : Nat := 6872295447291972684
def w222 : Nat := 6917247554274918400
def w223 : Nat := 11889783394491498240
def w224 : Nat := 11935946390194421760
def w225 : Nat := 12250071364765024000
def w226 : Nat := 12321567108377804800
def w227 : Nat := 13889366167627297008
def w228 : Nat := 14699749187159851008
def w229 : Nat := 14846905667382070794
def w230 : Nat := 17050888365133589664
def w231 : Nat := 17149969068787297792
def w232 : Nat := 17294089754454848256
def w233 : Nat := 17361377598347673840
def w234 : Nat := 17361464872083148880
def w235 : Nat := 17361588498421825728
def w236 : Nat := 17361654726817545468
def w237 : Nat := 17509995355293351936
def w238 : Nat := 17581771474371280896
def w239 : Nat := 17582321230185296896
def w240 : Nat := 17721664537829048320
def w241 : Nat := 17723082950778882570
def w242 : Nat := 17723248521768181920
def w243 : Nat := 17812580955327758336
def w244 : Nat := 17908837185407744136
def w245 : Nat := 17940089119807373312
def w246 : Nat := 18062436906849446570
def w247 : Nat := 18086174632754216960
def w248 : Nat := 18377782339327164330
def w249 : Nat := 18378077429350272012
def w250 : Nat := 18398611856975790080
def w251 : Nat := 18446479095702163200
def w252 : Nat := 45212605339443360
def w253 : Nat := 67607801776582896
def w254 : Nat := 720763587668257450
def w255 : Nat := 792352059624980480
def w256 : Nat := 864971504121609984
def w257 : Nat := 868068828377776128
def w258 : Nat := 1080869408378717440
def w259 : Nat := 1080968364425240320
def w260 : Nat := 1081091509727579904
def w261 : Nat := 1128902303993735850
def w262 : Nat := 3526372316402430192
def w263 : Nat := 3689311212303225088
def w264 : Nat := 4539697694678990592
def w265 : Nat := 4557361348983324672
def w266 : Nat := 6076574518398440532
def w267 : Nat := 6148909172203540560
def w268 : Nat := 6172933887823096490
def w269 : Nat := 6196671613727866880
def w270 : Nat := 6849693559848632320
def w271 : Nat := 6869396808222965760
def w272 : Nat := 6872222596056680970
def w273 : Nat := 9838113388281462784
def w274 : Nat := 9847833801217706154
def w275 : Nat := 10344636989198796936
def w276 : Nat := 11719105792155230368
def w277 : Nat := 11936134037315627690
def w278 : Nat := 12144141700101089416
def w279 : Nat := 12153711995340368042
def w280 : Nat := 12249966911160360960
def w281 : Nat := 12297679264776069666
def w282 : Nat := 12321717518132545740
def w283 : Nat := 12610095452247822080
def w284 : Nat := 12658117352746560170
def w285 : Nat := 12948693356635160576
def w286 : Nat := 14468038982841715916
def w287 : Nat := 15924971278159633664
def w288 : Nat := 16204198715729174752
def w289 : Nat := 17294097451036244480
def w290 : Nat := 17316428875798958160
def w291 : Nat := 17361657973812822000
def w292 : Nat := 17366145149486297344
def w293 : Nat := 17524614461899665408
def w294 : Nat := 17577817561837401072
def w295 : Nat := 17650807902529930308
def w296 : Nat := 17654374426193489920
def w297 : Nat := 17678299799219466240
def w298 : Nat := 17721929451411927280
def w299 : Nat := 17798497310884296448
def w300 : Nat := 17868014964358770928
def w301 : Nat := 18014585430653053440
def w302 : Nat := 18014662396467015680
def w303 : Nat := 18082139425079339520
def w304 : Nat := 18374697479066094080
def w305 : Nat := 18374862405810298880
def w306 : Nat := 18378908608601456640
def w307 : Nat := 18393901841219077188
def w308 : Nat := 18397292786619535440
def w309 : Nat := 18442518586098515184
def w310 : Nat := 18442521884633399280
def w311 : Nat := 18446475797167279104
def w312 : Nat := 18446476673340607692
def w313 : Nat := 18446556061516125440
def w314 : Nat := 67824405567305200
def w315 : Nat := 68949223142651124
def w316 : Nat := 360557350622393600
def w317 : Nat := 360568345738673920
def w318 : Nat := 506373483220369408
def w319 : Nat := 768426686599004160
def w320 : Nat := 1011636502646099466
def w321 : Nat := 1011883480445546154
def w322 : Nat := 1075813776603614958
def w323 : Nat := 1080867209355461376
def w324 : Nat := 1080874905936857600
def w325 : Nat := 1081092385900908492
def w326 : Nat := 1081127793611304960
def w327 : Nat := 1085091533030360320
def w328 : Nat := 1085366410937368320
def w329 : Nat := 1152904943481385200
def w330 : Nat := 3530875984750326016
def w331 : Nat := 4268016110923352586
def w332 : Nat := 5497994422938029260
def w333 : Nat := 5533882482476993740
def w334 : Nat := 5692636791740321536
def w335 : Nat := 5714861512335508548
def w336 : Nat := 6124983455580180480
def w337 : Nat := 6124999948254600960
def w338 : Nat := 6125026336533673728
def w339 : Nat := 6148895926524396612
def w340 : Nat := 6269106340270987008
def w341 : Nat := 6510781126416199920
def w342 : Nat := 6845554998080719872
def w343 : Nat := 6872299862518354000
def w344 : Nat := 8319081243147980880
def w345 : Nat := 8574947150998295808
def w346 : Nat := 8589302374813881600
def w347 : Nat := 9944099712153979392
def w348 : Nat := 9982943851654580874
def w349 : Nat := 10344486871501832192
def w350 : Nat := 11529495424217972480
def w351 : Nat := 11577244645832958634
def w352 : Nat := 11718929183099977728
def w353 : Nat := 11889684438444975360
def w354 : Nat := 12105860519143974912
def w355 : Nat := 12150897202622933152
def w356 : Nat := 12249801984416156160
def w357 : Nat := 12297652773417781770
def w358 : Nat := 12587011257156897804
def w359 : Nat := 12610232891201326080
def w360 : Nat := 12610254881433886720
def w361 : Nat := 12657929705625354240
def w362 : Nat := 12659491613432581260
def w363 : Nat := 13522827173100698538
def w364 : Nat := 13892690936171643084
def w365 : Nat := 14178532589018825796
def w366 : Nat := 14468034567615334600
def w367 : Nat := 14468089757945101050
def w368 : Nat := 14738254668489084040
def w369 : Nat := 14738292197913325226
def w370 : Nat := 14757386428514878660
def w371 : Nat := 14844090874664635904
def w372 : Nat := 14973571339666640844
def w373 : Nat := 15046755950319947984
def w374 : Nat := 16493559407081481444
def w375 : Nat := 16927554084232937664
def w376 : Nat := 17063273453090303180
def w377 : Nat := 17197782431443897344
def w378 : Nat := 17293910534059479040
def w379 : Nat := 17294099650059500544
def w380 : Nat := 17294100526232829132
def w381 : Nat := 17339046216534633130
def w382 : Nat := 17339123139398922400
def w383 : Nat := 17341860966302395050
def w384 : Nat := 17582036387954159856
def w385 : Nat := 17601461820663854148
def w386 : Nat := 17650732843681447936
def w387 : Nat := 17654116040960902400
def w388 : Nat := 17723288258805613764
def w389 : Nat := 17870556004450629632
def w390 : Nat := 17940314296352820428
def w391 : Nat := 18014398513676288000
def w392 : Nat := 18014409508792568320
def w393 : Nat := 18014618416001894400
def w394 : Nat := 18017224301510003210
def w395 : Nat := 18062249259728240640
def w396 : Nat := 18062507275593640618
def w397 : Nat := 18062513142518968320
def w398 : Nat := 18081963503218854400
def w399 : Nat := 18084988019189401800
def w400 : Nat := 18085041001905977592
def w401 : Nat := 18157371240484696304
def w402 : Nat := 18226067696211984384
def w403 : Nat := 18226291996584102912
def w404 : Nat := 18377727776062623242
def w405 : Nat := 18378344610675883788
def w406 : Nat := 18413117198488340616
def w407 : Nat := 18422812838053214890
def w408 : Nat := 18428941610357145792
def w409 : Nat := 18442510889517118960
def w410 : Nat := 18446471433480505352
def w411 : Nat := 104453604663040
def w412 : Nat := 186916976765440
def w413 : Nat := 227384158637774
def w414 : Nat := 262705969688302
def w415 : Nat := 270411141019120
def w416 : Nat := 275951648832250
def w417 : Nat := 48027398056878250
def w418 : Nat := 67730947078922480
def w419 : Nat := 68399450148765936
def w420 : Nat := 68663332939493616
def w421 : Nat := 70079538276137208
def w422 : Nat := 70369817935872250
def w423 : Nat := 146932179850101258
def w424 : Nat := 191968863329059498
def w425 : Nat := 220394906815758336
def w426 : Nat := 360304462947946240
def w427 : Nat := 361783649685033040
def w428 : Nat := 504410854964332288
def w429 : Nat := 504534000266671872
def w430 : Nat := 506377898446750724
def w431 : Nat := 506448542068851780
def w432 : Nat := 578723590317804042
def w433 : Nat := 578928898344535236
def w434 : Nat := 614750729487779976
def w435 : Nat := 614966525824650444
def w436 : Nat := 720575940547051520
def w437 : Nat := 720592433221472000
def w438 : Nat := 720802439942426112
def w439 : Nat := 720850818454059520
def w440 : Nat := 720851849246210800
def w441 : Nat := 720851892195883770
def w442 : Nat := 723390733264486410
def w443 : Nat := 723392897928004098
def w444 : Nat := 723399520767576072
def w445 : Nat := 723406143607148046
def w446 : Nat := 723407225938906890
def w447 : Nat := 723437050191817258
def w448 : Nat := 723543015624968842
def w449 : Nat := 723567299370066080
def w450 : Nat := 723577650241251850
def w451 : Nat := 723655603897692400
def w452 : Nat := 724798065198694400
def w453 : Nat := 768427416743444650
def w454 : Nat := 792361731891333324
def w455 : Nat := 792645629229665024
def w456 : Nat := 792839143276198656
def w457 : Nat := 795460421947099914
def w458 : Nat := 795729759346294784
def w459 : Nat := 795740797412248074
def w460 : Nat := 864707621330882304
def w461 : Nat := 864915429028580352
def w462 : Nat := 868152717679021132
def w463 : Nat := 868331534347464430
def w464 : Nat := 886167116192697420
def w465 : Nat := 913859836963106478
def w466 : Nat := 1008821709928664576
def w467 : Nat := 1080933180053143296
def w468 : Nat := 1081051557941783210
def w469 : Nat := 1081056325355482880
def w470 : Nat := 1081057055499923370
def w471 : Nat := 1081128824403456240
def w472 : Nat := 1083678660588339200
def w473 : Nat := 1083694096700804618
def w474 : Nat := 1083866307709545130
def w475 : Nat := 1107604033614315520
def w476 : Nat := 1126076516160020640
def w477 : Nat := 1152645527456646400
def w478 : Nat := 1152651755159227050
def w479 : Nat := 1369115177760330496
def w480 : Nat := 2233819500556328704
def w481 : Nat := 2353729670319055018
def w482 : Nat := 2449995581255328256
def w483 : Nat := 2459791053040053998
def w484 : Nat := 2497808943911927808
def w485 : Nat := 2497809674056368298
def w486 : Nat := 2497996591033133738
def w487 : Nat := 2930199218849720490
def w488 : Nat := 3026465129785993728
def w489 : Nat := 3029279922503428618
def w490 : Nat := 3038240899322216448
def w491 : Nat := 3038251937388169738
def w492 : Nat := 3074316605982386858
def w493 : Nat := 3386758597617659648
def w494 : Nat := 3472540227093983472
def w495 : Nat := 3526583422635012336
def w496 : Nat := 3617008641903833650
def w497 : Nat := 3674937296789962752
def w498 : Nat := 3674955988487639296
def w499 : Nat := 3689346396675322112
def w500 : Nat := 3743600629729456368
def w501 : Nat := 4323174168305532928
def w502 : Nat := 4539628425446424576
def w503 : Nat := 4539644918120845056
def w504 : Nat := 4554000141936430848
def w505 : Nat := 4900196771185098496
def w506 : Nat := 4919281870686178508
def w507 : Nat := 4968865618862601460
def w508 : Nat := 4972049856076989696
def w509 : Nat := 5208488029115139140
def w510 : Nat := 5476460711041321984
def w511 : Nat := 5495601301519879236
def w512 : Nat := 5497855343307017806
def w513 : Nat := 5498031952362270446
def w514 : Nat := 5692624697112413184
def w515 : Nat := 5711765287590970436
def w516 : Nat := 5711777382218878788
def w517 : Nat := 5714786453487026176
def w518 : Nat := 5764695485306654720
def w519 : Nat := 5764887899841560320
def w520 : Nat := 5787125522518507520
def w521 : Nat := 5787401474167339770
def w522 : Nat := 5787406241581039440
def w523 : Nat := 5859552896077615184
def w524 : Nat := 5980871566005654272
def w525 : Nat := 6052930259571987456
def w526 : Nat := 6124900992208078080
def w527 : Nat := 6125164874998805760
def w528 : Nat := 6125165905790957040
def w529 : Nat := 6147501797319659600
def w530 : Nat := 6172845926892853930
def w531 : Nat := 6192714402659102960
def w532 : Nat := 6194121777542983920
def w533 : Nat := 6196747256691901644
def w534 : Nat := 6196859260849072810
def w535 : Nat := 6196936527310745840
def w536 : Nat := 6485282420969986560
def w537 : Nat := 6510604517360947280
def w538 : Nat := 6773145611844652044
def w539 : Nat := 6845487927871409920
def w540 : Nat := 6845559396127232000
def w541 : Nat := 6845751810662137600
def w542 : Nat := 6849787018337015040
def w543 : Nat := 6868077737866711120
def w544 : Nat := 6869413300897386240
def w545 : Nat := 6869480663164472388
def w546 : Nat := 6869485112750592080
def w547 : Nat := 7378697629483820646
def w548 : Nat := 8102046375148011584
def w549 : Nat := 8102064036053536848
def w550 : Nat := 8102240645108789488
def w551 : Nat := 8138128704647753968
def w552 : Nat := 8286711277221335040
def w553 : Nat := 8430867147260982528
def w554 : Nat := 8444378152304670000
def w555 : Nat := 8574853692509913088
def w556 : Nat := 8574928459300619264
def w557 : Nat := 8606502516247523440
def w558 : Nat := 8646629811587842048
def w559 : Nat := 9259588483150817962
def w560 : Nat := 9404222468949967490
def w561 : Nat := 9799982325021313024
def w562 : Nat := 9800019708416666112
def w563 : Nat := 9800020438561106602
def w564 : Nat := 9800113166905048832
def w565 : Nat := 9847871184613059242
def w566 : Nat := 9857404096456984780
def w567 : Nat := 9869841960971843832
def w568 : Nat := 9869912329716037880
def w569 : Nat := 9946914504871414282
def w570 : Nat := 9982380893111093896
def w571 : Nat := 10304385483404249088
def w572 : Nat := 10304393179985645312
def w573 : Nat := 10342666664361363592
def w574 : Nat := 10342674360942759816
def w575 : Nat := 11529401965729589760
def w576 : Nat := 11529402695874030250
def w577 : Nat := 11529484429101692160
def w578 : Nat := 11574339349564641360
def w579 : Nat := 11574429861705458338
def w580 : Nat := 11574436484545030312
def w581 : Nat := 11574438649208548000
def w582 : Nat := 11574444146766688160
def w583 : Nat := 11574511543393512684
def w584 : Nat := 11574532107696930720
def w585 : Nat := 11577065794804776960
def w586 : Nat := 11577066524949217450
def w587 : Nat := 11577258939484123050
def w588 : Nat := 11597033956761989360
def w589 : Nat := 11600991167830753280
def w590 : Nat := 11673508357745975808
def w591 : Nat := 11683078652985254434
def w592 : Nat := 11718545041224934048
def w593 : Nat := 11719116830221183658
def w594 : Nat := 11721359833942368938
def w595 : Nat := 11790603734791267232
def w596 : Nat := 11936122999249674400
def w597 : Nat := 11937535914641368490
def w598 : Nat := 12153224095645363436
def w599 : Nat := 12176793295623334140
def w600 : Nat := 12249828372695228928
def w601 : Nat := 12252757514621979146
def w602 : Nat := 12295012390732343456
def w603 : Nat := 12295091899166945520
def w604 : Nat := 12297642465496268970
def w605 : Nat := 12297652730468108800
def w606 : Nat := 12297817657212313600
def w607 : Nat := 12297818387356754090
def w608 : Nat := 12297904441321516782
def w609 : Nat := 12297917687000660730
def w610 : Nat := 12297922840961417130
def w611 : Nat := 12316969972951591662
def w612 : Nat := 12317609897309040880
def w613 : Nat := 12320424647076802800
def w614 : Nat := 12321744061030441200
def w615 : Nat := 12321832021960683760
def w616 : Nat := 12369888076039367594
def w617 : Nat := 12394095293409307648
def w618 : Nat := 12439131976888265888
def w619 : Nat := 12441946769605700778
def w620 : Nat := 12442509728149187756
def w621 : Nat := 12538034559658232832
def w622 : Nat := 12541412310919154700
def w623 : Nat := 12586998011477753856
def w624 : Nat := 12587185658598959786
def w625 : Nat := 12610078959573401600
def w626 : Nat := 12610084457131541760
def w627 : Nat := 12610265876550167040
def w628 : Nat := 12610359335038549760
def w629 : Nat := 12614301084225044480
def w630 : Nat := 12657946198299774720
def w631 : Nat := 12681855078651330560
def w632 : Nat := 12754388761240973568
def w633 : Nat := 12898485257652707328
def w634 : Nat := 12943542831852598176
def w635 : Nat := 13455272147882261178
def w636 : Nat := 13474770088229863424
def w637 : Nat := 13524503954103251120
def w638 : Nat := 13527593556008217258
def w639 : Nat := 13835338433968537344
def w640 : Nat := 13889326430589865164
def w641 : Nat := 13902824189954408688
def w642 : Nat := 14051445245434970880
def w643 : Nat := 14108867016870642636
def w644 : Nat := 14123363201512915968
def w645 : Nat := 14123512735094328320
def w646 : Nat := 14123557815071077632
def w647 : Nat := 14142503791991473220
def w648 : Nat := 14142644529479861316
def w649 : Nat := 14323354221939181254
def w650 : Nat := 14555856100399303168
def w651 : Nat := 14612714913291487946
def w652 : Nat := 14703210501304503308
def w653 : Nat := 14703388630778179086
def w654 : Nat := 14718964544429114436
def w655 : Nat := 14738217431122619050
def w656 : Nat := 14757245725386228940
def w657 : Nat := 14757385586701288448
def w658 : Nat := 14757432642362994380
def w659 : Nat := 14901848220485156864
def w660 : Nat := 14911082941339586286
def w661 : Nat := 14920144093975609344
def w662 : Nat := 14920368394347727872
def w663 : Nat := 15055763287015739632
def w664 : Nat := 15914838024376868060
def w665 : Nat := 16208139425533583598
def w666 : Nat := 16429382133123965952
def w667 : Nat := 16448522723602523204
def w668 : Nat := 16474418816602924192
def w669 : Nat := 16861688115033587712
def w670 : Nat := 16927342153366634496
def w671 : Nat := 17072282997399285486
def w672 : Nat := 17072843748329581806
def w673 : Nat := 17076784458133990652
def w674 : Nat := 17144584537006525644
def w675 : Nat := 17197558131071778816
def w676 : Nat := 17207390840222969548
def w677 : Nat := 17216698429492559872
def w678 : Nat := 17293833611195189770
def w679 : Nat := 17294010220250442410
def w680 : Nat := 17296648360962951690
def w681 : Nat := 17316604797659443280
def w682 : Nat := 17339105547212873888
def w683 : Nat := 17361464528485765120
def w684 : Nat := 17361465559277916400
def w685 : Nat := 17361646978696541680
def w686 : Nat := 17361652476254681840
def w687 : Nat := 17362783942439403520
def w688 : Nat := 17364378964444490410
def w689 : Nat := 17365019232399323388
def w690 : Nat := 17365615184881585920
def w691 : Nat := 17365775344212091050
def w692 : Nat := 17365810674613076172
def w693 : Nat := 17438203843052630528
def w694 : Nat := 17447774138291909154
def w695 : Nat := 17505758868271067888
def w696 : Nat := 17533059054800334928
def w697 : Nat := 17555858871516590240
def w698 : Nat := 17582127716138763264
def w699 : Nat := 17601268306617320516
def w700 : Nat := 17653904127274468420
def w701 : Nat := 17654164419472535808
def w702 : Nat := 17654214997007425280
def w703 : Nat := 17654239186263241984
def w704 : Nat := 17654286465263247360
def w705 : Nat := 17654344739379533056
def w706 : Nat := 17654378824240002048
def w707 : Nat := 17654382122774886144
def w708 : Nat := 17654388719844654336
def w709 : Nat := 17654390961817583370
def w710 : Nat := 17654391649012350890
def w711 : Nat := 17678211838289223680
def w712 : Nat := 17678251712765609028
def w713 : Nat := 17699323148742205600
def w714 : Nat := 17721670035387188480
def w715 : Nat := 17721945944086347760
def w716 : Nat := 17723259559834135210
def w717 : Nat := 17723341241522189556
def w718 : Nat := 17723347864361761530
def w719 : Nat := 17725892160038831360
def w720 : Nat := 17726151576063570160
def w721 : Nat := 17798489614302900224
def w722 : Nat := 17798495111861040384
def w723 : Nat := 17812796459606852608
def w724 : Nat := 17831721253748539392
def w725 : Nat := 17870432859148290048
def w726 : Nat := 17870558203473885696
def w727 : Nat := 17908714040105404552
def w728 : Nat := 17908784408849598600
def w729 : Nat := 17908839530459888298
def w730 : Nat := 17938111029669066992
def w731 : Nat := 17940097950260135944
def w732 : Nat := 17940354033390252272
def w733 : Nat := 17940925822386501882
def w734 : Nat := 17942209562341771400
def w735 : Nat := 18014486474606530560
def w736 : Nat := 18014671192560039936
def w737 : Nat := 18037004816346009680
def w738 : Nat := 18081952508102574080
def w739 : Nat := 18084768331612160250
def w740 : Nat := 18084855562397962320
def w741 : Nat := 18085032214402887930
def w742 : Nat := 18086362279875422890
def w743 : Nat := 18086439546337095920
def w744 : Nat := 18086719990521720832
def w745 : Nat := 18225202294661377260
def w746 : Nat := 18226332609794863344
def w747 : Nat := 18226349102469283824
def w748 : Nat := 18229710309516177648
def w749 : Nat := 18230849472282295552
def w750 : Nat := 18233047430386469896
def w751 : Nat := 18233101306456243464
def w752 : Nat := 18288271243717967308
def w753 : Nat := 18293002442253389004
def w754 : Nat := 18298404497500732912
def w755 : Nat := 18301784464964780032
def w756 : Nat := 18374873400926579200
def w757 : Nat := 18374955864298681600
def w758 : Nat := 18377605730271911690
def w759 : Nat := 18377770614066443520
def w760 : Nat := 18377781609182723840
def w761 : Nat := 18378064183671128064
def w762 : Nat := 18394107449893519172
def w763 : Nat := 18397485201154441040
def w764 : Nat := 18406335307687424112
def w765 : Nat := 18424420349823201456
def w766 : Nat := 18429010879589711808
def w767 : Nat := 18432332555757604044
def w768 : Nat := 18442240478376099840
def w769 : Nat := 18446464810640933378
def w770 : Nat := 18446472275294095564
def w771 : Nat := 18446473598144023040
def w772 : Nat := 18446474328288463530
def w773 : Nat := 18446537661876225092
def w774 : Nat := 18446550907555369040
def w775 : Nat := 18446612720724707464
def w776 : Nat := 18446639255032668330
def w777 : Nat := 18446731983376610560
def w778 : Nat := 18446744069414584320

def s0_T : Nat := 1736164148113840152
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [8,16]
def s0_QM : List Nat := [1,2,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s0_d_2 : List (List Nat) := [[w19,w57,w2],[w0,w1,w199],[w0,w1,w373],[w0,w1,w76],[w0,w123,w1],[w0,w46,w2],[w32,w0,w2],[w0,w366,w2],[w496,w0,w2],[w5,w30,w1],[w1,w195,w2],[w213,w1,w2],[w93,w1,w2],[w266,w1,w2],[w28,w96,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 15 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w19,w0,w1,w2],[w0,w1,w57,w2],[w92,w0,w1,w2],[w20,w0,w1,w2],[w8,w0,w1,w2],[w0,w1,w2,w21],[w5,w0,w1,w2],[w30,w0,w1,w2],[w0,w63,w1,w2],[w0,w1,w2,w42],[w28,w0,w1,w2],[w96,w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 15) (nx := s0_x_2) (decHints s0_P 17 [12734510242861429262,28423090]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 12 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 12) (nx := s0_x_3) (decHints s0_P 12 [204618808509216]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 1880844493789993498
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,8,16]
def s1_QM : List Nat := [1,4,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w0,w123],[w195,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w0,w57,w2],[w20,w0,w2],[w0,w63,w2],[w96,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,w1,w2]]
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
def s2_d_1 : List (List Nat) := [[w1,w288],[w664,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w1,w57,w2],[w92,w1,w2],[w8,w1,w2],[w30,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w1,w2]]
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
def s3_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 7957419012188434030
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32,64]
def s4_QM : List Nat := [1,16,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 5 3 8 4681 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w0,w132],[w79,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w8,w0,w1],[w5,w0,w1],[w0,w63,w1],[w28,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [12816]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 12442509728149187756
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32,128]
def s5_QM : List Nat := [1,2,16,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 550010496986777506
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(14757395258967641292,5,[0,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,5,7,8,9,10],[0,2,3,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,32,128,256,512,1024]
def s6_QM : List Nat := [1,4,8,16,64,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_5 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 1 [3070]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 568025170378360802
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (6148914691236517205,4,[1,3,2],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (14757395258967641292,4,[2,0,3],false) := mkSlice (w := 2) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (71777214294589695,3,[2,0,1],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SliceProp true s7_R s7_T (12297829382473034410,3,[3,1,2],true) := mkSlice (w := 1) s7_B s5_B s5_L (by decide +kernel)
def s7_Z : List SliceD := [(6148914691236517205,4,[1,3,2],false),(14757395258967641292,4,[2,0,3],false),(71777214294589695,3,[2,0,1],false),(1085102592571150095,3,[3,0,1],false),(3689348814741910323,3,[0,3,2],false),(12297829382473034410,3,[3,1,2],true)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_5
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(0,0,2)]),(1,[(3,1,2)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,5,6,7,8,9,10],[0,2,3,4,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,32,64,128,256,512,1024]
def s7_QM : List Nat := [1,4,8,16,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 8 8 511 7 9 512 18049651735527937 9223372036854775807 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,5,4,3,2,8,9,13,14,18,10,11,12,15,16],[17,19,20,21,23,24,30,6,7,22,25,26,27,28,29]]
def s7_d_3 : List (List Nat) := [[w141,w189,w0,w1],[w13,w0,w1,w405]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 2 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w0,w1,w2,w76,w4],[w0,w1,w2,w4,w762],[w0,w366,w2,w4],[w422,w0,w1,w2,w4],[w0,w1,w2,w4,w763],[w0,w1,w12,w2,w60],[w141,w0,w1,w2,w60],[w189,w0,w1,w2,w4],[w566,w0,w2,w4],[w0,w1,w2,w69,w4],[w141,w11,w0,w1,w2],[w1,w195,w2,w4],[w0,w1,w2,w4,w766],[w13,w0,w63,w1,w4],[w0,w1,w2,w4,w405],[w28,w0,w1,w12,w4],[w28,w13,w0,w1,w4],[w0,w1,w2,w136,w4],[w611,w1,w2,w4],[w0,w1,w2,w689,w4],[w1,w2,w101,w4],[w142,w0,w2,w4],[w0,w1,w2,w4,w310]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 2) (nx := s7_x_3) (decHints s7_P 27 [2328979346813661746,17365854389211970]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 23 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w20,w0,w1,w2,w4],[w0,w1,w2,w21,w4],[w30,w0,w1,w2,w4],[w0,w1,w2,w4,w60],[w11,w0,w1,w2,w4],[w0,w63,w1,w2,w4],[w28,w0,w1,w2,w4],[w0,w23,w1,w2,w4],[w206,w0,w1,w2,w4],[w0,w1,w12,w2,w4],[w0,w1,w2,w4,w310],[w141,w0,w1,w2,w4],[w13,w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 23) (nx := s7_x_4) (decHints s7_P 255 [4595354144345601,12839802137735213314,2315443004150780688,2368928941279806225,2470647854457298434,2644494863176958011,2352286517843477083,8876842466955953843,16226506878192128339,13381071985628670768,3594228723759579658,3585730619877630721,3189112453356138772,4700705864570904640,1378136963819824283,1369692713344324627,2451381285775533105,6101123247520289072,84]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
theorem s7_n_5 : 13 = s7_d_5.length := rfl
def s7_d_6 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 13) (nx := s7_x_5) (decHints s7_P 24 [9417056510605811728,8893384070060552593]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 776882790012029640
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,3,[1,3,2],false) := mkSlice (w := 1) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s8_B s3_B s3_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,3,[1,3,2],false),(14757395258967641292,3,[0,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,64,128,512,2048]
def s8_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_3 : List (List Nat) := [[w5,w1,w2,w4],[w206,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 2 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (decHints s8_P 4 [12576]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 786453085251308266
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,32,64,128,512,2048]
def s9_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 1781200831592798392
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,16,32,128,2048,4096]
def s10_QM : List Nat := [1,2,4,64,256,512,1024,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_5 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [3070]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 3082760984134691528
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,4,[3,1,2],false) := mkSlice (w := 1) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s11_B s3_B s3_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,4,[3,1,2],false),(17361641481138401520,4,[0,1,3],false),(14757395258967641292,3,[0,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,1,2)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,6,7,9,11,13],[0,1,2,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,64,128,512,2048,8192]
def s11_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,5,3,4,6]]
def s11_d_3 : List (List Nat) := [[w213,w63,w1,w4],[w206,w0,w63,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 2 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w0,w63,w1,w4],[w0,w23,w1,w2,w4],[w206,w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 2) (nx := s11_x_3) (decHints s11_P 9 [13724886100]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 3 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 3) (nx := s11_x_4) (decHints s11_P 11 [8464462254264750]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 12304021926451391168
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s12_B s5_B s5_L (by decide +kernel)
def s12_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [64,128,512,2048,8192,32768]
def s12_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_3 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 550253480466637984
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (18374966859414961920,7,[1,0,2,4],false) := mkSlice (w := 8) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (3689348814741910323,6,[0,4,3,2],false) := mkSlice (w := 0) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (14757395258967641292,6,[2,0,3,4],false) := mkSlice (w := 2) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (1085102592571150095,5,[3,4,0,1],false) := mkSlice (w := 0) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (14757170082422194176,5,[0,2,3],false) := mkSlice (w := 18) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (281470681808895,4,[2,3,1,0],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SliceProp true s13_R s13_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_8 : SliceProp true s13_R s13_T (2459565876494606882,4,[4,2,3],false) := mkSlice (w := 1) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_9 : SliceProp true s13_R s13_T (3674993371882992384,4,[0,4,2],false) := mkSlice (w := 8) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_10 : SliceProp true s13_R s13_T (12249977906276641280,4,[2,1,4],false) := mkSlice (w := 9) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_11 : SliceProp true s13_R s13_T (225176545447116,3,[2,3,0],false) := mkSlice (w := 2) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_12 : SliceProp true s13_R s13_T (280375465148160,3,[2,1,0],false) := mkSlice (w := 8) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_13 : SliceProp true s13_R s13_T (1080880403494997760,3,[4,1,0],false) := mkSlice (w := 8) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_14 : SliceProp true s13_R s13_T (1085086035472220160,3,[3,0,1],false) := mkSlice (w := 16) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_15 : SliceProp true s13_R s13_T (3689292520605548544,3,[0,3,2],false) := mkSlice (w := 16) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_16 : SliceProp true s13_R s13_T (6124988953138320640,3,[1,4,2],false) := mkSlice (w := 8) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_17 : SliceProp true s13_R s13_T (12297641735351828480,3,[3,1,2],true) := mkSlice (w := 17) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_18 : SliceProp true s13_R s13_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_19 : SliceProp true s13_R s13_T (14699973487531969536,3,[4,0,2],true) := mkSlice (w := 10) s13_B s5_B s5_L (by decide +kernel)
def s13_Z : List SliceD := [(18374966859414961920,7,[1,0,2,4],false),(3689348814741910323,6,[0,4,3,2],false),(14757395258967641292,6,[2,0,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(1085102592571150095,5,[3,4,0,1],false),(14757170082422194176,5,[0,2,3],false),(281470681808895,4,[2,3,1,0],false),(17361641481138401520,4,[0,1,3,4],false),(2459565876494606882,4,[4,2,3],false),(3674993371882992384,4,[0,4,2],false),(12249977906276641280,4,[2,1,4],false),(225176545447116,3,[2,3,0],false),(280375465148160,3,[2,1,0],false),(1080880403494997760,3,[4,1,0],false),(1085086035472220160,3,[3,0,1],false),(3689292520605548544,3,[0,3,2],false),(6124988953138320640,3,[1,4,2],false),(12297641735351828480,3,[3,1,2],true),(13889313184910721216,3,[0,3,4],false),(14699973487531969536,3,[4,0,2],true)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_19
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,0,3)]),(0,[(3,0,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(5,[(1,0,1)]),(5,[(3,0,2)]),(3,[(2,0,2)]),(3,[(0,0,3)]),(8,[(0,1,2)]),(3,[(3,2,3)]),(1,[(0,1,3)]),(1,[(2,1,3)]),(8,[(0,0,2)]),(1,[(0,1,2)]),(2,[(0,0,1)]),(5,[(0,0,1)]),(5,[(2,0,1)]),(2,[(0,0,2)]),(5,[(0,1,2)]),(5,[(3,1,2)]),(2,[(0,1,2)]),(5,[(0,0,2)]),(10,[(1,0,1)]),(10,[(3,1,2)]),(0,[(0,1,2),(1,0,4)]),(0,[(0,1,2),(1,3,4)]),(4,[(2,0,2)]),(4,[(2,1,3)]),(0,[(3,2,3),(0,1,2)]),(0,[(2,1,2),(1,3,4)]),(0,[(2,1,2),(0,2,3)]),(0,[(2,1,2),(3,2,3)]),(2,[(2,0,1)]),(5,[(3,0,1)]),(10,[(3,0,1)]),(0,[(0,1,3),(1,2,4)]),(5,[(2,0,2)]),(5,[(1,1,2)]),(0,[(0,2,3),(1,0,3)]),(0,[(0,2,3),(1,0,4)]),(5,[(1,0,2)]),(5,[(2,1,2)]),(9,[(0,0,2)]),(1,[(2,1,3),(0,1,2)]),(1,[(0,1,2),(2,0,4)]),(2,[(0,0,2),(2,1,4)]),(3,[(2,0,2),(2,3,4)]),(5,[(2,0,1),(1,2,3)]),(5,[(2,0,1),(2,2,3)]),(0,[(3,2,3),(2,1,2),(1,3,5)]),(10,[(0,1,2)]),(5,[(2,0,2),(3,0,2)]),(0,[(2,2,3),(1,0,3)]),(0,[(2,2,3),(3,0,3)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[5,7,10,13,14,15,17,21,23,24,25,26],[0,1,2,3,4,6,8,9,11,12,16,18,19,20,22,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [32,128,1024,8192,16384,32768,131072,2097152,8388608,16777216,33554432,67108864]
def s13_QM : List Nat := [1,2,4,8,16,64,256,512,2048,4096,65536,262144,524288,1048576,4194304,134217728,268435456,536870912,1073741824,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 83 83 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[8,5,10,18,16,4,11,14,9,17,12,13,1,45,0,44],[55,22,50,15,37,48,19,32,30,39,34,75,21,23,41,56],[59,46,57,29,60,24,25,42,28,40,65,77,58,27,61,308],[20,33,47,64,31,7,73,76,78,52,310,66,255,70,26,74],[131,254,311,54,62,96,170,253,295,386,84,85,127,132,140,145],[157,69,83,88,90,99,100,110,123,133,136,146,169,172,175,245],[279,307,392,485,487,549,87,89,91,92,94,98,103,108,111,113],[120,125,130,142,149,152,160,163,171,177,181,189,196,206,243,249],[252,258,267,301,302,305,355,357,486,63,68,72,86,93,95,97],[109,112,115,122,126,128,134,137,138,139,147,150,151,153,154,178],[179,186,190,192,194,197,202,237,241,244,250,251,273,297,303,304],[306,309,312,358,381,383,532,565,689,989,51,53,67,101,102,104],[105,106,107,114,116,119,121,124,129,135,148,156,164,166,168,182],[183,184,185,187,199,203,209,210,217,223,239,240,246,247,256,257],[262,268,272,274,296,323,333,352,390,394,414,418,419,424,438,447],[492,522,584,621,676,678,734,736,745,837,891,924,991,71,141,144],[159,162,167,173,174,176,180,188,191,193,198]]
def s13_d_3 : List (List Nat) := [[w0,w2,w127,w243],[w56,w2,w134,w6],[w128,w2,w724,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 3 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w221,w0,w65,w4,w3],[w8,w0,w65,w17,w3],[w29,w0,w65,w4,w16],[w2,w65,w17,w137,w3],[w112,w2,w65,w17,w3],[w78,w8,w0,w10,w4],[w78,w0,w2,w7,w3],[w19,w0,w2,w127,w3],[w78,w0,w2,w24,w4],[w5,w78,w0,w10,w4],[w19,w0,w2,w404,w3],[w78,w0,w44,w2,w4],[w78,w43,w2,w4,w3],[w78,w0,w2,w47,w4],[w431,w0,w10,w2,w4],[w26,w78,w0,w2,w4],[w22,w78,w2,w6,w4],[w29,w78,w0,w2,w4],[w0,w2,w244,w17,w3],[w19,w43,w2,w17,w3],[w19,w0,w2,w47,w17],[w143,w0,w2,w177,w4],[w0,w2,w728,w17,w3],[w128,w19,w2,w17,w3],[w567,w0,w2,w17,w3],[w19,w351,w2,w17,w3],[w35,w57,w2,w25,w4],[w35,w57,w2,w155,w4],[w35,w483,w2,w4,w3],[w315,w9,w0,w1,w4],[w26,w14,w0,w124,w2],[w0,w172,w46,w4,w3],[w8,w223,w0,w1,w3],[w53,w223,w0,w1,w3],[w53,w0,w674,w4,w3],[w53,w223,w1,w2,w3],[w8,w0,w390,w4,w3],[w8,w0,w1,w47,w17],[w0,w130,w1,w47,w4],[w26,w0,w130,w1,w4],[w476,w0,w1,w4,w3],[w0,w2,w750,w3],[w0,w95,w48,w41,w3],[w0,w1,w7,w394,w3],[w9,w0,w1,w7,w59],[w186,w9,w0,w1,w7],[w31,w0,w7,w95,w3],[w56,w2,w7,w42,w3],[w14,w56,w2,w7,w3],[w0,w2,w7,w723,w3],[w14,w0,w131,w2,w71],[w0,w2,w7,w243,w16],[w210,w0,w2,w127,w3],[w1,w2,w127,w137,w3],[w128,w1,w2,w127,w3],[w2,w7,w202,w38,w3],[w74,w2,w7,w202,w3],[w162,w74,w2,w7,w3],[w433,w0,w2,w241,w4],[w73,w0,w2,w241,w4],[w53,w0,w115,w4,w3],[w73,w0,w2,w36,w3],[w5,w223,w0,w1,w3],[w9,w11,w0,w1,w59],[w5,w14,w56,w10,w4],[w5,w14,w56,w2,w6],[w5,w9,w1,w56,w6],[w14,w0,w23,w2,w59],[w9,w0,w23,w1,w59],[w70,w0,w1,w4,w59],[w5,w1,w153,w137,w3],[w22,w5,w26,w1,w3],[w9,w0,w1,w52,w59],[w0,w1,w52,w59,w3],[w5,w1,w52,w38,w3],[w0,w1,w678,w4,w59],[w5,w1,w381,w6,w4],[w0,w1,w680,w4,w3],[w0,w1,w154,w59,w3],[w5,w261,w1,w4,w3],[w5,w1,w383,w4,w3],[w79,w15,w2,w17,w3],[w533,w0,w2,w25,w4],[w15,w0,w2,w25,w17],[w314,w9,w11,w0,w1],[w29,w70,w11,w0,w1],[w29,w9,w11,w1,w38],[w1,w2,w36,w38,w3],[w261,w11,w1,w2,w3],[w0,w369,w2,w6],[w0,w368,w2,w88,w6],[w189,w0,w1,w196,w3],[w62,w0,w2,w36,w3],[w487,w191,w2,w4,w3],[w149,w1,w2,w36,w3],[w79,w148,w2,w17,w3],[w148,w0,w2,w25,w17],[w112,w0,w2,w25,w17],[w0,w1,w2,w25,w36],[w86,w0,w2,w25,w175],[w209,w1,w2,w25,w175],[w498,w0,w2,w25,w175],[w56,w2,w134,w4,w3],[w85,w56,w2,w6],[w0,w56,w2,w33,w6],[w321,w14,w0,w2,w4],[w1,w56,w2,w36,w3],[w0,w23,w2,w134,w6],[w0,w23,w12,w33,w6],[w13,w0,w23,w33,w6],[w122,w1,w80,w6,w4],[w31,w0,w2,w36,w16],[w143,w0,w1,w2,w36],[w29,w70,w0,w1,w60],[w128,w1,w2,w137,w3],[w434,w128,w2,w17,w3],[w31,w14,w0,w2,w36],[w31,w0,w2,w25,w36],[w162,w0,w2,w36,w3],[w129,w0,w1,w2,w702],[w75,w94,w1,w6,w4],[w530,w1,w2,w4,w3],[w509,w277,w2,w4,w3],[w74,w75,w1,w4,w3],[w565,w1,w80,w4,w3],[w75,w0,w194,w6,w4],[w268,w1,w2,w51,w3],[w22,w168,w2,w51,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 3) (nx := s13_x_3) (decHints s13_P 18 [17362436219037774323,2242527974808031124,0]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 128 = s13_d_4.length := by decide +kernel
def s13_d_5_0 : List (List Nat) := [[w8,w0,w65,w4,w3,w16],[w8,w0,w1,w245,w4,w3],[w318,w8,w0,w1,w4,w3],[w5,w0,w1,w245,w4,w3],[w0,w2,w65,w6,w4,w16],[w0,w2,w65,w17,w4,w3],[w0,w2,w65,w17,w3],[w22,w1,w2,w65,w4,w3],[w29,w0,w1,w65,w4,w3],[w421,w0,w1,w2,w4,w3],[w5,w349,w0,w1,w4,w3],[w0,w1,w2,w4,w764,w3],[w167,w0,w1,w4,w34,w3],[w97,w0,w1,w44,w2,w3],[w61,w97,w0,w1,w2,w3],[w429,w0,w1,w2,w4,w3],[w97,w0,w1,w52,w2,w3],[w9,w97,w0,w1,w2,w6],[w97,w1,w2,w6,w38,w3],[w22,w97,w1,w2,w6,w3],[w22,w97,w1,w2,w3],[w29,w97,w0,w1,w2,w3],[w0,w1,w12,w300,w4,w3],[w0,w1,w2,w721,w4,w3],[w0,w1,w2,w300,w6,w4],[w98,w8,w0,w1,w10,w4],[w98,w0,w1,w2,w7,w3],[w5,w98,w0,w1,w10,w4],[w87,w98,w0,w1,w2,w4],[w29,w98,w0,w1,w2,w4],[w78,w8,w0,w2,w4,w3],[w221,w19,w0,w2,w4,w3],[w19,w8,w0,w10,w4,w16],[w19,w8,w0,w2,w17,w3],[w8,w0,w1,w177,w4,w3],[w0,w1,w2,w7,w3,w775],[w19,w0,w2,w7,w3,w16],[w19,w0,w2,w24,w4,w16],[w19,w0,w2,w388,w4,w3],[w5,w78,w0,w2,w4,w3],[w5,w19,w0,w10,w4,w16],[w5,w19,w0,w2,w17,w3],[w5,w0,w1,w177,w4,w3],[w5,w275,w0,w1,w4,w3],[w19,w15,w0,w2,w17,w3],[w548,w78,w0,w2,w4,w3],[w430,w78,w0,w2,w4,w3],[w556,w78,w0,w2,w4,w3],[w78,w0,w12,w2,w4,w3],[w13,w78,w0,w2,w4,w3],[w78,w0,w10,w2,w4],[w78,w0,w2,w6,w4],[w0,w2,w244,w4,w3,w16],[w19,w0,w44,w2,w4,w16],[w19,w0,w12,w2,w17,w3],[w19,w43,w2,w4,w3,w16],[w19,w0,w2,w47,w4,w16],[w13,w19,w0,w2,w17,w3],[w0,w10,w2,w177,w4,w16],[w26,w19,w0,w2,w4,w16],[w143,w19,w0,w10,w2,w4],[w19,w2,w6,w4,w38,w16],[w22,w19,w2,w6,w4,w16],[w29,w19,w0,w2,w4,w16],[w19,w148,w0,w2,w17,w3],[w19,w2,w17,w137,w3],[w112,w19,w0,w2,w17,w3],[w112,w19,w2,w17,w3],[w19,w0,w153,w2,w17,w3],[w19,w0,w2,w17,w309,w3],[w253,w19,w0,w2,w17,w3],[w165,w19,w0,w2,w17,w3],[w0,w1,w2,w727,w4,w3],[w573,w0,w1,w2,w4,w3],[w0,w1,w2,w734,w4,w3],[w0,w1,w2,w725,w4,w3],[w571,w0,w1,w2,w4,w3],[w275,w0,w1,w2,w6,w4],[w557,w0,w1,w2,w4,w3],[w568,w0,w1,w2,w4,w3],[w35,w1,w57,w2,w7,w3],[w0,w1,w666,w2,w7,w3],[w0,w1,w677,w2,w7,w3],[w414,w0,w1,w2,w7,w3],[w463,w0,w2,w25,w4],[w0,w231,w2,w25,w4],[w0,w57,w12,w2,w25,w4],[w256,w0,w57,w2,w25,w4],[w35,w28,w57,w2,w4,w3],[w35,w142,w57,w2,w4,w3],[w35,w1,w667,w2,w4,w3],[w35,w64,w57,w2,w4,w3],[w0,w57,w12,w2,w155,w4],[w0,w1,w2,w199,w4,w306],[w35,w1,w287,w12,w2,w3],[w72,w35,w92,w2,w4,w3],[w0,w1,w44,w76,w4,w3],[w61,w0,w1,w76,w4,w3],[w0,w1,w47,w76,w4,w3],[w26,w0,w1,w76,w4,w3],[w0,w1,w52,w76,w4,w3],[w9,w0,w1,w76,w6,w4],[w0,w1,w2,w239,w6,w3],[w22,w1,w2,w76,w4,w3],[w315,w0,w1,w2,w4,w3],[w334,w0,w1,w2,w6,w3],[w37,w0,w123,w1,w4,w3],[w9,w0,w123,w1,w6,w4],[w0,w1,w2,w4,w765,w3],[w0,w124,w2,w33,w4,w3],[w14,w0,w124,w10,w2,w4],[w456,w0,w1,w2,w4,w3],[w26,w0,w124,w1,w2,w3],[w8,w0,w111,w1,w10,w4],[w0,w111,w1,w2,w7,w3],[w5,w0,w111,w1,w10,w4],[w0,w1,w2,w744,w4,w3],[w0,w1,w2,w401,w6,w4],[w29,w0,w111,w1,w2,w4],[w14,w20,w8,w0,w10,w4],[w214,w0,w1,w2,w7,w3],[w0,w632,w1,w2,w7,w3],[w0,w1,w2,w7,w3,w773],[w20,w0,w2,w7,w42,w3],[w14,w20,w0,w2,w7,w3],[w20,w0,w1,w2,w89,w3],[w14,w20,w0,w2,w24,w4],[w5,w14,w20,w0,w10,w4],[w20,w43,w2,w42,w4,w3],[w20,w0,w2,w134,w4,w3],[w20,w0,w12,w33,w4,w3],[w13,w20,w0,w33,w4,w3],[w20,w0,w10,w2,w33,w4],[w20,w0,w2,w33,w6,w4],[w14,w20,w0,w44,w2,w4],[w14,w20,w43,w2,w4,w3],[w14,w20,w0,w2,w47,w4],[w14,w0,w10,w2,w295,w4],[w26,w14,w20,w0,w2,w4],[w14,w0,w2,w6,w4,w307],[w22,w14,w20,w2,w6,w4],[w29,w14,w20,w0,w2,w4],[w0,w1,w2,w699,w4,w3],[w74,w20,w1,w2,w4,w3],[w515,w0,w1,w2,w4,w3],[w20,w147,w1,w2,w4,w3],[w0,w1,w2,w700,w4,w3],[w0,w1,w2,w698,w4,w3],[w20,w0,w1,w2,w36,w3],[w514,w0,w1,w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5_0 : LevelN true s13_T 5 s13_d_5_0 := levelStep_fast (nl := 128) (nx := s13_x_4) (decHints s13_P 220 [1242728523426105119,4620727535338189151,13308775427457545248,3567404092774880034,10516418572308381455,1432987112813216504,18212854517199925855,5043673206613803506,18387935470100122507,18388083625109801987,6882221454189859249,4555664887280253171,5256931135637637361,1584065435802410989,11029630616443943740,10347117982630271791,89810581914679542,1225094211824722177,7364230415015348406,5485197397762725360,2764928919501996863,4540823653681852929,3404933404728762116,17507939139728757500,4540752944438392304,90376222191263508]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_1 : List (List Nat) := [[w335,w0,w1,w2,w6,w4],[w0,w637,w1,w2,w4,w3],[w507,w0,w1,w2,w4,w3],[w0,w46,w2,w7,w3],[w32,w0,w2,w7,w3],[w0,w1,w2,w7,w3,w117],[w54,w0,w1,w2,w7,w3],[w45,w8,w1,w2,w7,w3],[w9,w8,w0,w1,w7,w3],[w32,w0,w2,w24,w4,w3],[w9,w8,w0,w1,w24,w4],[w5,w9,w32,w0,w4,w3],[w5,w8,w1,w58,w4,w3],[w5,w62,w8,w2,w4,w3],[w8,w1,w2,w7,w24,w3],[w73,w5,w8,w2,w4,w3],[w5,w1,w230,w2,w4,w3],[w5,w9,w8,w1,w6,w4],[w5,w1,w2,w4,w103,w3],[w0,w1,w2,w7,w24,w3],[w5,w0,w1,w10,w7,w3],[w0,w1,w2,w71,w7,w3],[w0,w1,w2,w89,w3],[w0,w193,w46,w2,w4,w3],[w32,w0,w152,w2,w4,w3],[w13,w32,w0,w46,w4,w3],[w40,w0,w1,w152,w2,w3],[w13,w8,w0,w1,w152,w3],[w40,w0,w152,w46,w2,w3],[w40,w0,w46,w2,w6,w3],[w53,w0,w46,w4,w3],[w8,w0,w46,w58,w4,w3],[w8,w598,w0,w2,w4,w3],[w13,w8,w0,w152,w46,w3],[w37,w8,w0,w46,w4,w3],[w9,w8,w0,w46,w6,w4],[w0,w46,w2,w4,w103,w3],[w40,w0,w193,w1,w2,w3],[w32,w40,w0,w193,w2,w3],[w32,w54,w0,w285,w2,w4],[w32,w219,w0,w2,w4,w3],[w32,w40,w0,w2,w6,w3],[w13,w32,w0,w4,w3,w117],[w32,w0,w2,w6,w4,w117],[w32,w0,w2,w305,w4,w3],[w32,w54,w0,w2,w6,w4],[w37,w32,w8,w0,w4,w3],[w9,w32,w8,w0,w6,w4],[w32,w0,w2,w4,w103,w3],[w32,w0,w2,w55,w4,w3],[w513,w0,w2,w4,w3],[w32,w0,w2,w51,w3],[w37,w32,w0,w2,w4,w3],[w13,w32,w0,w4,w3,w27],[w32,w0,w2,w6,w4,w27],[w32,w0,w2,w81,w4,w3],[w9,w32,w0,w2,w6,w4],[w32,w0,w2,w4,w34,w3],[w11,w222,w0,w1,w2,w3],[w40,w0,w1,w2,w6,w117],[w40,w0,w1,w2,w305,w3],[w40,w54,w0,w1,w2,w6],[w9,w40,w8,w0,w1,w6],[w40,w0,w1,w2,w102,w3],[w524,w0,w1,w2,w4,w3],[w40,w0,w1,w2,w108,w3],[w40,w0,w1,w2,w4,w104],[w40,w0,w1,w2,w25,w4],[w342,w0,w1,w2,w4,w3],[w40,w0,w1,w2,w6,w16],[w40,w0,w1,w2,w17,w3],[w40,w0,w1,w2,w203,w3],[w14,w40,w0,w1,w2,w6],[w540,w0,w1,w2,w4,w3],[w40,w0,w1,w2,w6,w27],[w40,w0,w1,w2,w81,w3],[w9,w40,w0,w1,w2,w6],[w0,w1,w2,w36,w3],[w218,w8,w0,w1,w4,w3],[w53,w54,w0,w1,w4,w3],[w54,w8,w0,w1,w58,w4],[w11,w350,w0,w1,w2,w3],[w11,w54,w0,w1,w2,w6],[w54,w0,w1,w2,w51],[w53,w18,w1,w2,w4,w3],[w9,w53,w0,w1,w4,w3],[w9,w8,w0,w1,w58,w4],[w8,w224,w0,w1,w4,w3],[w218,w53,w0,w1,w4,w3],[w53,w224,w0,w1,w4,w3],[w53,w1,w2,w58,w4,w3],[w536,w53,w1,w2,w4,w3],[w53,w353,w1,w2,w4,w3],[w218,w53,w1,w2,w4,w3],[w53,w224,w1,w2,w4,w3],[w53,w1,w2,w6,w4,w3],[w1,w2,w21,w4,w103,w3],[w26,w8,w15,w0,w1,w3],[w61,w11,w8,w0,w1,w3],[w11,w8,w0,w1,w52,w3],[w9,w11,w8,w0,w1,w6],[w537,w0,w1,w2,w4,w3],[w512,w0,w2,w4,w3],[w62,w8,w0,w10,w4,w3],[w9,w62,w8,w0,w4,w3],[w13,w8,w0,w1,w102,w3],[w0,w617,w1,w2,w4,w3],[w13,w8,w0,w1,w108,w3],[w13,w8,w0,w1,w4,w104],[w9,w8,w0,w1,w25,w4],[w86,w8,w0,w2,w25,w4],[w13,w8,w0,w1,w25,w4],[w0,w1,w230,w2,w6,w3],[w145,w8,w0,w1,w10,w4],[w14,w8,w0,w23,w10,w4],[w14,w8,w0,w23,w2,w6],[w9,w8,w0,w23,w1,w6],[w221,w0,w1,w2,w6,w4],[w8,w0,w1,w47,w4,w16],[w165,w8,w0,w1,w4,w3],[w13,w8,w0,w1,w17,w3],[w26,w8,w0,w1,w4,w16],[w70,w8,w0,w1,w6,w4],[w342,w0,w1,w2,w17,w3],[w165,w8,w0,w1,w17,w3],[w323,w8,w0,w1,w4,w3],[w0,w633,w1,w2,w4,w3],[w0,w130,w1,w12,w4,w3],[w13,w0,w130,w1,w4,w3],[w0,w130,w1,w10,w4],[w0,w130,w1,w2,w6,w4],[w14,w8,w0,w1,w47,w4],[w26,w14,w8,w0,w1,w4],[w0,w172,w1,w2,w4,w3],[w13,w8,w0,w1,w81,w3],[w13,w0,w618,w1,w4,w3],[w13,w8,w0,w1,w4,w311],[w13,w8,w0,w1,w238,w4],[w13,w595,w0,w1,w4,w3],[w13,w0,w172,w1,w4,w3],[w37,w0,w172,w1,w4,w3],[w8,w0,w172,w1,w4,w3],[w13,w582,w0,w1,w4,w3],[w26,w8,w0,w1,w6,w3],[w0,w1,w10,w4,w103,w3],[w343,w0,w1,w2,w6,w4],[w0,w360,w1,w2,w4,w3],[w0,w173,w1,w2,w6,w4],[w9,w0,w173,w1,w6,w4],[w8,w0,w360,w1,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5_1 : LevelN true s13_T 5 s13_d_5_1 := levelStep_fast (nl := 128) (nx := s13_x_4) (decHints s13_P 117 [14370622112281666,72073264682510771,1010020936304167055,9229019132907753956,17982627177033581600,11241044528324433677,108379476478870542,4563257529249532859,10037319555858382613,17637425144134703287,616858989460491141]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_2 : List (List Nat) := [[w8,w0,w173,w1,w6,w4],[w9,w8,w0,w1,w89,w3],[w9,w596,w0,w1,w4,w3],[w9,w8,w0,w286,w4,w3],[w9,w0,w172,w1,w4,w3],[w9,w0,w1,w4,w103,w3],[w9,w0,w1,w6,w4,w103],[w252,w9,w0,w1,w6,w4],[w0,w1,w44,w4,w103,w3],[w37,w0,w1,w4,w103,w3],[w0,w1,w80,w4,w103,w3],[w252,w37,w0,w1,w4,w3],[w543,w0,w1,w2,w4,w3],[w0,w1,w2,w7,w58,w3],[w5,w0,w1,w7,w58,w3],[w5,w0,w1,w24,w58,w4],[w22,w1,w2,w21,w51,w3],[w0,w1,w2,w735,w51,w3],[w0,w650,w1,w2,w4,w3],[w0,w1,w114,w2,w90,w3],[w0,w1,w2,w393,w4,w3],[w0,w1,w2,w90,w17,w3],[w0,w1,w2,w58,w17,w4],[w0,w1,w2,w58,w17],[w0,w1,w2,w399,w6,w4],[w159,w0,w1,w2,w4,w16],[w112,w1,w2,w21,w4,w3],[w112,w1,w2,w21,w17,w3],[w0,w1,w2,w393,w17,w3],[w0,w367,w1,w2,w6,w4],[w159,w14,w0,w1,w2,w4],[w317,w0,w1,w12,w2,w3],[w441,w0,w1,w2,w4,w3],[w0,w1,w2,w36,w21,w3],[w0,w2,w90,w48,w4,w3],[w439,w0,w1,w2,w4,w3],[w0,w1,w2,w387,w4,w3],[w26,w0,w1,w2,w90,w3],[w0,w1,w2,w714,w4,w3],[w94,w1,w2,w90,w4,w3],[w94,w1,w2,w21,w6,w4],[w0,w1,w2,w391,w4,w27],[w0,w1,w2,w58,w81,w4],[w159,w0,w1,w2,w4,w27],[w0,w1,w2,w392,w4,w3],[w0,w1,w2,w90,w116,w3],[w49,w1,w2,w21,w6,w4],[w159,w9,w0,w1,w2,w4],[w22,w1,w2,w737,w4,w3],[w79,w1,w2,w7,w3],[w5,w79,w1,w10,w4,w3],[w0,w1,w2,w24,w299,w3],[w5,w0,w1,w10,w299,w3],[w0,w1,w2,w7,w410],[w0,w1,w2,w7,w176,w3],[w5,w0,w1,w10,w176,w4],[w0,w125,w2,w176,w4],[w0,w1,w2,w7,w176],[w0,w649,w2,w4,w3],[w0,w1,w2,w751,w3],[w5,w0,w1,w731,w4,w3],[w0,w64,w125,w2,w41,w3],[w413,w0,w1,w2,w41,w3],[w0,w1,w371,w2,w7,w3],[w0,w64,w125,w2,w7,w3],[w0,w1,w659,w2,w7,w3],[w93,w1,w2,w41,w3],[w0,w1,w2,w41,w3,w769],[w72,w160,w0,w2,w41,w3],[w0,w1,w2,w7,w755,w3],[w72,w160,w0,w2,w7,w3],[w0,w1,w2,w7,w174,w3],[w73,w77,w0,w2,w4,w3],[w5,w0,w1,w398,w4,w3],[w0,w1,w2,w398,w4,w3],[w77,w31,w0,w2,w4,w3],[w440,w0,w1,w2,w4,w3],[w0,w1,w2,w709,w3],[w0,w1,w10,w41,w3,w91],[w9,w0,w1,w41,w3,w91],[w9,w0,w1,w41,w91],[w113,w0,w1,w41,w3,w91],[w0,w194,w2,w41,w3],[w0,w1,w2,w759,w3],[w138,w0,w1,w10,w41,w3],[w73,w5,w0,w2,w41,w3],[w0,w2,w115,w41,w3],[w53,w1,w2,w41,w3],[w211,w0,w1,w2,w41,w3],[w5,w0,w1,w197,w41,w3],[w0,w1,w2,w95,w41,w3],[w5,w31,w0,w2,w41,w3],[w5,w0,w1,w95,w41,w3],[w0,w1,w10,w95,w41,w3],[w5,w0,w10,w48,w41,w3],[w5,w31,w0,w10,w41,w3],[w185,w0,w1,w2,w41,w3],[w0,w1,w2,w7,w304,w3],[w0,w2,w7,w115,w4,w3],[w73,w0,w2,w7,w4,w3],[w163,w0,w1,w2,w7,w3],[w53,w1,w2,w7,w4,w3],[w0,w1,w229,w2,w7,w3],[w5,w1,w56,w2,w7,w3],[w5,w0,w1,w44,w7,w3],[w5,w61,w0,w1,w7,w3],[w5,w0,w1,w47,w7,w3],[w5,w26,w0,w1,w7,w3],[w5,w0,w1,w52,w7,w3],[w5,w9,w0,w1,w71,w4],[w5,w9,w0,w1,w7,w6],[w68,w5,w9,w0,w1,w7],[w0,w1,w2,w7,w59,w3],[w5,w1,w2,w7,w38,w3],[w186,w0,w1,w2,w7,w3],[w5,w0,w1,w233,w7,w3],[w113,w0,w1,w7,w3],[w94,w1,w2,w7,w3],[w0,w194,w2,w7,w3],[w0,w370,w2,w7,w3],[w73,w5,w0,w2,w7,w3],[w30,w1,w2,w7,w24,w3],[w0,w2,w7,w24,w115,w3],[w0,w2,w7,w115,w3],[w73,w0,w2,w7,w24,w3],[w73,w0,w2,w7,w3],[w53,w0,w1,w2,w7,w3],[w53,w0,w1,w7,w3],[w5,w0,w106,w1,w7,w3],[w53,w1,w2,w7,w3],[w0,w1,w2,w7,w242,w3],[w5,w0,w1,w133,w7,w3],[w272,w0,w1,w2,w7,w3],[w5,w62,w0,w2,w7,w3],[w211,w0,w1,w2,w7,w3],[w5,w0,w1,w197,w7,w3],[w5,w0,w1,w7,w247,w3],[w0,w1,w2,w7,w95,w3],[w5,w31,w0,w2,w7,w3],[w5,w0,w1,w7,w95,w3],[w0,w1,w10,w7,w95,w3],[w5,w0,w10,w7,w48,w3],[w5,w31,w0,w10,w7,w3],[w316,w5,w0,w1,w7,w3],[w185,w0,w1,w2,w7,w3],[w5,w0,w1,w154,w7,w3],[w5,w9,w0,w1,w71,w7],[w180,w5,w9,w0,w1,w7],[w162,w5,w0,w2,w7,w3],[w11,w0,w1,w2,w71,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5_2 : LevelN true s13_T 5 s13_d_5_2 := levelStep_fast (nl := 128) (nx := s13_x_4) (decHints s13_P 172 [10633526639649149424,3521889174960693475,43692050332988228,3694141036189398115,15218862763942925211,13262319960997512012,15912305161724511673,4831873406394555709,12264367187194133716,172248821419704802,15158035934962655323,6566830938450235901,2180600551449146267,12817978161583332152,17374643669591494537,71880101]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_3 : List (List Nat) := [[w0,w23,w2,w7,w42,w3],[w0,w1,w2,w7,w102,w3],[w0,w1,w2,w108,w7,w3],[w0,w1,w2,w7,w4,w104],[w0,w1,w2,w25,w7,w4],[w0,w1,w114,w2,w7,w3],[w1,w56,w2,w7,w3],[w144,w1,w2,w7,w3],[w145,w0,w1,w2,w7,w3],[w14,w0,w23,w2,w7,w3],[w0,w1,w2,w127,w4,w3],[w0,w1,w2,w7,w6,w16],[w0,w1,w2,w7,w17,w3],[w0,w1,w2,w7,w203,w3],[w0,w150,w1,w2,w7,w3],[w14,w0,w1,w2,w7,w6],[w61,w0,w1,w2,w7,w3],[w100,w1,w2,w7,w3],[w0,w1,w2,w47,w7,w3],[w0,w2,w7,w48,w4,w3],[w31,w0,w2,w7,w4,w3],[w26,w0,w1,w2,w7,w3],[w0,w1,w2,w71,w4,w27],[w0,w1,w2,w7,w6,w27],[w0,w1,w2,w7,w81,w3],[w0,w1,w2,w7,w116,w3],[w0,w1,w52,w2,w7,w3],[w9,w0,w1,w2,w7,w6],[w68,w9,w0,w1,w2,w7],[w0,w2,w7,w202,w4,w3],[w162,w0,w2,w7,w4,w3],[w1,w2,w7,w6,w38,w3],[w1,w2,w7,w38,w3],[w22,w1,w2,w7,w6,w3],[w0,w1,w233,w7,w3],[w353,w0,w1,w2,w7,w3],[w0,w106,w1,w2,w7,w3],[w30,w18,w1,w2,w7,w3],[w0,w376,w2,w7,w3],[w333,w0,w2,w7,w3],[w222,w0,w1,w2,w7,w3],[w0,w1,w2,w7,w156,w3],[w35,w1,w2,w7,w3,w118],[w0,w1,w133,w7,w3],[w0,w1,w2,w704,w7,w3],[w0,w50,w2,w7,w3],[w0,w151,w2,w7,w3],[w0,w1,w2,w710,w3],[w0,w126,w2,w7,w3],[w62,w0,w2,w7,w3],[w577,w0,w1,w2,w7,w3],[w0,w131,w2,w7,w42,w3],[w0,w1,w2,w239,w7,w3],[w149,w1,w2,w7,w3],[w0,w1,w2,w292,w7,w3],[w0,w1,w2,w7,w104],[w0,w1,w2,w25,w7,w3],[w0,w1,w2,w25,w7],[w492,w1,w2,w7,w3],[w501,w0,w1,w2,w7,w3],[w14,w0,w131,w2,w7,w3],[w0,w131,w1,w2,w71,w3],[w255,w0,w131,w1,w2,w3],[w0,w1,w2,w7,w770],[w0,w1,w2,w7,w243,w3],[w0,w1,w2,w7,w243],[w210,w0,w2,w7,w3,w16],[w210,w0,w1,w2,w71,w3],[w0,w1,w2,w71,w7,w16],[w0,w1,w2,w127,w7,w3],[w0,w1,w2,w127,w3],[w454,w0,w1,w2,w3],[w0,w1,w2,w701,w7,w3],[w0,w646,w1,w2,w7,w3],[w14,w0,w1,w2,w71,w7],[w0,w1,w10,w7,w69,w3],[w0,w1,w2,w7,w240,w3],[w0,w1,w2,w7,w247,w3],[w0,w2,w7,w48,w3],[w31,w0,w2,w7,w3],[w316,w0,w1,w2,w7,w3],[w267,w1,w2,w7,w3],[w0,w1,w2,w71,w7,w27],[w0,w1,w2,w296,w7,w3],[w0,w1,w2,w387,w7,w3],[w0,w1,w154,w2,w7,w3],[w9,w0,w1,w2,w71,w7],[w180,w9,w0,w1,w2,w7],[w1,w2,w71,w7,w38,w3],[w74,w1,w2,w71,w7,w3],[w74,w1,w2,w7,w3],[w0,w2,w71,w7,w202,w3],[w0,w2,w7,w202,w3],[w162,w0,w2,w71,w7,w3],[w162,w0,w2,w7,w3],[w0,w657,w2,w7,w3],[w499,w0,w2,w7,w3],[w0,w1,w685,w7,w3],[w5,w0,w1,w10,w89,w3],[w0,w1,w2,w241,w4],[w0,w23,w1,w2,w89,w3],[w0,w1,w12,w2,w89,w3],[w30,w0,w1,w2,w89,w3],[w0,w645,w1,w2,w89,w3],[w5,w61,w0,w1,w4,w91],[w5,w9,w0,w1,w304,w4],[w0,w194,w2,w24,w4],[w0,w1,w2,w24,w241,w4],[w138,w73,w0,w2,w24,w4],[w53,w0,w1,w24,w4,w3],[w5,w224,w0,w1,w4,w3],[w5,w0,w106,w1,w24,w4],[w5,w30,w0,w115,w4,w3],[w53,w1,w2,w24,w4,w3],[w5,w0,w12,w115,w4,w3],[w73,w5,w0,w10,w4,w3],[w73,w5,w9,w0,w24,w4],[w73,w5,w0,w12,w4,w3],[w73,w5,w13,w0,w4,w3],[w73,w5,w9,w0,w4,w3],[w5,w61,w0,w1,w24,w4],[w163,w5,w9,w0,w1,w4],[w0,w1,w2,w36,w24,w3],[w73,w39,w0,w2,w4,w3],[w0,w50,w2,w24,w4],[w0,w1,w2,w24,w716,w4],[w66,w73,w0,w2,w24,w4],[w73,w0,w2,w24,w4,w27],[w163,w0,w1,w2,w4,w16],[w163,w0,w1,w2,w4,w27],[w451,w0,w1,w2,w24,w4],[w5,w218,w0,w1,w4,w3],[w5,w1,w2,w4,w308,w3],[w5,w26,w15,w0,w1,w3],[w5,w11,w0,w1,w44,w3],[w5,w61,w11,w0,w1,w3],[w5,w11,w0,w1,w52,w3],[w5,w9,w11,w0,w1,w6],[w11,w0,w1,w2,w59,w3],[w0,w50,w2,w41,w3],[w0,w1,w2,w758,w3],[w5,w62,w0,w10,w4,w3],[w5,w9,w62,w0,w4,w3],[w5,w56,w2,w42,w4,w3],[w5,w0,w1,w12,w4,w104],[w5,w0,w1,w10,w25,w4],[w5,w0,w1,w12,w25,w4],[w0,w1,w229,w2,w6,w3],[w5,w1,w668,w2,w4,w3],[w5,w14,w56,w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5_3 : LevelN true s13_T 5 s13_d_5_3 := levelStep_fast (nl := 128) (nx := s13_x_4) (decHints s13_P 225 [4549201020403586879,1469597693867477431,410434651397783844,14246489681517806100,13381054595111170256,5310629847906409253,4157725942146278206,17573596666319313819,17430227663711374561,3516905735136975797,2249864574221427867,12989239944880047615,2619858280379446345,18329409260149387812,12746202782489330737,14929683507534574073,7170842506762771731,4575902416663083071,3805406234962592672,16699541215539246150,4486503604587594480,2898144696176266507,1121385265110324155]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_4 : List (List Nat) := [[w5,w1,w56,w10,w4,w3],[w5,w9,w1,w56,w4,w3],[w5,w1,w56,w2,w6,w3],[w5,w144,w1,w10,w4,w3],[w5,w9,w144,w1,w4,w3],[w5,w145,w0,w1,w10,w4],[w5,w14,w0,w23,w10,w4],[w5,w14,w0,w23,w2,w6],[w5,w9,w0,w23,w1,w6],[w0,w23,w1,w2,w59,w3],[w0,w1,w2,w707,w3],[w5,w0,w1,w44,w4,w16],[w5,w190,w0,w1,w4,w3],[w5,w0,w1,w12,w17,w3],[w5,w31,w0,w10,w4,w16],[w5,w26,w0,w1,w4,w16],[w5,w143,w0,w1,w10,w4],[w5,w0,w1,w232,w4,w3],[w5,w70,w0,w1,w6,w4],[w0,w1,w2,w4,w59,w16],[w0,w1,w2,w404,w3],[w0,w1,w2,w127,w17,w3],[w5,w1,w2,w17,w137,w3],[w112,w5,w1,w2,w17,w3],[w5,w0,w1,w153,w17,w3],[w438,w0,w1,w2,w4,w3],[w0,w1,w2,w708,w3],[w5,w0,w1,w379,w4,w3],[w5,w260,w0,w1,w4,w3],[w5,w0,w1,w380,w4,w3],[w5,w325,w0,w1,w4,w3],[w331,w0,w1,w12,w4,w3],[w0,w1,w2,w722,w3],[w5,w14,w0,w1,w44,w4],[w5,w31,w14,w0,w10,w4],[w5,w26,w14,w0,w1,w4],[w14,w0,w1,w2,w4,w59],[w5,w0,w1,w12,w4,w312],[w5,w0,w1,w12,w155,w4],[w5,w0,w1,w394,w4,w3],[w5,w31,w13,w0,w4,w3],[w5,w31,w9,w0,w4,w3],[w5,w26,w9,w0,w1,w4],[w5,w0,w95,w48,w4,w3],[w5,w31,w0,w95,w4,w3],[w5,w0,w1,w392,w4,w3],[w5,w0,w109,w48,w4,w3],[w5,w0,w1,w10,w36,w3],[w5,w26,w0,w48,w4,w3],[w5,w31,w0,w10,w25,w4],[w5,w31,w26,w0,w4,w3],[w5,w26,w0,w1,w6,w3],[w0,w1,w10,w4,w59,w3],[w181,w0,w1,w10,w4,w3],[w5,w1,w10,w4,w38,w3],[w22,w5,w1,w10,w4,w3],[w0,w1,w2,w4,w59,w27],[w9,w0,w1,w2,w4,w59],[w5,w9,w107,w1,w6,w4],[w5,w9,w166,w0,w4,w3],[w5,w9,w49,w1,w6,w4],[w5,w9,w0,w1,w52,w6],[w5,w0,w1,w52,w6,w3],[w9,w0,w1,w4,w59,w3],[w5,w9,w1,w4,w38,w3],[w22,w5,w9,w1,w4,w3],[w5,w9,w0,w1,w4,w59],[w9,w0,w1,w6,w4,w59],[w9,w0,w1,w4,w59],[w181,w9,w0,w1,w6,w4],[w5,w9,w1,w6,w4,w38],[w22,w5,w9,w1,w6,w4],[w5,w186,w9,w0,w1,w4],[w5,w9,w328,w0,w1,w4],[w0,w1,w44,w4,w59,w3],[w37,w0,w1,w4,w59,w3],[w75,w0,w1,w4,w59,w3],[w181,w0,w1,w44,w4,w3],[w5,w1,w44,w4,w38,w3],[w5,w37,w1,w4,w38,w3],[w5,w1,w80,w6,w4,w3],[w5,w1,w2,w713,w4,w3],[w22,w5,w1,w44,w4,w3],[w22,w5,w37,w1,w4,w3],[w0,w105,w1,w2,w102,w3],[w0,w359,w1,w2,w4,w3],[w0,w105,w1,w2,w17,w3],[w0,w105,w150,w1,w2,w3],[w68,w14,w0,w105,w1,w2],[w0,w105,w1,w2,w81,w3],[w0,w626,w1,w2,w51,w3],[w0,w362,w1,w2,w6,w4],[w30,w122,w1,w2,w6,w4],[w0,w359,w1,w2,w17,w3],[w552,w0,w1,w2,w4,w3],[w344,w0,w1,w2,w6,w4],[w494,w0,w1,w157,w4,w3],[w31,w0,w2,w157,w4,w3],[w215,w0,w1,w748,w4,w3],[w11,w15,w0,w2,w48,w3],[w22,w1,w2,w135,w4,w3],[w192,w99,w0,w1,w2,w3],[w0,w622,w1,w2,w4,w3],[w538,w0,w1,w2,w4,w3],[w191,w15,w0,w2,w4,w3],[w79,w15,w2,w4,w3,w16],[w15,w0,w2,w25,w4,w16],[w15,w0,w676,w2,w25,w4],[w28,w15,w0,w114,w2,w3],[w28,w15,w0,w2,w17,w3],[w26,w15,w0,w1,w2,w16],[w260,w15,w0,w1,w2,w3],[w26,w14,w15,w0,w1,w2],[w0,w2,w303,w48,w4,w3],[w31,w0,w2,w303,w4,w3],[w184,w0,w2,w48,w4,w3],[w184,w31,w0,w2,w4,w3],[w26,w15,w0,w2,w48,w3],[w31,w26,w15,w0,w2,w3],[w26,w9,w15,w0,w1,w2],[w26,w15,w0,w1,w2,w27],[w129,w15,w0,w1,w2,w4],[w11,w0,w1,w44,w69,w3],[w61,w11,w0,w1,w69,w3],[w11,w0,w1,w52,w69,w3],[w9,w11,w0,w1,w69,w6],[w314,w11,w0,w1,w2,w3],[w0,w10,w69,w48,w4,w3],[w31,w0,w10,w69,w4,w3],[w11,w270,w0,w1,w2,w6],[w61,w11,w110,w0,w1,w3],[w11,w110,w0,w1,w52,w3],[w9,w11,w110,w0,w1,w6],[w263,w11,w0,w12,w2,w3],[w263,w11,w0,w2,w6],[w477,w11,w0,w1,w2,w3],[w11,w0,w1,w289,w2,w3],[w327,w11,w0,w1,w2,w6],[w11,w0,w50,w12,w2,w3],[w11,w0,w50,w2,w6],[w11,w0,w1,w2,w88,w6],[w11,w0,w1,w196,w2,w3],[w0,w282,w1,w12,w2,w3],[w0,w282,w1,w2,w6],[w11,w0,w1,w44,w2,w16],[w190,w11,w0,w1,w2,w3],[w11,w0,w1,w232,w2,w3],[w70,w11,w0,w1,w2,w6],[w22,w11,w1,w2,w6,w16],[w29,w11,w0,w1,w2,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5_4 : LevelN true s13_T 5 s13_d_5_4 := levelStep_fast (nl := 128) (nx := s13_x_4) (decHints s13_P 172 [2260688263798062943,4546101865140423604,4553907925496033593,14788608291042010106,4360031960580176819,2808482265064472351,17743989982382030959,8060602684156235992,17338712952553876947,1296429014886424401,1006411423722495437,14834255838216969705,4542440771759230941,7852939794221501947,7850741462785586463,1269985339410944480,3022371647995093215,5174398266973575936,5279401052100400178,4177144803721758993,237444]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_5 : List (List Nat) := [[w346,w0,w1,w2,w6],[w11,w0,w1,w12,w33,w3],[w11,w0,w1,w2,w200,w3],[w11,w0,w1,w2,w33,w6],[w14,w11,w0,w1,w44,w2],[w22,w14,w11,w1,w2,w6],[w29,w14,w11,w0,w1,w2],[w61,w11,w1,w2,w101,w3],[w11,w0,w1,w2,w156,w3],[w35,w11,w1,w2,w3,w179],[w74,w11,w1,w2,w3],[w11,w94,w1,w12,w2,w3],[w0,w2,w201,w48,w4,w3],[w31,w0,w2,w201,w4,w3],[w0,w1,w2,w201,w6,w3],[w207,w0,w2,w48,w4,w3],[w129,w11,w0,w1,w2,w4],[w11,w94,w1,w2,w6],[w22,w11,w1,w2,w6,w27],[w205,w11,w1,w2,w81,w3],[w9,w11,w0,w1,w2,w116],[w29,w9,w11,w0,w1,w3],[w9,w11,w1,w2,w6,w38],[w22,w9,w11,w1,w2,w6],[w9,w11,w0,w1,w6,w34],[w29,w9,w11,w0,w1,w6],[w11,w1,w44,w2,w38,w3],[w29,w11,w1,w2,w38,w3],[w22,w11,w1,w2,w34,w3],[w22,w37,w11,w1,w2,w3],[w0,w1,w2,w36,w6,w3],[w74,w11,w1,w2,w6,w3],[w220,w0,w1,w2,w6,w3],[w11,w147,w1,w2,w6,w3],[w332,w0,w2,w55,w4,w3],[w341,w0,w1,w2,w4,w3],[w341,w0,w1,w4,w3],[w22,w1,w2,w55,w4,w3],[w262,w0,w1,w55,w4,w3],[w0,w23,w1,w2,w55,w6],[w31,w0,w2,w55,w4,w3],[w1,w2,w55,w6,w4,w38],[w22,w1,w2,w55,w6,w4],[w87,w0,w1,w2,w89,w3],[w0,w283,w23,w1,w2,w3],[w87,w0,w1,w136,w4,w3],[w99,w0,w1,w2,w108,w3],[w29,w99,w0,w1,w2,w3],[w217,w0,w1,w2,w718,w4],[w217,w578,w0,w1,w2,w4],[w0,w1,w669,w2,w4,w3],[w0,w1,w375,w2,w6,w4],[w0,w621,w1,w2,w4,w3],[w0,w358,w1,w2,w6,w4],[w18,w0,w1,w2,w4,w249],[w0,w1,w377,w2,w6],[w0,w613,w1,w2,w6,w4],[w35,w1,w2,w711,w4,w3],[w0,w369,w2,w4,w3],[w0,w50,w12,w2,w60,w3],[w0,w50,w382,w4,w3],[w189,w0,w50,w4,w3],[w0,w50,w2,w6,w60],[w0,w50,w2,w4,w158],[w0,w50,w2,w4,w250],[w50,w2,w101,w4,w3],[w35,w50,w2,w4,w3],[w0,w50,w12,w2,w6,w4],[w0,w50,w2,w4,w768],[w0,w653,w2,w4,w3],[w0,w50,w2,w4,w306],[w13,w0,w50,w2,w6,w4],[w0,w50,w2,w6,w4,w34],[w29,w0,w50,w2,w6,w4],[w0,w368,w2,w88,w4,w3],[w0,w1,w289,w2,w60,w3],[w0,w1,w2,w88,w6,w60],[w0,w1,w2,w88,w4,w158],[w0,w1,w2,w88,w4,w250],[w0,w1,w88,w6,w4,w34],[w29,w0,w1,w88,w6,w4],[w1,w2,w101,w51,w3],[w0,w1,w2,w135,w51,w3],[w0,w1,w2,w198,w51,w3],[w74,w1,w2,w51,w3],[w0,w652,w2,w51,w3],[w0,w1,w196,w2,w60,w3],[w0,w1,w196,w2,w6,w4],[w0,w1,w679,w2,w6,w4],[w66,w188,w0,w2,w6,w4],[w468,w0,w1,w2,w6,w4],[w13,w62,w0,w12,w2,w3],[w0,w2,w390,w4,w3],[w39,w62,w0,w2,w4,w3],[w62,w49,w0,w2,w4,w3],[w22,w62,w2,w4,w3],[w62,w0,w2,w4,w34,w3],[w29,w62,w0,w2,w4,w3],[w22,w1,w2,w84,w4,w3],[w225,w0,w1,w2,w34,w3],[w13,w0,w1,w2,w297,w3],[w45,w0,w1,w2,w36,w3],[w39,w45,w1,w2,w36,w3],[w22,w534,w1,w2,w4,w3],[w603,w0,w1,w2,w4,w3],[w532,w0,w1,w2,w4,w3],[w191,w560,w0,w2,w4,w3],[w191,w0,w642,w2,w4,w3],[w340,w0,w1,w12,w2,w3],[w93,w1,w12,w2,w60,w3],[w189,w93,w1,w4,w3],[w93,w1,w2,w4,w158],[w39,w149,w1,w2,w4,w3],[w79,w0,w10,w2,w4,w16],[w79,w0,w2,w6,w4,w16],[w79,w0,w2,w17,w4,w3],[w79,w0,w2,w17,w3],[w26,w0,w1,w2,w108,w3],[w209,w1,w2,w4,w3],[w35,w0,w1,w2,w4,w104],[w43,w0,w1,w2,w4,w104],[w0,w1,w2,w175,w3],[w0,w2,w25,w17,w4],[w0,w2,w25,w17],[w39,w0,w1,w2,w25,w4],[w49,w0,w1,w2,w25,w4],[w22,w0,w1,w2,w25,w4],[w0,w1,w2,w25,w175,w4],[w0,w1,w2,w25,w175],[w208,w86,w0,w2,w25,w4],[w208,w0,w1,w2,w237,w4],[w276,w0,w1,w2,w25,w4],[w0,w1,w12,w25,w33,w4],[w0,w1,w2,w237,w33,w4],[w0,w1,w2,w200,w25,w4],[w35,w0,w1,w2,w25,w4],[w43,w0,w1,w2,w25,w4],[w209,w0,w1,w2,w25,w4],[w209,w1,w2,w25,w4],[w28,w26,w0,w2,w4,w16],[w28,w148,w0,w2,w17,w3],[w112,w28,w0,w2,w17,w3],[w28,w0,w1,w2,w36,w3],[w9,w0,w1,w2,w4,w249],[w465,w0,w1,w2,w4,w3],[w85,w56,w2,w4,w3],[w0,w56,w2,w33,w4,w3],[w14,w0,w56,w10,w2,w4],[w14,w0,w56,w2,w6],[w320,w0,w1,w10,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5_5 : LevelN true s13_T 5 s13_d_5_5 := levelStep_fast (nl := 128) (nx := s13_x_4) (decHints s13_P 304 [12918786311938380100,4906027149733647432,1086195644924236105,4733561655709062139,14288026188528091361,224689803533284963,16438970468201083108,17077668771029864385,14920775489700052551,6981033470296903480,18167541989995245592,135964297979170146,4340976386908095280,8012860386082298352,9811637164302402500,3968135841149564732,13615443180760118899,109928500172022076,12757127439889593336,1048030270906452472,1779069207225403039,3238111630651877552,7322760457622031105,4592822614124590758,4934239043744369742,18401436081466926841,17981629107117200588,18203426104196767522,3]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_6 : List (List Nat) := [[w39,w1,w56,w2,w4,w3],[w321,w0,w1,w2,w4,w3],[w9,w0,w1,w56,w2,w6],[w0,w1,w2,w384,w6,w4],[w0,w23,w2,w134,w4,w3],[w85,w0,w23,w2,w6],[w0,w23,w12,w33,w4,w3],[w13,w0,w23,w33,w4,w3],[w0,w23,w10,w2,w33,w4],[w0,w23,w2,w33,w6,w4],[w0,w23,w2,w33,w6],[w22,w14,w0,w23,w2,w6],[w14,w0,w23,w2,w6,w34],[w29,w14,w0,w23,w2,w6],[w0,w23,w1,w2,w36,w3],[w49,w0,w23,w1,w2,w6],[w0,w1,w2,w736,w4,w3],[w0,w1,w2,w400,w6,w4],[w338,w0,w1,w12,w2,w3],[w122,w1,w2,w6,w4,w38],[w0,w1,w2,w706,w3],[w0,w1,w2,w712,w4,w3],[w35,w0,w1,w2,w17,w3],[w190,w0,w1,w2,w60,w3],[w190,w0,w1,w2,w6,w4],[w545,w0,w1,w2,w4,w3],[w43,w0,w1,w2,w17,w3],[w0,w1,w2,w47,w17],[w0,w1,w10,w2,w36,w16],[w39,w31,w0,w2,w4,w16],[w39,w143,w0,w1,w2,w4],[w31,w26,w0,w2,w4,w16],[w26,w143,w0,w1,w2,w4],[w26,w70,w0,w1,w2,w4],[w0,w1,w2,w705,w3],[w0,w1,w232,w2,w60,w3],[w70,w0,w1,w2,w6,w60],[w70,w0,w1,w2,w4,w158],[w70,w0,w1,w2,w4,w250],[w70,w0,w1,w6,w4,w34],[w29,w70,w0,w1,w6,w4],[w29,w70,w0,w1,w4],[w0,w1,w80,w6,w4,w16],[w75,w0,w1,w6,w4,w16],[w1,w2,w396,w17,w4,w3],[w128,w1,w2,w17,w4,w3],[w0,w1,w153,w2,w137,w3],[w0,w1,w682,w17,w3],[w473,w0,w1,w17,w3],[w216,w0,w1,w153,w2,w3],[w253,w216,w0,w1,w2,w3],[w1,w2,w396,w17,w3],[w128,w0,w1,w2,w17,w3],[w128,w1,w2,w17,w3],[w602,w0,w1,w2,w17,w3],[w601,w0,w1,w2,w17,w3],[w351,w0,w1,w2,w17,w3],[w0,w1,w2,w703,w3],[w0,w1,w2,w726,w4,w3],[w0,w1,w2,w134,w6,w4],[w345,w0,w1,w12,w2,w3],[w85,w1,w12,w2,w60,w3],[w85,w1,w2,w4,w158],[w0,w1,w2,w729,w4,w3],[w85,w1,w2,w6,w4,w38],[w140,w85,w0,w2,w6,w4],[w0,w1,w12,w33,w60,w3],[w0,w1,w382,w33,w4,w3],[w0,w1,w2,w200,w60,w3],[w0,w1,w2,w697,w4,w3],[w0,w1,w2,w33,w6,w60],[w0,w1,w2,w33,w4,w158],[w0,w1,w681,w33,w4,w3],[w0,w1,w2,w696,w4,w3],[w0,w1,w2,w33,w4,w250],[w0,w1,w12,w33,w6,w4],[w0,w1,w2,w33,w4,w306],[w13,w0,w1,w33,w6,w4],[w26,w0,w1,w2,w33,w4],[w0,w1,w2,w33,w4,w761],[w140,w0,w2,w33,w6,w4],[w420,w0,w1,w2,w33,w4],[w0,w1,w2,w293,w6,w4],[w14,w0,w1,w10,w2,w36],[w39,w31,w14,w0,w2,w4],[w0,w655,w1,w2,w6,w4],[w14,w0,w1,w80,w6,w4],[w75,w14,w0,w1,w6,w4],[w500,w0,w1,w2,w6,w4],[w278,w1,w2,w101,w4,w3],[w0,w1,w2,w156,w4,w179],[w35,w0,w1,w2,w4,w312],[w35,w0,w1,w2,w155,w4],[w35,w0,w2,w753,w4,w3],[w435,w35,w0,w2,w4,w3],[w0,w1,w2,w156,w4,w27],[w278,w1,w12,w2,w60,w3],[w0,w1,w12,w155,w33,w4],[w74,w1,w2,w60,w3],[w74,w647,w1,w2,w4,w3],[w74,w1,w2,w36,w3],[w74,w23,w1,w2,w4,w3],[w337,w0,w1,w12,w2,w3],[w597,w1,w2,w4,w3],[w0,w1,w2,w719,w4,w3],[w279,w100,w1,w2,w4,w3],[w0,w619,w1,w2,w4,w3],[w587,w0,w1,w2,w4,w3],[w0,w100,w1,w52,w2,w3],[w43,w0,w1,w2,w4,w311],[w43,w0,w1,w2,w238,w4],[w546,w0,w1,w2,w4,w3],[w0,w643,w2,w4,w3],[w0,w1,w2,w690,w4],[w0,w284,w1,w52,w2,w3],[w37,w121,w0,w1,w4,w3],[w13,w0,w1,w2,w36,w3],[w0,w1,w2,w47,w36,w3],[w0,w1,w2,w36,w109,w3],[w0,w2,w301,w48,w4,w3],[w26,w0,w1,w2,w301,w3],[w39,w0,w2,w48,w248,w3],[w39,w31,w0,w2,w248,w3],[w39,w0,w2,w36,w48,w3],[w39,w31,w0,w2,w36,w3],[w0,w2,w36,w48,w4,w3],[w31,w0,w2,w36,w4,w3],[w26,w0,w1,w2,w36,w3],[w0,w2,w36,w48,w3],[w31,w0,w1,w2,w36,w3],[w31,w0,w2,w36,w3],[w207,w0,w1,w2,w36,w3],[w9,w0,w1,w2,w36,w3],[w0,w1,w10,w36,w69,w3],[w39,w31,w0,w2,w25,w4],[w0,w365,w1,w2,w36,w3],[w1,w2,w36,w60,w3],[w0,w644,w1,w2,w36,w3],[w119,w0,w1,w2,w36,w3],[w0,w1,w2,w71,w36,w3],[w39,w1,w2,w4,w158],[w39,w1,w2,w4,w38,w3],[w22,w31,w0,w2,w4,w3],[w31,w0,w2,w4,w34,w3],[w22,w26,w0,w1,w2,w3],[w449,w129,w0,w1,w2,w4],[w427,w129,w0,w1,w2,w4],[w326,w129,w0,w1,w2,w4],[w474,w0,w1,w2,w4,w3],[w75,w0,w1,w10,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5_6 : LevelN true s13_T 5 s13_d_5_6 := levelStep_fast (nl := 128) (nx := s13_x_4) (decHints s13_P 262 [18056047717027807311,17600682568856334201,4883105340868142198,9727158474040528657,7052952074938190322,13534473231753341110,17514986104547281688,8143392198889772268,10876443049799709583,8340911810228240607,7353938476777046852,8045384067203068239,2538122666882603314,7562415109686401399,18045713699341530127,3994450921490868165,255299331845144580,10037546040989518000,1846222547028850865,476071714665269426,16362483326163623835,11928447009534185648,11499659346122705573,13406753921077057273,17718402011575096757,11244908640906294276,8001549610665054020,12811]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_7 : List (List Nat) := [[w0,w1,w2,w688,w4,w3],[w121,w0,w1,w10,w4,w3],[w471,w0,w1,w4,w34,w3],[w94,w1,w2,w6,w4,w38],[w535,w0,w1,w2,w6,w4],[w0,w1,w80,w6,w4,w27],[w75,w0,w1,w6,w4,w27],[w168,w0,w2,w6,w4,w27],[w0,w615,w1,w2,w6,w4],[w1,w2,w246,w6,w4,w27],[w74,w1,w2,w6,w4,w27],[w188,w0,w2,w6,w4,w27],[w329,w0,w1,w2,w6,w4],[w29,w37,w0,w1,w4,w27],[w280,w1,w2,w4,w407,w3],[w75,w0,w1,w81,w4,w3],[w205,w336,w1,w2,w4,w3],[w326,w9,w0,w1,w2,w4],[w0,w107,w1,w2,w89,w3],[w277,w0,w1,w2,w4,w3],[w277,w1,w2,w4,w3],[w49,w0,w286,w2,w4,w3],[w37,w166,w0,w2,w4,w3],[w9,w166,w0,w2,w6,w4],[w9,w220,w0,w1,w2,w6],[w9,w121,w0,w1,w4,w3],[w0,w1,w52,w2,w38,w3],[w9,w171,w0,w1,w4,w3],[w0,w1,w381,w2,w6,w4],[w29,w9,w0,w1,w4,w38],[w9,w0,w1,w80,w6,w4],[w75,w9,w0,w1,w6,w4],[w29,w9,w0,w1,w4,w34],[w9,w121,w0,w1,w6,w4],[w29,w329,w0,w1,w6,w4],[w9,w171,w0,w1,w6,w4],[w1,w2,w135,w4,w38,w3],[w268,w1,w2,w4,w3],[w531,w0,w1,w2,w4,w3],[w0,w612,w1,w2,w4,w3],[w74,w1,w2,w4,w38,w3],[w261,w0,w1,w2,w4,w3],[w75,w0,w1,w44,w4,w3],[w121,w1,w2,w4,w38,w3],[w0,w1,w80,w4,w34,w3],[w171,w1,w2,w4,w38,w3],[w29,w75,w0,w1,w4,w3],[w0,w1,w383,w2,w4,w3],[w37,w0,w1,w80,w4,w3],[w0,w80,w745,w6,w4,w3],[w464,w0,w80,w6,w4,w3],[w0,w1,w80,w4,w767,w3],[w497,w0,w1,w80,w4,w3],[w259,w0,w1,w80,w6,w3],[w0,w1,w80,w6,w4,w117],[w475,w0,w1,w80,w6,w4],[w75,w0,w1,w154,w6,w3],[w472,w75,w0,w1,w6,w4],[w138,w75,w0,w1,w6,w4],[w75,w0,w1,w154,w3],[w75,w0,w1,w687,w4,w3],[w29,w0,w1,w198,w4,w3],[w0,w1,w290,w4,w34,w3],[w22,w146,w1,w2,w51,w3],[w22,w268,w1,w2,w4,w3],[w22,w168,w2,w4,w3],[w22,w1,w2,w298,w4,w3],[w22,w188,w0,w2,w4,w3],[w168,w0,w2,w4,w34,w3],[w29,w168,w0,w2,w4,w3],[w1,w2,w246,w4,w34,w3],[w74,w1,w2,w36,w6,w3],[w74,w1,w2,w4,w34,w3],[w188,w0,w2,w4,w34,w3],[w212,w0,w1,w2,w4,w3],[w121,w0,w1,w44,w4,w3],[w212,w0,w1,w4,w34,w3],[w212,w0,w1,w4,w3],[w37,w171,w0,w1,w4,w3],[w29,w212,w0,w1,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5_7 : LevelN true s13_T 5 s13_d_5_7 := levelStep_fast (nl := 128) (nx := s13_x_4) (decHints s13_P 74 [1007892483485575664,4901002771978858956,2391373062520321311,64216932345041629,167481068336969423,1004970948837182527,16288690797344006938,18203472715664584752,28342068947055289]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5 : List (List Nat) := (((s13_d_5_0 ++ s13_d_5_1) ++ (s13_d_5_2 ++ s13_d_5_3)) ++ ((s13_d_5_4 ++ s13_d_5_5) ++ (s13_d_5_6 ++ s13_d_5_7)))
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := (LevelN_append (LevelN_append (LevelN_append s13_l_5_0 s13_l_5_1) (LevelN_append s13_l_5_2 s13_l_5_3)) (LevelN_append (LevelN_append s13_l_5_4 s13_l_5_5) (LevelN_append s13_l_5_6 s13_l_5_7)))
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 1130 = s13_d_5.length := by decide +kernel
def s13_d_6_0 : List (List Nat) := [[w0,w57,w2,w65,w4,w3],[w8,w0,w1,w2,w65,w4,w3],[w8,w0,w1,w65,w4,w3],[w5,w0,w1,w65,w4,w3],[w93,w0,w1,w2,w65,w4,w3],[w15,w0,w1,w2,w65,w4,w3],[w18,w0,w1,w2,w65,w4,w3],[w86,w0,w2,w65,w4,w3],[w0,w2,w65,w4,w3,w16],[w0,w1,w12,w2,w65,w4,w3],[w0,w1,w10,w2,w65,w4,w3],[w0,w1,w2,w389,w65,w4,w3],[w0,w1,w2,w389,w4,w3],[w428,w0,w1,w2,w4,w3],[w0,w1,w2,w245,w65,w4,w3],[w0,w1,w2,w245,w4,w3],[w318,w0,w1,w2,w4,w3],[w0,w1,w2,w65,w6,w4,w3],[w572,w0,w1,w2,w4,w3],[w349,w0,w1,w2,w4,w3],[w5,w167,w0,w1,w4,w3],[w167,w15,w0,w1,w2,w4,w3],[w167,w18,w0,w1,w2,w4,w3],[w167,w0,w1,w2,w6,w4,w3],[w555,w0,w1,w2,w4,w3],[w97,w15,w0,w1,w2,w3],[w97,w0,w1,w12,w2,w3],[w97,w0,w1,w10,w2,w4,w3],[w9,w97,w0,w1,w2,w4,w3],[w97,w0,w1,w2,w6,w3],[w0,w1,w2,w300,w4,w3],[w564,w0,w1,w2,w4,w3],[w98,w8,w0,w1,w2,w4,w3],[w5,w98,w0,w1,w2,w4,w3],[w98,w15,w0,w1,w2,w4,w3],[w98,w18,w0,w1,w2,w4],[w98,w0,w1,w12,w2,w4,w3],[w13,w98,w0,w1,w2,w4,w3],[w98,w0,w1,w10,w2,w4],[w98,w0,w1,w2,w6,w4],[w547,w0,w2,w4,w3],[w54,w19,w0,w1,w2,w4,w3],[w19,w8,w0,w2,w4,w3,w16],[w19,w8,w0,w1,w10,w4,w3],[w9,w19,w8,w0,w1,w4,w3],[w19,w0,w1,w2,w7,w3],[w19,w0,w1,w2,w24,w4,w3],[w5,w19,w0,w2,w4,w3,w16],[w5,w19,w0,w1,w10,w4,w3],[w5,w9,w19,w0,w1,w4,w3],[w19,w15,w0,w2,w4,w3,w16],[w19,w0,w1,w2,w55,w4,w3],[w87,w19,w0,w1,w2,w4,w3],[w78,w0,w2,w4,w3],[w19,w0,w12,w2,w4,w3,w16],[w13,w19,w0,w2,w4,w3,w16],[w19,w0,w10,w2,w4,w16],[w19,w0,w2,w6,w4,w16],[w19,w0,w2,w17,w4,w3],[w19,w0,w2,w17,w3],[w0,w1,w12,w2,w244,w4,w3],[w0,w1,w2,w244,w4,w3],[w13,w19,w0,w1,w12,w2,w3],[w19,w0,w1,w44,w2,w4,w3],[w61,w19,w0,w1,w2,w4,w3],[w574,w0,w1,w2,w4,w3],[w13,w19,w100,w1,w2,w4,w3],[w13,w19,w43,w1,w2,w4,w3],[w19,w43,w1,w2,w4,w3],[w37,w19,w0,w1,w2,w4,w3],[w19,w0,w1,w2,w47,w4,w3],[w0,w1,w10,w2,w177,w4,w3],[w0,w1,w2,w177,w4,w3],[w26,w19,w0,w1,w2,w4,w3],[w9,w19,w0,w1,w10,w2,w4],[w275,w0,w1,w2,w4,w3],[w19,w0,w1,w52,w2,w4,w3],[w9,w19,w0,w1,w2,w6,w4],[w0,w1,w2,w6,w4,w406,w3],[w0,w1,w2,w4,w406,w3],[w19,w1,w2,w6,w4,w38,w3],[w22,w19,w1,w2,w6,w4,w3],[w22,w19,w1,w2,w4,w3],[w19,w0,w1,w2,w4,w34,w3],[w29,w19,w0,w1,w2,w4,w3],[w214,w8,w0,w1,w2,w4,w3],[w214,w0,w1,w2,w4,w3],[w164,w8,w0,w1,w2,w4,w3],[w0,w1,w374,w2,w4,w3],[w0,w1,w57,w2,w7,w3],[w0,w57,w2,w25,w4],[w28,w0,w231,w2,w4,w3],[w28,w0,w57,w12,w2,w4,w3],[w480,w0,w1,w2,w4,w3],[w13,w0,w1,w288,w4,w3],[w466,w0,w1,w2,w4,w3],[w164,w0,w1,w2,w292,w4,w3],[w0,w1,w2,w292,w4,w3],[w164,w0,w1,w12,w2,w4,w3],[w164,w0,w1,w12,w4,w3],[w164,w13,w0,w1,w4,w3],[w13,w0,w1,w231,w2,w3],[w35,w1,w57,w12,w2,w4,w3],[w35,w1,w57,w2,w4,w3],[w142,w0,w57,w12,w2,w4,w3],[w322,w0,w1,w12,w2,w4,w3],[w322,w0,w1,w2,w4,w3],[w0,w1,w665,w2,w4,w3],[w0,w1,w12,w2,w199,w4,w3],[w141,w0,w1,w2,w199,w4,w3],[w0,w1,w2,w693,w4,w3],[w493,w0,w1,w2,w4,w3],[w0,w1,w2,w754,w4,w3],[w0,w1,w287,w12,w2,w3],[w92,w0,w1,w2,w7,w3],[w0,w1,w12,w2,w694,w4,w3],[w92,w1,w12,w2,w101,w4,w3],[w35,w92,w1,w12,w2,w4,w3],[w35,w92,w1,w2,w4,w3],[w8,w0,w1,w2,w76,w4,w3],[w18,w0,w1,w2,w76,w4,w3],[w0,w1,w12,w2,w76,w4,w3],[w0,w1,w12,w76,w4,w3],[w13,w0,w1,w76,w4,w3],[w0,w1,w10,w2,w76,w4,w3],[w0,w1,w10,w76,w4,w3],[w9,w0,w1,w76,w4,w3],[w0,w1,w2,w239,w76,w4,w3],[w0,w1,w2,w239,w4,w3],[w455,w0,w1,w2,w4,w3],[w0,w1,w2,w386,w76,w4,w3],[w0,w1,w2,w386,w4,w3],[w458,w0,w1,w2,w4,w3],[w0,w1,w2,w76,w6,w4,w3],[w18,w0,w123,w1,w2,w4,w3],[w334,w0,w1,w2,w4,w3],[w517,w0,w1,w2,w4,w3],[w13,w0,w123,w1,w4,w3],[w9,w0,w123,w1,w4,w3],[w0,w123,w1,w2,w6,w4,w3],[w0,w636,w1,w2,w4,w3],[w0,w124,w2,w42,w4,w3],[w14,w0,w124,w2,w4,w3],[w0,w124,w1,w10,w2,w4,w3],[w9,w0,w124,w1,w2,w4,w3],[w8,w0,w111,w1,w2,w4,w3],[w5,w0,w111,w1,w2,w4,w3],[w0,w1,w2,w401,w4,w3],[w505,w0,w1,w2,w4,w3],[w0,w111,w1,w12,w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6_0 : LevelN true s13_T 6 s13_d_6_0 := levelStep_fast (nl := 1130) (nx := s13_x_5) (decHints s13_P 2069 [231372899023845344,4643761512865869872,3696895643460038900,3681115727506309888,3531702971342533088,1388093856828883313,2162030676250075137,4044071605731812067,1347424227871112239,74793196162659107,13899021482467361,5048878290846155027,6913305486508098019,7163562352464367633,86591102798332214,4188926202780659728,11976024935674932278,7867572150511833584,4789473826300659,6003703146696738,1033332435502240001,306491408987279967,5861738526569092176,6919241199007457071,5216632162204344337,2594108579499771934,208347833550507556,13043537589013901856,2279369463288172303,17600370813285436971,9294026934289232936,3615018290016554766,3112984668547515531,3613733201881960243,4612859716758081539,4900216038663454992,1441435507598995846,438361542387765823,16146531681025400629,3743617258992435477,6165241571270778948,6980952320447132438,4559027203389534304,16259699011111404018,1594978093513543554,14736200262956238408,2170928397292008977,4571699048537458145,8133387640273145620,3675490856823158613,5075802169877410850,1196735893033133407,12175499545292450576,18239444297700168689,17352928050036490184,1427693935511131029,13429470211194946864,79015884505209080,74325682614715376,16276555656499367681,2256568296593798642,2449499827089465119,17432083868100399903,9511355099427332065,17374477447195492575,215926045939126197,12687007971825031185,17909794926751583163,10101517360297939249,11021400981757283532,17960347591434160377,17469361736940132614,4904014820715913526,184242449316577537,698914878784538626,466702052659629552,5042343859971026964,5766017234397827073,11187794744942289174,1027720258112270387,3503522126788355089,102094074680448000,7868074212101381727,1153204508414762987,2213192518855229805,27091016935665680,9510101648358181635,76562362164904247,8617065385104123343,4544310121020291903,1300625909643616619,5836948689133830433,2951548805349118803,17744204852579295734,1014508366046676536,17502274520988520772,3887729063760028691,17439464910547185712,13341436660463058,1593750764321262341,13020509811093135457,3521835800027206916,12836122475039163136,3619837616597381682,2603537032860513294,17320809131193770207,1365119681095991420,3314981425761510275,1382904175613983217,10420981962308529,6201793481615085826,5919474088548499982,2531587109303738894,2450523552998383891,7076034761917730832,2526838250369394193,3535329204128194662,7143360882520622642,4679255565899346402,17449424372406309423,4682001796868023491,5787740161845960229,2306407127935234592,154020561110310914,2306408296486014978,3084709283982749974,6995779290513186307,2163435568873215456,1311129194221527125,1463176514729292054,3918734428321442830,4157837529509147172,5990239622964241186,5827761543919782320,16461189167314109504,1554676319767183600,2531586069921734675,2368946184359048559,3522433037062254594,16934291427988419472,1228977607282365232,5959205632154349059,3612733711565533491,144733182600806914,16144885279651930930,3895950343519928880,1589776188351644336,11684082362667438176,11682587027106169059,11472198113710977891,3555049270841832294,2306142213855315345,14925181100926313730,2738487645171614508,9570657448121714,8071054516867321637,17371882458706145285,7047274036240680822,2451682369622443253,10711606882533648,12682435654266978372,8901074084339350407,6379277193752479672,13897878441810892530,6989922064983859763,18227785606511014223,11471619204186112257,10091986304670839337,172600579699310617,1535070330897]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_1 : List (List Nat) := [[w13,w0,w111,w1,w2,w4,w3],[w0,w111,w1,w10,w2,w4],[w0,w111,w1,w2,w6,w4],[w8,w0,w1,w374,w2,w4,w3],[w5,w20,w8,w1,w2,w4,w3],[w20,w8,w0,w46,w2,w4,w3],[w20,w170,w0,w1,w2,w4,w3],[w20,w54,w0,w1,w2,w4,w3],[w20,w8,w18,w1,w2,w4,w3],[w20,w8,w0,w2,w42,w4,w3],[w14,w20,w8,w0,w2,w4,w3],[w20,w8,w0,w1,w10,w4,w3],[w9,w20,w8,w0,w1,w4,w3],[w5,w214,w0,w1,w2,w4,w3],[w5,w20,w0,w1,w2,w7,w3],[w20,w0,w1,w2,w7,w3],[w67,w20,w0,w1,w2,w4,w3],[w20,w0,w1,w2,w24,w4,w3],[w5,w20,w0,w2,w42,w4,w3],[w5,w14,w20,w0,w2,w4,w3],[w5,w20,w0,w1,w10,w4,w3],[w5,w9,w20,w0,w1,w4,w3],[w20,w93,w0,w2,w4,w3],[w20,w0,w12,w2,w42,w4,w3],[w13,w20,w0,w2,w42,w4,w3],[w20,w85,w0,w2,w4,w3],[w20,w0,w2,w33,w4,w3],[w14,w20,w0,w12,w2,w4,w3],[w13,w14,w20,w0,w2,w4,w3],[w14,w20,w0,w10,w2,w4],[w14,w20,w0,w2,w6,w4],[w0,w1,w12,w2,w385,w4,w3],[w0,w1,w2,w385,w4,w3],[w20,w0,w12,w2,w178,w4,w3],[w13,w20,w0,w1,w12,w2,w3],[w20,w0,w1,w44,w2,w4,w3],[w61,w20,w0,w1,w2,w4,w3],[w516,w0,w1,w2,w4,w3],[w13,w20,w43,w1,w2,w4,w3],[w20,w43,w1,w2,w4,w3],[w37,w20,w0,w1,w2,w4,w3],[w20,w0,w1,w2,w47,w4,w3],[w0,w1,w10,w2,w295,w4,w3],[w0,w1,w2,w295,w4,w3],[w39,w20,w0,w1,w2,w4,w3],[w26,w20,w0,w1,w2,w4,w3],[w9,w20,w0,w1,w10,w2,w4],[w335,w0,w1,w2,w4,w3],[w20,w49,w0,w1,w2,w4,w3],[w20,w0,w1,w52,w2,w4,w3],[w9,w20,w0,w1,w2,w6,w4],[w0,w1,w2,w6,w4,w307,w3],[w0,w1,w2,w4,w307,w3],[w22,w20,w1,w2,w6,w4,w3],[w22,w20,w1,w2,w4,w3],[w20,w0,w1,w2,w4,w34,w3],[w29,w20,w0,w1,w2,w4,w3],[w8,w0,w1,w2,w7,w3],[w8,w0,w1,w2,w24,w4,w3],[w5,w0,w46,w2,w4,w3],[w5,w32,w0,w2,w4,w3],[w5,w54,w0,w1,w2,w4,w3],[w5,w8,w1,w21,w4,w3],[w5,w45,w8,w1,w2,w4,w3],[w5,w9,w8,w0,w1,w4,w3],[w5,w8,w1,w2,w41,w3],[w5,w8,w1,w2,w7,w3],[w5,w8,w1,w2,w24,w4,w3],[w5,w8,w23,w1,w2,w4,w3],[w5,w8,w64,w1,w2,w4,w3],[w5,w13,w8,w1,w4,w3],[w5,w9,w8,w1,w4,w3],[w5,w8,w1,w2,w6,w4,w3],[w5,w0,w1,w2,w7,w3],[w0,w1,w2,w7,w3],[w67,w0,w1,w2,w4,w3],[w5,w0,w1,w2,w24,w4,w3],[w0,w1,w2,w24,w4,w3],[w5,w0,w1,w10,w4,w3],[w5,w9,w0,w1,w4,w3],[w32,w0,w46,w2,w4,w3],[w40,w0,w1,w46,w2,w4,w3],[w8,w0,w23,w46,w2,w4,w3],[w8,w0,w1,w152,w2,w4,w3],[w13,w8,w0,w1,w46,w4,w3],[w40,w0,w46,w2,w4,w3],[w54,w0,w46,w2,w4,w3],[w8,w0,w46,w21,w4,w3],[w45,w8,w0,w46,w2,w4,w3],[w8,w0,w152,w46,w2,w4,w3],[w13,w8,w0,w46,w4,w3],[w9,w8,w0,w46,w4,w3],[w8,w0,w46,w2,w6,w4,w3],[w0,w46,w2,w21,w4,w3],[w15,w0,w46,w2,w4,w3],[w11,w0,w46,w2,w4,w3],[w13,w0,w46,w2,w4,w3],[w8,w0,w193,w1,w2,w4,w3],[w8,w0,w285,w1,w2,w4,w3],[w32,w40,w0,w1,w2,w4,w3],[w32,w54,w0,w1,w2,w4,w3],[w86,w32,w8,w0,w2,w4,w3],[w14,w32,w8,w0,w2,w4,w3],[w13,w32,w8,w0,w1,w4,w3],[w9,w32,w8,w0,w1,w4,w3],[w32,w8,w0,w193,w2,w4,w3],[w32,w8,w0,w285,w2,w4,w3],[w32,w40,w0,w2,w4,w3],[w32,w0,w2,w4,w3,w117],[w32,w54,w0,w2,w4,w3],[w13,w32,w8,w0,w4,w3],[w9,w32,w8,w0,w4,w3],[w32,w8,w0,w2,w6,w4,w3],[w32,w15,w0,w2,w4,w3],[w32,w18,w0,w2,w4,w3],[w66,w32,w0,w2,w4,w3],[w13,w32,w0,w2,w4,w3],[w32,w0,w2,w4,w3,w27],[w9,w32,w0,w2,w4,w3],[w32,w0,w2,w6,w4,w3],[w68,w32,w0,w2,w4,w3],[w8,w0,w106,w1,w4,w3],[w0,w106,w1,w2,w4,w3],[w222,w0,w1,w2,w4,w3],[w11,w169,w0,w1,w2,w3],[w169,w0,w64,w1,w2,w4,w3],[w14,w169,w0,w1,w2,w4,w3],[w219,w8,w0,w1,w2,w4,w3],[w40,w0,w1,w2,w4,w3,w117],[w40,w54,w0,w1,w2,w4,w3],[w9,w40,w8,w0,w1,w4,w3],[w40,w8,w0,w1,w2,w6,w3],[w510,w40,w0,w1,w2,w4,w3],[w479,w40,w0,w1,w2,w4,w3],[w219,w40,w0,w1,w2,w4,w3],[w219,w0,w1,w2,w4,w3],[w411,w40,w0,w1,w2,w4,w3],[w589,w0,w1,w2,w4,w3],[w40,w15,w0,w1,w2,w3],[w40,w0,w1,w2,w42,w4,w3],[w28,w40,w0,w1,w2,w4,w3],[w40,w0,w64,w1,w2,w4,w3],[w40,w0,w1,w2,w4,w3,w16],[w72,w40,w0,w1,w2,w4,w3],[w14,w40,w0,w1,w2,w4,w3],[w40,w0,w1,w2,w4,w3,w27],[w9,w40,w0,w1,w2,w4,w3],[w40,w0,w1,w2,w6,w3],[w39,w0,w1,w2,w4,w3],[w541,w0,w1,w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6_1 : LevelN true s13_T 6 s13_d_6_1 := levelStep_fast (nl := 1130) (nx := s13_x_5) (decHints s13_P 1924 [1296176114386953107,1226669074648412256,13897845812917965222,6994096879044665448,3604376000606617823,16214773982297239566,3149972276821033008,11466235035983549687,12840397927657107546,3296880310542607397,11188237957294074479,58792128062406879,21315064068530219,18162445874356036856,14928108720677173745,90318356245170687,9606179380645662209,1009105743680307211,1445097259425337364,12975300379275223360,7858207202275855176,16069125542671536351,17712902631658035408,18145248204942148057,16937510343147577121,15050781567332847632,1281832027098836668,17589757780989705631,10290970468752133389,15706741992967425038,144819846198124767,1594276475736952866,2165651235141641569,85020769143582544,10622317418188191,1252563784371802370,1018730724040278198,1005093458833104657,5624415406372286637,423583559274398963,16077484239492180662,5787898147420966096,3107114387258651312,10876798797309083947,794851108190564358,12952597768074889583,14971034039017386,16203671152557621364,17575099549163549224,8475616856252063245,8572213906605399809,4476895852100558943,6901784090531315744,144152575796319059,3441331924096171362,18229654283360560884,413783543128125488,3678893311942160897,3201948575605846852,4584469673411748930,17704284205749515043,6209057633036269270,13792639819206731,1427093474402432051,16155877805778088801,5507636571936972881,6075602531574144839,3474104486124863087,4823390730277900293,8033328827905126144,3522631789918244733,3509222486006051363,4839948218171867972,17356647217776768052,3684510766308798552,3329620505055679778,6127131347688249141,3513702857360799475,3621950672076944719,2175874422320280130,2465355325301277595,302880569983087451,7138473900171472913,373886791025926468,86430822723240965,6654443604668723969,3845039670308183055,14373976533897232,1176248930608192563,6043936322755772496,5437897861713556192,17298607716800226549,2643349123088134173,4620118379762266144,1226105214375687759,5773035159693747460,509192631794464084,7302415569784169745,288353650039906391,649045335255548383,135032444378920206,8427730260293852661,5332788987347416331,1492152613650497623,6701883291545334961,7707716518417467638,5836717896631341059,1228990187397249008,306351513193887099,288516270700364062,4612618079402177550,3834077392248451344,17871320240367154446,5406027417871507485,4674769338700418054,9584987145245229131,17636470768048276811,2159558864057355108,8861030958671216880,22238581601878092,5828911463973016836,1029266512276654837,362291637157580864,4977004752830166277,20177639057675591,6072355622550000900,3410632639476997621,3539254556022337717,17677953823994283381,1287837594589026278,16087172297877716825,4891051160991913489,1031121179983630160,4992822787715555392,1287752434755690526,16465411289058123275,9242527745626414576,9012229581981090824,16221391175399342263,16221390830463289093,2440809237798285541,8358751601151002432,17677953823757377013,9259525224168519142,2440762173153346606,2440934634160250706,18146359082108785,1041537078098491220,2458408287986538308,135760092061639136,1297336034792723742,4914023104427136545,2469138225952880213,1779204431866371572,7210684561984909333,7084758098184708625,8609864468465467922,2158729106562559247,134858465551179586,5121739574988636238,5147670449462968372,19163533638354462,5063472413393555716,1019258548981391396,17302875599971291172,2160357690635579943,4690585942062272706,1476941001459759439,17442819564362566420,2774031721072577890,5705569333437094018,6134579949485794553,15294473116504359184,288307403258462271,5828802925583028241,1125]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_2 : List (List Nat) := [[w54,w0,w1,w2,w4,w3],[w170,w0,w23,w1,w2,w4,w3],[w13,w8,w0,w1,w4,w3,w117],[w9,w8,w0,w1,w4,w3],[w8,w0,w1,w2,w6,w4,w117],[w8,w0,w1,w2,w305,w4,w3],[w54,w8,w0,w1,w21,w4,w3],[w13,w54,w8,w0,w1,w4,w3],[w54,w8,w0,w1,w2,w6,w4],[w49,w0,w1,w2,w4,w3],[w350,w0,w1,w2,w4,w3],[w54,w0,w1,w2,w21,w4,w3],[w54,w15,w0,w1,w2,w4,w3],[w11,w54,w0,w1,w2,w4,w3],[w54,w18,w0,w1,w2,w4],[w66,w54,w0,w1,w2,w4],[w28,w54,w0,w1,w2,w4,w3],[w54,w0,w23,w1,w2,w4,w3],[w13,w54,w0,w1,w2,w4,w3],[w54,w0,w1,w2,w6,w4],[w68,w54,w0,w1,w2,w4],[w53,w0,w1,w2,w4,w3],[w8,w18,w1,w2,w21,w4,w3],[w9,w8,w0,w1,w21,w4,w3],[w8,w0,w1,w2,w58,w4,w3],[w53,w8,w0,w1,w4,w3],[w53,w0,w1,w4,w3],[w8,w0,w1,w58,w4,w3],[w53,w1,w2,w21,w4,w3],[w53,w1,w2,w4,w3],[w8,w1,w2,w58,w21,w4,w3],[w8,w1,w2,w21,w6,w4,w3],[w8,w15,w0,w1,w10,w4,w3],[w9,w8,w15,w0,w1,w4,w3],[w11,w8,w0,w1,w12,w3],[w11,w8,w0,w1,w10,w4,w3],[w9,w11,w8,w0,w1,w4,w3],[w11,w8,w0,w1,w2,w6,w3],[w8,w0,w1,w2,w55,w4,w3],[w8,w0,w1,w55,w4,w3],[w8,w18,w0,w1,w10,w4,w3],[w9,w8,w18,w0,w1,w4,w3],[w272,w0,w1,w2,w4,w3],[w113,w8,w0,w1,w4,w3],[w8,w0,w50,w2,w4,w3],[w8,w0,w151,w2,w4,w3],[w8,w0,w1,w88,w4,w3],[w8,w0,w1,w2,w51,w3],[w8,w0,w1,w2,w242,w4,w3],[w0,w1,w2,w242,w4,w3],[w8,w0,w126,w2,w4,w3],[w62,w8,w0,w2,w4,w3],[w8,w0,w1,w2,w84,w4,w3],[w45,w8,w0,w1,w10,w4,w3],[w9,w45,w8,w0,w1,w4,w3],[w8,w0,w23,w2,w42,w4,w3],[w13,w8,w0,w1,w42,w4,w3],[w8,w0,w1,w2,w102,w4,w3],[w0,w620,w1,w2,w4,w3],[w8,w0,w1,w2,w108,w4,w3],[w8,w0,w1,w2,w4,w104],[w8,w0,w1,w2,w25,w4,w3],[w8,w0,w1,w2,w25,w4],[w28,w86,w8,w0,w2,w4,w3],[w28,w13,w8,w0,w1,w4,w3],[w28,w9,w8,w0,w1,w4,w3],[w8,w0,w1,w230,w2,w4,w3],[w0,w1,w230,w2,w4,w3],[w8,w0,w1,w2,w136,w4,w3],[w145,w8,w0,w1,w2,w4,w3],[w14,w8,w0,w23,w2,w4,w3],[w8,w0,w23,w1,w10,w4,w3],[w9,w8,w0,w23,w1,w4,w3],[w8,w0,w23,w1,w2,w6,w3],[w8,w0,w634,w1,w2,w4,w3],[w8,w363,w1,w2,w4,w3],[w274,w8,w1,w2,w4,w3],[w8,w0,w1,w2,w294,w4,w3],[w8,w0,w64,w1,w12,w4,w3],[w13,w8,w0,w64,w1,w4,w3],[w221,w0,w1,w2,w4,w3],[w8,w122,w1,w2,w4,w3],[w339,w8,w1,w2,w4,w3],[w13,w8,w0,w1,w4,w3,w16],[w8,w0,w1,w10,w4,w16],[w70,w8,w0,w1,w4,w3],[w8,w0,w1,w2,w6,w4,w16],[w8,w0,w1,w2,w17,w4,w3],[w8,w0,w1,w2,w17,w3],[w583,w0,w1,w2,w4,w3],[w8,w0,w1,w236,w4,w3],[w8,w0,w1,w2,w203,w4,w3],[w72,w13,w8,w0,w1,w4,w3],[w8,w0,w130,w1,w2,w4,w3],[w0,w130,w1,w2,w4,w3],[w8,w0,w1,w2,w33,w4,w3],[w8,w0,w150,w1,w2,w4,w3],[w14,w8,w0,w1,w12,w4,w3],[w13,w14,w8,w0,w1,w4,w3],[w14,w8,w0,w1,w10,w4],[w14,w8,w0,w1,w2,w6,w4],[w61,w8,w0,w1,w4,w3],[w37,w8,w0,w1,w2,w4,w3],[w13,w8,w0,w1,w4,w3,w27],[w13,w9,w8,w0,w1,w4,w3],[w187,w13,w8,w0,w1,w4,w3],[w182,w13,w8,w0,w1,w4,w3],[w37,w13,w8,w0,w1,w4,w3],[w37,w8,w0,w1,w4,w3],[w204,w13,w8,w0,w1,w4,w3],[w8,w0,w1,w47,w4,w3],[w26,w8,w0,w1,w4,w3],[w8,w0,w1,w10,w6,w4,w3],[w343,w0,w1,w2,w4,w3],[w8,w0,w1,w2,w6,w4,w27],[w8,w0,w1,w2,w81,w4,w3],[w0,w173,w1,w2,w4,w3],[w9,w8,w0,w1,w2,w6,w4],[w9,w0,w173,w1,w4,w3],[w8,w0,w173,w1,w4,w3],[w67,w9,w8,w0,w1,w4,w3],[w161,w9,w8,w0,w1,w4,w3],[w257,w9,w8,w0,w1,w4,w3],[w37,w9,w8,w0,w1,w4,w3],[w8,w0,w1,w52,w4,w3],[w9,w8,w0,w1,w6,w4,w3],[w9,w8,w0,w1,w6,w4],[w68,w9,w8,w0,w1,w4],[w8,w0,w1,w2,w4,w103,w3],[w0,w1,w2,w6,w4,w103,w3],[w0,w1,w2,w4,w103,w3],[w252,w0,w1,w2,w6,w4,w3],[w8,w0,w1,w44,w6,w4,w3],[w8,w0,w1,w2,w4,w34,w3],[w37,w8,w0,w1,w6,w4,w3],[w584,w0,w1,w2,w4,w3],[w8,w0,w1,w291,w4,w3],[w0,w1,w2,w7,w21,w3],[w0,w1,w2,w24,w21,w4,w3],[w5,w0,w1,w10,w21,w4,w3],[w5,w0,w1,w2,w58,w4,w3],[w5,w0,w1,w7,w21,w3],[w5,w0,w1,w24,w21,w4,w3],[w5,w0,w1,w58,w4,w3],[w521,w0,w1,w2,w4,w3],[w0,w50,w2,w21,w4,w3],[w0,w1,w2,w740,w4,w3],[w0,w1,w2,w21,w51,w3],[w93,w1,w2,w21,w4,w3],[w0,w1,w2,w90,w42,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6_2 : LevelN true s13_T 6 s13_d_6_2 := levelStep_fast (nl := 1130) (nx := s13_x_5) (decHints s13_P 1786 [8225262937687736323,12686740963760358485,8628902877821085632,1287773840085430501,1712885329930810708,16105142919390106079,2159334214648735009,16096564456950234259,4626135945725695505,378904905649242337,76631566242296656,11753825828665237778,2465552572320180036,18028436115698221284,5972899508546548509,17430150046360159556,101155551932629789,8225387191980787312,4932047770271998276,5900972620441132538,373241463210002037,1010264295010853550,16172658387423600645,2158318364254346786,17518437615693465043,16088269845528941830,16100634890865741617,2163700203348054081,17429596894171582946,215612314107843613,1121537173288579554,2449995847127130007,12317380304059781600,4908348896611336304,16102449072518061858,5981628037287184193,12318033842575435042,2330966710391010351,2603761460998053362,16094497560313611300,4746512923349076801,10683611114861427148,1287813642788221407,7246542708198874618,1432162347845174272,2163154239416567566,240135598709438242,536235248818589808,1099405298359157811,5148810861897395776,8147825630822793230,8134683414273197056,12974329447904968721,8362643428630142452,13219269156226740703,10232507854765755906,14374335916223266,16168228455943508043,17295147146158284849,16288958754416857117,2157822471532056929,12875881357994221317,2158546611339599348,1307484218045740821,167160031320481832,2545060790558590286,13867656721248692210,4657317916313813510,8349691782422142450,8083969102791696248,7354747728155500400,15289668242703889,17907655796324307020,16068967578669728285,4432982345325528913,16088298169095901663,1608312229195543889,19409542669120591,16193537163156914619,2160526836904305169,16069220101777505173,16119823361010874961,18109501476898802769,17825671226893260061,218507171227223325,1009107728210086659,1446980057505465523,1459170737784042515,217021433639121985,9579175099501643584,17575099122434725666,18318073656763677,16154487141509051409,8072439677648830512,2597392808048293666,6878986159488328159,8242114496521204919,3699554797280756542,5730856591735328279,6346333799182360345,14624656901225641403,14443291907051625975,8149059145274429052,8630290960277092751,1249223832012616416,1237934645077635077,17898858534830339840,10037143128458655047,12760677641320678592,10025705591433924104,17897832097608565008,13022828884164122141,11890585697179278836,16090241642274494645,2158566405603982433,5418757568447859622,14174170305266389324,18258119883117370868,5899615424101856797,6467421367389476044,7052487256352717854,16221388048272842558,8205402438330442207,2818674413183245808,8205317856672575967,29024862615833460,8958494528324176759,818542383967203807,18397731144063459851,2453067049427387933,16086389223803606272,18258119719140768321,8959233188577380125,4789473586475487,17502395901083643921,7133067468302952221,15789657535621525983,17734603321556817906,8143916670899257601,16501488592203407105,17378390266795384688,16535352438957937181,8135037586763619857,1187401091863666432,9358331818979483516,17946579746978591921,11245049235871065373,6325239834654802919,17804215995420100469,12654260595690471319,8996773143775354358,8632646082095467791,16071085867261197358,9358334918345489665,17442763892172419831,73254069929481245,218848851817103601,2398199758769320691,5913551832770220577,17853808367804022447,9358236062733600541,22147956383111115,1249223811358789891,1259933068143785029,3612764462380467968,14035501173086823202,3472604500472103712,3837900984527298837,2157859905429627406,4827438645449548504,1045362456108410256,2671010475138884158,282932942050025502,11443664658740609808,1018341410804537824,2599167145742904871,1009687133325136351,1154680736149790781,8472]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_3 : List (List Nat) := [[w0,w1,w2,w21,w102,w4,w3],[w0,w651,w1,w2,w4,w3],[w0,w1,w114,w2,w21,w4,w3],[w96,w0,w1,w2,w90,w4,w3],[w0,w1,w2,w90,w4,w3,w16],[w0,w1,w2,w58,w4,w16],[w0,w1,w2,w399,w4,w3],[w0,w1,w2,w21,w6,w4,w16],[w0,w1,w2,w21,w17,w4,w3],[w0,w1,w2,w21,w17,w3],[w0,w367,w1,w2,w4,w3],[w0,w150,w1,w2,w21,w4,w3],[w14,w0,w1,w2,w90,w4,w3],[w14,w0,w1,w2,w58,w4],[w14,w0,w1,w2,w21,w6,w4],[w61,w0,w1,w2,w21,w4,w3],[w119,w0,w1,w12,w2,w3],[w0,w1,w12,w2,w58,w4,w3],[w43,w1,w2,w21,w4,w3],[w0,w1,w2,w47,w21,w4,w3],[w13,w0,w1,w2,w90,w3],[w13,w0,w1,w2,w58,w4,w3],[w39,w0,w1,w2,w21,w4,w3],[w0,w2,w21,w48,w4,w3],[w185,w0,w1,w2,w21,w4,w3],[w185,w0,w1,w2,w4,w3],[w26,w0,w1,w2,w21,w4,w3],[w0,w1,w10,w2,w90,w4,w3],[w119,w0,w1,w10,w2,w4,w3],[w94,w1,w2,w21,w4,w3],[w0,w1,w2,w90,w4,w3,w27],[w0,w1,w2,w58,w4,w27],[w0,w1,w2,w55,w4,w3],[w0,w1,w2,w21,w6,w4,w27],[w0,w1,w2,w21,w81,w4,w3],[w0,w1,w2,w95,w4,w3],[w0,w1,w2,w21,w116,w4,w3],[w83,w0,w1,w2,w90,w4,w3],[w49,w0,w1,w2,w21,w4,w3],[w49,w1,w2,w21,w4,w3],[w0,w1,w52,w2,w21,w4,w3],[w9,w0,w1,w2,w90,w4,w3],[w9,w0,w1,w2,w58,w4],[w9,w0,w1,w2,w21,w6,w4],[w68,w9,w0,w1,w2,w21,w4],[w0,w1,w2,w391,w4,w3],[w0,w1,w2,w247,w4,w3],[w317,w0,w1,w2,w4,w3],[w0,w1,w2,w58,w6,w4],[w68,w0,w1,w2,w58,w4],[w0,w1,w2,w58,w4,w3],[w0,w1,w2,w84,w4,w3],[w22,w1,w2,w21,w6,w4,w3],[w22,w1,w2,w21,w4,w3],[w159,w0,w1,w2,w6,w4,w3],[w159,w0,w1,w2,w4,w3],[w0,w1,w2,w739,w4,w3],[w5,w79,w1,w2,w4,w3],[w5,w0,w1,w2,w299,w3],[w5,w0,w1,w2,w4,w410],[w5,w0,w1,w2,w176,w4,w3],[w5,w0,w1,w2,w176,w4],[w183,w0,w125,w2,w4,w3],[w183,w0,w1,w2,w7,w3],[w183,w0,w1,w2,w24,w4,w3],[w183,w5,w0,w1,w10,w4,w3],[w0,w1,w125,w2,w41,w3],[w0,w1,w125,w2,w7,w4,w3],[w0,w1,w125,w2,w7,w3],[w5,w0,w1,w371,w2,w4,w3],[w5,w0,w1,w125,w12,w4,w3],[w5,w93,w1,w2,w4,w3],[w5,w0,w1,w2,w749,w3],[w160,w0,w132,w2,w4,w3],[w160,w0,w1,w2,w41,w3],[w160,w0,w1,w2,w7,w3],[w0,w132,w1,w2,w7,w4,w3],[w0,w132,w1,w2,w7,w3],[w0,w132,w1,w2,w24,w4,w3],[w5,w0,w132,w1,w12,w4,w3],[w5,w0,w132,w1,w10,w4,w3],[w5,w43,w1,w2,w4,w3],[w5,w0,w1,w2,w174,w4,w3],[w77,w0,w1,w2,w7,w3],[w77,w0,w1,w2,w4,w3,w91],[w77,w0,w1,w2,w24,w4,w3],[w77,w5,w0,w1,w10,w4,w3],[w77,w43,w1,w2,w4,w3],[w436,w0,w1,w2,w4,w3],[w77,w0,w1,w2,w4,w3,w771],[w77,w0,w1,w2,w174,w4,w3],[w0,w1,w2,w174,w4,w3],[w77,w0,w64,w1,w2,w4,w3],[w72,w77,w0,w1,w2,w4,w3],[w77,w0,w1,w10,w2,w4,w3],[w83,w77,w0,w1,w2,w4,w3],[w67,w0,w1,w2,w41,w3],[w5,w0,w1,w2,w41,w3,w91],[w0,w1,w2,w41,w3,w91],[w138,w0,w1,w2,w41,w3],[w5,w0,w1,w2,w24,w41,w3],[w0,w1,w2,w24,w41,w3],[w5,w30,w1,w2,w41,w3],[w5,w0,w64,w1,w2,w41,w3],[w72,w5,w0,w1,w2,w41,w3],[w5,w0,w1,w10,w2,w41,w3],[w5,w0,w1,w10,w41,w3],[w83,w5,w0,w1,w2,w41,w3],[w5,w9,w0,w1,w41,w3],[w0,w1,w2,w7,w4,w3,w91],[w0,w1,w2,w7,w24,w4,w3],[w5,w30,w1,w2,w7,w4,w3],[w5,w0,w23,w1,w2,w7,w3],[w5,w0,w1,w12,w2,w7,w3],[w5,w0,w1,w12,w7,w3],[w5,w13,w0,w1,w7,w3],[w5,w0,w1,w10,w7,w4,w3],[w5,w9,w0,w1,w7,w4,w3],[w5,w0,w1,w2,w71,w4,w3],[w5,w0,w1,w2,w7,w6,w3],[w68,w5,w0,w1,w2,w7,w3],[w67,w0,w1,w2,w7,w3],[w5,w0,w1,w2,w7,w3,w91],[w0,w1,w2,w7,w3,w91],[w138,w0,w1,w2,w7,w3],[w5,w0,w1,w2,w7,w24,w3],[w0,w1,w2,w7,w24,w3],[w5,w30,w0,w1,w2,w7,w3],[w5,w30,w0,w1,w7,w3],[w5,w30,w1,w2,w7,w3],[w5,w0,w1,w2,w7,w3,w118],[w5,w45,w0,w1,w2,w7,w3],[w5,w0,w131,w1,w2,w7,w3],[w5,w0,w64,w1,w2,w7,w3],[w72,w5,w0,w1,w2,w7,w3],[w119,w5,w0,w1,w7,w3],[w5,w0,w1,w10,w2,w7,w3],[w5,w0,w1,w10,w7,w3],[w83,w5,w0,w1,w2,w7,w3],[w5,w9,w0,w1,w7,w3],[w5,w0,w1,w2,w71,w7,w3],[w180,w5,w0,w1,w2,w7,w3],[w15,w0,w1,w2,w7,w3],[w11,w0,w1,w2,w7,w3],[w0,w63,w1,w2,w7,w4,w3],[w0,w1,w2,w7,w42,w4,w3],[w28,w0,w1,w2,w7,w4,w3],[w96,w0,w1,w2,w7,w4,w3],[w0,w131,w1,w2,w7,w4,w3],[w330,w0,w1,w2,w7,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6_3 : LevelN true s13_T 6 s13_d_6_3 := levelStep_fast (nl := 1130) (nx := s13_x_5) (decHints s13_P 1888 [17789308551483885592,792724868559935773,2414652739335328223,16075081128538086897,3738027899649856401,16069008616533799392,4468418788192105873,3612891713870310915,10511227298376446432,1772480845537943032,9460125412035367391,10624241743905234419,10462198162108617183,16096775136243216611,12768575620188935825,13587886755584946728,101525747354568888,16155221804787642416,7187966135728738608,1019900144047198687,2779874709472439147,6633277934942556079,63666134064164870,231435312974406926,3683472934902554401,3537068103141552913,17365897828425028880,5995793037748281867,13015929984491981813,16078060823806352880,3967112016943772833,10926259436001550126,149055374333747679,2158237060483322672,7147495183395013530,2159912532007069907,635444784222355322,97202435543479044,16541739372266917889,12682436245635325840,13592390344438849008,4369018492018430480,1024287935215820544,3718917793217896247,85058232786232186,7355244551327068430,2159011761479097850,2314865750634373610,13777977347482329606,2369758839371081314,1157707679026643473,12657681350774645043,2451682304773761327,144681662270550801,16312638059133165794,16362452520628985360,2549646381664968224,11664135440921859614,6981215756056654383,5995699647681794562,17911342444788715521,2515856304134674717,12191580268457361665,2162577941212438530,3593960466556076259,2543974351483384835,3106907097199293220,5621393598935469571,12759624761293898803,7138493699184451634,3819903723767537144,16175555404066141119,2158406764308146995,3728751806164172939,3315504410233200692,17596323730017689078,14067751958503164701,2158827168590405104,3106914306243183499,13483198605673117227,4846783537563688796,3732109648860164658,4445579748234212130,2157506796464092091,17604063184896074475,13969941922831283019,2160514098297769008,221016203323982059,3838017835995362352,1388008855659820032,6995052582586687025,2157277217836774451,3464127943098433691,4229407003448712692,13969940937253765599,3513797468258321219,13969940932858266079,2532152404471775749,11185168115060321844,3462759052509659619,1022918776714169912,18042003057574683476,16293517896145136669,15177349280214074113,13969897196832904433,302922201653494008,1372580910906355729,306315432086855446,4184234595506663681,12900008834437810787,16117290097503378937,14708180574782471105,6645680327915484323,9476472818163125826,13969941589614776787,805513072092126718,3611078630484811250,4039220693258089486,17528926549906945038,17357810786441051421,4054405302422621469,807175918549016058,12264324512399106226,2531641067360608035,2158239675666191134,17995496311670126717,12947037433464855837,13906220508294017200,2161114152499531100,6643755426370051309,2531908878318296924,16428038512459921347,14538635942002111008,873946676158939433,4760976478334492146,5628923260719751412,3806933961510760242,16275889180280890402,2531641071577248568,10590590324304720978,13699372962915475935,16060363891258078655,6624883240497188769,2158427152727531314,16083442914492085263,4909819824444588529,3251023122752528863,3841345207961605363,12941994184442919951,3869168615050906681,4666398766137466636,17428664703506137315,2158365750566260277,910482782092837836,3094865814002462947,16085085740803355103,18154537432658082289,17524169386211135261,3310672612373349472,17457045409311433764,16299371673779699485,17366688455734714161,17519195171935428653,5570816709643878445,206946346481692883,2886133773604436405,16300500533696669363,10389227487774125552,14252488604356294067,207095411450626245,3311058333109252925,2539781645192138736,3612136542799386355,17371192732525080050,17428724605146571053,1359850895154475840,4908130974583168497,2531658724160967391,4756437007742403598,2604246217875721760,12898877470830497316,4612307323548873257,2531093643635593951,10461290269393366514,1359843202312674064,296870196793250858]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_4 : List (List Nat) := [[w0,w23,w1,w2,w7,w3],[w86,w0,w1,w2,w7,w3],[w0,w64,w1,w2,w7,w4,w3],[w0,w1,w2,w7,w4,w3,w16],[w72,w0,w1,w2,w7,w4,w3],[w14,w0,w1,w2,w7,w4,w3],[w0,w1,w12,w2,w7,w3],[w13,w0,w1,w2,w7,w3],[w0,w1,w10,w2,w7,w4,w3],[w0,w1,w2,w7,w4,w3,w27],[w83,w0,w1,w2,w7,w4,w3],[w9,w0,w1,w2,w7,w4,w3],[w0,w1,w2,w71,w7,w4,w3],[w0,w1,w2,w71,w4,w3],[w180,w0,w1,w2,w7,w4,w3],[w255,w0,w1,w2,w4,w3],[w0,w1,w2,w7,w6,w3],[w68,w0,w1,w2,w7,w3],[w30,w0,w1,w2,w7,w3],[w169,w0,w1,w2,w7,w3],[w35,w0,w1,w2,w7,w3],[w18,w0,w1,w2,w7,w3],[w0,w1,w2,w7,w3,w118],[w66,w0,w1,w2,w7,w3],[w45,w0,w1,w2,w7,w3],[w0,w63,w1,w2,w7,w3],[w0,w1,w2,w7,w42,w3],[w28,w0,w1,w2,w7,w3],[w96,w0,w1,w2,w7,w3],[w0,w131,w1,w2,w7,w3],[w0,w1,w2,w7,w752,w3],[w210,w0,w1,w2,w7,w3],[w330,w0,w1,w2,w7,w3],[w0,w64,w1,w2,w7,w3],[w0,w1,w2,w7,w3,w16],[w72,w0,w1,w2,w7,w3],[w14,w0,w1,w2,w7,w3],[w0,w1,w2,w7,w69,w3],[w119,w0,w1,w2,w7,w3],[w0,w1,w10,w2,w7,w3],[w0,w1,w2,w7,w3,w27],[w83,w0,w1,w2,w7,w3],[w9,w0,w1,w2,w7,w3],[w0,w1,w2,w71,w7,w3],[w0,w1,w2,w7,w3,w777],[w180,w0,w1,w2,w7,w3],[w255,w0,w1,w2,w7,w3],[w5,w49,w1,w2,w4,w3],[w5,w0,w1,w55,w4,w3],[w5,w0,w1,w2,w89,w3],[w67,w0,w1,w2,w4,w91],[w67,w0,w1,w2,w24,w4],[w67,w5,w0,w1,w10,w4,w3],[w67,w49,w1,w2,w4,w3],[w67,w0,w1,w55,w4,w3],[w67,w0,w1,w2,w760,w3],[w67,w0,w1,w2,w89,w3],[w0,w1,w2,w89,w4,w3],[w0,w1,w2,w89,w3],[w67,w30,w0,w1,w2,w4,w3],[w67,w0,w23,w1,w2,w4,w3],[w67,w0,w1,w12,w2,w4,w3],[w67,w0,w1,w2,w6,w4],[w68,w67,w0,w1,w2,w4],[w5,w0,w1,w12,w4,w3,w91],[w5,w13,w0,w1,w4,w3,w91],[w5,w9,w0,w1,w4,w91],[w5,w113,w0,w1,w4,w3],[w5,w0,w1,w2,w304,w4,w3],[w5,w94,w1,w2,w4,w3],[w5,w0,w194,w2,w4,w3],[w5,w0,w370,w2,w4,w3],[w5,w0,w1,w88,w4,w3],[w5,w0,w1,w2,w757,w3],[w138,w0,w1,w2,w24,w4],[w5,w30,w0,w1,w24,w4,w3],[w5,w30,w1,w2,w24,w4,w3],[w5,w0,w2,w24,w115,w4,w3],[w5,w0,w2,w115,w4,w3],[w73,w5,w0,w2,w24,w4,w3],[w73,w5,w0,w2,w4,w3],[w5,w0,w1,w10,w24,w4,w3],[w161,w5,w0,w1,w24,w4,w3],[w5,w0,w1,w12,w24,w4,w3],[w5,w13,w0,w1,w24,w4,w3],[w5,w9,w0,w1,w24,w4,w3],[w5,w9,w0,w1,w24,w4],[w163,w5,w0,w1,w2,w4,w3],[w30,w0,w1,w2,w24,w4,w3],[w39,w0,w1,w2,w24,w4,w3],[w15,w0,w1,w2,w24,w4,w3],[w11,w0,w1,w2,w24,w4,w3],[w18,w0,w1,w2,w24,w4],[w66,w0,w1,w2,w24,w4],[w0,w63,w1,w2,w24,w4,w3],[w28,w0,w1,w2,w24,w4,w3],[w0,w2,w24,w115,w4,w3],[w73,w0,w2,w24,w4,w3],[w0,w23,w1,w2,w24,w4,w3],[w0,w1,w2,w24,w4,w16],[w14,w0,w1,w2,w24,w4],[w0,w1,w2,w24,w84,w4,w3],[w0,w1,w12,w2,w24,w4,w3],[w13,w0,w1,w2,w24,w4,w3],[w0,w1,w2,w24,w4,w27],[w9,w0,w1,w2,w24,w4],[w163,w0,w1,w2,w4,w3],[w5,w53,w0,w1,w2,w4,w3],[w5,w0,w106,w1,w2,w4,w3],[w5,w30,w18,w1,w2,w4,w3],[w5,w9,w30,w0,w1,w4,w3],[w5,w53,w0,w1,w4,w3],[w5,w0,w106,w1,w4,w3],[w5,w53,w1,w2,w4,w3],[w5,w30,w1,w2,w6,w4,w3],[w5,w15,w0,w1,w10,w4,w3],[w5,w9,w15,w0,w1,w4,w3],[w5,w11,w0,w1,w12,w2,w3],[w5,w11,w0,w1,w12,w3],[w5,w11,w0,w1,w10,w4,w3],[w5,w9,w11,w0,w1,w4,w3],[w5,w11,w0,w1,w2,w6,w3],[w5,w87,w0,w1,w4,w3],[w5,w18,w0,w1,w10,w4,w3],[w5,w9,w18,w0,w1,w4,w3],[w5,w0,w1,w2,w242,w4,w3],[w5,w0,w1,w133,w4,w3],[w5,w0,w50,w2,w4,w3],[w5,w0,w151,w2,w4,w3],[w5,w0,w1,w234,w4,w3],[w5,w0,w1,w2,w51,w3],[w5,w272,w0,w1,w2,w4,w3],[w5,w0,w126,w2,w4,w3],[w5,w62,w0,w2,w4,w3],[w5,w45,w0,w1,w10,w4,w3],[w5,w9,w45,w0,w1,w4,w3],[w5,w266,w1,w2,w4,w3],[w5,w0,w23,w2,w42,w4,w3],[w5,w0,w1,w12,w42,w4,w3],[w5,w0,w1,w2,w102,w4,w3],[w5,w149,w1,w2,w4,w3],[w5,w0,w1,w2,w108,w4,w3],[w5,w0,w1,w2,w4,w104],[w5,w0,w1,w2,w25,w4,w3],[w5,w0,w1,w2,w25,w4],[w5,w28,w0,w1,w12,w4,w3],[w5,w28,w0,w1,w10,w4,w3],[w5,w0,w1,w114,w2,w4,w3],[w5,w0,w1,w229,w2,w4,w3],[w0,w1,w229,w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6_4 : LevelN true s13_T 6 s13_d_6_4 := levelStep_fast (nl := 1130) (nx := s13_x_5) (decHints s13_P 2368 [1359976359230675748,4727472511059641388,18235883698200981809,1359976123791528237,3476829705219487342,216422649671989680,1156618728688857300,4692490086099520923,158208925433340639,4684062668173719044,3310430649401358513,2604221062416786401,14245415833803891268,3310764898327393712,7733528155317875298,17447880946356269251,2718241616327311917,2512767091910782450,3310370176263787035,17448547765516907218,17450870363859771949,2392219556835846595,16275748687553179124,4951701216399742019,17316430615798617616,17752106043374481965,3603179044008431133,7225534185984836387,14408197041830388196,11185174027740327412,6572357293080456691,1468437579815857651,12980009798711054529,17703864749436547897,6986825813648503597,7003905613366051874,17456588339716957764,2533612199281328941,16433118488305541902,14064171763830546225,2612882928149742306,14132976443834183908,2619763216820133696,3790679716633173826,14025104191129535923,16288445847830807104,2451134616131742129,4909508731386060579,16112545914516872770,4912847632104375106,4903331538934943972,3312874874013168098,2829068862286344804,2175856823685483252,2662722060533572507,3517842905431745316,16360505234018282995,3508831064263155488,16072278019136504350,4486394281211411522,3756628481110303643,4747652935269950510,17594993873668405682,908376216377695810,3766024670027112347,5971532510169063323,3678647272346895411,12988984067139384370,5971505117976539945,1028600684060996676,5211473577599956019,3513822778193297955,11179099967178290189,11183296888006456110,2532213277311681293,16104362933566173411,13055358785582844242,4765997786671821875,5971567064957259419,13380433846508041021,16083566155065770809,5971768767768378962,2368703047607787057,7124446276266111554,17447802787615154736,875583106230411821,17704285944471236082,6600929249865210816,16078992353862640351,12737124253232739682,3311028792631178293,14367291082025395046,4765993353471208944,7124452779608454043,16375689730380734009,4426857265053512739,3313350660980619715,16586182142384350406,17553699529573753567,2823187081962915629,9596592818742325983,2716616108830970591,16432523116962865887,3311442205553508544,3618278855615398727,4157986031626240196,875513480491678131,13971398531260538715,883845472185270480,16459305517348831780,873209400968634608,4630637438379044928,7125542334840980339,2658042164418981891,3761459017893032740,12890165538855247668,3329343487631371762,3311764693711905542,1027791459324180855,5635186509237728067,4963885174508163316,1157458365535634994,8277389831336194783,3767901283605689402,16480691883959193075,3764009691185037506,879948202837489206,13199473144461829219,10189801934559394736,16305515621526220274,5352042234298639424,17425568408469048902,15236541051849529133,3102472928625434109,3324465971761935071,3521862261489655587,1017234992848327458,5836962478581694484,4851240142702068963,3328462779231417152,3701710353388609012,3761688725482254561,4843695293615850283,3750939023153492447,3535575300921635627,3536244092645421059,3652722124183978526,8277391003836695363,16395123479476645439,16069550315843104240,16070394740841771906,17428826119605188226,1228977691776168761,2170158007942357219,6354002062832497119,3106976539329032419,9430282730429423098,644260341693472520,17359209554805645070,13172780364090801949,9430271576300806834,14424458422520393210,16092121267684977433,12118614313793502849,9430315246398136101,4360292808027476667,10965689924236562190,18037516441136002495,6929648406893968925,4576466053411722795,12844917678953678420,4807576088307843079,315255298291090228,4842550006209766502,4120216071913509599,3102997739977322564,3544662078051987478,7149010561041196558,3311835206784181782,7522780689220699705,2783248945277240938,1382710845115741503,16375619745491149617,4206415627168187905,6371523729620706833,4792782227876524562,3311044109603626803,4747771670495944626,3558744545267421667,1306326536219305569,16115448329237762918,1004829521761183378,8733287982115606531,3665751090484557062,2513096573993218106,9430336748151317550,9430406975166156290,11525238265030348883,153650299444429535,2797262185810637582,16084377383071522291,10583322913514980994,3606013355449328137,16087460599513752642,10583177699963829138,16802364592037592075,3310678680011988764,436357567511453625,16144861368176084048,5621915116711894818,3099652961482961634,2451368536204192529,3311327701940519733,3522152614063256330,3112238237374557686,16072863346254155331,3117632253112435522,3838474331564037419,11736114831163461860,5125732654229818945,229734098404059934,3837875174664101936,17428986298594506257,16078979727194382362,2368923022193157698,16081074037822467570,16082601041703338658,12900054387176518562,9388245253614997003,16155298150809207300,2531308469239296546,9814273788608589304,12759757870985305907,86328542772650034,3486089388586701713,12771646705669221365,16109707864729399608,12390247218335977026,17699954986445319667,4233149570218031661,370432145526628387,13014842193782749956,3522583544016346635,13513664191087907169]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_5 : List (List Nat) := [[w423,w0,w1,w2,w4,w3],[w5,w1,w56,w2,w4,w3],[w5,w144,w1,w2,w4,w3],[w5,w145,w0,w1,w2,w4,w3],[w5,w14,w0,w23,w2,w4,w3],[w5,w0,w23,w1,w10,w4,w3],[w5,w9,w0,w23,w1,w4,w3],[w5,w0,w23,w1,w2,w6,w3],[w5,w0,w64,w1,w12,w4,w3],[w5,w13,w0,w64,w1,w4,w3],[w444,w0,w1,w2,w4,w3],[w0,w1,w2,w388,w4,w3],[w5,w0,w1,w12,w4,w3,w16],[w5,w0,w1,w10,w4,w16],[w5,w0,w1,w235,w4,w3],[w5,w70,w0,w1,w4,w3],[w5,w0,w1,w2,w6,w4,w16],[w5,w0,w1,w2,w17,w4,w3],[w5,w0,w1,w2,w17,w3],[w5,w211,w0,w1,w2,w4,w3],[w211,w0,w1,w2,w4,w3],[w443,w0,w1,w2,w4,w3],[w5,w0,w1,w236,w4,w3],[w5,w0,w1,w197,w4,w3],[w5,w0,w1,w2,w203,w4,w3],[w72,w5,w0,w1,w12,w4,w3],[w72,w5,w13,w0,w1,w4,w3],[w331,w0,w1,w2,w4,w3],[w432,w0,w1,w2,w4,w3],[w5,w0,w150,w1,w2,w4,w3],[w5,w14,w0,w1,w12,w4,w3],[w5,w14,w0,w1,w10,w4],[w5,w14,w0,w1,w2,w6,w4],[w5,w61,w0,w1,w2,w4,w3],[w5,w13,w0,w1,w12,w3],[w5,w0,w1,w12,w4,w3,w27],[w5,w9,w0,w1,w12,w4,w3],[w5,w0,w1,w12,w178,w4,w3],[w5,w142,w0,w1,w12,w4,w3],[w5,w0,w1,w44,w4,w3],[w5,w0,w1,w12,w4,w3,w179],[w5,w61,w0,w1,w12,w4,w3],[w5,w61,w0,w1,w4,w3],[w5,w100,w1,w2,w4,w3],[w5,w0,w1,w2,w47,w4,w3],[w5,w13,w0,w1,w10,w4,w3],[w83,w5,w13,w0,w1,w4,w3],[w5,w13,w100,w1,w4,w3],[w5,w13,w43,w1,w4,w3],[w5,w37,w0,w1,w4,w3],[w5,w13,w0,w1,w4,w3,w251],[w5,w13,w0,w1,w47,w4,w3],[w5,w0,w1,w47,w4,w3],[w5,w0,w1,w2,w95,w4,w3],[w5,w0,w2,w48,w4,w3],[w5,w31,w0,w2,w4,w3],[w5,w26,w0,w1,w2,w4,w3],[w5,w9,w0,w1,w10,w4,w3],[w5,w9,w0,w1,w10,w4],[w5,w0,w1,w10,w95,w4,w3],[w5,w0,w1,w95,w4,w3],[w0,w1,w10,w95,w4,w3],[w5,w0,w1,w10,w109,w4,w3],[w5,w39,w0,w1,w10,w4,w3],[w5,w0,w10,w48,w4,w3],[w5,w31,w0,w1,w10,w4,w3],[w5,w31,w0,w10,w4,w3],[w5,w26,w0,w1,w10,w4,w3],[w5,w26,w0,w1,w4,w3],[w5,w0,w1,w10,w6,w4,w3],[w5,w267,w1,w2,w4,w3],[w5,w0,w1,w2,w6,w4,w27],[w5,w0,w1,w2,w81,w4,w3],[w5,w185,w0,w1,w2,w4,w3],[w5,w0,w1,w2,w116,w4,w3],[w5,w107,w1,w2,w4,w3],[w5,w0,w1,w52,w2,w4,w3],[w5,w9,w0,w1,w2,w6,w4],[w68,w5,w9,w0,w1,w2,w4],[w5,w9,w0,w107,w1,w4,w3],[w5,w9,w107,w1,w4,w3],[w5,w9,w49,w0,w1,w4,w3],[w5,w9,w49,w1,w4,w3],[w5,w9,w0,w1,w52,w4,w3],[w5,w0,w1,w52,w4,w3],[w5,w9,w0,w1,w6,w4,w3],[w5,w9,w0,w1,w6,w4],[w68,w5,w9,w0,w1,w4],[w5,w0,w1,w2,w4,w59,w3],[w0,w1,w2,w6,w4,w59,w3],[w0,w1,w2,w4,w59,w3],[w181,w0,w1,w2,w6,w4,w3],[w181,w0,w1,w2,w4,w3],[w5,w1,w2,w6,w4,w38,w3],[w5,w1,w2,w4,w38,w3],[w22,w5,w1,w2,w6,w4,w3],[w22,w5,w1,w2,w4,w3],[w5,w0,w1,w44,w6,w4,w3],[w5,w37,w0,w1,w6,w4,w3],[w5,w186,w0,w1,w2,w4,w3],[w186,w0,w1,w2,w4,w3],[w442,w0,w1,w2,w4,w3],[w5,w0,w1,w291,w4,w3],[w5,w0,w1,w233,w4,w3],[w0,w631,w1,w2,w4,w3],[w0,w625,w1,w2,w4,w3],[w0,w105,w1,w2,w42,w4,w3],[w0,w105,w1,w2,w4,w3,w16],[w14,w0,w105,w1,w2,w4,w3],[w0,w105,w1,w2,w4,w3,w27],[w9,w0,w105,w1,w2,w4,w3],[w68,w0,w105,w1,w2,w3],[w0,w628,w1,w2,w3],[w519,w0,w1,w2,w4,w3],[w13,w0,w106,w1,w2,w4,w3],[w0,w106,w1,w2,w6,w4],[w68,w0,w106,w1,w2,w4],[w30,w0,w50,w2,w4,w3],[w30,w0,w1,w2,w51,w3],[w30,w0,w1,w2,w102,w4,w3],[w30,w274,w1,w2,w4,w3],[w30,w0,w1,w2,w294,w4,w3],[w0,w362,w1,w2,w4,w3],[w30,w122,w1,w2,w4,w3],[w30,w0,w1,w2,w6,w4,w16],[w30,w0,w1,w2,w17,w4,w3],[w30,w0,w1,w2,w17,w3],[w344,w0,w1,w2,w4,w3],[w30,w0,w1,w2,w33,w4,w3],[w30,w0,w150,w1,w2,w4,w3],[w14,w30,w0,w1,w2,w6,w4],[w37,w30,w0,w1,w2,w4,w3],[w30,w0,w1,w2,w6,w4,w27],[w30,w0,w1,w2,w81,w4,w3],[w9,w30,w0,w1,w2,w6,w4],[w0,w1,w2,w6,w4,w308,w3],[w0,w1,w2,w4,w308,w3],[w30,w0,w1,w2,w4,w34,w3],[w522,w0,w1,w2,w4,w3],[w15,w0,w1,w2,w730,w4,w3],[w551,w15,w0,w1,w2,w4,w3],[w558,w15,w0,w1,w2,w4,w3],[w15,w0,w1,w2,w695,w4,w3],[w15,w0,w1,w663,w2,w4,w3],[w15,w0,w376,w2,w4,w3],[w333,w15,w0,w2,w4,w3],[w222,w15,w0,w1,w2,w4,w3],[w0,w64,w1,w2,w157,w4,w3],[w72,w0,w1,w2,w157,w4,w3],[w0,w1,w10,w2,w157,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6_5 : LevelN true s13_T 6 s13_d_6_5 := levelStep_fast (nl := 1130) (nx := s13_x_5) (decHints s13_P 1815 [6994953547887496707,2453909442094432308,43892551742074191,16121248334074258143,2163168193620606114,16087999186752893412,16106623462984777378,9276079373771218194,18266505728084546271,3164392246973770541,16125751928191759071,1767841933397196706,16086192523074384607,76634896296964786,231287627851899363,364294106374169358,86326162909836035,2534210337103540993,3311670946182465074,3715719776324214651,12889077400141511967,1521719363540561398,1167898171533237809,14373976463061008,15793548909754900275,157054716358891563,3567654845289783060,1309970814647268283,14714231094905877824,3745638074149966129,10331560689045390047,3183466330891816508,14270819885853491,472320520818073078,27324384985407294,4831838160222035462,1384258983307887327,16164355211655176241,5764913199607258610,4049021215449239776,9623117026862227334,1157712077578158815,14041943333729874176,16357933746377403194,3536183064013245985,4914187242470392576,12406839879580300195,15051956904123359108,3311212197547286070,17018536480802176988,4768740739349709121,11678463591390588400,3612928367675210287,3009580694107206181,5896020109880231242,5787287105443802613,17776516238456780224,6529335024280783917,15505322741109380386,16112847696134243039,17452049852451638418,13126055724623880749,3508501081408810480,2536128025582621407,50457834377323299,11255339954794070787,10426029997379327427,6652713893558705244,3312909756973997107,1022617158929110400,7124556269389565707,239624142464618803,12474402253464012062,3312717344499691752,16091608110856214086,833741133801542610,1251206788433978079,3832867653789643033,16093000700127432245,3312066434152922321,11055206589121057661,1266919526547534592,17316711211531163989,12478900349996932397,3314035657979125589,16092123815942754752,11181860333716126674,2158769232737583839,12889111579207065581,17716367039449083385,6187152022674820397,16275829100995007199,17711129972610256906,16094945871180835629,3327581656416255954,17452049852451766069,3311239599259477549,2565997682952756146,16091699212523133731,13772203721195651025,16155860198864318641,11687425354787926816,5633423979822654175,5883380008549015462,1737809412563532308,16347912109657620592,16388086616671197045,1042551288102089590,17996990461081758547,5998111767820025373,3547397104346185628,3156510948699659253,16348029461390651153,11266863818728156670,14403320153875800543,16077619741717404761,14101579575842161394,16080994444810302137,2159976784878286066,5783870837352134638,16095634111420620549,1302170170250176242,3311342339969179421,3314283046908206411,17316445218230050300,17573854974443552557,2449445802907487789,1306568160657084957,17550296786552345108,16298864606091349805,7366973321085325616,12623020152114655967,2458406978552853215,6975844910308061663,3310676648504873510,16088602653864886462,16520033426752798194,3333274850391508288,3313772874018190406,3312946041186344799,6012074547597800415,2230090708985171391,16078501787897634298,77318759945098226,3103902224999911425,3144280697803654673,4831836709074256683,72083103024230671,3835310963273875683,17708982626403768661,14207497093543719725,2383056306119577173,1161401075956535776,104187583614104833,17509764385610093023,2387193535709380669,17511084975894505649,2532153148715415325,6125019601136218738,536777038793700322,5037266592466174,2310630785642664193,2306442339487789682,6919514883618774546,1330057235015038290,12686886501693133345,3521938126601978888,17456588270695491565,9234473678808436797,16154692436280810992,6332114175619309632,8592312981683827985,3675290102540927967,16095933175690626015,8071540198476949251,9731741628305235832,1258760354237835212,1249150893057866135,276092365361397237,5443620762633420807,16077918807406542924,16103948806353066499,16130687829580385393,2379967421627626499,161005889503440370,11012777507508481,1513508610710576626,3747876702863229521,450941901850353956,2314885531166896452,1028284541649871925,5642817101981697553,2391481832337522693,1202529215538404852,13970095941435269136,11]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_6 : List (List Nat) := [[w83,w0,w1,w2,w157,w4,w3],[w0,w1,w2,w738,w4,w3],[w15,w0,w1,w2,w174,w4,w3],[w0,w629,w1,w2,w4,w3],[w215,w0,w64,w1,w2,w4,w3],[w14,w215,w0,w1,w2,w4,w3],[w11,w82,w0,w1,w2,w3],[w11,w15,w0,w1,w10,w2,w3],[w9,w11,w15,w0,w1,w2,w3],[w15,w0,w1,w2,w135,w4,w3],[w192,w15,w0,w1,w2,w4,w3],[w99,w15,w0,w1,w2,w3],[w22,w82,w1,w2,w4,w3],[w82,w0,w1,w2,w135,w4,w3],[w0,w1,w2,w135,w4,w3],[w192,w82,w0,w1,w2,w4,w3],[w99,w82,w0,w1,w2,w3],[w82,w0,w63,w1,w2,w4,w3],[w28,w82,w0,w1,w2,w4,w3],[w15,w0,w658,w2,w4,w3],[w15,w0,w656,w2,w4,w3],[w15,w0,w1,w2,w686,w4,w3],[w15,w0,w1,w684,w2,w4,w3],[w15,w0,w1,w2,w51,w3],[w0,w1,w2,w720,w4,w3],[w269,w0,w63,w1,w2,w4,w3],[w28,w269,w0,w1,w2,w4,w3],[w15,w0,w1,w2,w55,w4,w3],[w87,w15,w0,w1,w2,w4,w3],[w15,w0,w50,w2,w4,w3],[w15,w0,w151,w2,w4,w3],[w15,w0,w1,w2,w88,w4,w3],[w15,w0,w1,w234,w2,w4,w3],[w488,w0,w1,w2,w4,w3],[w265,w15,w0,w1,w2,w4,w3],[w15,w0,w63,w2,w42,w4,w3],[w354,w0,w1,w2,w4,w3],[w590,w0,w1,w2,w4,w3],[w79,w15,w1,w2,w4,w3],[w15,w0,w1,w2,w4,w104],[w15,w0,w1,w2,w25,w4,w3],[w15,w0,w1,w2,w25,w4],[w28,w96,w15,w0,w2,w4,w3],[w28,w15,w0,w2,w4,w3,w16],[w347,w0,w1,w2,w4,w3],[w15,w0,w1,w114,w2,w3],[w148,w0,w1,w2,w4,w3],[w15,w0,w1,w10,w2,w4,w16],[w15,w0,w1,w235,w2,w4,w3],[w70,w15,w0,w1,w2,w4,w3],[w15,w0,w1,w2,w17,w3],[w600,w0,w1,w2,w4,w3],[w15,w0,w1,w2,w236,w4,w3],[w15,w0,w1,w197,w2,w4,w3],[w562,w0,w1,w2,w4,w3],[w15,w0,w1,w2,w33,w4,w3],[w15,w0,w227,w1,w2,w4,w3],[w14,w15,w0,w1,w10,w2,w4],[w0,w1,w10,w2,w303,w4,w3],[w184,w0,w1,w10,w2,w4,w3],[w184,w0,w1,w2,w4,w3],[w15,w0,w10,w2,w48,w4,w3],[w15,w0,w2,w48,w4,w3],[w31,w15,w0,w10,w2,w4,w3],[w31,w15,w0,w2,w4,w3],[w26,w15,w0,w1,w10,w2,w3],[w26,w15,w0,w1,w2,w3],[w9,w15,w0,w1,w10,w2,w4],[w15,w0,w1,w10,w2,w4,w27],[w280,w0,w1,w2,w4,w3],[w15,w94,w1,w2,w4,w3],[w356,w0,w1,w2,w4,w3],[w83,w9,w15,w0,w1,w2,w4],[w575,w0,w1,w2,w4,w3],[w11,w0,w1,w12,w2,w69,w3],[w11,w0,w1,w12,w69,w3],[w11,w0,w1,w10,w69,w4,w3],[w9,w11,w0,w1,w69,w4,w3],[w11,w0,w1,w2,w240,w4,w3],[w11,w0,w1,w2,w69,w6,w3],[w0,w1,w12,w2,w69,w3],[w0,w1,w10,w2,w69,w4,w3],[w0,w1,w10,w69,w4,w3],[w83,w0,w1,w2,w69,w4,w3],[w9,w0,w1,w69,w4,w3],[w0,w1,w2,w240,w69,w4,w3],[w0,w1,w2,w240,w4,w3],[w415,w0,w1,w2,w69,w4,w3],[w452,w0,w1,w2,w4,w3],[w11,w0,w673,w2,w4,w3],[w11,w270,w0,w1,w2,w4,w3],[w11,w110,w0,w1,w12,w3],[w11,w110,w0,w1,w10,w4,w3],[w9,w11,w110,w0,w1,w4,w3],[w11,w110,w0,w1,w2,w6,w3],[w270,w0,w1,w2,w4,w3],[w14,w110,w0,w1,w2,w4,w3],[w9,w110,w0,w1,w4,w3],[w0,w1,w2,w298,w4,w3],[w263,w11,w0,w2,w4,w3],[w11,w0,w1,w12,w2,w3,w313],[w11,w0,w1,w683,w2,w4,w3],[w327,w11,w0,w1,w2,w4,w3],[w11,w0,w1,w2,w6,w313],[w11,w0,w1,w2,w51,w3],[w11,w0,w226,w1,w12,w2,w3],[w11,w0,w226,w1,w2,w6],[w0,w1,w2,w743,w4,w3],[w11,w18,w0,w1,w12,w2,w3],[w11,w18,w0,w1,w2,w6],[w11,w0,w50,w2,w4,w3],[w11,w0,w1,w2,w88,w4,w3],[w11,w0,w1,w234,w2,w4,w3],[w66,w11,w0,w1,w12,w2,w3],[w66,w11,w0,w1,w2,w6],[w599,w0,w1,w2,w4,w3],[w11,w0,w1,w12,w2,w42,w3],[w11,w0,w1,w2,w102,w3],[w554,w0,w1,w2,w4,w3],[w0,w282,w1,w2,w4,w3],[w11,w0,w1,w12,w2,w3,w16],[w11,w0,w1,w10,w2,w4,w16],[w11,w0,w1,w235,w2,w4,w3],[w70,w11,w0,w1,w2,w4,w3],[w11,w0,w1,w2,w6,w16],[w11,w0,w1,w2,w17,w3],[w346,w0,w1,w2,w4,w3],[w11,w0,w1,w2,w33,w4,w3],[w11,w0,w227,w1,w2,w4,w3],[w14,w11,w0,w1,w12,w2,w3],[w14,w11,w0,w1,w10,w2,w4],[w14,w11,w0,w1,w2,w6],[w11,w0,w1,w12,w2,w7,w3],[w11,w1,w12,w2,w101,w3],[w35,w11,w0,w1,w12,w2,w3],[w35,w11,w0,w1,w2,w3],[w35,w11,w1,w12,w2,w3],[w11,w0,w1,w12,w2,w178,w3],[w11,w0,w1,w44,w2,w3],[w11,w0,w1,w12,w2,w3,w179],[w61,w11,w0,w1,w12,w2,w3],[w61,w11,w0,w1,w2,w3],[w11,w0,w1,w12,w2,w3,w27],[w9,w11,w0,w1,w12,w2,w3],[w0,w1,w10,w2,w201,w4,w3],[w0,w1,w2,w201,w4,w3],[w207,w0,w1,w10,w2,w4,w3],[w11,w0,w10,w2,w48,w4,w3],[w11,w0,w2,w48,w4,w3],[w31,w11,w0,w10,w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6_6 : LevelN true s13_T 6 s13_d_6_6 := levelStep_fast (nl := 1130) (nx := s13_x_5) (decHints s13_P 1747 [1157427307052909023,4774189310355255603,5842577260856483876,17730690433871733730,4765162592569511997,16158337395859807042,4990587763304961056,4774418137989644891,1031047097629278946,217356214433210146,2941804439701295155,2450307791842251314,3675535515606467104,16429526938434133760,5048832356224839952,4613743483306565678,2676022409412246289,298403199803606308,297253110609477889,2383026672758686210,2395334469019119894,4765162526886755104,6995216616014942494,17585980598372271168,3620964502185705588,3459083453263397458,3548256188140619281,1027383803521351748,2383017747550193169,9816589606130688,9241736028757372932,554250273945776864,16070551434034155648,2162015978530047251,9502710356293464908,5706410338221637104,1431934940921192222,76636515546844949,1157856529687511584,17847777465249124368,4923337096330244413,2532590060675801090,3708733047118635899,1294241085601679287,13264191047107063931,1233992015891417015,4463632664547704834,4986417452016485537,298122180095381764,16118732705436414544,1431963420214557715,1306326536301919742,13924555296934722884,12692234417957901279,4465232270943539376,17343572512655997920,1432093270568853565,16091506466996746335,437236216310397955,2584787176266027136,12682335622495616497,10583358097938796768,3620325738249534970,3620315911354983391,4770191687773594591,4013869319241994532,2181914528780981315,4909225153455784208,292193034399130591,4770513846022574368,2584817851707834594,16164050135068851701,5782765124166237680,17664207641124076356,16304317345898136125,4464562591021895736,3874724688611762082,11664142789524205043,4161575645115975093,13851323960544605532,4634295488141529861,3463289214722990340,3534259576398029411,17596163952949084163,5778188763142578960,5022915740483719232,18028436130176959739,16304172099344450109,6561188085753666368,18108732068407271168,2584885600955483196,2476998487036919871,95009999752021335,1536587666768811852,1593750222652078017,73187905379582001,4465675286229552644,16094461258055607315,234228641100464691,1018996449690729970,16091278189785260308,2598909192993456435,5022655032494138404,4747431878848472098,1157426208915474761,11011319793797903923,4689388688841499820,76002788896969874,17585997997337215748,4847108216783655741,519003724364857392,13057025125381391620,2606494449500634617,5130689885320904628,16145478195071763170,12971508245956137284,16231871430658423567,18157144510465074752,5021518057257912800,1243350096301393147,3737869257864584708,13489371132397237322,3737714181592530421,234228685932397323,16781324768397966834,11111470533627185552,11507769846191611662,16374517616804049887,10895189124405367528,5280917039567080980,16150571662675082171,5621637223776522308,12988737429585302532,4463704805805666328,17705060826930414132,14059869614143906877,5743237681139936244,9910209442605824404,13133586389701593548,1027426837466969039,4464670780355424834,13983186753428333188,2468580917237572161,4463668543562494132,6628554559959817124,16094534334267145716,16094558544236755779,6583078542864284467,16114720274129346316,12275505411423320131,18104998071081771999,12881488949605550381,4466801032008940725,4634298236809883876,15052255914449965086,4968664402789409839,4464516043540132188,12707508740611629012,12763119100992992693,279048451115728383,3385399991499813054,6582894722373926384,8]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_7 : List (List Nat) := [[w9,w11,w0,w1,w10,w2,w4],[w11,w0,w1,w10,w2,w4,w27],[w11,w0,w1,w10,w2,w6,w3],[w0,w614,w1,w2,w4,w3],[w11,w94,w1,w2,w4,w3],[w11,w0,w1,w2,w6,w27],[w11,w0,w1,w2,w81,w3],[w528,w0,w1,w2,w4,w3],[w11,w0,w1,w2,w116,w3],[w83,w9,w11,w0,w1,w2,w4],[w542,w0,w1,w2,w4,w3],[w9,w11,w0,w1,w52,w2,w3],[w11,w0,w1,w52,w2,w3],[w9,w11,w0,w1,w2,w6,w3],[w9,w11,w0,w1,w2,w6],[w11,w0,w1,w2,w6,w51,w3],[w11,w82,w0,w1,w2,w6,w3],[w11,w1,w2,w6,w38,w3],[w22,w11,w0,w1,w2,w6,w3],[w22,w11,w0,w1,w2,w3],[w22,w11,w1,w2,w6,w3],[w11,w0,w1,w44,w2,w6,w3],[w11,w0,w1,w2,w6,w34,w3],[w29,w11,w0,w1,w2,w6,w3],[w29,w11,w0,w1,w2,w3],[w37,w11,w0,w1,w2,w6,w3],[w18,w0,w1,w2,w732,w4,w3],[w550,w18,w0,w1,w2,w4,w3],[w273,w0,w1,w2,w55,w4,w3],[w87,w273,w0,w1,w2,w4,w3],[w39,w18,w1,w2,w4,w3],[w332,w18,w0,w2,w4,w3],[w170,w0,w1,w2,w55,w4,w3],[w170,w0,w1,w55,w4,w3],[w82,w0,w1,w2,w55,w4,w3],[w18,w0,w1,w2,w302,w4,w3],[w18,w0,w1,w2,w55,w6,w4],[w0,w23,w1,w2,w55,w4,w3],[w0,w1,w12,w2,w55,w4,w3],[w0,w1,w10,w2,w55,w4,w3],[w0,w1,w10,w55,w4,w3],[w9,w0,w1,w55,w4,w3],[w0,w1,w2,w302,w55,w4,w3],[w0,w1,w2,w302,w4,w3],[w426,w0,w1,w2,w4,w3],[w0,w1,w2,w55,w6,w4,w3],[w0,w1,w2,w55,w6,w4],[w68,w0,w1,w2,w55,w4],[w49,w18,w1,w2,w4,w3],[w18,w0,w1,w2,w89,w3],[w67,w87,w0,w1,w2,w4,w3],[w67,w87,w0,w1,w4,w3],[w18,w0,w283,w1,w2,w4,w3],[w87,w82,w0,w1,w2,w4,w3],[w87,w18,w0,w1,w2,w6,w4],[w0,w283,w1,w2,w4,w3],[w87,w0,w23,w1,w2,w4,w3],[w9,w87,w0,w1,w4,w3],[w87,w0,w1,w2,w6,w4,w3],[w22,w18,w1,w2,w4,w3],[w18,w0,w1,w2,w135,w4,w3],[w192,w18,w0,w1,w2,w4,w3],[w99,w18,w0,w1,w12,w2,w3],[w99,w18,w0,w1,w2,w6],[w0,w1,w2,w715,w4,w3],[w99,w0,w63,w1,w2,w4,w3],[w28,w99,w0,w1,w2,w4,w3],[w99,w0,w1,w12,w2,w3],[w99,w0,w1,w2,w6,w3],[w62,w18,w0,w2,w4,w3],[w18,w0,w1,w2,w84,w4,w3],[w120,w18,w0,w1,w2,w4,w3],[w217,w18,w0,w1,w2,w4],[w217,w0,w1,w2,w4],[w0,w1,w375,w2,w4,w3],[w490,w0,w1,w2,w4,w3],[w264,w18,w0,w1,w2,w4,w3],[w18,w0,w63,w1,w2,w6,w4],[w0,w358,w1,w2,w4,w3],[w352,w0,w1,w2,w4,w3],[w18,w0,w1,w2,w108,w4,w3],[w18,w0,w1,w2,w25,w4],[w28,w18,w0,w1,w2,w6,w4],[w0,w1,w377,w2,w4,w3],[w484,w0,w1,w2,w4,w3],[w18,w0,w1,w2,w136,w4,w3],[w262,w18,w0,w1,w2,w4,w3],[w18,w0,w23,w1,w2,w6],[w0,w1,w12,w2,w397,w4,w3],[w0,w1,w2,w397,w4,w3],[w319,w0,w1,w12,w2,w4,w3],[w319,w0,w1,w2,w4,w3],[w13,w18,w0,w1,w12,w2,w3],[w0,w630,w1,w2,w4,w3],[w585,w0,w1,w2,w4,w3],[w18,w1,w2,w109,w4,w3],[w31,w18,w0,w2,w4,w3],[w18,w107,w1,w2,w4,w3],[w18,w1,w2,w4,w38,w3],[w18,w0,w1,w2,w4,w34,w3],[w29,w18,w0,w1,w2,w4,w3],[w18,w1,w2,w6,w4,w38],[w22,w18,w1,w2,w6,w4],[w18,w0,w1,w2,w6,w4,w34],[w29,w18,w0,w1,w2,w6,w4],[w35,w1,w2,w4,w3,w118],[w478,w0,w1,w2,w4,w3],[w113,w0,w1,w12,w4,w3],[w324,w0,w1,w2,w4,w3],[w0,w1,w2,w691,w4,w3],[w13,w0,w1,w133,w4,w3],[w13,w113,w0,w1,w4,w3],[w259,w0,w1,w2,w4,w3],[w462,w0,w133,w4,w3],[w259,w0,w1,w133,w4,w3],[w0,w1,w154,w2,w4,w3],[w324,w113,w0,w1,w4,w3],[w113,w0,w1,w154,w4,w3],[w0,w50,w2,w4,w60,w3],[w139,w0,w50,w2,w4,w3],[w0,w50,w12,w2,w4,w3],[w0,w50,w2,w4,w310,w3],[w141,w0,w50,w2,w4,w3],[w13,w0,w50,w2,w4,w3],[w0,w50,w2,w6,w4],[w0,w151,w12,w2,w4,w3],[w13,w0,w151,w2,w4,w3],[w0,w1,w2,w88,w4,w60,w3],[w139,w0,w1,w2,w88,w4,w3],[w0,w1,w289,w2,w4,w3],[w258,w0,w1,w2,w4,w3],[w0,w1,w2,w88,w6,w4],[w469,w0,w1,w2,w4,w3],[w0,w1,w378,w2,w51,w4,w3],[w0,w1,w2,w4,w409,w3],[w258,w0,w1,w2,w51,w4,w3],[w0,w1,w12,w2,w51,w3],[w13,w0,w1,w2,w51,w3],[w82,w0,w1,w2,w51,w3],[w22,w0,w1,w2,w51,w3],[w0,w1,w378,w2,w51,w3],[w0,w1,w2,w51,w409,w3],[w418,w0,w1,w2,w51,w3],[w258,w0,w1,w2,w51,w3],[w0,w1,w196,w2,w4,w3],[w66,w1,w2,w101,w4,w3],[w66,w35,w1,w2,w4,w3],[w470,w0,w1,w2,w4,w3],[w66,w0,w1,w44,w2,w6,w4],[w66,w0,w1,w2,w6,w4,w34]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6_7 : LevelN true s13_T 6 s13_d_6_7 := levelStep_fast (nl := 1130) (nx := s13_x_5) (decHints s13_P 2188 [4890651076207162672,97895179709559087,1171239382015873025,4689447005064567041,4465681408810938946,16110573371378975781,13815236219610153811,4845787341003732405,16304506146630222049,1244401215920472081,4998910826370830596,6628050381858488545,17389487924759624027,77704704012014909,4932655475392250128,4832637598683050547,11846404625546027999,6567049998188535716,8747465956897466315,1021395311273461572,17880380162191632987,16134477699028742717,13354262904254101331,12404078942315953653,10656145794210218274,17952127934652473148,4774979587902567741,4774627436547719694,17430265078365727268,16137309992156857613,4467100101218530883,8283595199885860661,12956780621866614258,10754030021896107452,16094674563268946267,2717274055628442195,13205643741692473522,17447336242537427173,4491179181305701949,10445062853056729920,6057357188597625843,17655269442903229764,4901075287960467005,17955363960110071283,2963569094875698749,218252917200210325,4463966942148890811,3715722654411598742,3537067544680653585,11025938767820710193,81366257889316880,4616480786286186512,2308994649301160163,13131927395333391505,13669630863201997209,2167437418089583136,4904435675400774212,16083275879903872051,7196504016735325283,5000085841385484468,5300047430222947886,16510847217999040576,8598792078324011296,4466836215388199856,6750928918385358310,7224057537522311698,3616641336234894303,2311436273268896338,5279982454119997668,4675598499096839718,221066859247517923,765440271793258547,3765872381266969121,1158100352116076099,16072894373121233188,10850861718031470707,1554606504212824546,1009088174885000211,135834302922433025,4465626060453445950,6773943817021284903,16155013793902178563,3545198085913656817,5133527672504189986,10530950706651041284,3315775540916253920,16430896020480872725,1153228226441024640,7522383895499759632,8349574821835054602,5323320736280207174,2162046770565677243,3832005184225932987,16590684075687289171,4464773971623318324,5073432384991466870,7007849950155239905,91253169014825254,2489701359605020417,5364595475902107907,17600670091742023940,72914174921171984,5919227604133495809,5769397309453041936,2338868242273162530,10826078464952577538,7018314738272994902,7072498603652940592,10531987828458529504,7666216212911665701,1018981257904022016,4910132386060313105,12868822573514442310,2497032651600486176,144152854441120783,1522219010547130385,2526537129204048465,2531587109303775511,2310364209698988307,9870736792363040,2355693433275814146,144130722437670226,158438161267175441,1379508990244884512,1432191620703445601,144156836882304992,2170929748611571729,2170770353663385829,1248115163515719696,76596386131545637,2530498721820513059,1257121126390177822,17332980593461314167,17326692735251448059,4633768468276107069,37118826516004345,518838307407528208,13493210954058306624,2899745322588718317,18191128803089309556,3694196829271315261,321026468127928599,3765926157750571779,16429205181768941046,3707703008607604240,3523073016047132996,3971665880135437891,1925433835640800785,17601842870045561886,17779672790950278973,4937035265100191805,9529687458921856500,5147921718791114907,12355418874072532084,1982673758204504849,9502366546144780087,9502339178435198461,3737926384157212751,3823929033115107587,15496723325779982,4466871399729914694,2419522655615181171,1306326536219267358,5382718913641517909,1089365544945070149,3986267462753661232,2469141662608093764,8841425987320253207,12761710553358153489,12761714052113805866,16089022884207678538,1228992609186694035,13911868238020342923,14141905703796735050,6430567708275733071,13205707157819929666,1779557676623532410,4615909193919907604,4675033565424065220,1014475704610578315,12980015641487780980,5382112404916842778,8736407408961942644,1689431643666265055,8688533809664440078,8223701906078555911,16519802056612593138,4995692120326075456,1170936884296426014,240676570007740673,11042252388679763040,9502502482152079883,80984227321]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_8 : List (List Nat) := [[w66,w29,w0,w1,w2,w6,w4],[w66,w37,w0,w1,w2,w6,w4],[w0,w126,w2,w84,w4,w3],[w120,w0,w126,w2,w4,w3],[w0,w126,w12,w2,w4,w3],[w13,w0,w126,w2,w4,w3],[w62,w0,w2,w84,w4,w3],[w62,w120,w0,w2,w4,w3],[w62,w0,w12,w2,w4,w3],[w13,w62,w0,w2,w4,w3],[w62,w0,w10,w2,w4,w3],[w9,w62,w0,w2,w4,w3],[w62,w0,w2,w6,w4,w3],[w120,w0,w1,w2,w84,w4,w3],[w0,w1,w12,w2,w84,w4,w3],[w0,w1,w12,w84,w4,w3],[w13,w0,w1,w84,w4,w3],[w0,w1,w10,w2,w84,w4,w3],[w0,w1,w10,w84,w4,w3],[w9,w0,w1,w84,w4,w3],[w0,w1,w2,w296,w84,w4,w3],[w0,w1,w2,w296,w4,w3],[w437,w0,w1,w2,w4,w3],[w0,w1,w2,w84,w6,w4,w3],[w539,w0,w1,w2,w4,w3],[w13,w120,w0,w1,w4,w3],[w9,w120,w0,w1,w4,w3],[w120,w0,w1,w2,w6,w4,w3],[w13,w225,w0,w1,w2,w3],[w225,w0,w1,w2,w6,w3],[w0,w1,w12,w2,w297,w4,w3],[w0,w1,w2,w297,w4,w3],[w13,w45,w0,w1,w12,w2,w3],[w544,w0,w1,w2,w4,w3],[w39,w45,w0,w1,w2,w4,w3],[w39,w45,w1,w2,w4,w3],[w45,w49,w0,w1,w2,w4,w3],[w45,w49,w1,w2,w4,w3],[w22,w45,w1,w2,w4,w3],[w45,w0,w1,w2,w4,w34,w3],[w29,w45,w0,w1,w2,w4,w3],[w0,w195,w2,w42,w4,w3],[w0,w1,w670,w2,w4,w3],[w213,w0,w1,w2,w6,w4,w3],[w502,w0,w1,w2,w4,w3],[w264,w0,w2,w42,w4,w3],[w559,w0,w1,w2,w4,w3],[w0,w639,w1,w2,w4,w3],[w265,w0,w1,w2,w6,w4],[w191,w0,w2,w4,w3],[w9,w0,w63,w1,w2,w6,w4],[w22,w0,w63,w1,w2,w4,w3],[w0,w1,w2,w6,w4,w408,w3],[w0,w1,w2,w4,w408,w3],[w340,w0,w1,w2,w4,w3],[w93,w1,w2,w4,w60,w3],[w139,w93,w1,w2,w4,w3],[w93,w0,w23,w2,w4,w3],[w93,w0,w1,w12,w2,w4,w3],[w13,w93,w0,w1,w2,w4,w3],[w0,w56,w2,w42,w4,w3],[w35,w0,w1,w2,w42,w4,w3],[w43,w0,w1,w2,w42,w4,w3],[w13,w0,w1,w2,w102,w3],[w354,w0,w1,w2,w102,w4,w3],[w424,w0,w1,w2,w4,w3],[w525,w0,w1,w2,w102,w4,w3],[w0,w623,w1,w2,w4,w3],[w0,w149,w1,w10,w2,w4,w3],[w9,w0,w149,w1,w2,w4,w3],[w86,w79,w0,w2,w4,w3],[w79,w0,w2,w4,w3,w16],[w79,w0,w1,w12,w2,w4,w3],[w13,w79,w0,w1,w2,w4,w3],[w79,w0,w1,w10,w2,w4,w3],[w9,w79,w0,w1,w2,w4,w3],[w79,w0,w1,w2,w6,w4,w3],[w13,w0,w1,w2,w108,w3],[w0,w1,w10,w2,w108,w4,w3],[w9,w0,w1,w2,w108,w4,w3],[w0,w1,w2,w237,w4,w3],[w0,w1,w12,w2,w4,w104],[w13,w0,w1,w2,w4,w104],[w208,w0,w1,w2,w4,w3],[w0,w2,w25,w4,w16],[w0,w1,w12,w2,w25,w4,w3],[w13,w0,w1,w2,w25,w4,w3],[w0,w1,w10,w2,w25,w4],[w9,w0,w1,w2,w25,w4],[w256,w0,w1,w2,w4,w3],[w0,w1,w2,w25,w6,w4],[w352,w0,w1,w2,w25,w4],[w208,w0,w1,w2,w25,w4],[w86,w0,w2,w25,w4],[w0,w1,w2,w25,w33,w4],[w0,w1,w12,w2,w25,w4],[w13,w0,w1,w2,w25,w4],[w0,w1,w2,w237,w25,w4],[w256,w0,w1,w2,w25,w4],[w28,w0,w114,w2,w4,w3],[w28,w0,w10,w2,w4,w16],[w28,w0,w2,w6,w4,w16],[w28,w0,w2,w17,w4,w3],[w28,w0,w2,w17,w3],[w35,w28,w0,w1,w2,w4,w3],[w28,w61,w0,w1,w2,w4,w3],[w28,w43,w0,w1,w2,w4,w3],[w28,w0,w1,w2,w47,w4,w3],[w39,w28,w0,w1,w2,w4,w3],[w28,w26,w0,w1,w2,w4,w3],[w28,w49,w0,w1,w2,w4,w3],[w28,w0,w1,w52,w2,w4,w3],[w28,w9,w0,w1,w2,w6,w4],[w0,w1,w2,w6,w4,w249,w3],[w0,w1,w2,w4,w249,w3],[w22,w28,w0,w1,w2,w4,w3],[w553,w0,w1,w2,w4,w3],[w13,w348,w0,w1,w2,w4,w3],[w347,w0,w1,w114,w2,w4,w3],[w481,w0,w1,w2,w4,w3],[w508,w0,w1,w114,w2,w4,w3],[w14,w0,w56,w2,w4,w3],[w320,w0,w1,w2,w4,w3],[w0,w1,w675,w2,w4,w3],[w0,w1,w56,w10,w2,w4,w3],[w9,w0,w1,w56,w2,w4,w3],[w0,w1,w56,w2,w6,w3],[w144,w0,w1,w10,w2,w4,w3],[w9,w144,w0,w1,w2,w4,w3],[w355,w0,w1,w2,w136,w4,w3],[w355,w0,w1,w2,w4,w3],[w0,w1,w10,w2,w136,w4,w3],[w0,w1,w2,w402,w136,w4,w3],[w0,w1,w2,w402,w4,w3],[w425,w0,w1,w2,w4,w3],[w569,w0,w1,w2,w4,w3],[w0,w1,w661,w2,w4,w3],[w563,w0,w1,w2,w4,w3],[w0,w1,w2,w384,w4,w3],[w145,w0,w1,w10,w2,w4],[w85,w0,w23,w2,w4,w3],[w0,w23,w2,w33,w4,w3],[w14,w0,w23,w10,w2,w4],[w14,w0,w23,w2,w6],[w39,w0,w23,w1,w2,w4,w3],[w0,w1,w10,w2,w403,w4,w3],[w0,w1,w2,w403,w4,w3],[w9,w0,w23,w1,w10,w2,w4],[w49,w0,w23,w1,w2,w4,w3],[w0,w1,w662,w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6_8 : LevelN true s13_T 6 s13_d_6_8 := levelStep_fast (nl := 1130) (nx := s13_x_5) (decHints s13_P 2551 [16071967449188392722,2171687385911946131,16168228456010625302,1157458227561390627,2525998297105097371,2743028838913081856,7053312266355139122,2307550971185464849,14933408736856114786,459381390721488416,2477285600199057410,6978677225970081999,5899450065143357792,2168098555005906416,6998474931950347782,7179546037771659810,2743367299001016673,6993562499714261024,2384117423422940127,2539502437692088801,2752315107976421990,7373800048912556594,1166435675904841267,3053776118893654017,12754477956691337776,13997493457262871081,1239107960785993760,1372250311965794054,7084199597534478372,5919526855976834065,6994950414672425186,5827700134685039447,1163636581054423552,17753788286361477136,6502617467552418365,148636864717390050,4689971256428982786,10473235840814896,1252563784371802370,16806856223927169652,4996286422544525172,7205794123759692574,9961381865619404391,17339948597508111394,15787999558692387389,16071556923471995871,444235623094573731,69788408599294000,2535528660705852929,15833054348062770,231433115305775364,13000630050435344,16159518343623999748,1247515789553975361,2314309555570410293,6129680827793174560,9439564310569288465,4463120358962773491,7931774972061581361,217334983638069333,2310367581451649507,3459063655071748608,5594560551877755907,12762642792837039355,11808160047842975499,3164351588593743,5062049503327292948,2161885068513819486,76562569176813858,4673115673482765585,226094788479958516,360493582002011918,17294104112808311566,3602950189660224353,4399436366817149967,3531139742453439268,12718589820156370787,2306407128551345087,8876108955514044481,135760091525266352,15082573095159923232,4674808843898716419,4827931372838762496,1431919145439859168,16090001638762236676,12961161039129654195,11178501633065923765,6139057417739678784,16070164747877634064,325197076788941491,16085737139148669444,3521853598525686707,2400537907228332511,6935938249990070145,564705325802714688,7480849868233138273,17800675297665246854,8302228687352781357,12961078490756036369,16116994619634356489,1009092190764152145,12339287113576223537,523546429302786016,1189039628096308739,7052979201306001664,4463554580412500584,14272300918779339211,12913334241106531526,13784407625666325274,16258382649368830218,16950968468673030242,9444345294805474832,16259704829683614115,7003959510758869602,12301734913639520262,1131493149412255878,9301623046771119048,2738758347080720844,2162015894813155936,440801256932688150,2162018848233381894,17920078603337339697,11664428595586993213,10032962182752174219,16072785088728866305,577239064902829905,10022875747330416904,74503874316387295,16073687660443343025,1365579681662285507,11736182754480424136,6995830228791630727,14504984049868595,1408240405648622559,12914216209399907203,12411340444962131514,4360544228392844790,16630811448601220624,9692281225648098320,1157883602898291558,12144986298136428851,9804633834709889512,5899997566986027137,3968566354505576725,4465369710283585297,9302030858471346491,4051129790736859361,1431864010725228824,1153224366194149512,1563838945287783198,16076940144367420174,16085974127759031475,423680549816880835,4465516802007371842,382830664506752908,11258429194434191421,3675336079369752321,12961355595679596816,17343644798344440641,15045468560613403453,8577668572147315715,429273585613332746,16069974028291935429,6377379655034402675,9227894138649768273,296461252149774376,125532608338739457,4690011172424978448,288271037776567054,4786054057624868,845346394981011490,4463220063025476068,12957946826040475693,2162022192338906635,10796218591658982897,2163435578297843209,1527663518136131362,17857862147784048930,382029647535913517,4301057757010252767,4463457947291088640,2892113801608594077,16112676136183341627,15267080768623224275,13540685755642303017,3678882318655946800,6995288844908168192,3578957919539966176,1585655197517164803,63914753512243507,3702823252427608128,1228991088873571750,6989876206632194134,321477757216231686,1014511902767714368,1153766908861014084,14374380228371216,432656428925124913,805575137916302851,1134630036248289296,16077292264987901424,17383913253684249299,12990830847712152893,14982699698597269992,72210600948338193,16937494918984688607,15266954323646484640,1876327036903882420,14704759924292954654,9286768975669354257,5899658937301721019,4464129617379062732,4464824369368761902,2377983824230604606,2214562091786167263,16986174837937090826,1918727715700194064,1402417187253260304,13746925459529317120,1165993602761900107,8555563102686552321,6]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_9 : List (List Nat) := [[w9,w0,w23,w1,w2,w6],[w22,w0,w23,w1,w2,w6,w3],[w0,w23,w1,w2,w6,w34,w3],[w29,w0,w23,w1,w2,w6,w3],[w457,w0,w1,w2,w4,w3],[w0,w1,w2,w733,w4,w3],[w592,w0,w1,w2,w4,w3],[w489,w0,w1,w2,w4,w3],[w35,w0,w64,w1,w2,w4,w3],[w13,w0,w64,w1,w12,w2,w3],[w43,w0,w64,w1,w2,w4,w3],[w0,w1,w2,w400,w4,w3],[w338,w0,w1,w2,w4,w3],[w122,w0,w1,w12,w2,w4,w3],[w13,w122,w0,w1,w2,w4,w3],[w122,w0,w1,w2,w6,w4],[w0,w1,w2,w717,w4,w3],[w35,w0,w1,w2,w4,w3,w16],[w0,w1,w44,w2,w4,w16],[w190,w0,w1,w2,w4,w3],[w0,w1,w12,w2,w17,w3],[w43,w0,w1,w2,w4,w3,w16],[w0,w1,w2,w47,w4,w16],[w165,w0,w1,w2,w4,w3],[w0,w1,w2,w692,w4,w3],[w13,w0,w1,w2,w17,w3],[w0,w1,w10,w2,w109,w4,w16],[w39,w0,w1,w10,w2,w4,w16],[w31,w0,w10,w2,w4,w16],[w26,w0,w1,w10,w2,w4,w16],[w26,w0,w1,w2,w4,w16],[w143,w0,w1,w10,w2,w4],[w70,w0,w1,w10,w2,w4],[w447,w0,w1,w2,w4,w3],[w467,w0,w1,w2,w4,w3],[w579,w0,w1,w2,w4,w3],[w0,w1,w232,w2,w4,w3],[w70,w0,w1,w2,w4,w60,w3],[w139,w70,w0,w1,w2,w4,w3],[w70,w0,w1,w2,w6,w4],[w0,w1,w2,w6,w4,w38,w16],[w22,w0,w1,w2,w6,w4,w16],[w0,w1,w2,w6,w4,w34,w16],[w29,w0,w1,w2,w6,w4,w16],[w29,w0,w1,w2,w4,w16],[w148,w0,w1,w2,w17,w4,w3],[w112,w0,w1,w2,w4,w3],[w216,w0,w1,w2,w17,w4,w3],[w0,w1,w153,w2,w17,w4,w3],[w0,w1,w2,w4,w309,w3],[w165,w0,w1,w2,w17,w4,w3],[w148,w0,w1,w2,w17,w3],[w0,w1,w2,w17,w137,w3],[w112,w0,w1,w2,w17,w3],[w216,w0,w1,w2,w17,w3],[w0,w1,w153,w2,w17,w3],[w0,w1,w2,w17,w309,w3],[w253,w0,w1,w2,w17,w3],[w165,w0,w1,w2,w17,w3],[w445,w0,w1,w2,w4,w3],[w281,w0,w1,w12,w2,w4,w3],[w13,w281,w0,w1,w2,w4,w3],[w580,w0,w1,w2,w4,w3],[w0,w1,w379,w2,w4,w3],[w323,w0,w1,w2,w4,w3],[w448,w0,w1,w2,w4,w3],[w260,w0,w1,w2,w4,w3],[w0,w1,w380,w2,w4,w3],[w72,w35,w0,w1,w2,w4,w3],[w325,w0,w1,w2,w4,w3],[w72,w43,w0,w1,w2,w4,w3],[w459,w0,w1,w2,w4,w3],[w85,w0,w1,w2,w134,w4,w3],[w0,w1,w2,w134,w4,w3],[w549,w85,w0,w1,w2,w4,w3],[w345,w0,w1,w2,w4,w3],[w85,w1,w2,w4,w60,w3],[w139,w85,w1,w2,w4,w3],[w85,w0,w1,w12,w2,w4,w3],[w13,w85,w0,w1,w2,w4,w3],[w85,w0,w1,w2,w6,w4],[w276,w0,w1,w2,w33,w4,w3],[w276,w0,w1,w2,w4,w3],[w523,w0,w1,w2,w33,w4,w3],[w0,w1,w2,w33,w4,w60,w3],[w139,w0,w1,w2,w33,w4,w3],[w0,w1,w12,w2,w33,w4,w3],[w0,w1,w12,w33,w4,w3],[w141,w0,w1,w2,w33,w4,w3],[w13,w0,w1,w33,w4,w3],[w0,w1,w10,w2,w33,w4],[w0,w1,w2,w200,w33,w4,w3],[w0,w1,w2,w200,w4,w3],[w419,w0,w1,w2,w33,w4,w3],[w460,w0,w1,w2,w4,w3],[w0,w1,w2,w33,w6,w4],[w491,w0,w1,w2,w4,w3],[w503,w0,w1,w2,w4,w3],[w13,w0,w227,w1,w4,w3],[w485,w0,w1,w2,w4,w3],[w0,w1,w2,w747,w4,w3],[w0,w1,w12,w2,w293,w4,w3],[w0,w1,w2,w293,w4,w3],[w35,w14,w0,w1,w2,w4,w3],[w14,w0,w1,w44,w2,w4],[w504,w0,w1,w2,w4,w3],[w14,w43,w0,w1,w2,w4,w3],[w14,w0,w1,w2,w47,w4],[w14,w0,w1,w10,w2,w109,w4],[w39,w14,w0,w1,w10,w2,w4],[w31,w14,w0,w10,w2,w4],[w26,w14,w0,w1,w2,w4],[w14,w0,w1,w2,w6,w4,w38],[w22,w14,w0,w1,w2,w6,w4],[w140,w14,w0,w2,w6,w4],[w14,w0,w1,w2,w6,w4,w34],[w29,w14,w0,w1,w2,w6,w4],[w29,w14,w0,w1,w2,w4],[w0,w1,w2,w101,w178,w4,w3],[w61,w0,w1,w2,w101,w4,w3],[w0,w1,w12,w2,w395,w4,w3],[w9,w0,w1,w2,w101,w4,w3],[w0,w1,w2,w395,w4,w3],[w35,w0,w1,w12,w2,w7,w3],[w0,w1,w12,w2,w156,w4,w3],[w35,w0,w1,w2,w178,w4,w3],[w35,w142,w0,w1,w2,w4,w3],[w35,w0,w1,w2,w4,w3,w179],[w35,w61,w0,w1,w2,w4,w3],[w35,w0,w1,w660,w2,w4,w3],[w35,w0,w648,w1,w2,w4,w3],[w35,w0,w1,w2,w4,w3,w772],[w35,w0,w1,w2,w156,w4,w3],[w0,w1,w2,w156,w4,w3],[w35,w0,w1,w2,w4,w3,w27],[w35,w9,w0,w1,w2,w4,w3],[w278,w0,w1,w12,w2,w4,w3],[w591,w0,w1,w12,w2,w4,w3],[w0,w1,w12,w2,w4,w312],[w0,w1,w12,w2,w155,w4,w3],[w0,w1,w12,w2,w155,w4],[w142,w61,w0,w1,w2,w4,w3],[w0,w100,w1,w12,w2,w3],[w1,w2,w246,w4,w3],[w74,w0,w1,w2,w4,w3],[w74,w1,w2,w4,w3],[w606,w0,w1,w12,w2,w4,w3],[w576,w0,w1,w2,w4,w3],[w94,w0,w1,w12,w2,w4,w3],[w13,w0,w1,w2,w174,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6_9 : LevelN true s13_T 6 s13_d_6_9 := levelStep_fast (nl := 1130) (nx := s13_x_5) (decHints s13_P 2515 [7197049535299730934,2157512226441608690,6991259947978907605,14320810275519209230,1602786653073456639,3666041026548996114,3315600485497316576,3463289076701145890,1022622985941618704,4621256240885141824,4522313676699153,4914378352674874113,706856900024668213,1373847762428297488,2874386397598330896,1153371084049944626,4900215755195613456,4463723180834022367,4463596387945755806,279013256650327182,2162605303972904439,13708379142366596611,17371616525807608546,17500493320794656317,16075870118012315377,13146260706876066611,2310632483045445226,8133630055610003985,3737968165656911733,7837943397841597244,2489133760044588951,3522200226435176215,4463370935297511779,16569340329968099087,3536222912798596595,3671523525186202467,231669505439563790,3477635493035729678,1517205177646514992,17551384315471212819,3976926059476229949,16083232982033641747,12716953564196254049,17572791703279710494,1651518408068685683,3312121496419571230,8148822887693160859,573047210877365009,16117120804373029136,1799491377481773665,4466083718003679147,2270059738675522447,6981066703499116022,1161392090100340497,6021099358388687729,17595812453076238608,4612605430802390845,3846376804258480400,2594373415689338958,17799352607388468546,1212380872735443757,17452382132484772368,16084358406038859581,16074234521179782131,2481738970489425395,4466431598248459087,17572903856913900003,16420006383480491519,2414497706321768842,2662539923408820248,17762620800059241439,16650201479496073021,4463437624961412993,2193623414215571204,1156945412346610911,9310665559979009,13006728092337552194,9313529735556348679,13488563459272850227,8440047182929924579,3708733538547472625,13526979252109535639,13517474832238738331,16842215497634062223,11031875274139749297,8313730646043591903,3272184656447201171,3708733567807132049,12713586517253122455,11219243887604136891,11077725800030256057,8905643399182344600,17983946142087995670,7788678863573188685,16103470251107022743,17655481888761412612,4499602318875394125,17556143485036336691,67889406546268237,8751357619721190195,8632423080355824863,13485733137038276147,10645158418912174011,1384608606576463347,14191747267876053774,2172952439500222691,12827382269203210515,6773699713460876297,289360881623777828,9289815491882487,288290175871701810,4866128476195663889,3464639496742782688,2449976906171303441,4465251820038600016,8088542331848186017,2306423622682067679,1171569635491131399,2449976906171576219,11253915708632137808,16320485188798788486,16083246119802769713,86779015139116240,3950567079300567041,5616833586034462195,77687373893430561,12890428449586630673,1026896560993394504,306611945260057600,22885192142831680,5048042618542624276,4991700186192718430,12916690916694351652,1503995435087561776,5617130114537235010,4464219608551974001,14114056429441835469,2594373415692665652,2180644578921615426,626251360240945995,4185215768904960771,17307346651767837919,16084800811911074125,2656860055720374036,16099388748564056577,1316141331293423056,14288852524980824049,2471900900728185444,9449923207047459197,17537267002799956193,4229793554734804237,1004772493144306226,16221105907828048765,14461986465695790275,14114055930070901526,235277558163193927,1593765336622608641,7083583236895977825,16357373188709229451,10164044917170702016,17501344659968155460,1289119170619863629,5616592227171453982,829311033477947202,2526520495034274082,4612588941667799106,16384398166857941264,1226177717820797203,1026839411034501952,6999178362509918256,10046548271461831441,1330651559437009924,1155370191837416466,1480304085987950987,6944663054565380865,16090348654923500640,5505270139454467266,1374197124752737190,10020703453929607249,6935045144966152769,14275843268351242288,12775597655001006851,16114528153659708190,2212981221967056307,16096169362377279137,9846577272653663012,2657030022724913674,18258120504852003493,18035806735647632429,14109456733517672781,1264989089062320147,17745273152654641170,9317373553065471549,12759762144612263135,17459880452564131261,10037508599365824689,5497900161721977995,4463719099621306895,5827460147228761972,1190384065675524082,12233329364493682432,3967582376965001846,436293146002020096,2170737092331910478,82620350642631716,17519284580880823519,17593787397221393472,17369296290820596557,4776704980390515533,1464838085029773330,4666928348425102384,4963861766364996705,6937008934545650754,1181179590135645540,3809769330524053526,5058913555292620390,6063555046290899472,238125235585419301,4655349893537418740,13262307016593170183,8680426014115954953,14306681890415146270,13849498973565562710,16750582502864530932,14426401267734252386,2452041842427694724,1018009438806287003,2184775805320700851,5765734592315008480,17610306017470709828,10614404760240139789,17610310895328424164,5275086548123296589,5616522429925117428,8386517537728644291,64349145097324836,1014508457384218132,329400905689465060,883795437683007266,210465]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_10 : List (List Nat) := [[w77,w100,w1,w2,w4,w3],[w77,w0,w1,w2,w4,w3,w251],[w77,w0,w1,w2,w47,w4,w3],[w182,w0,w100,w1,w2,w4,w3],[w37,w0,w100,w1,w2,w4,w3],[w13,w0,w361,w1,w2,w4,w3],[w0,w361,w1,w2,w4,w3],[w9,w0,w100,w1,w2,w4,w3],[w13,w0,w1,w2,w247,w4,w3],[w119,w43,w1,w2,w4,w3],[w119,w0,w1,w2,w47,w4,w3],[w187,w43,w0,w1,w2,w4,w3],[w182,w43,w0,w1,w2,w4,w3],[w37,w43,w0,w1,w2,w4,w3],[w204,w43,w0,w1,w2,w4,w3],[w13,w271,w0,w1,w2,w4,w3],[w43,w0,w1,w672,w2,w4,w3],[w511,w43,w0,w1,w2,w4,w3],[w43,w0,w1,w2,w4,w3,w776],[w271,w43,w0,w1,w2,w4,w3],[w271,w0,w1,w2,w4,w3],[w43,w0,w1,w2,w4,w3,w27],[w9,w43,w0,w1,w2,w4,w3],[w13,w594,w0,w1,w2,w4,w3],[w13,w0,w1,w2,w4,w311],[w13,w0,w1,w2,w238,w4,w3],[w13,w0,w1,w2,w238,w4],[w187,w0,w372,w2,w4,w3],[w187,w0,w1,w2,w47,w4,w3],[w13,w570,w0,w1,w2,w4,w3],[w13,w616,w1,w2,w4,w3],[w13,w279,w0,w1,w2,w4,w3],[w13,w279,w1,w2,w4,w3],[w182,w0,w364,w2,w4,w3],[w13,w147,w0,w1,w2,w4,w3],[w13,w0,w1,w52,w2,w3],[w37,w0,w1,w2,w4,w251],[w37,w0,w1,w2,w47,w4],[w37,w0,w284,w1,w2,w4,w3],[w37,w147,w0,w1,w2,w4,w3],[w147,w0,w1,w2,w4,w3],[w37,w0,w1,w4,w34,w3],[w37,w0,w1,w52,w2,w3],[w13,w605,w0,w1,w2,w4,w3],[w13,w607,w0,w1,w2,w4,w3],[w13,w0,w1,w2,w81,w3],[w204,w0,w1,w2,w47,w4],[w254,w13,w0,w1,w2,w4,w3],[w0,w1,w2,w47,w742,w4,w3],[w254,w0,w1,w2,w47,w4,w3],[w254,w0,w1,w2,w4,w3],[w0,w1,w2,w47,w4,w27],[w9,w0,w1,w2,w47,w4],[w39,w13,w0,w1,w2,w4,w3],[w13,w0,w2,w48,w4,w3],[w31,w13,w0,w2,w4,w3],[w13,w94,w0,w1,w2,w4,w3],[w13,w357,w0,w1,w2,w4,w3],[w13,w49,w0,w1,w2,w4,w3],[w39,w0,w1,w2,w109,w4,w3],[w0,w2,w109,w48,w4,w3],[w26,w0,w1,w2,w109,w4,w3],[w9,w0,w1,w2,w109,w4,w3],[w0,w1,w10,w2,w301,w4,w3],[w39,w0,w1,w10,w2,w248,w3],[w39,w0,w1,w10,w2,w36,w3],[w0,w1,w10,w2,w36,w4,w3],[w0,w1,w10,w2,w36,w3],[w39,w0,w2,w48,w4,w3],[w39,w31,w0,w1,w2,w4,w3],[w39,w31,w0,w2,w4,w3],[w39,w26,w0,w1,w2,w4,w3],[w39,w9,w0,w1,w2,w4,w3],[w39,w0,w365,w1,w2,w4,w3],[w39,w0,w1,w2,w248,w3],[w39,w0,w1,w2,w36,w3],[w0,w1,w2,w36,w4,w3],[w0,w1,w2,w36,w3],[w39,w1,w2,w4,w60,w3],[w139,w39,w1,w2,w4,w3],[w39,w0,w1,w2,w6,w4,w3],[w26,w0,w2,w48,w4,w3],[w31,w26,w0,w1,w2,w4,w3],[w31,w0,w10,w2,w25,w4],[w31,w26,w0,w2,w4,w3],[w31,w9,w0,w2,w4,w3],[w31,w0,w2,w6,w4,w3],[w26,w9,w0,w1,w2,w4],[w184,w26,w0,w1,w2,w4,w3],[w207,w26,w0,w1,w2,w4,w3],[w586,w0,w1,w2,w4,w3],[w461,w26,w0,w1,w2,w4,w3],[w26,w0,w1,w2,w4,w27],[w26,w0,w1,w2,w6,w3],[w129,w0,w1,w2,w4],[w0,w1,w10,w2,w4,w38,w3],[w22,w0,w1,w10,w2,w4,w3],[w0,w1,w10,w2,w4,w34,w3],[w0,w1,w10,w4,w34,w3],[w337,w0,w1,w2,w4,w3],[w94,w0,w1,w2,w6,w4],[w82,w0,w1,w2,w6,w4,w27],[w0,w1,w2,w6,w4,w38,w27],[w22,w0,w1,w2,w6,w4,w27],[w146,w0,w1,w2,w6,w4,w27],[w0,w1,w44,w2,w6,w4,w27],[w29,w0,w1,w2,w6,w4,w27],[w37,w0,w1,w2,w6,w4,w27],[w280,w0,w1,w2,w81,w4,w3],[w0,w1,w2,w81,w4,w407,w3],[w205,w0,w1,w2,w81,w4,w3],[w205,w0,w1,w2,w4,w3],[w336,w0,w1,w2,w81,w4,w3],[w37,w0,w1,w2,w81,w4,w3],[w527,w0,w1,w2,w4,w3],[w356,w0,w1,w2,w116,w4,w3],[w417,w0,w1,w2,w4,w3],[w526,w0,w1,w2,w116,w4,w3],[w9,w0,w1,w2,w116,w4],[w9,w129,w0,w1,w2,w4],[w9,w0,w1,w2,w89,w3],[w67,w0,w107,w1,w2,w4,w3],[w67,w107,w1,w2,w4,w3],[w37,w0,w107,w1,w2,w4,w3],[w9,w0,w627,w1,w2,w4,w3],[w9,w0,w107,w1,w2,w6,w4],[w9,w0,w286,w2,w4,w3],[w161,w49,w0,w1,w2,w4,w3],[w161,w49,w1,w2,w4,w3],[w257,w49,w0,w1,w2,w4,w3],[w37,w49,w0,w1,w2,w4,w3],[w9,w166,w0,w2,w4,w3],[w9,w220,w0,w1,w2,w4,w3],[w9,w49,w0,w1,w2,w6,w4],[w49,w0,w671,w2,w4,w3],[w166,w49,w0,w1,w2,w4,w3],[w166,w49,w0,w2,w4,w3],[w220,w0,w1,w2,w4,w3],[w49,w0,w1,w2,w6,w4,w3],[w49,w0,w1,w2,w6,w4],[w68,w49,w0,w1,w2,w4],[w9,w0,w624,w1,w2,w4,w3],[w9,w593,w0,w1,w2,w4,w3],[w9,w0,w284,w1,w2,w4,w3],[w9,w147,w0,w1,w2,w4,w3],[w9,w0,w1,w4,w34,w3],[w9,w0,w1,w52,w2,w6],[w453,w0,w1,w2,w4,w3],[w0,w1,w52,w2,w6,w3],[w9,w0,w1,w2,w4,w38,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6_10 : LevelN true s13_T 6 s13_d_6_10 := levelStep_fast (nl := 1130) (nx := s13_x_5) (decHints s13_P 1866 [3310763789329424163,2512902166525256290,17553646297582722823,4725181745855407181,7052670161585299561,3698375444224029225,2535021772825376305,3550208642352792099,14502159543448129010,6967088654233952055,16429748422364656163,1226105222988572176,17370980003019240192,225181309108118605,3463554282270232114,2175645300458338062,5615992461940109592,17885547501545795668,3982553382817834781,4661234576500406286,6994973275190206466,310171281008763682,1387957842999521859,3755496730815897137,3616416950114377502,5634128698364867363,808130262061867894,3678212767618712799,8949500716586950464,4899986982367724003,3895124622112146944,4962749381865571130,10667096182354899769,2514014860818449220,1026646851292705025,808471857868979634,450565867212640434,4928279731436280843,15294472017028382992,3536227607907795007,1370803902935512403,803142748479398115,807341406264697348,6201796655311630515,13970028674141082083,16093069426319994890,3684827792615691218,9449433011733959218,16086397469396632882,5865562951654463954,18352475081313038641,221063770068935757,789341552675258442,1028192163349987383,13096664478742888997,17389769275059780165,13093277839340065869,5618895109084237301,17601668388744388421,6578990356390241613,6561000681414778715,6115707447089255647,16553583921611011513,18110345586271974464,6150609824735020365,18308222286255821617,16079343784843412813,3122508652851622996,17870582393139014187,5709998851562571085,17365903596768142559,6115622767629955389,16573362441968504307,7684650958282767856,11985450411326326102,4275287837722622548,12746564968405538119,11683741801992308811,5617129402577862836,14133498170161624293,4463318311551295296,6115622488390239354,15295882256620457551,4950667601923555408,955902555758477318,5022650608197176820,884028574275030516,13818133330164071924,868083178802662901,12737782167887960845,16432582141385461237,4991466894804733426,4980492338442029598,17465560917827536142,16089747818764629309,12327251169714875923,18145811409378040337,7397930582020850237,4463085968247099408,5616101585092045423,7521541124040999125,17572876490198049994,6130896215624376230,11611370405343093014,459666299590910181,5561370587402998128,6993633237156107542,16091752654306598662,16240509538373359204,6714292512450327889,5360776626078622687,5358053152827726922,1244119693988466948,13065252627094574150,16549509320278929594,11894030144287517600,7268646793949083153,17358750265727429479,16095328052589332045,16092264296876833380,6188250718759072803,2242280192164692819,14289347356056880390,4763892878405852966,5616646578287862495,7268549950475989878,3744265861861919742,4900813600631816417,16233591221313077520,16073701268657227985,6043600079328069537,526350609959951890,1733632106882561247,5138028021371835417,8421563412734336891,2708719440118472471,13435608948403555829,10427889175642372352,1801962227628302299,1226180125580021236,2382986119476294432,3510324414539870948,1156932544517640193,1027024144360489985,2383530383336800528,794801651289178641,5842668309012443617,8319061206114623774,4572524952884736481,16359358589798993460,9184210870876481121,8518385947699443507,16079090310053050308,2904241232397452770,4471902502989792048,9574453831853041182,7125565758569119794,16082919329162137459,8358751601149068164,17831071331995110903,2609634008692649517,16075392540978001728,16347882264309777540,1238005086992155447,1462338027056939830,8378788789463838788,4900813600634962756,9313835314999869446,16461889286102475300,16087106642618093072,5136151844553117089,5125678296253482823,12696773323875418371,5616622066967074564,11737316537468670868,4207321160946299155,8621692228968341809,1226182381353362143,1445924036171412256,5619858406986867809,1257366412446885496,8668850947733284406,109246299467779]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_11 : List (List Nat) := [[w22,w9,w0,w1,w2,w4,w3],[w29,w9,w0,w1,w4,w3],[w9,w0,w1,w2,w6,w4,w38],[w22,w9,w0,w1,w2,w6,w4],[w9,w0,w1,w2,w6,w4,w34],[w9,w0,w1,w6,w4,w34],[w29,w9,w0,w1,w2,w6,w4],[w29,w9,w0,w1,w6,w4],[w9,w328,w0,w1,w2,w4],[w0,w1,w2,w135,w6,w4,w3],[w192,w0,w1,w2,w6,w4,w3],[w82,w1,w2,w4,w38,w3],[w82,w0,w1,w2,w4,w34,w3],[w29,w82,w0,w1,w2,w4,w3],[w0,w1,w44,w2,w4,w38,w3],[w0,w1,w2,w4,w38,w34,w3],[w29,w0,w1,w2,w4,w38,w3],[w37,w0,w1,w2,w4,w38,w3],[w0,w1,w80,w2,w6,w4,w3],[w0,w1,w80,w6,w4,w3],[w75,w0,w1,w2,w6,w4,w3],[w75,w0,w1,w6,w4,w3],[w0,w1,w80,w4,w3],[w75,w0,w1,w2,w4,w3],[w75,w0,w1,w4,w3],[w0,w1,w2,w198,w6,w4,w3],[w0,w1,w290,w2,w6,w4,w3],[w22,w0,w1,w2,w6,w51,w3],[w22,w146,w1,w2,w4,w3],[w22,w0,w228,w1,w2,w4,w3],[w22,w140,w0,w1,w2,w4,w3],[w22,w0,w1,w44,w2,w4,w3],[w22,w0,w1,w2,w4,w34,w3],[w22,w29,w0,w1,w2,w4,w3],[w22,w37,w0,w1,w2,w4,w3],[w22,w0,w654,w1,w2,w4,w3],[w22,w0,w1,w2,w198,w4,w3],[w0,w1,w2,w198,w4,w3],[w22,w0,w1,w290,w2,w4,w3],[w168,w0,w2,w6,w4,w3],[w0,w1,w2,w298,w6,w4,w3],[w588,w0,w1,w2,w6,w4,w3],[w146,w0,w1,w2,w4,w34,w3],[w29,w146,w0,w1,w2,w4,w3],[w486,w0,w1,w2,w6,w4,w3],[w0,w1,w2,w746,w6,w4,w3],[w495,w0,w1,w2,w6,w4,w3],[w0,w228,w1,w2,w4,w34,w3],[w29,w0,w228,w1,w2,w4,w3],[w140,w0,w1,w2,w4,w34,w3],[w140,w29,w0,w1,w2,w4,w3],[w1,w2,w246,w6,w4,w3],[w74,w0,w1,w2,w6,w4,w3],[w74,w1,w2,w6,w4,w3],[w188,w0,w2,w6,w4,w3],[w0,w1,w44,w2,w4,w34,w3],[w0,w1,w44,w4,w34,w3],[w121,w0,w1,w2,w6,w4,w3],[w29,w0,w1,w2,w4,w34,w3],[w121,w0,w1,w2,w4,w34,w3],[w121,w0,w1,w2,w4,w3],[w529,w0,w1,w2,w4,w34,w3],[w171,w0,w1,w2,w6,w4,w3],[w29,w37,w0,w1,w2,w4,w3],[w29,w37,w0,w1,w4,w3],[w171,w0,w1,w2,w4,w3],[w147,w0,w1,w2,w6,w4,w3],[w446,w0,w1,w2,w4,w3],[w0,w1,w2,w741,w4,w3],[w581,w0,w1,w2,w4,w3],[w450,w0,w1,w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6_11 : LevelN true s13_T 6 s13_d_6_11 := levelStep_fast (nl := 1130) (nx := s13_x_5) (decHints s13_P 873 [6693157343568671346,11914102464405888854,5617719855830946783,9574500241725644696,17447416118099070458,3399639657421660122,6738756554951513055,16739309528635478502,18267971635122336479,17892235641737287501,6257837377916492534,7661713297968592485,17822166594386532142,3958732180252741421,7372975687685133094,10727334783707569920,17458571139048488482,18010703434460694333,16093214004056405309,11046749933518890900,5374165505243382003,13352598697720028416,8668849155830613215,4437417476350579935,2542298860751085350,15658441518223810987,13775933708591854815,10727549358399685122,2576521739528101647,10961187351689233631,11880260856301833717,3590256407125577203,13352596172547647269,17500773218363330035,5617577388563291959,3467244085598019434,11395478286993865776,10233741881972527842,3666631593186709986,14289343147258810674,10631395575936713619,17518474990521568755,1369751890002553421,11880285871044972022,2491861880975346380,16134794334203323615,1225613937561448356,17710772753570861072,18432655890604265261,18132863428708993869,3621542072980538368,5616624737136037360,18370991178582503273,17668820118106400061,72110659502098749,811829909587522353,144790453040989223,13033243470169694050,16313805100364287473,3834361463911154274,13033195655687124033,4129225353607134705,1297601166089068786,1600470083828450324,1109668990601793875,12754482449309627954,7350168665611895053,4273341149535952992,7053202175747743589,5716157706905215714,4639797946346692417,4950827795611967246,8421561271030472292,4494698283505317479,12195174105695866352,8532197996881464821,6579182588820088934,17754711132518174195,16098695661903383373,324525695945275828,17921194320042336658,16099719331153159245,1167457383118560644,3684246045447106561,2523256375424114500,17675103373379109661,17760875251150863181,18065309663273920333,7450826586908319722,1019015283069748294,9574461373918810692,17744535904017850440,1239108795838506557,72075268963049478,4626042411276620593,1459768816218161377,4522299452830545,6080162950416311361,484]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6 : List (List Nat) := (((s13_d_6_0 ++ (s13_d_6_1 ++ s13_d_6_2)) ++ (s13_d_6_3 ++ (s13_d_6_4 ++ s13_d_6_5))) ++ ((s13_d_6_6 ++ (s13_d_6_7 ++ s13_d_6_8)) ++ (s13_d_6_9 ++ (s13_d_6_10 ++ s13_d_6_11))))
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := (LevelN_append (LevelN_append (LevelN_append s13_l_6_0 (LevelN_append s13_l_6_1 s13_l_6_2)) (LevelN_append s13_l_6_3 (LevelN_append s13_l_6_4 s13_l_6_5))) (LevelN_append (LevelN_append s13_l_6_6 (LevelN_append s13_l_6_7 s13_l_6_8)) (LevelN_append s13_l_6_9 (LevelN_append s13_l_6_10 s13_l_6_11))))
def s13_x_6 := toC16 s13_d_6
theorem s13_n_6 : 1721 = s13_d_6.length := by decide +kernel
def s13_d_7_0 : List (List Nat) := [[w0,w1,w2,w65,w4,w3],[w167,w0,w1,w2,w4,w3],[w97,w0,w1,w2,w4,w3],[w98,w0,w1,w2,w4,w3],[w19,w0,w57,w2,w4,w3],[w19,w8,w0,w1,w2,w4,w3],[w5,w19,w0,w1,w2,w4,w3],[w19,w15,w0,w1,w2,w4,w3],[w19,w18,w0,w1,w2,w4,w3],[w86,w19,w0,w2,w4,w3],[w19,w0,w2,w4,w3,w16],[w19,w0,w1,w12,w2,w4,w3],[w13,w19,w0,w1,w2,w4,w3],[w19,w0,w1,w10,w2,w4,w3],[w9,w19,w0,w1,w2,w4,w3],[w19,w0,w1,w2,w6,w4,w3],[w8,w0,w1,w57,w2,w4,w3],[w5,w0,w1,w57,w2,w4,w3],[w28,w0,w57,w2,w4,w3],[w0,w1,w288,w2,w4,w3],[w164,w0,w1,w2,w4,w3],[w0,w1,w231,w2,w4,w3],[w0,w1,w57,w12,w2,w4,w3],[w13,w0,w1,w57,w2,w4,w3],[w0,w1,w2,w199,w4,w3],[w0,w1,w373,w2,w4,w3],[w0,w1,w287,w2,w4,w3],[w92,w20,w0,w2,w4,w3],[w92,w8,w0,w1,w2,w4,w3],[w5,w92,w0,w1,w2,w4,w3],[w92,w15,w0,w1,w2,w4,w3],[w92,w0,w23,w2,w4,w3],[w92,w0,w1,w12,w2,w4,w3],[w13,w92,w0,w1,w2,w4,w3],[w0,w1,w2,w76,w4,w3],[w0,w123,w1,w2,w4,w3],[w0,w124,w1,w2,w4,w3],[w0,w111,w1,w2,w4,w3],[w20,w8,w0,w1,w2,w4,w3],[w5,w20,w0,w1,w2,w4,w3],[w20,w18,w0,w1,w2,w4,w3],[w20,w0,w2,w42,w4,w3],[w14,w20,w0,w2,w4,w3],[w20,w0,w1,w12,w2,w4,w3],[w13,w20,w0,w1,w2,w4,w3],[w20,w0,w1,w10,w2,w4,w3],[w9,w20,w0,w1,w2,w4,w3],[w20,w0,w1,w2,w6,w4,w3],[w5,w8,w0,w1,w2,w4,w3],[w5,w8,w1,w2,w4,w3],[w5,w0,w1,w2,w4,w3],[w8,w0,w1,w46,w2,w4,w3],[w8,w0,w46,w2,w4,w3],[w0,w46,w2,w4,w3],[w32,w8,w0,w1,w2,w4,w3],[w32,w8,w0,w2,w4,w3],[w32,w0,w2,w4,w3],[w30,w8,w0,w1,w4,w3],[w30,w0,w1,w2,w4,w3],[w169,w0,w1,w2,w4,w3],[w40,w8,w0,w1,w2,w4,w3],[w40,w0,w1,w2,w4,w3],[w170,w0,w1,w2,w4,w3],[w8,w0,w1,w2,w4,w3,w117],[w54,w8,w0,w1,w2,w4,w3],[w54,w0,w1,w2,w4,w3],[w8,w0,w1,w2,w21,w4,w3],[w8,w0,w1,w21,w4,w3],[w8,w1,w2,w21,w4,w3],[w8,w15,w0,w1,w2,w4,w3],[w11,w8,w0,w1,w2,w4,w3],[w8,w18,w0,w1,w2,w4,w3],[w8,w0,w1,w2,w4,w3,w118],[w66,w8,w0,w1,w2,w4,w3],[w45,w8,w0,w1,w2,w4,w3],[w8,w0,w1,w2,w42,w4,w3],[w28,w8,w0,w1,w2,w4,w3],[w8,w0,w23,w1,w2,w4,w3],[w86,w8,w0,w1,w2,w4,w3],[w8,w0,w64,w1,w2,w4,w3],[w8,w0,w1,w2,w4,w3,w16],[w72,w8,w0,w1,w2,w4,w3],[w14,w8,w0,w1,w2,w4,w3],[w8,w0,w1,w12,w4,w3],[w13,w8,w0,w1,w2,w4,w3],[w13,w8,w0,w1,w4,w3],[w8,w0,w1,w10,w4,w3],[w8,w0,w1,w2,w4,w3,w27],[w9,w8,w0,w1,w2,w4,w3],[w9,w8,w0,w1,w4,w3],[w8,w0,w1,w2,w6,w4,w3],[w68,w8,w0,w1,w2,w4,w3],[w5,w0,w1,w2,w21,w4,w3],[w5,w0,w1,w21,w4,w3],[w30,w1,w2,w21,w4,w3],[w18,w0,w1,w2,w21,w4,w3],[w66,w0,w1,w2,w21,w4,w3],[w0,w1,w2,w21,w42,w4,w3],[w96,w0,w1,w2,w21,w4,w3],[w86,w0,w1,w2,w21,w4,w3],[w0,w1,w2,w21,w4,w3,w16],[w14,w0,w1,w2,w21,w4,w3],[w0,w1,w12,w2,w21,w4,w3],[w13,w0,w1,w2,w21,w4,w3],[w0,w1,w10,w2,w21,w4,w3],[w0,w1,w2,w21,w4,w3,w27],[w83,w0,w1,w2,w21,w4,w3],[w9,w0,w1,w2,w21,w4,w3],[w0,w1,w2,w90,w4,w3],[w119,w0,w1,w2,w4,w3],[w0,w1,w2,w58,w21,w4,w3],[w0,w1,w2,w58,w4,w3],[w416,w0,w1,w2,w21,w4,w3],[w161,w0,w1,w2,w4,w3],[w0,w1,w2,w21,w6,w4,w3],[w68,w0,w1,w2,w21,w4,w3],[w8,w0,w1,w2,w4,w3],[w183,w5,w0,w1,w2,w4,w3],[w5,w0,w1,w125,w2,w4,w3],[w160,w5,w0,w1,w2,w4,w3],[w5,w0,w132,w1,w2,w4,w3],[w0,w1,w2,w21,w4,w3],[w77,w5,w0,w1,w2,w4,w3],[w77,w0,w1,w2,w4,w3],[w5,w0,w1,w2,w41,w3],[w5,w0,w1,w2,w7,w4,w3],[w5,w0,w1,w2,w7,w3],[w0,w1,w2,w7,w4,w3],[w0,w1,w2,w7,w3],[w67,w5,w0,w1,w2,w4,w3],[w67,w0,w1,w2,w4,w3],[w5,w0,w1,w2,w4,w3,w91],[w138,w5,w0,w1,w2,w4,w3],[w5,w0,w1,w2,w24,w4,w3],[w0,w1,w2,w24,w4,w3],[w5,w30,w0,w1,w2,w4,w3],[w5,w30,w0,w1,w4,w3],[w5,w30,w1,w2,w4,w3],[w5,w15,w0,w1,w2,w4,w3],[w5,w11,w0,w1,w2,w4,w3],[w5,w18,w0,w1,w2,w4,w3],[w5,w0,w1,w2,w4,w3,w118],[w66,w5,w0,w1,w2,w4,w3],[w5,w45,w0,w1,w2,w4,w3],[w5,w0,w63,w1,w2,w4,w3],[w5,w0,w1,w2,w42,w4,w3],[w5,w28,w0,w1,w2,w4,w3],[w5,w96,w0,w1,w2,w4,w3],[w5,w0,w23,w1,w2,w4,w3],[w5,w86,w0,w1,w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_7_0 : LevelN true s13_T 7 s13_d_7_0 := levelStep_fast (nl := 1721) (nx := s13_x_6) (decHints s13_P 7928 [8990645109071616,120752881761607597,1010724702068441584,1274519910023364635,3394316773355532720,12504493889574083341,9466552100916482655,284957821438769211,15614536397025104301,1950533633343231366,2951330361447362049,383333978537791717,8095484763968639989,121626884000821472,1767529329087066139,9223683274612769248,8716732495729462917,4548706275328268312,121626877830922754,6881975335637746096,9457554801210982949,17415731874720392799,17726413616358711309,4289554812807515041,17416511580681057208,1189046019008557173,12176010575500177631,1756173075597311880,1504327551367975006,16320502363659964494,1517959451210964497,145610524425516000,16144863705599772420,305695633317306946,17969155831853220928,292172211526098961,17600773523058516288,1583811181639963813,3606803034800387328,522208513231984880,88683172492283716,328490227830169870,2368614399163478960,16144861506007260932,161568909743505984,877921602892603168,8133237242144621967,5660826129096789526,1153168911934489634,1183901417699415054,1946031885921661038,145245752614039611,17415575993351004418,5625471039601488082,2235825036087914779,15418227664068085774,4391820191351301617,9245927820065080305,17358421627305427167,9610549724541638882,9529687466012479367,2243509906316464283,4751905593605762948,9948322794674630664,1653954594781524992,17373268349225664784,12950198229934659622,2918987834751580291,1236277815647635524,13334581733723800043,13108612856971726512,10312876879416707278,5834799263102209563,2188483468907688673,2167672923226124062,16037564479651370271,3320279100284862154,2259947376293773804,13746584397533679125,2238850611325172924,1963303446434946754,9259516251220742670,62910208878420191,1612156786331646198,14118857460112365614,1458181503630548800,1377853119963138110,4547016579662938865,12830174809692381467,2306176176790307041,17356908379655706142,12749790741824320013,5425467589636661280,59655309324525059,3738094425536082658,2354543883951546848,3108050132554395680,279537645292436995,16236287400484113649,11390597635038616818,2307250727807156309,6173895564285841440,2690304485388657586,17429048950813245266,12842898824448841136,14991092956378650355,18392420494396629002,2166950594243011145,144680338044486578,2678200992815710240,7634413418164023054,17843015571250620385,17300227234486689894,6135811252186517641,6134220472760344865,2821455560916811554,2306459708016698126,1234287868804661520,2893018717919604515,2514122550547784510,4255381162490699693,16153867477123279538,15983184986337316895,1012974573193103098,864145838884917250,2185901232560808160,1008964513078053345,5718883322910982367,1284071930539135521,16158372776940470544,1215995461880651285,2324103976969363476,4818867080352776256,4612816582770508834,77769880208351455,4818867080352830782,16168226844531907876,4629735879949213777,3117620416565232352,4631072685040865811,9077846637076512,1242995980733779474,3521568626824191490,1165887018753855745,6732338147240960110,17299753508901313826,7844414052820062460,1510349379757004245,693277824709916524,6720507267932491252,2485261717627474075,13813379921679923,2450257539398447107,3833498041823868371,4936552857440836898,13182564025817051997,1183093227728667392,121843665405411842,144426350163263920,14703673203750973467,18162439294213275871,18203472672907645151,1005658273843657997,1005167694171922269,5838162837277564797,2314855707400212587,1274889989644147184,17662595817881141680,13622813918692224269,1946119851651439360,14775735480277991856,2823423676312842981,144678275738898446,1300979549971939842,2471647098736607250,1946154415377293536,2306406075584274655,2171263744204714416,16302483058717810911,423583577018441233,17921342309281104386,11485739793899744781,14848394226031074862,1004757974614859999,16069373151828697518,2328562161620876512,17297322649855225888,18010425072042503693,8007413809385877265,8008021292864298765,16196898294078587646,17450026758911890449,3666201611967893261,423583567610650704,6120392439293046558,11457442094025281314,1157493351298998026,72588195633536814,2382421855477100769,1274889986333409761,4472321678814327216,16217727242594349279,9488820729924351985,16281059866940885752,12731134095381325042,16203699678392359681,9290087443251281425,5773043543209614864,2441355746942737137,134967379947030542,16126279699366281737,16203713063450455488,16073380193412582952,2159620809243499009,2157530638021763648,16078044194311037648,153124917300313601,2310636532807098126,1020257803550487794,3229326476680573480,2486236162775231278,1019871046141510831,17515026626314890001,18352421279261278493,13069092835303619597,2212077954911877326,16073240478102511839,1059157081404146961,2787465776668470033,3832314884253621746,1008458325899003648,14488606668477171581,11609701640114671646,13399313152954209583,18360259572064542403,17595297794424389133,2157471967859360096,16080332126278443441,1287960352809684688,1021404721004544525,16225309331219681851,17374322290176565280,17798752935007555104,1260746340479131498,4949493241286955487,2458389536391315936,4764231506591609972,6062496972774699093,5820608074244551979,5015589909324696847,1104300281542551541,12834683112308819037,9579226663453848692,6016578563146576708,4033509634375470,4262290271105979411,3120227286315955234,2163225222787363137,145525862572236837,1105267718976897795,6003979067269788983,5971934862688458064,4950688635945874875,4490182288055656671,6104476139391758815,8596046926441213957,2158724736301790539,10321777251827275074,5859480387912142416,17721116926636143071,4746590796288164893,8409544600873541201,4746563499292775607,2158664669593869812,646057498995973988,5804961667869438095,382244463060795871,4746520272907993605,361857101868425307,13471756719962937424,4746516951877047264,5787652596367820558,3315028871456313823,16070816345952093445,1031570957962400593,5899449792192253528,4028637747547733,8439168342190982148,5136726870445650661,1946030144095367904,11897930026062991792,5820091013114228864,16095392138053934936,5766883640831835985,360958531320585729,3449790651599553806,16163946897266974240,13037938585903357984,2442391496509380576,6130825524595610910,1517964984272691632,1019261727826910709,2026147327064875548,2699377975370914850,288302816984575570,17358311486409278644,11753820345049843229,5899649669828325855,10817071613926593060,4748276309223153141,2788938052497972725,16074487683998302240,16517826990699716193,2157576554320109042,4778955007739248919,2604243602229026594,2457933444203093493,8205408016664747804,16091859694827019768,14347889843963386481,1535825876356964802,17664564580338454865,18011103593097455389,9358231906609414629,5070583377379505216,2158549193509221703,16543443221459559765,1027073166766600465,16507977373489496128,4043667382789596529,294270347627732471,16209991077997539392,2440685290462256629,18135808727112267094,16547946821623047453,6071104464317638000,5577558733616995759,8163644066005194263,8102502830867312720,13587094378393858658,6206487961719731380,2159133102455882207,2158549607647246296,8409551235645830648,6157917752458368183,6213030109550600039,16070319041937343744,3318782762896204945,6421552664514973941,2158795553018142832,17295801217032782441,2157752004773994704,16093984777058513033,10511170641615259009,1010214674993651210,5919358415860260693,3472328239053033518,17302868135876824917,5931930081301682461,2159392468216464354,4819415260411741300,3135032314685758962,4611934786730082818,16303068035584107074,483011755282865648,19144705137575022,3192810509674077956,16159444088082699310,13772599326374822945,1244476895674702832,292193034392846613,1013560751912866271,4973182370376179556,2618073980945670623,313314569314631746,3168178843169353796,8206172052339558212,8072421519012165393,16070814140359386592,3405870377769904801,2158548051853317143,2159271280735438010,16088020887128065242,16069984849498214049,8362640130086800465,8378665907816137183,16144030273009288263,16153037408883645938,4620728749413572080,3314896802262550959,146841006351933922,6174962077819610910,6364395630081479939,17356674274694558175,17358285837405541634,13077078881112378171,5437897861147336180,16069412253139590992,2157237080096246449,16144864805485928395,9358217609379534930,9129323132728188431,16178320476887891792,361743852167241201,2432753099923906334,41059135866663362,361345559145500510,2306897767784542283,13969915477256696032,1518215284404264438,12994434459382849016,13555259056595263236,8408226327405917474,16437559065388987575,12760019091595461040,2372022565506057284,5713743136355470112,5412764992141991433,7430368225364148449,12817408323247345995,8091566310720406788,5425689789653442304,9831359843869487159,5843235073003319775,8091671105621686033,2159198947915035655,15122937239626086173,8463800229699647346,15122935617988402679,1153421950569275254,382823667112833040,17302923229481793374,3314897197022096669,8205682866934118535,5870368575703867504,5412713086318408881,15122902229465781425,3463217394754475198,121865599371528963,1493349956331118064,13969888074708333745,16275743100201534645,16090036755154384065,16301762187072156641,5927374710636881152,2157824289110287618,17420523425279255578,5892204618531200029,296717651443572526,8660234213052952640,9608783706899828919,6536161367931310559,16091985945114546655,15345212132845942705,2158352330119090933,16072872879420541838,17344979597042514657,15212584957176503837,2699096469681429167,4777667544316072990,2157719146736009954,16275935514665803756,1649849037448028609,10805632290593460561,16069376756656589643,8620416404139589521,5434751783690509815,17633630064904719115,1105051095985892893,16236942354928246270,17715769357455280976,10444374706350303005,15345253798775898341,17806984428664484069,4548061082957262621,2486819806912724996,2161381535462395479,1250718525672187381,6145149768540167671,6426451698256043851,17428780264635848462,2157356102229892597,2159277533468520591,13771435349595250607,17633131808028094693,6364113030241141789,2265681653552510332,14393682389349217457,16094490641957854199,17633691185518524353,17230199869690335005,1014789719335784316,16093140670332096991,16091646100375470065,13867110367062086146,16076942601726140865,9358214027645250673,4802244230348136295,337845057173438528,16095053567584493387,6053646396762837985,13964503418831501359,5700978724468301297,8134195677149065695,8174420549195354407,16102427454789911637,8554343522836641538,2482083048880279063,8230642742584243996,2157759805890446375,3666526053548042223,5805190443855523314,7778246924887264527,193848495325586323,16081827632057995504,792084890451004418,135703984301092354,16502605197089834302,10751027859937189381,10511135456571174384,144682605064306181,84988469409087766,16289851838494364128,2513132700004381330,1265546818192743945,3543755860789297696,360570549425952224,1157708441916026931,16069149169243065857,368736151218038034,1359896142126449934,1216063022765529431,78258874294928656,75999348914455086,220120937561882753,144397767313064734,8205577625622557454,16145422332291200480,1359864115094564912,76589862024644617,1009105456893976368,1359872763759432415,1527652882342683438,4544940178217689104,85008939072282402,1309970454924165889,17298608890018398336,1031980731790602797,12830287780325109794,6247148141869093462,16114707271129113938,3310762414938990114,2306523757805777010,2512790018296265472,6247111856400704808,2571804504692417106,12839182350552802015,2512818380410189136,1032223625500230924,3311594754365268703,17679257535966950898,1252338104930075437,3468666662136657302,6435893469556846640,16110288131901485283,1228496497294906418,3665813766936920339,16502649804617491239,6427445162971160464,10750964321248187731,1268057526987886821,3665845631702665017,13793704589406988,2158734069467328817,8643306197197600105,17740746825144440117,16070019892353561389,9572486242763074,17294387718616383522,1297056486059274423,1309967572966318112,2512777860831306322,11758321601949675001,1307220309485433567,7718607916206645778,234995325982343680,1382026616371285246,3449996037171585939,16153832077923668816,2162292970619996467,16102934867324571145,10439394492353022609,648676813991677953,144502222880114190,7071459971039099142,2748004246092545937,17767882365769756146,16109905987098833709,16110031373436060738,3310309773833938498,72424861221380724,16145696043331420848,121843549553426976,16068879617454275568,2563500236412421954,4818605448895639342,3463857581077048825,12908125502789794864,301167448457295142,12983299391220801378,4818678849146208991,2306451237402382869,72094021051548464,4478581519445521041,1454092199382290968,2963669916607025890,5770537554322085134,16509160366564835760,4032874029585680,12691232054525035010,3337665550108788484,3310147101163376143,30153012772135140,23326323882864116,17311909891309645296,16072863346237388077,288324032010077266,5418786024702620702,12912910921349914372,3312488644525501947,3459614440140379029,11902438976770487108,12949306825998775074,16155754564446904370,13030371623975986240,5971496103055731522,16072871337480044558,3765853774716944482,4746811806451450923,16083348446909902320,7124468880544493922,216741243550645763,3311067314211795715,1009093280563856214,2320819586488561153,1157552844897788128,301853522591539712,7124486477860585698,4910808440823287367,7124493824525099743,16087902602385367626,1017867671837985890,17924122211439226356,8277605317311850029,3621530589900980800,3311015637167532830,16083324997214843687,11681761455508239474,17667045697363608604,17609908752356532867,17615599003995428653,2641130255873443629,13199472038577566756,2480193797233983970,12958876977823872691,3314212679692986038,7716968483336877047,9596591243689112171,9668652543132446196,17593362472115661604,289717113208453165,6000017557938242020,16088690613150697140,9430405875689080706,3119731062325390841,16088221460766141940,17529467651177184033,2751122155259598125,7740359561747377651,3314511748952618043,3310870162968540169,17560130831600858169,16093945271844585517,10583256345479104146,10583235139945307704,3311978471266377530,18271912693347861624,733510565874624813,2604279751824745183,16077893224287708196,4776559052726150050,16103233972592061938,3310217471837730978,7721055123878097322,11736339044997717867,12994768057132527102,7721055251799739942,12889085727089024875,7124490869588831732,17386343034377860792,3312039853390142253,17776494077457904315,2159740864693415845,18280919406366351138,16112753235565734701,3310922939577004226,14042043515614191420,11253924559725538806,18213365842357961439,9222296709162327085,3310659058109591037,15194948527530893101,10173059618363485685,779931168979669727,2788366698606182467,4831876962778799940,16072860479802721091,13791233526997929602,1027943513783995979,17510861848058199231,16347865158837542445,16347853539468655394,17596968627777449460,4806154914226254916,3906367210144079414,13790913995744010975,1237213686160894797,2118712698830035243,9430529020951753439,1503408371037449714,16463357026440311473,18150314846316594432,6765214966899002925,18366487607036546859,17601424021435645485,17312997149734080301,7720370371625758509,1228993090508682306,16072863778337604419,5040336309849440658,18168047855790736142,3904047367042576925,17378031485386031839,12282125052662490669,4869199579522962143,16095634113673542646,3312101619061881889,17938645664162645375,4319760936084741933,16070311386381415694,16140670162538794482,17366969780203109618,15633192790905763885,17943149271742115686,278962272179838823,4466063416537552884,278989167486957152,462186169833348968,13547917321376620310,4463320834856841569,89493026725914336,18059737829332924351,17738325699463618877,18025141335856922941,7111947206553653565,2657216765637301215,3314001572275609390,145608337816254318,383615695254989570,3316628532020511246,1431873187483308514,17501601701085437706,3017533993505806637,2170787662485385952,229904711510212085,17618890069930615582,5899855347190032685,2328449313222434830,1431914136873218096,2617246565380925229,11736138934489466800,297275303438613315,298403057969139237,4467029729467310112,17456763930345735409,16160851016826524827,4463698368656318544,17448034718791365122,1462900375976620605,4674755123250270529,16232112348461149220,4973152959022888512,2617222457085210099,4805482905424101442,8378705074079003712,14041985674927547616,2157367424086774449,12836912788213204747,16069688523492446898,9170476801292512994,4463982317752554777,3311066782893098146,2788366720349586495,16145690812244811588,4912351820668216384,5116168358159139041,16088031233701511182,2657294177101876771,1253059385053339438,3737721673929928198,17582618115941010944,16074259605189025946,3738094540648632883,3801846613865085059,377745045304106769,6004230710670590722,1244647278657803013,16117243129562864435,4972062495915193794,230773404264115699,12159787893581061,2477892334595159007,1171220736810627763,9814256187036684512,17371347132382109491,17356999673757343805,9456978813597574189,11762821724077239040,229775803876586463,5827725210815312863,17524367631163855109,24225779187419693,3124992224888095572,17533451254330577589,305665277238042756,1009092524582887172,17777258999003114347,15005414618361215533,235276797254430944,3099326480044805902,16149912884586233328,4464830707443428336,5202520989979893620,1243304677386294147,11736217017435500768,374733508578775356,63895044170656560,55746179019266]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_1 : List (List Nat) := [[w5,w0,w64,w1,w2,w4,w3],[w5,w0,w1,w2,w4,w3,w16],[w72,w5,w0,w1,w2,w4,w3],[w5,w14,w0,w1,w2,w4,w3],[w5,w0,w1,w12,w2,w4,w3],[w5,w0,w1,w12,w4,w3],[w5,w13,w0,w1,w2,w4,w3],[w5,w13,w0,w1,w4,w3],[w5,w0,w1,w10,w2,w4,w3],[w5,w0,w1,w10,w4,w3],[w5,w0,w1,w2,w4,w3,w27],[w83,w5,w0,w1,w2,w4,w3],[w5,w9,w0,w1,w2,w4,w3],[w5,w9,w0,w1,w4,w3],[w5,w0,w1,w2,w6,w4,w3],[w68,w5,w0,w1,w2,w4,w3],[w518,w0,w1,w2,w4,w3],[w0,w105,w1,w2,w4,w3],[w520,w0,w1,w2,w4,w3],[w30,w0,w1,w2,w4,w3,w774],[w30,w0,w106,w1,w2,w4,w3],[w0,w106,w1,w2,w4,w3],[w30,w18,w0,w1,w2,w4,w3],[w66,w30,w0,w1,w2,w4,w3],[w30,w0,w1,w2,w42,w4,w3],[w86,w30,w0,w1,w2,w4,w3],[w30,w0,w1,w2,w4,w3,w16],[w14,w30,w0,w1,w2,w4,w3],[w13,w30,w0,w1,w2,w4,w3],[w30,w0,w1,w2,w4,w3,w27],[w9,w30,w0,w1,w2,w4,w3],[w30,w0,w1,w2,w6,w4,w3],[w68,w30,w0,w1,w2,w4,w3],[w561,w15,w0,w1,w2,w4,w3],[w482,w15,w0,w1,w2,w4,w3],[w169,w15,w0,w1,w2,w4,w3],[w0,w1,w2,w157,w4,w3],[w77,w15,w0,w1,w2,w4,w3],[w215,w0,w1,w2,w4,w3],[w11,w15,w0,w1,w2,w3],[w82,w15,w0,w1,w2,w4,w3],[w82,w0,w1,w2,w4,w3],[w412,w15,w0,w1,w2,w4,w3],[w269,w0,w1,w2,w4,w3],[w15,w18,w0,w1,w2,w4,w3],[w66,w15,w0,w1,w2,w4,w3],[w15,w0,w63,w1,w2,w4,w3],[w15,w0,w1,w2,w42,w4,w3],[w28,w15,w0,w1,w2,w4,w3],[w96,w15,w0,w1,w2,w4,w3],[w15,w0,w64,w1,w2,w4,w3],[w15,w0,w1,w2,w4,w3,w16],[w72,w15,w0,w1,w2,w4,w3],[w14,w15,w0,w1,w2,w4,w3],[w15,w0,w1,w10,w2,w4,w3],[w15,w0,w1,w2,w4,w3,w27],[w83,w15,w0,w1,w2,w4,w3],[w9,w15,w0,w1,w2,w4,w3],[w11,w0,w1,w2,w69,w4,w3],[w0,w1,w2,w69,w4,w3],[w11,w110,w0,w1,w2,w4,w3],[w110,w0,w1,w2,w4,w3],[w146,w0,w1,w2,w4,w3],[w11,w0,w1,w2,w4,w3,w313],[w11,w0,w226,w1,w2,w4,w3],[w0,w226,w1,w2,w4,w3],[w11,w18,w0,w1,w2,w4,w3],[w66,w11,w0,w1,w2,w4,w3],[w11,w0,w1,w2,w42,w4,w3],[w96,w11,w0,w1,w2,w4,w3],[w11,w0,w1,w2,w4,w3,w16],[w14,w11,w0,w1,w2,w4,w3],[w11,w0,w1,w12,w2,w3],[w11,w0,w1,w10,w2,w4,w3],[w11,w0,w1,w2,w4,w3,w27],[w83,w11,w0,w1,w2,w4,w3],[w9,w11,w0,w1,w2,w4,w3],[w11,w0,w1,w2,w6,w3],[w273,w18,w0,w1,w2,w4,w3],[w506,w18,w0,w1,w2,w4,w3],[w170,w18,w0,w1,w2,w4,w3],[w18,w0,w1,w2,w55,w4,w3],[w0,w1,w2,w55,w4,w3],[w67,w18,w0,w1,w2,w4,w3],[w87,w18,w0,w1,w2,w4,w3],[w87,w0,w1,w2,w4,w3],[w82,w18,w0,w1,w2,w4,w3],[w99,w18,w0,w1,w2,w4,w3],[w99,w0,w1,w2,w4,w3],[w45,w18,w0,w1,w2,w4,w3],[w45,w18,w0,w1,w2,w4],[w45,w0,w1,w2,w4,w3],[w18,w0,w1,w2,w4,w118],[w18,w0,w63,w1,w2,w4,w3],[w28,w18,w0,w1,w2,w4,w3],[w18,w0,w23,w1,w2,w4,w3],[w18,w0,w1,w12,w2,w4,w3],[w13,w18,w0,w1,w2,w4,w3],[w18,w0,w1,w10,w2,w4,w3],[w9,w18,w0,w1,w2,w4,w3],[w18,w0,w1,w2,w6,w4,w3],[w18,w0,w1,w2,w6,w4],[w68,w18,w0,w1,w2,w4],[w0,w1,w12,w2,w4,w3,w118],[w13,w0,w1,w2,w4,w3,w118],[w0,w1,w133,w2,w4,w3],[w0,w1,w133,w4,w3],[w113,w0,w1,w2,w4,w3],[w113,w0,w1,w4,w3],[w0,w1,w2,w756,w4,w3],[w18,w0,w1,w2,w4,w3],[w0,w50,w2,w4,w3],[w0,w151,w2,w4,w3],[w0,w1,w2,w88,w4,w3],[w0,w1,w234,w2,w4,w3],[w0,w1,w2,w51,w4,w3],[w0,w1,w2,w51,w3],[w66,w45,w0,w1,w2,w4],[w66,w0,w1,w12,w2,w4,w3],[w66,w13,w0,w1,w2,w4,w3],[w66,w0,w1,w2,w6,w4],[w45,w0,w126,w2,w4,w3],[w0,w126,w2,w4,w3],[w45,w62,w0,w2,w4,w3],[w62,w0,w2,w4,w3],[w45,w0,w1,w2,w84,w4,w3],[w0,w1,w2,w84,w4,w3],[w45,w120,w0,w1,w2,w4,w3],[w120,w0,w1,w2,w4,w3],[w225,w0,w1,w2,w4,w3],[w45,w0,w1,w12,w2,w4,w3],[w13,w45,w0,w1,w2,w4,w3],[w45,w0,w1,w10,w2,w4,w3],[w9,w45,w0,w1,w2,w4,w3],[w45,w0,w1,w2,w6,w4,w3],[w0,w1,w195,w2,w4,w3],[w213,w0,w1,w2,w4,w3],[w264,w0,w1,w2,w4,w3],[w265,w0,w1,w2,w4,w3],[w0,w63,w2,w42,w4,w3],[w13,w0,w63,w1,w2,w4,w3],[w9,w0,w63,w1,w2,w4,w3],[w0,w63,w1,w2,w6,w4,w3],[w93,w0,w1,w2,w4,w3],[w266,w0,w1,w2,w4,w3],[w0,w23,w2,w42,w4,w3],[w0,w1,w12,w2,w42,w4,w3],[w13,w0,w1,w2,w42,w4,w3],[w0,w1,w2,w102,w4,w3],[w0,w149,w1,w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_7_1 : LevelN true s13_T 7 s13_d_7_1 := levelStep_fast (nl := 1721) (nx := s13_x_6) (decHints s13_P 7600 [2162013763603925327,8277360126262775851,16130255569610018444,4470191232950299842,3099233214510793987,3110760553711394560,9453301982293590899,3736912362488148781,4890685858064511201,4594865634534494523,193710876320072503,4890675221951803619,16083291002746655550,3626487501096349779,16086302285472420831,6043621656713098323,4464475109158247942,3316673068129067141,8277377718398488619,16139262773159726733,193901555719696066,3149491659773782814,16083697039110640683,220134342692781395,805567355046527003,279050614023897823,16078472114221613135,17001933247215570515,17488391407468741379,9606935997639231037,2572236445262048364,8710770747938079455,5917981715792477687,3737799687116414827,17666305575576878581,6008891979875034685,17586087482365338591,12844514928307254573,3311403764788902694,4622140333615871166,4774136521251561986,2789265552724713298,4466801032965256882,7725430340781858725,7196569015048093173,7724841808600382970,2441888890058062643,3653227899248124722,14284837699775755179,6134469148839638064,2465709033745494707,17461078345028804149,13164940860614501949,4846369625330295731,17620384068319752771,8349432912574467629,17776238893171212800,8349435381198566973,2604302408132845363,11834882724951499822,13065623282923159027,9452481016691077406,14620705238909146815,15194928736485171112,6250730545653092706,9745214581057213189,2370357254275672917,7196565035057364466,16572114629414955870,17681940463514627568,16133932348858156861,9430358361434868578,3103754005632331257,13903371490370203121,16070259907470245365,2584822360645684755,4463829274925904566,4464536444320603928,13710046942595918692,6667084420949602994,12051058124648889845,14029476466718670783,17527373900807222613,12902271095765158701,1243011420928425458,1093797764671192883,4463914986466390080,4465177254559437638,17358318999982517128,5981906609366870077,3870911989944481104,17614386666667060053,18416027067243759661,5958564349829143341,3102522075858023769,3841623332811394356,17776516092737544977,4701184275841768749,12478898632868622388,6185762198336504624,16382146968916284031,12051057806352465393,9502569091537649599,9152179835478340415,9430427867160725490,17488332970602454833,278941967959842349,17307361121804738353,8349443033227274557,16093962864047372738,1095256479389973107,17520092839142309366,4463687214272574013,10655290988487623540,14453141005668007414,13791185896765957369,13348100383614516728,17778010096175877364,9430295393950468909,1449525094441154236,16070199434350841697,16071726342587940499,217373602883502499,4463440924747513331,3834924892843537686,16099079109253243871,4467152876484818563,3102455344284295017,4464373309526774315,318134842587001178,4009293502168117312,8584541674468668715,16078891269071470872,3310907460813241730,3117742354599068078,13800119059698379563,6548281283955998194,694644018785419776,2306936053994491134,9009407407046146,16308097278274306562,1344955548549915568,144203948909142546,5970152360427515936,3432832938555691490,12889326185899876126,16078378689265422337,2170963584407830963,16149943812660011493,16545667638883217523,2158682180151164451,16165636162870845478,1594930805411552851,16069514032224147200,27056922548893459,1663892046195662343,12961203470928311893,31531803135581698,7445986561287463510,17943004187094987743,6922067950235029805,135766471188229639,8223697027625901902,7727596899597823472,12961121331746132448,1010777749503372807,76003870154743927,4463208634434965584,5788498067634262202,4405236483672273872,1159685760334919951,16091407321112237536,652871574874217139,144683292443935022,15051065155472197121,17329974627623054851,2162028951765043773,12961201616416620023,6291782697191157260,4465296206945009143,4463134498543006459,2035052018363597068,13177581154253133117,3316339333700454404,14114083646511004931,793196629361201395,826212885587959869,3076770106718695650,6003547158222189535,6819539854261848849,673663348842649361,4465133274608463879,17687133762963240796,4427161608583581469,5984816759641601392,11808256108019444753,6293095749615292767,2028890384620076533,2349821244227919904,7065606729630610976,2318531231901594591,4463696413432225312,16094391582312357851,16318727138892969155,1304851880253330034,6301951212182839298,16301638837536374311,4465073706872028656,2371023119943000667,14114015175329783822,553982276686569228,4774343508572947423,9386029526498295810,16144628361606329378,2315151483910519616,2594671661760390180,4743380553005999211,3971596812276719364,16303666322680530868,71534384426181185,2386945062926814752,15266979346395308320,16084276075242631733,1336792774072219603,5165659714918539794,16089026355776340512,4775471754103630291,149201532657731042,15266957689274508578,15266954392734203434,16293552735444137851,14191455965647282177,16069685704466625250,775253709221895891,2179166136723309691,2604246196379967268,17604047636766068260,6054548833846443581,16108237177824273375,4675348283880920803,16713459378950390338,7630187835288396836,8890882068937318956,198794735666751099,13708377018557396916,16079220927301041652,1018979140182617827,1297285191032770852,5828500409758646802,215648048277230082,7053307666468238303,14145285791410151966,2594372650651488546,12692285184215875620,2590659689320497223,2450591528400135214,1301788859551465984,4968560534369872932,16088814859104542468,2310034206411859955,1013943244557390082,16177178352218669282,3841017375705276449,1098298973352820819,8865338098551129056,9800025469723033072,5995728232283772848,12831108362128979892,4634062709474066471,1043439781201086464,3349308938730240956,16199234503359734240,554190003588096032,16069106519885481986,1217361716452392947,1269520246053753312,351032316170204127,2484601678918973441,12970440615031976225,1115500896452609975,76710858163506675,12684529504958305077,292771223900053255,16107108536965340673,6920858207504954579,554078123086186001,612498003973572610,8882806419170226193,17472595549384672479,16103469307962358753,6939467478736765444,9245317978483122043,8874629898601069357,5617147629778511794,13856996268501688480,15267047570484002848,2163435775132642805,2484601711426042632,12970451610148253985,13764372084288254183,15051446706087248423,14789244170545339150,15855064245623395840,14389023759523098747,17461949652830693309,3552761852524106061,17669642201151263314,16069974185401445693,15267108783860350865,17316707752933817102,6939474966549061965,1020286075705234655,1504080564637406431,1504056571750907066,10751033153582644666,3176409357779802041,5322088806845846545,8863782273948114811,8920239411355842480,4718500445035396059,16234901041161840561,8902625836481396740,1259612664724430114,11048582090051155323,2196508331973742971,3614011107011663071,8864210242068498210,5619562340182110331,5995958040642882721,16071691162916532687,13408587306146512659,5323478834370137591,4468254743831119168,5616589227042088159,17501722566742826802,2162398858046624333,2307729772576260100,90075303971405856,7714106523202486576,16099021431747585247,17555680005970589732,2751535601696420429,5619406977047358222,17459879740690076882,16160851064108003947,238110525341319201,16089464685492061152,2464840249074647348,6002722386274897394,5842664081321755986,14203831304060601601,2163474804744719953,5765737829611098117,6283892601275818064,2054571560632341029,17356902848291275378,198160583984452429,16149387754011233534,16153356623738323012,12920258010987225120,17955065422932037106,3327936783121048397,1009373682482627296,9161610906394852868,16109974297228881454,305683199118418244,4711293250756018692,2656915168748191745,2162506352984606111,13988961121739081222,14123900387709065570,1009103193327816202,16350303368767529028,4962689713000431618,4809917125573448227,5617147643216987136,5616625225665737828,16145651093245190387,2901689311225241664,16148533883498192786,12817263360127205392,7928025326572293631,16211758059230006792,4962893103774322160,18157275629146520620,1161160003763101884,12902569919107806432,1187548438494951839,3527919464546885728,216648733526391803,2162028951496588039,1130931834170134009,6115657346295859486,3253092040125505424,4993921536063000057,6146834028029973138,13138372282232471809,12961601770378055167,12714591866989907457,40808409196790023,15923485069701305567,4268057572375060475,17996301982383155634,17493377032617603031,17470111606919598669,3113358580428790690,14192446180217079007,16523141148865547762,16078310125368988895,17452660158050988067,6600876610745959501,5618721819436834651,16094473259724020724,17538388431465214308,5617595555063219789,16086946839515605606,4653992960374732644,5618281076184969445,16092825253330476946,860258198511734483,12729647467058045919,7268540851476123135,11066837353944316684,10097787389572254811,16595193730088920287,16829096722400862105,10455523890659569936,526350785015005328,10394333563633643753,5619847354887375104,2832194462307903974,10561664842366311321,654170338070429721,2997366596718297152,12759517255473682702,10455523892383768415,5618686617959598878,3996064265423350119,18087582278437981684,8421465413513744635,12163489080076532920,16083520711032905418,17885165572952374052,3620315479745678108,16126095375836357071,8421673675272461668,2572596400524578298,2748567055958735820,17531946503313372383,16110193892831203857,12843162562477563444,16079016010918780719,8421704150179904884,5618558864682667519,4394172009376879172,5618799066599865595,17475338355175569717,16089195377082701389,16113708902445348228,16336611911407735412,541803106430619904,7425856360120091871,17624922852585177345,76562559496661069,432915138329251860,9698103843369259265,15294612462424547480,17312084635698459716,9358308785943529549,5619794004519816781,10512655398275990760,18267971494012800505,17658211592559716429,72413898499291213,670466334689133033,13112539612596771106,17525372980620556595,4463226866900778285,221523981433887023,4122715112296734483,10174639669165028563,16084946457647992307,15148021034194433684,1401795934061196072,11076970497129251609,10727367966210168031,17600678828076699917,4831877532173527373,18416590250296947782,17983405906874075725,17449553002578837959,11134269883394562637,16139016452531591439,4904016169206149284,366361281026758521,2586479149099324677,17660044626268910885,4463601151255678900,10914914297213482322,17946575183482319333,17772575694544402320,5617185974837017165,5617284294834720906,16088623745859732650,4909700135276990340,2612727855370986463,1029434258744148238,5280832432358297602,4765584946553025609,5618597577083734308,1443707154406106314,5618762038468215833,1297648563353048217,16078486472013038617,11880254079647228643,18096075713475903422,13988379313238153723,10528094259085157058,5616235098414252738,2327039326649446443,135836510267179296,148942118778310942,10677472874660233488,6773943817021285012,5827794192299666945,71495744147693792,4818869597499465217,5616089125630126409,16151280583658430571,16070104945043562513,9863973157341104308,2310874468390161912,16068861131642064368,2165022918199745204,5616024009373863412,138289911048503515,11402539432337739792,80503209401311112,17334882808561004561,94014587288161357,16347830587102453505,1720423582940155383,1169895697140281824,17378283616643125264,6090774110358555725,5617233717329452949,4129221302269828988,16078890997435130591,289393708006296484,72751537354386500,3197861591266488865,10084741277779549986,13372559018913822987,2310632483135479616,12370087549368815090,2462380670034740024,3182291074487595588,3311998765028786882,5282152061315409012,4713696943520715999,17345699685062729568,16214662996647967261,7647783839431783936,4273800929491706337,5120246288545563904,7647781838861997279,16093954756413314273,2584833027006424740,7269197794665434647,10576219548374701279,10537061245994804150,14186163184094994220,157091145590896207,2111608597378294017,4675057338016993638,5446223149172810209,4268053880850218431,11880285682174001378,15338981339449921868,17447721349682618178,2284696216780358733,1351665673954924054,2462455061218676214,3210521245554762028,12550956881985226465,1360722888138809929,16100933826156571742,9295713177971066580,2676669897796381730,8134201650717917696,8206276836942030117,1923725472890486818,9010073895582385,2173744257776349707,3158394588937794088,16152918601182868018,17654203999581111633,1009088899642855997,4785148076753377,2688895337133772817,2172236823845008670,16070283873132301813,76562297505581347,2670652240206681311,8205676400237956594,3014279460219129861,17806676440835290910,144377069193701917,1157706652460318978,3594590818592100368,17298012668834927839,17447478077856721437,72622871895158349,2441001644558651393,144150381574889504,76562297473008144,2675420757442429200,1009335311174786862,14409640842229714657,16153358403132298452,16144860268967510084,2462360757439827984,18132019169905008940,16099029437518905645,5617366282711987443,17790590024148705620,16491951044907990605,4463289460685020697,4521743167123634,12559959922420285697,15716990533037776776,15205123174060711731,5619618083346706548,1156880219286855646,4531992813834287022,3319168455518663282,10949659054146909407,9168754631007921413,1013360593632955147,2255728528197021200,2604415468593808097,17167143447899939524,495944950096865986,16088317255835779297,14980343792244442100,16117446466101792250,18348192364299687668,16103533050031186221,2248667920546318324,17645014614501810142,13033136971408428539,18304846660734157062,8587363805015441920,1937919512567668588,1033320056934594325,17645011471679583607,5618045873795645989,8225688714870014207,2483472938274263056,26441857461484231,3218945969440362673,5618428795991046840,12331896655054058942,1226105282673041324,3077166569918788128,1351390752616381106,1221846856739643166,2604309923211645486,4962723437085868068,16077953959479721497,16261410477737636613,16163522351766126080,9253631062728176,6778448082418859521,2374028055034065376,72340172822286368,1731034970800910593,16181536763159830622,9253631066922480,1593747657820648671,2313444701360951905,16069601992200225200,72819413895741491,423268399723513311,2386632786629751069,10402735560507388640,360672730562819040,16153125450692887042,17429037305546826275,376927910495271709,267083477638212400,85569698640625707,17372036388924621570,1576032674183782749,17732324516691009012,6769787822382477661,15209413779215605649,98498798688493044,16072790742420817855,152559531313728005,1252531202258427650,13050874638738337286,5900372117887733766,756412670996583903,13033138054251939102,505722711005202180,17502608136134088011,16144884793058775389,1019256079892087329,2387684117881361887,9009406903452193,2314985481416351778,13470651258205046704,17781867203536267191,2315044126109888605,6133938024455677407,6134502329792454434,74113818759971554,1019521479095480865,4782244508398200287,1161930903574142755,16312343665527693825,3172187262662598449,3176690656048701234,2504829728547027726,7269106817674750766,436803398039264753,7283973444183920214,6769016211451307350,16089987011990910546,16214648474776461619,17757697049650405986,17802174486029362087,6994108947999191645,7340970683991681570,12020492188944260595,1595186818479756966,423077085302363662,148079885977771823,4255376932249549666,144726593890021602,1156880717282926434,7720823024650694160,6774959762008314209,1009261566519922178,6769156671741681771,2545468245500027090,16072791476875681822,627371499368351987,5038974232985207054,3759184238536373557,1374442895897588703,17513937459889771776,3481810861974680157,3461773444661674112,216225580599752159,2198692660463883011,87221447995117043,9161974439456284176,217665928398074418,1157426208175682527,5851641633690357776,6768912306678919905,4463084892977430722,16074787499306680495,1225038331886502965,12683225144044159248,1373126200426296624,2453990464289919153,239628877967872851,6284545750093324656,1392545638483571537,2888273968158283070,3881831178611598815,63474442507110406,578771785946624774,1742356642548539235,5972055686842103263,9358903428750709587,17672143561821257953,4777179969965005746,1157706983360814914,5971565379246625008,807797218007254028,14077671962009669649,5563598178811384065,16148709821340933620,16145651095927054416,9816659895771152,3881821807843663361,1171848430053601295,74322313399252447,2166707860146966529,2002003694875377936,6769002252845584990,14038667771162611716,5837040098937388070,1033430754549663057,13570899860056782216,6768914004333935650,3995282478018580,6995028221545754898,3329812929810746099,3723126399739056931,12840365473661158709,10024434295251381043,17920912959571563231,16121492192981103709,14464589761372615749,16213206078207577595,14464445071564233673,16142024843861146763,1010475383779442170,5034758310411243009,8385124037386374662,129524686745]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_2 : List (List Nat) := [[w79,w0,w1,w2,w4,w3],[w0,w1,w2,w108,w4,w3],[w0,w1,w2,w4,w104],[w0,w1,w2,w25,w4,w3],[w0,w1,w2,w25,w4],[w28,w96,w0,w2,w4,w3],[w28,w86,w0,w2,w4,w3],[w28,w0,w2,w4,w3,w16],[w28,w0,w1,w12,w2,w4,w3],[w28,w13,w0,w1,w2,w4,w3],[w28,w0,w1,w10,w2,w4,w3],[w28,w9,w0,w1,w2,w4,w3],[w28,w0,w1,w2,w6,w4,w3],[w0,w635,w1,w2,w4,w3],[w348,w0,w1,w2,w4,w3],[w0,w1,w114,w2,w4,w3],[w13,w96,w0,w1,w2,w4,w3],[w0,w1,w56,w2,w4,w3],[w144,w0,w1,w2,w4,w3],[w0,w1,w2,w136,w4,w3],[w262,w0,w1,w2,w4,w3],[w145,w0,w1,w2,w4,w3],[w14,w0,w23,w2,w4,w3],[w0,w23,w1,w10,w2,w4,w3],[w9,w0,w23,w1,w2,w4,w3],[w0,w23,w1,w2,w6,w3],[w0,w363,w1,w2,w4,w3],[w274,w0,w1,w2,w4,w3],[w0,w1,w2,w294,w4,w3],[w0,w641,w1,w2,w4,w3],[w0,w64,w1,w12,w2,w4,w3],[w13,w0,w64,w1,w2,w4,w3],[w122,w0,w1,w2,w4,w3],[w339,w0,w1,w2,w4,w3],[w0,w1,w12,w2,w4,w3,w16],[w13,w0,w1,w2,w4,w3,w16],[w0,w1,w10,w2,w4,w16],[w0,w1,w235,w2,w4,w3],[w70,w0,w1,w2,w4,w3],[w0,w1,w2,w6,w4,w16],[w0,w1,w2,w17,w4,w3],[w0,w1,w2,w17,w3],[w0,w608,w1,w2,w4,w3],[w281,w0,w1,w2,w4,w3],[w0,w1,w2,w236,w4,w3],[w0,w1,w197,w2,w4,w3],[w0,w1,w2,w203,w4,w3],[w72,w0,w1,w12,w2,w4,w3],[w72,w13,w0,w1,w2,w4,w3],[w0,w638,w1,w2,w4,w3],[w85,w0,w1,w2,w4,w3],[w0,w1,w2,w33,w4,w3],[w0,w227,w1,w2,w4,w3],[w0,w150,w1,w2,w4,w3],[w14,w0,w1,w12,w2,w4,w3],[w13,w14,w0,w1,w2,w4,w3],[w14,w0,w1,w10,w2,w4],[w14,w0,w1,w2,w6,w4],[w0,w1,w12,w2,w101,w4,w3],[w0,w1,w2,w101,w4,w3],[w35,w0,w1,w12,w2,w4,w3],[w35,w0,w1,w2,w4,w3],[w0,w1,w12,w2,w178,w4,w3],[w142,w0,w1,w12,w2,w4,w3],[w13,w0,w1,w12,w2,w3],[w0,w1,w44,w2,w4,w3],[w0,w1,w12,w2,w4,w3,w179],[w61,w0,w1,w12,w2,w4,w3],[w61,w0,w1,w2,w4,w3],[w0,w1,w12,w2,w4,w3,w27],[w9,w0,w1,w12,w2,w4,w3],[w77,w13,w0,w1,w2,w4,w3],[w13,w0,w100,w1,w2,w4,w3],[w0,w100,w1,w2,w4,w3],[w119,w13,w0,w1,w2,w4,w3],[w13,w43,w0,w1,w2,w4,w3],[w43,w0,w1,w2,w4,w3],[w187,w13,w0,w1,w2,w4,w3],[w13,w0,w1,w372,w2,w4,w3],[w182,w13,w0,w1,w2,w4,w3],[w13,w0,w364,w1,w2,w4,w3],[w37,w13,w0,w1,w2,w4,w3],[w37,w0,w1,w2,w4,w3],[w13,w0,w1,w2,w4,w3,w251],[w204,w13,w0,w1,w2,w4,w3],[w13,w0,w1,w2,w47,w4,w3],[w0,w1,w2,w47,w4,w3],[w13,w0,w1,w10,w2,w4,w3],[w13,w0,w1,w2,w4,w3,w27],[w83,w13,w0,w1,w2,w4,w3],[w13,w9,w0,w1,w2,w4,w3],[w0,w1,w10,w2,w109,w4,w3],[w0,w1,w2,w109,w4,w3],[w39,w0,w1,w10,w2,w4,w3],[w39,w0,w1,w2,w4,w3],[w0,w10,w2,w48,w4,w3],[w0,w2,w48,w4,w3],[w31,w0,w1,w10,w2,w4,w3],[w31,w0,w10,w2,w4,w3],[w31,w0,w2,w4,w3],[w26,w0,w1,w10,w2,w4,w3],[w26,w0,w1,w2,w4,w3],[w9,w0,w1,w10,w2,w4,w3],[w9,w0,w1,w10,w2,w4],[w9,w0,w1,w2,w4,w3],[w0,w1,w10,w2,w4,w27],[w0,w1,w10,w2,w6,w4,w3],[w94,w0,w1,w2,w4,w3],[w267,w0,w1,w2,w4,w3],[w0,w1,w2,w6,w4,w27],[w0,w1,w2,w81,w4,w3],[w0,w609,w1,w2,w4,w3],[w357,w0,w1,w2,w4,w3],[w0,w1,w10,w2,w4,w3],[w0,w1,w2,w116,w4,w3],[w83,w9,w0,w1,w2,w4],[w67,w9,w0,w1,w2,w4,w3],[w9,w0,w107,w1,w2,w4,w3],[w0,w107,w1,w2,w4,w3],[w161,w9,w0,w1,w2,w4,w3],[w9,w49,w0,w1,w2,w4,w3],[w49,w0,w1,w2,w4,w3],[w257,w9,w0,w1,w2,w4,w3],[w9,w0,w640,w1,w2,w4,w3],[w37,w9,w0,w1,w2,w4,w3],[w9,w0,w1,w52,w2,w4,w3],[w0,w1,w52,w2,w4,w3],[w9,w0,w1,w2,w6,w4,w3],[w9,w0,w1,w2,w6,w4],[w68,w9,w0,w1,w2,w4],[w82,w0,w1,w2,w6,w4,w3],[w0,w1,w2,w6,w4,w38,w3],[w0,w1,w2,w4,w38,w3],[w22,w0,w1,w2,w6,w4,w3],[w22,w0,w1,w2,w4,w3],[w146,w0,w1,w2,w6,w4,w3],[w0,w228,w1,w2,w6,w4,w3],[w140,w0,w1,w2,w6,w4,w3],[w0,w1,w44,w2,w6,w4,w3],[w0,w1,w2,w6,w4,w34,w3],[w0,w1,w2,w4,w34,w3],[w29,w0,w1,w2,w6,w4,w3],[w29,w0,w1,w2,w4,w3],[w37,w0,w1,w2,w6,w4,w3],[w0,w610,w1,w2,w4,w3],[w604,w0,w1,w2,w4,w3],[w0,w1,w2,w291,w4,w3],[w0,w1,w233,w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_7_2 : LevelN true s13_T 7 s13_d_7_2 := levelStep_fast (nl := 1721) (nx := s13_x_6) (decHints s13_P 7690 [16072785279857048288,915601875520064755,4463082911108563214,5034743545655648479,14149734208399937034,16133123070733665759,770642331271122757,9800060654219441119,9011057299317327872,9223794255762819072,9332163788377950208,9042407120038125358,1744403750644241887,16072135267041142808,72347929328683315,6187682074205360144,4510064985372804,17729039916181085979,17295605837561121613,1157061024428392253,1945570500923166209,1013311084686217499,9824003963425871327,17501451449842097656,18025701718225237341,3322906516618528093,986815100437196808,6187680175007413215,1157442730780319503,17366191329679726047,1231274877896296029,7340645694866351583,3881840857172539524,1157715409678441988,6769720640155812123,9227961331017310566,576890528714461200,9368190972925959950,16145516672979045904,16941965521166089745,1406108315154415664,1016201490240483422,6769221470683955328,145486292079194485,3978648864541442312,6769720935977475569,11988003411253715334,6175664283667268321,6770896516960271448,3397506290071603013,14068670240277857667,9608519213346261432,6657972889638033272,1161949664113055064,2441889724843041555,16117031789619851835,3703612101201442133,3459624413742620416,5474193954323903827,12337702817468068691,1572985518437031915,16946501508364167998,17752609595662360049,5838073458544861008,2168313754291187937,73498044588225925,4054892440543363297,6187728394644243935,16068908710458764818,17546887265700086133,5984190984866834269,8493522905838043361,9227340124355962899,9259496894918680448,17402719859249602038,8493518296556098909,63474786104494086,16077319365364023521,1402272133090973797,5782587114600391041,1009384668472455392,1288748578830880257,4996379015026638990,1690502710820013279,310819108121804894,1157442765408239876,6771691486241441040,8493519519875391383,4465058305902337530,3528715464504047075,16086312571601031951,6141514783369598565,9599388569559193825,1238741892133335043,2453990486363284054,3842508596073641227,10232741458997993557,6771690850586386459,1216208697863196871,1216226290049229024,9646598214562996736,16166198757439168288,16150154626834120176,4465846868598607344,15142738226149392436,15241834791560568309,217230371069254949,4463912035187721695,17306293163425267732,3459098778243489792,13599760380850275073,14051498466974876547,6771027757920428827,13589715174118331272,758257655030844360,1517151981239866704,6770340777128437029,17329905174819496120,382811813247466573,16514966899382487048,2162225759923941617,6196986141540212619,6393288340690821003,4890632951069279713,72339138010995716,2146121082511294721,1154014265319785951,674960577463813599,897869089423303649,991051335591653808,63361563821670664,16077226755937534224,16224602425941430677,13741192610035138226,16069852680406818590,18352256555815925441,6823211844688103773,2212641113851158286,12758956133348967903,10092876131211518238,10799383513810308130,4005352636825858326,6773065884366718720,14632478730193209240,9646688508598799138,8943570434905366000,17027570551291855839,14631657072321501713,1755827470358633969,10096491891728894012,10799416830717058876,14417063512860651882,16270412662844804236,10799458827296971971,1843625011521871355,16150718243545931800,6769156877899456533,16145651095927054553,10237212028751175696,5662677869885776128,1154576837114725768,12961082701139361808,72073056322979881,11391893194896638209,6771350322313740767,1192910639572648953,9358906101609664526,17654363006331683384,1290314630258035293,5931329636633808942,16249802735198541906,6769059741259256453,11207563776437907482,5859473392671936648,9295726260697716861,6995922720091178766,17294230346893488360,581299774649743965,1254299079312150798,16135304518822441606,9455345373151791683,16217042957133982520,5358713270815297536,2616677095374601716,89511109989364772,14645125721167361025,1157442700195202052,6770113818070618128,6773943298939871610,1010229126014918145,7926632216841555458,11385396733078000095,16070933392784432673,4962735703981492901,13186945439240969727,8302535294041224977,1681908718280269303,8324970594310754641,15735004447674685271,16887918075670393458,17739926543265890576,1373932919016651357,15122873552423744305,4229129790229438258,3664437867525126222,6850964263572518367,8409873325256810014,16104383943439883767,16214451733300573700,3319634193083851010,10356693610914080223,6769327358415855473,1852632210720649611,16502784829599835518,795853239302241777,16235527303697880287,13105283953053065556,16084572114502299163,1161002775219305283,2533005813556842542,11195369251984334327,377725351953920737,18112913333446266359,17381421764261860575,17501283224618376029,18163825838165975345,17421576395814802749,5616789375264631901,9682165122954293557,18133145111926738961,15446324127847103581,2166448983106574466,17429279039676370456,16079326201748876573,843585862844153523,17496638887551164347,6115656492484431949,63333078354845204,12420360104788753889,17496684524876985787,13105243114163460701,16077314381004709394,4464003876674992081,14258357241509175291,16259786815307537918,3269034805413371384,16145510081378899423,348429797503664561,75999403387519502,11386754752405438750,351014716297907717,18302925758303178250,6770112924727771394,3502989032361943405,17510133193746371551,74321509400732989,1224997790610951681,1406091616314200080,6769798798028699454,6770317980397592989,16071187488862175405,63347267234958340,1158832552133335888,5912752284072218640,9084294115739688786,6043561121460322432,576610288574265353,6756567689003136,1013327512640487441,11339492463167933968,17449405735935807976,14798256081088306525,8683547391840059520,6043673321020618712,2199745085322599306,218159080227240071,6769895956094513336,5995848482222647453,6768912932332077608,13285925147077841149,4074274781820427770,16145407885363935923,16150154616060829786,2174077608219697184,17672235920797993185,18254179193080192605,4774463238287212125,76563260048205279,6799855171146239745,72340173096902132,1157707747970899713,3321657472275340785,2158070705577125343,16117923409360270317,14870320081315838949,17176163717606297072,1013325380424455391,6773385113449305567,17379212785830720271,17716966724040998749,1726531439876239925,6769195980271216095,6482332773600321935,795993976722497040,1013360563185997023,16213432951590166757,10051502161162817583,629648388747232479,4463105576143811041,3323032611252854757,10078877820889607696,215627553558754783,6769515829820950748,16136219304278456190,16099258533717745653,7806264740486709221,2158352180527553570,16072817036768440438,15857192452696690515,7923604378621605996,9028653489891823888,3684065386456931548,3489709182246450655,7137663615378850064,5996795650358118111,4320604965962112819,16275815667910040610,14067009081347136561,1013796269119642301,7327266519507734032,2158568238881244895,94000274391118638,7921847206851960746,16097238467195691376,4194197084836372742,10330680171096306401,1300994994969228257,2512795415515094894,495224176946593267,18287108788418801145,495115450450027853,17739136417174130203,16127511194828214381,11466412988590484998,16095343152419984681,2487410891378076756,7923403107372180076,2670114176401483009,2384338943658310414,5617642567791665191,7723114466783518959,16149945019905941024,4750102529892384,16285623648667390434,16078891269074892097,17831937715276788758,2370454770497311085,13642774823667248722,16096267444245843446,6347506288324400918,7921904196924282591,4615662614527164833,16087456463503775083,16108335679225118642,16243917705668992022,4779772487880044324,13714832104169583186,5980584542372491846,12837147582730880479,15951181045535759862,17396830776088069855,16099285315684036085,6152319508064197121,13557737112655520735,13971596612050379999,6995555904906558411,9060154742646592085,6365031503967579255,2801081635561334049,9940894492824303747,9755886754408034392,1033708618073002139,12922381363607600472,5900572731282451952,4751494914782860603,16092315704536551219,6770569619309033924,7707453569658745642,10551359442538266853,9673153540606029301,8509074276908574917,5859663623618889063,7474389848735255582,16558422515518605023,16092911152812947303,3109417948356131171,12746713649590900007,16562933997094641242,5617486763476759843,16510573945301705340,16069245826843684016,7268752238463768854,1034897613145372243,14186171473325596247,7021230733283844216,1714575483614679153,2159035525424264982,4464231473114641872,14676310668268003110,14293851643574510815,6680427486060899509,17966771478815266165,5619846251069960557,5871872747166424918,5840697087796738173,8463079380098701073,2946162663076247515,3221619326816385138,5775548906820658546,13931433409669119477,11921332850935260446,3585712098255401189,12336119001967026718,4841130864268176883,16084240078317839071,3617010905430044726,126694663333768690,7922406935192067851,10660619249350270834,2464175022019654114,4858806626472305093,7196697232749046450,12948377038135238668,3953894399842323971,16317225289253981701,7724485227568533681,2512764960895021282,2522053670488681257,11741502292384823007,3471750994158547859,16105837579408387572,802216548896913974,852145635220447004,2674613833288595507,8062408638615040450,13939730686961262064,13574657701880836545,319176414172409926,2316328012824560960,1244928346869210178,1654004609972625172,16088866535589474882,2604237331548481122,2020944556773990155,16134811916049521698,800552338232049621,13987147373872432863,2177005394045514529,7924843514492322748,257951991775310708,232576255221001712,16119629859582905904,17523703010866116833,796627021602202733,16360208744428036371,4230324857019379890,5106839192390984619,2179538672094671661,4229912707440032824,3536235239274854111,17731018907562896883,1382798614713310749,4039219065465483267,3823046675593736971,2177506054457402706,12962227714460422968,7922688480308611901,12338935969417655091,2158445638859314911,384740610367677358,1370067826795536131,7924887860433584915,4197227607558114197,16083407730197338099,13171809325309358707,3906373759147403962,16098862589037224907,8133695655223332918,1011921453473311543,12872816002296908684,3678157452902675232,14636191167005013285,15797699383491686947,15235100927338501855,16117029650074317075,1400053999647587670,7400660968343527179,5002925450061753867,8349405245469274891,1024630686903902388,3508907961152644405,17345806818092298419,16129147251420290589,17685068134733624691,13312747592963485168,16096065916653584560,13153912827037511269,4642637750273511008,7052833146332187414,7162657863782293419,5002925842420338869,3976105129890334411,12731991365789081355,17462163713032953168,16092309676566398573,1032227453645718886,6173043454041721634,6128890101720019859,12912496192460480819,17569935997227176236,6752361757558339181,7922917700635866539,6395305969453249221,2453995961952165666,1923241088120730891,17657226190413410481,12890721960513107517,17519883341178647354,1022619843732661101,2537336344219300693,14641830372453019122,6508637777126643423,11992506252514798419,796679135359291472,363497304353695243,495179758710759093,17448519433040367189,5859554571595400813,7412737612009403359,16168228972045316286,18306223047413719123,10745061405657989383,17356909110881578485,13065472483889542189,5842582303951204638,17443812546846950367,17327281857041790573,1033032279126906733,815296527401117407,7922806871012238859,16090057402026423623,16093181020015056390,1446412231698503542,12973501493096773343,2987820882012881238,18119916060969018427,278963703776593773,16092858032570716116,16090647744960875298,6770084210426531446,6874145783472840530,16092578502142039519,8565696330430370918,16094570801542736719,17429301659728499574,6780843098085474637,7922084584721029909,16236568601956536584,2167769903755616091,13136436406986806495,16002809960493700577,6969016262721451755,16938578768995377889,5775934644653842181,2166427043994353168,5843146596620285407,13180718762607173464,17394603180881600878,5768638911934978909,6017898848386905823,1641084810375337183,9718502292248912225,1014736967502263635,9259488875877832277,9745209402363747088,1214931694825590256,9718505583679592528,802007936486895092,5814341864307385567,7412738144389387538,5617259630471638524,7921980038402345857,6515404593716655384,1033161459580078894,12904184540657247578,17980303800803974912,1513404823074023533,13599197767257862667,18066947054445992464,18384502842677616925,1504075099477612349,6533504425841963193,12324957502502723499,9254328423732345530,13289553730926349141,11582280636819759013,6298113523418827787,8349486205602981599,16233345756664566122,8319099684842527317,1522062138142826003,11623216675824161521,5840695228312259339,16509651638149837137,218227983648321010,14641449791062635255,16209913102000923431,6764912049703583539,6797587475621811027,16277783599329776863,1983518075907989845,7125065276336824085,9502593143358844402,16115841467897274214,10238237621908238180,7407126309760296293,6679239048900780978,1609563625266124511,16213487944019809806,16087021510576395266,5625724770172685332,17500779463251869200,1679263101633819792,7412719182253395937,18149539567787527703,16150154695557570683,33845132030697488,16113336182057819650,4465464026002747889,10871506354285502300,1329933182324796918,6383534742969751263,17130170018682036187,2166862651351747345,17979459823178281439,16123253883926441021,16134548075956866198,7931811870642212758,2372752533548437008,14226293900820129503,9079712069644730337,16150154695559286277,711883389892878352,16088360575101633249,5625460887382019604,18307665015191445008,1034668506898318592,10112568111155216208,13043234873308613387,1784873650533563921,3311656546329552149,5616735163527716755,12024393773966429153,8421622501411101956,816767883602325013,1203957215114868050,12024331720899092270,7922642462065585654,2168262454452384602,8421461974127079909,3536296589975182870,18028977635150061326,12024386790059375213,4964035463990636024,4208084127454290851,1040335475727443679,12280743821749716783,17512596741825816354,16209993352655345981,1258659040023875953,4466128806471474805,16166762592901259464,5696492837857526033,16293585720537320971,16083214169963549489,7179761869542079910,18349599129073562335,7179336915365198445,4829963704390447583,18421657523765607615,4735217311407344493,16135395678631431796,8823978225705513654,2971799021851752159,5137320694269951475,1250714219222195391,4733418920587222804,4773856146290196853,9183191987660447554,12911244610851064650,17502249097976623839,9393936139796601165,4934078182591427767,10839588465196616523,17819255947146424807,17567255662169471853,16074371415995046765,224635409026530133,17428908641682469136,8071319206883105337,8158049945962688737,3978699455869142835,3617259175413887713,16361928975875749599,3703893361783762416,13424722200736999135,12618512457093063484,1043280930152014307,8987557121306015602,8421630783222426126,8166560171067285880,8198485887264438033,16103203069197376759,16100494866330460196,4466871402765351921,10902648152145049433,17858768179514812282,8824711912617355101,8987310049897574773,18210247539829076341,12066206490451977581,13129085396395894475,4262487057369380476,18226594453541223026,7333794562574805309,7158437939836833274,16240943900767864543,7829191138054758756,1593736243675707103,11985809494141265422,1275628955933762251,18298652291881439711,16102970105983337517,13154009522603255747,3882022949397121964,16126007174801776405,17998318521774905749,7838197786756492397,16275004043347864267,17845423560983253338,2168248095394085741,17887718564512603639,8494294306616021983,14330286963868224378,13033318374955212654,16419952775258316321,7923773777749342755,11989873994147225373,16806855656268521698,16077323042121244514,17303442531174723188,6769228558157082721,15483161586461761308,9038151429933329908,16080620198348811762,14021894627421715158,16290104457933532202,17861312483675218576,1136278669577222461,853114392032708606,7925727172723400494,16297965221528443368,9682740427269320706,936422026345576465,17454591789258233567,11484482587516276333,738019979577859569,13972100506565468004,4721144243367574218,18429546472287325686,6771947734761750125,16636101782783057708,7597000717406989813,18206942970589529823,1450088998023454530,7924618866197063391,1467019952736040110,16289958892146920130,4781149297031517184,16089746144899440114,9574409455660048803,2728939656193198784,14971783616112319993,18069051667403948586,3082088185329416301,3235519131987141292,2505741811799942879,7062209555316497906,16584048643777095391,10871514638931881456,2447388811054687847,9331849613581672198,1746855656499115743,17789045771778187740,9358903432517217780,12794129954968724008,1602296573057851779,16086326565105860737,1621135298347887366,10335187365133386006,206931347680917215,16636083091020594675,1733989168357177956,7626536026778855446,16126095901754813622,7923615555978751222,15483207777717286537,18333580030032834033,933071328335159259,5723496808492912114,1791229089977167347,17789148631610547992,16096990341029617516,14330413394333382742,16113275839055322985,15842292543512076278,17450798615226069007,3693002203827483433,16068981948486960095,2341306192849023239,2728900930254491120,221524370216656442,12960193352148455187,10871554732933241661,895639086320676336,4264586886459306459,17447511063775940371,13832488936860561533,1016009076026514877,17714591570519635613,5210095019827883629,17723598782390981855,15894855792566132512,16093152602552557049,11335698758688964598,16099179956620097181,1031526010102185158,5859552920615211088,1536379836896976464,1090143579247695125,13389406003314957810,17830266455460805072,18001082022736802397,495150730812716832,11343562460031168094,9302308716569561975,14295488306074774966,15483203599400447480,16097700014188293622,6259831057955382277,10871496527428222456,16152687891060270698,364229916972146711,148058097037336334,16221451149194952990,17622723851710554379,3189146819826903613,16297438819515434209,16225381129899610816,8609261752481406841,12715530776909318111,12542540425956473516,2579282625213971639,9076161611309036327,13314199872046695856,1968123684188635312,16252455667654205409,135482791494046038]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7 : List (List Nat) := (s13_d_7_0 ++ (s13_d_7_1 ++ s13_d_7_2))
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := (LevelN_append s13_l_7_0 (LevelN_append s13_l_7_1 s13_l_7_2))
def s13_x_7 := toC16 s13_d_7
theorem s13_n_7 : 448 = s13_d_7.length := by decide +kernel
def s13_d_8 : List (List Nat) := [[w19,w0,w1,w2,w4,w3],[w0,w1,w57,w2,w4,w3],[w92,w0,w1,w2,w4,w3],[w20,w0,w1,w2,w4,w3],[w8,w0,w1,w2,w4,w3],[w0,w1,w2,w21,w4,w3],[w5,w0,w1,w2,w4,w3],[w30,w0,w1,w2,w4,w3],[w15,w0,w1,w2,w4,w3],[w11,w0,w1,w2,w4,w3],[w18,w0,w1,w2,w4,w3],[w0,w1,w2,w4,w3,w118],[w66,w0,w1,w2,w4,w3],[w45,w0,w1,w2,w4,w3],[w0,w63,w1,w2,w4,w3],[w0,w1,w2,w42,w4,w3],[w28,w0,w1,w2,w4,w3],[w96,w0,w1,w2,w4,w3],[w0,w23,w1,w2,w4,w3],[w86,w0,w1,w2,w4,w3],[w0,w64,w1,w2,w4,w3],[w0,w1,w2,w4,w3,w16],[w72,w0,w1,w2,w4,w3],[w14,w0,w1,w2,w4,w3],[w0,w1,w12,w2,w4,w3],[w13,w0,w1,w2,w4,w3],[w0,w1,w10,w2,w4,w3],[w0,w1,w2,w4,w3,w27],[w83,w0,w1,w2,w4,w3],[w9,w0,w1,w2,w4,w3],[w0,w1,w2,w6,w4,w3],[w68,w0,w1,w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_8 : LevelN true s13_T 8 s13_d_8 := levelStep_fast (nl := 448) (nx := s13_x_7) (decHints s13_P 1846 [8211154700261595931,16263537162984558107,16263343637379351024,9363794769322120688,1212295684711039728,12853021668124582320,1270282686563545313,1995923357740299359,147245541152922384,17415720686193803522,1274819621883588904,10308195559614418702,10313903918290767380,16247003803668930070,1539965075318711280,4541421741798072238,6880964284974652676,17573530500049786327,16264311207611815693,16220588895314752432,13974917150269501873,15127626472395684081,1950535537040404497,10805893685580992945,8357993789430767394,17417075563948995089,6901187394861436853,4563218660942279101,5548294962205143496,17942163984537829877,17960277193860970527,17518811369949982470,10439122876142197923,6700952584454081019,7850232505593279477,14024021914081164351,6561484026550931281,2061788574199774527,17523249897041818080,2318860389114441900,4542952249498814192,11457721508744403727,18311410644723015428,14769730242459705260,4261444135429795919,13897845215794792176,1094321015633539091,16076597286479536629,3670920363806497216,2665498621906909903,17561421381575434091,17568788204975230221,17396576285024537869,14050561840638950669,17446752509139221279,18145248833032605490,1006192493133286669,17429175809381146605,16090813859742297613,13166239285869671904,12541955281515318774,1007803347412705503,18261827107018206190,1942230008274562829,16424746103178965679,5886222374332580063,4252438482332021535,1085390939376121586,18320365242218995964,201832933493812493,5785700569922473730,2157277126655799328,17679713011644900672,2954888193454862365,5697646853088326578,134870766686679575,3387233733221293565,2157550428973414319,4896136222363033905,4268043404680799218,2157876360615240626,10456786665469047393,12762624865466978783,13695974031054606815,17303357470016778787,160761459681202717,17301423497308814139,9723344291893468996,4286004498619769311,2157926878591045872,2372567903790817442,12834682466190690223,670764004909653488,5709236049678449410,17642340645067797034,17357219463375436647,3593621229638065008,16119260451704881657,2160938231616371761,3187190136793325539,4746534651089248059,2238802436298877682,2157523193989904125,4746542364563876945,4746700489735736853,3177361963533590294,4746561102246965985,13473716611516210682,16225611966945575391,2314865661504458225,1459693211982356240,1521638469747540990,16227909753846493921,17501363214028709362,5899484699019011357,5899484718866312727,5899449543084150297,14203774749460078107,16093314885456056799,18071474234839462368,18077982296033575453,16081822860228490525,1324585032488980833,14191322233267362639,1508835746264319984,12885063061445566943,17456479535224732419,17316885998144184234,12620244972967308813,1157442826642853402,14275832661973872144,7052608557759160799,16068968673077895455,16203675486425645425,78322469693632259,266189222699970992,12817555711787473691,1946806141811367409,6277443407976599569,9302028759678710037,16122040664262767329,17501418189610480864,9582476692314625821,12042051326568166369,18143819213726398689,1418881925352900381,17301438275709415614,12804208790063919271,12761794526878309123,16208931907944177425,14923523065576128991,579013676667821829,16077307167389467103,1249781817538184321,3425119586609733039,13267040105171262967,16072815464250480657,1014348821958630785,16203938220547670495,10732939039982346070,5985096855864604641,10511121912311022047,17370858867781656320,265850976352858248,1953154938626240571,17415894924660945328,17415948740113545501,16220569967094941981,16072803571520439216,16073744122395211153,4268024352474380177,12186161018461614305,14492004028212179937,1004832556801137425,16408389763909066522,16229651536439893521,1275329152426304435,16071623993744890670,1949515161560156945,1276736525699231969,17789775948524150670,12541950603832713509,9164031124223230431,11664092273039060499,15105600701531627024,2158034681588347602,7646533111696777546,12889631924646965985,17357323892298955539,17357359076671072797,11664057037647628829,1004331243558084125,1972031832285114558,2279348665562560993,1275045421025189774,1419160609134599998,17717525001019669262,18221809738526547811,5187528630747480093,6565677478522517217,3321318821876194524,6870521809387172319,2159953069850596855,4969101093510438827,6836710279999334901,5899596893353094715,16076543770756455920,16091732823041318321,2157756065030994801,12817220478848589785,873123537805763509,2158000335339241951,6107408124769876796,5722982151225721311,11249420955803196914,2160533612663797871,2216297810542664652,4272774631733051871,1356110278964597215,6709788202079867359,17856510811097854815,5773034935962464057,12616022891832483387,14347893857306680828,18423977843510605615,13024193776256671499,2159425303886033635,1270281055295889293,15122996417894767199,5800458001060797947,17667355245346943279,12978799629319336221,15122824882961899281,2157700180659215870,10961182398601092894,1278756318683405809,13889628264260640241,5628923260721386424,2158785911076485167,5729406527511327085,12750220011769830909,15781208985303317711,3322216023806324699,13024936801278353887,16252961028250140093,16275778249275052787,16279982636283932189,16217213733670100464,17676085318002807728,15697807919588208388,1788456103961493012,17578076209583087406,16095616531112615181,10312671339950175985,13470793280681275871,14635887331955904017,16077284360545094459,1244665793670871087,17595413051716402575,14684868522065125146,18330177225772365439,12788285541761247005,2160809410058726940,3395134546838564765,3310462324798594545,17928676120782162688,17366688854445305766,206937081774268298,4310215335590505972,16073879362489810222,16075442601643077985,3310446678818888577,4258313835633515392,12816982211986252091,16099226008436092408,3313808060839754498,11393528592560414688,2301867102655568881,4268020549601344270,84988821177757921,2390831826650134753,1008753114584529681,4746532202030948239,3310956196025925151,330490112]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_x_8 := toC16 s13_d_8
theorem s13_n_8 : 32 = s13_d_8.length := rfl
def s13_d_9 : List (List Nat) := [[w0,w1,w2,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_9 : LevelN true s13_T 9 s13_d_9 := levelStep_fast (nl := 32) (nx := s13_x_8) (decHints s13_P 40 [18099709548497532703,17560587384058032001,6890775023300272098,12948569873211917300,7563108692686485747,13976181626631337871,4289946600553706303]) s13_cfg s13_l_8 s13_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 10 := lowSearch s13_B s13_l_9 (by decide +kernel)

def stop_T : Nat := 3606876422335819776
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,16,17),(1,16,18),(2,8,12),(3,4,12),(4,1,17),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,10,[2,4,3,1,5],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,10,[2,4,3,1,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[12,13,14,15,17,18,19,25,26,27,28,29,30,31,33,34,35,36,37,38,39,41,44,45,49,50,51,57,60,61],[0,1,2,3,4,5,6,7,8,9,10,11,16,20,21,22,23,24,32,40,42,43,46,47,48,52,53,54,55,56,58,59,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4096,8192,16384,32768,131072,262144,524288,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,2199023255552,17592186044416,35184372088832,562949953421312,1125899906842624,2251799813685248,144115188075855872,1152921504606846976,2305843009213693952]
def stop_QM : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,2048,65536,1048576,2097152,4194304,8388608,16777216,4294967296,1099511627776,4398046511104,8796093022208,70368744177664,140737488355328,281474976710656,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,288230376151711744,576460752303423488,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 17179869183 30 34 17179869184 (ofL [17179869185,4398046511360,1125899906908160,288230376168488960,4294967296,1099511627840,281474976727040,72057594042122240,1073741824,274877906960,70368744181760,18014398510530560,268435456,68719476740,17592186045440,4503599627632640,67108864]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w4,w3,w778]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 1 [12286]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 3606876422335819776
def wit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [5, 3]⟩, ⟨.and, [15, 1]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 14]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 17) (p1 := 21) (p2 := 29) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127636__k13

theorem PEqualNP.Outside.V_meta_127636__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3606876422335819776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3606876422335819776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127636__k13.upper, PEqualNP.Outside.V_meta_127636__k13.lower⟩
