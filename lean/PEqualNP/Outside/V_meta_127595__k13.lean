import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127595__k13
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
def w0 : Nat := 14757395258967641292
def w1 : Nat := 17361641481138401520
def w2 : Nat := 12297829382473034410
def w3 : Nat := 18374966859414961920
def w4 : Nat := 18446462603027742720
def w5 : Nat := 18446744069414584320
def w6 : Nat := 14757170082422194176
def w7 : Nat := 18432388630850633676
def w8 : Nat := 57421771435671756
def w9 : Nat := 225176545447116
def w10 : Nat := 11574427654092267680
def w11 : Nat := 14699973487531969536
def w12 : Nat := 3472540227093983472
def w13 : Nat := 18432387754677305088
def w14 : Nat := 225179981368524
def w15 : Nat := 2459565876494606882
def w16 : Nat := 14757394382794312704
def w17 : Nat := 47851476196393130
def w18 : Nat := 5787213827046133840
def w19 : Nat := 18374686483949813760
def w20 : Nat := 14757395255531667456
def w21 : Nat := 18229723555195321596
def w22 : Nat := 18446518892869189632
def w23 : Nat := 3472328296227680304
def w24 : Nat := 13889313184910721216
def w25 : Nat := 2315026818062655648
def w26 : Nat := 280375465148160
def w27 : Nat := 18446462598732840960
def w28 : Nat := 3472329120861401328
def w29 : Nat := 9838263505978427528
def w30 : Nat := 868082074056920076
def w31 : Nat := 17197820544983690922
def w32 : Nat := 57646071807790284
def w33 : Nat := 18446650250148948650
def w34 : Nat := 3689348813882916864
def w35 : Nat := 67555025218437360
def w36 : Nat := 18446687779573189836
def w37 : Nat := 2459715994191571626
def w38 : Nat := 17216961135462248174
def w39 : Nat := 17361641477096079360
def w40 : Nat := 281251638476748
def w41 : Nat := 14766965554206919918
def w42 : Nat := 4919131752989213764
def w43 : Nat := 18446742978492890880
def w44 : Nat := 18422818335611355050
def w45 : Nat := 18374967735588290508
def w46 : Nat := 3508357643010846896
def w47 : Nat := 14719114078010526788
def w48 : Nat := 14757170083281174528
def w49 : Nat := 15987178193492639744
def w50 : Nat := 18432388630837264128
def w51 : Nat := 18446463479201071308
def w52 : Nat := 12587190073825341102
def w53 : Nat := 18446500132451983906
def w54 : Nat := 71777214277877760
def w55 : Nat := 14738254668489084040
def w56 : Nat := 18432107379212156928
def w57 : Nat := 13511829677408496
def w58 : Nat := 18446556422293422080
def w59 : Nat := 187647121205930
def w60 : Nat := 3526372316402430192
def w61 : Nat := 17216735958916801058
def w62 : Nat := 18085043209519168250
def w63 : Nat := 18226345803934399728
def w64 : Nat := 3689292520605548544
def w65 : Nat := 18389322302270537472
def w66 : Nat := 18442521884617670400
def w67 : Nat := 18446727516610621680
def w68 : Nat := 1157513409031327824
def w69 : Nat := 2459566460610159274
def w70 : Nat := 10127624197330734220
def w71 : Nat := 11719107999768421026
def w72 : Nat := 14699973487545339084
def w73 : Nat := 14771750701823216844
def w74 : Nat := 17072280789786094828
def w75 : Nat := 18389041707765399552
def w76 : Nat := 14703351238792891404
def w77 : Nat := 18446518897164091392
def w78 : Nat := 9570879354831018
def w79 : Nat := 723401728380766730
def w80 : Nat := 3675218548428439500
def w81 : Nat := 6148820867675914240
def w82 : Nat := 12297679264776069666
def w83 : Nat := 14757170958595522764
def w84 : Nat := 15986934255957377024
def w85 : Nat := 17072196900484849824
def w86 : Nat := 17294086455919964160
def w87 : Nat := 18422724877122972330
def w88 : Nat := 66992066674950382
def w89 : Nat := 70932776479359228
def w90 : Nat := 3472469583471882416
def w91 : Nat := 3689330050029789730
def w92 : Nat := 12288259087233755784
def w93 : Nat := 12297641735351828480
def w94 : Nat := 15987028075795709952
def w95 : Nat := 18384537154654240546
def w96 : Nat := 18432388626559008768
def w97 : Nat := 18446462817776173056
def w98 : Nat := 18446463633819894000
def w99 : Nat := 9570295239278626
def w100 : Nat := 71776995251257548
def w101 : Nat := 1157443040287133776
def w102 : Nat := 2314886080574267552
def w103 : Nat := 3674993371882992384
def w104 : Nat := 5497853135693827148
def w105 : Nat := 12259548201515919906
def w106 : Nat := 12297829379609722880
def w107 : Nat := 14757245141270676548
def w108 : Nat := 14766740961777025194
def w109 : Nat := 17072280463368580256
def w110 : Nat := 17940362863843014904
def w111 : Nat := 18158790778715962368
def w112 : Nat := 18432388046735081284
def w113 : Nat := 18446475848706886668
def w114 : Nat := 18446742978476179200
def w115 : Nat := 278159262022908
def w116 : Nat := 281255930036172
def w117 : Nat := 3689348595698578176
def w118 : Nat := 12297828652328593920
def w119 : Nat := 12316969972951591662
def w120 : Nat := 13455272147882261178
def w121 : Nat := 14766740231632584704
def w122 : Nat := 14766740377661472802
def w123 : Nat := 15914838024376868060
def w124 : Nat := 17352634144442609872
def w125 : Nat := 18389322083230547712
def w126 : Nat := 18413248040372076424
def w127 : Nat := 18442521884633399280
def w128 : Nat := 18446515585744318512
def w129 : Nat := 71776119077928960
def w130 : Nat := 1085097073538173450
def w131 : Nat := 2350914877601620128
def w132 : Nat := 3689517697150995660
def w133 : Nat := 6148914689804861440
def w134 : Nat := 12659524727630441130
def w135 : Nat := 14757253971723439180
def w136 : Nat := 16204198715729174752
def w137 : Nat := 17198946462070664878
def w138 : Nat := 17216886076613765802
def w139 : Nat := 17216960843404471978
def w140 : Nat := 18172301783759649840
def w141 : Nat := 18228597638108347640
def w142 : Nat := 18446743197519511296
def w143 : Nat := 876173328588
def w144 : Nat := 176609055252640
def w145 : Nat := 14355442855575552
def w146 : Nat := 38281180957114504
def w147 : Nat := 1085086035472220160
def w148 : Nat := 1157654696275529936
def w149 : Nat := 3675217672255110912
def w150 : Nat := 3688504376923534080
def w151 : Nat := 6124988953138320640
def w152 : Nat := 9838338564826909900
def w153 : Nat := 12288258503118203392
def w154 : Nat := 13527593556008217258
def w155 : Nat := 14757320200119158920
def w156 : Nat := 17361376567555522560
def w157 : Nat := 17361429547038289968
def w158 : Nat := 18383974745866567584
def w159 : Nat := 18388477864458649392
def w160 : Nat := 18394107449893519172
def w161 : Nat := 18427509951728167594
def w162 : Nat := 18432163454305186560
def w163 : Nat := 18432388081094819660
def w164 : Nat := 18446516410378039536
def w165 : Nat := 18446687778714209484
def w166 : Nat := 18446744069414636748
def w167 : Nat := 262705969688302
def w168 : Nat := 264913582878960
def w169 : Nat := 281470681743360
def w170 : Nat := 9007886451605664
def w171 : Nat := 57421771422302208
def w172 : Nat := 71776338104549376
def w173 : Nat := 72001514649996492
def w174 : Nat := 1085099281151364108
def w175 : Nat := 3689345503322124336
def w176 : Nat := 3746714292041220300
def w177 : Nat := 3746767223218188528
def w178 : Nat := 6075448601311466576
def w179 : Nat := 6148909172203540560
def w180 : Nat := 8608480565726806016
def w181 : Nat := 12249977906276641280
def w182 : Nat := 14757394382780943360
def w183 : Nat := 14757451334060670924
def w184 : Nat := 14771525521841848320
def w185 : Nat := 17216923606038006988
def w186 : Nat := 17348130476094714048
def w187 : Nat := 17361654726817545468
def w188 : Nat := 17510262536618963712
def w189 : Nat := 17578393774649966592
def w190 : Nat := 18229710309516177648
def w191 : Nat := 18229723503655714032
def w192 : Nat := 18389305796714557488
def w193 : Nat := 18389322297992282112
def w194 : Nat := 18398892593229332480
def w195 : Nat := 18441958049916583714
def w196 : Nat := 18446550907555369040
def w197 : Nat := 18446744069987246626
def w198 : Nat := 75058848482372
def w199 : Nat := 141287244202112
def w200 : Nat := 150121132903628
def w201 : Nat := 211930866303168
def w202 : Nat := 225322574335214
def w203 : Nat := 281105609588650
def w204 : Nat := 13511005056270576
def w205 : Nat := 14355223815585792
def w206 : Nat := 21392424652505164
def w207 : Nat := 45036683478958240
def w208 : Nat := 57420895262343168
def w209 : Nat := 57434965575208140
def w210 : Nat := 71209853409623292
def w211 : Nat := 71777149870080240
def w212 : Nat := 723578337436019370
def w213 : Nat := 1011636502646099466
def w214 : Nat := 1012762419733073422
def w215 : Nat := 1080880403494997760
def w216 : Nat := 1157478087220277296
def w217 : Nat := 2497847057451721386
def w218 : Nat := 3459029222050296000
def w219 : Nat := 3463320959531888656
def w220 : Nat := 3463532340642377808
def w221 : Nat := 3463532890398191824
def w222 : Nat := 3463533027837145328
def w223 : Nat := 3472398939849781360
def w224 : Nat := 3472539402460262448
def w225 : Nat := 3472540230327791856
def w226 : Nat := 3526372316389847088
def w227 : Nat := 3688504376926679856
def w228 : Nat := 3727629994842259626
def w229 : Nat := 4539697694678990592
def w230 : Nat := 4919281870686178508
def w231 : Nat := 9838267921204808844
def w232 : Nat := 10127619782104352904
def w233 : Nat := 12297791853048793224
def w234 : Nat := 12297904441321516782
def w235 : Nat := 12297922840961417130
def w236 : Nat := 12731729132257292336
def w237 : Nat := 13522827173100698538
def w238 : Nat := 13902824189951262912
def w239 : Nat := 14699973539071577100
def w240 : Nat := 14699974363705298124
def w241 : Nat := 14700029562624999168
def w242 : Nat := 14738179901698377864
def w243 : Nat := 14754017507706719424
def w244 : Nat := 14757170078986272768
def w245 : Nat := 14757170907055915200
def w246 : Nat := 14757183328101338124
def w247 : Nat := 14757394709211827276
def w248 : Nat := 14757432788391882478
def w249 : Nat := 14766177968873799840
def w250 : Nat := 14766402595663432940
def w251 : Nat := 14766965550768717824
def w252 : Nat := 14766965550779859114
def w253 : Nat := 14771750482783227084
def w254 : Nat := 14974187289516638208
def w255 : Nat := 15875430926332779600
def w256 : Nat := 15987177609377087488
def w257 : Nat := 16204198440851267744
def w258 : Nat := 17149969068787297792
def w259 : Nat := 17216736543032353450
def w260 : Nat := 17216886368671541998
def w261 : Nat := 17307597460960505856
def w262 : Nat := 17348129651460993024
def w263 : Nat := 17361654726211194060
def w264 : Nat := 18229445395933298688
def w265 : Nat := 18229723554386857164
def w266 : Nat := 18350759642045021866
def w267 : Nat := 18355263310392917690
def w268 : Nat := 18374910784321932288
def w269 : Nat := 18374950366740541440
def w270 : Nat := 18374967735601659852
def w271 : Nat := 18379132960513182732
def w272 : Nat := 18420003542893920160
def w273 : Nat := 18422817605466914560
def w274 : Nat := 18429010879589711808
def w275 : Nat := 18437173774177533952
def w276 : Nat := 18437173778455789312
def w277 : Nat := 18446537661876225092
def w278 : Nat := 18446687775278235648
def w279 : Nat := 18446706543426325708
def w280 : Nat := 18446740762289765628
def w281 : Nat := 18446743343548399360
def w282 : Nat := 18446743854666219468
def w283 : Nat := 876186697932
def w284 : Nat := 879609302220
def w285 : Nat := 1030807879920
def w286 : Nat := 13245679143948
def w287 : Nat := 52983525027888
def w288 : Nat := 150117696964744
def w289 : Nat := 187649984473770
def w290 : Nat := 211934100111552
def w291 : Nat := 224300372118528
def w292 : Nat := 281200098869184
def w293 : Nat := 281406257299440
def w294 : Nat := 14580619401022668
def w295 : Nat := 14636475454062540
def w296 : Nat := 19140590478557252
def w297 : Nat := 19141174594109644
def w298 : Nat := 38281184384175308
def w299 : Nat := 38292184663329418
def w300 : Nat := 47851476185251840
def w301 : Nat := 49168708306644654
def w302 : Nat := 54044020177895664
def w303 : Nat := 54044226333180144
def w304 : Nat := 57421917464559854
def w305 : Nat := 66991190501621794
def w306 : Nat := 66991920646062284
def w307 : Nat := 67253750442421998
def w308 : Nat := 67779377130163452
def w309 : Nat := 71776995247915212
def w310 : Nat := 72001295623376076
def w311 : Nat := 72001518085917900
def w312 : Nat := 289360691352306692
def w313 : Nat := 868294004923223244
def w314 : Nat := 868349255382531852
def w315 : Nat := 922126094231669964
def w316 : Nat := 1083689698654292490
def w317 : Nat := 1085101488764554766
def w318 : Nat := 1085311212017667276
def w319 : Nat := 1175457438800810064
def w320 : Nat := 2314885530818453536
def w321 : Nat := 2450145844981181098
def w322 : Nat := 2459565875921944576
def w323 : Nat := 2459565878785256106
def w324 : Nat := 3363677297334693550
def w325 : Nat := 3459028397416574976
def w326 : Nat := 3472328090069250048
def w327 : Nat := 3472329120873984240
def w328 : Nat := 3472553472773127420
def w329 : Nat := 3490342969619263600
def w330 : Nat := 3679778519501517568
def w331 : Nat := 3684544975424594466
def w332 : Nat := 3684563667122271010
def w333 : Nat := 3689292726763978800
def w334 : Nat := 3689348595695235840
def w335 : Nat := 3689348599134551808
def w336 : Nat := 3727573847591551146
def w337 : Nat := 3732415143318664140
def w338 : Nat := 3746714446660042992
def w339 : Nat := 3746731351651323984
def w340 : Nat := 4340410370284600380
def w341 : Nat := 4629912348881109184
def w342 : Nat := 4919132337104766156
def w343 : Nat := 5476460711041321984
def w344 : Nat := 6076574518398440532
def w345 : Nat := 6144317044709195724
def w346 : Nat := 6148895926524396612
def w347 : Nat := 6149064807501791232
def w348 : Nat := 6149064810937765068
def w349 : Nat := 6727546665606908940
def w350 : Nat := 6845575888801652480
def w351 : Nat := 8102099357864587376
def w352 : Nat := 8319081243147980880
def w353 : Nat := 9838263503687778304
def w354 : Nat := 9838263506551089834
def w355 : Nat := 9838301035402668714
def w356 : Nat := 9838338272769133704
def w357 : Nat := 9982943851654580874
def w358 : Nat := 11574515958619894000
def w359 : Nat := 12153241756550888700
def w360 : Nat := 12249977906287782570
def w361 : Nat := 12249978636421081770
def w362 : Nat := 12259548785631472298
def w363 : Nat := 12288821496021428746
def w364 : Nat := 12297679262485455394
def w365 : Nat := 12297688095228832298
def w366 : Nat := 12297828798357482018
def w367 : Nat := 12297833797699415726
def w368 : Nat := 12316782909945938124
def w369 : Nat := 12659529142856822446
def w370 : Nat := 12731870419501494448
def w371 : Nat := 13527611216913742522
def w372 : Nat := 13853283838127554624
def w373 : Nat := 13889312360277000192
def w374 : Nat := 13889313391069151472
def w375 : Nat := 13889326430589865164
def w376 : Nat := 13889348506721771744
def w377 : Nat := 13889365961468866752
def w378 : Nat := 13898109140496023712
def w379 : Nat := 13898320521606512864
def w380 : Nat := 13902824189954408688
def w381 : Nat := 14178673876263027908
def w382 : Nat := 14719114078019439820
def w383 : Nat := 14739380585576057996
def w384 : Nat := 14757170133961801740
def w385 : Nat := 14757170374479970372
def w386 : Nat := 14757240726044295232
def w387 : Nat := 14757311369666396288
def w388 : Nat := 14757382013288497344
def w389 : Nat := 14757394383653306112
def w390 : Nat := 14757448241684217084
def w391 : Nat := 14766965554204691660
def w392 : Nat := 14770906264011328764
def w393 : Nat := 14902075604643794638
def w394 : Nat := 14916149568230969088
def w395 : Nat := 14974412466062085324
def w396 : Nat := 15046614663075745872
def w397 : Nat := 15046755400564133968
def w398 : Nat := 15914613122709327952
def w399 : Nat := 15914683491453522000
def w400 : Nat := 15987159432502824140
def w401 : Nat := 15987178196928613580
def w402 : Nat := 16186184042337591456
def w403 : Nat := 16203986784862871584
def w404 : Nat := 16204163393918124224
def w405 : Nat := 16927600444109941482
def w406 : Nat := 17072055613240647712
def w407 : Nat := 17072056162996461728
def w408 : Nat := 17197820562163560110
def w409 : Nat := 17216885492498213410
def w410 : Nat := 17216960989433360076
def w411 : Nat := 17298590948901581008
def w412 : Nat := 17307597254805221376
def w413 : Nat := 17307598285597372656
def w414 : Nat := 17339123139398922400
def w415 : Nat := 17348130476082130944
def w416 : Nat := 17361429550272098352
def w417 : Nat := 17361588497613373632
def w418 : Nat := 17361640450330521600
def w419 : Nat := 17361640450346250240
def w420 : Nat := 17361654675277937904
def w421 : Nat := 17361657973812822000
def w422 : Nat := 17506321826814554866
def w423 : Nat := 17555773118199538338
def w424 : Nat := 17577817561837401072
def w425 : Nat := 17578572591318409890
def w426 : Nat := 17578658688232845552
def w427 : Nat := 17651002172490708212
def w428 : Nat := 17723336826295808240
def w429 : Nat := 18014673391583296000
def w430 : Nat := 18062524867779689130
def w431 : Nat := 18162168529976884236
def w432 : Nat := 18216212550151634124
def w433 : Nat := 18227471721021373684
def w434 : Nat := 18228593240061835512
def w435 : Nat := 18229446478265057532
def w436 : Nat := 18229498378649874480
def w437 : Nat := 18229630835441313960
def w438 : Nat := 18229670572478745804
def w439 : Nat := 18351885559131995822
def w440 : Nat := 18373277983784500986
def w441 : Nat := 18374403900871474942
def w442 : Nat := 18374742555620291328
def w443 : Nat := 18374967589559402410
def w444 : Nat := 18374967684048682944
def w445 : Nat := 18378077429350272012
def w446 : Nat := 18378908608601456640
def w447 : Nat := 18383974196110753568
def w448 : Nat := 18384294162584445474
def w449 : Nat := 18388478414214463408
def w450 : Nat := 18389042583938728140
def w451 : Nat := 18394108034009071564
def w452 : Nat := 18398611856975790080
def w453 : Nat := 18398892597507587840
def w454 : Nat := 18408462892744638208
def w455 : Nat := 18422537230001766400
def w456 : Nat := 18427597981377886906
def w457 : Nat := 18432107374920597504
def w458 : Nat := 18432107379215499264
def w459 : Nat := 18432332555757604044
def w460 : Nat := 18432387754663935744
def w461 : Nat := 18432388338792857480
def w462 : Nat := 18436892453817352192
def w463 : Nat := 18437173777613507788
def w464 : Nat := 18438017391651782432
def w465 : Nat := 18441957903887695616
def w466 : Nat := 18441958780061024204
def w467 : Nat := 18442296759627559728
def w468 : Nat := 18442505391958978800
def w469 : Nat := 18446462749056630818
def w470 : Nat := 18446462822071074816
def w471 : Nat := 18446462895085518916
def w472 : Nat := 18446463328888422570
def w473 : Nat := 18446463474919538892
def w474 : Nat := 18446476673340607692
def w475 : Nat := 18446480538811174992
def w476 : Nat := 18446500128729735714
def w477 : Nat := 18446612718720419976
def w478 : Nat := 18446639212082995360
def w479 : Nat := 18446674533894045888
def w480 : Nat := 18446725308997431022
def w481 : Nat := 18446738554676574970
def w482 : Nat := 18446742974197923840
def w483 : Nat := 18446743193241255936
def w484 : Nat := 18446743853807226060
def w485 : Nat := 18446743854649507584
def w486 : Nat := 18446743854662877132
def w487 : Nat := 18446744069414649804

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
def s0_d_1 : List (List Nat) := [[w2,w370],[w405,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w2,w38,w1],[w42,w2,w1],[w2,w24,w1],[w23,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 3182967604875373612
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32]
def s1_QM : List Nat := [1,2,16,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w0,w136],[w123,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w0,w38,w1],[w15,w0,w1],[w10,w0,w1],[w18,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 3327647950551526958
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,32]
def s2_QM : List Nat := [1,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 4485090715960753726
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,16,32]
def s3_QM : List Nat := [1,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w0,w422],[w393,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w0,w38,w1],[w15,w0,w1],[w0,w1,w62],[w79,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [12816]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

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
def s4_d_1 : List (List Nat) := [[w2,w381],[w71,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w10,w2,w0],[w79,w2,w0],[w2,w24,w0],[w30,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [12816]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 10272304543006887566
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,128]
def s5_QM : List Nat := [1,16,32,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_3 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 12442509728149187756
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,128]
def s6_QM : List Nat := [1,2,16,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 12948046500200494
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,32]
def s7_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 4095 4 12 4096 68736258049 281474976710655 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 166072770328658510
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List SliceD := [(71777214294589695,3,[1,0,2],false),(1085102592571150095,3,[0,1,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,64,512]
def s8_QM : List Nat := [1,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_3 : List (List Nat) := [[w79,w2,w0,w3],[w8,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 2 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (decHints s8_P 4 [12321]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 182961526633267850
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,128,512]
def s9_QM : List Nat := [1,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 4095 4 12 4096 68736258049 281474976710655 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 184087443720241806
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s10_B s6_B s6_L (by decide +kernel)
def s10_Z : List SliceD := [(71777214294589695,4,[0,1,2],false),(1085102592571150095,3,[0,1,3],false),(12297829382473034410,3,[3,2,1],true)]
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
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,7,9],[0,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,128,512]
def s10_QM : List Nat := [1,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 3 3 2047 5 11 2048 17600780175361 36028797018963967 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,2,4,1,3,6,7,5,8,10,9]]
def s10_d_2 : List (List Nat) := [[w8,w2,w110],[w8,w71,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 2 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w2,w0,w110,w3],[w8,w29,w2,w1],[w2,w0,w1,w95],[w8,w15,w2,w1],[w8,w2,w1,w21],[w89,w2,w0,w1],[w71,w0,w1,w3],[w8,w30,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 2) (nx := s10_x_2) (decHints s10_P 4 [8772]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 8 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w29,w2,w0,w1,w3],[w15,w2,w0,w1,w3],[w79,w2,w0,w1,w3],[w2,w0,w1,w21,w3],[w30,w2,w0,w1,w3],[w8,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 8) (nx := s10_x_3) (decHints s10_P 19 [2308553856764637748,2405]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 6 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 6) (nx := s10_x_4) (decHints s10_P 21 [3914490162407739924,48267744]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 201539158568338124
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,6,7,9],[0,1,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,64,128,512]
def s11_QM : List Nat := [1,2,16,32,256,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [190]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 202102117111825102
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
def s12_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,64,128,512]
def s12_QM : List Nat := [1,16,32,256,1024,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 274160810678158286
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
def s13_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,64,128,256,512]
def s13_QM : List Nat := [1,16,32,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [110]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 543254994464933770
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (1085102592571150095,4,[3,0,1],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s14_B s6_B s6_L (by decide +kernel)
def s14_Z : List SliceD := [(1085102592571150095,4,[3,0,1],false),(14757395258967641292,4,[0,2,3],false),(12297829382473034410,3,[3,2,1],true)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,1,2)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,7,8,9,10],[0,2,4,5,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,128,256,512,1024]
def s14_QM : List Nat := [1,4,16,32,64,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[1,0,2,5,3,4,6]]
def s14_d_3 : List (List Nat) := [[w29,w2,w110,w3],[w17,w29,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 2 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w29,w2,w1,w3],[w181,w2,w0,w1,w3],[w17,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 2) (nx := s14_x_3) (decHints s14_P 9 [13728105728]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 3 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 3) (nx := s14_x_4) (decHints s14_P 14 [1576301801849872464,30]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 623758066183571624
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,32,128,2048]
def s15_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 4095 4 12 4096 68736258049 281474976710655 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 786453085251308266
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,32,64,128,512,2048]
def s16_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 1079191527864536826
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s17_B s1_B s1_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,16,32,64,128,512,1024,2048]
def s17_QM : List Nat := [1,4,256,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [110]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 1080317444951510782
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s18_B s2_B s2_L (by decide +kernel)
def s18_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s18_QM : List Nat := [1,256,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 3237011625050123500
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s19_B s4_B s4_L (by decide +kernel)
def s19_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,8,32,64,128,1024,2048,8192]
def s19_QM : List Nat := [1,2,16,256,512,4096,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [110]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 3381691970726276846
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s20_B s2_B s2_L (by decide +kernel)
def s20_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s20_QM : List Nat := [1,16,256,4096,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 4539134736135503614
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s21_B s4_B s4_L (by decide +kernel)
def s21_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def s21_QM : List Nat := [1,256,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 15 12 4 16 18764998447377 281474976710655 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [110]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 9851774511022115000
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s22_B s6_B s6_L (by decide +kernel)
def s22_Z : List SliceD := [(71777214294589695,3,[0,2,1],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,16,32,128,2048,32768]
def s22_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 9867537350239750384
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s23_B s6_B s6_L (by decide +kernel)
def s23_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [16,32,64,128,2048,32768]
def s23_QM : List Nat := [1,2,4,8,256,512,1024,4096,8192,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 9871478060044159230
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s24_B s5_B s5_L (by decide +kernel)
def s24_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,2,3,4,5,6,7,11,15],[0,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,16,32,64,128,2048,32768]
def s24_QM : List Nat := [1,256,512,1024,4096,8192,16384]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [78]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 10303830221442158334
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s25_B s2_B s2_L (by decide +kernel)
def s25_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false),(3689348814741910323,3,[0,2,3],false),(6148914691236517205,3,[1,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,15],[0,8,12,13,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,32768]
def s25_QM : List Nat := [1,256,4096,8192,16384]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 3 3 31 11 5 32 1162219258676257 36028797018963967 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,1,2,3,4,6,7,5,8,10,9]]
def s25_d_2 : List (List Nat) := [[w2,w123,w86],[w120,w0,w86]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_2 : LevelN true s25_T 2 s25_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 1) rfl rfl (by decide +kernel)
def s25_x_2 := toC16 s25_d_2
theorem s25_n_2 : 2 = s25_d_2.length := rfl
def s25_d_3 : List (List Nat) := [[w2,w0,w86,w62],[w2,w0,w1,w429],[w2,w123,w1,w3],[w18,w2,w0,w86],[w2,w0,w86,w21],[w2,w0,w1,w111],[w120,w0,w1,w3],[w23,w2,w0,w86]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 2) (nx := s25_x_2) (decHints s25_P 4 [17459]) s25_cfg s25_l_2 s25_n_2 rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 8 = s25_d_3.length := rfl
def s25_d_4 : List (List Nat) := [[w2,w0,w38,w1,w3],[w2,w0,w1,w62,w3],[w18,w2,w0,w1,w3],[w2,w0,w1,w21,w3],[w23,w2,w0,w1,w3],[w2,w0,w86,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 8) (nx := s25_x_3) (decHints s25_P 19 [7293907287047341105,9]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 6 = s25_d_4.length := rfl
def s25_d_5 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 6) (nx := s25_x_4) (decHints s25_P 24 [7012388304322695729,8061452545]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 12172852585818925294
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s26_B s5_B s5_L (by decide +kernel)
def s26_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,5,6,7,11,13,15],[0,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,8,32,64,128,2048,8192,32768]
def s26_QM : List Nat := [1,16,256,512,1024,4096,16384]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 1 [78]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 12304021926451391168
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s27_B s6_B s6_L (by decide +kernel)
def s27_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [64,128,512,2048,8192,32768]
def s27_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 1 [0]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 12460524401540771052
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List SliceD := []
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := fun _ h => by cases h
def s28_C : List (Nat × List (Nat × Nat × Nat)) := []
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def s28_QM : List Nat := [1,2,16,256,512,4096,16384]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := []
def s28_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 13158053221154606
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (281470681808895,6,[0,3,1,2],false) := mkSlice (w := 0) s29_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (17361641481138401520,6,[0,3,1,4],false) := mkSlice (w := 4) s29_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (6148914691236517205,5,[1,3,2,4],false) := mkSlice (w := 0) s29_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (12297829382473034410,4,[4,2,1,3],true) := mkSlice (w := 1) s29_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (14757395258967641292,4,[4,2,3,0],true) := mkSlice (w := 2) s29_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s29_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (264913582878960,4,[3,0,1],false) := mkSlice (w := 4) s29_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_7 : SliceProp true s29_R s29_T (1095216660735,3,[0,1,2],false) := mkSlice (w := 0) s29_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_8 : SliceProp true s29_R s29_T (93823560602965,3,[3,1,2],false) := mkSlice (w := 0) s29_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_9 : SliceProp true s29_R s29_T (71776119077928960,3,[0,1,2],false) := mkSlice (w := 16) s29_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_10 : SliceProp true s29_R s29_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s29_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_11 : SliceProp true s29_R s29_T (361700864190383365,3,[1,3,4],false) := mkSlice (w := 0) s29_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_12 : SliceProp true s29_R s29_T (9838263505978427528,3,[4,2,3],true) := mkSlice (w := 3) s29_B s6_B s6_L (by decide +kernel)
def s29_Z : List SliceD := [(281470681808895,6,[0,3,1,2],false),(17361641481138401520,6,[0,3,1,4],false),(6148914691236517205,5,[1,3,2,4],false),(12297829382473034410,4,[4,2,1,3],true),(14757395258967641292,4,[4,2,3,0],true),(18446462603027742720,4,[0,1,2,3],false),(264913582878960,4,[3,0,1],false),(1095216660735,3,[0,1,2],false),(93823560602965,3,[3,1,2],false),(71776119077928960,3,[0,1,2],false),(217020518514230019,3,[0,3,4],false),(361700864190383365,3,[1,3,4],false),(9838263505978427528,3,[4,2,3],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_12
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,0,1)]),(0,[(0,2,3)]),(1,[(1,1,2)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(2,[(2,1,3)]),(1,[(2,1,3)]),(0,[(0,2,3),(1,0,2)]),(0,[(3,0,2),(0,2,3)]),(1,[(2,1,2)]),(0,[(0,2,3),(1,1,2)]),(0,[(3,1,2),(0,2,3)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,2,3,5,8,9,10,11,12,13,15,17,18,19,21],[0,4,6,7,14,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,4,8,32,256,512,1024,2048,4096,8192,32768,131072,262144,524288,2097152]
def s29_QM : List Nat := [1,16,64,128,16384,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 27 27 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[12,10,3,2,0,1,7,11,21,16,5,20,27,28,4,30],[31,34,29,35,40,32,33,38,39,41,36,37,42,43,44,46],[47,6,9,18,19,25,26,45,48,8,13,14,15,17,22,23],[24,49,50,51,52]]
def s29_d_3 : List (List Nat) := [[w26,w88,w2,w24],[w2,w24,w19,w160],[w119,w24,w19,w3],[w26,w119,w24,w3],[w26,w24,w260,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 5 = s29_d_3.length := rfl
def s29_d_4 : List (List Nat) := [[w88,w2,w24,w3,w4],[w26,w2,w24,w38,w3],[w2,w0,w136,w19,w3],[w26,w2,w0,w136,w3],[w26,w88,w2,w0,w1],[w2,w24,w3,w160,w4],[w2,w0,w1,w19,w160],[w26,w42,w2,w24,w3],[w26,w2,w24,w0,w274],[w292,w2,w24,w0,w3],[w26,w229,w2,w24,w0],[w26,w2,w24,w3,w7],[w119,w24,w3,w4],[w26,w8,w2,w24,w3],[w26,w2,w24,w183,w3],[w26,w2,w24,w83,w3],[w2,w0,w186,w19,w3],[w26,w2,w0,w186,w3],[w119,w0,w1,w19,w3],[w26,w119,w0,w1,w3],[w26,w2,w377,w0,w3],[w26,w0,w260,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 5) (nx := s29_x_3) (decHints s29_P 14 [14175004797067911600,6273734390970]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 22 = s29_d_4.length := rfl
def s29_d_5 : List (List Nat) := [[w2,w24,w38,w3,w4],[w8,w2,w38,w1,w3,w4],[w2,w0,w136,w3,w4],[w88,w2,w0,w1,w3,w4],[w26,w2,w0,w38,w1,w3],[w2,w0,w1,w3,w160,w4],[w42,w2,w24,w3,w4],[w26,w42,w2,w0,w1,w3],[w26,w2,w0,w1,w3,w44],[w203,w2,w0,w1,w3],[w2,w24,w0,w3,w274,w4],[w229,w2,w24,w0,w3,w4],[w2,w24,w3,w7,w4],[w8,w2,w24,w3,w4],[w26,w2,w24,w0,w3],[w2,w0,w186,w3,w4],[w26,w2,w0,w1,w3,w7],[w40,w2,w0,w1,w3],[w119,w0,w1,w3,w4],[w2,w0,w1,w3,w51],[w26,w8,w2,w0,w1,w3],[w237,w0,w1,w3,w4],[w2,w380,w0,w3,w4],[w26,w2,w235,w0,w1,w3],[w26,w2,w0,w183,w1,w3],[w26,w2,w83,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 22) (nx := s29_x_4) (decHints s29_P 139 [12957331148912397825,1966389374296654130,11870269651945204571,13165384010016948480,1133089682364845766,13456773678201835783,2166232387362492428,9829998548281433020,14106050153308425355,61661575307840697,11172107465943764172,6695557493680922848,29408712]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 26 = s29_d_5.length := rfl
def s29_d_6 : List (List Nat) := [[w2,w0,w38,w1,w3,w4],[w42,w2,w0,w1,w3,w4],[w2,w0,w1,w3,w44,w4],[w151,w2,w0,w1,w3,w4],[w2,w24,w0,w3,w4],[w2,w11,w0,w1,w3,w4],[w2,w0,w1,w3,w7,w4],[w8,w2,w0,w1,w3,w4],[w103,w2,w0,w1,w3,w4],[w26,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 26) (nx := s29_x_5) (decHints s29_P 321 [4255393824406446307,5933412393708401079,2720108901131036197,4801508639969190115,941377371992372003,14112372992189291,2932357057559638561,2387948156055331396,220152070020474661,557064384634844768,8986665260459427591,10380815399493048697,528452854251907870,3460560111034178112,14042330157007307314,3209942078864867447,1354494078990943296,1498028519720423731,6917777083713369153,3675742276787224956,4638725676797874656,15460119432732238560,12733277795254692969,13285821994725982390,29421169195490958]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_x_6 := toC16 s29_d_6
theorem s29_n_6 : 10 = s29_d_6.length := rfl
def s29_d_7 : List (List Nat) := [[w2,w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := levelStep_fast (nl := 10) (nx := s29_x_6) (decHints s29_P 32 [5419997847022678451,7762986529478492995,22432117553226891]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 8 := lowSearch s29_B s29_l_7 (by decide +kernel)

def s30_T : Nat := 13228404785479466
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s30_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (6148914691236517205,5,[1,3,2,4],false) := mkSlice (w := 0) s30_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (14757395258967641292,5,[0,3,2,4],false) := mkSlice (w := 2) s30_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (71777214294589695,4,[0,4,1,2],false) := mkSlice (w := 0) s30_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s30_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s30_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s30_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (4919131752989213764,4,[3,2,4],false) := mkSlice (w := 2) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (71776119077928960,3,[0,1,2],false) := mkSlice (w := 16) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_9 : SliceProp true s30_R s30_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s30_B s2_B s2_L (by decide +kernel)
def s30_Z : List SliceD := [(1085102592571150095,5,[0,1,3,4],false),(6148914691236517205,5,[1,3,2,4],false),(14757395258967641292,5,[0,3,2,4],false),(71777214294589695,4,[0,4,1,2],false),(18446462603027742720,4,[0,1,2,3],false),(361700864190383365,4,[1,3,4],false),(868082074056920076,4,[0,3,4],false),(4919131752989213764,4,[3,2,4],false),(71776119077928960,3,[0,1,2],false),(217020518514230019,3,[0,3,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_9
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,5,8,9,10,11,12,13,14,15,17,18,19,21],[0,2,4,6,7,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,8,32,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152]
def s30_QM : List Nat := [1,4,16,64,128,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 10 10 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[1,0,3,2,6,4,5,7,8,9,10,11,12]]
def s30_d_5 : List (List Nat) := [[w0,w1,w3,w44,w4],[w8,w2,w1,w3,w4],[w2,w0,w3,w127,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 16 [4926413771183874678,17]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 3 = s30_d_5.length := rfl
def s30_d_6 : List (List Nat) := [[w2,w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 3) (nx := s30_x_5) (decHints s30_P 23 [12818109984346777568,586915875682070064]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 7 := lowSearch s30_B s30_l_6 (by decide +kernel)

def s31_T : Nat := 166249087326134954
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,11,15),(3,3,11),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s31_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (71777214294589695,5,[1,0,4,2],false) := mkSlice (w := 0) s31_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (17361641481138401520,5,[1,0,3,4],false) := mkSlice (w := 4) s31_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s31_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SliceProp true s31_R s31_T (1085102592571150095,4,[0,4,1,3],false) := mkSlice (w := 0) s31_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_5 : SliceProp true s31_R s31_T (57421771435671756,4,[4,0,2],false) := mkSlice (w := 2) s31_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_6 : SliceProp true s31_R s31_T (67555025218437360,4,[1,0,4],false) := mkSlice (w := 4) s31_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_7 : SliceProp true s31_R s31_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s31_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_8 : SliceProp true s31_R s31_T (1085086035472220160,3,[0,1,3],false) := mkSlice (w := 16) s31_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_9 : SliceProp true s31_R s31_T (9838263505978427528,3,[4,3,2],true) := mkSlice (w := 3) s31_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_10 : SliceProp true s31_R s31_T (12249977906276641280,3,[4,1,2],true) := mkSlice (w := 9) s31_B s6_B s6_L (by decide +kernel)
def s31_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false),(71777214294589695,5,[1,0,4,2],false),(17361641481138401520,5,[1,0,3,4],false),(18446462603027742720,5,[0,1,2,3],false),(1085102592571150095,4,[0,4,1,3],false),(57421771435671756,4,[4,0,2],false),(67555025218437360,4,[1,0,4],false),(13889313184910721216,4,[0,3,4],false),(1085086035472220160,3,[0,1,3],false),(9838263505978427528,3,[4,3,2],true),(12249977906276641280,3,[4,1,2],true)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_10
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(0,[(0,0,1)]),(3,[(2,0,2)]),(0,[(0,0,3)]),(6,[(2,0,1)]),(7,[(1,0,1)]),(0,[(0,0,1),(1,2,4)]),(0,[(0,0,1),(2,2,4)])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,5,7,9,13,15,17,18,19,22,25],[0,2,4,6,8,10,11,12,14,16,20,21,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,8,32,128,512,8192,32768,131072,262144,524288,4194304,33554432]
def s31_QM : List Nat := [1,4,16,64,256,1024,2048,4096,16384,65536,1048576,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 18 18 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[6,10,4,2,0,7,8,11,1,3,5,13,21,9,18,19],[20,23,24,16,17,22,25,26,27,30,12,14,15,28,29,31]]
def s31_d_4 : List (List Nat) := [[w206,w104,w2,w1,w4],[w343,w104,w10,w2,w4],[w206,w104,w10,w2,w4],[w212,w81,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [39819]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
def s31_x_4 := toC16 s31_d_4
theorem s31_n_4 : 4 = s31_d_4.length := rfl
def s31_d_5 : List (List Nat) := [[w104,w2,w1,w3,w4],[w2,w0,w1,w272,w4],[w104,w10,w2,w3,w4],[w10,w2,w0,w272,w4],[w350,w10,w2,w0,w4],[w10,w93,w2,w0,w3,w4],[w79,w93,w2,w0,w3,w4],[w2,w0,w414,w3,w4],[w2,w0,w1,w3,w455,w4],[w2,w47,w1,w3,w4],[w2,w0,w1,w3,w452,w4],[w358,w2,w0,w3,w4],[w81,w2,w0,w156,w1,w3],[w212,w2,w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 4) (nx := s31_x_4) (decHints s31_P 68 [1232861851071220773,2307547411783135824,16293471153661980674,11646837506038693984,2306318078533836801,27]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_x_5 := toC16 s31_d_5
theorem s31_n_5 : 14 = s31_d_5.length := rfl
def s31_d_6 : List (List Nat) := [[w10,w2,w0,w1,w3,w4],[w10,w2,w0,w3,w4],[w79,w2,w0,w3,w4],[w18,w2,w0,w1,w3,w4],[w2,w0,w1,w3,w44,w4],[w17,w2,w0,w1,w3,w4],[w93,w2,w0,w1,w3,w4],[w81,w2,w0,w1,w3,w4],[w2,w0,w156,w1,w3,w4],[w129,w2,w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 14) (nx := s31_x_5) (decHints s31_P 273 [181027670872826419,3612699863609254475,5917222151583322147,2750204181215557415,8076755888121533814,16389497370802849653,2162285375301623387,3626033437300876549,1513459227784388647,1216043685773316320,6223996072952763,1157481238283478033,7354396746023250966,1225278303280776203,3321701640945367915,1226036901309393684,13918914588963641616,16501226779641774612,726256089928622112,16145420126023188766,18]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_x_6 := toC16 s31_d_6
theorem s31_n_6 : 10 = s31_d_6.length := rfl
def s31_d_7 : List (List Nat) := [[w2,w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_7 : LevelN true s31_T 7 s31_d_7 := levelStep_fast (nl := 10) (nx := s31_x_6) (decHints s31_P 29 [13454533965285899054,13259595542425074566,58931558716]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 8 := lowSearch s31_B s31_l_7 (by decide +kernel)

def s32_T : Nat := 184311744092360334
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,6,14),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s32_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s32_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (6148914691236517205,4,[1,3,2,4],false) := mkSlice (w := 0) s32_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (12297829382473034410,4,[4,3,2,1],true) := mkSlice (w := 1) s32_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (14757395258967641292,4,[4,3,2,0],true) := mkSlice (w := 2) s32_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (17361641481138401520,4,[1,0,3,4],false) := mkSlice (w := 4) s32_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s32_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_7 : SliceProp true s32_R s32_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s32_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_8 : SliceProp true s32_R s32_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s32_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_9 : SliceProp true s32_R s32_T (1080880403494997760,3,[0,1,4],false) := mkSlice (w := 8) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_10 : SliceProp true s32_R s32_T (1085086035472220160,3,[0,1,3],false) := mkSlice (w := 16) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_11 : SliceProp true s32_R s32_T (4919131752989213764,3,[4,2,3],true) := mkSlice (w := 2) s32_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_12 : SliceProp true s32_R s32_T (12249977906276641280,3,[4,2,1],true) := mkSlice (w := 9) s32_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_13 : SliceProp true s32_R s32_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s32_B s2_B s2_L (by decide +kernel)
def s32_Z : List SliceD := [(18446462603027742720,6,[0,1,2,3],false),(1085102592571150095,4,[0,1,3,4],false),(6148914691236517205,4,[1,3,2,4],false),(12297829382473034410,4,[4,3,2,1],true),(14757395258967641292,4,[4,3,2,0],true),(17361641481138401520,4,[1,0,3,4],false),(18374966859414961920,4,[0,1,2,4],false),(1095216660735,4,[0,1,2],false),(71776119077928960,4,[0,1,2],false),(1080880403494997760,3,[0,1,4],false),(1085086035472220160,3,[0,1,3],false),(4919131752989213764,3,[4,2,3],true),(12249977906276641280,3,[4,2,1],true),(13889313184910721216,3,[0,3,4],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_13
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(2,1,3)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,2,3,7,9,10,11,14,15,17,18,19,23,25],[0,4,5,6,8,12,13,16,20,21,22,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,4,8,128,512,1024,2048,16384,32768,131072,262144,524288,8388608,33554432]
def s32_QM : List Nat := [1,16,32,64,256,4096,8192,65536,1048576,2097152,4194304,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 20 20 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[11,7,12,13,0,3,9,2,1,19,23,22,8,20,21,25],[29,24,27,28,30,32,35,36,26,33,34,5,6,31,38,41],[10,37,39,40,45,47,49,4,14,15,16,17,18,42,43,44],[46,48,50]]
def s32_d_3 : List (List Nat) := [[w32,w2,w110,w3],[w32,w15,w1,w44],[w32,w2,w55,w1],[w32,w35,w2,w21],[w32,w71,w1,w3],[w32,w2,w76,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
theorem s32_n_3 : 6 = s32_d_3.length := rfl
def s32_d_4 : List (List Nat) := [[w2,w0,w110,w19,w3],[w26,w2,w0,w110,w3],[w32,w29,w2,w1,w3],[w15,w0,w1,w19,w44],[w2,w0,w1,w3,w448],[w32,w15,w2,w1,w3],[w70,w2,w11,w1,w4],[w2,w55,w0,w1,w19],[w32,w2,w0,w1,w44],[w35,w2,w0,w21,w19],[w32,w2,w1,w21,w3],[w210,w2,w0,w1,w3],[w71,w0,w1,w19,w3],[w26,w71,w0,w1,w3],[w32,w30,w2,w1,w3],[w2,w76,w0,w1,w19],[w32,w35,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 6) (nx := s32_x_3) (decHints s32_P 23 [12733401296178719531,13021615625156075699,164]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 17 = s32_d_4.length := rfl
def s32_d_5 : List (List Nat) := [[w2,w0,w110,w3,w4],[w351,w2,w0,w3,w4],[w29,w2,w0,w1,w19,w3],[w2,w0,w136,w3,w4],[w214,w2,w0,w3,w4],[w88,w2,w0,w1,w4],[w2,w0,w1,w95,w4],[w15,w0,w1,w3,w44,w4],[w15,w2,w0,w1,w19,w3],[w79,w18,w0,w3,w4],[w79,w2,w0,w1,w19,w3],[w70,w2,w0,w1,w3,w4],[w18,w2,w11,w0,w1,w4],[w18,w2,w6,w0,w1,w3],[w2,w55,w0,w1,w3,w4],[w2,w0,w1,w19,w44],[w35,w2,w0,w21,w3,w4],[w89,w2,w0,w1,w4],[w2,w0,w1,w21,w19,w3],[w52,w0,w1,w3,w4],[w71,w0,w1,w3,w4],[w30,w2,w0,w1,w19,w3],[w120,w0,w1,w3,w4],[w357,w0,w1,w3,w4],[w2,w0,w1,w159,w4],[w8,w2,w0,w1,w19],[w8,w2,w0,w1,w75],[w8,w2,w6,w0,w1],[w2,w76,w0,w1,w3,w4],[w35,w2,w0,w1,w19],[w32,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 17) (nx := s32_x_4) (decHints s32_P 195 [7112983575581077984,16150154769671916306,7755517683027673634,2162328017589477665,12708273042424467682,3037592466031251469,6562327821221039638,149394336843309568,16981699814459846658,3882140391300999858,1235711508451557606,1157874878144123433,13478758779949420576,10511906302138126865,10439902054774517937,51985]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_x_5 := toC16 s32_d_5
theorem s32_n_5 : 31 = s32_d_5.length := rfl
def s32_d_6 : List (List Nat) := [[w29,w2,w0,w1,w3,w4],[w2,w0,w38,w1,w3,w4],[w15,w2,w0,w1,w3,w4],[w42,w2,w0,w1,w3,w4],[w10,w2,w0,w1,w3,w4],[w2,w0,w1,w62,w3,w4],[w79,w2,w0,w1,w3,w4],[w18,w2,w0,w1,w3,w4],[w2,w0,w1,w3,w44,w4],[w17,w2,w0,w1,w3,w4],[w2,w24,w0,w1,w3,w4],[w2,w0,w1,w21,w3,w4],[w30,w2,w0,w1,w3,w4],[w23,w2,w0,w1,w3,w4],[w2,w11,w0,w1,w4],[w2,w0,w1,w3,w7,w4],[w8,w2,w0,w1,w3,w4],[w8,w2,w0,w1,w4],[w2,w6,w0,w1,w3],[w2,w0,w1,w3,w127,w4],[w35,w2,w0,w1,w3,w4],[w2,w0,w1,w19,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 31) (nx := s32_x_5) (decHints s32_P 637 [1421016709211836647,520021476464727836,8094408920813800222,1225096797939576327,2397040974704090112,61673808373493250,8877404179124191249,73473894111556320,16150521813485748485,16177176221913718868,9540496841400869,4688899223345890563,1170953634165301780,18202180037457425120,4904791697902272741,16945550086459687761,2441233599764439644,1225037751172223227,577390944531505595,1288064682363719681,1153818727653904864,7358371836792672546,76784601588053216,15258270304607169568,1153828327719195392,14043068269251006770,1009880402708267476,19140371435823107,1226782511929155601,1013328242837160208,1160538994229091865,10381641788821790750,1226474451906924561,144644332895372082,13898428483934093793,3684191894433762841,145010215524834070,1193929629282349314,1219071620254073187,1157709892745956880,3545212723042062508,4472951922150671107,3537243264390272019,1304015439517717009,10025207503301718299,14271374728574382690,16256919434740982979,1973190]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_x_6 := toC16 s32_d_6
theorem s32_n_6 : 22 = s32_d_6.length := rfl
def s32_d_7 : List (List Nat) := [[w2,w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := levelStep_fast (nl := 22) (nx := s32_x_6) (decHints s32_P 45 [1710722130369002283,13453036800097475467,16446039098222443294,1495498821084889360,321]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 8 := lowSearch s32_B s32_l_7 (by decide +kernel)

def s33_T : Nat := 256650813123841678
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,6,14),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (6148914691236517205,6,[1,3,2,4],false) := mkSlice (w := 0) s33_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (281470681808895,5,[1,0,3,2],false) := mkSlice (w := 0) s33_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (71777214294589695,5,[1,0,4,2],false) := mkSlice (w := 0) s33_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (14757395258967641292,4,[4,3,2,0],true) := mkSlice (w := 2) s33_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s33_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_5 : SliceProp true s33_R s33_T (361700864190383365,4,[4,1,3],false) := mkSlice (w := 0) s33_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_6 : SliceProp true s33_R s33_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s33_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_7 : SliceProp true s33_R s33_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s33_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_8 : SliceProp true s33_R s33_T (4919131752989213764,3,[4,2,3],true) := mkSlice (w := 2) s33_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_9 : SliceProp true s33_R s33_T (12249977906276641280,3,[4,2,1],true) := mkSlice (w := 9) s33_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_10 : SliceProp true s33_R s33_T (12297641735351828480,3,[3,2,1],true) := mkSlice (w := 17) s33_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_11 : SliceProp true s33_R s33_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s33_B s2_B s2_L (by decide +kernel)
def s33_Z : List SliceD := [(6148914691236517205,6,[1,3,2,4],false),(281470681808895,5,[1,0,3,2],false),(71777214294589695,5,[1,0,4,2],false),(14757395258967641292,4,[4,3,2,0],true),(1095216660735,4,[0,1,2],false),(361700864190383365,4,[4,1,3],false),(1080880403494997760,4,[0,1,4],false),(6124988953138320640,4,[1,2,4],false),(4919131752989213764,3,[4,2,3],true),(12249977906276641280,3,[4,2,1],true),(12297641735351828480,3,[3,2,1],true),(13889313184910721216,3,[0,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_11
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(0,[(0,0,1)]),(0,[(0,0,3)]),(0,[(2,0,3)]),(6,[(1,0,1)]),(5,[(0,1,2)]),(5,[(2,1,2)]),(6,[(1,0,2)]),(7,[(1,0,1)]),(0,[(0,0,1),(1,2,4)]),(0,[(2,0,3),(0,0,1)]),(5,[(0,0,2)])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,2,3,7,9,10,11,14,15,16,17,18,19,23,24,25],[0,4,5,6,8,12,13,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,4,8,128,512,1024,2048,16384,32768,65536,131072,262144,524288,8388608,16777216,33554432]
def s33_QM : List Nat := [1,16,32,64,256,4096,8192,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 23 23 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[4,5,7,11,10,6,0,8,2,9,12,1,16,3,14,23],[13,24,18,42,15,30,36,61,25,26,27,35,38,47,50,171],[28,31,39,40,41,43,48,49,51,52,53,64,138,157,188,189],[21,29,32,33,34,37,44,45,46,54,56,57,63,68,69,104],[173,190,55,58,59,65,67,75,76,89,93,95,97,100,106,108],[109,115,132,156,158,159,183,192,202,17,19,20,60,62,66,72],[73,74,77,78,79,80,81,92,94,96,99,101,102,105,118,121],[122,128,134,135,137,139,140,141,142,148,149,150,152,161,163,164],[178,179,180,182,185,186,191,193,194,198,199,203,205,206,209,213],[215,217,219,221,222,231,239,70,71,82,83,84,85,86,88,90],[91,98,103,107,110,111,112,113,114,116,117,120,123,124,125,126],[127,129,130,131,133,136,144,145,147,151,153,155,160,162,169,170],[172,181,184,187,197,200,207,211,212,216,218,220,225,229,234,237],[238,240,245,246,87,119,143,146,154,165,166,167,168,174,175,176],[177,195,196,201,204,208,210,214,223,224,226,227,228,230,232,233],[235,236,241,242,243,244,247,248,249,253,22,250,251,252,254,255],[256,257,258,259,260,261,262,263,264,265,266]]
def s33_d_3 : List (List Nat) := [[w32,w55,w1,w33],[w32,w91,w1,w44]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
def s33_x_3 := toC16 s33_d_3
theorem s33_n_3 : 2 = s33_d_3.length := rfl
def s33_d_4 : List (List Nat) := [[w55,w38,w141,w3,w4],[w11,w123,w31,w1,w4],[w70,w52,w11,w1,w4],[w70,w11,w1,w4,w33],[w70,w11,w31,w1,w4],[w70,w2,w11,w63,w4],[w339,w2,w0,w1,w4],[w0,w255,w31,w1,w4],[w55,w0,w1,w19,w33],[w91,w0,w1,w19,w44],[w32,w0,w1,w44,w33],[w0,w31,w141,w3,w4],[w32,w2,w55,w1,w4],[w32,w91,w2,w1,w3],[w0,w1,w140,w267,w4],[w9,w2,w1,w140,w4],[w0,w137,w21,w3,w4],[w0,w21,w439,w3,w4],[w32,w35,w2,w21,w4],[w11,w0,w137,w1,w4],[w60,w52,w11,w0,w4],[w301,w0,w1,w3,w4],[w324,w11,w0,w1,w4],[w0,w1,w423,w3,w4],[w11,w0,w1,w267,w4],[w11,w0,w31,w1,w128],[w0,w31,w1,w140,w4],[w176,w2,w0,w1,w51],[w338,w2,w0,w1,w98],[w11,w0,w31,w141,w4],[w329,w11,w0,w31,w4],[w11,w0,w31,w1,w471],[w11,w383,w31,w1,w4],[w11,w0,w31,w1,w475],[w177,w2,w0,w1,w164],[w60,w11,w0,w137,w4],[w60,w177,w2,w0,w164],[w231,w2,w11,w1,w4],[w32,w2,w0,w1,w51],[w8,w2,w0,w420,w51],[w9,w8,w0,w1,w161],[w8,w32,w0,w1,w161],[w0,w1,w192,w456,w4],[w299,w0,w1,w192,w4],[w2,w0,w1,w19,w271],[w32,w2,w76,w1,w4],[w32,w2,w0,w1,w98],[w209,w2,w0,w1,w474],[w239,w0,w408,w1,w4],[w0,w434,w3,w87,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 2) (nx := s33_x_3) (decHints s33_P 21 [7731315732410512155,2241388476847057739,299022]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_x_4 := toC16 s33_d_4
theorem s33_n_4 : 50 = s33_d_4.length := by decide +kernel
def s33_d_5_0 : List (List Nat) := [[w52,w0,w1,w3,w4],[w11,w0,w38,w1,w44,w4],[w55,w0,w38,w1,w3,w4],[w55,w38,w1,w3,w4],[w11,w0,w31,w38,w1,w4],[w60,w2,w11,w0,w38,w4],[w167,w2,w11,w0,w1,w4],[w167,w8,w2,w0,w1,w4],[w88,w2,w6,w0,w1,w4],[w317,w2,w0,w3,w4],[w307,w2,w0,w1,w3,w4],[w2,w0,w1,w19,w3,w277],[w198,w2,w11,w0,w1,w4],[w42,w11,w0,w1,w4,w33],[w42,w6,w0,w1,w3,w33],[w42,w2,w0,w63,w3,w4],[w42,w11,w0,w31,w1,w4],[w42,w2,w11,w0,w63,w4],[w60,w42,w2,w11,w0,w4],[w11,w0,w31,w1,w62,w4],[w2,w11,w123,w1,w4],[w70,w52,w0,w1,w3,w4],[w70,w0,w1,w3,w4,w33],[w70,w2,w11,w0,w1,w4],[w70,w2,w11,w1,w4],[w2,w11,w0,w1,w4,w196],[w2,w6,w0,w1,w3,w196],[w2,w386,w0,w1,w3,w4],[w18,w0,w21,w3,w4,w33],[w18,w11,w0,w1,w4,w33],[w18,w6,w0,w1,w3,w33],[w130,w18,w0,w3,w4],[w2,w11,w0,w255,w1,w4],[w18,w11,w0,w31,w1,w4],[w18,w2,w11,w0,w63,w4],[w2,w0,w399,w1,w3,w4],[w18,w2,w0,w190,w3,w4],[w352,w2,w0,w1,w3,w4],[w18,w2,w241,w0,w1,w4],[w55,w0,w1,w3,w4,w33],[w91,w0,w1,w3,w44,w4],[w0,w1,w19,w44,w33],[w55,w0,w31,w1,w3,w4],[w2,w55,w0,w141,w3,w4],[w2,w0,w141,w3,w4],[w2,w55,w0,w1,w19,w4],[w32,w2,w0,w1,w44,w4],[w2,w385,w0,w1,w3,w4],[w2,w0,w1,w437,w3,w4],[w2,w0,w1,w425,w3,w4],[w9,w2,w11,w0,w1,w33],[w2,w11,w155,w0,w1,w4],[w8,w2,w6,w0,w1,w33],[w9,w8,w2,w0,w1,w33],[w8,w2,w155,w0,w1,w4],[w91,w2,w0,w1,w19,w3],[w26,w91,w2,w0,w1,w3],[w130,w2,w0,w1,w19,w3],[w26,w130,w2,w0,w1,w3],[w32,w2,w0,w1,w3,w33],[w2,w83,w0,w1,w3,w33],[w152,w2,w1,w21,w3,w4],[w30,w152,w2,w1,w3,w4],[w8,w152,w2,w0,w1,w4],[w359,w2,w0,w1,w3,w4],[w349,w2,w0,w1,w3,w4],[w9,w8,w81,w2,w0,w1],[w340,w2,w0,w3,w4],[w24,w11,w0,w31,w1,w4],[w9,w2,w24,w11,w1,w4],[w52,w0,w21,w3,w4],[w0,w31,w1,w21,w3,w4],[w35,w2,w11,w0,w21,w4],[w11,w0,w31,w1,w21,w4],[w60,w2,w11,w0,w21,w4],[w115,w2,w11,w0,w1,w4],[w2,w0,w1,w140,w4],[w9,w8,w2,w1,w21,w4],[w115,w8,w2,w0,w1,w4],[w328,w2,w0,w1,w3,w4],[w89,w2,w6,w0,w1,w4],[w2,w0,w1,w436,w3,w4],[w9,w89,w2,w0,w1,w4],[w2,w76,w0,w21,w3,w4],[w2,w0,w431,w21,w3,w4],[w35,w2,w0,w111,w21,w4],[w35,w2,w0,w21,w19,w4],[w0,w1,w21,w266,w3,w4],[w0,w1,w111,w21,w266,w4],[w115,w2,w0,w1,w111,w4],[w89,w2,w0,w1,w264,w4],[w115,w89,w2,w0,w1,w4],[w2,w0,w1,w19,w3,w280],[w0,w1,w21,w3,w87,w4],[w32,w2,w1,w21,w3,w4],[w210,w2,w0,w1,w3,w4],[w2,w0,w1,w435,w3,w4],[w52,w0,w1,w188,w3,w4],[w52,w0,w1,w189,w3,w4],[w2,w52,w11,w0,w1,w4],[w23,w52,w0,w3,w4],[w52,w11,w0,w1,w3,w4],[w52,w11,w0,w1,w4],[w8,w52,w0,w1,w4],[w52,w6,w0,w1,w3,w4],[w52,w0,w1,w19,w3,w4],[w71,w0,w1,w188,w3,w4],[w71,w0,w1,w3,w4,w113],[w71,w0,w1,w189,w3,w4],[w2,w11,w0,w1,w4,w113],[w8,w2,w0,w1,w4,w113],[w2,w6,w0,w1,w3,w113],[w2,w0,w1,w19,w3,w113],[w367,w0,w1,w3,w4],[w30,w0,w31,w1,w3,w4],[w2,w11,w76,w0,w1,w4],[w30,w11,w0,w31,w1,w4],[w30,w217,w11,w0,w1,w4],[w30,w60,w2,w11,w0,w4],[w9,w8,w30,w2,w1,w4],[w2,w0,w1,w3,w445,w4],[w30,w0,w1,w3,w87,w4],[w32,w30,w2,w1,w3,w4],[w314,w2,w0,w1,w3,w4],[w120,w11,w0,w1,w4],[w120,w6,w0,w1,w3,w4],[w2,w6,w0,w1,w159,w4],[w9,w2,w0,w1,w159,w4],[w2,w11,w0,w1,w4,w128],[w2,w6,w0,w1,w3,w128],[w2,w11,w0,w1,w128],[w2,w11,w0,w1,w140,w4],[w23,w11,w0,w31,w1,w4],[w9,w23,w2,w11,w1,w4],[w8,w0,w31,w1,w4],[w213,w0,w31,w1,w3,w4],[w35,w2,w0,w63,w4],[w178,w2,w0,w63,w3,w4],[w8,w2,w0,w63,w4],[w337,w2,w0,w1,w4],[w2,w11,w0,w1,w51],[w2,w11,w0,w1,w98],[w11,w55,w0,w31,w1,w4],[w296,w11,w0,w31,w1,w4],[w11,w0,w402,w31,w1,w4],[w11,w0,w31,w1,w440,w4],[w213,w11,w0,w31,w1,w4],[w319,w11,w0,w31,w1,w4],[w9,w8,w2,w0,w1,w4],[w178,w2,w11,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5_0 : LevelN true s33_T 5 s33_d_5_0 := levelStep_fast (nl := 50) (nx := s33_x_4) (decHints s33_P 380 [13020155704393216787,1991190149489967785,329294335637315103,6299130361112839170,3684847104539309363,16947920589037911479,220310383637126171,12342429452055294259,415192868138787664,14470203112230756610,15132666168260154406,16380459057982605753,2362366981164508161,147413525443498514,2165018166076413881,11192010098723729713,5988714394873058133,11027562369029771292,16236350914477801986,12865536404770382128,1050245940105132349,3614333397131071715,1442026731988957360,3853890730442100180,3227955389983607891,146684609786874826,374658608642859534,6141799393615142963,18224957381733786336,17778726687968652666,36765040]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5_1 : List (List Nat) := [[w60,w2,w0,w63,w4],[w178,w2,w11,w0,w63,w4],[w2,w11,w0,w1,w164],[w60,w2,w11,w76,w0,w4],[w60,w2,w11,w0,w164],[w176,w2,w0,w1,w4],[w2,w234,w11,w0,w1,w4],[w179,w2,w11,w0,w1,w4],[w177,w2,w0,w1,w4],[w2,w11,w246,w0,w1,w4],[w2,w0,w1,w19,w51],[w2,w83,w0,w1,w3,w51],[w8,w2,w0,w1,w19,w36],[w26,w8,w2,w0,w1,w36],[w8,w0,w1,w87,w4],[w8,w32,w2,w0,w1,w4],[w8,w2,w83,w0,w1,w4],[w2,w0,w1,w75,w51],[w8,w2,w6,w0,w1,w51],[w8,w2,w0,w1,w51,w36],[w9,w8,w2,w0,w1,w51],[w8,w64,w2,w0,w1,w51],[w8,w2,w83,w0,w1,w51],[w291,w8,w2,w0,w1,w51],[w8,w0,w1,w161,w4],[w8,w2,w0,w1,w75,w36],[w9,w8,w2,w0,w1,w75],[w8,w0,w1,w75,w161],[w8,w32,w2,w0,w1,w75],[w8,w176,w2,w0,w1,w4],[w8,w154,w0,w1,w4],[w2,w0,w1,w192,w4],[w8,w134,w0,w1,w4],[w132,w2,w0,w1,w3],[w179,w2,w6,w0,w1,w3],[w2,w0,w1,w3,w271,w4],[w35,w2,w0,w1,w19,w36],[w369,w0,w1,w3,w4],[w174,w2,w0,w1,w19,w3],[w26,w174,w2,w0,w1,w3],[w32,w2,w0,w1,w3,w36],[w310,w2,w0,w1,w3,w36],[w100,w2,w0,w1,w19,w36],[w2,w83,w0,w1,w3,w36],[w35,w2,w0,w187,w3,w4],[w9,w132,w2,w0,w1,w3],[w9,w154,w0,w1,w3],[w2,w0,w1,w3,w467,w4],[w9,w2,w243,w1,w3,w4],[w9,w227,w2,w1,w3,w4],[w308,w2,w0,w1,w3,w4],[w9,w318,w2,w0,w1,w3],[w9,w134,w0,w1,w3],[w2,w384,w0,w1,w3,w4],[w76,w0,w137,w1,w3,w4],[w0,w137,w1,w3,w4],[w2,w76,w0,w1,w19,w4],[w2,w245,w0,w1,w3,w4],[w2,w0,w1,w19,w98],[w2,w245,w0,w1,w3,w98],[w333,w2,w0,w1,w3,w98],[w32,w35,w2,w0,w1,w4],[w231,w2,w0,w1,w3,w4],[w371,w0,w1,w3,w4],[w175,w2,w0,w1,w19,w3],[w26,w175,w2,w0,w1,w3],[w32,w2,w0,w1,w3,w67],[w2,w83,w0,w1,w3,w67],[w209,w2,w0,w1,w4],[w2,w239,w0,w1,w4],[w232,w2,w0,w1,w3,w4],[w232,w134,w0,w1,w3,w4],[w2,w242,w0,w1,w3,w4],[w242,w0,w1,w3,w87,w4],[w331,w0,w1,w3,w87,w4],[w316,w0,w1,w3,w87,w4],[w356,w2,w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5_1 : LevelN true s33_T 5 s33_d_5_1 := levelStep_fast (nl := 50) (nx := s33_x_4) (decHints s33_P 255 [16209003716064641075,1981851017384353872,270225937759339859,67556335959432496,144692088655446784,9254361739878432,914232946197311522,5921997987105640508,1084806763812757728,144344062629715969,3461297926112861360,10377790951747942927,5408553836568838912,229125226734327011,1236433244152411214,2454184875212190076,2396480163874480129,3544072993320865536,891464258676148510,293596213334125919,5348162662575891]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_d_5 : List (List Nat) := (s33_d_5_0 ++ s33_d_5_1)
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := (LevelN_append s33_l_5_0 s33_l_5_1)
def s33_x_5 := toC16 s33_d_5
theorem s33_n_5 : 227 = s33_d_5.length := by decide +kernel
def s33_d_6_0 : List (List Nat) := [[w42,w0,w38,w1,w3,w4],[w18,w0,w38,w1,w3,w4],[w0,w38,w1,w3,w44,w4],[w2,w11,w0,w38,w1,w3,w4],[w2,w11,w0,w38,w1,w4],[w8,w2,w0,w38,w1,w4],[w2,w6,w0,w38,w1,w3,w4],[w2,w0,w1,w441,w3,w4],[w214,w2,w0,w1,w3,w4],[w2,w0,w258,w38,w1,w4],[w2,w0,w258,w1,w4],[w88,w2,w0,w38,w1,w4],[w88,w2,w0,w1,w4],[w2,w0,w1,w3,w4,w480],[w167,w2,w0,w1,w3,w4],[w2,w0,w38,w1,w19,w3,w4],[w2,w0,w1,w427,w3,w4],[w312,w2,w0,w1,w3,w4],[w2,w0,w1,w3,w4,w277],[w198,w2,w0,w1,w3,w4],[w42,w0,w1,w62,w3,w4],[w42,w0,w1,w3,w4,w33],[w30,w42,w2,w0,w1,w3,w4],[w42,w2,w11,w0,w1,w3,w4],[w42,w2,w11,w0,w1,w4],[w8,w42,w2,w0,w1,w4],[w42,w2,w6,w0,w1,w3,w4],[w215,w42,w2,w0,w1,w3,w4],[w147,w42,w2,w0,w1,w3,w4],[w42,w2,w0,w1,w19,w3,w4],[w2,w0,w62,w21,w3,w4],[w2,w11,w0,w1,w62,w3,w4],[w2,w11,w0,w1,w62,w4],[w8,w2,w0,w1,w62,w4],[w2,w6,w0,w1,w62,w3,w4],[w2,w0,w1,w3,w4,w481],[w2,w0,w1,w62,w19,w3,w4],[w2,w0,w123,w1,w3,w4],[w70,w2,w0,w1,w3,w4],[w2,w0,w1,w3,w4,w196],[w18,w0,w1,w3,w4,w33],[w18,w2,w0,w21,w3,w4],[w18,w2,w11,w0,w1,w4],[w18,w2,w6,w0,w1,w3,w4],[w64,w18,w2,w0,w1,w3,w4],[w0,w1,w3,w44,w4,w33],[w2,w11,w0,w1,w44,w4],[w2,w55,w0,w1,w3,w4],[w332,w2,w0,w1,w3,w4],[w2,w0,w1,w19,w44,w4],[w203,w2,w0,w1,w3,w4],[w151,w2,w0,w1,w21,w3,w4],[w30,w151,w2,w0,w1,w3,w4],[w2,w0,w1,w21,w3,w4,w33],[w30,w2,w0,w1,w3,w4,w33],[w2,w11,w0,w1,w4,w33],[w8,w2,w0,w1,w4,w33],[w2,w6,w0,w1,w3,w33],[w9,w2,w0,w1,w3,w33],[w2,w155,w0,w1,w3,w4,w33],[w2,w155,w0,w1,w3,w4],[w91,w2,w0,w1,w3,w4,w33],[w91,w2,w0,w1,w3,w4],[w130,w2,w0,w1,w3,w4,w33],[w130,w2,w0,w1,w3,w4],[w2,w0,w1,w19,w3,w33],[w26,w2,w0,w1,w3,w33],[w2,w0,w400,w1,w3,w4],[w152,w2,w0,w1,w3,w4],[w2,w0,w1,w428,w3,w4],[w81,w2,w0,w1,w21,w3,w4],[w30,w81,w2,w0,w1,w3,w4],[w8,w81,w2,w0,w1,w4],[w9,w81,w2,w0,w1,w3],[w30,w2,w0,w1,w3,w4],[w2,w0,w1,w3,w4,w479],[w2,w24,w0,w21,w3,w4],[w2,w24,w11,w0,w1,w4],[w2,w24,w6,w0,w1,w3,w4],[w9,w2,w24,w0,w1,w3,w4],[w344,w2,w0,w1,w3,w4],[w30,w2,w0,w21,w3,w4],[w2,w11,w0,w1,w21,w3,w4],[w2,w11,w0,w1,w21,w4],[w8,w2,w0,w1,w21,w4],[w2,w6,w0,w1,w21,w3,w4],[w9,w2,w0,w1,w21,w3,w4],[w2,w0,w21,w3,w127,w4],[w35,w2,w0,w21,w3,w4],[w2,w0,w1,w111,w21,w3,w4],[w2,w0,w1,w111,w21,w4],[w2,w0,w1,w111,w4],[w89,w2,w0,w1,w21,w4],[w89,w2,w0,w1,w4],[w2,w0,w1,w264,w21,w3,w4],[w2,w0,w1,w3,w4,w280],[w115,w2,w0,w1,w21,w3,w4],[w115,w2,w0,w1,w3,w4],[w2,w0,w1,w21,w19,w3,w4],[w26,w2,w0,w1,w21,w3,w4],[w30,w2,w52,w0,w1,w3,w4],[w30,w52,w0,w1,w3,w4],[w2,w52,w0,w1,w3,w4],[w52,w0,w1,w3,w4],[w30,w71,w0,w1,w3,w4],[w2,w0,w1,w21,w3,w4],[w30,w2,w0,w1,w188,w3,w4],[w30,w2,w0,w1,w3,w4,w113],[w2,w0,w1,w3,w4,w113],[w286,w2,w0,w1,w3,w4],[w30,w2,w0,w1,w189,w3,w4],[w30,w23,w2,w0,w3,w4],[w30,w2,w11,w0,w1,w3,w4],[w30,w2,w11,w0,w1,w4],[w8,w30,w2,w0,w1,w4],[w30,w2,w6,w0,w1,w3,w4],[w9,w30,w2,w0,w1,w3,w4],[w30,w2,w0,w1,w19,w3,w4],[w26,w30,w2,w0,w1,w3,w4],[w120,w0,w1,w3,w4],[w2,w0,w1,w159,w4],[w2,w0,w394,w1,w4],[w2,w0,w1,w3,w4,w128],[w2,w0,w1,w3,w128],[w2,w0,w254,w1,w3],[w23,w2,w11,w0,w1,w4],[w23,w2,w6,w0,w1,w3,w4],[w9,w23,w2,w0,w1,w3,w4],[w2,w0,w31,w1,w3,w4],[w0,w31,w1,w3,w4],[w2,w0,w1,w63,w3,w4],[w2,w0,w63,w3,w4],[w60,w2,w0,w3,w4],[w2,w11,w0,w1,w7,w4],[w8,w2,w11,w0,w1,w4],[w8,w2,w11,w1,w4],[w2,w11,w0,w1,w127,w4],[w35,w2,w11,w0,w1,w4],[w2,w11,w0,w31,w1,w4],[w11,w0,w31,w1,w4],[w217,w11,w0,w1,w4],[w8,w2,w0,w1,w4],[w2,w11,w0,w1,w63,w4],[w2,w11,w0,w63,w4],[w60,w2,w11,w0,w1,w4],[w60,w2,w11,w0,w4],[w2,w11,w0,w1,w4,w36],[w9,w2,w11,w0,w1,w4],[w2,w11,w0,w1,w4,w67],[w168,w2,w11,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6_0 : LevelN true s33_T 6 s33_d_6_0 := levelStep_fast (nl := 227) (nx := s33_x_5) (decHints s33_P 2878 [16221476863700247777,1373054801880867120,15791503833820303667,2306971127928467122,3636289548723295296,3977420813031841825,5995754701582426638,3666672417589194032,12730321905624691250,1014507152267766787,306247128840421683,4612284239962222897,3545198332750147844,4845349020915483186,2604171584730316867,3522621958242065924,3770115575706951746,13971578908499124964,4932641448333227078,10940423551127339235,91220167262077956,4878594811143327761,3761820074545726523,3810336792923866132,4899953783143084513,4899953783361286464,1445220160020623664,2314920894286532624,4621257555274032164,2369246215173935300,2513361617733030194,5393547638568141826,85924502771614478,230266052651647265,8935360485852848167,11280429081300247335,16299132943028070171,10534521101252637520,289649644880871682,1443916054182052871,3522150127901741849,1239986621440531987,2531931784222875908,4481556824871543635,2553016582340816930,3522363574114788110,3751851519003132945,145246122007606286,657526925375377986,224639310396471265,5412149193399739168,1172061949100389345,3196941207516028435,4883252590476870741,1315616257421336884,3958371012168974,15280171772731638236,1373933611445523614,8138060976874200513,153911652981626117,12592947617278526908,14700172432754347810,4684076839935656256,1221671914487991073,157063930376074257,5938858194759835680,5990526385041583618,2315142743004676898,1018428203538246619,1155755305522639601,17600598018384723986,1297374320615494176,16289012016407773966,144132849287695936,2667294327951122445,3751499649274355716,2306090537107703284,144452601784696864,145273803824562690,1454456183036630516,2440986245937733635,6004156155076736736,2317428898779947523,6022283557941080288,14247935323300569939,2178632842714820111,12986992934508303425,3768685312067482691,72354750212870980,17298607789755797988,5021531318509842274,86435088075600158,4828718700473552419,3405637088820792884,16213294096571208440,16227279806613691952,11741237438899011281,937329333774134063,17951492121209205472,17298327268780728482,3315814950072549621,1459744670422216514,220116790505636884,3463549726700344113,16146302965462925328,103308944386097169,3467265804817559310,8011905803743199536,3706185425147069184,9253635912315200,152564947861046018,217090737169555696,2311259292364300528,3594210126548189186,2323933540586107918,16227717614420436000,1959546802607889968,3833496025266586160,85902850933927726,2451894764472374036,17813831374558217216,3395205128148562928,3387305062485529373,1293436282574419838,3833977732398462261,5636012101393657653,17299434493412848159,226288434917868406,3459612258275029491,2167102711036587536,17677174238863118367,17811827940857557398,5995451562169956262,5995825159165915171,3467736674197190624,16389217327444611923,18311757185097647861,6004182256794592004,17718077037778235459,7999310145689683041,3531121262014486267,285537965088841747,5904570333270569443,3464119269128879920,3321142152429349360,4554318446157827891,3320299797926195988,4612284556816684052,3678899650581960452,9156927394159039633,6337488236276819953,4928049680523400003,3926894994762543417,6778815822207858559,2531026371546910227,4828536033115385858,10950255384098715519,4553474793378236223,3722212109193322568,3760509048106115857,3778259710482793459,2167091321836214257,4540226636295077683,2536511013678027545,17309337785785785610,16412228876861390755,9192727433173804321,16358085329094320948,8354512684338631666,4540819475461648688,9507134253822010365,4831411376284088304,3842652354394329154,18308614995785825855,1370488415688196610,2166268670447313502,18005705774327730656,6778765176667960807,9173920269278925893,4998453815263057215,368734285874454868,4431387147703812577,17510527458969860643,3978658622744788967,6621408689967674197,4701529402498085903,298407588989521723,1309995545552757792,16145986168657354770,13348619790426874100,5269011121660829193,1375061680456770016,17308142815004466740,3743039809528389793,2176892392668339996,1648495545312145888,2314334401449692926,2162609835664679136,2513066798011790050,2662471934094090960,2171262916196586752,135791893645500448,2310628161158775550,2531073722202333411,3469144199673208861,721139234452146719,16212299750429208506,374733506995036194,18428342226368081214,40431233780873977,16161435058776878878,16185948236931342502,2729316886607552546,7935358074534027294,373804004668539424,6409240199363047182,226555492144635952,12624437447899492318,3593961494402776578,15218229548742467614,12805209301040041473,2256831526568218705,17301512231808517105,6552742608850866256,377750146328409824,5706870176510785438,17451481751329178421,1009742229599816804,3395156391851154781,17452026912064963068,208017219976704116,3827499283216719920,220119058245256435,0]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6_1 : List (List Nat) := [[w9,w2,w0,w1,w3,w7,w4],[w40,w2,w0,w1,w3,w4],[w2,w0,w1,w3,w4,w51],[w2,w0,w1,w3,w51],[w2,w0,w1,w3,w75],[w8,w103,w2,w0,w1,w4],[w8,w2,w0,w1,w3,w4,w36],[w9,w8,w2,w0,w1,w3,w4],[w8,w2,w0,w1,w19,w4],[w26,w8,w2,w0,w1,w4],[w2,w11,w0,w1,w4],[w8,w2,w0,w1,w4,w51],[w8,w2,w0,w1,w51],[w8,w2,w0,w1,w75,w4],[w8,w2,w0,w1,w75],[w8,w2,w6,w0,w1,w4],[w8,w2,w0,w1,w4,w36],[w9,w8,w2,w0,w1,w4],[w8,w64,w2,w0,w1,w4],[w8,w2,w0,w1,w4,w67],[w8,w147,w2,w0,w1,w4],[w2,w237,w0,w1,w3,w4],[w2,w0,w1,w424,w3,w4],[w2,w0,w138,w1,w3,w4],[w9,w2,w0,w1,w3,w4],[w2,w0,w1,w190,w3,w4],[w2,w6,w0,w1,w3,w36],[w2,w6,w0,w1,w3,w67],[w346,w2,w0,w1,w3,w4],[w9,w2,w0,w1,w3,w36],[w35,w2,w0,w1,w3,w4,w36],[w174,w2,w0,w1,w3,w4],[w2,w0,w1,w19,w3,w36],[w26,w2,w0,w1,w3,w36],[w2,w0,w1,w268,w4,w36],[w2,w0,w1,w268,w4],[w100,w2,w0,w1,w3,w4,w36],[w100,w2,w0,w1,w4,w36],[w100,w2,w0,w1,w4],[w2,w234,w0,w1,w3,w4],[w9,w2,w0,w1,w187,w3,w4],[w2,w0,w1,w187,w3,w4],[w9,w2,w0,w416,w1,w3,w4],[w9,w2,w0,w1,w3,w45,w4],[w2,w0,w1,w3,w4,w36],[w9,w64,w2,w0,w1,w3],[w9,w2,w0,w1,w3,w127,w4],[w9,w35,w2,w0,w1,w3,w4],[w9,w2,w0,w1,w3,w67],[w9,w147,w2,w0,w1,w3],[w2,w154,w0,w1,w3,w4],[w154,w0,w1,w3,w4],[w2,w0,w1,w426,w3,w4],[w2,w0,w1,w125,w4],[w2,w241,w0,w1,w4],[w0,w1,w430,w3,w4],[w2,w0,w1,w432,w3,w4],[w315,w2,w0,w1,w3,w4],[w2,w243,w0,w1,w3,w4],[w227,w2,w0,w1,w3,w4],[w293,w2,w0,w1,w3,w4],[w2,w0,w392,w1,w3,w4],[w2,w76,w0,w1,w3,w4],[w2,w0,w1,w3,w4,w98],[w2,w0,w1,w3,w98],[w2,w0,w1,w3,w446],[w35,w2,w0,w1,w19,w4],[w2,w0,w1,w438,w3,w4],[w313,w2,w0,w1,w3,w4],[w179,w2,w0,w1,w3,w4],[w2,w388,w0,w1,w3,w4],[w175,w2,w0,w1,w3,w4],[w2,w0,w1,w19,w3,w67],[w26,w2,w0,w1,w3,w67],[w2,w0,w1,w269,w4,w67],[w2,w0,w1,w269,w4],[w211,w2,w0,w1,w4,w67],[w211,w2,w0,w1,w4],[w2,w0,w390,w1,w3,w4],[w2,w246,w0,w1,w3,w4],[w2,w0,w1,w3,w4,w67],[w2,w134,w0,w1,w3,w4],[w134,w0,w1,w3,w4],[w2,w0,w395,w1,w3,w4],[w2,w375,w0,w1,w3,w4],[w2,w0,w1,w3,w87,w4],[w0,w1,w3,w87,w4],[w2,w0,w1,w3,w459,w4],[w32,w2,w0,w1,w3,w4],[w2,w0,w1,w3,w468,w4],[w2,w235,w0,w1,w3,w4],[w2,w0,w183,w1,w3,w4],[w2,w83,w0,w1,w3,w4],[w2,w0,w1,w421,w3,w4],[w2,w0,w253,w1,w3,w4],[w2,w240,w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6_1 : LevelN true s33_T 6 s33_d_6_1 := levelStep_fast (nl := 227) (nx := s33_x_5) (decHints s33_P 1979 [16146303093991150784,153650359909228577,1172129990999810337,16285621949024961299,2544254398052180486,4922471836315873294,7926898835831070469,184087306273948133,216737939682493071,2352279023327124995,2306441160754913312,9867422932998823973,41922442142286338,15001525681150513235,5693128281474532100,16164037478637765898,153166230863732771,5747150917801608719,2545429135582156028,16545703927914647390,2187992383606450929,171400806108626978,3459362656779563040,23363475305594941,2679114975819128917,5774363429676671218,14989474933013540894,13902657132705144868,220116731667958784,3973055446557400846,4405448553051205646,14446710913339904,17446910858955652175,382538921000775891,153122797246272752,3626820481468007171,352285941910688306,1010229094512922115,16154464846664963577,1288068126893867056,3752363178205581602,12683363184795587091,1383044976517177413,2162065439948281312,1094427498973758467,9080102583912370969,6859228731180712451,832940544870253362,16361015471292416259,4899953783126163472,3810125827862175280,12317680349591110452,1014219965019063135,16388656219176513792,17336892642226376517,17734953166284582981,168305409364385992,11885074338812956430,4842495777980347392,2525958515705708592,2177455524151506736,2325369237534679520,234805166377746480,2368979317333102083,16357672453919350814,4270455059772359425,2450295816364247364,3473140943579792128,6858473162950316820,306579313961075766,1009650948713284100,17363895554146316593,16155271713133879333,10806491802197300017,1009934511545572081,4482261491931681841,4674755165284152064,3706465804748849567,1382907663331111796,4843413827766744800,17500994688367080928,221541921051172981,136055793123197699,12913917136669114910,16239419382391008780,359727086887575045,4468099755626333153,16149362914056077827,1010229089188978768,3521868982797798913,2513857621226750001,81647676785292062,2450873953856593936,3752098367464677603,3472838400730528499,216471910001545440,13766361738133904928,130605356399222289,15065419333205233184,16213257874394127905,1225897379568550401,495679799988450528,13763249246962585617,17356891660151944259,135528027514864293,144161302651994654,17317782036077502210,423635254637715257,2319881702794920734,16239419372225827552,17524652945026600961,1369393363011240283,3551452861249295374,2531026357856715585,7778896619721789442,3522430703854883123,17604065375020986592,819384172358770505,373241321048990197,1360105643501954318,4612862520016045121,3738040479674205235,9080439185428181762,6067454840036786659,4674789525650874592,63628747172965923,3459943319942072034,13529507998064900,76629433229779506,4924773127017202208,4098293265491756001,17717194005643526402,18180287830963099,3681094643480738495,14844320866730188289,3593926242128118065,229122843454026512,3882123979971965214,4774451406436503043,16154747438695917792,10312688698611136437,5167283245339418376,3459666195460967412,1288068242674488032,2323028381107487044,1035549803049934592,5039532178686869359,4697551328329199840,4468571398820737075,3680623815217390628,224621511334587905,1360122486050730254,1009143939094410260,5565888420963688525,1391859030474942704,1302151484145546259,86431372645969922,16149381740723569182,23993551834657552,34472450]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6 : List (List Nat) := (s33_d_6_0 ++ s33_d_6_1)
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := (LevelN_append s33_l_6_0 s33_l_6_1)
def s33_x_6 := toC16 s33_d_6
theorem s33_n_6 : 246 = s33_d_6.length := by decide +kernel
def s33_d_7 : List (List Nat) := [[w2,w0,w38,w1,w3,w4],[w42,w2,w0,w1,w3,w4],[w2,w0,w1,w62,w3,w4],[w18,w2,w0,w1,w3,w4],[w2,w0,w1,w3,w44,w4],[w151,w2,w0,w1,w3,w4],[w2,w0,w1,w3,w4,w33],[w81,w2,w0,w1,w3,w4],[w2,w24,w0,w1,w3,w4],[w2,w0,w1,w21,w3,w4],[w30,w2,w0,w1,w3,w4],[w23,w2,w0,w1,w3,w4],[w2,w11,w0,w1,w3,w4],[w2,w11,w0,w1,w4],[w2,w0,w1,w3,w7,w4],[w8,w2,w0,w1,w3,w4],[w8,w2,w0,w1,w4],[w103,w2,w0,w1,w3,w4],[w2,w6,w0,w1,w3,w4],[w2,w0,w1,w3,w4,w36],[w9,w2,w0,w1,w3,w4],[w64,w2,w0,w1,w3,w4],[w2,w0,w86,w1,w3,w4],[w2,w0,w1,w3,w127,w4],[w35,w2,w0,w1,w3,w4],[w215,w2,w0,w1,w3,w4],[w2,w0,w156,w1,w3,w4],[w2,w0,w1,w3,w4,w67],[w168,w2,w0,w1,w3,w4],[w147,w2,w0,w1,w3,w4],[w2,w0,w1,w19,w3,w4],[w2,w0,w1,w3,w4,w43],[w26,w2,w0,w1,w3,w4],[w129,w2,w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := levelStep_fast (nl := 246) (nx := s33_x_6) (decHints s33_P 1868 [13143389264704588622,3169385333551890029,3103309183770080706,3138313881738724267,12875989808056540450,3549171999335755083,8966968013876249116,4662500077829429444,3342991325494031516,15117863830905349804,1303586262187385549,14043952271440560444,1247045635964747370,1147592773490434556,1217718198988689959,1015578269179581070,3390671853808324363,1013888331866115601,7738885164745297432,15064793714090447846,4841181731664236048,7905614232943702260,7065978655413789998,14263711669683573006,1234304075027575522,3395967355699990818,2747849917187436068,1733359268449364006,2947080943111900769,2173023932853982438,16321609378784412736,1109592993632693857,3445518746197388898,3389813242573549591,13039607980292764746,4684061469848865611,11468118586782978225,2486037637378797753,17343560492398289540,3389822209629402182,7497119130497125196,15203887432279458046,17600261613757276161,2369088296746814434,2234627735808250372,1616526287727377937,5917539565785123598,2185900795788017438,13119215648843961009,1598519583138257586,4680118725013085455,3136463927863669473,1085916352557003807,17515367182535947540,2747004858976202678,3743248576554385007,4563341639632288415,5184627405565682005,4680099927122974915,808510423574263359,1205134502692124543,8282613332421233939,17398515046720590577,4553653330678284163,4565312127783489850,4544522221056614748,1981392390995463702,15560132295879589662,2188256088018673633,16523167246438055743,9692064498654871841,17474620682780470056,9318196127289483824,9263649727136659448,6358840734229889086,16179342130653856242,5789466996313630801,2950508117734992000,12038019321673823482,5733630778608126479,9344699816279449476,1026723902704971904,16286581184040334223,9363579920880558618,2390883984226812898,3324869347039846670,1360668600988393995,12632070349457008674,3450420254342269683,5696535792375176784,5972426247196962853,15267911856864948782,17838517490605330930,3153184018391167636,9724681111735522045,17705046580681070911,1335551451447227841,1045213924020015330,8228651626065201951,9823253494979777074,383409729098281186,4638771109177349,17703667022138404187,1195972747687354418,9232414970520593648,16209565377192259808,16188462505648980945,4900043955987821684,136105194675716416,4680629816310838159,3477904837792632095,98808364875857729,165137545202509296,17982676017314149872,1009167733078889681,1540074893774970644,6904567985179889408,12971557988706501558,17383862608354820099,17658412859655864145,17938068161954189172,325934829058612992,1058305161802156383,116813242210214174,17356909226061857038,796912246125027339,10321699830413517662,16240227766520368655,5917734176004581886,1156879806867837664,1302120972425748769,1302139604011455022,3326505518902998290,1186121274299918943,1013333083226771745,17933652900725261026,17429250384206029113,1144294668160507755,17302303717019723504,6855007652049624837,5827676610858393131,1375251612248985824,1536010052272578876,1301859224468660736,1630032576959873040,4472884022191462335,135393728718179858,90354923002216734,1383040440961397777,17603039326947857600,3971967335463334021,17573064442262133439,14698551875848831097,18149802257252941861,63371319788495132,16526222728280063761,4835685978882048,17356979620813796303,1012956974753570908,207689032502608386,14191370273852293377,1153220640767341280,5949522203749010945,27041994303664146,9973678601416482,17337997511863780341,1581010210550571180,13111069302699594208,1648421014750228704,6774009783004434464,134546146995339778,1012693150282419407,4467867766388494031,16204219604057342530,598730285574864720,112036521569312526,1011904598799093250,4467867719983432159,2440984347921090018,165684960]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
def s33_x_7 := toC16 s33_d_7
theorem s33_n_7 : 34 = s33_d_7.length := rfl
def s33_d_8 : List (List Nat) := [[w2,w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_8 : LevelN true s33_T 8 s33_d_8 := levelStep_fast (nl := 34) (nx := s33_x_7) (decHints s33_P 42 [8049880240415794358,11352868141356471900,10060070132323826444,4381083438410481068,4458588067917020]) s33_cfg s33_l_7 s33_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 9 := lowSearch s33_B s33_l_8 (by decide +kernel)

def s34_T : Nat := 1079455410655264506
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s34_B s19_B s19_L (by decide +kernel)
def s34_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,3,4,5,6,7,9,10,11,12,13,14,15,17,19,20,21,22,23,25,26,27],[0,2,8,16,18,24,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,33554432,67108864,134217728]
def s34_QM : List Nat := [1,4,256,65536,262144,16777216,268435456,536870912,1073741824,2147483648]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_5 : List (List Nat) := [[w2,w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 1 [174]) s34_cfg (LevelN_nil true s34_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 6 := lowSearch s34_B s34_l_5 (by decide +kernel)

def s35_T : Nat := 9838316282536573064
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (281470681808895,4,[0,2,3,1],false) := mkSlice (w := 0) s35_B s27_B s27_L (by decide +kernel)
def s35_Z : List SliceD := [(281470681808895,4,[0,2,3,1],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[3,7,11,12,13,15,19,23,27,31],[0,1,2,4,5,6,8,9,10,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [8,128,2048,4096,8192,32768,524288,8388608,134217728,2147483648]
def s35_QM : List Nat := [1,2,4,16,32,64,256,512,1024,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_4 : List (List Nat) := [[w2,w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 1 [30]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 5 := lowSearch s35_B s35_l_4 (by decide +kernel)

def s36_T : Nat := 9867104134068371182
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s36_B s25_B s25_L (by decide +kernel)
def s36_Z : List SliceD := [(17361641481138401520,6,[0,1,3,4],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13,14,15,17,18,19,21,22,23,27,31],[0,4,8,16,20,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,134217728,2147483648]
def s36_QM : List Nat := [1,16,256,65536,1048576,16777216,33554432,67108864,268435456,536870912,1073741824]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_6 : List (List Nat) := [[w2,w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_6 : LevelN true s36_T 6 s36_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 1 [8702]) s36_cfg (LevelN_nil true s36_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 7 := lowSearch s36_B s36_l_6 (by decide +kernel)

def stop_T : Nat := 1373843476332732236
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,0,8),(4,7,23),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (17361641481138401520,9,[3,1,0,4,5],false) := mkSlice (w := 4) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (71777214294589695,8,[1,2,4,0,5],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (12297829382473034410,8,[3,1,2,4,5],false) := mkSlice (w := 1) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446744069414584320,8,[3,2,0,1,4],false) := mkSlice (w := 32) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (281470681808895,7,[1,3,5,2,0],false) := mkSlice (w := 0) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18446462603027742720,7,[3,2,0,1,5],false) := mkSlice (w := 16) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (6148914691236517205,6,[3,2,1,5,4],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (281470681743360,6,[1,3,2,0],false) := mkSlice (w := 32) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (12297829379609722880,6,[3,1,2,4],false) := mkSlice (w := 33) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (14757395258967641292,5,[5,4,2,0,3],true) := mkSlice (w := 2) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (4042322160,5,[1,3,4,0],false) := mkSlice (w := 4) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (23925738098196565,5,[2,1,5,4],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (71777214277877760,5,[2,1,0,4],false) := mkSlice (w := 32) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (5787213827046133840,5,[3,5,1,4],false) := mkSlice (w := 4) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (6148820867675914240,5,[3,2,1,5],false) := mkSlice (w := 16) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (1095216660735,4,[1,5,2,0],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (56294136361779,4,[3,5,2,0],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (47851476196393130,4,[1,4,2,5],false) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (57421771435671756,4,[5,2,0,4],true) := mkSlice (w := 2) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (6148914689804861440,4,[2,3,1,4],false) := mkSlice (w := 32) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (9838263505978427528,4,[5,4,2,3],true) := mkSlice (w := 3) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (18374686483949813760,4,[5,0,2,1],true) := mkSlice (w := 24) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (18374966855136706560,4,[4,0,2,1],true) := mkSlice (w := 40) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (43690,4,[3,1,2],false) := mkSlice (w := 1) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (61680,4,[1,3,0],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (187647121162240,4,[3,1,2],false) := mkSlice (w := 33) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (22518341739479120,4,[5,1,4],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (23925373025976320,4,[2,1,5],false) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (67553994426286080,4,[1,0,5],false) := mkSlice (w := 20) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (5787125522518507520,4,[3,1,5],false) := mkSlice (w := 20) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (1095216660480,3,[1,2,0],false) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (56294136348672,3,[3,2,0],false) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (23925738092625920,3,[2,1,4],false) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (38281180957114504,3,[5,2,4],true) := mkSlice (w := 3) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (54044020174749888,3,[5,0,4],true) := mkSlice (w := 6) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (361700864106168320,3,[3,1,4],false) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (723390690314813440,3,[3,1,5],false) := mkSlice (w := 17) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (3689292519746568192,3,[3,2,0],false) := mkSlice (w := 48) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (9259542123273814144,3,[3,4,5],false) := mkSlice (w := 7) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (12249790989299875840,3,[5,2,1],true) := mkSlice (w := 25) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (12249977903424471040,3,[4,2,1],true) := mkSlice (w := 41) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (17293822573129236480,3,[5,0,1],true) := mkSlice (w := 28) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (17294086451893370880,3,[4,0,1],true) := mkSlice (w := 44) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (67555025218437360,6,[1,4,0,5],false) := mkSlice (w := 4) stop_B s14_B s14_L (by decide +kernel)
def stop_Z : List SliceD := [(17361641481138401520,9,[3,1,0,4,5],false),(71777214294589695,8,[1,2,4,0,5],false),(12297829382473034410,8,[3,1,2,4,5],false),(18446744069414584320,8,[3,2,0,1,4],false),(281470681808895,7,[1,3,5,2,0],false),(18446462603027742720,7,[3,2,0,1,5],false),(6148914691236517205,6,[3,2,1,5,4],false),(281470681743360,6,[1,3,2,0],false),(12297829379609722880,6,[3,1,2,4],false),(14757395258967641292,5,[5,4,2,0,3],true),(4042322160,5,[1,3,4,0],false),(23925738098196565,5,[2,1,5,4],false),(71777214277877760,5,[2,1,0,4],false),(5787213827046133840,5,[3,5,1,4],false),(6148820867675914240,5,[3,2,1,5],false),(1095216660735,4,[1,5,2,0],false),(56294136361779,4,[3,5,2,0],false),(47851476196393130,4,[1,4,2,5],false),(57421771435671756,4,[5,2,0,4],true),(6148914689804861440,4,[2,3,1,4],false),(9838263505978427528,4,[5,4,2,3],true),(18374686483949813760,4,[5,0,2,1],true),(18374966855136706560,4,[4,0,2,1],true),(43690,4,[3,1,2],false),(61680,4,[1,3,0],false),(187647121162240,4,[3,1,2],false),(22518341739479120,4,[5,1,4],false),(23925373025976320,4,[2,1,5],false),(67553994426286080,4,[1,0,5],false),(5787125522518507520,4,[3,1,5],false),(1095216660480,3,[1,2,0],false),(56294136348672,3,[3,2,0],false),(23925738092625920,3,[2,1,4],false),(38281180957114504,3,[5,2,4],true),(54044020174749888,3,[5,0,4],true),(361700864106168320,3,[3,1,4],false),(723390690314813440,3,[3,1,5],false),(3689292519746568192,3,[3,2,0],false),(9259542123273814144,3,[3,4,5],false),(12249790989299875840,3,[5,2,1],true),(12249977903424471040,3,[4,2,1],true),(17293822573129236480,3,[5,0,1],true),(17294086451893370880,3,[4,0,1],true),(67555025218437360,6,[1,4,0,5],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_42
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_43
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(0,[(0,1,2)]),(0,[(3,1,2)]),(0,[(3,0,2)]),(0,[(0,2,3)]),(0,[(2,2,3)]),(0,[(0,2,4)]),(2,[(1,0,1)]),(0,[(1,0,1)]),(3,[(1,0,3)]),(2,[(3,0,1)]),(0,[(3,0,1)]),(3,[(3,0,3)]),(0,[(0,1,3)]),(1,[(0,0,2)]),(2,[(0,1,3)]),(0,[(2,1,3)]),(2,[(1,1,3)]),(0,[(1,1,3)]),(2,[(2,1,3)]),(1,[(2,0,2)]),(3,[(2,3,4)]),(0,[(3,1,3)]),(1,[(3,0,2)]),(0,[(0,1,4)]),(1,[(0,0,4)]),(2,[(0,1,4)]),(0,[(3,1,4)]),(1,[(3,0,4)]),(2,[(1,0,3)]),(0,[(1,0,3)]),(0,[(3,0,3)]),(0,[(3,0,4)]),(0,[(0,3,4)]),(1,[(0,2,4)]),(2,[(0,3,4)]),(0,[(3,3,4)]),(1,[(2,0,3)]),(0,[(0,1,3),(0,1,2)]),(0,[(0,1,4),(0,1,2)]),(1,[(1,0,3)]),(3,[(2,2,3),(1,4,5)]),(0,[(0,1,3),(3,1,2)]),(3,[(2,3,4),(2,2,3)]),(0,[(0,1,4),(3,1,2)]),(2,[(2,0,1)]),(8,[(2,0,1)]),(2,[(0,0,1)]),(0,[(1,0,1),(3,0,2)]),(5,[(1,0,3)]),(0,[(0,1,3),(3,0,2)]),(3,[(2,3,4),(3,0,2)]),(0,[(0,1,4),(3,0,2)]),(0,[(3,1,4),(3,0,2)]),(4,[(1,0,1)]),(0,[(2,2,3),(0,1,3)]),(0,[(2,2,3),(0,3,4)]),(8,[(2,1,3)]),(0,[(1,0,1),(3,0,1)]),(0,[(0,1,3),(1,0,1)]),(7,[(1,0,1)]),(3,[(2,3,4),(1,0,3)]),(0,[(2,1,3),(1,0,1)]),(0,[(0,1,4),(1,0,1)]),(0,[(1,0,1),(1,0,3)]),(0,[(1,0,1),(0,3,5)]),(0,[(1,0,1),(3,3,5)]),(2,[(1,0,1),(3,3,5)]),(3,[(1,0,3),(3,4,5)]),(0,[(1,0,1),(0,3,4)]),(0,[(0,1,3),(3,0,1)]),(0,[(2,1,3),(3,0,1)]),(0,[(0,1,4),(3,0,1)]),(0,[(0,3,4),(3,0,1)]),(5,[(2,1,3)]),(0,[(0,1,3),(1,1,3)]),(0,[(0,1,3),(2,1,3)]),(0,[(0,1,3),(1,0,3)]),(0,[(0,1,3),(1,2,5)]),(1,[(0,0,2),(1,3,5)]),(0,[(0,1,3),(2,2,5)]),(1,[(0,0,2),(2,3,5)]),(1,[(0,0,2),(2,1,5)]),(0,[(0,1,3),(1,0,5)]),(0,[(0,1,3),(2,0,5)]),(1,[(0,0,2),(0,0,4)]),(0,[(2,1,3),(3,1,3)]),(0,[(0,3,4),(2,1,3)]),(2,[(2,1,3),(0,3,4)]),(3,[(2,3,4),(1,0,5)]),(0,[(2,1,3),(1,4,5)]),(0,[(2,1,3),(2,4,5)]),(2,[(2,1,3),(2,4,5)]),(0,[(0,1,4),(2,1,3)]),(1,[(0,0,4),(2,0,2)]),(2,[(2,1,3),(0,1,4)]),(0,[(3,1,4),(2,1,3)]),(12,[(2,1,3)]),(0,[(2,1,3),(3,0,4)]),(1,[(3,0,4),(2,2,5)]),(1,[(3,0,4),(0,2,4)]),(0,[(0,3,4),(1,0,3)]),(2,[(0,3,4),(1,0,3)]),(27,[(2,0,1)]),(29,[(1,0,1)]),(0,[(0,1,3),(1,0,5),(0,1,2)]),(0,[(0,1,3),(1,0,5),(3,1,2)]),(8,[(2,1,3),(2,0,1)]),(2,[(2,0,1),(1,0,3)]),(2,[(0,0,1),(1,2,5)]),(2,[(0,0,1),(2,2,5)]),(1,[(2,0,3),(2,1,5)]),(0,[(0,1,3),(1,0,5),(3,0,2)]),(2,[(1,0,1),(0,2,5)]),(0,[(0,1,3),(1,0,1),(1,0,3)]),(0,[(0,1,3),(1,0,1),(2,2,5)]),(0,[(0,1,3),(1,0,5),(1,0,1)]),(0,[(3,0,1),(0,1,3),(1,2,6)]),(0,[(0,1,3),(2,2,5),(3,0,1)]),(0,[(0,1,3),(1,0,5),(3,0,1)]),(0,[(0,1,3),(1,1,2)]),(7,[(0,2,3)]),(1,[(0,0,2),(2,1,5),(0,3,6)]),(1,[(0,0,2),(2,1,5),(3,3,6)]),(43,[(0,0,1)]),(0,[(0,1,3),(1,0,5),(0,2,6)]),(0,[(0,1,3),(1,0,5),(2,2,6)]),(0,[(0,1,3),(1,0,5),(0,1,6)]),(0,[(0,1,3),(1,0,5),(2,1,6)]),(0,[(2,1,3),(2,4,5),(2,1,6)]),(1,[(0,1,3),(0,0,4)]),(1,[(2,1,3),(0,0,4)]),(5,[(1,2,3)]),(0,[(3,0,2),(0,1,3),(1,2,6)]),(43,[(0,0,1),(1,2,4)]),(0,[(0,1,3),(2,2,5),(1,1,2)]),(0,[(0,1,3),(2,2,5),(2,1,6)]),(43,[(0,0,1),(2,2,4)]),(7,[(3,1,2),(0,2,3)]),(26,[(2,1,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,6,8,9,10,11,12,14,15,18,19,22,23,24,25,26,27,28,30,31,34,35,36,38,40,41,42,43,44,46,47,52,56,57,60],[0,1,4,5,7,13,16,17,20,21,29,32,33,37,39,45,48,49,50,51,53,54,55,58,59,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,64,256,512,1024,2048,4096,16384,32768,262144,524288,4194304,8388608,16777216,33554432,67108864,134217728,268435456,1073741824,2147483648,17179869184,34359738368,68719476736,274877906944,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,70368744177664,140737488355328,4503599627370496,72057594037927936,144115188075855872,1152921504606846976]
def stop_QM : List Nat := [1,2,16,32,128,8192,65536,131072,1048576,2097152,536870912,4294967296,8589934592,137438953472,549755813888,35184372088832,281474976710656,562949953421312,1125899906842624,2251799813685248,9007199254740992,18014398509481984,36028797018963968,288230376151711744,576460752303423488,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 182 182 268435455 36 28 268435456 (ofL [72057594306363393,4503599644147712,281474977759232,17592186109952,1099511631872,68719476992,4294967312,72057594306363393,4503599644147712,281474977759232,17592186109952,1099511631872,68719476992,4294967312,72057594306363393,4503599644147712,1048576]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[23,14,27,16,20,24,11,8,13,22,7,4,29,39,37,56],[38,5,26,18,28,2,1,36,33,96,31,42,55,67,61,124],[0,63,91,12,125,57,58,62,25,10,66,49,53,102,34,50],[51,101,3,99,43,52,69,169,182,15,17,40,54,112,44,145],[122,133,183,75,35,164,191,197,80,107,123,185,190,196,45,60],[64,184,186,195,204,74,103,108,116,166,189,192,193,79,157,165],[187,209,210,32,46,47,48,59,65,83,84,105,134,135,146,163],[199,205,212,213,255,259,260,261,263,265,72,76,118,139,158,194],[200,214,221,233,234,257,267,78,82,109,111,131,136,171,198,201],[207,211,215,218,219,220,226,230,231,235,245,250,252,254,258,262],[264,266,270,291,310,6,41,68,73,92,104,106,120,188,202,206],[208,216,217,223,228,229,232,236,237,240,241,242,246,247,248,249],[251,253,256,273,275,276,294,295,307,311,331,352,379,70,114,126],[129,138,140,160,176,222,224,227,239,244,268,269,271,274,280,293],[296,302,303,305,306,309,312,319,322,324,328,336,365,366,380,385],[386,387,394,399,411,456,460,71,88,89,90,100,113,141,143,152],[153,203,225,238,243,272,277,281,282,283,284]]
def stop_d_3 : List (List Nat) := [[w14,w10,w16,w66],[w14,w150,w10,w43]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 2 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w131,w46,w6,w7,w5],[w28,w109,w7,w4,w5],[w12,w0,w85,w163,w5],[w12,w247,w85,w3,w5],[w25,w23,w6,w163,w5],[w0,w256,w259,w1,w13],[w28,w0,w407,w13,w5],[w28,w0,w398,w13,w5],[w10,w16,w0,w66,w27],[w14,w10,w16,w39,w3],[w14,w2,w16,w1,w66],[w14,w10,w0,w66,w43],[w14,w150,w2,w1,w43],[w144,w14,w74,w39,w3],[w14,w10,w135,w39,w3],[w14,w150,w10,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 2) (nx := stop_x_3) (decHints stop_P 10 [1085047740405381535,30323834327]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 16 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[w25,w223,w6,w0,w3,w5],[w221,w2,w6,w0,w3,w5],[w2,w6,w0,w124,w13,w5],[w12,w2,w0,w122,w3,w5],[w2,w0,w122,w1,w13,w5],[w221,w2,w0,w122,w3,w5],[w2,w0,w122,w1,w195,w5],[w17,w15,w12,w6,w7,w5],[w17,w12,w0,w61,w3,w5],[w10,w0,w61,w1,w13,w5],[w148,w10,w6,w0,w3,w5],[w2,w6,w0,w1,w464,w5],[w2,w6,w0,w411,w3,w5],[w148,w25,w6,w0,w3,w5],[w46,w10,w6,w0,w3,w5],[w10,w47,w0,w66,w4,w5],[w131,w46,w0,w7,w4,w5],[w131,w46,w6,w0,w3,w5],[w46,w2,w6,w7,w5],[w10,w0,w108,w1,w13,w5],[w12,w2,w0,w249,w3,w5],[w12,w2,w6,w250,w3,w5],[w25,w220,w6,w0,w3,w5],[w90,w0,w74,w3,w4,w5],[w0,w74,w1,w112,w4,w5],[w23,w10,w0,w112,w4,w5],[w59,w14,w74,w1,w3,w5],[w57,w25,w0,w7,w4,w5],[w12,w2,w0,w3,w7,w22],[w12,w2,w0,w3,w7,w97],[w57,w25,w6,w0,w7,w5],[w68,w218,w6,w0,w3,w5],[w68,w12,w80,w0,w3,w5],[w57,w12,w80,w2,w0,w5],[w12,w2,w0,w184,w3,w7],[w2,w0,w184,w1,w13,w7],[w40,w10,w20,w0,w39,w3],[w28,w10,w0,w7,w4,w5],[w23,w10,w16,w7,w4,w5],[w28,w18,w0,w7,w4,w5],[w102,w28,w0,w7,w4,w5],[w101,w28,w0,w7,w4,w5],[w16,w257,w1,w7,w4,w5],[w16,w109,w1,w7,w4,w5],[w28,w10,w16,w7,w4,w5],[w28,w18,w16,w7,w4,w5],[w102,w28,w16,w7,w4,w5],[w101,w28,w16,w7,w4,w5],[w116,w10,w0,w39,w3,w4],[w25,w224,w6,w0,w3,w5],[w25,w12,w0,w163,w4,w5],[w25,w12,w387,w0,w3,w5],[w102,w28,w0,w13,w4,w5],[w101,w28,w0,w13,w4,w5],[w9,w23,w10,w0,w13,w5],[w199,w12,w0,w85,w3,w5],[w12,w135,w0,w85,w3,w5],[w12,w0,w85,w3,w158,w5],[w170,w12,w0,w85,w3,w5],[w57,w25,w0,w85,w3,w5],[w25,w12,w0,w406,w3,w5],[w25,w12,w6,w0,w447,w5],[w25,w12,w6,w0,w163,w5],[w57,w25,w6,w0,w158,w5],[w25,w12,w0,w249,w3,w5],[w25,w12,w6,w250,w3,w5],[w25,w12,w6,w247,w3,w5],[w69,w0,w259,w1,w13,w5],[w102,w6,w0,w1,w13,w5],[w6,w0,w397,w1,w13,w5],[w69,w6,w0,w256,w1,w13],[w102,w28,w6,w0,w13,w5],[w101,w28,w6,w0,w13,w5],[w225,w2,w0,w3,w45,w22],[w9,w23,w10,w72,w3,w5],[w28,w0,w109,w3,w4,w5],[w0,w109,w1,w13,w4,w5],[w0,w109,w39,w3,w4,w5],[w10,w16,w0,w66,w4,w5],[w10,w16,w0,w39,w3,w27],[w14,w10,w16,w1,w3,w5],[w14,w18,w16,w1,w3,w5],[w14,w133,w2,w16,w1,w3],[w2,w16,w0,w1,w66,w27],[w14,w2,w16,w39,w1,w3],[w14,w10,w0,w39,w3,w43],[w14,w2,w0,w1,w66,w43],[w144,w14,w74,w1,w3,w5],[w14,w10,w74,w39,w3,w4],[w14,w104,w10,w39,w3,w4],[w14,w10,w135,w1,w3,w5],[w144,w14,w10,w0,w39,w3],[w14,w10,w0,w263,w3,w4],[w14,w10,w0,w265,w3,w4],[w14,w10,w0,w3,w66,w4],[w14,w330,w2,w1,w3,w4],[w14,w150,w2,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 16) (nx := stop_x_4) (decHints stop_P 114 [15978164228552242611,17586305148336324061,2252533466898914061,8139991631833063934,18018744870880149023,2259400584375578419,12704669667623148022,141212756402463221,5977190578447003451,11096622783000422386,17488242276941386799,17374800435491117841,1081701511097552816,4967803622534349563,2446051667364409391,17379122745845489549,282560]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 97 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w12,w2,w6,w0,w3,w126,w5],[w2,w6,w0,w1,w126,w13,w5],[w12,w29,w2,w6,w3,w7,w5],[w29,w2,w6,w1,w13,w7,w5],[w223,w12,w2,w6,w0,w3,w5],[w25,w12,w29,w6,w0,w3,w5],[w2,w6,w0,w1,w13,w461,w5],[w12,w2,w6,w0,w3,w95,w5],[w2,w6,w0,w1,w95,w13,w5],[w2,w6,w0,w1,w3,w195,w5],[w2,w6,w0,w124,w3,w5],[w2,w20,w0,w124,w3,w4,w5],[w2,w6,w0,w122,w1,w3,w5],[w2,w0,w122,w1,w3,w5],[w99,w12,w2,w6,w0,w3,w5],[w99,w2,w6,w0,w1,w13,w5],[w23,w10,w0,w3,w53,w5],[w10,w20,w0,w1,w3,w53,w5],[w10,w0,w39,w3,w53,w5],[w23,w10,w0,w84,w3,w5],[w23,w10,w0,w49,w3,w4],[w15,w46,w0,w3,w4,w5],[w17,w15,w6,w1,w7,w5],[w17,w15,w20,w1,w7,w4,w5],[w17,w6,w0,w61,w1,w3,w5],[w17,w15,w12,w6,w0,w3,w5],[w17,w15,w6,w0,w1,w13,w5],[w17,w15,w0,w1,w50,w4,w5],[w15,w90,w0,w3,w4,w5],[w15,w0,w1,w112,w4,w5],[w15,w12,w2,w6,w3,w7,w5],[w15,w2,w6,w1,w13,w7,w5],[w8,w15,w12,w2,w6,w3,w5],[w8,w15,w2,w6,w1,w13,w5],[w15,w12,w2,w0,w61,w3,w5],[w15,w2,w0,w61,w1,w13,w5],[w37,w0,w61,w1,w3,w5],[w10,w6,w0,w61,w1,w3,w5],[w2,w0,w61,w190,w3,w5],[w12,w2,w0,w61,w3,w5],[w2,w0,w61,w1,w13,w5],[w149,w2,w0,w61,w1,w5],[w2,w6,w0,w403,w1,w3,w5],[w148,w2,w6,w0,w1,w3,w5],[w305,w2,w6,w0,w1,w3,w5],[w148,w12,w2,w6,w0,w3,w5],[w25,w15,w12,w6,w0,w3,w5],[w2,w6,w0,w1,w13,w195,w5],[w78,w15,w6,w0,w1,w13,w5],[w219,w10,w0,w3,w4,w5],[w10,w0,w41,w39,w3,w4,w5],[w12,w2,w0,w41,w3,w4,w5],[w2,w0,w41,w1,w13,w4,w5],[w37,w6,w0,w41,w1,w3,w5],[w12,w2,w6,w0,w41,w3,w5],[w2,w6,w0,w41,w1,w13,w5],[w222,w2,w0,w41,w3,w4,w5],[w321,w0,w121,w41,w1,w3,w5],[w222,w2,w0,w121,w41,w3,w5],[w2,w0,w121,w41,w1,w465,w5],[w202,w2,w0,w251,w1,w3,w5],[w14,w2,w41,w1,w3,w4,w5],[w46,w10,w47,w0,w3,w4,w5],[w46,w10,w0,w3,w4,w5],[w10,w47,w6,w0,w1,w3,w5],[w10,w47,w0,w39,w3,w4,w5],[w46,w2,w0,w3,w4,w5],[w131,w46,w47,w0,w3,w4,w5],[w46,w2,w6,w0,w1,w3,w5],[w131,w46,w0,w3,w4,w5],[w46,w2,w0,w7,w4,w5],[w46,w2,w6,w0,w3,w5],[w9,w46,w2,w0,w3,w5],[w2,w47,w6,w1,w7,w5],[w2,w47,w0,w1,w66,w4,w5],[w17,w12,w2,w0,w7,w4,w5],[w78,w2,w6,w0,w1,w7,w5],[w17,w37,w6,w0,w1,w7,w5],[w17,w12,w2,w6,w0,w7,w5],[w37,w0,w108,w1,w3,w5],[w10,w6,w0,w108,w1,w3,w5],[w2,w0,w108,w1,w13,w5],[w2,w378,w6,w0,w1,w3,w5],[w170,w12,w2,w6,w0,w3,w5],[w220,w12,w2,w6,w0,w3,w5],[w17,w25,w12,w6,w0,w3,w5],[w10,w0,w252,w1,w3,w4,w5],[w228,w10,w0,w1,w3,w4,w5],[w207,w2,w48,w0,w1,w3,w5],[w17,w10,w48,w0,w1,w3,w5],[w216,w10,w0,w3,w4,w5],[w10,w236,w0,w3,w4,w5],[w107,w0,w74,w1,w3,w4,w5],[w90,w10,w0,w3,w4,w5],[w10,w0,w1,w112,w4,w5],[w23,w10,w107,w0,w3,w4,w5],[w25,w90,w0,w3,w4,w5],[w90,w2,w0,w3,w449,w4,w5],[w90,w2,w0,w3,w7,w4,w5],[w23,w2,w0,w1,w112,w4,w5],[w23,w10,w0,w3,w4,w58],[w2,w6,w0,w1,w3,w7,w58],[w59,w14,w10,w0,w1,w3,w5],[w12,w92,w2,w6,w0,w3,w5],[w92,w2,w6,w0,w1,w13,w5],[w2,w0,w124,w3,w56,w5],[w25,w12,w0,w3,w7,w4,w5],[w68,w12,w0,w3,w7,w4,w5],[w57,w12,w2,w0,w7,w4,w5],[w9,w12,w2,w0,w3,w7,w5],[w40,w12,w2,w0,w3,w7,w5],[w2,w6,w0,w1,w3,w7,w22],[w118,w2,w6,w0,w1,w7,w5],[w2,w6,w0,w1,w3,w7,w97],[w80,w0,w138,w1,w3,w5],[w2,w6,w0,w94,w1,w3,w7],[w78,w37,w6,w0,w1,w7,w5],[w37,w6,w0,w94,w1,w3,w7],[w25,w12,w6,w0,w3,w7,w5],[w68,w12,w6,w0,w3,w7,w5],[w201,w12,w2,w6,w3,w7,w5],[w57,w12,w2,w6,w0,w7,w5],[w218,w12,w2,w6,w0,w3,w5],[w12,w80,w2,w0,w3,w7,w5],[w12,w80,w2,w0,w3,w5],[w153,w2,w6,w0,w1,w7,w5],[w80,w2,w0,w1,w13,w7,w5],[w80,w2,w0,w1,w13,w5],[w2,w6,w0,w184,w1,w3,w7],[w2,w0,w1,w3,w162,w166],[w2,w0,w1,w3,w162,w22,w5],[w2,w0,w1,w3,w162,w22],[w294,w2,w0,w1,w3,w5],[w40,w10,w20,w0,w1,w3,w5],[w40,w18,w20,w0,w1,w3,w5],[w40,w2,w20,w0,w39,w1,w3],[w69,w0,w1,w7,w4,w5],[w10,w16,w0,w1,w7,w4,w5],[w18,w16,w0,w1,w7,w4,w5],[w28,w2,w0,w1,w7,w4,w5],[w28,w2,w0,w7,w4,w5],[w23,w2,w16,w1,w7,w4,w5],[w16,w139,w1,w7,w4,w5],[w69,w16,w1,w7,w4,w5],[w10,w16,w1,w7,w4,w5],[w18,w16,w1,w7,w4,w5],[w2,w16,w191,w7,w4,w5],[w28,w2,w16,w1,w7,w4,w5],[w28,w2,w16,w7,w4,w5],[w2,w16,w1,w7,w27,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 97) (nx := stop_x_5) (decHints stop_P 1008 [15948853616648004354,17802477612939092002,176185876831879777,5976751712013152501,8210238177595957887,64223865882698229,16159056753663952960,12818370555870886097,19140591908814919,9476572763968889979,6567052146995502648,2467975186246418434,1293011508156899163,13669535311912415787,7608654837285666,144678276134215171,13848817364178502848,4524353192198925,14635345680984587777,7652613863516943,6128468562871517211,17510050189659877379,16288959285955330224,2391131155553321475,1946768144217080560,994372062555519007,4899991161952645922,151722716276253696,4418061037264285970,3110654793216277688,1955113873961442048,17294042862305892529,1710444531670694080,10213522231395033585,8878276086664493870,3868842060797818175,3736672621943805171,12805954019624739611,3772665510910631485,12836158498762591794,2323208834120401143,15785466356078604338,12743780512346480130,221485772871583229,6421881283209393023,6182053450475239711,306245754639614171,13042514348809143680,4908362052466054481,38390483035826987,387163333519671323,6193997608831333042,5800786282862982267,8863113882356922293,6124989983043465224,2457655328525462315,17478773757948497152,3732083086096577890,17466631106349903675,1153529972403612530,2311949981431582244,3672036922003307954,3673265217706350399,3734428859178637375,4542543736307938291,17586368776268350904,13380257921118477156,8642445288452763657,2306441152162824674,13381006600821709582,1018570952460893993,193702209730060547,14092587286282795,2499533162292032178,18208532681873621162,2539510880547659653,10804737090239213327,2832618128669014450,14535173827792649759,11183347418785622516,2572464905355742259,13519580828369331699,3743109401413888818,12908144405011182050,11178544652212122163,12736939177521851231,11178544727191199945,3101905009360645279,12746202042517396275,3615022378594318771,12103845440542866271,16378522686159303579,10430551363807818672,1050342300521214763,34]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w295,w2,w0,w1,w3,w5],[w40,w2,w0,w1,w3,w96,w97],[w40,w2,w0,w1,w3,w457,w97],[w116,w10,w0,w1,w3,w4,w5],[w116,w18,w0,w1,w3,w4,w5],[w116,w2,w0,w39,w1,w3,w4],[w2,w6,w0,w409,w1,w3,w5],[w12,w105,w2,w6,w0,w3,w5],[w105,w2,w6,w0,w1,w13,w5],[w2,w0,w1,w3,w450,w5],[w8,w25,w12,w0,w3,w4,w5],[w8,w68,w12,w0,w3,w4,w5],[w8,w2,w6,w0,w94,w1,w3],[w8,w37,w6,w0,w94,w1,w3],[w224,w12,w2,w6,w0,w3,w5],[w8,w25,w12,w6,w0,w3,w5],[w8,w68,w12,w6,w0,w3,w5],[w8,w2,w0,w1,w45,w22],[w37,w0,w1,w3,w22],[w25,w12,w0,w74,w3,w4,w5],[w25,w12,w135,w0,w3,w4,w5],[w25,w12,w0,w3,w478,w5],[w57,w25,w0,w3,w4,w5],[w9,w25,w12,w0,w3,w5],[w68,w12,w11,w0,w3,w4,w5],[w68,w12,w103,w0,w3,w4,w5],[w9,w68,w12,w0,w3,w5],[w12,w2,w0,w3,w22],[w2,w0,w1,w3,w13,w22],[w69,w0,w1,w13,w4,w5],[w10,w16,w0,w1,w13,w4,w5],[w18,w16,w0,w1,w13,w4,w5],[w28,w2,w0,w1,w13,w4,w5],[w28,w2,w0,w13,w4,w5],[w2,w0,w1,w13,w22],[w9,w10,w0,w1,w13,w5],[w9,w18,w0,w1,w13,w5],[w9,w23,w2,w0,w1,w13,w5],[w132,w10,w0,w1,w3,w5],[w132,w18,w0,w1,w3,w5],[w25,w12,w2,w0,w85,w3,w5],[w12,w2,w6,w0,w3,w158,w5],[w57,w25,w2,w6,w0,w3,w5],[w25,w12,w0,w85,w3,w5],[w199,w25,w12,w6,w0,w3,w5],[w25,w12,w6,w0,w74,w3,w5],[w320,w25,w12,w6,w0,w3,w5],[w25,w12,w6,w135,w0,w3,w5],[w25,w12,w6,w0,w3,w158,w5],[w170,w25,w12,w6,w0,w3,w5],[w57,w25,w6,w0,w3,w5],[w12,w365,w2,w6,w0,w3,w5],[w12,w2,w6,w0,w3,w444,w5],[w12,w363,w2,w6,w0,w3,w5],[w78,w2,w0,w108,w1,w13,w5],[w69,w2,w6,w0,w1,w13,w5],[w69,w6,w0,w1,w13,w5],[w28,w2,w6,w0,w13,w5],[w366,w2,w6,w0,w1,w13,w5],[w34,w2,w0,w1,w3,w45,w27],[w9,w2,w0,w73,w1,w3,w27],[w14,w82,w2,w0,w1,w3,w22],[w2,w20,w0,w1,w3,w45,w22],[w34,w2,w0,w1,w3,w45,w22],[w2,w244,w0,w1,w3,w45,w22],[w14,w2,w0,w1,w3,w45,w22],[w2,w0,w1,w45,w22,w142],[w173,w2,w0,w1,w3,w22],[w9,w2,w0,w73,w1,w3,w22],[w9,w225,w2,w0,w3,w22],[w9,w2,w0,w1,w460,w22],[w9,w14,w172,w2,w0,w1,w3],[w9,w173,w2,w20,w0,w1,w3],[w9,w10,w72,w0,w1,w3,w5],[w9,w18,w72,w0,w1,w3,w5],[w9,w23,w2,w72,w1,w3,w5],[w23,w10,w0,w3,w50,w4,w5],[w35,w10,w0,w50,w4,w5],[w204,w10,w0,w3,w4,w5],[w35,w23,w2,w0,w50,w4,w5],[w10,w0,w261,w3,w4,w5],[w23,w10,w0,w3,w77,w5],[w35,w10,w2,w48,w0,w3,w5],[w207,w10,w48,w0,w1,w3,w5],[w23,w10,w48,w0,w3,w5],[w35,w10,w48,w0,w3,w5],[w14,w103,w34,w2,w1,w3,w4],[w14,w118,w2,w0,w1,w3,w5],[w0,w139,w191,w3,w4,w5],[w28,w0,w139,w3,w4,w5],[w16,w0,w257,w1,w3,w4,w5],[w101,w16,w0,w1,w3,w4,w5],[w69,w28,w0,w3,w4,w5],[w69,w0,w1,w3,w27,w5],[w16,w0,w109,w1,w3,w4,w5],[w0,w109,w1,w3,w4,w5],[w28,w10,w16,w0,w3,w4,w5],[w28,w10,w0,w3,w4,w5],[w23,w10,w16,w0,w3,w4,w5],[w10,w16,w0,w39,w3,w4,w5],[w10,w16,w0,w1,w3,w27,w5],[w28,w18,w16,w0,w3,w4,w5],[w28,w18,w0,w3,w4,w5],[w18,w16,w0,w1,w3,w27,w5],[w133,w2,w16,w0,w1,w3,w27],[w102,w28,w16,w0,w3,w4,w5],[w101,w28,w16,w0,w3,w4,w5],[w102,w28,w0,w3,w4,w5],[w101,w28,w0,w3,w4,w5],[w28,w2,w0,w254,w3,w5],[w28,w2,w0,w3,w27,w5],[w2,w16,w0,w1,w66,w4,w5],[w2,w16,w0,w39,w1,w3,w27],[w14,w2,w16,w1,w3,w5],[w117,w10,w0,w39,w3,w4,w5],[w14,w10,w0,w1,w3,w43,w5],[w14,w18,w0,w1,w3,w43,w5],[w14,w133,w2,w0,w1,w3,w43],[w14,w2,w0,w419,w1,w3,w5],[w14,w2,w0,w39,w1,w3,w43],[w14,w54,w2,w0,w1,w3,w43],[w10,w238,w0,w3,w4,w5],[w14,w2,w0,w73,w1,w3,w4],[w226,w10,w0,w3,w4,w5],[w23,w10,w72,w0,w3,w4,w5],[w14,w311,w2,w0,w1,w3,w4],[w14,w10,w0,w157,w3,w4,w5],[w10,w0,w157,w3,w4,w5],[w14,w2,w74,w1,w3,w4,w5],[w14,w10,w74,w1,w3,w4,w5],[w14,w104,w10,w1,w3,w4,w5],[w144,w14,w10,w0,w1,w3,w5],[w14,w23,w10,w0,w3,w4,w5],[w14,w35,w10,w0,w3,w4,w5],[w14,w10,w0,w39,w3,w4],[w14,w348,w2,w0,w1,w3,w4],[w14,w2,w0,w401,w1,w3,w4],[w14,w2,w0,w1,w3,w453,w4],[w14,w2,w0,w1,w263,w3,w4],[w14,w2,w0,w1,w265,w3,w4],[w14,w2,w0,w1,w3,w66,w4],[w23,w10,w0,w3,w4,w114,w5],[w10,w182,w0,w1,w3,w4,w5],[w18,w182,w0,w1,w3,w4,w5],[w327,w2,w0,w3,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 97) (nx := stop_x_5) (decHints stop_P 1017 [17301903067307393536,5918488711302939077,17946278676171528987,12761427978035525791,6034261847838994995,6583701775939920467,1132646532118589528,1945585116681804548,123935911398037589,17055138159722724126,6182127338557655888,367903195003165467,14651646711020236805,16202839564002537216,6124985519145092432,4458596974357241936,3108856096079165231,4550289654830731555,14795113276662562339,2369650749820702240,3728522635011477536,6025259046657014590,9079790240803238739,9173837947650633954,3099235970624213548,1009307647967175136,360529884539265604,634826522505512128,4542337517921212912,24025793740160852,18289119977862658037,5886450298531142788,1125038506086871472,3102399982554779082,17725499222215564059,15868699983453167365,12744997489602521072,18401531601530204915,4548174607570493344,17440799845017034999,4276432208254595912,18362085192244535663,2251271115937620720,3696413179099491902,2500258354607030681,2500108657559153450,12759457110396447291,153423802661024691,16151298055040292126,3316060245035189554,5908763325666372435,6143669343140417483,6070855274684164864,12989988467792105477,22764691224483253,4746868791944937557,6053079083080041499,1028426003320529947,6582855646550753499,12804631195679415074,4482133526345620273,13398222848746828603,12804211684787992603,1950537901403746748,16222558611026620897,12789367192846397872,2403521086853854641,11226659841405330418,6071075505832681421,11211132799032275381,5009605537391647693,14347906324592966239,652771530919489728,13608947568241569548,1950535599530835161,1986353229079203787,12791064338912317211,1122795594498124556,3451429541719810292,16266071378296259316,1138226651075770501,13334907399770712569,4824533361746555105,14654204873465728971,12948900831604832527,12968029038373977660,917677813097740747,5112680570227198988,4280376653604175167,5712518436427132219,17757610804384710411,12875797612553229049,4908366509553438722,10330331532169849643,14627915662528132359,17295453330265035845,18208184066807476311,6381331229576974106,13042673195905929300,17304504187847968181,11022717319291973494,13038167937425732064,688769452438516192,6569619292266822287,4376567325172747089,30]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 295 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w15,w29,w6,w0,w1,w3,w5],[w8,w2,w0,w1,w126,w4,w5],[w2,w6,w0,w1,w3,w126,w5],[w2,w20,w0,w1,w3,w126,w4,w5],[w146,w2,w0,w1,w7,w4,w5],[w146,w2,w6,w0,w1,w3,w5],[w2,w0,w1,w3,w454,w4,w5],[w9,w180,w2,w0,w1,w3,w5],[w29,w2,w6,w1,w3,w7,w5],[w29,w2,w20,w1,w3,w7,w4,w5],[w29,w2,w0,w1,w3,w56,w5],[w8,w29,w2,w6,w1,w3,w5],[w12,w29,w2,w0,w3,w4,w5],[w29,w2,w0,w1,w13,w4,w5],[w37,w29,w6,w0,w1,w3,w5],[w12,w29,w2,w6,w0,w3,w5],[w29,w2,w6,w0,w1,w3,w13,w5],[w29,w2,w6,w0,w1,w13,w5],[w149,w29,w2,w6,w0,w1,w5],[w29,w2,w0,w1,w3,w50,w4,w5],[w29,w2,w48,w0,w1,w3,w5],[w2,w0,w1,w3,w4,w477,w5],[w2,w0,w1,w95,w7,w4,w5],[w2,w6,w0,w1,w3,w95,w5],[w2,w20,w0,w1,w3,w95,w4,w5],[w2,w0,w124,w3,w4,w5],[w2,w0,w1,w3,w275,w4],[w99,w2,w6,w0,w1,w3,w5],[w99,w2,w20,w0,w1,w3,w4,w5],[w2,w0,w1,w3,w53,w197],[w2,w0,w49,w1,w3,w53,w5],[w2,w0,w49,w1,w3,w53],[w15,w2,w20,w0,w1,w3,w53,w5],[w10,w0,w1,w3,w53,w5],[w2,w24,w0,w1,w3,w53,w5],[w23,w2,w0,w1,w3,w53,w5],[w2,w0,w1,w3,w7,w53,w5],[w8,w2,w0,w1,w3,w53,w5],[w2,w20,w0,w1,w3,w53,w5],[w34,w2,w0,w1,w3,w53,w5],[w2,w0,w39,w1,w3,w53,w5],[w54,w2,w0,w1,w3,w53,w5],[w2,w0,w84,w49,w1,w3],[w10,w0,w84,w1,w3,w5],[w2,w24,w0,w84,w1,w3,w5],[w23,w2,w0,w84,w1,w3,w5],[w2,w0,w84,w1,w3,w7,w5],[w8,w2,w0,w84,w1,w3,w5],[w15,w2,w6,w0,w1,w3,w197],[w15,w2,w6,w0,w49,w1,w3],[w2,w0,w49,w1,w3,w7,w4,w5],[w8,w2,w0,w49,w1,w3,w4,w5],[w9,w2,w0,w49,w1,w3,w5],[w2,w0,w1,w3,w276,w4,w5],[w10,w0,w49,w1,w3,w4],[w2,w24,w0,w49,w1,w3,w4],[w23,w2,w0,w49,w1,w3,w4],[w2,w0,w49,w1,w3,w7,w4],[w8,w2,w0,w49,w1,w3,w4],[w2,w6,w0,w49,w1,w3],[w9,w2,w0,w49,w1,w3],[w2,w0,w49,w1,w3,w276,w4],[w15,w47,w0,w1,w3,w4,w5],[w17,w15,w0,w1,w7,w4,w5],[w17,w15,w6,w0,w1,w3,w5],[w17,w15,w20,w0,w1,w3,w4,w5],[w15,w107,w0,w1,w3,w4,w5],[w59,w15,w6,w0,w1,w3,w5],[w59,w15,w0,w1,w3,w27,w5],[w15,w2,w6,w1,w3,w7,w5],[w15,w2,w20,w1,w3,w7,w4,w5],[w15,w2,w0,w1,w3,w56,w5],[w8,w15,w2,w6,w1,w3,w5],[w8,w15,w2,w20,w1,w3,w4,w5],[w15,w12,w2,w0,w3,w4,w5],[w15,w2,w0,w1,w13,w4,w5],[w15,w2,w6,w0,w61,w1,w3,w5],[w2,w6,w0,w61,w1,w3,w5],[w15,w37,w6,w0,w1,w3,w5],[w15,w12,w2,w6,w0,w3,w5],[w15,w2,w6,w0,w1,w3,w13,w5],[w15,w2,w6,w0,w1,w13,w5],[w15,w149,w2,w6,w0,w1,w5],[w9,w15,w2,w20,w0,w1,w3,w5],[w15,w2,w0,w1,w3,w50,w4,w5],[w15,w2,w48,w0,w1,w3,w5],[w2,w0,w1,w3,w4,w476,w5],[w14,w15,w2,w0,w1,w3,w4,w5],[w17,w2,w41,w1,w7,w4,w5],[w17,w2,w0,w121,w1,w3,w5],[w10,w0,w41,w1,w3,w4,w5],[w2,w6,w0,w41,w1,w3,w4,w5],[w2,w6,w0,w41,w1,w3,w5],[w9,w2,w0,w41,w1,w3,w5],[w2,w20,w0,w41,w1,w3,w4,w5],[w2,w379,w0,w1,w3,w4,w5],[w219,w2,w0,w1,w3,w4,w5],[w2,w0,w121,w41,w1,w3,w4,w5],[w2,w0,w121,w41,w1,w3,w5],[w202,w2,w0,w41,w1,w3,w5],[w2,w0,w251,w41,w1,w3,w4,w5],[w2,w0,w41,w39,w1,w3,w4,w5],[w2,w0,w41,w1,w3,w27,w4,w5],[w17,w46,w2,w0,w3,w4,w5],[w17,w2,w47,w1,w7,w4,w5],[w10,w47,w0,w1,w3,w4,w5],[w2,w372,w0,w1,w3,w4,w5],[w2,w47,w0,w433,w3,w4,w5],[w46,w2,w47,w0,w1,w3,w4,w5],[w46,w2,w47,w0,w3,w4,w5],[w46,w2,w0,w1,w3,w4,w5],[w46,w2,w0,w3,w4,w5],[w2,w47,w0,w1,w7,w4,w5],[w2,w47,w6,w0,w1,w3,w5],[w9,w2,w47,w0,w1,w3,w5],[w2,w47,w0,w39,w1,w3,w4,w5],[w2,w0,w391,w1,w3,w4,w5],[w2,w382,w0,w1,w3,w4,w5],[w2,w0,w1,w3,w463,w4,w5],[w298,w2,w0,w1,w3,w4,w5],[w9,w2,w0,w1,w3,w194,w5],[w17,w92,w0,w1,w7,w4,w5],[w17,w2,w6,w0,w1,w7,w4,w5],[w17,w2,w6,w0,w1,w7,w5],[w9,w17,w2,w0,w1,w7,w5],[w17,w2,w20,w0,w1,w7,w4,w5],[w17,w2,w0,w1,w56,w7,w5],[w40,w17,w2,w0,w1,w7,w5],[w17,w2,w0,w1,w7,w27,w4,w5],[w2,w0,w108,w1,w3,w4,w5],[w17,w12,w2,w0,w3,w4,w5],[w17,w2,w0,w1,w13,w4,w5],[w2,w6,w0,w108,w1,w3,w5],[w78,w2,w6,w0,w1,w3,w5],[w17,w37,w6,w0,w1,w3,w5],[w17,w12,w2,w6,w0,w3,w5],[w17,w2,w6,w0,w1,w13,w5],[w9,w17,w2,w20,w0,w1,w3,w5],[w336,w2,w0,w1,w3,w4,w5],[w2,w0,w252,w1,w3,w4,w5],[w17,w2,w0,w1,w50,w4,w5],[w228,w2,w0,w1,w3,w4,w5],[w17,w2,w48,w0,w1,w3,w5],[w2,w0,w1,w3,w4,w472,w5],[w14,w17,w2,w0,w1,w3,w4,w5],[w10,w0,w185,w1,w3,w4,w5],[w9,w2,w0,w185,w1,w3,w5],[w2,w0,w404,w1,w3,w4,w5],[w216,w2,w0,w1,w3,w4,w5],[w2,w0,w1,w3,w466,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 295) (nx := stop_x_6) (decHints stop_P 3862 [1445966710959182048,4687720421705007360,2598859714497552914,16231575744640336450,4622680985909133568,1316218438074516000,1017938877312148481,4765971973069241124,1951486973294219842,3535801877943918625,519939544794153486,16145912675427326210,2314938514074230800,12836422505381888256,17703652489410383396,16151107122772320097,9051042786583584,2598893657778040833,4445654394690741006,216647888119607822,3459747518877856526,15173247210416374272,1504237597386505742,3317675258517918432,4467902891756204369,3466370038538130210,3459712313309607136,4704914774144709088,3833935684444484161,3882363679931601119,17294400920812588528,5930679962108682753,3674972488936066482,4846791580331557185,76618437084857312,4468101019420459358,2603715145138052609,4765952041808962574,15064558406368112050,2603275130014527987,11534039518979752706,16250923726138255618,17429215267516613769,1772590732220339218,10223191907917488670,16149380592123651204,1243417858429292591,1918817184769577301,1090418327648550913,16214933042909527852,16258309271975485830,2198285612706644913,4467885298748891617,578713526875325364,2450107791017312770,72359822566101248,9287253662698049560,9259416299516077188,15879148998784720928,6858570884205052848,10185827280560922147,1290374717874889307,4908501450861175326,4277014131109966514,2886315879769081920,4252835385102836875,10053239631733818372,16303628854430540216,2468680989227999808,73099939938323236,2382444384582574608,16299129732841257136,12718230347817360896,296678680172702476,409968595103857438,12685016171913683083,6122694286783032837,12718414876171256032,1954008084871447042,1162063978213425888,9022794784440352,5208463553534742018,1161385416318648802,16235477825406230558,23927444368189440,9224465080278647041,4072151333621337608,261247790183616771,16231047892574635059,4632517677954629696,2934192485020596296,16303279415856604174,4934673198932362242,1225578332761097256,12745753881754679344,39929924708213303,1243239930048221617,3300507067368084480,11533729094797689102,1215989500469162321,13853073699835543808,16174397097833333000,3764447635626262801,16149943793062827008,5136124486199805264,2801276216488071200,135422453712032224,2171719283023085585,2314990980551467344,72356665768157664,8897745348093667329,1153233029460660482,1441794762268233796,4936759070590764046,4616209487179909304,2895537493147533856,2377973326313454459,9777445642048638993,2468670923406985400,215611472935256715,2689315292512929093,1188405004287873025,4611968708896690912,361697416409362573,145369152063005186,3548282731806982670,7852041566309921197,12835594161295066915,1019856419046043172,10516542718912658212,15785480705905409826,271481584273666529,6192926543088524048,7131223687161980287,72480907021345778,16169596149819301904,1215992652941492771,1153977104505770208,76000596818133275,79679271471222273,1018059973901660161,2323859929374765611,12970412140453438018,10394971075006919669,135771153798014527,16150436717111819266,155567705720750112,2171810527953817859,8500068470704775899,17415666310386399522,3318342592560307008,16154441557471174683,5912665560261198257,16175806180807029746,144151335088988194,1158566123231379982,271025387841515953,42203885715097072,46709109390640255,17438124616979009483,14940051790903107719,72372066006535975,1162246579039504479,1009087863986577568,273019041594097153,2301889990156551807,12724905219232367810,16148506794950594049,1085918033573016561,6336575993403086012,8642461730099950096,1005803072980560368,990875210229959497,17295107756696747530,4478899099204067525,145190862644047904,16150154615023873546,1353625103245639712,288307543980291863,10036470073692250172,12683738402816827456,4259843938242478344,16285327449183596800,1288047179567533570,2598049472982528016,2603716386415067771,1951485668131668260,162444051222631648,9321081529516089630,5790259141490002052,1480416686651736545,17582352092225884033,6570211287471546853,10034499432211807359,1445835808885199963,2454814744492737012,153162330985270772,4071271725989400740,8574872393370321681,2886315879743992896,4645196951234806272,1243477881483744760,4688266069429685496,12974329866040122783,6596638751644651032,293878172280169556,16303510154686580449,17311994228975601905,5116564169004467383,10211919920425601487,9345949456672196827,12819738075332148099,2964509992796274103,10533277109268390578,2168502509781635346,8280979478107779816,6619025325941654048,3465564933664076002,2562408427728077105,16359167321314627075,1024713504822887298,12913949746027247864,12762699637362208311,13597356680508095880,5545016600741759223,14977615804042170168,18104385716639740724,4688314287001583027,535929524585640724,9461202900059482173,13293248441853787571,10342793125975262087,8880456592193863093,13597241503674840527,7852110602843520959,10356089032688565123,17536163397630800859,12969029590821319528,1960701344196800945,5022679224467857843,17529384237871981346,1382687760234701971,3679723679884309267,4674791839502381909,15799501734231947778,3471733322962712895,5994592030396842209,2322770138616247067,2952179584684014082,2850564918686527680,1157427476144591840,72372062454827008,6773944369009262990,5035112348642189880,4746954821633115136,3757471276747382800,1233433244356402690,6128748196024815632,2484630338158993920,3664562459408220708,12838161078047454128,13348473257170295620,4774558823400621493,4565280305615059231,2644778799209319979,4766000559869862990,5299720753617453058,4629705445097425166,2604309994312844724,2472000385567106126,16145565446259871268,205791274392883218,89510752019841457,3582700571616564507,16148530576134092768,5701592319875917040,558487998000603945,144680478251688542,8002248791724670782,18280357247120890628,6156380949572681939,5850528863507844533,1157792384085262769,85007878009655776,1377643062117003280,89510146784369429,5505357379642474302,5710004822057366240,12817328471510358795,986293492944674305,16085749389230738751,6339907917142383248,2368930653930164447,3103737294951031808,12538505704750784002,1661721738737762321,15807086828403404823,56632584296390672,1011340442514360670,9856997984032698402,18087652419293602043,8013103501992267696,10016480059093529943,160807978176614880,2513035098491991089,2958886786801079520,135390166834073345,5225442275277930768,8070979879751036152,292751765883855367,72342642933118000,10539605395154985864,16433636171730456611,8133572263219073584,2604285710748845063,4793034734368198674,8177635692548]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w306,w2,w0,w1,w3,w4,w5],[w341,w2,w0,w1,w3,w4,w5],[w2,w236,w0,w1,w3,w4,w5],[w2,w0,w1,w3,w451,w4,w5],[w297,w2,w0,w1,w3,w4,w5],[w230,w10,w0,w1,w3,w4,w5],[w2,w0,w1,w273,w7,w4,w5],[w345,w2,w0,w1,w3,w4,w5],[w2,w368,w0,w1,w3,w4,w5],[w93,w2,w0,w1,w3,w22],[w10,w0,w248,w1,w3,w4,w5],[w2,w376,w0,w1,w3,w4,w5],[w304,w2,w0,w1,w3,w4,w5],[w10,w107,w0,w1,w3,w4,w5],[w90,w2,w0,w1,w3,w4,w5],[w90,w2,w0,w3,w4,w5],[w2,w0,w1,w3,w112,w4,w5],[w2,w0,w1,w112,w4,w5],[w23,w2,w107,w0,w1,w3,w4,w5],[w2,w107,w0,w1,w3,w7,w4,w5],[w2,w0,w1,w3,w7,w4,w58,w5],[w2,w0,w1,w3,w4,w279,w5],[w200,w2,w0,w1,w3,w4,w5],[w2,w0,w1,w3,w4,w281,w5],[w10,w0,w1,w3,w4,w58],[w2,w24,w0,w1,w3,w4,w58],[w23,w2,w0,w1,w3,w4,w58],[w2,w0,w1,w3,w7,w4,w58],[w8,w2,w0,w1,w3,w4,w58],[w2,w6,w0,w1,w3,w58],[w2,w0,w1,w3,w4,w58,w279],[w200,w2,w0,w1,w3,w4,w58],[w2,w0,w1,w3,w4,w58,w281],[w59,w2,w6,w0,w1,w3,w7,w5],[w59,w2,w0,w1,w3,w7,w27,w5],[w59,w14,w2,w0,w1,w3,w5],[w106,w2,w6,w0,w1,w3,w7,w5],[w8,w106,w2,w6,w0,w1,w3,w5],[w92,w2,w0,w1,w3,w56,w5],[w92,w2,w6,w0,w1,w3,w5],[w92,w2,w20,w0,w1,w3,w4,w5],[w2,w0,w124,w3,w7,w4,w5],[w2,w0,w1,w3,w7,w469,w5],[w2,w0,w1,w3,w7,w462,w5],[w2,w0,w1,w3,w7,w275,w4],[w99,w2,w0,w1,w3,w56,w5],[w105,w2,w0,w1,w7,w4,w5],[w8,w2,w6,w0,w1,w7,w5],[w9,w8,w2,w0,w1,w7,w5],[w8,w2,w0,w1,w56,w7,w5],[w40,w8,w2,w0,w1,w7,w5],[w37,w0,w1,w3,w7,w4,w5],[w12,w2,w0,w3,w7,w4,w5],[w2,w0,w1,w13,w7,w4,w5],[w9,w2,w6,w0,w1,w3,w7,w5],[w9,w2,w6,w1,w3,w7,w5],[w2,w6,w0,w1,w7,w43,w5],[w40,w2,w6,w0,w1,w3,w7,w5],[w6,w0,w138,w1,w3,w7,w5],[w37,w2,w6,w0,w1,w3,w7,w5],[w37,w6,w0,w1,w3,w7,w5],[w12,w2,w6,w0,w3,w7,w5],[w2,w6,w0,w1,w13,w7,w5],[w80,w2,w6,w0,w1,w3,w7,w5],[w80,w2,w6,w0,w1,w3,w5],[w2,w6,w20,w0,w1,w3,w7,w5],[w2,w6,w0,w1,w3,w96,w7,w5],[w100,w2,w0,w1,w7,w4,w5],[w2,w0,w1,w3,w7,w4,w278,w5],[w2,w0,w1,w3,w7,w4,w22,w5],[w2,w0,w1,w3,w7,w4,w22],[w9,w2,w0,w1,w3,w7,w27,w5],[w9,w2,w0,w1,w3,w162,w5],[w9,w2,w0,w1,w3,w7,w166],[w9,w2,w0,w1,w3,w7,w22,w5],[w9,w2,w0,w1,w3,w7,w22],[w9,w2,w20,w0,w1,w3,w7,w5],[w9,w2,w0,w1,w3,w96,w7,w5],[w9,w2,w0,w1,w3,w96,w5],[w9,w145,w2,w0,w1,w3,w5],[w2,w0,w1,w125,w7,w4,w5],[w2,w20,w0,w1,w3,w56,w7,w5],[w40,w2,w20,w0,w1,w3,w7,w5],[w40,w2,w20,w0,w1,w3,w5],[w2,w0,w1,w65,w7,w4,w5],[w2,w0,w1,w3,w7,w77,w5],[w2,w48,w0,w1,w3,w7,w5],[w40,w34,w2,w0,w1,w3,w5],[w34,w2,w0,w1,w3,w7,w27,w4],[w118,w2,w0,w1,w7,w4,w5],[w2,w16,w0,w1,w7,w4,w5],[w2,w16,w1,w7,w4,w5],[w2,w0,w1,w56,w7,w43,w5],[w2,w0,w1,w7,w27,w43,w5],[w2,w0,w1,w3,w56,w282,w5],[w40,w2,w0,w1,w3,w56,w5],[w2,w0,w1,w56,w13,w7,w5],[w2,w0,w1,w3,w7,w4,w97,w5],[w2,w0,w1,w3,w7,w4,w97],[w40,w205,w2,w0,w1,w3,w5],[w40,w2,w0,w1,w3,w96,w4,w5],[w40,w2,w0,w1,w3,w7,w27,w5],[w40,w2,w0,w1,w3,w7,w487],[w40,w2,w0,w1,w3,w7,w97,w5],[w40,w2,w0,w1,w3,w7,w97],[w40,w2,w0,w1,w3,w96,w5],[w40,w145,w2,w0,w1,w3,w5],[w2,w0,w1,w3,w7,w470,w5],[w2,w0,w1,w3,w458,w7,w5],[w14,w2,w0,w1,w3,w7,w4,w5],[w2,w0,w1,w7,w4,w114,w5],[w2,w0,w1,w3,w4,w486,w5],[w116,w2,w0,w1,w3,w7,w4,w5],[w116,w2,w0,w1,w3,w4,w5],[w105,w2,w6,w0,w1,w3,w5],[w105,w2,w20,w0,w1,w3,w4,w5],[w8,w362,w0,w1,w3,w4,w5],[w8,w2,w0,w413,w3,w4,w5],[w8,w2,w0,w1,w13,w4,w5],[w208,w2,w0,w1,w3,w51,w5],[w8,w2,w0,w1,w45,w4,w5],[w8,w2,w0,w1,w3,w4,w483],[w143,w2,w0,w1,w3,w75,w5],[w8,w2,w0,w1,w50,w4,w5],[w9,w171,w2,w0,w1,w3,w5],[w9,w2,w0,w1,w3,w193,w5],[w8,w37,w0,w1,w3,w4,w5],[w8,w12,w2,w0,w3,w4,w5],[w9,w8,w2,w6,w1,w3,w5],[w8,w6,w0,w138,w1,w3,w5],[w8,w37,w2,w6,w0,w1,w3,w5],[w8,w37,w6,w0,w1,w3,w5],[w8,w12,w2,w6,w0,w3,w5],[w8,w2,w6,w0,w1,w13,w5],[w8,w2,w0,w1,w3,w4,w22],[w9,w8,w2,w0,w1,w45,w5],[w9,w8,w2,w0,w1,w3,w166],[w9,w8,w2,w0,w1,w3,w22],[w8,w2,w0,w1,w3,w77,w5],[w8,w2,w48,w0,w1,w3,w5],[w2,w0,w1,w3,w4,w473,w5],[w283,w2,w0,w1,w3,w4,w5],[w2,w0,w94,w1,w3,w4],[w25,w0,w1,w3,w4,w5],[w0,w396,w1,w3,w4,w5],[w37,w0,w94,w1,w3,w4],[w37,w24,w0,w1,w3,w4,w5],[w37,w23,w0,w1,w3,w4,w5],[w9,w37,w0,w1,w3,w5],[w25,w12,w2,w0,w3,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 295) (nx := stop_x_6) (decHints stop_P 4201 [164578762158116865,81949329467047953,8070749752192459536,10342517649453582343,1946286365390145672,13266288594969972961,3603162424479376775,3641591002930290720,1337699931500120354,76600205796057344,2166849561982797680,368776816496928768,6681108799156126177,1308210020040704336,2344284335280108065,72078004268966656,1170973319672344610,16942022493796827410,3984295148465842,8070749608545564722,5971795052641592071,16308470613737865728,4505102897520129,2369034175861769217,153931700371513376,16152602068061980734,9840946972949414981,72341277704183931,9799850385640435457,2450143954635126784,2378182889849095424,5701096656346626,11022569425276512658,8901278561402893024,14664597823066967560,2233921528882132915,12914902810208734733,16150474503869111815,12869354802476366118,28703713851902343,2971477692305509007,556635195621252610,13616635123039501470,8872684128102579384,72779982373557167,2162921912365220788,91163336263353604,16150913576064648254,5827710908592480306,302922061576151291,184086962785243801,1153220700901744144,1014719364923058177,9803774608105559296,72389655676391648,76604863592772072,1153233025847788880,16220561212275440520,13298513457806630992,12851118824182058627,14919900763962479143,2462106132311159342,12875792511741899307,3133248028200141059,12860908530932125954,16148747561189224994,5917169416813026909,265716449112612901,13105522343672120590,12876451613899993107,12698776581186904098,156269198261423619,9594139637777644290,88747229178888325,648959122977271041,16640022631614267,16186183605549662267,765858922522014641,2450955463464697920,162131924159169088,1243596176664822336,1445677470954099243,2598930203438748164,1287977944990422033,1307209460229423150,16303641502255550994,2603716670479999552,4776429286189896159,10530557376717725986,1234270255973942395,4764826075859817618,2468680989336027362,2468546815764598788,2598053763554017569,4653346669298219922,2689251570579742976,16497442873765918130,2173287270350760480,16303666447475964708,10030840243160236609,4675654804796817475,3696121874800853964,4909563170878337506,3667156069563020099,10057068119692952100,1158031694851584290,8897743881750396448,1234268782767278008,2157261463955220992,13099662562744552466,12898784440543923893,12948755406956436281,2241457935923285683,16297133067926675469,14030034324654588416,41256502993423504,5418843047570424466,16297268066386226989,1019135307846640176,72376637666828875,13086100688125225883,16078478744433472082,12836309589163900048,16072849590651331507,1005344277799251088,15002811984637541321,16326711792315451634,13672575206377079473,1008160103071067982,16550799129349055639,8019540988886471744,17448231513665572883,17448143561816686576,1160277099705216818,16293719036122755792,17361995791277940400,3410121238923644451,2160639163070690131,8859924992311909330,7061290952195846623,2237464242367547199,12649187411510684418,3523155540973903545,17888018438571469315,16221389094565138228,13024056847113437424,17500630463916408500,17358195999758307124,2353697282311130676,12635730878311249074,4760306115596721656,2450004043127472130,12676262960141312001,13096114437660298789,12623223184250811833,11212606185379929642,16216883226157920482,2451276996510347331,2598049361483206180,289272717488767554,17440928472830585147,2530495294024626865,13054626568891313934,194265161041850921,15254239540328600080,12889876094509001630,8939122657999346468,17451043802871637026,72376637784711098,13086100550643098402,2353693897175802194,12876339891946971693,12876321509208101410,12330621734652916153,4621461912590463674,3004546299854495754,12822472845912341534,12817862602739819186,4296472197329541554,17802149069665537520,363418287074304074,3099884283590881886,734613416888511234,12108943102706352,4909561440036929541,16069973915514046859,4257100454846250512,2158372196268901297,12804782212129087411,2158518407943236785,10439983514307476435,4765934444523075044,72376738338848782,6072456150757811234,738591515978506818,16943672104247313442,12989984613815304331,303223709085933128,4251469798421762212,10546095180414730555,2338134696228271140,2500114491354886203,3110737327223267883,12890179488568180978,1022915532666106658,3617007201625915871,3624046547145978779,2572464905400825794,2157845728497413931,12867474757325564772,17580638643312733730,2644472980853199901,4159514901059155122,8944794521209717538,12738363595221573267,14498416720018641586,13889154035575628432,10609138365147709680,2202481272160862095,2316026863003697920,3102462626101346576,4620695460204781042,4756049696830673410,1302141390165289504,2011749083883122914,11435239221030361899,12722716856384799417,14487117624518455988,3718139936986847632,12683178892036999840,2310366549075166130,11181068746307545886,2484898663061213877,12875792511741899307,1306057368995533315,5278858353085391138,257020397417464873,3252358368073790105,2387226846252667106,2963854099673393422,2158415330607170537,12882811588271877076,2500221283426115113,11181063634222715410,4746550683159440155,18008515091526562494,4255410445542544413,10561154128925704850,1349110268474691218,13351279210166894916,2603644638954917445,4765975281189135374,5022112354499895552,11003492418698887198,12700221606422987867,13741096897381400866,12948379078180354819,651062138526841138,16429414314477150256,1445673348582622641,3115342580094732096,14666037066845913387,4805341986490483600,13740693518302577591,2158278317679227571,17298776054400891669,121967931532846365,2427775677707714578,2617118277707608289,2377920579262050340,256706347586500658,3098531734801818290,4107338974727721187,11556112259264704,1009414621543870690,3652630648846449699,1022565850811347492,158385015555766210,1297357860457550110,1310796196547310129,76600343184679168,2531641067022975888,1306801328027988750,10133927606565169,3716106494698270771,361698909947298096,361326021339054123,156218977196975166,8878901782677348395,3325822578475470883,12683204404941304355,16069863830954118705,4157353775547151953,2525991767157848846,148075633255375515,3108099718542635859,12682386153507271219,12746035357273503037,16130561522158743101,12835540485999017872,3463269362671361523,4183478508947972609,16085602194998574512,3641709209209416017,2157228229217440547,17310164270637592629,1095255402458625309,13899017944661167666,3696104012834078772,3797662176231362096,1006377556283887107,3725403978538737434,2454463219695198431,4821359330440019,3616991994350535483,17560346602004099554,1235140454967792925,1018695401724977842,2565699058158149947,2387226876350542755,2157833016764924673,3833162517059789525,2464079363431211931,1163207801680564225,16299129732841775105,12921076933764775984,2583726479245968456,72580126390630579,4627792455832445411,3964029758729825072,1194311761079107600,2175995908707528705,2162257916971718880,1009335585382510081,9295677025318666721,5764855257253613358,1011199816191173125,2162024710754402321,16148533884877480424,75714580586291220,16145932559122432254,9443626275217350188,11529514265621302840,1119145612598805251,178872001319422085,9476429726992097563,80503004464906677,2157241874094874894,1274536359747387877,16292674561513676816,153134070147070465,17416294051408446734,3318342592560307008,16166996359530979355,13249619797787476400,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w25,w12,w0,w3,w4,w5],[w68,w12,w0,w3,w4,w5],[w325,w12,w2,w0,w3,w4,w5],[w57,w12,w2,w0,w3,w4,w5],[w12,w181,w2,w0,w3,w4,w5],[w12,w2,w11,w0,w3,w4,w5],[w12,w103,w2,w0,w3,w4,w5],[w9,w12,w2,w0,w3,w5],[w10,w0,w1,w3,w13,w4,w5],[w18,w0,w1,w3,w13,w4,w5],[w2,w24,w0,w1,w3,w13,w4,w5],[w23,w2,w0,w1,w3,w13,w4,w5],[w9,w2,w0,w1,w3,w13,w5],[w35,w2,w0,w1,w13,w4,w5],[w2,w0,w262,w1,w3,w4,w5],[w57,w2,w0,w1,w3,w4,w5],[w10,w2,w0,w1,w13,w4,w5],[w10,w0,w1,w13,w4,w5],[w18,w0,w1,w13,w4,w5],[w153,w2,w0,w1,w13,w4,w5],[w78,w2,w0,w1,w13,w4,w5],[w2,w24,w0,w1,w13,w4,w5],[w23,w2,w0,w1,w13,w4,w5],[w2,w16,w0,w1,w13,w4,w5],[w9,w2,w0,w1,w13,w5],[w2,w0,w262,w1,w13,w4,w5],[w57,w2,w0,w1,w13,w4,w5],[w233,w2,w6,w0,w1,w3,w5],[w132,w2,w0,w1,w3,w5],[w100,w2,w6,w0,w1,w3,w5],[w82,w2,w6,w0,w1,w3,w5],[w2,w6,w0,w1,w3,w45,w5],[w2,w6,w0,w1,w3,w22],[w118,w2,w6,w0,w1,w3,w5],[w117,w2,w6,w0,w1,w3,w5],[w2,w6,w0,w94,w1,w3],[w288,w37,w6,w0,w1,w3,w5],[w78,w37,w6,w0,w1,w3,w5],[w37,w6,w0,w94,w1,w3],[w25,w12,w2,w6,w0,w3,w5],[w25,w12,w6,w0,w3,w5],[w68,w12,w6,w0,w3,w5],[w201,w12,w2,w6,w0,w3,w5],[w57,w12,w2,w6,w0,w3,w5],[w153,w2,w6,w0,w1,w3,w5],[w78,w2,w6,w0,w1,w3,w13,w5],[w143,w2,w6,w0,w1,w3,w13,w5],[w153,w2,w6,w0,w1,w13,w5],[w78,w2,w6,w0,w1,w13,w5],[w2,w6,w16,w0,w1,w13,w5],[w143,w2,w6,w0,w1,w13,w5],[w2,w6,w0,w1,w3,w50,w5],[w2,w6,w0,w1,w3,w65,w5],[w2,w6,w0,w73,w1,w3,w5],[w2,w72,w6,w0,w1,w3,w5],[w2,w0,w1,w3,w4,w485,w5],[w82,w2,w0,w1,w3,w27,w5],[w2,w20,w0,w1,w3,w45,w4,w5],[w34,w2,w0,w1,w3,w45,w4,w5],[w2,w0,w1,w3,w45,w27,w5],[w2,w0,w1,w3,w4,w142,w5],[w10,w0,w1,w3,w4,w22],[w18,w0,w1,w3,w4,w22],[w2,w24,w0,w1,w3,w4,w22],[w23,w2,w0,w1,w3,w4,w22],[w14,w2,w0,w1,w3,w4,w22],[w2,w0,w156,w1,w3,w22],[w129,w2,w0,w1,w3,w22],[w2,w0,w1,w3,w4,w22,w142],[w9,w2,w0,w1,w3,w125,w5],[w9,w34,w2,w0,w1,w3,w27],[w9,w2,w0,w73,w1,w3,w4,w5],[w9,w54,w2,w0,w1,w3,w27],[w9,w2,w0,w1,w3,w165,w5],[w9,w2,w0,w1,w3,w114,w5],[w82,w2,w0,w1,w3,w22,w5],[w82,w2,w0,w1,w3,w22],[w9,w347,w2,w0,w1,w3,w5],[w9,w82,w2,w20,w0,w1,w3,w5],[w9,w34,w82,w2,w0,w1,w3,w5],[w2,w0,w1,w3,w45,w22,w5],[w2,w0,w1,w3,w45,w22],[w9,w2,w20,w0,w1,w3,w45,w5],[w9,w34,w2,w0,w1,w3,w45,w5],[w9,w172,w2,w0,w1,w3,w5],[w9,w2,w20,w0,w1,w3,w22],[w9,w34,w2,w0,w1,w3,w22],[w9,w2,w0,w1,w3,w142,w5],[w9,w54,w2,w0,w1,w3,w22],[w9,w2,w244,w0,w1,w3,w22],[w9,w14,w2,w0,w1,w3,w22],[w9,w2,w0,w1,w3,w22,w142],[w9,w172,w2,w0,w1,w3,w22],[w9,w2,w20,w0,w1,w3,w50,w5],[w9,w2,w0,w1,w3,w50,w5],[w9,w34,w2,w20,w0,w1,w3],[w9,w54,w2,w20,w0,w1,w3],[w9,w2,w0,w1,w3,w65,w5],[w9,w173,w2,w0,w1,w3,w5],[w9,w2,w0,w73,w1,w3,w5],[w9,w2,w72,w0,w1,w3,w5],[w10,w0,w1,w3,w125,w4,w5],[w18,w0,w1,w3,w125,w4,w5],[w2,w0,w412,w1,w3,w4,w5],[w303,w2,w0,w1,w3,w4,w5],[w10,w2,w0,w1,w3,w50,w4,w5],[w10,w0,w1,w3,w50,w4,w5],[w18,w0,w1,w3,w50,w4,w5],[w2,w24,w0,w1,w3,w50,w4,w5],[w23,w2,w0,w1,w3,w50,w4,w5],[w35,w2,w0,w1,w50,w4,w5],[w2,w0,w415,w1,w3,w4,w5],[w204,w2,w0,w1,w3,w4,w5],[w2,w0,w1,w50,w4,w43,w5],[w2,w20,w0,w1,w3,w65,w4],[w335,w2,w0,w1,w3,w4,w5],[w2,w20,w0,w73,w1,w3,w4],[w2,w0,w1,w3,w65,w77,w5],[w2,w48,w0,w1,w3,w65,w5],[w10,w2,w0,w1,w3,w65,w4,w5],[w10,w0,w1,w3,w65,w4,w5],[w18,w0,w1,w3,w65,w4,w5],[w2,w0,w261,w1,w3,w4,w5],[w302,w2,w0,w1,w3,w4,w5],[w2,w0,w1,w3,w65,w27,w4],[w10,w0,w1,w3,w77,w5],[w18,w0,w1,w3,w77,w5],[w2,w24,w0,w1,w3,w77,w5],[w23,w2,w0,w1,w3,w77,w5],[w10,w2,w48,w0,w1,w3,w5],[w10,w48,w0,w1,w3,w5],[w18,w48,w0,w1,w3,w5],[w2,w24,w48,w0,w1,w3,w5],[w23,w2,w48,w0,w1,w3,w5],[w35,w2,w48,w0,w1,w3,w5],[w2,w389,w0,w1,w3,w4,w5],[w34,w2,w0,w1,w3,w27,w43],[w14,w34,w2,w0,w1,w3,w4],[w2,w0,w410,w1,w3,w4,w5],[w342,w2,w0,w1,w3,w4,w5],[w118,w2,w0,w1,w3,w27,w5],[w2,w16,w0,w139,w1,w3,w4,w5],[w16,w0,w139,w1,w3,w4,w5],[w69,w16,w0,w1,w3,w4,w5],[w69,w0,w1,w3,w4,w5],[w2,w16,w0,w38,w1,w3,w4,w5],[w10,w16,w0,w1,w3,w4,w5],[w18,w16,w0,w1,w3,w4,w5],[w133,w2,w16,w0,w1,w3,w4,w5],[w2,w373,w0,w1,w3,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 295) (nx := stop_x_6) (decHints stop_P 4597 [12726921811555627232,1593699240941142257,17690391147089036549,64463430936094032,17303356713331937285,3899537718779012381,360381430104085760,26546676928873742,16073942955489971717,7358303312013031249,15211752283842813920,16164910385610439094,16544850985106713008,123175356803429568,17711255817020977584,2160800978484352465,2440720486010774822,1971649865889567938,11385974296961286576,5497769361239490587,3473184835442004819,229854066238042544,13086118211977675680,1967047521835175004,13959382257054194432,698315893918773684,13381542166064843184,273403827891520435,12249961658567229872,2157707327469068035,4374494243534602294,121650696738789813,699050746179596315,2387222404040097850,2473059014100658629,14030267021120394533,2666302563885899913,2316265760988680272,2396400653891646944,13847212092654768816,1311173276355751433,13844708617437264763,5413890014456618073,153205035942154722,72341277351895519,1018131416617265954,189397830188343989,154135806875929248,11531792037466638744,3121726564494758410,2531960878315509897,2670077305307896588,76096740321657104,653462409244328208,11290776725382788878,11250028055773754779,144781534041342002,704089871656813070,11252738449769245522,2666168404708958432,2472513632988835408,2451537226183803036,5767354262229438688,6476268487053430789,703089973895339038,2317348971552564526,1009507816531178027,10732643061539545602,16175806220773511730,2453901055161835554,5828595809859412000,3832625955626136211,10534857549316045614,11028758205803791545,6468668057171286464,17519055487431140764,3126025520931706397,2431880155740066610,10593469098349428786,4266232092773524043,13020640056449179650,17328728395387448098,17303100376832148011,2158160103507887901,7999413345712587543,2315037126871559003,11080432934649017680,6168049782723052889,10778127323547981068,3101169112625981705,11037013965523540421,2387261026757324437,16212978312572638432,11539131694771801601,17298369178280984835,4774733894807271197,23928239139536931,3602932693219676202,1268645310427632178,9080312448680206563,1009191154493796689,1238122814726213633,3366916878983109042,12888933668359250667,1017884022556993977,17717207118171034267,6115918944263005469,3168389948496110047,4468191707153119200,1374744539903829330,4467853405240433429,2572773912668613519,12759923954287247872,1720479376158011619,16109971742785548256,13839581811826501713,11533755071767842826,16145932498692719584,3595545701373710883,1246945146474443089,189747067576639504,2442363861911602574,5935184198397272543,3566574317020184613,6277442578056126687,384741799677447743,5977367863939649781,12961558673157560304,16075587286874803713,1871933800252831857,5809922184826321423,16081884843881813055,7052449001399934577,11598191830089356547,6127727513557541343,16163683908852929792,16169644445398880346,3442190463226823417,3744494531867008516,5982120644684342044,6332995330494169914,17635815644879140527,383771210473403873,16566242698615279701,8859114603101342146,121967936904495436,15633085090874917294,5413345379114552754,3666190823174743275,16175256359163611979,16149924554032680437,17319701693445636128,6386349720668206035,5623322206777511413,152575726209334367,17307348976817668622,12915440618512970603,3725404102498698036,5419380524830643486,16068859089990648736,11592042301004920449,2464313643000417082,16299409590158270687,9626954679663408,5923375034456038917,4935385213230899262,25860781261210434,10035504175776658436,4746840471366861824,160481647175685600,17469999410971438,1864523592733179394,72123569334325472,993277776641458446,8336702910358364592,8655343349333033616,6911618263082211762,1268248356489125776,2383010522918478482,5933778606261179104,135389639356833822,16501488109918216462,6124910976612589810,16164841834459184672,360584847458045456,156266036662763854,368734784171547422,1960561242890312526,1238771588102508771,3833043967934477568,12691903178318614529,1103857263036403217,11191925918473588310,4467822735910826469,72935013757375315,5787372017990632707,3466608454435844155,1945576892415026485,3315214466170562272,2681112788090228738,13033458966118653982,5909384867085295650,2513028855762911774,72386477419471360,11592356380527432228,3999723492160963338,5764904402800549379,17294122600686956768,5926183780968531997,2328370361236586722,4468134244163518720,2541212027667634995,16290102734562263844,2685063619104740017,1009090140323362203,1157443661178413489,15623142610950950928,16216901644698365960,1232629574623366656,72356736028118546,77125359111311679,135704040104345358,1953156933728984973,4890927749868298752,2162009434095636528,11533086014506655885,12835578765348252432,6847151208298098691,1989354263808581104,3326557189984820123,2387490621214483114,2387209142261649819,2157754852289780513,17320782722830099157,16328678046173222941,2369205231970625970,16938287387759877618,9358248072211793855,4468149182605042363,6845506626649391876,5989226117868683776,361165402715404223,16154658226462272261,2158721621603400529,3099889460063124408,2387486158742683680,3761115922122350113,2307298048341160884,10083594753847336992,10511188228823989761,1009103193344639744,486442498924134402,17357049108147074352,1968076464628760595,10511167334727415040,16157598111441756162,16079525286210821937,3832564382850825601,12853033618052920011,16085515528213563603,9358236600351466385,2455053519413775918,4193893255819100459,1009371820741829947,63703633685840098,145528073412009790,2368928603701182496,17357630712402993312,2531272584034397110,2462911730015187295,267123057037123632,2657242547031584773,16185943246879342816,3110757681215504416,4270048256542714685,153931983121765691,3530849316511949358,1297355661471035396,2472275113424323086,72067618261904898,4630461578289109761,3765576817982129584,16072785224796078864,3221009419728713105,3654550010406896186,2475813565707198944,77933514382790945,4805662142732699504,2688666680860496560,2306504414190941220,1153297078146826512,535929524128919827,10489660565743710437,12686658621361030577,6561969648386976594,921564435001071025,2157981672127407911,2163321142112347545,16163421399112802389,5958305493643038195,2506670152590549054,11078724370031127625,12683631909311951659,5951998450900000594,2531960878313396523,2449976897579621557,64619690755889488,6526242881277460497,5995047714294147854,10511491555295006725,3738021035503404000,5620777876734235409,3315692763273174533,4650883472083140613,4774453519413441605,4469222313547203248,16517800680573231147,1157578044139462147,12779832237680352080,6040860310671973205,14492018131166356748,382843352012161765,12694244558515748357,16095214226525666909,10055222626200411281,166879830506952885,5318979038085137,6124914188773180465,16543176444805320272,3099514994701315586,1360246381629211109,76562362400825374,1014719364858770149,5899734204595328256,1153203125613563397,2500663637801178336,5755641358668902880,2500256748780130320,3833483934991122704,1441788164340715521,15644930336940229646,3665981055212737252,16180156883996246852,274966215235667381,10511212689181508015,4399455972005056014,6124988976401080155,2163140716402114896,6574511348751659749,5766043613832480080,124658612031524357,5899800951023551902,229777063915413534,16358006830371389667,1969203336244310864,5803812483588423748,4851817436504085508,274727752930210899,382821742453993557,5912753116463141343,368733205376490379,12961512963447264321,10739165401292932019,4255344195752956128,4255344552761294907,267123180334615043,3521861216723928334,1315333669455639808,1154049742138250286,3832810673284579358,247699151495504648,12767987600009167073,17428948154639785473,2427455333038227968,1346590245902160096,12913124011184176659,14127488311107068,16423205841830674737,16098712797447131920,1166778871702042529,2157702751787933979,17379921571374838410,2157844016349176304,1764869072510722644,1021808999886193630,2171776512144044273,2157538827346805217,1346590273282630042,16265345966496747027,2157476126092300724,2329149553176943562,17415550601161673938,15142863223863110173,17375379539326279196,8799453686880340765,12816978808556085632,11172881822358827441,16070936945346219218,14815483176884023361,12948375713326240177,8133724475834773249,85853171986854187,1009691155776084763,122409743795949603]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w2,w16,w0,w191,w3,w4,w5],[w28,w2,w16,w0,w1,w3,w4,w5],[w28,w2,w16,w0,w3,w4,w5],[w28,w2,w0,w1,w3,w4,w5],[w28,w2,w0,w3,w4,w5],[w23,w2,w16,w0,w1,w3,w4,w5],[w2,w16,w0,w39,w1,w3,w4,w5],[w2,w16,w0,w1,w3,w27,w5],[w326,w2,w0,w1,w3,w4,w5],[w2,w374,w0,w1,w3,w4,w5],[w117,w10,w0,w1,w3,w4,w5],[w117,w18,w0,w1,w3,w4,w5],[w117,w2,w0,w39,w1,w3,w4,w5],[w14,w2,w0,w1,w3,w43,w5],[w2,w0,w1,w3,w4,w484,w5],[w284,w2,w0,w1,w3,w4,w5],[w10,w0,w73,w1,w3,w4,w5],[w18,w0,w73,w1,w3,w4,w5],[w2,w238,w0,w1,w3,w4,w5],[w2,w0,w73,w1,w3,w27,w4],[w10,w72,w0,w1,w3,w4,w5],[w18,w72,w0,w1,w3,w4,w5],[w226,w2,w0,w1,w3,w4,w5],[w23,w2,w72,w0,w1,w3,w4,w5],[w14,w54,w2,w0,w1,w3,w4],[w10,w0,w1,w3,w4,w165,w5],[w18,w0,w1,w3,w4,w165,w5],[w2,w0,w417,w1,w3,w4,w5],[w287,w2,w0,w1,w3,w4,w5],[w309,w2,w0,w1,w3,w4,w5],[w14,w364,w2,w0,w1,w3,w4,w5],[w290,w2,w0,w1,w3,w4,w5],[w14,w2,w0,w157,w1,w3,w4,w5],[w2,w0,w157,w1,w3,w4,w5],[w14,w2,w0,w1,w3,w270,w4,w5],[w2,w0,w1,w3,w270,w4,w5],[w14,w2,w0,w1,w442,w3,w4,w5],[w14,w10,w2,w0,w1,w3,w4,w5],[w14,w10,w0,w1,w3,w4,w5],[w14,w18,w0,w1,w3,w4,w5],[w14,w181,w2,w0,w1,w3,w4,w5],[w14,w133,w2,w0,w1,w3,w4],[w14,w23,w2,w0,w1,w3,w4,w5],[w14,w103,w2,w0,w1,w3,w4,w5],[w14,w2,w0,w86,w1,w3,w4,w5],[w14,w35,w2,w0,w1,w3,w4,w5],[w14,w168,w2,w0,w1,w3,w5],[w14,w2,w0,w39,w1,w3,w4],[w10,w0,w1,w3,w4,w114,w5],[w18,w0,w1,w3,w4,w114,w5],[w23,w2,w0,w1,w3,w4,w114,w5],[w2,w182,w0,w1,w3,w4,w5],[w334,w2,w0,w1,w3,w4,w5],[w2,w0,w418,w1,w3,w4,w5],[w285,w2,w0,w1,w3,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 295) (nx := stop_x_6) (decHints stop_P 1521 [12804722771219132851,8877532969285914161,18084682948739478835,1959544186050032611,2157713173832670705,14536725810996436938,2158827168192536052,2158292067339672427,17636909273083747162,12890230341676774171,17574070619497249587,914249533011243985,1274559729520361744,2157701067956948145,12905964896694180826,1989213676247457276,4259221286904077211,14662345935740800795,12955478653427376075,3584055080250029257,12939109682726416863,12804748709218431420,15777450671688325937,12915513611550771635,4268175709600693043,15128069554730562380,5029217458222018843,13905459750477447647,12737037850081185840,3544837711204130289,12948375642507420127,16109640725142642163,17946342305365506737,12817020080713098232,4683759138028790716,16159163128536505102,12806180913727341680,2612951113937195025,12949045708443419221,1161966204648898065,1027068137105808158,2011734584321989410,144152246464087104,12975156884276321044,17325377471478055234,3619551734209506077,18094883876152521531,2160104092074033631,12959985285209996060,2158265192180595203,16166414964987267644,4468454997760270403,3315275107667533844,10740525473248652803,4908366903175919024,17679731017083325531,12776802814490139677,276132841929376021,18061952474285392,12700678883381691652,17679725866483199489,2995531675159845917,6581365734189826320,194414410415007115,537433045356429791,10088151197309339840,589834067962958048,8249501557737055518,913092752638545959,16177762193312183564,3124937902134722644,4616190719329955883,310749543217115908,6680302064521573835,8727407351221642699,16171300508781887967,16163430079230909936,6582860511053874883,16166521078520590592,54706338510749010,16163424904152154453,16153044230973087811,3473770717535804227,3819071185256459824,1441795246261338128,4754633034433550,76635458837282849,72341144206050160,5828519939290472507,5765510428256904082,6539753723155258933,16094932751412232251,3732168199077452737,310753932457552274,4317592132039040181,72500365181887408,6681384904948719667,4611995052375880537,4254216916109043975,13763505484974863793,6070848951926632507,2158038959990878464,369507112056649132,1156954783841592817,2158632610509472223,17655532336497049596,5895738923308482597,6895537717805707278,12876387630195823679,16202825675484225570,364243738296639571,3652716224993566197,15122806761918112433,21706493601279491,487479822652349941,267193647840223056,2464290586116612000,13995826575301451835,12901128158717198896,18015436509289339191,4255426681209429277,5766073529920456096,6126479044807615803,23940795474051162,16077290820177354860,10168552915835160529,2387486161760113120,2157877385592960289,2184849611599666093,12961394921072236256,6065024687948892594,16135633579745730622,17299188392335333841,3698895911227731229,1162788535591362507,4683763281586954241,4675088394407855374,4941651314437406944,13086066625287094529,2306142235525457305,3765871310133613826,12746600161515408985,22862445459]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 505 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w15,w29,w0,w1,w3,w4,w5],[w2,w0,w1,w3,w126,w4,w5],[w146,w2,w0,w1,w3,w4,w5],[w353,w2,w0,w1,w3,w4,w5],[w180,w29,w2,w0,w1,w3,w4,w5],[w180,w2,w0,w1,w3,w4,w5],[w29,w2,w0,w1,w3,w7,w4,w5],[w8,w29,w2,w0,w1,w3,w4,w5],[w29,w2,w6,w0,w1,w3,w4,w5],[w29,w2,w6,w0,w1,w3,w5],[w9,w29,w2,w0,w1,w3,w5],[w64,w29,w2,w0,w1,w3,w4,w5],[w29,w2,w20,w0,w1,w3,w4,w5],[w34,w29,w2,w0,w1,w3,w4,w5],[w54,w29,w2,w0,w1,w3,w4,w5],[w29,w2,w0,w1,w3,w27,w4,w5],[w2,w0,w1,w3,w95,w4,w5],[w99,w2,w0,w1,w3,w4,w5],[w15,w2,w0,w1,w3,w53,w5],[w2,w0,w1,w3,w53,w5],[w15,w2,w0,w84,w1,w3,w5],[w2,w0,w84,w1,w3,w5],[w322,w2,w0,w1,w3,w4,w5],[w15,w2,w0,w1,w3,w4,w197],[w15,w2,w0,w49,w1,w3,w4,w5],[w15,w2,w0,w49,w1,w3,w4],[w2,w0,w49,w1,w3,w4,w5],[w2,w0,w49,w1,w3,w4],[w17,w15,w0,w1,w3,w4,w5],[w59,w15,w0,w1,w3,w4,w5],[w15,w2,w0,w1,w3,w7,w4,w5],[w8,w15,w2,w0,w1,w3,w4,w5],[w15,w2,w6,w0,w1,w3,w4,w5],[w15,w2,w6,w0,w1,w3,w5],[w9,w15,w2,w0,w1,w3,w5],[w15,w64,w2,w0,w1,w3,w4,w5],[w15,w2,w20,w0,w1,w3,w4,w5],[w15,w34,w2,w0,w1,w3,w4,w5],[w54,w15,w2,w0,w1,w3,w4,w5],[w15,w2,w0,w1,w3,w27,w4,w5],[w17,w2,w0,w41,w1,w3,w4,w5],[w2,w0,w41,w1,w3,w4,w5],[w17,w2,w47,w0,w1,w3,w4,w5],[w2,w47,w0,w1,w3,w4,w5],[w300,w2,w0,w1,w3,w4,w5],[w17,w2,w0,w1,w3,w194,w4,w5],[w2,w0,w1,w3,w194,w4,w5],[w17,w2,w0,w1,w7,w4,w5],[w17,w2,w6,w0,w1,w3,w4,w5],[w17,w2,w6,w0,w1,w3,w5],[w9,w17,w2,w0,w1,w3,w5],[w17,w64,w2,w0,w1,w3,w4,w5],[w17,w2,w20,w0,w1,w3,w4,w5],[w17,w34,w2,w0,w1,w3,w4,w5],[w17,w2,w0,w1,w3,w27,w4,w5],[w2,w0,w185,w1,w3,w4,w5],[w230,w2,w0,w1,w3,w4,w5],[w2,w0,w1,w3,w273,w4,w5],[w93,w2,w0,w1,w3,w7,w4,w5],[w8,w93,w2,w0,w1,w3,w4,w5],[w9,w93,w2,w0,w1,w3,w5],[w2,w0,w248,w1,w3,w4,w5],[w2,w107,w0,w1,w3,w4,w5],[w2,w0,w1,w3,w443,w4,w5],[w2,w0,w1,w3,w4,w58,w5],[w2,w0,w1,w3,w4,w58],[w59,w2,w0,w1,w3,w7,w4,w5],[w59,w8,w2,w0,w1,w3,w4,w5],[w59,w2,w6,w0,w1,w3,w5],[w59,w2,w0,w1,w3,w27,w5],[w106,w2,w0,w1,w3,w7,w4,w5],[w8,w106,w2,w0,w1,w3,w4,w5],[w106,w2,w6,w0,w1,w3,w5],[w9,w106,w2,w0,w1,w3,w5],[w92,w2,w0,w1,w3,w7,w4,w5],[w92,w2,w0,w1,w3,w4,w5],[w99,w2,w0,w1,w3,w7,w4,w5],[w8,w2,w0,w1,w7,w4,w5],[w2,w6,w0,w1,w3,w7,w4,w5],[w2,w6,w0,w1,w3,w7,w5],[w2,w0,w1,w3,w7,w4,w36,w5],[w9,w2,w0,w1,w3,w7,w4,w5],[w9,w2,w0,w1,w3,w7,w5],[w64,w2,w0,w1,w3,w7,w4,w5],[w2,w20,w0,w1,w3,w7,w4,w5],[w34,w2,w0,w1,w3,w7,w4,w5],[w2,w0,w1,w7,w4,w43,w5],[w2,w0,w1,w3,w56,w7,w4,w5],[w2,w0,w1,w3,w56,w7,w5],[w2,w0,w1,w3,w56,w5],[w2,w0,w1,w3,w7,w4,w282,w5],[w40,w2,w0,w1,w3,w7,w4,w5],[w40,w2,w0,w1,w3,w7,w5],[w40,w2,w0,w1,w3,w5],[w205,w2,w0,w1,w3,w7,w4,w5],[w2,w0,w1,w3,w96,w7,w4,w5],[w2,w0,w1,w3,w96,w4,w5],[w145,w2,w0,w1,w3,w7,w4,w5],[w145,w2,w0,w1,w3,w4,w5],[w2,w0,w1,w3,w7,w27,w4,w5],[w169,w2,w0,w1,w3,w7,w4,w5],[w146,w8,w2,w0,w1,w3,w4,w5],[w8,w105,w2,w0,w1,w3,w4,w5],[w105,w2,w0,w1,w3,w4,w5],[w208,w8,w2,w0,w1,w3,w4,w5],[w8,w2,w0,w1,w3,w4,w51,w5],[w143,w8,w2,w0,w1,w3,w4,w5],[w8,w2,w0,w1,w3,w75,w4,w5],[w171,w8,w2,w0,w1,w3,w4,w5],[w171,w2,w0,w1,w3,w4,w5],[w8,w2,w0,w1,w3,w193,w4,w5],[w2,w0,w1,w3,w193,w4,w5],[w8,w2,w6,w0,w1,w3,w4,w5],[w8,w2,w6,w0,w1,w3,w5],[w8,w2,w0,w1,w3,w4,w36,w5],[w9,w8,w2,w0,w1,w3,w4,w5],[w9,w8,w2,w0,w1,w3,w5],[w8,w64,w2,w0,w1,w3,w4,w5],[w8,w2,w20,w0,w1,w3,w4,w5],[w8,w34,w2,w0,w1,w3,w4,w5],[w8,w2,w0,w1,w3,w27,w4,w5],[w169,w8,w2,w0,w1,w3,w4,w5],[w37,w2,w0,w1,w3,w4,w5],[w37,w0,w1,w3,w4,w5],[w12,w2,w0,w3,w4,w5],[w2,w0,w1,w3,w13,w4,w5],[w2,w0,w1,w13,w4,w5],[w2,w6,w0,w1,w3,w36,w5],[w9,w2,w6,w0,w1,w3,w5],[w9,w2,w6,w1,w3,w5],[w2,w6,w0,w1,w3,w43,w5],[w6,w0,w138,w1,w3,w5],[w37,w2,w6,w0,w1,w3,w5],[w37,w6,w0,w1,w3,w5],[w12,w2,w6,w0,w3,w5],[w2,w6,w0,w1,w3,w13,w5],[w2,w6,w0,w1,w13,w5],[w149,w2,w6,w0,w1,w5],[w2,w6,w20,w0,w1,w3,w5],[w34,w2,w6,w0,w1,w3,w5],[w54,w2,w6,w0,w1,w3,w5],[w233,w2,w0,w1,w3,w4,w5],[w2,w20,w0,w1,w3,w4,w36,w5],[w34,w2,w0,w1,w3,w4,w36,w5],[w100,w2,w0,w1,w3,w4,w5],[w54,w2,w0,w1,w3,w4,w36,w5],[w2,w0,w1,w3,w4,w278,w5],[w82,w2,w0,w1,w3,w4,w5],[w2,w0,w1,w3,w45,w4,w5],[w2,w0,w1,w3,w4,w22,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 505) (nx := stop_x_7) (decHints stop_P 10926 [16249797858621591211,1261818298732999032,15929766375681654294,16221518360305152481,1689245092249368449,1228745364432031073,16261197646902944022,8138539419880350050,2246089686537120614,8871638902817038614,8872392972262818278,810192603594196920,1298855769810887137,9286805122119056914,1661283673012114961,16761861655575465998,2167690545280972385,16221545711713366931,1014929365636554337,12889595797864582680,16581844678503133456,8205873401883922449,16244890542594449694,1688306592006545009,1665794536319096856,1290032902414866190,7416318104245919345,12690599149788211184,8176029951281536528,7982787325156647281,16647291173701971892,1252536163141924961,15424000110585982576,7381946138014153572,965008190601569012,16593063225950523622,13237850683070345792,2378727737254247303,12499664974097350673,7354766214629824119,535929525574011003,1084918592118116582,13119256358249238119,17453247802433252719,12817649426595258898,1302122694641193136,1202767525330358449,1156879944421281818,2334077484276383806,1306174738223073311,1225260646637043758,794517737655348445,1099372111351189728,1491345623296920349,152870324559026752,75733330360904718,1081111304996979116,17536748736073486589,1102554105388146771,234223667194577485,941200577110462706,143584192109752240,2369204626382709052,1293079419889459425,16303949147349115196,2016481352066806833,1947811107010839010,1013440814129373222,1157475759381812240,1663852330298117648,16140052460144627943,3346702478503522640,17811990582439383152,7012349845317293325,265983957672526943,1689147211436265075,16213065291560681591,15346876048456806400,8376257565179575115,1616808141515343707,105568604019803649,8503095676803482372,433161931876339318,65133978031973351,2387219067629407767,1228087547248181729,509319135263514891,8142565326147608945,73788706644932608,1612677211203966727,6996167293552105398,17755362948946472471,1603043335943218833,4496956977687556641,8901278975249593948,7052930853983620632,4472657198898537995,6882029492397546831,16216105558302875925,16250924073219921777,3395175560503500425,2166768111588886855,9286845611484516838,2166425902804721889,1747242663148912175,16766362727212989502,3406497158868835937,16581710566659319374,9333533291199606289,9168224669145325884,7739822463583254662,3450595552250237195,17776014177220326654,16354376819360856233,1013378183345178614,16240228199953391979,16265295541311758688,1929195822538169027,220921848221788190,1157959503394531809,74255590981939472,1228087422334624172,10950161613325273963,1589965329442826879,11558409695606649099,16249235339070580234,1635617420903244160,16246420950450506542,7054640395667775113,16221528119527465246,16240228199953391990,17803189890934038880,12544514472170217926,2193782733776249320,1290032880505721318,16240368940125460302,4474169966012232688,8074987619223023127,535996602259636231,9286834823507306358,17501376148047757537,16268958854735389059,7055019934884434310,2191010022892630302,8579763520514449889,1663824363562039057,7982787328740521790,8112373879932255103,463519882149899888,793162446861766239,16647275717569568993,1226952616370574850,14407421414983393655,7998922290543130391,18275441053456136060,576470584011982567,8900802883396368108,16265627533538496774,1701823073170352632,17753726971747899438,8254849702756935413,2168614620290246839,1409501410812323702,16249798327684634670,2167514627710025743,16215052257822377840,4676458319002892129,12747036259163793334,7384697319511758363,6727646221154289138,16593021237336964966,1036518894831007217,7212218096409644644,7561620896537410427,7876629380414312737,5168029789796644625,13163193093349970182,9162126349276969831,16715197316776048234,13142741927708733670,63485337298693928,1234304173021921596,1228094474939994379,73431365382574496,3963254383320592,742848092694053000,12967779573499488,12456130840370413585,3391457070463304559,5413097070604173759,18284637243520934898,141846714941287109,1928069355563905452,1797406849478233903,17362205251919155216,8007633184253296626,6409787869366263301,3394342874494693259,16213763505121243183,1423172536369027776,1013888335256599566,646635012154334738,5625577834707928033,1005679244833043483,2166761514673775701,1274801137780908400,796599133038256411,279628900983742481,536117541989653256,1013347359951749345,1008753292221562483,7273362270443220069,1661951607281067504,8254947917902702391,7419228546683379312,17335464851601952864,1040737265657112547,6578584839246475633,8205687096292886708,9256886258952597550,17294069960838702512,543659412996518068,6922427355818625204,17311862741197152396,7448972507441299586,9795397804694921447,8506866520245600358,16244499757775480679,135425889869607280,1015193246434729887,8581343078757396752,17582352490737135841,8074956021668315146,7932859945073051174,16240404122912674301,1696500368235372498,7383359398523836462,18234618487699833307,1243293075466427121,9334500876462014740,1446832052687556831,5731909096882854670,10324940924621721453,17590650917262049098,2159026920021713181,12811879889305317233,6937755605979164742,15850679438713513912,18229814197567492456,15051545624851897329,15130738045509705247,1737861496798433567,15068473694542173710,535961413585108950,15051552664558892763,1257554479715106687,1287769913944883197,18099428236709560719,2159478348979249105,17901564555939923986,8641281606317720093,217050262020486771,3417590565287966715,3616216980646770930,8049053157028863119,18125055419156228024,1374480755452940648,1955088964916469582,16246702056613484558,2166251100817711478,8205873470502756839,8178961322442285342,16244790680190064497,504685290482557296,17012091879001321608,8579769681918916375,11055994650791867361,946282639925382662,13286154393082597662,8075251063374012519,135404869426157214,7762998594499972624,18307660093663954719,17797090715620865720,7476651638813783153,5719396517201666684,7442109739668143094,12996058416809381236,17449389184169076295,17848967865069794458,16103631742400406267,5281226074735113488,2201983008400568137,1950552532123189278,78444754543579393,1157708646970360065,12617679365128196110,73852036505870443,1225029753541357687,120553826435469568,1156072563637608411,10365987755271238959,8006023625171693340,13839572765369241102,1797406846797078298,2163049073354895120,1040079729534763436,16365505661227630191,15788243597391842080,15914318872061867186,12686199362142542624,11020396118862073892,1949526203926507745,13913500573909258769,16263027273628343827,16130709626300330529,1288625545200647504,1013311982106701854,1165887021707367188,13908807117776633360,162145048752846602,4746529922618671329,17542358991468761105,539957928283399437,8142805479874291486,353300016806177015,6921381237199265544,14623237300440535302,16073295397458542823,4970699314802201409,539794083373178875,16071103454181975838,12610094418620936016,16684569229848704782,17357277646187856960,135513824872706556,1013328608360743391,1662233368503312747,2161077088216291086,8074956021668315236,1015330917431969318,2157628916684095760,797525681531523188,7244093743568064689,11592541354114876980,4746584999445000970,462817288812185194,506287699467007755,76675235248056224,1157432414286776960,10178662042457632782,2157987756131732254,13898513827970675700,1225113763056741139,1423155165131768080,3463286466174588438,1202473221756472200,1182116152517460929,12684001326960115713,8863372207701233680,16244503028944670737,5899546717635412226,794428759604149858,7511556015974777361,63343414649841275,8078920072028881168,7642626919513880064,17358697499114300430,10323963503981241629,10819393557546538527,16584067409703035574,8901285181616350769,8070751867198907240,3770039979672267527,9779110804846939126,1035958756464539576,18114091674215605091,2550780003998199734,1536254194318106915,1274766342597095230,11592583067119721230,3581309558865371361,765645062293021211,1256522992298557984,7016889764835881328,5064444775713800929,16086296478323050123,16072791129653643089,8142755563882047569,1226803763968242400,504650553716970464,4103078332378165265,1157442700871589648,9358495487827644673,815678907795759196,7052871341226188574,4026235719464837307,450168507830755208,8900852319825628688,72424835550023942,1157706649558192129,72867934392815873,445300018387847291,7124800294124265744,5621021203829227792,13907398228130529761,1225047337354658062,17044132274813014272,2163611353380227574,517353626570678751,584906171575984135,2162027852259844332,2163706040225587679,279504724889239569,15280133063424471297,9611208275221610753,7052485412545502712,16068961193735090280,1182116152719833697,7052355614515429377,5899544049798414444,8939200741545245551,2738945132203087382,15519931024777009510,7065690487602525792,9779485371913888438,1234267959206832251,626024615506900736,8891065198341980513,7354659350292359094,1252247730452029243,4791858429983590,3126076929953419383,482217217534081894,30135443433483024,1881942795595286193,16147390388936503776,99324452838375440,16144859375344816129,17444145538385817615,1589191990841588507,12754212196729314818,80509200619274502,1154875337052526350,4521260549824735,17415898802530816001,16077290172922865165,1004779965197979489,16216907339920179750,7473296284173209184,8074779728090849566,1159138588789974566,1035844537443287248,7528760425184260575,4821358503927823,16242059941925445751,6921886978407796736,7163169709346521360,13176233308627383931,8205389200320035687,4749962710614305,13835370317083574748,76003397703827485,72075534133166096,13104912932297317889,2409952497280111025,1206425802621264352,1949522974114382590,13912197669609124065,16263027823384161811,47852816393313825,7369655109838331938,2748889460601054907,5078637501139404358,2598124425469583629,16079084624630233014,4615978576801567345,1015577178091008993,1015436440602283544,15699936533275529488,2167201048587280000,2166766058550358495,4676458325294846440,2159395090579483983,2157899340593456727,7339009729566500455,7356091661861117846,8897813519681347796,2420436251131013192,17921027016565756433,12937448592615647005,8950837425659907320,4670051524350835507,1099639385404273755,11470927410115181376,12989986836527706945,6628167309643701045,10729577565486783987,1002973386939518900,13174948816125558454,2014493322885930484,16048494635869188644,5446188537777495542,7867113359824268214,2719932343095337837,1976265968284550847,16954727906115673067,17776059585379205599,16936526233799317533,16098149805790718765,17600383197942511489,13021828861083890776,303744434899471172,17594790177023484660,15399730991027634011,16480851691497332214,13604473432555658736,15301902042564309726,5425505716418045110,13173561847540711903,15115688746462664116,5411625484242310582,2326722340131561246,16303279563227533860,1964795784415208000,7114321964947939931,12970668264690073378,738836909036478640,7072385484694998050,1021110030733878450,2476295771235493500,1306802731556639199,13773625102824251408,12804492114577728550,14709455733106520617,793778268058354354,3326786987374873248,14022843312447944127,13021192810322706988,7574476612876050212,4778159930679464415,14128400813194489711,5022739824562159907,10511170786378329282,17794484900012433224,13096308569416332722,18215008526711650033,2159917883988292155,7225634127307842729,14492013256522576930,4901043535832921668,6566860999368160443,5561703946551038180,3581558958948761826,4613569761023409844,17311580760184342026,8282197908867984387,6935397719451735104,17604203907044132505,2157473549398327043,284505889104322520,3877669630797398079,4251636770856420275,8358954815438361055,13005004043920081934,6970275077042443365,2157862438354056304,4912374556568273434,16468331620110296155,12949251197999405974,289252781225934920,3109124909465826416,2341637759245951666,8944810894586686249,2341655869154601250,13742666249997904654,13990328748686843379,11027050191012742071,13988320617110367131,2157981233538660295,12733012674225512586,13527601750082044448,17479199965717339646,144755405217278902,2748404286890357803,13240216443702428850,6623558286697756594,13021678878374386475,9952377609498342587,4808048574218772043,340617647771753970,6565758671751522830,12991560979624709647,16088031334366387700,67634747836220017,2157757159763719316,5423684337405310167,1089390938076340043,16210062212947948734,6600554073301251156,2158038670284639051,13604145079275899863,17314821319509515958,1084822019023368194,16210390521573412622,11531098375002671902,765612695522003722,2468586168921481392,2598053678227530017,2716150261833608996,2157867157145528242,13989469689321951914,12847472476952892060,12855455741391313703,18276134101537907204,13034000140664498717,12876427013465771554,3109087009913876921,2157834621224992994,12817238071045067450,16326141414611333808,2716316367089454275,11664089009673978523,2157834579197605051,5485142608813612859,1309051205693742914,6575891957029201140,16350069928226866612,2277075544101690866,6611834126035016492,8205501989528543003,6980374577710442798,3321037347883114398,1635205859240930155,5698943251611587090,2241404739220557598,13978697284998795804,2158012348749519643,11664294507689598969,13555583923224582947,12974349651825314849,12975482481440742215,144693830653396148,12989992501855003684,11664081279840392245,7235362658898191375,3174636158937202932,11033254495882757780,11028325478959754308,2203036375977626860,2159915865780399799,16161551628127821579,17050066398936436420,507693859876711454,13898210764953607998,14402771127669803410,4468351347781803534,13009848621035553025,4932638555862489927,5238213218500550130,6583780245564704185,4612859835501004217,15655638481321718452,16180307642303943349,1288048116653678720,16207432516060057707,17429011134536172989,16166684109753737371,1832689067967705167,3110628340577624080,13014028485969978147,357088251182915070,13740974284576456527,6770316858562966775,13541034016818042419,3110754487751404441,12817168802021376235,1157055689183329980,12747204551091794399,2747867132156547074,2405527598797040932,16937521613314827297,16297152799627682482,12804492101692826320,1153680338390790697,6959909574609469714,1109710043560997646,1615339370752139879,1235991160641066593,12841567281656045202,9779121110754877538,12831083481922713528,7761438348705708210,3128139590010386043,10044763736627459638,16249235649063829010,16246983049636536704,16240288317572309248,17369937850126442122,1120265038362438429,7052952034615388336,11073554982323216670,10509072287411215862,10574979248737349833,907960270209556115,12253741685302829289,2203187263811268800,8945146330462949921,12898927331938262825,3612769132039277368,7089272409482996658,3630506070290608354,2648643395595514443,2403829256964602142,2484906842543170066,2500094375990602001,3522378007016780329,10520568305477530507,7114402127793626610,12818294736900208171,10572643428533154487,14518365789571167865,65638823330970000,10595158795297723056,11036928508509092240,16180307642303918995,76001267616374912,4522718201320865281,10575261904121375897,10058983320483398345,10419271741217675449,13156944206279796992,13344421579691964818,16799043339099290008,1215997054680959280,13373642227054524384,11249415590777392648,1011262181784744672,17717266560120318984,10448378486121029648,2450064930371255040,12767708565092643251,3654119833730462006,17442197517585299117,2124347871224640288,2159817677885017907,17580813856781252908,12915126514049298976,18104386066003997619,16941970808850043635,3797857213045060355,12830626816612413967,628879466701724148,2161378038399237555,17520964872461825020,12830714798143573792,17571915426959323620,17442214922387967163,13020782962154867997,10031963948530793268,3523136106231706127,18157142545970803595,1959665072043504143,11588591079435421875,16299129731505369603,4377747750001979952,648906522030641810,17448804401089241638,1223041946895928349,3612168456958376738,1301857708415759131,3666540464045076529,16299128635372020514,2356247698251854385,2493632664431227678,15123082243387675103,3729738217409215268,3582809007009698364,17567482160016755483,12870194789231528875,2436213351442752290,12837708148251962158,12865439102715182066,3110227847718838962,3581243580822201010,3654112133405230219,12913677635023483430,2932928837974726964,11507223714843472452,17009585646959293184,1041176157942397427,17554912545308631043,7178517575571864377,3612937362503491475,10440236800682178739,14463506808644542259,13094426683118718904,3125628987499021384,11056257609923925547,16084802250877340470,13816396975353051089,1385201242618480824,12913805794292670720,2158131120484581438,3460648187695465373,3967094512886493415,2536137004839822006,3967094797775648483,16299418941027423995,3607975024018924432,18097629557764268650,3108064290140217894,1234268400673041179,12836016373391980288,63336137143548719,63332836142285025,16069372817091639265,1156879806865742545,12406871676037238798,80609492414301665,1288062555651965409,16073364860109447198,1157456791949347793,15122807860719852225,16100317950877965821,16073640668347367281,1226803764139131105,792750082935007232,12980773642543361,2157472492620603871,800526951446869326,17327863745194098864,9087691068172955165,640038621112467935,12685127264747064843,3030360355359424688,16275729824102686752,1297198449506143019,11212782325377012224,2159841030381101535,12709741695192052268,5413494981373325856,2157440494557067609,2452380555052419343,5413522468170144000,796585362043456267,8753060341675532464,11885142327607472352,16070255182707891696,16172177705135895793,2159741962838547958,16072796235022778271,16094723633596861169,12685127225267215601,1008999876211814624,16073364731176464410,1157448678756124016,72340628358164959,792827804563210465,1076887436808364043,234715097640157982,1635183857137988018,1635170743375479659,11605216180278522443,206901769168552355,1510595596831648528,1491372147419849905,1297844862462271136,16275739746989980673,1508987423161387776,12682419129476771856,17388132126905446624,18366205993917914653,796224587186614045,3580838132569911456,7779334084453551899,12826431689293216755,12817528900869433777,1302128193524774576,17366074823967179178,72340173172510740,49733157376798896,765657779827245234,72339829408465568,105568440986045937,1159308572755882241,795730518028980240,12734972530218699616,1953220425534867120,2644881677211889887,16099079038173932363,17776353465227412482,11537214453102769933,12686897508503924234,49733848866734256,16144009386831907595,17401721046662384321,16130800909912348429,774645501649357168,9174253751656033452,12767143138788286545,13907204645348708358,50416941760450561,94626109044956673,4544134356467231774,1085373076558778379,1215989543952388111,1968336988135100640,17014027104442191643,12424870968637398530,17658345029254700811,206900666339184720,795870693950098951,49733157376811487,11592277538443889419,9808276004730656015,6129129304228872671,206895790371656975,818250914109337081,6107129361052142364,12685248214222045919,2157307836991540992,12726642516589469907,14559575401434906800,12251128893986577908,3886618576016157184,5448235188809123568,18361191288151933003,12906752494910103597,12731937958935966688,795729806406388480,1009000152885316427,5439205840139934154,7710494562572161503,14174251117682117451,11284925938246399161,11664356724087325125,17317448922216652830,1359977157942165715,16071951987432939265,338298493733636849,1359977504003121163,13882913972780235763,337956891882003545,16863135827355546800,382525249448594176,5327846637746193775,12685244924819452384,11550032463163949232,503845718722256906,1009299862500401260,16162027102703390213,8133287080059286832,1011654059786897935,16148797799963344394,338016680039997520,5021531041089586622,10018870918090634331,509714941855970651,5827688764407996174,1144139421864299008,16478849020501630544,1156880519041543681,1589231968297293838,9647206217416578958,16077271357614996449,9800361784714199521,360572610664209936,1225545004879643486,3521886240257385216,14051410247763493717,6557716321621057030,16143997349637784240,16166515771366768913,5239291952918356036,1226954087929743540,2747211323465073154,2166267572083810971,2387225571850584578,3607996906625151506,2157754787178263323,1237971699306205695,2395389302624852402,2328390707116572689,631068066304622864,7472076108941549600,161580663997203042,72339139093135623,3459046057534555105,1225017620708872987,1011654081723359339,16163561861990732210,6958393416133705891,1225278170419208672,16249234893149605392,1635617420903244160,9430885263226050398,3310460606960506385,16221509409535287552,3310434210985052161,1851562330301850017,3319189278530081057,16077333562926936594,3310816438060459201,3312849506262978832,16328688983975518913,1306291400594891024,2788045795140702734,2094982105450094624,1157426225490170386,1153220575544545296,16079287848716537857,8205676241830785425,2673766031267070128,11736469147673628928,1359856196115292320,12686954619388954126,1639838102959754758,46]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w2,w0,w1,w3,w4,w22],[w9,w64,w2,w0,w1,w3,w5],[w9,w2,w20,w0,w1,w3,w4,w5],[w9,w34,w2,w0,w1,w3,w4,w5],[w9,w129,w2,w0,w1,w3,w5],[w9,w54,w2,w0,w1,w3,w4,w5],[w9,w2,w0,w1,w3,w27,w5],[w9,w82,w2,w0,w1,w3,w5],[w9,w2,w0,w1,w3,w45,w5],[w9,w2,w0,w1,w3,w166],[w9,w2,w0,w1,w3,w22,w5],[w9,w2,w0,w1,w3,w22],[w9,w2,w20,w0,w1,w3,w5],[w9,w34,w2,w0,w1,w3,w5],[w9,w54,w2,w0,w1,w3,w5],[w355,w2,w0,w1,w3,w4,w5],[w2,w0,w1,w3,w125,w4,w5],[w323,w2,w0,w1,w3,w4,w5],[w2,w20,w0,w1,w3,w50,w4,w5],[w2,w0,w1,w3,w50,w4,w5],[w34,w2,w20,w0,w1,w3,w4],[w2,w20,w0,w1,w3,w4,w43,w5],[w54,w2,w20,w0,w1,w3,w4],[w354,w2,w0,w1,w3,w4,w5],[w34,w2,w0,w1,w3,w65,w4,w5],[w2,w0,w1,w3,w65,w4,w5],[w34,w2,w0,w1,w3,w77,w5],[w2,w0,w1,w3,w77,w5],[w34,w2,w48,w0,w1,w3,w5],[w2,w48,w0,w1,w3,w5],[w34,w2,w0,w1,w3,w4,w43,w5],[w34,w2,w0,w1,w3,w27,w4],[w118,w2,w0,w1,w3,w4,w5],[w2,w16,w0,w1,w3,w4,w5],[w117,w2,w0,w1,w3,w4,w5],[w2,w0,w1,w3,w27,w43,w5],[w2,w0,w1,w3,w4,w482,w5],[w361,w2,w0,w1,w3,w4,w5],[w2,w0,w253,w1,w3,w4,w5],[w2,w240,w0,w1,w3,w4,w5],[w360,w2,w0,w1,w3,w4,w5],[w2,w0,w73,w1,w3,w4,w5],[w2,w72,w0,w1,w3,w4,w5],[w54,w2,w0,w1,w3,w27,w4],[w289,w2,w0,w1,w3,w4,w5],[w2,w0,w1,w3,w4,w165,w5],[w14,w2,w0,w1,w3,w4,w5],[w2,w0,w1,w3,w4,w114,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 505) (nx := stop_x_7) (decHints stop_P 3676 [3310164354161246465,7715041223748157698,16076473059723186193,156814489694446114,2512903067697021663,1243606956622590467,16069242661983944811,482166798899152162,16280264097662021996,11610598058163768833,3319346697134845978,9286153098562154672,153316391774106112,16073364773952069643,1157443249917460608,2320482130971602960,1360133269806553883,6004193310068968208,505247801227161075,5772211049751183646,76579888315892400,383333940119601328,723441310693044384,13552140018242663742,1153235995164952767,792668903556886688,6774821261694533904,10032612962923126276,16286917172921233632,2388616521168461328,1248110556088508438,2453056761449488416,792881070747033776,72638205198905376,11182916166630834587,2308833810230936034,2801256666713096450,16172461456496153211,1946409509329109009,4786243019743312,2452788350386569227,11686261453511205376,1359821103111258336,1558081741391990282,822763617745186290,17366163197309450913,13839844235201744985,2886226930691670291,158630799483023795,794534294253931275,3004378698619042464,49638486209245360,13992104264605803935,1883312796729389090,18240387516928810958,16229862635189953069,2369211030167228848,14042771392246685921,2169413485012397587,3665804258486120930,2458422109456244257,16289837688672027359,3310764610001363474,2385133268604363059,12831338221579342353,2581089382101529017,6864380774996691998,16328678019077965296,1989214013528678833,1599586069602246881,12831343239593257502,9286168244955563702,1302125785994957236,1004779580694686746,7792584012460847688,1993524711395585194,15145025972871807650,2405193442887667936,13407513656402522847,436585350221098150,1241868765748399873,18092068085694534592,3438095753146211099,3310264502628032688,12863175471338539635,6986520201339611569,1947466108983247280,3665650997673327392,16258889589130568198,17777605636072019633,1589606938783588397,7812455792530107890,12761900557622383601,1436951682471780593,8727398151099627023,3312057995330179551,6985816512945905603,16081565778334584603,7796012648444739122,17520114513444122650,16071777655043867437,17308388968873658162,17455676187918725347,1004310142378504213,5886234753031531160,18823584003785279,3945508274133400255,11628074962059935541,17664227432988732012,7827263619745121571,16069119579447811850,17921686958800503090,16071777657024107309,12268090984109246514,2335667378109901296,17305285798215737227,477200158336750637,5022323765820169989,11823125431789587269,765765223860381386,82264219467123360,12849348088596673247,734894890720173609,2664652140621872129,4818610781379969759,12078462542445780742,146260473238396942,11481216909100197791,14601306467470093095,12258809868595671558,1156879806868888098,1192908603884703758,9550974850135298062,1288625436800130596,152579091652010014,9524532809137254914,12950065621442363906,15200383842663959384,2453061812409143522,10027706619649270495,9852260662931702495,11592303090713231904,551587463124094466,16213206052425163070,16215739327215362304,76611840693268225,135390692727328225,16149364968072012318,5787292510873198097,14353884616409138144,5827761216846572658,8082938797175623742,12983297625687454176,14032445539586163423,16147938019190176002,14037512090523282935,5446870843900426642,17488239395688557689,17983650394500236333,17980926274310571309,689053709476635949,10439392500332230958,2988452818103901705,3310151421361421536,4314584646367043653,90880262513374260,6774822319832491403,14968721241021194,77370507255283746,3187141527137923089,2184492812965983152,16153286654426874016,391257170631328957,16152406886213935216,2607005704198561363,1156880013121822288,1156879806865739790,16214613428097912974,16149362982794053642,2162256815111347745,10033462539015029217,17357001804061092016,4818944316191835437,5803733141924051124,10749512365658333246,196842126536495839,6195684257554311945,3024370602882993035,1359813907339252363,5971491855025746614,10040095427313858964,602729045429080799,10439391846078152789,2988452818103901705,1153219476102967520,5827687664928690912,12745223093869211872,13009568114969763328,2184364832931831880,1104190118741168096,1165887014715973377,2477788052518743536,1228077991065657823,1225712589412630635,7710208741831911936,1011621528242055937,1011149234311073285,6620411221786886863,16504054381504148564,7124425569512431105,14940179324010376691,12731688289490087682,2161921382440504070,17496333017119351519,765661379542592029,11532206097311945423,649927579336179978,77089006492192770,3316057345644277777,11530617265710971707,17296269946879221328,16174361886138082861,1183125150541742162,3463233293612225248,1045080530697008437,586276359083581230,748406014287413733,3310393967408046398,16222213801443910102,1262944139423047936,16310381926263860754,1081127922527559440,135398810151150080,7124481435752140834,17398213576479661839,17379733107456026413,2402439442307172141,1015125068653715745,2056019532458700275,8277518456030683011,13398735880202956283,1202543779888771248,18118966120541145870,2158546758675929904,3797180138137799530,12969016086978683211,16658237851897121583,12836579540358396699,1635143077409803044,1947857365605826625,831796043425626184,7715030197493572100,13206589320837989087,17587726622574854403,6575610465628534829,12885634975285789108,4878549245298224630,17776014160570295355,12835560321147684909,1157444255874887459,1157442781497590735,1873803869937655568,2580310915275099632,1011902881275190777,12763046172890071775,11036742546757387958,7715014666875505410,2453089610335318123,7713270902639207136,1157440598984163553,1225047337354658053,10543403593599287552,7506922100067729449,11034066072918044144,46127057584787714,3317497069462216721,16215457853028237329,16213206052424966400,6777936134665724160,80539123854672144,1288062555584856545,1297601970778005534,2317577135314702848,16285210033513576928,16321294205486108160,12763784132409025042,2450488163788004870,3315247468156856832,2315415366036226066,1020080888616069552,1306360689296859803,11183898035449094251,11592280974406910946,16285203170118984202,4472652776048041985,1013325378276560400,7930854408065125904,80539123821117712,1288062555584856545,5633915265081374,16070260203527536660,4991600137408657794,8155438695633699979,3310151510894194164,9430356202653237349,8698494372410841162,12793754659165093924,8703425377727155718,382811810971355904,3310155315706116288,6966510783037624,5820953062340570883,14095713506805951984,10098170073639827544,12817265511824410423,14121087154713031551,3711298079103400136,6395115847673070303,4268005436941469068,16192743015750302464,1360105139717210197,12834784017170882576,17500998244897923762,4469081569346232877,75999884394569218,75999403370742030,18302910437389959934,2513028246348621828,3311746891002142750,986441327374782489,3761688626262447150,12839182754361574452,794108360420639968,10583257104408064011,4769324147269044276,12251359848650486239,16073540588618690784,1369228926396054306,3311005550269821408,11037751571453805945,2158272253569195811,12757291126119128989,17328297351934842560,3310157752943260205,18416027039083716569,3096654742817325,1886427744914334175,17553656902828553043,16171315802399586861,5345192998004068001,11736114594448027125,17343363172075958278,16069100759132362797,17438502909118513298,144847660122147373,17677670737315369518,356517409266510381,3311184499088433328,4295622578004687290,371926441061556959,3312830571074338850,11880533260706547178,2856372956598246914,2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 198 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w29,w2,w0,w1,w3,w4,w5],[w15,w2,w0,w1,w3,w4,w5],[w17,w2,w0,w1,w3,w4,w5],[w93,w2,w0,w1,w3,w4,w5],[w59,w2,w0,w1,w3,w4,w5],[w106,w2,w0,w1,w3,w4,w5],[w2,w0,w1,w3,w7,w4,w5],[w8,w2,w0,w1,w3,w4,w5],[w2,w6,w0,w1,w3,w4,w5],[w2,w6,w0,w1,w3,w5],[w2,w0,w1,w3,w4,w36,w5],[w9,w2,w0,w1,w3,w4,w5],[w9,w2,w0,w1,w3,w5],[w64,w2,w0,w1,w3,w4,w5],[w2,w20,w0,w1,w3,w4,w5],[w34,w2,w0,w1,w3,w4,w5],[w2,w0,w1,w3,w4,w43,w5],[w129,w2,w0,w1,w3,w4,w5],[w54,w2,w0,w1,w3,w4,w5],[w2,w0,w1,w3,w27,w4,w5],[w169,w2,w0,w1,w3,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 198) (nx := stop_x_8) (decHints stop_P 1843 [14544896642360532395,17778987546006899157,839635141297598320,2280774906115716785,13055779154105957744,15990797733875012074,1085920504188985833,2267356740070863131,17446777153695377880,1108425084448633280,7137977766558576883,822951828654519995,4031121220315075825,15552688152621010699,7130745592161992039,17720172561899969963,3527139527186361202,8500068655868147230,10806238182328663825,7018265249552740598,13452658309163083618,4569042189922822843,6643358241559394805,819913187224843718,9041925545774507697,8282659272144844758,16914309546617318315,13167302635081839098,17892722090774087163,3600271365814318996,7017487241172950801,12328353839880844987,12733602425193540363,818641110547467504,13501992730120382767,11578955237086858923,16911221018556575403,824017891075461875,3416674799354581259,8616213680393458425,3317928576415787311,7624430803257178810,14293417426528725867,7741511200703444661,9040614973808229302,2209905060113771382,823784498334971487,5256702840775077547,535940910132162742,3389821885250249462,12711234808456607610,7689803365088319728,8876427160486113311,7737016397166238823,17720177404337916775,2212106046848019378,4544456355897874166,12895691374923474857,8536192757658234641,5570123105739898670,13438493602897284365,4555103710615664891,17353371079077966037,2214396958068247830,5115033318893271615,6727646660531780927,13899475919634676559,18139291918608164053,789515042947840931,9869281032102000495,13614586799450403503,8150942881391448543,17077033361971409839,16140050845029553695,13967281895464746257,1287954331428049365,12691670879606534334,9723871787293482486,5400979096682328335,13492254164729388831,15460766574744403742,4543774812084703482,16094453912575208378,2160357690635581729,16986770611457036226,17370219892245389777,13452457355802816272,18064141167326600688,13842941286298218513,841062671026422961,7713271010290610287,12617993290128301579,3593829555933786297,825250253651435700,13515218870299904526,17346017533025251508,801108615678856168,16267013996405267470,795812272914096304,837916620395055776,3593770376795119532,16270035817562435771,14601355313391781043,12808730728075335418,18244608807065743808,837876991755281181,17635128312662712778,13105968879294350365,17420752128206109348,14047081264123227969,3755422694129779441,18171771723411298993,12613216616120983105,18063567767724560570,12731975977775617053,2259799220703805942,13504900075431787172,12260559463403689649,12757497539001270751,1635218668594883344,834324754765361515,13577046750236422414,13165905879099685809,8177816634496084763,1423634590346472299,2387396793589285180,1423338355370790667,2440902559909297178,13164559306381527849,18063447581661601264,1635294895658562589,14703052849978018667,16116730221401151153,13886481274017722705,17533040475998219030,13530708592542257046,16099361293659872758,17821270825869161809,14754896030277254146,14107178151901444083,18215408885974221291,16990201089270514973,1012084089488329925,12734862389735525291,5904466182712374960,13524556780425645579,18018351738589921504,2235227226846523410,16190586830263230213,18320593745539440289,15284639757425947165,16869933479028189707,139644621555884209,8381105986292615863,3241606328719538271,17831950940281214199,14249491462629681094,17662552941216337871,12712255175187531504,3179256000937986982,296668220618569327,15539760536288624303,14972813978993954423,1593704788837515439,8801755440382151212,2157412765064622247,15402412695596623670,6205384562788994011,2157237053574560496,2160156650728549222,18428904537845599110,15545717672897804161,15197123885284141563,11516300162341925355,4746605019850203042,9011263732794596863,11562722378343640023,16114010352269287903,14695751297850112865,12822870461805229041,14275831423667256091,18212304120057633457,12748493862972628723,1278858515981646576,11628821092763087211,797430835646438906,17710043457803730795,13479480052517153523,17346664759146786315,8205395153678104093,13452499162221688592,8205292486887600352,6633251632516751538,16193731158279654923,968027767424551795,2207292347157147394,860716058572615023,2207292347156392459,3317779339193036299,8205288830064615178,4246990234849931012,416805200132693900,52560485746183260,8223307641118961771,17843815473676778079,16870253789773216673,16101527543166921649,8242114029877588305,12258694806355249111,16114138639264057200,8597226620355835761,5728850859295569935,16072127772012347248,8824534471532394609,14917313844758187511,10889124321873062652,2674561900254191371,16721784181322578443,4470808826425172145,16193439544264144911,7052388577217026544,13218592292473987263,7715194713431319264,7717664193304558263,12371857028348817834,8146460932793068314,8174531364188909937,17027862185561389579,7715124325090447137,805106140695722507,7714871184645861658,826141201328152753,1803]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 21 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w2,w0,w1,w3,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 21) (nx := stop_x_9) (decHints stop_P 48 [13525406764741143517,12353930887206494714,18136529833228416303,214781977142697767,9042420976390041903,4592323600306261007,15552160231822187445,14327]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17072900597376819379
def wit : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [13, 1]⟩, ⟨.and, [14, 7]⟩, ⟨.or, [15, 11]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 12]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 7) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127595__k13

theorem PEqualNP.Outside.V_meta_127595__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072900597376819379 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072900597376819379 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127595__k13.upper, PEqualNP.Outside.V_meta_127595__k13.lower⟩
