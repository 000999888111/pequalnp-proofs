import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_129061__k13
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
def WT : Nat := 0xffffffffcccc0000ffffffff55550000ffffffff44444444ffffffaaffaaffaaffffffaaff00ff00ffffff33ff00ff00ffffff00aaaaaa00ffffff0055555500fffffafadddd0000fffffafacccc0000fffffafa55ff0000fffffafa00ff0000ffffccccccccccccffffcccc55554444ffffcccc00000000ffffaaaaff00aa00ffffaaaa55550000ffffaaaa33332222ffffaa00aa00aa00ffff4444ffff4444ffff444444444444ffff3333ff003300ffff3333aaaa2222ffff330077553300ffff222222222222ffff00f0ffff00f0fffefffaffccff00fffefafaffcc0000fffcfff0fffcfff0fffcff00fffcff00fffcfcfcfffcfcfcfffafff0fffafff0fffafff0ffaaff00fffaff00fffaff00fffafafafffafafafffafafaffaa0000fff5f0f0fff5f0f0fff3f0f0fff3f0f0ffeeffeeffccffccffeeff00ffeeff00ffddff00ffddff00ffcfff00ffcfff00ffccffccffccff00ffccffccffcc0000ffccffccff44ff44ffccffccff00ffccffccffcc55445544ffccffcc00000000ffccff00ffccffccffccff00ff00ff00ffccccccffccccccffcc5544ffcc5544ffcc3300ffcc3300ffcc0000ffccffccffc0ffc0ffc0ffc0ffbbffbbff00ff00ffbbff00ff33ff00ffafffafff00ff00ffafff00ffafff00ffaaffffff00ff00ffaaffff00000000ffaaffaaffaaff00ffaaffaaffaa0000ffaaffaaff22ff22ffaaffaaff00ffaaffaaffaaaaaaaaaaffaaffaa55005500ffaaffaa33223322ffaaff22ffaaff22ffaaff00ffaaffaaffaaff00aaaa0000ffaaaaaaff000000ffaa5500ffaa5500ffaa0000ffaaffaaffaa0000ff000000ffa0ffa0ffa0ffa0ff77ff00ff77ff00ff5fff00ff5fff00ff55ff55ff00ff00ff55ff5500000000ff505050ff505050ff44ffccff44ffccff3fff00ff3fff00ff33ffffff00ff00ff33ff00ff33ff00ff303030ff303030ff22ffaaff22ffaaff22ff22ffaaffaaff22ff22ff22ff22ff0cff0cff0cff0cff0aff0aff0aff0aff00ffffaa00aaaaff00fff0ff00fff0ff000f00ff000f00ff000000ffff0000ff000000ffaaaaaafefffafaccff0000fefefafaeeee0000fcfcfc00fcfcfc00fcfc00fcfcfc00fcfbfffafa33ff0000fbfbfafabbbb0000fbfbf0f0bbbb0000fafffafaaaff0000fafff0f0aaff0000fafafafafafa0000fafafafa0000fa00fafafa00fafafa00fafaaafaaafaaafafafa00fafafa00fafafa00fa00000000faf0faf0aa00aa00faaafafa00000000faaafaaafaaafaaafa00fafafa00fa00fa00fafaaa00aaaaf8f8f8f888888888f3fff0f033ff0000f2f2f2f2f2f2f2f2f0fcf0f000cc0000f0faf0fa00aa00aaf0f0fffafffafffaf0f0fcfcf0f0fcfcf0f0fafaf0f0fafaf0f0005000500050f050f050f050f050eeeeeeeeeeee0000eeeeeeee44444444eeeeeeee00000000eeeeee00eeeeee00eeeecccceeeecccceeeeccccaaaa0000eeee4444eeee4444eeee00eeeeee00eeeeee0000eeeeeeeeeeaaeeeecc00cccceeaaeeaaeeaacc00eeaaeeaaeeaa0000eeaaeeaaee22ee22eeaaeeaaee00ee00eeaaeeaacc00eeaaeeaacc00eeaaeeaaee88ee00ee88ee00ee22eeaaee22eeaaee00ee00ee00ee00e0e0e0e0e0e0e0e0dddddddd00000000ddddcccc55550000dcdcdcdcdcdcdcdccfcfcf00cfcfcf00cfcccfcccfcccfcccfc0cfc0cfc0cfc0cececececececececcffccffccff0000ccffcccc00ff0000ccccffffcccc0000cccccccc0000cccccccccc00cc88cc00cccccc00cc00cc00ccccc0c0ccccc0c0cccc8888cccc8888cccc0000ffff0000cccc0000eeeeaaaacccc000000000000ccc8ccc0cc88cc00ccaaccaacc00cc00cc88ffaacc00ff00cc88cccccc88cccccc88cccccc00cccccc88cc88cccccccccc44cc44cccccccccc00ffffcc00cc00cc00eeaaeeaaeeaacc00cccceeaaeeeecc00cccccccccccccc00cccccc00cc00cc00cc88cc00cc88cc00cc00cccccc00cc00cc00cc00ccccc8c8c0c0c8c8c0c0c8c0c8c0c8c0c8c0c800fafac800fafac0ccc0ccc0ccc0ccc0c8c0c8c0c8c0c8c0c0ffc0c0c0ffc0bfbf0f0fbbbb0000bbff00ffbbbb0000bbbbbbbbbbbb0000bbbbbbbbbb00bb00bbbbbbbbaaaaaaaabbbbbb00bbbbbb00bbbbaaaa33330000bbbb3333aaaa0000bbbb000033330000bbaabbaa33223322bbaa3300bbaa3300bb883300bb883300bb00bb0033003300afffafaf00ff0000afff0f0faaff0000afafafafaf00af00afafaf00afafaf00afaaafaaafaaafaaafa0afa0afa0afa0aaffaaffaaffaaaaaaffaaffaaff0000aaffaaaaaaaaaaaaaaffaaaa00ff0000aaff00ffaaaa0000aaaaffffaaaaaaaaaaaaffffaa00ff00aaaaffaaaaaaffaaaaaaffaaaa00ff00aaaaeeeeaa00eeccaaaaaaaaffffaaaaaaaaaaaaffaaffaaaaaaaaaaeeeeeeeeaaaaaaaa88888888aaaaaaaa88888800aaaaaaaa00aa00aaaaaaaa00aa00aa00aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa00aaaaaa00aaaaaa0000ffff0000aaaa000000000000aa88ffccaa00ff00aa00ffffaa00aa00aa00ff00aa88ffccaa00aaaaaaaaaaaaaa00aa88aa00aa88a8a8a0a0a8a8a0a0a8a0a8a0a8a0a8a0a0f0a0f0a0f0a0f0a0aaa0aaa0aaa0aaa0a8a0a8a0a8a0a8a0a0ffa0a0a0ffa088cc88cc8888888888aa88aa88aa88aa8888aaaa8888aaaa88888888cccccccc88888888aaaaaaaa8888888800000000880088008888888877ff00ff777700007777777700000000707070707070707066666666666666665f5f5f005f5f5f0055ff55ff0000000055ff00ff5555000055aa55aa55aa55aa5555aaaa5555aaaa55555555aaaaaaaa5555555555550000555555555500550055555555444444445555550055ff55005555505055555050555544445555444455550000ddddcccc555500000000000055545454555454545550fff05550fff0555055505550555055505050555050505544ffcc5544ffcc55445544ffccffcc5500ffff550055005500ffaa5500ffaa5500ff005500ff005500554455005544545450505454505050f050f050f050f0505a505a505a505a50545054505450545050ff505050ff5050505050ff50ff50505050500000000050005000ff00ff0044ff444444ff444444cc44cc44444444444c444c444c444c4444ffff444444444444eeee4444eeee4444cccccccccccc444444cc44cc44cc44444444eeeeeeee44444444cccc44444444444400000000444400004444000044004400eeaaeeaa44004400cccccccc44004400cc88cc88440044004444444440404040cccccccc3fff0f0f33ff00003f3f3f003f3f3f0033ff33ff0000000033ff33003300330033cc330033cc330033aa33aa332233223333ffff3300ff003333ffff2222aaaa333330303333303033330000bbbbaaaa33323232333232323330fff03330fff033303030333030303322ffaa3300ff003322bbaa3322bbaa332233aa332233aa33223322ffaaffaa3300ffff330033003300bbaa3300bbaa3300bb003300bb00323230303232303030f030f030f030f0303c303c303c303c30323032303230323030ff303030ff30222a222a222a222a2222ffff222222222222eeee2222eeee0f0fff000f0fff000f0f0f000f0f0f000f0f000f000000000f0c0f000f0c0f000f0a0f000f0a0f000f000f0f0f000f000c000c0ccc00cccc0aaa0aaa0aaa0aaa040c040c040c040c04040c0c4444cccc020a020a020a020a00ffffff00ff000000ffffff0000000000ff00ff00cc000000ff00aa00ff00aa00ff0000ffff000000ff0000ccffcccc00ff0000aaffaaaa00ff00000000000000f0f0f000f0f0f000eeeeee00eeeeee00ee00ee00aa00aa00cccccc00cccccc00cc00cc0000000000aa00aaaaaaaaaa00aa00aa0000000000aa000000aa0000008800880088008800550055000000000055000000ff0000005500000055000000440044004400440000ffccaa88ffcc0000ffcc0000ffcc0000ffaacc88ffaa0000ff88ff88ff880000ff00aaaaffaa0000fafaaaaaaaaa0000fafa0000aaaa0000f0f00000f0f00000eeaaeeaaeeaa0000ccccaaaaeeee0000cccc4444cccc0000cc88ffaaffaa0000aa00aaaaaaaaffffffffccccccccffffffffcccccc00ffffffff0000ff00ffffff00ffaaff00ffffff0033333300fffff0f0fffff0f0fffaff00ff00ff00fff0ff00fff0ff00ffccff44ffccff44ffbbff00ffbbff00ffaaff00ff00ff00ffaaaaaaffaaaaaaffaa3322ffaa3322ffaa000000000000ff88ff88ff00ff00ff44ff44ffccffccff330000ff330000ff00fffaff00ff00ff00ffccffccffccff00ff00ffffff00fcfc0000fcfc0000fafa0000fafa0000faaafafafaaafafafa00fa00fa00fa00f5f0f5f0f5f0f5f0eeeeeeaaeeeeeeaaeeeeaaaaeeeeaaaaeeeeaaaacccc0000eeaacc00eeaacc00cfcf0000cfcf0000ccffccff00000000ccff00ffcccc0000ccccffff00000000cccccccccc00cc00cccccccc88888888ccc0ccc0ccc0ccc0cc44cc44cc44cc44cc00eeaacc00eeaacc00cc00eeaaeeaabbbbaaaabbbbaaaabbaabbaa33003300bb88bb00bb88bb00bb00bb00bb88bb88afafafafaaaaaaaaafaf0000afaf0000aaffaaff00000000aaeeaaeeaaeeaaeeaaaaffaaffaaffaaaaaaeeeeeeeeeeee88ff88ff8888888888880000888800005f5f00005f5f000055005500ffaaffaa50505050ffff505050505050dcdcdcdc4444444444cc44cc44004400cc00cc003f3f00003f3f000033ff000033330000333333330000000033330000ffff00003322ffaa3322ffaa332233223300330033003300bbaabbaa22aa22aa22222222222222aa222222aa0fff0f0f0000000005040500ffccff0000fcfcfc00fcfcfc00fc00f000fc00f000fafafa00fafafa00fa00f000fa00f000f0fff000f0fff000aaaaaa00aaaaaa000c000c000c000c000a000a000a000a0000ffffff00ff00ffffccccffffccccffffcc00cc00cc00ffffaaaa00000000ffff555500000000ffff0000ffffff00ffff000000550000fff00000fff00000ff88ff88ff88ff88ff88ff00ff88ff00ff550000ff550000ff50ff50ff50ff50ff44ff44ff44ff44ff30ff30ff30ff30ff0f0000ff0f0000ff00ffaaffaaffaafafa0000aaaa0000f0f00000f0f00000eeeeeeeeaaaaaaaaececececececececeaeaeaeaeaeaeaeacccccccccccc0000cccc0000ccccccccc8c8c8c8c8c8c8c8bbbbbbbb00000000bb88bb88bb88bb88aaffaaaaaaffaaaaaaa0aaa0aaa0aaa0a8a8a8a8a8a8a8a877770000777700005555550055555500555555005500550055445500ffccff005544550055445500550055005544554433ff33ff33ff00003333ffff000000003322330033223300330033003322332200ff00ff00aa00aa00fc00fc00fc00fc00ee00ee00ee00ee0000ffff0000cccc00000000ff00ff00ffffffff00ff0000ffffff00ff55ff00ffffff00ff33ff00ffffff0000000000ffff333300000000ffff005500000000ff55ff00ff55ff00ff0fff00ff0fff00ff00ff0000000000f0fcf0fcf0fcf0fcf0faf0faf0faf0faf000f000f000f000eeaaeeaaeeeeeeeeaaffaaffaaaaaaaaaaaaeeeeaaaaeeeeaaaaaaaa0000aaaaaaaaaa00aaaaaa00aaaa0000aaaaaaaa8888cccc8888cccc5555ffff0000000050ff505050ff50505050f0f05050f0f044ff44ff4444444444cc444444cc44442222aaaa2222aaaa22222222aaaaaaaa0f000f000f000f0005050000ffff000000fa00fa00fa00fa00cc000000cc0000000f0000000f00000000ffff0000aaaa0000ff00ff00ff00ffff330033003300fcf0fcf0fcf0fcf0fafaf0f0aaaa0000faf0faf0faf0faf0f000f0f0f000f0f0cccceeeecccceeeecccccccc44444444c0c0c0c0c0c0c0c0aaaaffff00000000aaaa2222aaaa2222aa88aa88aa88aa884c4c4c4c4c4c4c4c33333300333333002a2a2a2a2a2a2a2a0000eeeeeeeeeeee00000000ffaaffaaffffaaaaaaaaaaaaff00ffaaff00ffaafafa000000000000cc00cc00cc88cc88aa88aa00aa88aa0022aa22aa22aa22aa00ff00ff00ff00000000ffccffccffccffffaaaaffffaaaaffff00ff00000000ffff0000ff000000ff00ffff00000000fcfcf0f0fcfcf0f0fafaf0f0fafaf0f0f0fff0f000ff0000f0f0fff0f0f0fff0ccffccffccccccccccff0000ccff0000aaaaaaaa2222222255550000ffff0000fffffafaffff0000ffff550055005500ffaaffaa00000000ff00ffccff00ffcceeee0000eeee0000eeaaeeaacc00cc00bbaabbaabbaabbaaaaff0000aaff0000aa00aaaaaa00aaaa55ff000055ff000050505050f0f0f0f033ff000033ff00000f0f00000f0f0000ffff0000cccc0000ffff000000ff0000ffccffccff00ff00ff00ffffff00ff00eecceecceecceeccdddd0000dddd0000aaaaaaaaaaaa0000aaaaaaaaaa00aa00aa00aa00aaaaaaaaa0a0a0a0a0a0a0a033330000333300000c0c0c0c0c0c0c0c0000ffaa0000ffaaffffffffaaaaaaaaffcc0000ffcc000054545454545454543232323232323232fcfcfcfcfcfcfcfceeeeeeeecccccccccc88cc00cc88cc00aa00aa00aa00aa0044cc44cc44cc44cc4444cccc4444cccc0044004400cc00ccfffafffaff00ff00ff00ff00ffccffcccc88cc88cc00cc00bbbb0000bbbb000055555555000000002222222222222222ff00ff00ffaaffaa55005500ff00ff000a0a0a0a0a0a0a0a00f000f000f000f00000ccccccccccccffff0000aaaa0000ffff000055550000fff0f0f0fff0f0f0cccccccc00000000cccc4444cccc4444ffffffffffff0000ffff0000333300000000ffaaffaaffaa00000000ffff00000000aaaaaaaaaaaa00000000ccccccccffaa0000ffaa0000afafafaf000000000000cccc0000cccc0000fafa0000000030303030303030300000aaaa0000aaaaffccffccffccffcccc00cccccc00ccccffaaff00ffaaff0055550000555500005544554455445544fafafafaaaaaaaaacccccc00cccccc0000aa00aa00aa00aaffffffffff00ff00cc00cc00cccccccc0f0f0f0f0000000088888888888888883300330033003300ffffff00ff00ff00ff000000ff000000eeaaeeaaeeaaeeaa00000000aaaaaaaa00ff00ff00000000cc88cc88cc88cc885500550055005500332233223322332244444444cccccccc0000ff000000ff00eeeeeeeeeeeeeeeeaaaa0000aaaa0000ffccff00ffccff00ffffff00ffffff0000cc00cc00cc00cccc00cc00cc00cc0000ff000000ff0000fff0fff0fff0fff00000ffff00000000aaaaaaaa00000000ffaaffaaffaaffaa4444444444444444ffaaffaaff00ff00f0f0f0f000000000cccc0000cccc0000fafafafafafafafa5050505050505050fafafafa00000000ffff000000000000ffffffff00000000f0f0f0f0f0f0f0f0ccccccccccccccccffff0000ffff0000ff00ff00ff00ff00aaaaaaaaaaaaaaaa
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
def s0_T : Nat := 2893606913523066920
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [8,32]
def s0_QM : List Nat := [1,2,4,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1]]
def s0_d_1 := dS 11 [0xbbeb2c920d2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s0_P 0 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := by decide +kernel
def s0_d_2 := dS 21 [0xbb03320d033eb043c9043]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (dH s0_P 0 4 [0x10dd]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := by decide +kernel
def s0_d_3 := dS 4 [0x343]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (dH s0_P 0 4 [0xdddd]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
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
def s1_P : List (List Nat) := []
def s1_d_1 := dS 10 [0x2be4235be2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s1_P 0 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := by decide +kernel
def s1_d_2 := dS 21 [0x834320d343eb34330943]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (dH s1_P 0 2 [0xdd]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := by decide +kernel
def s1_d_3 := dS 4 [0x343]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (dH s1_P 0 4 [0xdddd]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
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
def s2_d_2 := dS 4 [0x343]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s2_P 0 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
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
def s3_P : List (List Nat) := []
def s3_d_1 := dS 10 [0xeae4230de2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s3_P 0 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := by decide +kernel
def s3_d_2 := dS 20 [0xbb34334183eb34330943]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (dH s3_P 0 2 [0xdd]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := by decide +kernel
def s3_d_3 := dS 4 [0x343]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (dH s3_P 0 4 [0xdddd]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 12442509728149187756
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,128]
def s4_QM : List Nat := [1,2,16,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 := dS 4 [0x343]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s4_P 0 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 16782920098433788136
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,32,64,128]
def s5_QM : List Nat := [1,2,4,16]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_3 := dS 4 [0x343]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s5_P 0 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 65303191044489448
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,5,6,7],[0,1,2,4,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,32,64,128]
def s6_QM : List Nat := [1,2,4,16,256,512,1024,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 4095 4 12 4096 68736258049 281474976710655 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_4 := dS 5 [0x3414]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s6_P 1 1 [0x4e]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 211109453807616750
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,32,64,128,512]
def s7_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 := dS 5 [0x3414]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s7_P 0 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 215613122155512574
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,16,32,64,128,512]
def s8_QM : List Nat := [1,256,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3 := dS 5 [0x3414]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s8_P 1 1 [0x0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 623758066183571624
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,32,128,2048]
def s9_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 4095 4 12 4096 68736258049 281474976710655 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 := dS 5 [0x3414]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s9_P 0 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 628261734531467448
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s10_B s2_B s2_L (by decide +kernel)
def s10_Z : List SliceD := [(71777214294589695,3,[0,2,1],false),(12297829382473034410,3,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,16,32,128,2048]
def s10_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1]]
def s10_d_3 := dS 12 [0xab0344c93414]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s10_P 2 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 2 = s10_d_3.length := by decide +kernel
def s10_d_4 := dS 5 [0x3414]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 2) (nx := s10_x_3) (dH s10_P 2 4 [0xd01d]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 641772739575154920
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(71777214294589695,4,[0,1,2],false),(12297829382473034410,3,[1,2,3],false),(14757395258967641292,3,[0,2,3],false)]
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
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,5,6,7,11],[0,1,2,4,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,32,64,128,2048]
def s11_QM : List Nat := [1,2,4,16,256,512,1024,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 3 3 2047 5 11 2048 17600780175361 36028797018963967 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,2,1,4,3,6,8,10]]
def s11_d_2 := dS 14 [0xabf2d33ab13d03]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s11_P 3 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 2 = s11_d_2.length := by decide +kernel
def s11_d_3 := dS 59 [0xab00d034034dee4ab053d34f2d3414abbb034034cee4ab20d03413d0414]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 2) (nx := s11_x_2) (dH s11_P 3 4 [0x3d4d]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 8 = s11_d_3.length := by decide +kernel
def s11_d_4 := dS 44 [0xab034400d03415053d3415bb0341520d03415c903415]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 8) (nx := s11_x_3) (dH s11_P 3 19 [0x765300d0ddd2d0ddd11]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 6 = s11_d_4.length := by decide +kernel
def s11_d_5 := dS 5 [0x3414]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 6) (nx := s11_x_4) (dH s11_P 3 18 [0xd5e01d1d1e02d2d211d]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 783638292533873376
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,1)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(0,[(2,0,1)]),(1,[(0,0,2)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(1,[(3,0,2)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[5,6,7,9,11],[0,1,2,3,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [32,64,128,512,2048]
def s12_QM : List Nat := [1,2,4,8,16,256,1024,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 10 10 2047 5 11 2048 17600780175361 36028797018963967 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[1,0,2,3,4,5,6,7,8,9,18]]
def s12_d_2 := dS 14 [0x9dbd13094ebd3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s12_P 10 0 []) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 2 = s12_d_2.length := by decide +kernel
def s12_d_3 := dS 64 [0xab34d034e3e3414e6d3414bfd3414345de14d5e031403dbd1414d0344034ebd4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 2) (nx := s12_x_2) (dH s12_P 10 2 [0xdd]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 9 = s12_d_3.length := by decide +kernel
def s12_d_4 := dS 87 [0x34d03415ab0341503419850325d41549034150a0341503416857c034150803415bb03415034181520d03415]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 9) (nx := s12_x_3) (dH s12_P 10 42 [0xa10d0101dd10dd9dd10810107610015410dd013210]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 12 = s12_d_4.length := by decide +kernel
def s12_d_5 := dS 5 [0x3414]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 12) (nx := s12_x_4) (dH s12_P 10 21 [0xdddd112e02e1dddddddd12e0]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 3380566053639302890
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(17361641481138401520,3,[0,1,3],false),(18374966859414961920,3,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192]
def s13_QM : List Nat := [1,4,16,256,4096,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 4 4 127 9 7 128 72624976668147841 9223372036854775807 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,3,2]]
def s13_d_4 := dS 8 [0x325d415]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s13_P 4 1 [0x2]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 1 = s13_d_4.length := by decide +kernel
def s13_d_5 := dS 5 [0x3414]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 1) (nx := s13_x_4) (dH s13_P 4 7 [0x322d9e1ae]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 12304021926451391168
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s14_B s4_B s4_L (by decide +kernel)
def s14_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [64,128,512,2048,8192,32768]
def s14_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 := dS 5 [0x3414]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s14_P 1 1 [0x0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 12306273760625339080
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,64,128,512,2048,8192,32768]
def s15_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 := dS 5 [0x3414]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s15_P 0 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 16764905425042204840
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s16_B s5_B s5_L (by decide +kernel)
def s16_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,5,7,11,13,14,15],[0,1,2,4,6,8,9,10,12])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,32,128,2048,8192,16384,32768]
def s16_QM : List Nat := [1,2,4,16,64,256,512,1024,4096]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 := dS 5 [0x3414]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s16_P 1 1 [0x4e]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 16918030148870662856
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s17_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_3 := dS 5 [0x3414]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s17_P 0 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 17213583384201326306
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (71777214294589695,3,[2,0,1],false) := mkSlice (w := 0) s18_B s4_B s4_L (by decide +kernel)
def s18_Z : List SliceD := [(71777214294589695,3,[2,0,1],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768]
def s18_QM : List Nat := [1,4,8,16,256,4096]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_3 := dS 5 [0x3414]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s18_P 1 1 [0x0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 17220338886723170042
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def s19_QM : List Nat := [1,4,256,4096]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 15 12 4 16 18764998447377 281474976710655 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 := dS 5 [0x3414]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s19_P 0 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 2507882944325864
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,19,27),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s20_B s11_B s11_L (by decide +kernel)
def s20_Z : List SliceD := [(71777214294589695,6,[0,1,2,4],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,5,6,7,11,13,14,15,19],[0,1,2,4,8,9,10,12,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,32,64,128,2048,8192,16384,32768,524288]
def s20_QM : List Nat := [1,2,4,16,256,512,1024,4096,65536,131072,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_6 := dS 6 [0x34125]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s20_P 1 1 [0x20ee]) s20_cfg (LevelN_nil true s20_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T : Nat := 2528842384735224
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s21_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (281470681808895,4,[2,0,3,1],false) := mkSlice (w := 0) s21_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s21_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s21_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (16557098929935,3,[0,3,1],false) := mkSlice (w := 0) s21_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SliceProp true s21_R s21_T (47851476196393130,3,[1,2,4],false) := mkSlice (w := 1) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_6 : SliceProp true s21_R s21_T (57421771435671756,3,[0,2,4],false) := mkSlice (w := 2) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_7 : SliceProp true s21_R s21_T (723401728380766730,3,[1,3,4],false) := mkSlice (w := 1) s21_B s2_B s2_L (by decide +kernel)
def s21_Z : List SliceD := [(1085102592571150095,5,[0,1,3,4],false),(281470681808895,4,[2,0,3,1],false),(12297829382473034410,4,[1,2,3,4],false),(14757395258967641292,4,[0,2,3,4],false),(16557098929935,3,[0,3,1],false),(47851476196393130,3,[1,2,4],false),(57421771435671756,3,[0,2,4],false),(723401728380766730,3,[1,3,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_7
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(0,[(0,0,1)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,4,5,6,7,8,9,11,12,13,14,15,19],[0,1,2,10,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,16,32,64,128,256,512,2048,4096,8192,16384,32768,524288]
def s21_QM : List Nat := [1,2,4,1024,65536,131072,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 9 9 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,6,5,7,8,4,3,1,2,9]]
def s21_d_4 := dS 16 [0x3451d25bac94125]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s21_P 9 1 [0x1]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 2 = s21_d_4.length := by decide +kernel
def s21_d_5 := dS 46 [0x3412d86ba0341268a0341265834125c934125c9034126]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 2) (nx := s21_x_4) (dH s21_P 9 20 [0x91d33113e31244d0e11e40e2]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 6 = s21_d_5.length := by decide +kernel
def s21_d_6 := dS 6 [0x34125]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 6) (nx := s21_x_5) (dH s21_P 9 30 [0x51d16e011d151e12e055d271e23e0d866dd]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T : Nat := 38485690119928456
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,1,9),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s22_B s10_B s10_L (by decide +kernel)
def s22_Z : List SliceD := [(17361641481138401520,5,[0,1,3,4],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,7,9,11,12,13,15,19,23],[0,1,2,4,5,6,8,10,14,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,128,512,2048,4096,8192,32768,524288,8388608]
def s22_QM : List Nat := [1,2,4,16,32,64,256,1024,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_5 := dS 6 [0x34125]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s22_P 1 1 [0x8e]) s22_cfg (LevelN_nil true s22_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 38555474748570112
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,17,19),(2,8,12),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s23_B s12_B s12_L (by decide +kernel)
def s23_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[9,11,12,13,14,15,19,23],[0,1,2,3,4,5,6,7,8,10,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [512,2048,4096,8192,16384,32768,524288,8388608]
def s23_QM : List Nat := [1,2,4,8,16,32,64,128,256,1024,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_6 := dS 6 [0x34125]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s23_P 1 1 [0x24ee]) s23_cfg (LevelN_nil true s23_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T : Nat := 65565939963850720
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (71777214294589695,5,[2,0,1,4],false) := mkSlice (w := 0) s24_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s24_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s24_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s24_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s24_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6 : SliceProp true s24_R s24_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_7 : SliceProp true s24_R s24_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_8 : SliceProp true s24_R s24_T (56294136361779,3,[0,3,2],false) := mkSlice (w := 0) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_9 : SliceProp true s24_R s24_T (93823560602965,3,[1,3,2],false) := mkSlice (w := 0) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_10 : SliceProp true s24_R s24_T (2459565876494606882,3,[2,3,4],false) := mkSlice (w := 1) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_11 : SliceProp true s24_R s24_T (4919131752989213764,3,[2,3,4],false) := mkSlice (w := 2) s24_B s2_B s2_L (by decide +kernel)
def s24_Z : List SliceD := [(71777214294589695,5,[2,0,1,4],false),(3689348814741910323,5,[0,2,3,4],false),(6148914691236517205,5,[1,2,3,4],false),(18446462603027742720,5,[0,1,2,3],false),(71776119077928960,4,[0,1,2],false),(723401728380766730,4,[1,3,4],false),(868082074056920076,4,[0,3,4],false),(9838263505978427528,4,[2,3,4],false),(56294136361779,3,[0,3,2],false),(93823560602965,3,[1,3,2],false),(2459565876494606882,3,[2,3,4],false),(4919131752989213764,3,[2,3,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_11
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(7,[(1,0,1)]),(7,[(1,0,2)]),(1,[(2,2,3)]),(2,[(2,2,3)]),(6,[(2,0,1)]),(5,[(2,0,1)]),(6,[(0,0,2)]),(5,[(0,0,2)]),(2,[(0,0,1)]),(1,[(0,0,1)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[5,6,7,8,9,10,11,13,14,15,19,21,22,23],[0,1,2,3,4,12,16,17,18,20,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [32,64,128,256,512,1024,2048,8192,16384,32768,524288,2097152,4194304,8388608]
def s24_QM : List Nat := [1,2,4,8,16,4096,65536,131072,262144,1048576,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 22 22 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[4,7,5,6,2,1,8,9,10,11,12,14,15,0,3,28],[22,23,16,18,24,26,29,37,20,21,25,27,30,31,32,34],[38,40,57,58,74,122,123,138,140,13,17,19,35,36,41,44],[50,51,54,59,60,62,63,68,69,70,72,73,76,77,78,80],[81,82,87,88,91,94,99,105,107,111,114,115,118,119,120,121],[124,139,141,142,145,146,151,155,157,162,165,168,171,172,174,175],[33,39,42,43,45,46,49,52,53,55,56,61,64,65,66,71],[75,84,86,92,93,97,98,101,102,103,104,106,108,109,110,112],[113,116,117,125,127,128,131,133,134,135,136,137,144,148,149,150],[154,156,161,164,176]]
def s24_d_4 := dS 192 [0x4e316b2541e016b25f3dd8d03451909d03450302d999859a0289998519d03982580e019825cc3d1d125cc316b25a8cc39825cc399982519e8d034503f1d9998508f8399985f8d03982543e319825bc0d1d125bc016b25a8bc09825bc0999825]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s24_P 22 0 []) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 21 = s24_d_4.length := by decide +kernel
def s24_d_5_0 := dS 1465 [0xd160341182f261916d0342616d0342d86a803ac982603ac99982602bdac19826a8cc3412619cc34126cc3412d86cc3499126cc31982519d6d34126d6d3412d860e8e34126d1e03412619c9d0341603414fe2619f2d34126f2d3412d8619357d4126357d412d86f803499986f3e034126efd03412619034f1d16034f1d9916e8d0341260341f72f2603f1d19826a0e04f1d126039e4f1d1260341a72f260335d1982670e0435d1260f8e435d1260341da5a6afd0393d126029e393d12600d0393d1260803d1d12623e0341260d7e34126080316b2603416fe26a8080398260803999826a8d083198260b7e3198261908f8341608f834991608f8319826083415a260a0831982608341f7d261909ad34160341462f26a8034e7d2603499e7d26bb03b3d1260349de12603d1d18126034bde126f8d034126031816b26190340cd160341d72f261914d0342614d0342d86a8031898260318999826e6d31819826a8bc0412619bc04126bc0412d86bc0499126bc01982519027d4126027d412d86a5e034126e4e034126192ad0341603419fe261913d0412613d0412d8619067d4126067d412d861900c34160341ccd26190360d4160341672f26031ce4126035ce4126030916b26eed034126190341d4160341772f261906d0342606d0342d86190280941600941e82619f8309416309415a260ac809412619c9094126c909412d86,0x3465d982650e3419826c2e0419826028349998631e034126ffd0341261903402d1603402d991609d0341260341282f260302d1982663e3402d126f5e3402d1260341972f260345d1982633e3445d126b5e3445d1260341dce868fd03b3d126e5e03b3d1269a03d1d12660e034126031be41269a0316b2603411fe26a89a0398269a03999826b8d9a01982603fae19826199a0284169a028499169a028198269a041e826c89a0198269a0415cd2619038bd4160341572f26a8034c7d2603499c7d260343ee12603d1dac1260344ee12619d03412603ac16b26190341c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5_0 : LevelN true s24_T 5 s24_d_5_0 := levelStep_fast (nl := 21) (nx := s24_x_4) (dH s24_P 22 208 [0x22da6b027fe1a1a2a6b667d01884d5528849fafa1022849fa15300da032c0a0ada1d101029905b3c08840026fe7114bd3bd24b2d3b2d8119dd0e21a1a1155aca02b1a2a2aca677d01150d0349959a9aeaea033958a8aea420e05a02ba0a0a5a1d1010288000b1b336600aa6117ad6ad37a2d6a2d9118dd0e22a2a1141102e6111a771a6611a1a114]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_1 := dS 107 [0x21e0316b260316b082f26d3e0316b260316bc72f26c0d20e034160341b7d65d6a803428d986f3d03499986d8d0349826c0d03499986]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5_1 : LevelN true s24_T 5 s24_d_5_1 := levelStep_fast (nl := 21) (nx := s24_x_4) (dH s24_P 40 17 [0x6d706d607b20d00e20]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5 : List (List Nat) := (s24_d_5_0 ++ s24_d_5_1)
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := (LevelN_append s24_l_5_0 s24_l_5_1)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 160 = s24_d_5.length := by decide +kernel
def s24_d_6_0 := dS 1374 [0x261ed034150341dc50341dc2690e0312503b3d125034b3d12672d341253894125a89a034127199a0341279a03412d879a034991279a03198269a0284126c89a04126038bd41260341c7d261900d03412700d03412d87a8034ac12719034ac127034ac12d87034ac991270341cd12616d03412603ac19826cc34125d6d3412519053d34127053d3412d87c9d0341260341862f26f2d34125357d4125034175d268a00d034127034bce12604b4125073d412519f803416f80349916f80341982703415a26034f1d1260a034198270ac80341270a00d0341270341f7d2603435d126fc034150341da50341da2600d7c03412753e031250393d12503493d1266c04125070d4125a80803412719080341270803412d87080349912708031982608f8341260a083412609ad341260341e7d2619bb034127bb03412d87babb034127c8bb034127bb0b834127a80341812719034181270341812d8703418991270340cd12614d034126031819826bc04125027d41251920d03412720d03412d872ad0341260341bfe2613d04125067d412519580341275803412d8700c341260341d7d2619eb034127eb03412d870360d41260341eee26a80309412719030941270309412d8703094991270341d412606d034126028094126c80094126f830941260a309412619c9034127c903412d87c9034120dd734dc9034127c903419827c9094125,0x349ee25034aee2561e0412507ae412544e3412596e34125c0d0341260341ecd26009e412500be4125c5e34125c7e341250341b7d50341b7d260341582f503419826f3d034126f3d03419827034128d26034128d9827a80349826034999826c0d03419827b8d0341982702bd3419827a8d03419827e6d0341982703412fe26034cce12633d34125f4d3412519028341602834991602834198270341e82603402d126c80341982703415cd2603445d1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6_0 : LevelN true s24_T 6 s24_d_6_0 := levelStep_fast (nl := 160) (nx := s24_x_5) (dH s24_P 22 1672 [0x6fe440bdd1e20dd0622d441d1515d59922e4222e4214ab2e20bfeaa4152e1241515330e42e066062d3e62e74e001fe40e60062e2d441d1515d522e4221e421e003ee1de060d05e29e100ae26e15e04e27e604e74e211209fe5335302ee007ee203ee09d9dde4de00e95152d96e29e09e4de51e003ee33e09e107fe0fc14060104fe00fe02d4110d014d00106fe2d8103fe41600ec01d0dd0e202fed0e2ab0e0a00d202e0add2d144d2211001e9412d1e01e9d410e4220e14d63e306d01e27e16006dd5e29e10e2a22020044142203514142242d4224209b2ffe601160bcac08c6cd1102d100d9c02efe2cfe066d108b2d812dfe641d0e606d02e22e65e211dd3e21160063e25e1dd2200e2000e2027c3e0ad2e0adddd4e2d220bee16dd65e25e100ee24e12a2bfe05c28fe4220d014d00229fe4cd63e206d04e32e76000e79e35e26dd6de203ee37dd75e2ae14e41e19e31a7b0511990159001d2e606d01e24e14e960063e2ae10e92a6b0411880148001d0e606d04e3ae86006ae36e860110e76604b2b05aba7ad1105991100dca018846a2d066d177516416d61e206d01e29e1dd221e160063e25e1d770e30e7d0e31e7132e10e51e03366aa130e1771e30e81e5d660e20e610e21e6d220e91e41e02277d120e1661e20e91e47a1a1a41106a1004188421004fbfb259988110152243314140a0a6dd604ee2114e4111e44e1,0x6fe8b06d2e0d03552fe331efe5315fe330d22405fe220bfe4230fe220d33e04e3006e35e1be02e51e8414be09e5de403ee007ee119fe1a001a20fe0e1a5a2a2a000e1a1e021fe3e618fe60e00e610e659fe04e706d15ebd51ffe5258fe1e01156fe1e055d21ffe2003e517fe5141451bdd1e30dd0633d5332e5331e51d1414d4885315db2e31efe552e066062d2e64e051fe55e760062e3d5332e52e31d1414d4531e003ee1de060d04e30e0ae304ee15e06e304e64e37e1be00bee29e09e55e08d8d1e5de06e5884143dc839e09e5de41e003ee23e09e11bfe04efe15060119fe50fe02d5110d015d0011afe2d18fe59916004dfe01d0dd0e3ebd0e3db0e0a00d202e0add3d155d3311000e50e13d1e01e8d510e5330e15d61e206d01e29e16006dd5e29e10e1a3303005cb14fe7011604afe49fe013fe11fed1102d100d16fe012fe10fe066d10bb2d599148fe7d0e606d0be33e1dd3e31160063e35e1dd2200e3000e300e3d0e347fe3e0adddd4e2d220bee17dd704ee302ee11a0ffe043fe0efe5330d015d00242fe41fed63e306d04e32e76000e6de31e26dd6de303ee26dd65e2ae14e51e19e23e05e22e1006e21151533ce00e95153e2be09e5de41e003ee35e09e104fe2a2aba002a3efe1a1a1e00e2a1e00dfe5e703fe7660e00e610e63dfe60e706d1402fed40cfe423cfe1e0110afe1e044d20cfe33515003e43,0x1e0200ee05e33e09e203ee003ee2be00bee1be09e55e01c1c831e5be00bee105ee09a9a92de41e01e62e01e62e70e01e60e07e31e29e09e55e00c0c831e5be00bee103ee08a8a92de4be00bee160d00e20de305ee24e0661e0222e08e36e703ee003ee23e023e06e33e202e60601e62e70624fe022fe0662e0666e03e64e760025fe25e0d1e01bfecb07fe9b3e020e02d2e0d023fe3e02020e021fe001afebb00dfe00]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_1 := dS 115 [0x34d1d12610e034126fed031250316b2503416b26ced04125041c62f25c8d34125341acd2519c0d03416c0d0349916034165d26c0d034165d27]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6_1 : LevelN true s24_T 6 s24_d_6_1 := levelStep_fast (nl := 160) (nx := s24_x_5) (dH s24_P 177 152 [0xde015151cfe4cfe141408fe34fe01ee0511541149e00fee2de0d6d65e0d7d71e0675b601ee0151553fe64bfe6141437fe7cc703ee08787de52e12e0de3de103ee09696de42e12e0de2de11e01a1a2a2a0022d1e023fe026e00e62660660e71e0225afe1e065e022fe1510e61410e70660600]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6 : List (List Nat) := (s24_d_6_0 ++ s24_d_6_1)
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := (LevelN_append s24_l_6_0 s24_l_6_1)
def s24_x_6 := toC16 s24_d_6
theorem s24_n_6 : 163 = s24_d_6.length := by decide +kernel
def s24_d_7 := dS 332 [0xa80341261903412603412d8603499126c0d034126bdd034126034120dd60387d412634d034126ab034126034198260325d412610d034126ba0341260341288d602834126b9034126c803412603417a260b8341269a03412600d034126034ac126053d341264a0341268a0341260341242d6f8034126490341260a034126034168267c03412608034126bb0341260341812620d03412658034126eb03412603094126c9034126]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 163) (nx := s24_x_6) (dH s24_P 22 1322 [0x303d330e05503e512fe1e566006108fe101bc130e52b11d50e00e51e30e5d3e5450e10e511d01e1dd111e05501ee308e104e30aee104ee03e38e0d21e0dd2e57e0131fe133e1d040d010e0dddd4e2d3e3d11d2e307ee1d0e100e100e1d1e2ae16dd604ee30e23bfe16138fe105fe2e23e3553355335533556e30e10e5dddd1100e1d0e1d0e105e3d04ee37e1d4e1dae16dd66e34e58e3d0e200e200e2d4e305ee2d0e2d2e21e05e29e10ce23e11e400e1d5e2be105ee01d12016e07e48e020e4d0e4d51e4d14e4ce0de205ee13e010e09e10d00d6600202d21e616101610e20e03e4ec5e4ca2e100e4d0e420e4d0e4540e13e49e09e12e0be16e04e2be10e07700202d210071d101d1220e04403e4dc5e45a11d40e00e41e20e4d0e4540e13e411d01e1dd111e04400ee204ee108e104e24e103ee01d126e07e48e0d21e4dd1e4d51e4d14e4dddd4e2d22de1d11d2e29e1d0e14a0e13a0e1d1e2ae17dd74e233d171d1dae25e42e2442244224422443e20e13e4dddd114a0e1d0e1d0e13a5e2d1e26e1d4e1d1104ee25e17dd7de32e24e47e24e3d0e24a0e23a0e2d3e2d2e3d14e26dd65e214e51e102ee25e1d0e14a0e13a0e1d5e26e17dd704ee3114e4111e48e1d0e14a0e13a0e1d5e36e1dddd7e24a0e1d0e1d0e13aae3d11d3e38e1d11d00ee26a0e16dd662d2d2d26e11e57e16e4d1e155115511551155115511554e1,0xbe01cfe7e016fe646fe65e0ab7ac767da65e01dfe0e020e010e050e010e045e025feae0eb2e0cb11fe45fe40fe1e03afe2e001fe33fe9c7c2afe4c3c1b3e020e0d0e050e010e040e01de0d2e026e012e056e0bb10fe0ffe3ffe12e046e000fe32fe9b6c5c7b2cbaae024fe5e055fe1e0d020d0d4e017fe4e0d050d010e015fe644fe61e039fe4e0d040d010e035fe78b7675b60d00d0020e0220254fe01e606301e31e707202e23360e2001dfe6dd2e0561e356471e2462e0202ee003ee20e0d2e0d09e38e201ee020fe3e024e0d012e0d056e01e3d012e0d046e02e2330b1e0220e03e2d2200e2d06ee30aee28e02ae01e35e02e233aa8e057fe00d51e0d11e0d41e0d15e020e022001ee303ee2dd1e2d01e2d7e38e2dd1e0ddd0e0d00e2d1e022e02200e300db335d335d04ffe3014fe330efe322000afe224d224d009fe20fc228c0e2337aae027e005ee30aee21e04e300ce301ee11e500e1d5e3be1ce016e03e55e01cc131e18e020e0d3e5d41e0d102ee001ee33e010e00fee10d00d6600303d0e30e03e513fe1e51e300e5d0e520e5d3e51e7171017130e53b1e14510e500ee009ee16e04e3be10e0660]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
def s24_x_7 := toC16 s24_d_7
theorem s24_n_7 : 40 = s24_d_7.length := by decide +kernel
def s24_d_8 := dS 6 [0x34125]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_8 : LevelN true s24_T 8 s24_d_8 := levelStep_fast (nl := 40) (nx := s24_x_7) (dH s24_P 22 40 [0xdddddddddddddddddddddddddddddddddddddddd]) s24_cfg s24_l_7 s24_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 9 := lowSearch s24_B s24_l_8 (by decide +kernel)

def s25_T : Nat := 211386238680104618
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s25_B s13_B s13_L (by decide +kernel)
def s25_Z : List SliceD := [(1085102592571150095,6,[0,1,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,5,7,9,10,11,12,13,14,15,17,18,19,21,22,23,25],[0,2,4,6,8,16,20,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,32,128,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432]
def s25_QM : List Nat := [1,4,16,64,256,65536,1048576,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_6 := dS 6 [0x34125]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s25_P 1 1 [0x1cee]) s25_cfg (LevelN_nil true s25_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 7 := lowSearch s25_B s25_l_6 (by decide +kernel)

def s26_T : Nat := 614944243534313608
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s26_B s10_B s10_L (by decide +kernel)
def s26_Z : List SliceD := [(17361641481138401520,5,[0,1,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,7,11,12,13,15,19,23,27],[0,1,2,4,5,6,8,9,10,14,16,17,18,20,21,22,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,128,2048,4096,8192,32768,524288,8388608,134217728]
def s26_QM : List Nat := [1,2,4,16,32,64,256,512,1024,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_5 := dS 6 [0x34125]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s26_P 1 1 [0x9e]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 642036347487975592
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s27_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s27_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s27_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (281470681808895,4,[2,0,1,3],false) := mkSlice (w := 0) s27_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SliceProp true s27_R s27_T (12249977906276641280,3,[1,2,4],false) := mkSlice (w := 9) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_9 : SliceProp true s27_R s27_T (14699973487531969536,3,[0,2,4],false) := mkSlice (w := 10) s27_B s2_B s2_L (by decide +kernel)
def s27_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(71777214294589695,5,[0,1,2,4],false),(281470681808895,4,[2,0,1,3],false),(71776119077928960,4,[0,1,2],false),(4919131752989213764,4,[2,3,4],false),(5787213827046133840,4,[1,3,4],false),(13889313184910721216,4,[0,3,4],false),(12249977906276641280,3,[1,2,4],false),(14699973487531969536,3,[0,2,4],false)]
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
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(1,[(2,2,3)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[3,5,7,11,12,13,14,15,19,21,22,23,27],[0,1,2,4,6,8,9,10,16,17,18,20,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [8,32,128,2048,4096,8192,16384,32768,524288,2097152,4194304,8388608,134217728]
def s27_QM : List Nat := [1,2,4,16,64,256,512,1024,65536,131072,262144,1048576,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 11 11 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[6,4,7,1,0,5,8,2,9,3,10]]
def s27_d_5 := dS 11 [0x387d41ecd6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s27_P 11 0 []) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 1 = s27_d_5.length := by decide +kernel
def s27_d_6 := dS 39 [0x387d415ab03425ab0341260325d42503416826]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 1) (nx := s27_x_5) (dH s27_P 11 72 [0x2e0119d0e1ae2de07e2de00a116111e22e61e12e0112e20e02e10e01e82e62e02e1016e23e15e01e13e03e17e01e50e72e055]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_x_6 := toC16 s27_d_6
theorem s27_n_6 : 5 = s27_d_6.length := by decide +kernel
def s27_d_7 := dS 6 [0x34125]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 5) (nx := s27_x_6) (dH s27_P 11 21 [0x5e3d30dd0d79e41e375d1e02e5]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 8 := lowSearch s27_B s27_l_7 (by decide +kernel)

def s28_T : Nat := 17213581176588135648
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (281470681808895,4,[1,2,0,3],false) := mkSlice (w := 0) s28_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (71777214294589695,4,[2,0,4,1],false) := mkSlice (w := 0) s28_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (1085102592571150095,4,[3,0,4,1],false) := mkSlice (w := 0) s28_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (12297829382473034410,4,[2,3,4,1],false) := mkSlice (w := 1) s28_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s28_B s18_B s18_L (by decide +kernel)
def s28_Z : List SliceD := [(281470681808895,4,[1,2,0,3],false),(71777214294589695,4,[2,0,4,1],false),(1085102592571150095,4,[3,0,4,1],false),(12297829382473034410,4,[2,3,4,1],false),(18446462603027742720,4,[0,1,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_4
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[5,6,7,10,11,13,14,15,17,21,22,23,25,26,27,29,30,31],[0,1,2,3,4,8,9,12,16,18,19,20,24,28])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [32,64,128,1024,2048,8192,16384,32768,131072,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s28_QM : List Nat := [1,2,4,8,16,256,512,4096,65536,262144,524288,1048576,16777216,268435456]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 5 5 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[2,3,0,1,4]]
def s28_d_4 := dS 14 [0xc803425eb34125]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s28_P 5 0 []) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 2 = s28_d_4.length := by decide +kernel
def s28_d_5 := dS 6 [0x34125]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 2) (nx := s28_x_4) (dH s28_P 5 10 [0x1e024d311d1]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def stop_T : Nat := 288493137662897664
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,32,36),(3,1,9),(4,3,19),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (17361641481138401520,9,[1,0,3,5,4],false) := mkSlice (w := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (1085102592571150095,8,[3,1,0,5,4],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (14757395258967641292,7,[3,0,2,5,4],false) := mkSlice (w := 2) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446462603027742720,7,[3,1,0,2,5],false) := mkSlice (w := 16) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18446744069414584320,7,[1,3,0,2,4],false) := mkSlice (w := 32) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (281470681808895,6,[5,3,0,1,2],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (3689348814741910323,6,[0,3,2,5,4],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (6148914691236517205,6,[1,3,5,2,4],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (57421771435671756,6,[0,2,5,4],false) := mkSlice (w := 2) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (868082074056920076,6,[3,0,4,5],false) := mkSlice (w := 2) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (1085086035472220160,6,[1,3,0,5],false) := mkSlice (w := 16) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (4042322160,5,[3,0,1,4],false) := mkSlice (w := 4) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (3472328296227680304,5,[0,3,5,4],false) := mkSlice (w := 4) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (5787213827046133840,5,[1,3,5,4],false) := mkSlice (w := 4) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (6148914689804861440,5,[1,3,2,4],false) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (16557098929935,4,[0,3,1,5],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (56294136361779,4,[0,5,2,3],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (93823560602965,4,[1,5,2,3],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (217020518514230019,4,[0,3,5,4],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (14757170082422194176,4,[3,0,2,5],false) := mkSlice (w := 18) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (18374686483949813760,4,[1,0,2,5],false) := mkSlice (w := 24) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (18374966855136706560,4,[1,0,2,4],false) := mkSlice (w := 40) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (252641280,4,[0,1,3],false) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (4042260480,4,[0,1,3],false) := mkSlice (w := 20) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (2814792717434890,4,[1,5,4],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (3377751260921868,4,[0,4,5],false) := mkSlice (w := 2) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (45036683478958240,4,[1,5,4],false) := mkSlice (w := 5) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (54044020174749888,4,[0,5,4],false) := mkSlice (w := 6) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (578721382704613384,4,[3,4,5],false) := mkSlice (w := 3) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (9259542123273814144,4,[3,4,5],false) := mkSlice (w := 7) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (52982716575792,3,[0,5,3],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (88304527626320,3,[1,5,3],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (93823560581120,3,[1,2,3],false) := mkSlice (w := 32) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (144680345676153346,3,[3,5,4],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (868068828377776128,3,[3,0,5],false) := mkSlice (w := 18) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (868082073854803968,3,[3,0,4],false) := mkSlice (w := 34) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (1080863910820577280,3,[1,0,5],false) := mkSlice (w := 24) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (1080880403243335680,3,[1,0,4],false) := mkSlice (w := 40) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (2314885530818453536,3,[3,5,4],false) := mkSlice (w := 5) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (4629771061636907072,3,[3,5,4],false) := mkSlice (w := 6) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (4919131751843889152,3,[3,2,4],false) := mkSlice (w := 34) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (71777214294589695,7,[0,1,2,5,4],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
def stop_Z : List SliceD := [(17361641481138401520,9,[1,0,3,5,4],false),(1085102592571150095,8,[3,1,0,5,4],false),(14757395258967641292,7,[3,0,2,5,4],false),(18446462603027742720,7,[3,1,0,2,5],false),(18446744069414584320,7,[1,3,0,2,4],false),(281470681808895,6,[5,3,0,1,2],false),(3689348814741910323,6,[0,3,2,5,4],false),(6148914691236517205,6,[1,3,5,2,4],false),(57421771435671756,6,[0,2,5,4],false),(868082074056920076,6,[3,0,4,5],false),(1085086035472220160,6,[1,3,0,5],false),(4042322160,5,[3,0,1,4],false),(3472328296227680304,5,[0,3,5,4],false),(5787213827046133840,5,[1,3,5,4],false),(6148914689804861440,5,[1,3,2,4],false),(16557098929935,4,[0,3,1,5],false),(56294136361779,4,[0,5,2,3],false),(93823560602965,4,[1,5,2,3],false),(217020518514230019,4,[0,3,5,4],false),(14757170082422194176,4,[3,0,2,5],false),(18374686483949813760,4,[1,0,2,5],false),(18374966855136706560,4,[1,0,2,4],false),(252641280,4,[0,1,3],false),(4042260480,4,[0,1,3],false),(2814792717434890,4,[1,5,4],false),(3377751260921868,4,[0,4,5],false),(45036683478958240,4,[1,5,4],false),(54044020174749888,4,[0,5,4],false),(578721382704613384,4,[3,4,5],false),(9259542123273814144,4,[3,4,5],false),(52982716575792,3,[0,5,3],false),(88304527626320,3,[1,5,3],false),(93823560581120,3,[1,2,3],false),(144680345676153346,3,[3,5,4],false),(868068828377776128,3,[3,0,5],false),(868082073854803968,3,[3,0,4],false),(1080863910820577280,3,[1,0,5],false),(1080880403243335680,3,[1,0,4],false),(2314885530818453536,3,[3,5,4],false),(4629771061636907072,3,[3,5,4],false),(4919131751843889152,3,[3,2,4],false),(71777214294589695,7,[0,1,2,5,4],false)]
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
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(0,[(2,0,1)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(2,1,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(0,1,4)]),(0,[(3,1,4)]),(0,[(1,1,4)]),(0,[(2,1,4)]),(0,[(0,1,3)]),(0,[(3,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,4)]),(0,[(1,0,4)]),(0,[(2,0,4)]),(0,[(3,0,4)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,2,4)]),(0,[(3,2,4)]),(0,[(1,2,4)]),(0,[(2,2,4)]),(0,[(0,2,3)]),(0,[(3,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(0,3,4)]),(0,[(1,3,4)]),(0,[(3,3,4)]),(0,[(2,3,4)]),(10,[(0,0,2)]),(8,[(3,0,3)]),(0,[(0,0,1),(1,0,1)]),(4,[(0,0,1)]),(14,[(0,0,1)]),(4,[(3,0,1)]),(0,[(1,2,4),(0,0,1)]),(28,[(1,0,1)]),(41,[(0,3,4)]),(0,[(2,3,4),(2,0,1)]),(41,[(2,3,4)]),(0,[(0,1,4),(1,0,1)]),(0,[(2,1,3),(1,0,1)]),(0,[(0,0,4),(1,0,1)]),(0,[(1,0,1),(0,3,4)]),(9,[(0,2,3)]),(8,[(0,2,3)]),(8,[(1,2,3)]),(8,[(3,2,3)]),(8,[(2,2,3)]),(0,[(2,3,4),(1,0,1)]),(3,[(2,1,2)]),(10,[(2,0,2)]),(6,[(2,3,4)]),(10,[(2,1,2)]),(1,[(0,2,3)]),(1,[(2,2,3)]),(10,[(0,0,1)]),(4,[(2,0,4)]),(28,[(1,0,2)]),(0,[(1,1,2),(0,3,4)]),(0,[(2,3,4),(1,1,2)]),(0,[(2,0,4),(2,1,2)]),(0,[(3,1,2),(0,1,4)]),(0,[(2,1,3),(3,1,2)]),(0,[(3,1,2),(0,3,4)]),(0,[(2,3,4),(3,1,2)]),(8,[(0,0,3)]),(0,[(0,1,4),(1,2,5)]),(5,[(2,1,3)]),(8,[(2,0,3)]),(0,[(2,1,4),(2,0,2)]),(8,[(0,0,2)]),(0,[(0,1,3),(1,0,5)]),(0,[(0,1,3),(2,0,5)]),(0,[(0,1,3),(1,2,5)]),(0,[(0,1,3),(2,2,5)]),(0,[(2,0,2),(0,1,3)]),(8,[(2,0,2)]),(0,[(2,1,3),(2,0,2)]),(10,[(2,2,3)]),(4,[(2,1,4)]),(0,[(0,0,2),(1,3,4)]),(0,[(2,3,4),(0,0,2)]),(0,[(1,0,2),(0,3,4)]),(0,[(2,3,4),(1,0,2)]),(0,[(2,0,2),(1,3,4)]),(0,[(2,3,4),(2,0,2)]),(0,[(3,0,2),(0,0,4)]),(0,[(2,0,3),(3,0,2)]),(0,[(3,0,2),(0,3,4)]),(0,[(2,3,4),(3,0,2)]),(0,[(0,0,4),(0,3,4)]),(0,[(2,3,4),(0,0,4)]),(3,[(0,0,2)]),(0,[(3,2,4),(1,3,5)]),(1,[(1,0,3)]),(0,[(3,2,4),(0,3,4)]),(0,[(2,3,4),(3,2,4)]),(0,[(0,3,4),(1,2,3)]),(5,[(2,0,1)]),(24,[(0,0,2)]),(24,[(2,0,1)]),(41,[(0,3,4),(2,0,5)]),(0,[(0,1,4),(1,2,5),(0,0,6)]),(0,[(0,1,4),(1,2,5),(3,0,6)]),(1,[(0,2,4)]),(0,[(2,0,2),(0,1,3),(1,2,6)]),(0,[(0,1,3),(1,2,5),(0,0,6)]),(0,[(0,1,3),(1,2,5),(2,0,6)]),(8,[(0,1,2),(0,0,2)]),(0,[(2,3,4),(0,0,2),(0,0,4)]),(0,[(3,0,2),(0,0,4),(0,3,4)]),(0,[(2,3,4),(3,0,2),(0,0,4)]),(0,[(1,1,3),(0,4,5)]),(0,[(1,1,3),(3,4,5)]),(8,[(0,0,3),(1,0,1)]),(0,[(2,3,4),(3,2,4),(2,0,6)]),(8,[(2,0,2),(1,0,1)]),(12,[(2,2,3)]),(12,[(0,0,1)]),(27,[(0,0,2)]),(27,[(2,0,1)]),(7,[(0,2,3),(3,4,5)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[9,10,11,13,14,15,19,23,25,26,27,29,30,31,33,35,36,37,38,39,41,42,43,45,46,47,58],[0,1,2,3,4,5,6,7,8,12,16,17,18,20,21,22,24,28,32,34,40,44,48,49,50,51,52,53,54,55,56,57,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [512,1024,2048,8192,16384,32768,524288,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648,8589934592,34359738368,68719476736,137438953472,274877906944,549755813888,2199023255552,4398046511104,8796093022208,35184372088832,70368744177664,140737488355328,288230376151711744]
def stop_QM : List Nat := [1,2,4,8,16,32,64,128,256,4096,65536,131072,262144,1048576,2097152,4194304,16777216,268435456,4294967296,17179869184,1099511627776,17592186044416,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,144115188075855872,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 175 175 137438953471 27 37 137438953472 (ofL [137438953473,2251799813701632,268435456,4398046511136,72057594038452224,8589934592,140737488356352,16777216,274877906946,4503599627403264,536870912,8796093022272,144115188076904448,17179869184,281474976712704,33554432,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,549755813887]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[28,22,14,24,8,32,12,40,37,10,13,33,30,23,9,26],[5,20,25,4,97,27,29,100,34,36,39,123,85,31,98,126],[19,118,129,108,96,152,153,84,35,41,99,102,125,110,105,121],[81,165,119,86,70,1,53,6,54,120,166,77,55,109,103,49],[74,131,106,45,11,42,75,47,50,65,107,61,104,0,69,73],[82,150,15,56,127,57,79,16,124,143,148,170,66,78,111,46],[48,59,67,88,128,146,159,149,21,38,76,87,151,175,270,80],[132,161,171,212,251,322,3,116,133,137,180,202,216,252,317,17],[44,52,145,179,181,184,208,210,220,221,227,234,236,241,246,253],[254,261,272,300,319,320,323,325,340,373,43,51,58,60,62,63],[64,68,71,72,83,90,94,139,144,155,157,169,173,176,188,193],[198,201,206,207,209,214,225,228,233,235,242,245,247,248,249,250],[259,273,274,286,287,291,292,296,302,303,311,316,324,326,329,334],[341,349,352,355,381,382,402,403,405,416,430,434,469,470,492,755],[900,2,7,122,140,154,158,160,168,187,190,191,194,197,199,200],[211,213,215,219,222,223,224,226,229,237,238,239,255,256,258,262],[263,269,284,285,288,295,297,301,304,307,309,315,318,321,328,330],[332,333,336,337,345,350,351,368,371,372,375,379,380,383,384,386],[399,400,401,404,415,417,424,431,435,436,437,438,440,441,456,458],[460,465,467,468,480,483,485,488,531,565]]
def stop_d_4 := dS 104 [0xaa29d031503a2de83c53a374cd253a37fcd2524d3a33c253a3a2d3c2596d89425539074cd253907fcd2524d3903c25390a2d3c25]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (dH stop_P 175 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 11 = stop_d_4.length := by decide +kernel
def stop_d_5 := dS 859 [0x371a0d392f603712b5d60372c3c2676d3712c260371b0d592f6aa0371e8603a2d71e8629d0371260371482f26037e83c26880371e860371e86686d371e82682d371e82603712c3d6b90712b26aa03b1d7160376ee12652d037126aa0371dc60371382f2624d3a37126aa3a371263a371281d63a3a2d71263a373c25883a371263a3716263a373c256aa23d3712623d371281d666d037126aad0d037160372ee126aa72d3712672d371281d6880894e8560894e865608be4e825682d894e8256389dde1256aa389712638971281d68838971263897123b603712c5d6037db3c2636d071db26092d71db2696d0b8425678894e8256031d4e8256298944825602aea3d1256490372a960371271d64932a2a95632a1271d56493717b26aa011d3716037fde1261b0371261b3ade1256037682a96aa0371da60371b72f2624d3907126aa390712639071281d6390a2d712639073c258839071263907162639073c256aa059712605971281d6880597126aaf0d0371603712492f6aa6c071266c071281d6aa070d7126070d71281d6aa00c37160371ee126aa0360d71603712692f6e2d037126aa0341d7160375ee126]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 11) (nx := stop_x_4) (dH stop_P 175 113 [0x1a20b9f21fe21fe0aef4bfe2a2a5d101a1a21d6321fe21fe22a2a21a1a2738fe38fe00204afe3d40fe3d1a007dd337321fe2a38fe6021fe21fe00621fe21fe0060baba7672fe72fe2b49fe1ad611012a2a073fe3d33fe3d7001add33720aef20020010]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 90 = stop_d_5.length := by decide +kernel
def stop_d_6_0 := dS 1532 [0xce12571b493412570318682a957fc034138d57d2d0341285d70371da261b034125791e041256f0e0412561b033812570ed03412577dd034125703419cd65789d034165788d93901257d9390162578839018125739018162573907125390712561b390412573904138d257fc3904165739041285d5739041da657390418cd25705942a95640d594125601d594125688d905912570593816257880591812570597125059712561b05941257fc0594165705941285d57390417b2573991d04125712e1ad041257390448256059448256048e4125601e041256f0d0371266c07125070d71250806a3165794d03165694d06a312570ad0b831257080b832a95708031278d57080b812b257f9d0b81256080b8281657080b8e825608092d12560801c3482570808c12560849032a95708031271d571b0803125708059162570ca6a31257008e312560cab82812570ca59125674d0e9412575804121dd57580412bd857580412b5d570bad412560bad412c257695802841675806bd4125774d028412578858041e85758041e86570cad412560cad41e825752d580412574c5804482570c8e3412570d8e31256030ee125600c371260360d712650d36be41257c850d0941257e2dd9031257e2d031812570341d712603bbe4482574c0094482574ad0e94125788007d41257007d41625725e0341257028e41256b90408d256fdd0341257,0x2978894125729031d412574c2904482572901c448257c8290448257290b8448257031d9c4482570331d4482574c09c44825701c9c44825726e034125746e0341257027e3448257b4d40d34125700bd3416570371b2d2604b7125073d712503a3d1e72f2579fd03a3d1257c803a3d125788f8389415788039bd4157a4d389412578808c415608c4165608c381256b908c45a25784d08c1256695c034167d949032a9574903182a957fa49342a95749342c2da957d9031271d5703181271d574903382a95703381271d574932a16257490342c5d574931817b2570f7e3125603ede1256011d371261bd90312571b7c3412571b031812571b03ace12571b03d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 90) (nx := stop_x_5) (dH stop_P 175 387 [0xcbcb39fe061a10039fe0e1d110610ade106063e2be19e6de29e1ae08e25e00e30d00868870e2b2a2a1e7a2a0e80e2a0e2b0e84e1a82a2a2e2bd1d14cfe1079fe23d10dd17e53e033d55eba15d17e010d10a0ad6fafa7a1d2a05e3d551d2e2a5e30e06be7005a060675fe0c0f701e3dddd0e3d330bee0d77d4e3dae05a05a0070e82a7a7ade2b3874fe0e32a2add2a1e39e06e38e0d2b2b2a1e33e03e31e07a33687a2a2a008b8b3e70e80e2bbe733d55e315d1e2a2e50e355dd5de3de60e355dd51e3ae01e22e31e27e00e10e51e03e80e1a80e1a80e1a886880e1a00a383e53e81e060e15e70e177da72a9e7427e53e0d0e2a3e315d14e04e7d53eba15d10e0ae1a22bd133d53e315d19e022b070607e72e8662e706]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 1509 [0x8021d284157021d284165750d7ad341257fa7ad34125703fce125652dd903125752d031812570371dc26883a31812573a318162573a371253a37125623d37125039be4125703abe4125766d0318125703ebe41257b1e0342a9570a9e3412570b83382a95703381278d570cbe412560b828381657880b84e8560b84e86560b838e8256a1e04e825682d0b84e825707be41256e1e031256031de1256d0d037126019e3125672d37125c4d38941257e4d3894125703dbe4125750d38941257038942a957add0341257089412b257a1d89412568802889415702889416570894e825688389181257389181253b7389712538971256099e3412577903e1d12669d028412570fad284125701a417b5603412782f572ed0341257031812c5d5703717b260371db2636d0181db257092d181db257e3d0371509ae418b5603718b503718b2601a418b5603fbe412577803e1d12678397d2a1567803381e82796d03412570dad2841257c87832a1257780b84e82570b8abd412577828894125732e7834125702831d412574c031d41257cb32a2550e9e344825700ae344825711e0344825779d02844825701c3384825710d01c44825701c2844825706a3448257b902844825701ae34482573a34482560b8284482574c78033848277801c3384827c8780338482778389448257e0d01c34825729041662f2574c29cb04257d9d290448257,0x38de12503cde12554e0341257e9d0412d85703d0712501a4122d5601a416f9640d01a412570aad1a125601a4164dd6c6e01a4125701a712549d01a4165701acbd41657b6d37125d4d3712503e1d1656cfd03e1d125706a338165706a3e1d1257032a12a957ddd032a12570e92a1256033de1256031812b5d5703712b2603712c2676d31812c257f5d037150371b0d50371b0d26037190d2644d37125017e341257037151d2633d37125f4d37125032a1e825782d01a412578803181e85703181e86570371e8260371e825786d3181e825782d3181e8257d90312c3d57031812c3d57b901812b25703b1d7126021d412b2578]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 90) (nx := stop_x_5) (dH stop_P 213 668 [0x4883a3abe15e65e11ebb1e11e612aeabe10bee001ee10acf0acf731e1de20e10e51024cfe152e07fe1a1a110e1a2e2b0ecb1e1a5530e53e3c6fe00e5153d32e14e2a84fe65e2511553ebadba2e62eba57fe5e2d1a21e103ee0de10eba551d1aeba06ee07eba5e17eba7e09e19e79e19e6de20de10e61e1a202be19e6de2ae18e603ee060e1a28a8a38feea88baba256fe21fe21fe255fe2a2a20eba2e5ddd1d1badba2e6baba1e6043fe02023afe21a1abbbbdd12216602d1a1a2d738fe38fe0dd33d53e315d19e00e72e84e1ad025ebad551d15eba3e0c0febffe071e3dddd0e3d330bee0d77d4e3d5e00eba55dd5aeba06ee060d63e2a61a1a0e2b6e8da821fe21fe7dfe2a2a1e7a2a0e82a882a82a2a50fe2e84e1a2e80e6861a1a38fe7cfe866bdfe0e2b1a1a0e2bbe533d55eba15d1e2a4e50eba0e54e355dd5debade21e60e2a0660e2a2b2b2a2a1e1a7dfe21fe050fe2add61a1ad1a7bfe2a2a1ad1a3e64ffe21fe600d4efe060e32a2add2a1e3ae01e62eba1e67e0d2ad2a7e30e63e063360e08e5782e12ab9fe00e5153d32e13e2a2e54e178fe22a2a511553e3d00d9f060642fe632e2331e23d76d71fe71fe2b17ee00fe0e80e1a39ee7c0e10e1a09e500e11e311331e51e00e1a26b8fe111e8a1a7bfed8866b7feeaea0d4660d101e19e30bee8a10a8817788adfe37fe232cfeacfe37fe37fe35a5a39fe1239fe,0x3ae17eba3e15e3115e35e1debade20676be10bee02e12a811e8eaeaaa883a0e866ea5e18183eea2a2aeaea]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 255 [0x37180d26034de125662d03712682e0412a95703712a96fa37125fa6ad341257faa6d341257fa5ad341257d3d034a7d2570aade912560e97125b9d015d412570c1d712530d3712530de915d412570371a0d50371a0d26037148d5037122d269b98d034127a8036de12639d0312d5d664d0412d85701d3fbd125664d083d1256]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 90) (nx := stop_x_5) (dH stop_P 264 125 [0x9e10556be5de160061e2be10600e2a02024dfe77fede172a72a1e1de20a2a01ee15e65e11ecb1e11e6ce10bee0de172fe72fe731e1de20e3551d1debade23e38e15e2a6e55e1debade20e57e13e2a6e5115510e52e11e2a2e51e8442e31e3b0e04e5]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 326 = stop_d_6.length := by decide +kernel
def stop_d_7_0 := dS 1632 [0xd3412570a8e34125788a858034150858034112d25085801d341257e2e03412575803412a5d5085803416d8508088e341257580338162508ea580412d8508580412b257580412c25758041b0d5658041b0d25788580284157580284165769580284125085802838125758041e825788c8580412508c858041253b0888580417a2508580417a6250858041dc257580344825758080316250858080281257580ca31257017d3381260341762f2578800c341576900c3412508d900c3125700c33812570341ccd2570800c3125700c31812570341d7d6250840e034125703412682f57880360d4157d90360d12570360d18125758060d41257030ce41257037d0941257038ce41257047d094125750d30941257e2d0341257e2d0341625089b009412579b0094162508880341d4157d90341d12570341d181257009412b25788028094157028094165730e028412570309417b2508037ce4125791d0309412508030944825772e03412572900941257032ce4125704b0941257a2e0341257c903412a950869c90341620869c90e9412508694ad03412508c903412a5d508c903416d8508032de125688b9c90412508b9c904162508007d4125688c90b8412508f4e0412560347cd25603417cd2572904125669c6d03412508c6d0b8412570341afe257b93ad04125703408d256034108d257034118d6250803418d2d85705941256,0x8031e8257c8080316250804d080312570b080b8312508080b83162508ea080b81257080b8281257d0d08031257080317b25708031db25708063d31257080318b56080318b257c80878031250808cb0325608034825608031482572908012562908031257c808f80312508080315a2575c0803125708490316250808011d3125708031686250808031da25708059125608f0d0312576c0801256a80ca312570ca39912570ca2831257c80ca312570cab831257f2e0ca312570ca31562f257f1e0ca31257fb0ca31260ca312ec64a0ca31257490ca312570ca316825758034180d2508b2e03412575803412cd250862d58034125080b8e3412575803412a9508fa5834125703412a82f570b6958034120869580341620869580e941250874d03412576974d0341250858034162f908584]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 326) (nx := stop_x_6) (dH stop_P 175 1682 [0x2fe15a6771d15e72e5a9e74e6d2e3b0e50e03e77e3d0de73e80e32e55e82e7b680e7b5e35e72e39e74e00a2e3b1e5d50e03e73e30e04fe9e06e0b0e737122dadaae22eda9e1a3e22eaa557eabae1a1e22eda6e53e73e2aeba7e54e0a1e2d2002e5aebace1a3e21e45e042e0dada5e53eda4eea9e56eda5e1a4e20eda3e4b1eea00ee26b6b0e4b21e4b8e72e21e6bd1e5d8e76b6b1eaadab55abd0eaa0eda20e0c1eaa4eab110016b517761a1155aaaa3e1a1e2aaaa4e5773e50e7a4e5dada1eea1e0555a5a1e58eba5e56e5a551e3d5002e53e301ee03e21eaa223eaa3e266551eda220eda0e5da6e5aa1e50eaa3e53eaa0e52a3e51eea2e51e41e01551155602a2004eeb1155e31e53300ee2151000e54e7115388d1e31e5d1e3c6e721e01e539e71151e3ce0a4e71151e1b1e0222a2a1b1b4e7664e70e20e01e29e31e53308ee21e6b1e5c1e0220e5c1e6b6e70e20e01e538e75e3ce0a02a2a0882aa883a2213a313a3a0614afe112d02088113a0e2aaa883a5e256c6c32e204ee0310ee0740fe607077049fed77d6e5a24ee02b7a601e26e5a22ee000ee104ee609ee0a03ee1de67e22fee2c6001d063e00e6001e2b3e16fe1e83e6a0e85e00e80e16fe5e05e71efc73fe81e7662e0d777e21e6a2e200ee673fe2e60bee0a3e21e6a1e21e6aae83e6d83e69e2155d0558382a1e80e7a222e7a3e86e29fe7a882a6e5a22ee0,0x234e56e8a3e56e31e25e3ae2be305ee8a2e14e30e1221e50e8d0051e1d4e3b35e15e8aae3b1e50e4a4dfe1e10e8a8830e1ce3b4a4a3e82e32e851150e4a1e80a0a00284a4ad1e8a12215114e8aebeb0e8188e31eeb3e15e36e13eeb2e39e13eeb1e14e88e0a1e80e10e87e0b4e12e85e0b1e15e007ee0a03ee14e2be39e010fe07e0a08ee0ae51e31e04e3b0e20e0a2e34e25114e8a0e0a0e02e8112e54a1e0d005e87e361a1a00775500e79e5883360b0b04fe04fe7e0b0671100667707e20e1c338800ee0b602a7880e2a1e20e2a770e2a72a9e0b0e73e2a773778e2a4e741fe32fe1310614cfe12e7b5fe37e71155e5a331e0b004e75a11d70577221e533e7002e7332e7221e53e351155e300ee250e7600e51515503e20e2a1e7001e70e2a8e70e2a6e74e36e2a23e76778802a5e71c1c32e78e31e5a0e04feae756770120e707070d278fe14e5d5d4e22e61eaa1e57e2dd0e61e41e25e42ae03e205ee049e03e25e4226e3b8e01e42e5b4fe3e5da12fe12fe1e1cdada551e75541fe5e5220e576fe3e53e2aaa2a2a112a2aaaaad15d0d55661e5bbbb8e1a1e51ebb111e1add3e50e64ebbdd2ebb2e41e568a8a625540fe0e5d77049fe1e53e45aebb221e5d3c3c9e71137886e3c567700e70703e5bbbb2e53e00e04fe8a00111e1a1e50e30a0abe7112e35e0b1e1de004ee10cee004ee14e1b5e3551e80e74e51e1a1e53,0x3e84efa2e8a11eea4efe81a1a8821a1abbbb3e8663885568a11e82e51e81efa4e1a0e8a0a0a0e8188662133d3d4ffe60155113d112e8a1e2b1ebad4e813e1ad889bd881e8ad866111e8a113e1a4dfe2e1a550e8a550e31e57e8a4e30a0a0e3b3e12e8383155606e55e0a1e20efa2e508088d864e26e30e5663e711538836e26e01e25e39e000ee203ee05e17e34e07e58e038600082f168aae107ee32e203ee303ee1788d04ee2de0ade10e788638836e28e39e100ee27e0a7e17676e1a5e106062e23e06e13888e1a60a9fe268a4e20e34e508088d86774e26e32e7661e72e01e20e033888e1a23d20155110d0550e8a2e56e8a5e54e00a2e3b155d05538abb7fe3e55e30e05e56e0fa88d5e30bee07afe03ee02]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 1578 [0x82508e0e03412570346890d257ba0341686508034168295d50803419cd25733d34168257880283416850802834168650856d034168250889d034125703468e825788390412570b3904125739041253b7390416257d93901256390181256390416862508d2d390412573904161d257fc3904125739041da25739046825f9788059412570b0594125705941253b705941625769059412570594125f97a805941257059412d857d90591256059381256059181256059416862508d2d059412570594161d257fc0594125705941da25705946825f97880593412508059341253b08793904125779059412570341687b25080341c52f2573978041257780594125791d03416825081ad0341257034486825729041682578a390412578a059412570341efe25704b416825739f8041257f80594125793e034125736e034125703412c82f577c32a1256037de1256b4e03425688f0d034157d9f0d031257f0d03381257f0d03181257886c0412576c0416257d96c012566c03812566c018125688070d41257070d416257d9070d1256070d1812560ad031256080312a9579b08031257080e91256080e93125708031a0d5608031a0d25713e0312560803122d2570803162f970804bd312570e7e31256a8080316570806a31257a80806a31250894d031256a894d031257080312b257080312c257f9d0312560803190d2570802831657,0x9b0a034125080a0e9412570a01a4125703ece1256ba0a034165080a0341295d5080c9e412568801bd34125080341dfe25703480d682570341062f2571b03412571b0341625081b0341682508034162b92f508d3d0346862508034682a9570346862a95080d9e4125603416838d25080341262f260f9e41256fc0341686508d2dfc03412508034168285d508880341da57d9031da25703181da2570341da6865080341da61d250803418cd6825080e9416825730d341682570346862f970344825603461d682f97034148257034161d2f9740d3416825701d3416825703415a2570341dad85701a4168257d4d341682570338168625080338161d2603381da2570341682b25080341b52f257a1d3416825799d03416]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 326) (nx := stop_x_6) (dH stop_P 227 1868 [0xe70e2b2e00e7a4e2b6e32e5a667a0e01e2b3e21e04e29e067a8e03e21e7a2e22e0d1e1a61e1a5ebb0e71e07a7a4e76e35a5aae0b1e2b1e2a3e01e2b6e35eca0e2b2e20e07e25e39e000ee51eda006601eda7e22eaa0e51e3b0eaa8e51e203ee303ee8a6e219e34a1e8a1e24e35a5a04ee8a11ee32e200ee01bee33e20eda2e5333e234e56eba3e54e0a221e5a7e2ae8a2e5221e3d23e32e2aeba6e5dada3e2da2e50eda336601e21eda5e54eaa0e51e2a3e231e54e2a1e2de5adeba2e203ee0a1e24e35a5a0bee305ee8a1e2ae3d209ee304ee61e5dada21eea6e50eda6eea1e25e54eaa557eab6e51e203eeba00ee203ee0a1e2ae3d207ee03e0a2e04e2ae005ee1788bdfe04ee202ee0abe1088687cfe088242fe6e83a3a1e1ab0e1a11e1a6e13888e1a03ee18a8865e18a888a1e1a00ee11e65e11e8a5e10e8a8e1a18e1a1e205ee8a00ee203ee35e102ee8a7e58e31e103ee8a02ee206ee33e16efa55fafa6e55e3b5e54efa1e52efa3a3a0e5663e71151e8a6e26e1a5e21efa2e71152e8a18ee0a0e15532e53e80e20e8befe2e57dfe889bd1e58812214e8a6e1a39fe6e1a558a8a50fe1e9d11e80e98a8a5511e91e8a03ee0a102ee0a55996e52efad8a8a2e56e12e83834eabbbfe7e25e3b1e20efa1e52e8a182e8a3e23e8661e12e81159e4abafe606ee202ee0a9e18e76e8660e10e50eab4ffe3e50eab8814e51e3b,0x5a5a1e8088be77a770e7a775eaa57fe2eab770707ab86fe5eaad77d03ee5a00ee4a05eecad77dae3dd20ee056fe43fe0d03afe7a382a7a1e8be0d7a7a74e3aeca7a1e87a7a3afe4e852fe1e807ee07ad0e5a8e0d777a6e3aeca7ad7a77d6e5a06ee0331e7a52fece86e3c82e7a82fefa12fe12fe2b2bfa81fe2a7efa1a1a0062b007a82a0e83e2b2a2a1e83388663e2a2e2b887a7a0e81e7a5a5a1e801e808863e2b2a887a7a0e2a7a7a0e832a3d2a82a2a54fe7e2a2b2a2a2b02ab7fe2a7a7a2e83e38efa6680e0883e33e7a2e80e7a5a5a1e31e80e3c8863c3c2e3d3e2b82a2a1e80e30e82e7a0e3664e2ad382e33e80e33e7a3e800808868629fe29fe5e3d882a5e5a07eeca2e005ee5afa88d4e35a5a21ee0d2b2b2aae3dd05ee004ee37e053fe2a2ad02a7a38aa7a1e89e02a7a7a84e3aeca7a1e87a7a2a4e87ffe1e8be09e37ad37a0e5a2e05e3d887a6e3aeca7a2a7a882a6e5a04ee0331e7a7ffe2e87a7a1e82e3c0e82e32e12fe0066001600886011671e09e7c1fe7a7a74e35a5a6e0b81e05e2b2a7a7a84e35eca0e2b15511538d2a2e81157e205ee071e05e7c0fe7a7a71e352fe371e35a5a2e0b5e051fe0e75a1e02b2b1e33e02a7a7a2a1e37ffe32b1e32e5a662b0e01e2b15d2a10050e2be051154e26e066d1e01e21e7a7e8d1e3cd2e3c6e201152e25e02e2d1e1a61e1a0e71e0ae76e35a5a2e0b1e07efe0,0x84e7a188661ebbeaea6441e25e32e26e32e7fafa513ee312a0e212311600ee104ee609ee0a5770e57711e56e7a551efa007a7a9e57a7a3e8116e84e53e21e7a8e8008861e280e21e7a88d10bf113fd7bfed107a7a20055220e1d0e6d1a1a002a2a0017a18812a7ac3fe80fed55335a1234feaa2e2a7a7a2e8222e7a4e885fe82a0e82aaaa8d232e2aae123ee087fe5534fe05538c2fe2a00ee11eee01e56e5a22ee01e7a56fe53fe5fafa58fe885ad113a3a234fe1d1134fe557a325a055fe0f0f22e7a5fafa3e52e7a1e03e54e5a1e2a5e56e5a3e57e3d58e05e34e017a7a43fe2a7a51e7a221fafad5323afe2a1e81e7a7e8d1e1a61e1a0e80e1a0e17e8200e23e56e7a57a7a1e27a0e22fee5b1e8555e81e31dee5b0e7a0e14e87e32e57a7a4e884fe31b1b33206e21e53e883fe32a3202e217ee8c1e8337e81e33e81e7a7e8d1e1a61e1a5ebb220e17e8201e21155d05538ab54febe127ee03e54e35504ee0155d05aa62e8115be802e1a006e1a1e54e8660e01e1a2e276100505a7e751151e8b0e04ecabe7226e81e72e1a7aaa2a108f120d017a38aa67ad12215e7aca4efa09e1a221e12e21e0662e1a0e251da12feea585aa2a0c6fe5851da6500155eadca1eea3e1a221eea2e5c0e04eca6e1a882e5224e8661a1a0e84e1a72e7ac5fefa77fa104f1edaaa8efa7002eea77a0e86e7aa1e833880e5a9e77a7a0e71e7a,0x166aa2023320e85e2b4e7a188661ecb8cb0e2b0e84ebb0e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 1612 [0x3412570341b62f2578a0b8341650800bd341257c80341258d5080b8341258d5080341b2d657d9031b2d257069e341b2d250803181b2d25704b41656d904b1256b0e04b4125704b41dcd25704b18125604b341657b904b4125704b417a2570341dcd257d9073d1256073d18125603412a92f5703412f82f570341268df9703412d82f57c80341268d50803412e82f5769f8034167f80e941257f80c1d41257067e3412570341852f25703a3d1256068e341257033ce41257038e34125788c8f80341508c8f8033812508c3e034125788f80b8341508f838941257039bd41257a4e034156c8a4d03412508a4d0b83412508034bcd2560341bcd25792e0412568803415a5703415a657033815a25705b3415a250846d0415a25708c4125608c415a25708c3415a2508b90345a2570345a7a25746df804125746df80415a2508f808c41257f808c415a250884d0315a257885c0341575c0341657695c034125085c033812575c0417a25703415fe2575c03415a25085c84d0312574903480d257a3e03412574950d341257097e341257490342a9574903462a9508fa49341257fa49341625084934162c2d5080341271d5703416271d5084903462f974903381625084932a12564903417b25084991d03412508490344825729490412574904b4125708ad33812622e04125688011d34157d9011d31257011d3381257011d3181257,0xa829041257290499125729038125629058e4125729018e41257290416cd257290338125710d29041257b929041257290417a25703416cd257297803812629cb0425629cb041257290448256290414825729e0d012564c29780412508d9d2978041250829780338127c82978041250829780b841250829cb034257290344825729034148250829e0d0312574c78034125087809c3812609c44825609c4148257039c4482572909c412574a0e941257c4e03412574a40d341257047e3412574a03412c25084aa1d34125724e03412574a034190d2508033be412574a03448257294a041257043d338126ea043d34127c8043d34125080341362f25705b34175d2508c803475d25769b4d03412508b4d034125f9088a03b1d4157c0e03412578ac8034165088a3a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 326) (nx := stop_x_6) (dH stop_P 281 1797 [0x867882a7e200ee105ee0a08ee629e859fe812fe774e24e7a1e86a881e26a4e812bf82a779e20e32e57e80808812af86777e2067881774e81e7b0e7a5e80e5c0e7809cf6ffe6ffe2e7bd7a88d2a1e81e7a1e6d0aee61e2b2a7a7a2a1ebb0d9f6e63e81e7a80e7a5e80e7bccfe81a880e2b86ffe7b88ccfe87723e7fcfc766d4e70e2a7e71e7a22881e70e87e7001efc3e70efc1e7b0e0cacaae0b477809cf2a1e2b4e2a2b2b0e2a1e2b0ebb882a8dfe2a2a663e2a0e2b7b7b2a2a86ffe3e20e34e508088d82a774e26e31e212fe2e70e83e74e1ccbfe2e20e2a76a6a3e20e2a2e7d60677122660e566008e70e033888e1a1e71e2a3e70b1f1e71e7b3e71e7a1e8de0b0671e7b771e20e2a1e7003e71e2a33888e1a00ee5da880e54c4c9e51e4c6651e4c1eda1e53e2881e2111e7880e24c4e20eda3e4b1e4c1e4b5e2dcafe828242fed11553e2a88aaaa8cfe8bfe10e53e21e51e2a2280e2abfe22abfed10e50253d11e510eaa0c0c3eaad8afe60603eaa0101b8fed122aaaa5e5aa5e50eaa7a7a23d2089fe155110d04c22d30e23e311ee015e00e4c0e3be03d2d5151105151102e233223e32e2511558e3c0e21ecb4e2511558e1a2e20e1a0ebb4e20e4c558e1a05ee8a04ee10eee011ee11e4108ee6551e855da4e5331e1a3e50eba2e56eba5e54e5ad2e3b550e5a1e02e57e3d18fe18fece0551e3d51e02e53e30e4c00ee0,0xa1e1de09e114ee02a2a6e50e32e2a2e50121550e12e35e57e3a2e1005566e38810e84e1a1e6a4e1a6060016001a1ad0226550e14e533e5006e70eea36e78e31e5a117e70e2a0e72efa73e7a5a5a0efa007e75e7a76e0170e5c5e0122a1136f9bd5a32b2b9b9b3312218e30efa4e9b5e368a8a221602b2b121225e11e23e12a2a3e2be10e78864e26e0a65c5c01ee3ad7e3a06065e31e10e20bee172a72e2a05ee2be19e600ee203ee0a3e70e5c9e71eea0e2a1eaea666e0b3e71e7a0e64eea0e7a8e702ee3ad107ee606ee0a0e127e172a72a3e10e2a00ee70e5c5e71eea0e2a100666e0b3e71e7a0e64eea335e03e71e7a6e82e61e5c8e71e103eeba00ee203ee0a00ee3ad107ee08e3ade0a05ee1088686e3be12e3b7a7aae5336e7a9e36e51a1a37e1cbcb9e53fafa1646e12e5a9e09e32e10e3a8822cbfe21e120e10e22e10e2a1e10e2a1e10ecb8840e1663e2a0e2b0e15e0114e7001e7b0e03a3a6e0bde11e20e11a1a006113e27e19e81e7bde21e92e218fe18fe1e70fe5318fed31e21e90cefe030d018fe3e21e9de28e13e7b7e0b4e08e133882e2a9e23e7fcfc32e78e34ecaae70e12fe0d68a8a68a21e77a7a3e71e01e7b9e028ffe2b2b8efed2a2a01e2a2b2b2a2a1e3cdfe2a2e32e5a2e2ad2a2a312219e32b2b2a2a5e7b62a2a5e32e204ee005ee21e39e068a8a2212d600e2b1212ee17882a09ee0a0bee108,0x1e12e51e3a222e52e1663e3b2e2a50e13e50e17ecb2e2a06ee101ee20e10e23e17676e1a5e51b5d50e1667e3b1e767e75110e2a10b0b0e68e7669e7110e2a77ae0b660e71e11e22e1060601ee02e13888e1a3e5444e52e1b0e1666e0b4e7666e75110e2a100666e0b2e7110e2a77be0b1e1b1e71e7a6e82e61e1b6e79e15e22e1ce21e2c1e23e171a76e1a0e006ee19e3a6ecb5e16e0b93fe71b6e17ecb5e3a9ecb93fe71b1b67600ee105ee0aae3a73bfe75dfe5e0a03ee101ee0a761b1b73bfe75dfe9e19e2de19e3a71a77e1ad3bfe1a61b1bcbcbd1a64292fe5cfe1e101a05e1a5e21e2c0e01e72e131a72e1a5e71a1b5bfe1a61b1b61b111a2d1b5afe1a661d1107e17e0a1e1b5e17e0a1e1b7e17d7d7e0a5e1781b1b7e0a06067d7d2e1b8835e101a02e1a4e16e3a3889e1a1b88661b1b1e110ee002ee22e1efe0e02e211ee1791fe7d09ee0a0aee16e1b7e27e1388d9e17d7dde0a1007e11e1b1e07e25e11e1b7e0a0e14e1a2e11ecb8e1a1133e16e3a5e5a1e160061e1ae50e390fe2e5337e24e31a1a0067e21d88022cbcb7e5881e1a22cbcbbe2388ae1ad7707e1388ce1a0e11e321e3c3e2d888e3cae51ecbae1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := dS 1625 [0x769d034125779c803381270341072f257790b8284125080fad34125703417bd85703412c5d57ba03417b57b903417b250803417a7b2508031817b257028341db250836d041db257092d41256092d41db257092d341db250803181db257063d3412d850810d063d41257063d417a2570341272f257e3d031815603418b2dd578dd03418b57031818b56034122dd57031818b2570341bee25703412892f5703418bd85701a4125ec703bd3412d8508ba03418b5703412882f5726d028341250871e0341257e3dc8034157c803418b57c826d0342577806a3412508077e3412570341ffe257a878033812778032a1267832a1256078e34125778028338127780341e8250803abd41257b9780284125080dad341257c8780338127c8780338125083a78341257b3e0341257780b82841250878389412570331d41257780331d41250894e034126b991d0341250891d03417a2508cb0338256cb780338265ed03448257034cfe4825703384825610d03448257028344825779d034482574c0344825703448872f25701c3448257a8034482570349948257033814825702834148250801c341482508b903448257c803448257034487a2570b8344825778033848264c780344825087801c34482508780338148277801c3412508c878034482508780b834482508cb03448257c8e0d780312508e0dcb03256e0d0348256e0d03148257,0x3a0341625083a318125623d31812560b9e341257c4d0b83412508e4d0b8341250866d034125750d0b834125080b8342a9570341278d57fa0b834125080b83381625080b8412b257a1d0b841257880b82841570b828416570b8283812570b84e825654d0b8412570e94125688d0d034157d9d0d031257d0d03381257d0d0318125772d31812568803894125080b0389412508038941253b0803894162508ea089412570288941257389181256fb0341e82508fb32a125679034112d277906a341250879f6d3412571fd0341257790341232d7edd03412577903d0412577901a412577901a341250803412792f570347ee125779a8033812779032a12679035bd412779ead34125751e03412579dd034125703412192f577902833812704ae34125779b902841250879037bd412]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 326) (nx := stop_x_6) (dH stop_P 328 2168 [0xd3886601221168a173e07a7a3395fe3775a5a0e0b005e70e1b7e71151b1b70e1b6e0b13e71ad197fe4d7fe4a66d415bf5a1e00e2b00d3e32a2a0e394fe332e5ad6692fe005a2e35115330e144fe2e32b1b1bd2e1bd2e1b6e30e23344fe35a5a5cfe1b1e303ee017ee2fcfc1212a2a110100502ee101ee3d0dee304ee1ae21e1afe8e2ae32e2330e13e81e3a222e52e12e3ad772e51e7a3e51e12e3b7a7a4e52e10e20aee17885efe1e107ee20e11e7153f7e5d8850e10a0a6e0b2e50e196fe152f3e5d8852e16e52e7d88e751152cfe710b0b0a0a6e0b0e870e8adfeb2fe0b6f0e88efa2cfe823321e71e7a0e84e3c0e8795fe1e723e72cfed88dd7883c3c2215115770e2cfe0e80daf2cfe2b2b32321e15e5222e57e12e3ad77ae54e11e1b4e3110e25e11e201ee13c3c886388ae306d8fed7feea88538831e8771132e7d88e75113d31330a0a6e0b881b1b0e8acfe330e82e7a07e80e1b3321e75e7a10e84e3c0e86d7e75a381b1bd081b1b1221511371e3886e3de17d6fe714bf1e15e22e14e23e131e11e5b9e2d1b8adfe3bfe91fe1bd294fe1bd4fe2cfed3fed1fe1b1b44fe01ee13c3c1a01a3d5fe7ae3111e32e10e5b2e21a221b1b2cfe1a662e1bd38acfe5bfe0e1b81b132d335a5afe1b1b144fe7e15e31e1b6e2be3a1e1b3e381a05a5a188aae107ee32e206ee303ee1788d04ee202ee0ade10e7881a38836e28e3,0x6a5e8d12a2213a1e85e6a2e800880e2a0882c9fe88ddfe1e10012a1e7881e5fc60155150d18fe18fe0a155d07e53a53d0e5d19e2a2e54e3ac8fe0e0a2a2a06ea88532e81e7a7e80e1b0e7816dfdbdb0e8b5edb1e7a2edb08ee61e2b2a7a7a2a1ecbb9fe6e61e81e7a7e81e8b880e2b816cf8b68b8b1e251153e2d26e30d0606d632e2333e0a30671161e5444e50e8b3e71e51e89c77333e01e71e7a1e801ee0b6e2d110ee005ee3a4e81e6a333e8008088d82a3e30e03fe002e1a0e03fe0e2a3888e1a1e2ae3d20bee03e26e37e03e82e34e7a3e80080886863e35e29e3d100ee0224e54e31e03e53e36e85a5a2e3005565e33e14e38e800886113e33e1336e8001011167f12a3e383e1d813e83a3a4e14e1a0e80e1a0601160e11e01e3a0e2a3888e1a3e14e081a1a317e00e13e01ebbeaea1e50e0bbbb5e5003e58839e00e84e1a2e87e1a2e7a0e84e1a0e81e2a888e1a85e1a0e8334e01a204d9fe8a66461d08ee11e3a1a1a006e506ee10e1b4e50e11e31e50eac4e53e1d151a1a006e51e30eee0de210fe10fe8e29e1225e1d11e35e1098fe031e06e1dafe34e110fe3e14a4a3e10e1b5e11e1b0e03e3ade700e1bbbb0e37fe599fe7e1a7e50e66e5d1dcfe02d8814886645e12eea8834eeadbfe3e16e5bbbbd8fe066eaea161f2e7d34e05115330e171e31e5a11be70e05e3d5fe01e2afe1a088511507e1a221a37fe18,0x66881e8ae6fe81e1a111e8a117e1ad7a88d2a1e81e41e6d00ee6d442e1a88dcfe2a7a7a2a1a88d4efe5e6e2fe440e2b1ebb4e2b0e5c2e1ad1e1a00ee104ee69e11e416e61e51e855da2e51eda1e50eba2e56eba3e54e5ad0e2a55330e66e57e3d18fe18fe1e8a4e51e3d53e62e53e3d2a2a5e62e51e2ae3d203ee60aee321159bfe7a8ffee1fe500160d02a2a061000e2bd060011d210680d17af3d155d019afe602e2a1e2b00e2b2a2a0ecb663e0d6443e1ad1e1add6010ebb2b2b1e4d43e1a97fe2a2a0ebb665e1ad2ad2aae3dd09ee05e62e02e601ee30e1a22880689e10fee02e12e200ee0100114e54e82a0e51a2a9b9bbaba662d251e06e51e8cacabe51e8338866881a1a002e50e5a7e31e14e32e5a1e8b110e5abe32e14e32e5a1e8b2e11e09e70e12e80e03a3a6e0b0e107fe07fe1e10e83a88defe180e13e80e11e3a1a1aeaea6111a2a11664466eaea25e16e8008864e13a335e52e5a2e30e8b4e5333e53e07fed881a1a0052550e02e84e51e305ee0226e35e07e202fe02fe6e2111e06e546e751e07e537e78e51e8b0e0aeca4e16e3a38830e11a1a0e03fe9e11e8b118e2a5e00e07febbbb003883e1a7e507fe07fece52eea8834eea4e50fceaea67705ffe11004e7113be7d7e351154e34eca6e704e1a511887e1a1e8002e82e71157e89e71a882a9b9b6866dffe0edb8b8bd2e32a2a1154e3885edb5e32e1,0x770eafe0e7070d77dae3dd21ee01e2aebad208eeba09ee00e59b9b7e51e9b6651e9b1eda3e52186f0caca662d22185f066441d10edb2a1edb9bd0edb0eda3e4b1e9b1e4b20022b2b183f0caca662d22a9efe8aaaa880e2a11d4e2a7cfe2aaa2a2ae5fe0eda0e2a2eaa2a2ae9feae2a202bcfe2e2a0caca662d23d9cfe60155113d17e8dbdb5eaa1e2bbbfe66e4fe60ecb882a2a3ecbe3fe6001a1a2b2b2e1ad1e1a0a2f9b88dadae8fe8ea0eda2e9b0a2f2b12fe12fe9bfe2a2a4b9bdada9b9baaaa0e2a9cfe2a880e2a2eaae7fe83e2a1eaa112a2a4ffe2a2b2a2a9afe9bd]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 := dS 1608 [0xa034112d272fd0341257034121dd5703412bd85703412b5d57031812b2570e9412c25776d03412c2508031812c257a1d03412d85080341f52f257f5d031815603181b0d5603181b0d25703cae4125705b32a1257d903190d2570338190d2570318190d25744d31812560341fee257377d181256ded05b3412508ba034122d57ba03416f97ba40d0341250803412982f570341295df9703412992f57034151d657d903151d25773e034151d250806e034151d25080318151d25733d31812560341a52f257f4d31812560283bae41576902834167036bd412570283416f9781e0341257028338165702832a125703413fe2575fd02834125080341d62f257880341e8570341e8657d9031e825703381e825701a41e825786d0341e8250882d0341e8250803181e825703410fe257b9037d41257d0e0341257b9047d4125703dae412579bb90412579bb90416250803412c3d57034162c3d508b90412b257b9a1d04125788b90284157b90284165754db904125702841a62f2578803b1d4157d903b1d125703b1d18125788021d3412508021d34162508ea021d41257021d2841257c8c4d03412508c8e4d03412508c850d03412508c80342a957fac803412508c80338162508c8032a12578804d03415704d033812570341962f2570341372f25752d034125752d034162508880341dc57d9031dc25703181dc257883a03412508,0xa80e941257a803416f97034112d2f97089e4125616e34125687e341256a839d031257a803fbd12570383d125d5d78806a3415706a34165788a806a34150806a34112d250806a34125d5d0806a383d125764d041256a864d04125701d0383d125701d06a341250800e031232d66dd0341232d703181232d6d9031232d60318123dd603412a95703412a5df97034122dd85703416d8f9740d03412d8508d903d0125603d018125601a4165601a4125f97d901a125601a41254dd701a18125649d01a4125701acbd4125701a341657b6d3181256d4d3181256033812a9579b033812570e93812560e93381257a80338165703e1d1256a803e1d125706a3381257a806a33812508032a1625769032a1257a8032a1257cdd032a1560397d2a1560397d2a1257e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 326) (nx := stop_x_6) (dH stop_P 417 2160 [0xffe2ffe8822ffe2ffe6ba83e64e83efa0e68e8a11eeae6fe8a8a899fe08821a88dbbbb3e83e7a0e65eea0e61a1a88effe4886bbbb1a1a0e8edfe21a1abbbb7d18df0e8a0fe1a1a88664dd12210eba0e51e6dd5eba2e6baba1e60d0202d21a1a88bbbb3e21e7a6e8002e1a5c5c8e1a6ea2edaeaea677110e9b2eea1a1ace51eda6eea1e52e71e4b4e70e9b7e7ea3e72eea1e9b60eea00ae76abab61151eaa1e61a1a0eaa0e877aa611e2a7710eaa773eaad5eab0efc2a2a0200e7abd122aaaafc7e89c9c1e7abd6eaa1a9f0e700772e0fcfc0e1b2e77ecb51fe770a4fea0e8eaea0a4f77da3eeaecfeaa2eeaaaaa0a3fabea770efc2eaaab0a3f77aaaafcfc1eaafcaaaa1a7f0e70eea0ebb6e71e5c3e77efe777a0efc0e60e4a2ebbfafa6001e50e14e5333e75532e58eba5e54e5a551e3d5002e53e301ee0ecfe7713a7a1a770011a7f1a775570112aaa701e72ecb4e7d7447751fe5e7ddca0771e412ebb7efe1a2ebb5e1a0664464206644641affe06602d264288aaaa0e82a2aaa1e17e2aaa2a2a2d066064423885568a100663e02e1a98fe0fa3e32e8a22151153e02e8a2e01e81e50e81e12fe4e53e86e52efa1e8ad6e1a1e56e7a552efa3eda5e53e71e7a7e83e4b5e77a7a1eaadab0eaaababd0c3faaaa0eda20e0c1eaa5eab20027a17722e7a551eda7e51eda3e5deba4e54eca3e57ebad5ceba5e079ffe50e7a0770,0xa2e53e13eaabe10eaa088213a79feaa2e16a4e86610eaa2213a78feaa1e85e6a3e80eaa0e80eaa088281c2f0cdfaa6e53a53d0e5d1ae61abf67e3b1e41e7a6e80e8a0e81a1a882b86cbcb1a881bff2cbcb1e251153e2d25eba2e62eba0d3e260e201a1a21a11213a3a1e21e7a6e8002e1a1b1bae1a6e2d110ee005ee3a1e2aebad208eeba09ee05e29ebad102eeba9e003ee19e700110e01e73e13176e1a1e13e8a0e22e09e18e76e87703ee1de7be3ad7e3a9e71100ee3ad107ee606ee0a1e21e7a7e82e8b67e1a01ee3a07ee05e603ee0771222e10fafa0e3a1e7a1e57a11e7aaafafa3a0e70e7a1e5116602321d02ee1aaaa1e507a7a213a7a17e7a0eaafafa3a01ee10eaa1a1a882aa883a2e10e83e11e2a2213a9e12e61e2ffe8824e10e82884c4c664de3ad17e61e1a2021102ee3ad107ee606ee0a3e21e7a7e82e7b69e1a00ee3ad05ee3a0eee03e51e4b2e12e50e10eaa10eaa0e13a41feaa232fe32feaaaa0e10e32feae13e4b1e3a2e10e4b5e13a0eaea277feea55112e50eaa2e51eaa07ee51eda6eea1e50e151e10eab9cfe1221e50eab880e1ae5661e00e9bbbb1e50e8a5f0fe3e1a4e58a8a0e04a4a0e0252e003ee3a3e11eda5e532feeaea60eda4b4bde16e61e1a8821a88626e8111eeae8fedada22da88eefeb4feda84e7a1e86a5e81180eaae7feaaaa22aa88a1fe76feaa3e80eba0e50e82e6baba0e62,0x8ee5a00ee3ad04ee3a0aee305ee13eaa0882aa883a887e7aaa883a1e17a7a5e8a2fe12a2213a2e80e12e8aaaa4e8f9fe10eaa22aa883a7f8fe328d112115ad49e19eca00ee4a05eeca00ee3ad120ee03e1f9fe06ee1f7fe3e1aa882a9e1aa88aa12e3a2a1cef1cdf2a43e1d1e7ad12e7a1e3a5e1ea881a1a88d4883abe19e65e1ba88ba1e601ee1d1163e141eead111e8668e10e6881a88d166ea02ee3ad107ee69e3a1ebb112e6ead61abbbb2a2a4e1a881eea4488411a1a664e1aead61a1a8811eea1ebb2e6eaea662eea5e1a11aaaa7e11eaa4e12a2a0eaa0e12a2aaaaa2a2200ee3ad121ee002ee3ad04ee3a0a7f0a7f7306ee0a05ee1088689efe810882cafe881c6f3e1ab6e1a5e13888e1a0eee18a882e1adbdb5e11ecb0e11c4f3e1a7e11e8a9e10e8a02ee1a0e1552e86e50e22e8f5fe88f4fe0e51e9d11e83e91882bfe2bfe4efa0e15511e92e8ad8a81176f55165f2e53e3533538a8a0e599be53e11c7f8a8a2e59bd661e51e8a12214e8a01ee1ad5506e155113d0e51e155d011551a00e53e12e200e589fe21eab110e20e3112e31e13e8a2e10e51e3d1a10e0110e22e355331e5acac334e53e8a3e511d352e31a005255ae300fe00fe14e303ee014e37e01e12e39e95e30e7c5e31e51e39905ee0164f5e32e97e01e53e37c100992e31e53e3114e03e5994e32e14e01e11e82e52e80e2aae52eda3388663e2,0xe13e81e3a0edb1e2a2e1663e2a2b2b1a1a80e50eaaae50e22e8aa6e55e82a2a1e500ee104ee69e11a88516e611ee17882a09ee0aae122ee02e12e31e11def1e5881e2a2e51e1ac0e855331e5d10e33e8a3e511ac2a2a004e2a1dcf552e30e51e6a3e53e82bfe2bfe3e1d7eeb5e5aefe9b7e89baefe1e52a4e9baaaa0e2af4fe552a2a1e82a2a1e8befe2a1e59baefe52ada61a0e515770eda2a2a8a8a2a2a0e4b1129b2a2a1a1e51e8a15514e8ace1a7e25bb1ddf52e205ee0a08ee60e5bb9e5d51dbf2a2a663e3b2e2a5534e51e3d0e32e58e3acac0e3bd1a50e03e531a66400e5c1e101eeba03ee5a106ee5a4e3113a3a1e31e14e32e5a1e8b3e1ce3d107eeba3e3a02ee31e101eeba03ee5a1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 := dS 705 [0xd903180d257dfd03180d257079e34180d25080318180d2570341e62f2570341952f257059e412560341172f2570341e52f25762e04125662d0318125762d049e341250862d0a7e34125080341472f2570341162f25706ad34162508d90312a95708ae3412a9508a6d03412a9508a6e03412a9508031812a957a6d03416250803413cd2579b03412a950803413cd6250805ad34162508fa31812560341a7d257fad3d03412508fa03412a9508fa9b034125080341a7d6250831812c2d5603412c2da9508d90e91256b9d0e9412570e918125659d0e9412570e915d412576902e0e94125086959d0e9412508690e915d4125086935e0e9412508d90c1d12560c1d18125630d318125669d2e0341250830d0e94125730d0e9341250830d0c1d4125705d31812566995e03412508005de94125703181a0d5603181a0d2570318148d560318122d25798d03416279b034162f908e9d041256a87fd034157a869034167]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 326) (nx := stop_x_6) (dH stop_P 480 719 [0x8865e202ee105ee0a08ee67e3ad1e3a11be3a60061e28802883e71e7a6e82e61e4b8e73e20e7a2e54e80080886867883e282e212234fe0112a1eef0be10880e2a0882126f86e11e802a2a0e855aa0e80aa113adaade3ad7e3a0600e2a0202125f88fe111edf012211aaaa01e81e7a6e82e61eaa1a1a882866aaaa2a2a2eaa8152eaa815122aa77a4fe000ee3ad04ee3a72a72a06ee0a1e21e7a6e800808868683e282e2abfe3a3a210a0ad31ebf15a5a234fe2d28cfe3aaa88aaaa883a2a2a2d166aa0aaaa215534fe055d8aa2a2a5e5be37e3a16ee0882855028bfe3a9e19e65e1ba88ba1e603ee1d1e11e2aaaaa166fdfe0e10e2a48840e14e3a2b1a1a2a00ee3ad107ee69e3a1ecb112e62b2b1b1b2a2a0e1a4e2b1a112a488411a1a664e1a61a1a4411a112a5ecb00d6cbcb1a1a2a2a5e1a04cfe13a72b1a41a1a1418441a1a10fcfe1a13a74afe9e107eeca2e005eeca00ee3ad120ee000ee3ad04ee3a71fe71fe7306ee0a6700e8b1e11e7a10e3a2b2bd5e148840e11e3a1a1a440e2b3a2316644660e8b3e71e7a13a3a1e0b5e11e8b0e13a3a6e0b03ee3a21ee060200ae11ecb5e1a0e11ecb3a3a3e1a1e2ce3d203eeba0aee35e2be3d1de2a8e3b00ee3ad04ee3a0aee36e54e3ad19e2a6e3b20e517a7a15fafeae51e7ad503fe03fe5e251b1d7f52e205ee0a08ee61e52e84e7a11e83a3a0e93e80e9a2e8aaaa22e8,0xde105562e50e8353e155de3aca5563e52e15561a1adada01ee3ad6e3ad53a05563e5111e81e7a6e82e61eda1a1a882866da1e21e7a6e80080886865e202ee104ee69e11a882b16e601ee19e704ee100]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5)))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 stop_l_7_5)))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 812 = stop_d_7.length := by decide +kernel
def stop_d_8_0 := dS 1620 [0x87c0341625087c033812577c03468257d4e0341257f0d03412576c041256070d412560b080312570803162576908031257e5d080312570803125f97080355d1257a8080312570803991257ea080312570805b312570802831257c808031257080b83125708fb03125779080312570803125ec70878031257084a03125708f803125708490312570a080312570803168257087c0312570ca312568858034125080b5803412508580341253b085803416250869580341250858034125f908a858034125085803412d85085803381257ea5804125758041255dd710d580412575802841257c858041257580417a2577958034125085878034125088a580341250858f8034125085808031257017d34125758017d341250858034125c92f0852e034125700c3412575800c34125085803412b82f50842e03412573ed03412570341d7d25788eb03412508eb034162508eb58041257034be412570360d412578803094125080b0309412508030941253b0803094162508036ce412570341d41257ea0094125702809412577903094125087803094125088a0309412508f8030941250888c903412508c903416250869c903412508a8c903412508c903412d8508c903381257b9c9041257c90b84125708c9031257c90094125715e034125745e0341257c6d03412573ad03412577ed0341257034118d25705ec903125758c9041257,0x8a490341250849f80341250808ad341257011d341257880a034125080a0341625080a69034125080aa8034125080a03412d85080a033812570a05b3412508ba0a034125080a02834125080a4903425703417fe2579ed03412570341f7d2578ed03412570a039ce125701bd3412578803416825080b0341682508034168253b08034168625086ed0341257d2d0341682508034161d257034161d6825084ed0341257fc03416825080341da2570341da682508690341682508e5d034682570346825f9703416825f908a803416825080341682d85080338168257ea034168250805b341682508ba03416825080283416825083904125639041682570594125605941682570593412577903416825087803416825088a0341682508f803416825080a03468257887c034125]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 812) (nx := stop_x_7) (dH stop_P 175 5545 [0x226bfe5e56c51e6c012f012f4463e21e6c001e6c5e5b3fe5575fe54d0e57e2ab0fe2a3e201e51e2a3e590e50e2111e2051e2059f20b1f292a2a01fe01fe1e2a1e2d0e2422440e2442e20b7f1121e41120e06fe20e31e456c6c0e5066066d2e44e200100d0e255441e54451e2a6e51e492a2aacac1e2a6e56c6c02a2a660e2a61dfe1dfe2e4245fe45fe0045fe45fe221dfe1dfe01dfe1dfe01dfe1dfe21dfe1dfe6c22d6cd440e1dfe0e431fe2e6c2e466c40e36c6c26c31fe30e412efe2efe106c03e6c26c21e6c1e473fe429fe40e6c1e31fe0e3445e256c6c3205ee030dee06e20e00e6c220022000e23e4ad8e0d77d6e5a0fee09c5e040fe0449e007ee3d0e0d2b2b1dfe6e5a23ee32e6db660b6f2e62e4ae633fe662e45e245fe6c6c39e0301ee06e20e00e6c2200220e00e33e203ee046fe0e01e26e5a0eee3ce21e6afe2e01e22e04e27e0d3e0ae126ee07e12200222e0fb2e0902ee000ee104ee609ee0a8e1441e2dd1e292e1fb2e1d62e21e6ad2216fe1e6aca0aee0d0eee0100e23e6a40e0d0aee07e21e6a2e200ee6d6edc0cee23e6a441e2dd1e292e0afb3e66e25e42e22e0a05ee40fee26a0e290e20e092e0afb3e62e27a22d001e210e090e06a7a7a0e22e4d4422caca13ee0d05e417ee05e21dfe6c6c36e01edc01ee06e2002200220022001edc3e206ee01e0bfe1e25e32e20cee0a2e04e29e001ee35e4a,0x50e6a1e2d55eaa9abab01fe01fe1eab4e26e5a22ee34e2bcfe6e48e0affe0e014ee12e42e1fb110fee4a10ee2d2e6a5e4dae4a150e20e6a8e45e4a0aee43e521e6a1e40e4ad1e02200e6ad2e420e6bdada065feaea9a9a6b6b116b6b90e6b7bfe52eda1eea20e6b4dfe50eda1e2ea065f6b6bfe0e6b2aa0e6b0eda2eead6b6b46b6b46b6b96b6bd6b6b440e6b200226b220c5e79951e0c1eeb1e50cae7aa20e0c33ebeb5a5a0eeb171e244220e740e76e26b6b0e26b0e4b5a5a1eeb01eeb0e4b3e2d772e2112e6b1e4b1eeb2e4bd771e54b0e701e2d7e76b220e6b225eaa05ff3eab221599aaaa6a6a1eaadd1eaa112eaa1eab20eaa7afe5aaaadd3eaaab1e20202ab05ff0e2a22a23e11e44e12e4a05ee12e4be1ae44e12e43e103e11e44a4e0afe220112e7d2e6a7e4dce4a10e6a20e6a8e410ee4a2e50e6a0551e40e4ad1e09500e6a1e41e25e42ae4a2e2ce4de20e4a2e2d2e21e43e20e4a5e2d0e5d55e46cfe01ee4a97e42eea262556e42e4ad45e51e44a0e6cfe001e6255262004eeb1155e31e535e705df05df7e0d6b6b24e32e5ad772e03e21e02e71155e31e532e70e024e33e2d6b6b21e3d321e32e5ad77d77442e70e20e01e21e6b5e31e531e0ce76e32e5ad77d77442e70e20e02e79955e31e534e72e305cf05cf08e76e32e5ad772e02e22e56c26c6c5b1fe74fe2e26b6b2e22e6c0e205bf7a7a20e6c0e35fe,0xee00e1c004ce024463e400ee0d0e5d5d55451c1c41e6d9e626642e6d2e66e5450453fe4e628e60e1c0e64ae691e60e4d2ad2a6e5a23ee31e62e41e66e47e63e4d77d425e4d7e40e5a20ee00bdf4ce321e01e533e708e7111e38e02a1c1c24e37eca2e20cbf7721e01e530e70e06e72a1c1c21e3d321e32e5a677447e7111e36e078fe770e20e01e5377000e208e70e1c6e35e76e32e5a677442e7b4fe770e20e01e5330e2a8e76e37eca5e21e2a1e36e077fe7704fe22d4e38a8a25e0d03306ee0d05ee0100e20e00e8f0e095e300ee000ee1dae166e10603ce140e1d8e14bfe6110e04e103e11e310e0afe5e02240e170e0662e76330e2a1c1c71e34e601ee00e700e7116e30e21e7001c222a3e5a1e00e0b2e02e20e62e766ae010e71e00e7071e36e00bee115ee05e15e300ee0d2e6ad7731e6ad677d18fe18fe06a6a3e32e761e6a0602e610e6a20e6a1e30e6ad0e6a991e6afbfb1e6a660e06a6a2e70e6a0551e3d00d5e02740e6a0e70e00e72e62e76e36eca6600ee7000e2a3e34e097e73e3774e60e01e60e72e600ee76a0e76e36e01e56e5a22ee010e021e6a4e300ee07a2efe2efe2a6e5a22ee010e020e06a0e09be333fe3e07a77d10e320e36a0e39ce5a00ee305ee417ee31e5dada221eda1e26b4e250fe550e93eda9eaea0afe0afe1eea4e50eda6eea4e2955d550e25e54eaa552eab5eaa5e2aa4e26a55995,0xd000aee311bf0dee01e2de8a00ee3be2d0e293e3d2e8a4a4a5e203ee309fe0e32e1221d99d12214a99d4ad4ad992e1d1d1d4a4a1d22d22d992d2d20f0f4a4a2fb0a0a0ecc20e1c10af1c6bfe04fe221c1c55fe512fe83fe54fe2204fe6bfe6b26b21221bffe572e1cda7a7ada1e04fe226b6b2a0e1c41cd2e04fe6650e41c1c2002001e1cd71e1c20e2a88fe2e20e2a7e72e2a72efe2efe2e2a2e70e2a42d332a2a661e2a40e74e2001e2173e21c1c0e22ad225a5a1e04fe004fe04fe2241e76771e582fe8e7d773e203e71e1c77a7a4b1e04fe1e72a221c1c0e2a87fec7fe2a57fe2a4d2a2a86fe1e2a222a2a43fe0e2a62a2a41e2a81fe22a2ad2a202a0280fe2a2a22a2a12216a2a2a992a2a6a6a2a2a02a2ad2a2a02a2aaa2a0e6f4e2aaaaadd4425a5a32443afe1e340e3122352fe116e342e32a1c1c2a221e366d2e44e3131d3d0e3441c222a2d2422e5a3e30e7222e41e54e3d7e7d772e2334e7116e31e7d2a440e2a31e50e32a2a0e31551e2a1e33e2a0e3d220e2a1c1c0e32e5a2e462a2ad22a5e36a2a2ad2a2a0e31c22d1cd440e2a1e5a2e3c4fe3e461c41c1c5e340e312efe2efe3d1c32e1c1e30e1c5e36c6c0e304fe22d4e35a5a8e025e085fe03314ee0c1fe11e09a9a1e051fe00e04fe5e300ee05e254d42e26e602ee28e645e64e4ad5e2d03ee24bfe1e65e2d4d2e2be44e216ee0226e049e01e55e4ca13,0x31e2dd1e2999e8a8e292e3d2e30e292e2d2e2d0e13e2330efa8a8a2e2d3e71151e8a09ee2d20a2e29203e21e16e8a0e0cfe6e13ae106ee8a0aee310bee31e9d91e82e90e8a5511e91e8a5e52e38a8a5cbfe00ee90eac11252511331e9dd1e8a3bfe5251e3253e9d9d4e92e32e9110e320e3905ee8a0aee3126f0bee31e22e81154a4a1e26e4a5afe4a02ee2de4a662e4ad20e10e230e2d0e217e23e4ad4a1e2ce19e4a8e130e1d0e127e102023e02200bee11e61e9d115511e92e4a995e4ad2fe4a112625112e8a3bfe6dea8a8a0e95e5050553fe0e4a1e0250026125f07ee91e6fa88d04ee8a0e38890fe0fafa131f2e32e4a8cfede4a661e8a20e8a10e8a90e8ad6e8a1e026e8a9bd9bd6e8ad5e4ad5e8a10e320e3d0e394e8a0bee38bfe0dee39e19e002ee25e15e3be08afe03ee11eec2e03eec1e22e81132e7115088303ee22e10fe2de0a1e0d20e10e230e2d0e2d20e03e2cc0e0a0e29092e0d0d2e2de303ee005ee25e02fe90e089fe205ee003ee10d0302ee28e1d31e2dd1e2dd1e24a4a5e22e08fe200ee0a19fe0e11e95e3ce011be0110e20e024e3be0c9fe0dee07e21e91e21e90d032e21e901ee21e30e2d0e2d20e08e201ee0a47fe0e0a4c22d30e2be8a06ee3100e20e0d0e091e3ae0c8fe0dee01e25e32e7fafa5ae38e202ee35e2332233223e30e03e225fe0e3fa22d001e210e090e0d330e25e36e04a4e0,0x178f0172f016ef1e312af00d3e07a88d00d0e0d0e0d0e0d1e3d7e5a0cee00e414ee3d2ad2a5e46be0660066006600665e47e06600660066000e64e41dee02e81152e25e0d1e0d001e27e3d7a7a2d0e80e24e35eca4e201152e25e0d1e0d00224e34e0d7a7a2d021e3d321e32e5ad020e07e21e7a2e24e0d1e0d0e00e20e05e20e7ad7a7a4e32e5ad020e07e201152e24e0d1e0d00224e32e01e200d024e35eca4e26e5a17ee005ee24de31e5dada22da0e50eda4e2167f550e11eda1120e0afe2299fe0edadbfe6b5e50eda335a5a01eda4e2155d550e25e54eaa0e51e3b3eaa3e230e50eaa0e21229a9a0e26a5511550e6a1e2d53eaa13b3b01fe01fe0e3b162f0eaa97feaa5e24e35a5a01ee8a0cee3d3ce2165f0e213e392e3d2e398fe2e8a4a4a8e26e5a17ee005ee2d01ee32e10e201ee103ee407ee28e12e42e1fb2e190e14e46e2d2e6a7e4d2a22d2e18fe03ee42e521e6a1e4ccfe33d331e4150e20e6a6e41e30e5a0e6a5e4220e30e6ad22d5e4d622d36362e31e232321e48dfe33d3303ee4d22d5e4d0cee4a1e202021e40e4ad3e05e10e2be1788d3fede201ee126e12211221122118e23e9d04ee1d9fe1195fe4e131d8e15dfe0e1d100e1ab5cfeab5bfe5e120e12200e18efe259fe280feabab20bee10e01fe4e1300ee11e8a5e12e38a8a201ee106feae10e2dd1e14a4a1e1220e38e12e205ee8a02ee202ee,0xd011e00e7a37a2e5a4e09dfe1e0e5fe007e3d220e7a6a7a7a4e3aecad2e6a10e6a22e6a7a7a5530e6a1b1f1e6a33a1fe0e6ad5a551acffafa03e6a005a5a2e300552a3e6a66a00e6a07a7a2e2a1e50e6a01e6a2500e6a1e312bf00d3e07ad055d00e7a00e7a22d0017a7a556e5a8e09cfe1e0181f3e0be30e7a9a0e8112e7a9e82e418cf346e32e7a9a880e34e23e8d482e4d282e36e23e5aae35e402ee3ae20aee38e2d3e2d25ffe4e2d21e7a8e26efa6e77a7a5e8fe0e3ce4fe3c45a5a3de249e2443e7a0e33e2d882e2d24e7a2e21e7a2e5a1e38e87e418bf31e43e3d220e44e34e890e7a6a6a337a7a8e82e418af345e30e80e7a9883e321e80e32e5a1e4d282e33e8441e80e3111e3d0e810e7ad6a333e7aae82e4d83e4189f30e42e3d86e3fa22d009a9a1e0d11e010e0d330e25e35a5a0bee04a4e0187f0016ee32e81158e80e1a2e4603e46e2d7a7a2d1a1a2e0223e80e05a5a2e1ad223e02210112a1e2ca4e1a4e461e0d7a7a1ad1a1a3e011a1a1e4d49e1a44e07ad003fe011e7a40e7aca3e00e1a2e461e00e7a0e0d220e7ad1a1a3e012e7a4e1ad1a1a2e0dd05510112e5ca4e1a4e4600e4d221a00d1a1a3e061a1a1e4d49e1a46e0dddd5e4d5e4a3e39afe0179f0defe016ff1e40e4ad07ee4a7a88d00d0e0d0e0d0e0d1e3d7e5a14ee3de033fe00ee0ddddd4d4d4d4d606d06061e300606060606042e0e2fe,0x93b3b660e3b6651e4665525535521e52e228ee007ee2168f0e39e101ee3ae1fb4e39de11e21aee311ee1388309ee0a8e1f2fef1fe2292e1fb2e1d61e2444e21e5130e21e6a04ee5a03ee316fe16fe222a3e6a6301aee37e21e6a2e26e0a0e22e2a3882e2a0aee23e6aa1fe2292e0afb2e0a60e207e25e32ae32e77a7a500ee306ee2332233221e3fb2e30e03e2d222a6e5a1e38e62e41e68e4130e20e36a0e315e39e611ee321e7a9a9a7a7a117a7a10e7a1c1f7a7a22e7a070f3efaebfe19cf7a6b7a7ae7fe7ae3fe22dada0e7a2fa070f24fe0e7ad7a7a07a7a07a7a17a7a40e7ad3efa1a1a007a200227a4e81158227e819bf8788e6fe82a0e0c4e224fe2181e200222e833885a5a881a1a004e27a7a0e27a0883e2d882e2112e7a5e85a1e805e80221a19af878818ef89bfe1e20e4b2e27a220e7a2212215111c4f16a6a1bef110ddd0d0111bcf7a2f3fe27a0e84d4dd842224fea0fe5e24fe1a5f9ffe01a01a199f196faa2aaa18df185f2a2202020eaa2aa259fe24fece122ee05e1be3d2e045e07a7a1e01e81c3f0534e25e09efe1e0184f009e3d7a7a210e80e24e3aeca05ee1f0fe3e12e2f2fe1f1fe5e11adf0cee16100e108834e105e12200e11e310e0afe3e07a7a00e81e0111bdf0e87a7a1bcf21e81b7f24e35ffe1e89e0e9fe1e0183f3e0be31e56e5a22ee0d11e09a9a2e6a2e392e0fb2e0d2e045e07ad,0x3e20e0a000e24e32e20e4c338e01e26e32e5ad020e01e216df03e20e01e24e3072f072f02e26e35eca4e2511338e0171f203e10e4be1d4e101ee4ce14e49e1d412e44e103e11e310e0afe5e02200e1d2e6a7e4d5a55d18fe18fe01e6a05ee410e6a20e6a8e4991e6afbfb1e6a4e42e50e6a0551e3cdfe00d5e04c4c00e6a22e7a2fafa0e57a7e520e521e7a1fafa0afe0afe0efaf8fe6b6b1e28efa5007a4e23553550e25e57a7a0e8380e51e3ba3fe55d04e5aa7e520e50e2111e2351e224fe213b3b01fe01fe0e3b2aaaaa0e27a7a4e85e38efad482e40e25e30e9a5e7a13306fe06fe0e31e41e30e20e31e20e53e85e52e7a0e32e5a1e4255334e50e3992e7a933acac0e31e42e3111e32553e84e7a4e82e4d8443e3284e31e80e3111e36a6a1e3112e7a13331fe31fe0e33e41e24e35a5a7e32e7fafa502ee306ee2332233221e392e3d4e30e03e26e77a7a50e4335a5a0e84ae22a112001120e62e70e61e2373e27ad071ffa447a7a440efa071f103fe03fe4e7a1fafa660efa3e4d228efa55227a0e37a227a7a37a7a37a7a27a7a3e51e41e52e41e3b0efa402ee5]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 1642 [0xa034125ec0802834125ec08c8034125ec08a87803412508780349912508780338126780338125710d7803412508780283412508b97803412508c878034125087803417a2508780b834125087803412ec7fb7803412791d0341257cb034256cb78034257cb7803412508034482560341482577803448257780341482508e0d7803125729041256290341257297804125729780341250809c412567809c4125778039c412508694a034125084a034125f9084a03381257ea4a034125084a05b3412508c84a03412508794a034125084a7803412508043d3412574a043d34125084a034125d92f0814e0341257034175d257b4d03412578a03416578ab9034125088ac8034125088a03417a25088a0b834125088a4a0341570341258d570341b2d25704b4125604b341257073d412560341268d570341242d5f9084fd0341257ea0341242d50806ae341257c80341242d508790341242d50888f8034157f8034165769f803412508f803455d12508f803381257a9df803412508f805b3412508b9f803412508c8f803412508f803417a2508f80b83412508f8034142d57a4d034125756e03412574af803415783ef80341250803415a257f803415a250884df80312575c03412575cf803412508f8034ce4125088849034125080b4903412508490341253b08490341625084903425f974903381257794903412508497803412508,0xbc803412508c80341253b08c8034162508c803381257bed034125704d03412578803417a25080b03417a250803417a253b0803417a625080341f62f2570341dc2573a034125723d0341257880b834125080b0b834125080b8341253b080b8341625080b83381257ea0b8412570b82841257c1e0341257d0d034125772d0341257038941257a8fb03412508fb03381257fb0283412508c8fb0341250866e034125703418fe25703efb03125765e034125779a8034125087919034125087903412d85087903499125087903381267910d0341250879ba03412508790341288d50879028341250879b90341250879c8034125087903417a2508790b8341250879fb03412703417b2570341db257063d341257e3d03415603418b5603418b25726d0341257a8034125ec0803412d85ec0803bd341257b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 812) (nx := stop_x_7) (dH stop_P 482 6023 [0xcdde8c7b7b22d6a7a7a6a4d7b7b687b7bdd6dd7b7bd7b7b1e8c1e237a7a233223322323322cefe0e8c0e37b7b4e20e6a2e51e23e0add02a0dd2a770e6aae23e33e21fcf0a0a8c8c0e0a1f5f7b7bae21e90e22e2a02a031e22e6a01ee21e30e2d0e21f4f20e08e204ee0a1e05fed1c22d6ad227b6a1c1c6a1e6d7e60e2776a5e6d3e61e201c1c202028ffe3e621e6170e20e66a0e61e030e6d8e62e20e00e61e200220e2a70e6a5e20e6a7b2d2d2a2a661e0a0e75e21e2a332a737e0a0e00e20e00e22e2a0e7b2e2a1e57b7b2e6a9e20e6a0e7b20e02eca60e76e20e4c22dada075f4cdada227a2dada4c075f12211def5da0e11eda0e4c2eda7a7aaa0e4c1edadda3e4c1eda2002001e4cdda1e4c24c220c5e280e2110c2e25110e512a2a2e0c8822aa20e0c0e320e5a220e0c2e2001e210c3e24c4c0e24c1e4b225a1e4c04c4c221e4b01e2d1e280e2d24b2e21e4b1e20e4c0e50e4c2e4b884c220e4c22aaaafdfe24eaaddaaaa3dfe1e7f1e3dfe3eaa220dd20d02aa2aaaa8efe3dfe11aa0e9aaaaa6a6aaa0e1aa0e6a1eaadd3eaa12a2a2eaa24feaa8e2dae2535a3de408ee242200ee42444c22d30e22e35a5a03ee00cee3d5e0fafe11e09a9a1e01dcf00e4c1e304ee00e21e02e23e3073f073f02e251133ae0d4c4c230e24e35eca0e2176f01e20e00e0a0e0226e0d4c4c21e3d321e32e5ad020e05e2511338e017af20,0xe0122147a7a3e064e7a8e1a3e22e5a8e07e51e33a3a3e0d3e54e35eca5e26e92e7216f7fefe1e90aee220af5e21fbf6e2de94e22e921ff2e21e6a2e21100e6a2a2a12a10e22e2a72a72e2a1e22e6a0cee29a4e6a209f5e21faf7e2d11221e10e3114e20e38820e12e3a1f9f4424e1552e1d2a11d0113e21e1d24e10e22e1335e11e7b33118e25e31e2d323e32e5a0e7bae21e929e91e21e90215f031e04e21e907ee21e30e2208f0e23e9d91e21f8f20e03e23e12e7114e2001e7b0e06eca4e11e7b2e05e21e0d21e03e11e73e13177e2a7e20e2a42207f20e1663e2a0e61e2d13e20e70e077fcfc31e06b6b6e73e3202f371e37eca40fe5e76a6a00e91e39000a0a5e00e21e0d71e0d2a2ad0e33e2a0131f2a3320ff880e2a0e7b8a8a2a2a660e2a62a2a2e7b7a7a1222e2a02e2a0e7b0020e7b62a1e7b22a2a4e7110e2a74e02e7b007a7aae700d773e02771e7b201f8770e02eca1f7f77002e7d2a2a0e32b2b2a2a1e7b1221e2a336e2a4e3233d0e320efdbdb2a6e32e5a2e7b62a2a0e322a2ad2a2a0e39b9b2e27e5a13ee003ee2d002ee213ee17d7d1e107ee27e12211222e1fb2e1990e21122116e211ee172a72a09ee0a3e1441e2dd1e292e1fb2e1d61e2449e204ee017ee202ee04e9220e55a5a0e3770e6a5e23e6a4e32e5a0e7b4e20e6a3e31e7b2e38c8c3d7a22d6a181e2181e3486a7a7a0e2886a0e7a2e6a1e8,0xd36a6c6c3601ee01e6001e60dee06600660e00e6c660066006603ee01e10e20dee1723bf7238f1e107ee29e1234f5e2230f22bf7e20e70e070e6b31e08e7d6b6b0e11e31000e0a9e76e32e5a22af77002e70e0277d770e07ada9fe0efa5c5c0e7a00efaa9fe35c5c228efa0e5c002236f883e7a8a8afafa660efa667a1e5c0e2a67a7a3e5c27a7a3e73e7a74e02e5c000e7d1e026e70e7ad773e023e7a0e02eca229f77002e79bd5a0e32b2b9b9b1e5c12230e9b3e3fafa0e39b9b5e3fffedbdb9b6e32e5a669b4e5c1e9bd31e9b2a2a2e204ee002ee204ee007ee2210f02201ee10e20e11e2ae1fb24e9de11e24e17d7d1e10fee21e9d0e11e2114e97a7a0e2886e9d03ee9112211e95c5c68086d38831e91e21e9332233223233220e9d0e32321e9d112211e9d9e9112211e9d6d2e61e21e91e1f2ddfe20e9d9962b5fe21e9d112211e969e90e10e20e65e9d0e6d6e61e10e20e65e930e6d8e64e21e9020294e622b5fe2e62200e61e15e4d0cee4a1e21e91e40e9d3e003ee1223f1e133d5e12e908ee16104e10221f034e101e12204e1221e310e0afe3e02e33e2d552e2dae16e5a9e10221a433ce51e11e31e90e5a9e3005511e911ee320e31100ee9fb4e31e066e34e50044e10e1a2e01a9e5d552e0223e537a7a20e05a5a6e1a2e15531e961e0ce62e01e63e066000e64e9006600661cee088d7a7a2e5a7e02e1a0e7a2,0x46f1121e2f2dffe2cffe1e2c11221d116d6d2e62641fe22e12212a112a1e6d5e60e10e20e6d00e10e6d0e6d8e61e201120202132f4e62241fe0e610e61e06a70e10e630e6d8e62e20e00e600ee1d8e1de2de3add1e2dd1e2d111e2c3e0a7e17d7d5e0a1efe1efe251f0e2d7e17d7d1e17e23e1d1b22dd22d11663e1251f02e26e13d737e0a0e01e15e41efe0cee4a1e201121e44a0e1efe3e000ee1d02ee11e1b1e008ee28e1441e2dd1e24a111e1efe2e14bfe251f3e2007e11e1b9e11e1b1e0de23e11e1bd1b220e02eca677d06e211332e11e33e3a6e323ff4434e1552e1d2a10e0113e31e1d31e15e50e12e5a3e3220222a2e3d7e5d552e2334e56e323ef440e31e14e35a5a0eee01103ee0245f11e09a9a1e024e305ee00e20e2a02a5e5244f554e24885e06e532d20e05a5a2e2ad224e01e2d01e21e1003e131d5e2a5e01e10e9a1e2a40241f5e00e61e0d13e05a001e2a4e0243f880e2a1e16fe240f39e01222e2a00ae3601e16fe0e021e0ce51e35e06e54e36eca2e121e02e22e31e03e11e3d321e32e5ad020e06e21e38e0220f554e13ae1d9e1d5e10d03ce130e1d8e1610e03e103e1221e310e0afe5e02202e10e5a2e04e11e35e00e59e01e1221e36e029e55e5a2e05a5a7e09e51e14e6a1e38e0ae124ee01e14e305ee07a886a10e320e320e344e36a6e5a03ee30088d07a7a6a006301e3d17ee36c6a6c6ad3,0x5110e31000a0a5e00e21e0d71e02afe2afedd00e1b3388090fe2afe1e32a7a7a2a1e1b27ff7a277f0e8a274f1e2afe06625cf2e1b88122151150e05a5a00e1b0020e1b6256f1e1b2262e71151b1b75e02e1b2e7d1e025e0291f7a7a7d773e02771e1b27ef7a770e02eca267f77002e75a1e3db1b1bd1e1b12235113e31b1b33db4e3233d2e32a9b9b2a1e327df3276f1e32e5a6625bf5e1b232d3d0e3dbdb02ee308fe1fee0d0bee21e303ee027ee208fe4e04e9a13ee1d2ad2a7e11e6a1e4f2e0fe212e3a2a20cdf29e16a6a116a6a7e16a6a116a6a116a6a110e6a1e11e1afed2e19e41e23112136f2e1afe07ee46e2d02ee104ee28e1273f111e1afe2e1264f25af1e2442e2ae11e1b2e35b5b275f26e14e32e1b6e27e3a275f323e32e5a263f1b20e40e2be11e1b2e35b5b32e1221d11d1e5bd5e5b11221d11ddddd1e5b1e2247f112fbfe25ffe2d0fe2e5b0f3f20ccf23e11e2116a7a1e16a7a111e211d7a1e1d30e21e5bd02ee5b0e12211b11d1b1b67a1b1b6dd3d7ad7ad31e5b1e2311233223322fbfe3225ffe322134f0e5b0e31b1b200ee1d02ee17d7d1e108ee28e14275f22272f116e5b262f259f1e2254f252f4e203ee1d7e10256f0d7d7dae24e3a0e3d34e2271f115b5b0e1261f258f22253f1b1e203ee10d0302ee28e1d31e2dd1e2260f257f1e24a4a5e23e08fe03ee0a1ecc2e1221d11d1e2cd6e2c1e22,0xd0e6a3e9a5a5a005a2e6a005a5a3e31e9a002aef102e6a66a00e6a02a02e2a1e2002200e6a1e100e6a1e3138f00d3e05e9a4e5aae31e9a07a7a2acf02a8f0fee34e9a0e310e36abe31e066e35591e56a1e52e30e8ac1e391e84332a5e5d553e36a4e50e80e31e5a1a1a0052553e31e13e3d37e1d32e14e80e33a3a9e14332aff01011d11a330e84e35e9a2a3d32e9a8e66e06e64e9a00660066006600661cee03e1d00e17a0043a3a4e13e02e1a0e03fe0e0d1a1a2e07e13888e1a5591e56a1e5d00461e090eca4e1a0e01ad553e065e53883e1ace588d07a00d02ad1e340baba1e04a0e5a3e02e1a0e82e04883e063e8511888e1a1e11e52a4f119e54411285f7a11911acac0e1270f2a10e40e51e1222e52e12e3ad002e50e16a55d550e135e11e5a4e31e1b00ee51e3284f310e31e1d553e32e5a26ff2a10e41e5d1134e08fe00112a0f029bf032e01121e32e08fed3e01e128ff3227cf279f208fe08fe4ecc265f25df0255f020e9a6e11e202ee11e24e1029af032e09a9a01ee2d14e28e1290f31e228cf283f1e21e08fe5ecc26ef26af1e24a4a4e21000e12e1bbe51e1b28bf1b110e02eca269f773e01e1221e52e1b0e10a0a5e00e21e0d11e01e1d1000e129df297f1e10e1b5d32e102ee5441128af282f11911660e16610e410e61e1d5111e571e00e7d3ae7292f6b6b71e3280f371e32e5a268f77002e7177220e7,0xb10fe000a0a2e020e0d6e51e8b0e02eca2bcf77002e70e0255d550e00e107fe07fe0e100e100112e3a0e8b882e10e5002002c7f103fe2e147a7a40e11e3a1a1a0061e11e03fed11e03fe3e11e8b17e00e1ae7d773e02771e11e8b0e0caca6e0b1e5d51e3b02d0f2cbf1e50e8b881e3b11ce56a55990e5452c3f493b3b660e3b6650e456655255d5521e57002eebd38e7d772e9c5110e310fe000a0a8e02c6f6b6b74e37eca9c1e7001e9cd01e9c88d888b8b0e800e8082f331e85114e80e8b000e82a7a7a1e88a8a88660e86682e8b1b86883e8b2882e71150e85e02e8bce72c5f7a7a7d773e023e80e02eca2bbf77002e75a1e388b8bd1e8b1edb5113e3880e3dbdb7e32a9b9b2a4e32e5a2e8b0edb331edbd3db1e3db1e322ee010fe10fe0dee2293f0e204ee9a0e6ad1e6a36ad0e6a2e9a4e3a1166a6a2a2a12a10e9a2a2ad3e6a66a00e6ad2ad2e2a2e523e6a221e1fcfe2e1fe291fe0a0ad0a0a2a279fe29e9a6a817a186a7a3e9a1e7a5e9a2efa5a5a335a5a3e31e9a8b7a7ad4d8b8b688b8bdd6d2e8b5a5a31e237a7a233223322323322d1fe33d0e38b8b25e9a2a8bd2a2e9a6e63e9ad5e6d3e65e9a6a0e610e630e6d8e64e20202020213af3e623e62200e62e9a6e91e9a02aaf031e01e21e30e9d3e003ee95e9a6a3d33e9a5a05a2e31e9a0d06a02a9f031e01e202021e3139f00d3e006ee9a6a6a332b1f2e6a33,0xfe3e6d4e62e8f443e14407ee1be49e11e312e3a1e48e12e48e1d415e4210e30e1d2e6a7e4d655d2e9b05ee45e51e344fe33d331e410e6a20e6a8e4991e6afbfb1e6a5e4250e30e6a1e26e5a6e303ee42e2331e28e3d2e39e2332233226e392e3fb2e38e4dddd6e5ace020e010e010e06a5e37e0d5e0d01ee433fe4e0296f2e0212f8e3dce01e1ce53e3ac0e399554435e52e11e5a1a1a0054e32552550e3ae109ee002ee22e5f5e0cc5e1ae34eecbe03e50e01a3e535d3e1a03ee5050060e092e00e61e0253e05a000e1a84e01b02a7a7a3e360e04a5e01221511500ae321a1a21a1a0e015ee102a02e2a07ee29e122110e292e1fb4e10e008ee20e13322ae5a6e3fb4e394e32e711501e21aee39e19e002ee208fe5e15e3be08afece1d0e01eec5e251132ae02e23e06e60eee20e00e1220022000e292e0fbde00e52e82d9f883e5d55221e50e810fe880a0a0e8d00520e5d2e56a550e93e8988acac0e82a440e56a55255d5525511e5a3e336fe36fe33d11221e10e310fe330e0a2e8b4e31e14e32e5a1e8b1e11e36fed336fe0e35e1550e1885e07fed1011d1d1188011213a33d883e12882c9f180e13e80e12e3a2bdf448110e532e51e5a4e31e8b00ee54e3255d553e32e5a0e8b0e5d07fe07fe34e10fe0007fe07fe2d2f02cdf032e007fe07fe21e30e10fed3e05e9a02fe3e9acc9a9a50e03b3b2e8b5e5d55221e52e8,0xe7aa71773e0c22e88a8a880eca9e77a7a0e77a0e4b221e4bd0e720e7118e7aca1e805e86e4bae77a770e7a771221511aaaa6a6a1eaadd1eaa118eaa087f6eab9eaa770707306faaaa2ab087f81feaa00ee1ce41e11aee4abe12100e11e410e3a3e0d2e6a10e6a20e6a04ee4d00ee4a0fee41e53e6a2500e6a1e40e4ad000f4f2e4d77d6e5a10ee0299f0023afbe3d7e010e020e06a0e015e305ee01e25e426e005ee45e2001e25e0d6e07e20022000e25e43e4afb4e09e4db0e9bdada086f9bdb0eda2f8f9b2eda12212f2f5da0e11eda0e9b0efa9bfefe9b086fda74feda22edf22a0e9b0eda2e9b669b4eda1e9bdda1e9bd009bdb0e2a0c2edb2a2a1e0c112a0e22e2a0c0c4e2ad3fe2a0c2a2a22ecf2db0e2a0e0c332a2a660e2a2e0c0edb331edb12a1edbd000e2a9b9b0edb2a1e4b2e3efe39b9bdbdb2e4b6db6889b9b1e4bddb4b2edb1e4b1edb0e9b0e4b0e9b0e80dbdbd9b3efe2b2b4b22ebf22adbdb9b9b0e2a5eaad2aaa2a2a2fbf2e2a0eaa2f7f0e2a62a6eaa112a0e9a2a2a6a2a2a112a2a0e6a1eaad2a2eaa4e2a238f2a2ad02a5bfe2aaa2a2a22eaf29bdbdbd4e35a5a8e4adb5e4a2f6fbe8a130edb0e32f0f30e9bce8a13ee31edb5e42edb6e6101ee41edb2a2b1a2a1e45afe5e62e9f2e4d2e62e4ae6a5fe1e6d2e6d9b2a9bd2a5e41e6d9e6db664e4d4ae60e9bbe49660e1a2cbf1a297f2a9b9b2a1e4d2,0x82a3e80c0c0e82a2a0c0e81e2a4e80e0c80c882a2a1e88a8a88664e2ad0081883e0c21e87a7a0e82e7a2e3ffe4a1e85e4b088d83ffe82fe1e4b221e4b62e88efa0e4b84b22a887a7a0e2a5eaad2a82a2a312f1e2a7eaa23bf2a2ad02a5cfe2a2aaaaa222a2a10e2a6a6a1eaa62a1eaa11aaaa2e2a0eaa2aaa2fa88d4e8ababa07ee8a3e1a2cdf8829bf29af0fafa215f4e8ad0e34e8a20e8a10e8a10e8a30ff00ee8a1e02600ee104ee69e11e416e68e147e1a5fe0e620e100e1d2e6a5e41e6d2e605ee45e51e43bfe3e62e410e620e61e46692e6fb5e620e600e671e7a9a9a7a7a117a7a10e7a30af3e7a088f2efa5eda77307f7a7a2fa088f54fedaaa0e7ad7a7a3eda12e7a6eea700777a4e71157e82e0c8]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 := dS 1518 [0x34157a80341657a86903412508a8034125f908034112d257a8034112d2508a8034125d5d080fd0341257a80383d125706a341257a806a341250801d0341257a801d034125080f6d341257a80f6d34125080341232d60341232d57034123dd676e0341257037e34125703412a5d5703416d85703412d85f90803d04125601a4125601a341257b6d0341257d4d03412576fd0341257c8d03412570341acd2570338162576903381257033855d1257a8033812570338991257032a125605ae34125755e0341257098e341257eaa803412508ea03412d850803412b25703412c257a1d03412570e6e341257f5d0341560341b0d560341b0d25764e0341257d6e0341257a805b341250805b338125799d0341257034190d25705b34190d250844d034125744d05b34125080377d4125705b377d412508035bd4125775e03412570ead341257ba0341657ba034125f9080341295d57034151d25733d03412570f4d34125703412092f5734e034125786e0341257880283415702834165769028341250802834125f908028338125756d034125756d028341250802834125e92f0803ae3412570341e8257028341e8250854d034125754d028341250803bbd412570283bbd41250888b9034125080bb903412508b90341253b08b9034162508eab9041257b902841257037bd4125703b1d4125785e0341257021d34125788c803412508,0x34180d257037d341257c4d0341257057e34125703412cd2570aae341257e4d0341257007e34125762d0341257047d34125784e034125750d0341257d3d03416250803412a957034162a95089b03412579b034162508034162292f508fa0341257fa03416250803412c2d57034162c2d5080b690341276903416270348ee12570e9412560e9341257690e941257690e934125080c1d41256690c1d4125730d03412576930d03412508005d34125769005d34125080341a0d560341a0d257034148d56b6e03412570f6e341257034122d257034162f9704bd34125774e034125740d03412573fd0341257aed03412570341d52f25788a80]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 812) (nx := stop_x_7) (dH stop_P 791 5960 [0xeea660e1a660e526e54451a491a1a5e6440e1a05e56e5ace020e010e020e045e318ee06a03ee05e52e6b5046eea2e64002e50e6b56b2e624eea1e65e00e670e6bdada08efea9c0eda322f6b2eda77ea08efdab1fe122131ef6b6b0e11eda1eaea3a3a2eea2da31bf2aa0e6b0eda2eead6b6b2eda70070eda16b6bd6b6b0eda76b770c2e7fcfc84e71772e9c5110e2a1ebeb0e3a7e7aa70e0c33ebeb5a5a0eeb2e0c9c3e7001e9c171e9c776b6b0e76b0e4b5a5a1eea01eeb2e4bd0e70e6b88e7d772e9c4b4b2e71e6b0e4b1eaea0e3a5e76b770e6b775eaa08df2eab9c0eaa321ffcaaaadd6eaa770707ab08dfaab0fe11aa0e9aaaaa6a6aaa0e1aa0e6a1eaadd3eaa1abab3a3a2eab2aa31af21e9c5e49cae4a1e707071e44a0eaafe00104ee4319f2e0d2e9c1e45e9cd2e9c49c9cd6bfc6bdfc5e46dfe9e4aeaea9c69c6b65e41e6002d0f029df06b6bfc1e44a0e6dfe0e0d6b6b40fe64e418e4d2e4318f003e14410ee12e42e1fb111e4a3e1ae44e12e41e12cff5e11e314e3a210112e7d2e6a7e4dae4a10e6a20e6a8e410ee4a3e523df1e6a1e30e4ad1e02500e6a1e01e26e5a04ee004ee38e06e2002200226e33e4afbde0d77d6e5abe0d5e0d09e320e010e010e06a6e33e4afb009e4ace301ee082e7a08affa1eda0e7a216ffa08af83fedada227a7a10e7a310f5efa0eda7ada22a8efa1edad007a67a7a3eda17a7a,0x2e95e305ee01e25e4208ee07e0a01ee07e25e95e43e9fbde015516efe5e911551322f0eda2f8fda2eea25255da310f5335f6b54e91e5da5ebfe590e6efe9955fe12fe54dfeda5525526a6a8e90eda99d6e933ef1533cf511e6a1e1ffe33af5e1ffe115512e6a06a6a321f0eaa2f7f2e2a1e6a24e6a44e6a334f2e6a1e15e5aa59ffe55dfe0e1ffe3b3b43fe2a57afeaa5521e6a11d11441e1411e41e13e44e13a3afe432322e1552e16611e40e61e1d6b1e150014491e56a1e5d550e10e465655950552e4654551e4d5525525563e52e4335a5a11ce51e9d115511e96ce4a995e4a2f6f1e4a0e12525112e8a30ff5332fea8a8a3e93e12d2f552a0f2e505050e9d0085fe0e4a1e02500250cee165e11eda9e1da5eafe512e3a6dada56e10eda0e1d8e1660eda0e120e101e16a6a0e15eea1e60e11e6b56b3e69e590e11eda156eea25e5951e6a0e51e6ad5542e695669eea61e12e61e6b883e6ae500ee104ee67e130e1d9e67e1aa51a518e62100e1d7a88d6a182828189e46a0e42e6ad0e8d2efa668a8a668a8a02ee49d4e42f5f4e42e6f8829ff6a7a7a6a0d28082d0e419df4492fe86d6884fe2e46b6a15513e6a0e64eea1e41e60e6b0e66b6b8863e49e606b6b51a1aea66466b6b67e256b6b52e26e0a1e21e6b320f0e5c2f4f65e0a6ace26ce240e2000e5c0e2d0e292e0afb2e0a99220e04e20e53eea61e50e6b56b56,0xa00ee130e1353f8e12e9a5e102020e1d5e022014ee11e6a1e0c9e10c5ecfe511e3a2e79e16a6a110e6a92e1fb4e10e0c6a6a116a6a110e6a1e15e46a71e16a7a16e40e1d0e1d4e3a1166110e460bee41e7249f117072707270e41a6f4493fe16d62e79e101eeeb3e11e47e1be75e251152e25e0a3eeb1150e8b2e601ee2d1e0a6ae26a20e10e230e2d0e292e0afb2e0a660e03e23e73e171716eeb4e60e78e1421a20e16e601e71e16e5ace01e210e01e16a5e37e020bee01ae0dae07e10d049eeb3e13172e11e22e7667e06e14410ee12e42e1fb110fee4a1e12d7f5e11e414e3a210112e71e25e426e001ee43e0a2e02e22e49e07e20e00e6c0e25e43e4afb4e09e41e56e5a0eee020e010e01e1c6a6e33e4afbbe02d6f5e06a3e3de03e134cf0aee10111eaa9e1aaa3fe1a5faa12e3a2aaaaa2a9e1347f3e10e6a22e143e1d1e7ad12e7a1e3a5e13e41107a7ad4fafa3ad7a7a2e03fe1e1349f110e29efa0e533203ee1d1e1aaaad0dee163e16604e11eaa7e12104e1aaa2fe1a4faa12e3a6aaaa61e9d0e12828119e46e9d00ee90cee4118811e90d28082d1e40e9d991e47e21e92ae91e21e90e7b2e63e21e92e21a2f3e2d1e0a6ae25e930e2d0e23e9fb2e0a660e03e21e16e5a00ee02e98e020e0114e95e304ee01199be3dae000ee18e45e11cee4a7e12104e11e410e3a3e01e16e5a00ee02e9ae09903ee010e020e0,0x1e3022355f099339f0311f031e02e5f02d8f222a2f2a3f201e921e6f0e316af299000e4a00ce10aee4a9e18e4ce4a6e11e410e3a4e01e10e6a1e25e420cee05e201ee06e20e00e10e25e43e4afbde01e16e5abe0201ee01e210e01e16a5e304ee0100106ee00e52e8441e81e5d55221e50e84a88660e862a2a0e45e56a550e93e8988acac1e2a2e56a55255d552555e10e50e45e1882e4610e4011213ac4fe0e4d883e1288361f180e13e80e14e3a35bf33804ee9a0e6ad1e6aaaaad0e6a2e9a4e3a1166a6a2a2a1610e9a2a2a63e6a661e1324f0eaa2faf2e62e523e6a2200e6aaa21abf294fe3b3bd3b3b101f62b6feaa29e9a6a817a186a7a1e9a3e45e9a2efa668a8a668a8a02ee4a5fedbe41e224cf7a7a20d2208221e4d4fe82d62c3fe2e45e251bd52e26e0a2e7605323f0e1b2f9f2e63e224bf5e21a9f5e26ce26a0e210e230e2d0e292e0afb2e0a2c2c220e08e26e5a0cee04e2002200226e392e0fb7e02e22e04e202ee02e9a04ee4a1e21e40e9d3e003ee91e9a5e49a6e4a05ee41e202021e40e4ad00c2fe2e4de9a06ee49a04ee4a11ee41e2002202e6a2200e6a1e40e4ad0056fe2e41e26e5a0cee022ae38e08e20022ae3fb0001ee4a1e25e426e001ee43e0a6e09e22e47e20022000e25e43e4afb4e09e41e12a2a1e1443e10e43e2a112a2a531e10e9a1e2a2e1664e2a0e16a2a2ad2a2a0e1200209ee19e4,0xee020e0114e96e33e9fb00ee0996e3de003ee1383f1e1aaaaa6fe12ee16104e11eaa7e12104e1aa88aa12e3ac5feaaaab2fe00ee1381f111e6a30eee137df1376f2e11eaa9e122e1aa88aa12e3a57feaaaa75fe31e1221e1d0e820e1d4e1d1e7ad1e12e84e7a3a3abe16e437cf10e4388d31124883a1e15e4d9e9002def011e91e40e9d07ee4a1e9d114d11e9d9e9116d11e946331f1e6112ddf2b0f11e941d8f1b0f40e9d996dd61e9d15e466e92e466440e64e93e46e60e10e620e6ae46e63e12dcf1a11e91e493e61e42e62600e61e16e5a10ee01199be3d5e010e020e02e95e305ee07e21e92ae91e21e91e7b1e93e21e92e2edfe3e2d9ce25e900e28c0e23e9fb2e0a620e7b3e23e14e4ce1de49e11e312e3a1e48e12e48e15e4210e30e11e26e5a6e39e4ae31e23305ee2332233226e392e3fb2e38e41e50020e010e020e06a01ee5a24ee06a03ee3be12e9a36ff4e131d0fee133af0e1d100e1ab312fab2fbf1e19a9a5e120e12200e11e7f2a0fe20e136af1186feabab22e10e9a0dee15e8a9a9a5e11e30e1369f0e38a8a28e127e1dd1e14a4a1e1220e35e12e9ade11e9a14ee8a16ee31e9d11e82e933ac2e93e8a5511e94e8a112d9f552a4f2e51e30e9368f0e38a8a511252511337e9d9d0e9dd1e8a30ff5251e3251e12e32e9110e320e391e35a5a12ee8a16ee3922dd223d99302fe02fe2d8f22e02fe0d99dd,0x2e503ee1d5e1dada9ae1fb4e195e1364f7e16100e11eda2e12e4f7e12100e1da88512e3a109fdada514e6a9116a6a0e1556e8ac1e190e8115515e56a0e52e6a2552e12e3a390fdada4e5951e6a0e51e6a2e8550e82e2bfe91e84550e2a5e51e14e6a0e8394f882bfe2bfe0e838ff772e511ee11eaa9e1aa88512e3a2aaaaa53e1a6fe1192e1fb2e1d61e1441e1d21e1d01e192e6a1e8992e6ad5e93e8a552e2a5e8a5e51e30e9d0e38a8a510e6ad2e6a1e91eac38ef6a0e8a0e6a38bf50e30e6ad9b6a9bd6a5e41e636cf8e62e41e68e410e620e6ae4ae61a1a2e3f1a2a7f6a9b9b6a1e4d7fe2e6443e62600e6d6a440e2a36bf1e54415514e44e2ad6fe2a42a2a535d6ad0e6a9b9bd2a2a660e2a1e40e6a0e438af1a1a6a7e2548fe48fe32e26e0a2e748fe48fe51e5c1e0a3e26a5e2eefe5e2108fae240e22e30e290e292e0afb2e0ad61e2444e20e535e588552a4e50e399393b3bacac0e3bd2a50e47e548fe5d3b3b0a0a0e3bd776a6a0e50e6a0e31e56e5a0eee020e010e01e4c46e392e0fbbe02e2f5e06a0e302ee055339e51e3933acac1e3442e52e36e54c4c0e31e5a1a1a00520e53e6a1e17e4d6e902ee411d311e91e30e9d331e402ee105ee4d17e9fb1be90bee43e12e0f132e12104e11e312e3a1e41e15e49a6e903ee41e21e91e30e9d331e41e26e5a6e3de47e0ade31e47e24e96e33e9fb2e38e41e16e5a0e,0xe247e392e3fb2e38e41e26e5a0cee04e2002200226e392e0fb7e02e2ae3de004ee9a0e6a382f6a6a1e1a6fe0e6a2e9a4e3a1166a6a2efa0e9a2a2a34df3e6a66a00e6a0eaa2e2a2e523e6a2200e6aaa7a7a2152f3b3bd3b3b2aaaaa215e9ad0e9a1e139bf7a7a381f0e7aaaaa7aaaaa2e9aae17fe1e9a534cf1133cf55daa11eaa1e17fe2e521122e5fdfeaa2f3fe7a2d9fe0e17fe3a2c7feaaaa21e9a5e42e9a8e62e41e602ee46a0e610e62e48e64e22a21a21e4d8fe2e6443e62200e61e26e5a0cee0222e01e2be3be20022ae3fb2e09be05e253380f32e26e0a2e734bf751e1b1e0a3e224ef6e2effe6e210cfae26a0e210e201e25b5b1e292e0afb2e0ad61e2444e23e18e48e1de49e11e312e3a1e45e18e492e1fb2e14e40e10e30e6a1e26e5a6e303ee42e23e305ee20e30e1226e392e3fb2e38e43e11e210e01e16a330e2ce5a20ee0107ee31e82dfe5e9115511eda1e91e5da88592e2dfe10afdada55252551e90e2dfe99393f391fdada310f520e521e6a300ee9d2e939df8839bf886a6a32e6a1e20fe36ff5e20fe11552e2a0eaa2e2a5e5aa88595fe0e20fe3b3b2aaaaa51e6a24e6a40e6a115e6a392f2e6a22e6a11d0e11e7a3e80e3a6a11996efad412e45331e10e9a1e7a2e12e3a1e423320e12889880e13391e56a1e5d552e82e7aac1e891e81e45e59552553e139af550e23e7a093f880cfe0cfe0e80e4,0x3b2aaa51551a04e11e6a0e50e11ebf551e3a2a2ade11e0c5e10c88212e3a88fe0c0c23e1203ee11e9a04ee139df4e1304ee133ef2e11eaa5e121ff2e1aa7a7aaa12e3a87feaaaab3fe9e141e19a09ee16a00ee16a6a116a6a0eee12e0c1e16a6aae10c7a7a501e16a6a112e3a2a0c0c52e1dbdb139cf114d0e1371f3e3a1611644d1164635ef1e611dbdb1250f1121ef41d9f1bbf4157f16d616dd61e15e41e6370f2e13e40edb660e40e1663e47e66e46a60e10e62e46e63e1dbdb12a112a1e4156f3e61e42e62600e64e140eee148849e1488412e3adddd8e1db7e11e43abf0e13a6f2e1449e11e49e11e44e13a58fe440c4f32323e142e12e41e10e43aaf1a1a2e15e4d0dee4a009c9c101121df1e40e4ad3e03e14402ee101ee49e11e412e3a1e48e147e1a5fe4113a9f0e100e15e251132e26e0a2e71151e8b1e0a4e20e12e21baf3e2d0ace26a20e10e200e29a0e292e0afb2e0a620e8b3e211223e11e7a29e3a39a9a20e12e3ad4424e1552e1dd11d72e11e20e32e10e24e5a0eee01e210e01e16a5e304ee01001be3d8e011339e16e344d0e11e39e3a222e1d1a10e0111e23e11e9a7e43e9a6a35a303ee41e232321e396fe33d331e4de9a08ee43e9a6a6a335a2e6a1160e6a0fee41e2332232e6a2200e6a1e35efe33d331e41e15e49a6e903ee41e21e91e30e9d331e41e26e5a6e3de43e0a05ee31e46e23322330,0x9a5e930e6d8e64e21e91a21a295e64efe1e62200e61e16e5a0cee05e26e38e07e22e9ae3fb001e9be07e21e92ae91e21e97315f72fff1e93e23e91f1fbe2b9fe7e25e930e2d0e23e9fb2e0a60e203e27e10eaa0e6a1e1aaaa8e15eaa16a6a3bef31aa1cbf11e3a0e9aaaaa0e6a2e1a6fe1aa2e10e3a3eaa2aad211aaaa285e16a6a116a6a10e8111e6a0e7a6a6ad0e1373f0e3a113a3a112e3a883a3a11881aaaa68aaaa6d6a116aaa314f882fefaaaa3a3a118810d28082d6a116a1effaa8f5fe8aadafe13ad3a1115faaaa76fe0e10e9a7a1e11e6a4e1aaaa2e17a7a12e6a2e1aace1aa2aaa2a16a6a3c3faa12a2ad2f6fe216a6a3bdf3b9f11eef1c9f13a2e103fe03fe16a116a1e6372f5e6112e66a2e6328f6e60e1a03fe03fe16a116aaa1daf1aaa158f5e642fe66110e03fe0e66a6a0e10e630e6dbe620e600e66e13a0f6a11aad8e11e6a0e2a0e1327f2a0e16a6a3bcf1a112a2ab8fe5e11e6a1eaa2ad2e2a0e52ad27e12e6a0e161e2a8eaa00ee16a6a2eaa11aaaa1e2aaaaa216a6a70112a2aaa5e251152e26e0a2e71157313f72fcf1e0a3e26a2e21edf6e2d1e0a114fae26a6a0e10e230e2d0e292e0afb2e0a60e203e26e15511dd5e155d72e12e6a2e2a4fe221e3a2a2a5e11e6a055aa2d20e12e3a2aaaaa0e2001e23e1222e09a06a01ee5a20ee016e06a9e3d7e07e11e6a1e5221e155aaf6fe55113d0e16e,0x2e90e1dada25115e910e8116e9d6e9fbdae9115511e9dada65dada6d1eda1e95e5052505251f3fda5f7fe850e9d9911afdada52e15511e969e9112e63e932cf5e6110e600e65e930e6dbe65e51a51a595e6bafe1e62500e65e21e92ae91e21e97317f7302f1e93e21e907ee25e930e2d0e23e9fb2e0a60e203e21e16e5a0eee01e2116e96e304ee0119906ee00fee11e6a0eee14102e1d1611e0c9e102e1220c88212e3a118f0c0c212ee16e603ee130e1d9e67e11a21a218e622016ee17316f7301f8e102ee2de130e1d0e192e1fb2e1d61e1444e2ae108ee002ee16e392e0fb9e05e105ee23e9a94e9a3e99aae91e9a1e91e4b1e91e21e94b8820e9d99117f4b4b25e9a02ee96d1e4b6822080d227e9a1e96ae93e9a3e932af6e65e]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 446 = stop_d_8.length := by decide +kernel
def stop_d_9 := dS 382 [0x8803412570b03412570341253b703416257690341257e5d0341257034125f9703455d1257a8034125719034125703412d85703499125703381256a9d0341257ea03412570341255dd705b34125710d0341257ba03412570341288d57028341257b90341257c8034125703417a2570b8341257fb0341257790341257034125ec77803412574a03412578a03412570341242d57f803412574903412570a03412570341682577c034125708031256580341257eb0341257030941257c90341257]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 446) (nx := stop_x_8) (dH stop_P 175 2756 [0x9d95cfe287fe281fe2e05fe4ffe275fe2d29a29a2d20efed6a4dcffe2dd42bcbcd3e05fe0a99dd424d49fe20e9dddd0e4d3e41e26fed2e26fede42e0d0d0d0d490fe2e40f4f0e26fe3e0d0e49a0e4d0e493e44a0e4fb8e40dfe44d22dd224d4d41e09fed5e09fe4422d4d4d1e41e09fe1e232324d458fe3440f3f0e09fe0e3442d29a29a2d2d39293d20dfe58fe3bcbcd6e09fed31e40b2f20e4ddddd09ad9a0ddd09d90dddd4dd4d4d458fe09fe31e0dfedde0dfe44d4d4d4ddd44b6fe044ddd01e42e0d0d0d0d2e4d3410cf480fe0e0dfe3e0d22d5e41e25fed2e25fe03ee41e232322e4d453fe0e25fe331e4d0e49a0e4d0e493e4bcbc1e4fbfb1e4d2e4d2e409fe449d9dddddd99d4ad4ad4a99d4ad4adddddd99ddddd4efe4a4a4bfed00eebc0efbddddd4d4d4d41efbd5efb44ddcd4dcd4dc4ddc4d4d442e0d0d0d0d1e3d1efb4a4a79fe0e433fe0dd9a09add0dd3cfe03cfedd044d0d3445efb0bfe33fe00e4d22d5e446fe6e4a05ee41e202021e44a0e46fe0e4ad2e4d0e49a0e4d0e43cfe8e4bc2e4a0bfe5e4a0bfe44dddd5e460fece4a9a0e4d0e43cfe0e4d5e47e4ad5e4dae400d0d0d0d1e44a0e60fe0e4afb3e40b7f4d22dd224d4d41e0bfed5e0bfe4422dc4dc4dcd0e4d2e61e20a8fe0a8fe4a8fe04d2e0bfe33fedc0e4d0d09adc9a0ddcd03cfedc3cfe0ddc44ddcd044bcbcd3e0bfe64a4afbddc0ea7fe,0xa0e62fe007cfe2e4dddd5e41e1bfed1e1bfe3e8ad5e4d9e4d0e49a0e4d0e493e42e1bfe3e431adf39efe3ddfe3158f1e43afe0e1bfe331e40b9f0e4d4d0e42e19a9a3d1131eecd5eec009a9a1011d0d031e09a1acf0e9a9dfe201121e385fe0eec3e0cc9dfe2d29092e0fe04259fe0d2405eecbcbcd0d0404042fe08e9adddd2e9ad9a7e19fe1e9adddddddd1e19fe9ad2e9ae2fe299fe293fe2114f284fe0e19fe0a0abcfe20c4f20e9ad0e9a90e9a40e9ad0e9abcbc1e9afbfb1e9ad0e9a40e9acc2e9ad9a92e9ad9ad2e9ad2e9a42e9ad3d35e02febc9a93e9a6e02fe42e9ad2e9a0d0d0d031e09aec3e9ae9fe202021e383fe0e02fe3e02e1221d11d2eccdd6ecc11221d11ddddd1ecc9dfe20e9ad2e1fe1125dfe2113f282fe2eccbbfe20c3f2ecd2d1929196fe2d4ddd0fe2dddd42bcbcd3ecc192dddd42d4dd4afe20e9a96a96ad3d36a9931e0efed5e0efe00d0d0996a0d032e0d0d916ff0e95efe6a1e354fe0e0efe3e0dd9a09add005fe5efe6a438dfe0d3405e0efed0404039fe04e9d112211e947febe9112211e9dddd1e91e29d2e992fe288fe290e47fe99bafe2b2fe2d0e99a3e940e9d0e9bc2e9fb2e9dd1e9d41e905fe1e99a0e9d4e9113d3d2e942e961fe03ee900d0142e9d2e90d032e0d0190efe3e9157f91e390e61fe3e0d922d6ad22d6a996a1e05fed8e05fed22d6a996adddd1e05fe1e25efe6a0e,0x6f242c9fe4c2fe0e28fe64a0e6fdc476fe420e4d0e9a90e9a40e9ad0e9abcbc1e9afbfb1e9a0ffe9a9ad0e9ad3e9ad492e4d4d2e9ade45e22febc40e22fece4a3e9ade4d2e4d2e9a02021e44a0e22fe00befe2e42e19a9a4d1141e0ffed5e0ffe0e40e9a0e411dc1e44e4ad19191a4fe144a3fe1dd445e0ffe0e9a19a9a19bfe1115cf413afc8fe456fe0e0ffe64adc44dc42fe1dddd4afe196a96a5e466fe00ee4a99e42e0effe019af0996a1e44a0e66fe007dfe2e4d0e49a0e411fe7e4bc2e4afb5e4ad0e4d0e41e9d114d41e965fe9e944dc41942e90e41e611eefeebfe11e94139f11bf490e65fe99dc44dcd0e99a0e91e40e9d8e911fe99d0e9d0e9449a0e4d4e900ee464fe0aee4a3e93e42e0a1fe01d2e4d2e91e490e64fe3e0d96a9d6ad4d46a9941e11fed5e11fe44dc4dc440e944fafe0e41c6f2e6dd9adc9adddc2e4a2fedcdd443e11fe2e91bff1b1f9ffe199f6a996a4138f11af455fe0e11fe6950fedc4b3fe4dc39fedcdddd49fedcdddd5e463febe4ad5e4d5e42e01b0f0198f0defe015bf1e44a0e63fe3e4a0baf4d0e49a0e4d0e493e4bc2e4afb5e4ad0e4d0e4dddd5e41e27fed2e27fe06ee41befedfeeafe197f9afe172f164f15af1e443fe0e27fe64abdfe4e49a0e4d0e490e4d3e4fb0e493e4b6fe0e40b2f4dddd449a0e4d0e490e4d9e462fede4a06ee42e0a0fe0196f0171f0dafed2e4d2e44,0xdd59fe1ddd0fe12e9a7e42e9a2e30fe03ee41e9a32320e48bfe44104f0e30fe331e40e9add1e4d94e4bcbc1e4fbfb9e4d0e4d3e492e9ad2e9ad9a9a06fe3e9a44239f4226f45e0cfebc9a93e9a5e0cfe442e9ad2e9a41fcf41f1f1e41e0cfed2e9ad2e9a181f2168f2d4fe42122f121f486fe1e0cfe251fe4421e1440e9a3e406fe44d0e493e41e15fe21bfbe15fe09ee4119a9a1311dcfe3e4d4d0e4c4fe0e15fe331e4d96a9d6ad4d4940e9441eac21af5eac44214f4209f4996a1e41eac1c1ff3fe1a4f19ef6a996a444fecafe4101f2eac7efe440bdfdd9a6a9add6a0e40e9bcbcd6eacdd1e4a2fe6add8dfe6addcffe6a1e91e493e469fe6e902ee411f2fe311e91e490e69fe991e4dd1e4d9a2e92e4bc2e9fbfb9e4d0e4d0e4999a0e9d2e9d0e9114d49ac3e94468fe03ee944fefe41d942e9d9d2e91e40e9111b7f1a3f1d2e9d2e9491fe8afe490e68fe990e8f4474fe96a96a3e40e944d0e49a0e4ac2e41e14fe219fbe14fe09ee433f1fe319df3996a3e4d4d0e4c3fe0e14fe331e499a9add9a9add99dfb6ebc4a4a9a9a208f4a991f0f4a1d7f4af4fe1e4a1c0ff0fe9a9a19cf19bfe4fe99dbfe147fd1fe89fec7fe0ebcdbcbc0e7f4a4aaffe1e15e467feae4a9abe42e09a9a101197fe1e44a0e67fe3e4a0ffe44d0e495e4be4ad0e4d0e45e9ad4d42e9a6e28fe9a42e9a4dc4dc1e1f0e41c7f2e61e9ae3fe216,0x9a2e9119a9a123cf2e935fe9e9119a9a11e91f4f9fcfe1dbff9fef6fe0e9119a9a11e9162f9d6fe5bfecefe10ff90e35fe99c1fe7afe0ccf0c0f01fe2e940e9d8e9d0e940e9d0e9d0e99a92e9a256f2e9a6a996a2e9a6e1cfe1e9a6a996a1e4f1daff8fe1cbf1e1cfe1e9a6a99214bf28ffe2c6fe0e1cfe3a9c0fe20cbf20e901fe9a9a40e9ad0e9abcbc1e9afbfb1e9ad0e9a40e9ad0e9ad2e9a0e93e9a99d2e942e9a1e95e23febc90e23feae942e9d2e9a1e9fbfe1d9f1d2ff5fe1e9d2e9d2e9a1e9d5fe28efe290e23fe99bffe241fe2990e9a2e90e9a255f19a243f9a123bf6a9227f96afffe14ddd411e01fe21dfde01fe119a9a16a1fdf991f3f6a41dd4da4fe11e2f1d8ff7fe1c9f0e01fe119a9a16adffe99161f6ae0fe1dddd96fe194fe5afecdfe34fec5fe0e01fe0afe952fe4cfe77feb1fe1d9a9ad19a40e9a4423af1141e06fe21cf5e06fe449a9a14111f2f1e40e06fe119a9a1e5fe1198fe4d2fe8cfe457fe2e06fe7ffe44b0fe0e4d19191fffe10e9a5e06fedddd44d4d4a3fe1]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 42 = stop_d_9.length := by decide +kernel
def stop_d_10 := dS 7 [0x341256]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 42) (nx := stop_x_9) (dH stop_P 175 50 [0xdddddddddddd1e13fed6e13fedddddddddddd1e13feddddddddddddd2e13fedddd]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 288493137662897664
def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [11, 5]⟩, ⟨.and, [12, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [15, 10]⟩, ⟨.not, [13]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 36) (p1 := 44) (p2 := 45) (p3 := 61) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129061__k13

theorem PEqualNP.Outside.V_meta_129061__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (288493137662897664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (288493137662897664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129061__k13.upper, PEqualNP.Outside.V_meta_129061__k13.lower⟩
