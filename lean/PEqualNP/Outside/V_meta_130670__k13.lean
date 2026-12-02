import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_130670__k13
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
def WT : Nat := 0xfffffffff0f0f0f0ffffffff40404040ffffefeffcfcccccffffececffffececffffcfcfccccccccffffcfcf00000000ffffc8c8ffffc8c8ffffc8c8ffffc0c0ffffc000ffffc000ffffbbbb00000000ffffbabaffffbabaffffbabaffff3030ffffb0b0ffffb0b0ffffafaf00000000ffff8f8ff0f00000ffff8a8affff8a8affff8080ffff8080ffff6666ffff6666ffff5f00ffff5f00ffff5050ffff5050ffff44ccffff44ccffff4040ffff4040ffff3232ffff3232ffff3232ffff3030ffff2200ffff2200ffff2020ffff2020ffff0f0f00000000fff0ffb0fff0ffb0fff0ff80fff0ff80fff0ff20fff0ff20ffccff8cffccff8cffc0ffc0ffc0ffc0ffaaffaaffaaffaaffaabbaaffaabbaaffa0ffb0ffa0ffb0ff30ffb0ff30ffb0ff30ff30ffbaffbaff0cff0cff0cff0cff0aff0aff0aff0aff00ff30ffaaffbaff00cf00cc00cc00ff00af00ff00af00ff007700ff007700ff004f00ff004f00ff003f00ff003f00ff002200ff002200fecceeccfcccccccfcfcfcfcccccccccfcfcf8f8fcfcf8f8fcfcacacfcfcacacfcfc0000fcfc0000fcf0fcf0fcf0fcf0fbfbfbfb00000000fbfabbaaf3f03300faffbafff0f03030fafafafaaaaaaaaafafafafa50505050fafaeaeafafaeaeafafaeaeaf0f04040fafac8c8fafac8c8fafac8c8f0f0c0c0fafababa00000000fafabaaaf0f03000fafaaafafafaaafafafa3232fafa3232fafa3232f0f03030fafa0000fafa0000faf0faf0faf0faf0faf0ba30faf0ba30faf0aaf0faf0aaf0fa00fa00f000f000fa00aa00f0000000f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f8f8b8b8f8f8b8b8f5f5f4f4f5f5f4f4f500f500f500f500f3f0b3a0f3f0b3a0f3f033f0f3f033f0f2f2f2f2f2f2f2f2f0ffc0ccf0ffc0ccf0ffa0aaf0ffa0aaf0f0e0a0f0f0c000f0f07070f0f07070f0f06060f0f06060f0f050f0f0f050f0f0f04040f0f0c0c0f0f03000fafabaaaf0f02020ffffaaaaf0f01010fafababaf0f01010f0f03030f0a0b0a0f0a0b0a0f050f050f050f050f030f030f030f030f030b030f030b030f000c000f000c000f000a000f000a000f0000000f0000000efefefef44444444ef00ef00cf00cf00eeffeeff44444444eeeeeaeaeeeeeaeaeeeee0e0eeeee0e0eeeececeeeeececeeeeeaaeeeeeeaaeeeeaaeeaa44004400ee00ce00ee00ce00eafaeafaeafaeafaeaeeeaeeeaeeeaeeeaeaeaeaeeeeeeeeeac0eac0eac0eac0e200e200e200e200e0eee0eee0eee0eee0e0e0e0eeeeeeeee0e0e0e040404040e0c0e0c0e0c0e0c0e0aae0aae0aae0aadf00df00df00df00ddddddddccccccccdddd0000dddd0000d0f0d0f0d0f0d0f0d0c0d0c0d0c0d0c0cfcfcfcfcccccccccfcfcfcf44444444cfcf8a8a00000000cfcf8a00cfcf8a00cfcf4500cfcf4500cfcf0000cfcf0000cf00df00cf00df00cf00cf00cc00cc00cf004f00cf004f00ce00ce0044004400cdcd8888cdcd8888cdccddcccfccffcccceecceecceecceeccccececccccececcccc8c8cc0c00000cccc44cccccc44cccccc4400cccc4400cccc4040cccc4040ccc4ccc4ccc4ccc4cc888c88cc888c88cc4ccc4ccc4ccc4ccc0ccc0ccc0ccc0ccaca8a8ac0c00000c8cc88ccc0cc00ccc8c0c8c0c8c0c8c0c4c4c4c444444444c0f0c0f040504050c0f080a0c0f080a0c0f04050c0f04050c0c0f0f0c0c0f0f0c0c0eaeac0c0eaeac0c0e0e0c0c0e0e0c0c0c4c4c0c0c4c4c0c0c0c0f0f0f0f0c0c0c0c0ccccccccc0c0c0c040404040c0c0c0c000000000c0c04040c0c04040c0c00000c0c00000bfbfbfbf30303030bfbfbfbf10101010bfb0bfb0bfb0bfb0bebebebebebebebebcbcbcbcbcbcbcbcbbffbbff00000000bbbbbbbbaaaaaaaabbbbbababbbbbababbbbb0b0bbbbb0b0bbaabbaa11001100bafabafabafabafabaf0baf0baf0baf0babababa10101010baaabaaabaaabaaabaaabaaa30003000b3f0b3f0b3f0b3f0b0b0f0f0b0b0f0f0b0b00000b0b00000b000b000b000b000afafbfbf00000000afaaafaaafaaafaaaf00af00af00af00aaeeaaeeaaeeaaeeaaaafafa00000000aaaaeeaaaaaaeeaaaaaabbaaaaaabbaaaaaabbaa00003300aaaaa0a0aaaaa0a0aaaa00aaaaaa00aaaaa2aaa2aaa2aaa2aa2aaa2aaa2aaa2aaa0aaa0aaa0aaa0aaa00eeccaa00eeccaa00ee000000cc00aa00ea00aa00ea00a8a0a8a0a8a0a8a0a0a0f0f00000f0f0a0a0e0a0a0a0e0a0a0a0b3a0a0a0b3a0a0a0b0f0a0a0b0f0a0a0b0a0a0a0b0a0a0a0a8a8a0a0a8a8a0a0a0a0f0f0f0f0a0a080a0a0a080a0999900009999000090909090909090908fcc8fcc8fcc8fcc88aaccaa88aaccaa8888b8b88888b8b888888888cccccccc88888888aaaaaaaa888888888a8aaaaa80f080f080f080f07f307f307f307f307730773077307730770077005500550066660000666600005f5f4e4e5f5f4e4e5f5f4c005f5f4c005f007f005f007f005f005f00550055005f004f005f004f005a5a5a5a5a5a5a5a570057005700570055ff44cc55ff44cc5555505055555050555544005555440055551100555511005555101055551010545454545454545450f040c050f040c050505050fafafafa50504040f0f0c0c050501010f0f0303050501010505010104f4f40404f4f40404f4f00004f4f00004f444f444f444f444f004f00cf00cf004f004f00440044004e004e004e004e004c4c4c4c444444444c0c4c0c4c0c4c0c4c004c004c004c004a4a4a4a4a4a4a4a4545454544444444454445444544454445004500450045004444cc444444cc44444455444444554444445454ccccfcfc44444c4c44444c4c4444444400000000444440404444404044004400eeeeeeee44004400eeaaeeaa40cc40cc40cc40cc40c040c040c040c0404440444044404440404040eeeeeeee40404040eaeaeaea40404040444444443f3f3f3f000000003f307f303f307f303f307f203f307f203f007f003f007f003c3c6c6c3c3c6c6c3a3a2a2a303000003333232330300000333077303330773033207f2033207f203300ff003300ff0033007f0033007f0033002200ffffaaaa32fa22aa30f00000323272723232727230f030f0b0f0b0f03030b0f03030b0f030307530303075303030747430307474303070303030f030303000003030000030003000baaabaaa30003000ba00ba0030003000b0a0b0a02aaa2aaa2aaa2aaa2222f2f22222f2f22200220022002200202020202020202010101010babababa10101010b0b0b0b010101010303030300f0fbfbf000000000f00cfcc0f00cfcc0f007f000f007f000f004f000f004f000e0e4e4e0e0e4e4e0e0e0e0e0c0c0c0c0cc00cc00cc00cc00c0ccc0c0c0ccc0c0c0c0c0ccccccccc0aa00aa00aa00aa00a0aaaaa0a0aaaaa0a0a8a8a000000000a0a5a5a0a0a5a5a0a0a4e4e0a0a4e4e0a0a0a0aaaaaaaaa08cc08cc08cc08cc08aa08aa08aa08aa0808080808080808050055000f00ff0004cc44cc0ccccccc030057000300570000f800f800f800f800f0c0f000f0c0f000ef00ef0040004000ea00ea00ea00ea00ea00ea0040004000cc44cc00cc44cc00c000c000c000c000aa00ee00aa00ee00a000a000a000a00088008800880088006a006a006a006a000c000c000c000c000a000a000a000a0000f4f40000f4f40000f0f0000000000000ecec0000ecec0000dcdc0000dcdc0000d0d00000d0d00000c8c80000c8c80000c8c80000c0c00000c0c0cccccccc0000baba0000baba0000baba000030300000b0b00000b0b00000aa000000aa000000888800008888000066660000666600005050aaaafafa00004c4c00004c4c000040400c0ccccc000040400000c0c000002222000022220000101000003030fffffffff0f00000ffffffff77007700ffffffff30307070ffffeeeeccccccccffffcfcfffff0000ffffaaaaf0f00000ffff4c4cffff4c4cffff4444ffffccccffff0e0effff0e0effff0404ffff0404fff0ff00fff0ff00fff04f00fff04f00ffcccfccffcccfccffc8ff88ffc0ff00ffaaafaaffaaafaaff00ee00ff00cc00ff000000ff000000fefaeeaafcf0cc00fcfcccccfcfcccccfb00fb00fb00fb00f8fc88ccf8fc88ccf800f800f800f800f7f0f7f0f7f0f7f0f5f5c4c4f5f5c4c4f2f22222f2f22222f0fcf0fcf0fcf0fcf0f0fcfcf0f0fcfcf0f0a0f0f0f0a0f0f0f0a000f0f0a000f0f030f0f0f030f0efefefef40404040eeeeeeeeaaaaaaaaeeeeaeaecccc0c0ceeccaacceeccaacce4e4e4e4e4e4e4e4e2e2e2e2e2e2e2e2e000e000e000e000dcdcdcdcdcdcdcdcdcccdcccdcccdcccd0d0d0d0d0d0d0d0cfcfcececfcfcececececece44444444ccccffccccccffccccccc0c0ccccc0c0cccc4c4ccccc4c4ccccc3c3ccccc3c3ccc00cc0044004400c8fa88aac0f00000bfaabfaabfaabfaabaffbaff30303030b4b4b4b4b4b4b4b4b0b0b0b030303030aaaaeaeaaaaaeaeaaaaaaaaa22002200aaaa0a0aaaaa0a0aa8a8a8a8a8a8a8a8a0a0e0e0a0a0e0e0a0a0a2a2a0a0a2a2a000a000a000a0008a8a8a8a0000000088ff88ff000000008888cc888888cc88880088008800880080a080a080a080a0777744447777444473007300730073006a6a6a6a6a6a6a6a6060606060606060555540405555404050504040505040404ccc4ccc4ccc4ccc4444c4c44444c4c44444545444445454363666663c3ccccc33333030333330303300bbaa3300bbaa3300730033007300303070f0303070f030307070babafafa30307030303070302a222a222a222a2222aa22aa22aa22aa2222666622226666222232322222323222222222aaaaaaaa1f001f001f001f0011001100bbaabbaa0f0f00000f0f00000f00df000f00df000c000c000c000c000a000a000a000a00040404040404040400fe00ee00fc00cc00f050f000f0f0f000ccc0cc00ccc0cc0000ffff000000000000fafa0000f0f00000eeee0000cccc0000a0a00000a0a000004444cccccccc00003030aaaababa00000000eaeaeaea00000000bbaabbaa000000000a0aaaaaffffffff55005500ffffeeeeffffeeeeffffbaba30303030ffff2a2affff2a2aff88ff88ff88ff88ff00ee00ff00ee00ff005f00ff005f00ff005500ff005500fcfcb8b8fcfcb8b8fcccfcccfcccfcccfaaafaaafaaafaaaf3f3a2a2f3f3a2a2f0f08080f0f08080f0f03000f0f03000f0f01010f0f01010eeeeaeaeeeeeaeaeee00ee0044004400eaeaeaea40404040eaeaeaea00000000cfcf8f8f00000000ce00ce00ce00ce00ccccdcdcccccfcfcc300c300c300c300bfbfbfbf00000000bbaabbaa00000000b030b030b030b030afafafafaaaaaaaaaeaeaeaeaeaeaeaeaaaaeeee0000ccccaaaaeeee00000000aaaaaaaa20202020aaaa8888aaaa8888aaaa2222aaaa2222a0a0a0a0aaaaaaaaa0a08080a0a080808c8c8c8c8c8c8c8c55554444ffffcccc55505550555055504f4f4f4f444444444c444c444c444c44470047004700470040504050405040503f3f2a2a3f3f00003f3f00003f3f00003333202033332020333033303330333033007700bbaaffaa30303030f0f0f0f030302020ffffaaaa30302020303000003000300030003000222222222a2aaaaa0c0ccccc0c0ccccc00f050f000f050f000ee00ee004400440000cc000000cc000000550000005500000033000000330000000000babababaffffeeeeffffccccffff0f0fffff0000ff00cc00ff00cc00fafaeaeaf0f0c0c0f0faf0faf0faf0faf0f0b0b0f0f03030ea00ea00c000c000e0f0e0f0e0f0e0f0ddccddccddccddccdd00dd00dd00dd00ccff88aaccff88aaccccdcdcccccdcdccccc88cccccc88cccccc8800cccc8800ba30ba30ba30ba30aaaabbbb00000000aaaababa00003030aa00fa00aa00fa00aa00fa000000f0008ccc8ccc8ccc8ccc8888c8c88888c8c87f007f007f007f003030baba3030baba3030b0b03030b0b00ff00ff00ff00ff00f0f0f0f000000000e0e0e0e0e0e0e0effffcc00ffffcc00ff003300ff003300fe00ee00fc00cc00fcfcececfcfcccccfcfca8a8fcfca8a8f0f0e0e0f0f0e0e0f0f0c0f0f0f0c0f0f0f05000f0f05000eaaaeaaaeaaaeaaacfcf8a8acfcf0000cccceeeecccceeeecccc8080cccc8080cc44cc44cc44cc44babababa00000000b8b8b8b8b8b8b8b8b3a0b3a0b3a0b3a0b0f0b0f0b0f0b0f0aaaaffaaaaaaffaaaa22aa22aa22aa22a0f0a0f0a0f0a0f0a0aaa0aaa0aaa0aaa0a0ececa0a0ececa0a02020aaaaaaaa370077003f00ff003300f3003300f3000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0a0acece0a0acece00000000eeeeeeeeffffffff50505050ffffffff30303030fffff0f0fffff0f0ffffafaff0f00000ffff3300ffff3300f4f4f4f4f4f4f4f4f0f0c000f0f0c000f0f0b0b0f0f0b0b0cf00cf0045004500cecececececececec4c4c4c4c4c4c4c4c0c0d0d0c0c0f0f0aaaababaaaaababa50005000500050004e4e4e4e4e4e4e4e40404040c0c0c0c03333333300000000330077003300ff003232323230303030303020203030202020202020aaaaaaaa11001100110011000f00ff000f00ff00040444440c0ccccc0000fcfc0000fcfc000044440000ccccffffffff33003300ffffaa00ffffaa00fff0ff30fff0ff30fafababafafababacccc8c8ccccc0c0cc0ccc0ccc0ccc0ccc0c0d0d0c0c0d0d0c0c08080c0c00000bbaabbaa33003300aaaafafaaaaafafa80808080808080807030703070307030660066006600660050505050f0f0f0f03f3f2a2a3f3f2a2a0a0a8a8a0a0a8a8affff5500ffff5500ffff0f00ffff0f00ffff0a0affff0a0aff00aa00ff00aa00ff000f00ff000f00fcfcececfcfcececfafafafa00000000f0f0f0f000000000f0f02020f0f02020e0e0e0e0c0c0c0c0c8c8c8c8c0c0c0c0aa00ee00aa00ee00a2a2a2a2a2a2a2a255555555000000000f0fcfcf000000000000eeee0000eeeeffff8888ffff8888ffff0c0cffff0c0cffccff88ffccff88ffa0ffa0ffa0ffa0ff00cf00ff00cf00ef00ef00ef00ef00e0a0e0a0e0a0e0a0cfcccfcccfcccfcccccc4444cccc4444cccc00cccccc00ccc0c08080c0c080805f5f4c4c5f5f4c4c55550000ffff00003f003f003f003f0010101010101010100c0c4c4c0c0ccccc0000fafa0000fafa00000000ffffaaaaffffc0c0ffffc0c0ffffa0a0ffffa0a0fff0ffa0fff0ffa0fefeeeeefcfcccccccc0ccc0ccc0ccc0c000c000c000c000aaa0aaa0aaa0aaa08a8a8a8a8a8a8a8a88aa88aa88aa88aa3c3c3c3c3c3c3c3c30f030f030f030f00ccc0ccc0ccc0ccc0aaa0aaa0aaa0aaafa00fa00fa00fa00f0f04040f0f04040eeaaeeaaeeaaeeaaa0a0b0b0a0a0b0b00000444400004444f300f300f300f300ea00ea00ea00ea00cccccccc00000000cccc0000cccc0000bb00bb00bb00bb00b0a0b0a0b0a0b0a0aaaaeeeeaaaaeeee44cc44cc44cc44cc44004400440044002a2a2a2a2a2a2a2a0c0c4c4c0c0c4c4c0000f0000000f000f0f05050f0f05050ccccfcfcccccfcfccccc8c8ccccc8c8caaaafafa0000f0f000005050000050500000303000003030ffff2222ffff2222eecceecceecceeccececececececececcfcf8a8acfcf8a8a44444444eeeeeeee40f040f040f040f032323232323232320f00cf000f00cf0000cc00cc00cc00cc00aa00aa00aa00aaf0f0e0e0f0f0c0c0ee00ee00cc00cc00eaeaeaeac0c0c0c0333322223333000033330000333300000f005f000f00ff00ffff4444ffff4444ffff3030ffff3030ffb0ffb0ffb0ffb0ff00ff000000000050f050f050f050f022002200aaaaaaaa000050500000f0f0fcfcfcfcfcfcfcfcfafababaf0f03030aaffaaff0000000088cc88cc88cc88cc33003300bbaabbaa00ee00ee00ee00eefff0fff0fff0fff0f0f000f0f0f000f055554444555544440000c0c00000c0c0eeeeeeee00000000ff30ff30ff30ff30fafaaaaafafaaaaaffffffff44444444c8c8c8c8c8c8c8c83232222230300000303070703030f0f030303030babababa0f005f000f005f00fafafafafafafafaeeeeeeee44444444afafafaf00000000eeeeeeeecccccccceaeaeaeaeaeaeaeacfcfcfcf00000000cccc0c0ccccc0c0c44444444cccccccccccc8888cccc0000c8c88888c0c000004f004f004f004f00bbaabbaabbaabbaa4c4c4c4c4c4c4c4c0f000f000f000f00babababa3030303033332222333322223300770033007700fafafafaf0f0f0f00000aaaa0000aaaa5f005f005f005f0040404040404040403030707030307070ffffaaaa00000000ccffccff000000000c0c0c0c0c0c0c0cbbbbbbbb000000007070707070707070666666666666666600f000f000f000f0f000f000f000f000c0f0c0f0c0f0c0f00a0a0a0a0a0a0a0a2222222222222222babababababababa77007700770077000000ff000000ff00f0f0c0c0f0f0c0c0aa00aa00aa00aa005050505050505050e0e0e0e0e0e0e0e05500550055005500f0f0a0a0f0f00000ffffccccffffcccccccc8888cccc8888f0f03030f0f03030cf00cf00cf00cf00cc00cc00cc00cc00f0f0a0a0f0f0a0a0ee00ee00ee00ee008888888888888888ffffaaaaffff000033003300330033000000cccc0000ccccb0b0b0b0b0b0b0b0a0a0a0a0a0a0a0a0fafaaaaaf0f00000eeeeeeeeeeeeeeeeffffaaaaffffaaaa00000000aaaaaaaa44444444444444443030303030303030f0f00000f0f00000c0c0c0c0c0c0c0c00000f0f00000f0f0aaaaaaaa00000000ffffffff00000000ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa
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
def s0_P : List (List Nat) := [[0]]
def s0_d_1 := dS 4 [0x6822]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s0_P 0 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := by decide +kernel
def s0_d_2 := dS 24 [0x38023e912368221682306823]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (dH s0_P 0 2 [0xd]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 5 = s0_d_2.length := by decide +kernel
def s0_d_3 := dS 4 [0x123]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 5) (nx := s0_x_2) (dH s0_P 0 5 [0xddddd]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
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
def s1_P : List (List Nat) := [[0,1]]
def s1_d_1 := dS 10 [0xf9e92d8882]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s1_P 0 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := by decide +kernel
def s1_d_2 := dS 20 [0xf901388013e9023d8023]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (dH s1_P 0 4 [0x10dd]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := by decide +kernel
def s1_d_3 := dS 4 [0x123]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (dH s1_P 0 4 [0xdddd]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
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
def s2_P : List (List Nat) := []
def s2_d_1 := dS 9 [0xe3e221792]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s2_P 0 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := by decide +kernel
def s2_d_2 := dS 20 [0x8912388123e912316823]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (dH s2_P 0 2 [0xdd]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := by decide +kernel
def s2_d_3 := dS 4 [0x123]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (dH s2_P 0 4 [0xdddd]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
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
def s3_d_2 := dS 4 [0x123]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s3_P 0 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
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
def s4_P : List (List Nat) := []
def s4_d_1 := dS 11 [0xf7d2217c2f2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s4_P 0 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := by decide +kernel
def s4_d_2 := dS 20 [0xf912312eb3e912316823]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (dH s4_P 0 2 [0xdd]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := by decide +kernel
def s4_d_3 := dS 4 [0x123]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (dH s4_P 0 4 [0xdddd]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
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
def s5_P : List (List Nat) := []
def s5_d_1 := dS 10 [0x25d120e7d2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s5_P 0 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := by decide +kernel
def s5_d_2 := dS 20 [0x6a01300813f901388013]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (dH s5_P 0 2 [0xdd]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := by decide +kernel
def s5_d_3 := dS 4 [0x123]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (dH s5_P 0 4 [0xdddd]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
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
def s6_d_2 := dS 4 [0x123]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s6_P 0 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 166072770328658510
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
def s7_Z : List SliceD := [(71777214294589695,3,[1,0,2],false),(1085102592571150095,3,[0,1,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,64,512]
def s7_QM : List Nat := [1,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1]]
def s7_d_3 := dS 13 [0x1d0124f90134]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s7_P 2 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 2 = s7_d_3.length := by decide +kernel
def s7_d_4 := dS 5 [0x1234]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 2) (nx := s7_x_3) (dH s7_P 2 4 [0xd0d1]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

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
def s8_P : List (List Nat) := [[1,2,0]]
def s8_d_5 := dS 5 [0x1234]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s8_P 3 8 [0x1e27e07e13e0]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 211109453807616750
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,32,64,128,512]
def s9_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 := dS 5 [0x1234]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s9_P 0 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 215050163612025596
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s10_B s2_B s2_L (by decide +kernel)
def s10_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,4,5,6,7,9],[0,1,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,16,32,64,128,512]
def s10_QM : List Nat := [1,2,256,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 := dS 5 [0x1234]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s10_P 1 1 [0x9e]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 574780672900204538
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (1085102592571150095,4,[3,0,1],false) := mkSlice (w := 0) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(1085102592571150095,4,[3,0,1],false),(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false)]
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
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(1,0,2)]),(1,[(2,0,2)]),(2,[(1,0,1)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,16,32,64,128,256,512,1024]
def s11_QM : List Nat := [1,4,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 6 6 127 9 7 128 72624976668147841 9223372036854775807 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3,4,5]]
def s11_d_2 := dS 7 [0xd8cbd33]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s11_P 6 1 [0x5]) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 1 = s11_d_2.length := by decide +kernel
def s11_d_3 := dS 7 [0x1cbd34]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 1) (nx := s11_x_2) (dH s11_P 6 1 [0xd]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 1 = s11_d_3.length := by decide +kernel
def s11_d_4 := dS 31 [0x6901235f0d0123501236f2f59901235]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 1) (nx := s11_x_3) (dH s11_P 6 12 [0x1240d1223321]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 4 = s11_d_4.length := by decide +kernel
def s11_d_5 := dS 5 [0x1234]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 4) (nx := s11_x_4) (dH s11_P 6 17 [0x1e022e13e0dddd3e0221e1]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 621506232009623712
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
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
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[5,7,11],[0,1,2,3,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [32,128,2048]
def s12_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 8191 3 13 8192 67117057 549755813887 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 := dS 5 [0x1234]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s12_P 1 1 [0x8e]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 639520905401207008
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(2,0,1)]),(1,[(0,0,2)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(1,0,1)]),(0,[(3,0,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[5,6,7,11],[0,1,2,3,4,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [32,64,128,2048]
def s13_QM : List Nat := [1,2,4,8,16,256,512,1024,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 8 8 4095 4 12 4096 68736258049 281474976710655 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[1,0,2,3,4,5,37,16,18,12,38,62,20,43,66,69],[13,14,23,27,35,41,44,58,60,67,72,75,83,104,106,118],[119,8,10,21,25,26,29,30,31,32,33,40,42,46,49,50],[51,59,61,71,77,6,7,15,17,19,22,34,39,47,48,52],[53,54,55,56,57,63,64,65,68,70,73,76,79,80,81,86],[87,94,95,105,107,108,109,122,123,124,125,126]]
def s13_d_2 := dS 42 [0x2a31e132a4dd032a39e032a09e1368d4e33682e4e3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s13_P 8 0 []) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 6 = s13_d_2.length := by decide +kernel
def s13_d_3 := dS 560 [0x31e12344dd02342a096d142a19d0141b8ad0142a8ad0142a083d24ecd6dd2346dd83d2342a63d124ecd63d23463d83d2348ad01348ad0124083d1a2463d11a242a1b01413d03bc42a13d03403d13bc42a03d13403d13d23403d22fd3413d21fd3421fd2fd3401d03d1242a01a4e42a39d12439d11a2403d09124afe12346a63d13401d2a6a0498e1234852f12342aa0e01463d081342a0080942a14d014ffe1234083d23413d02340ae12342a12d13412d13bc4f0d13d0242a01cbd42a099d24099d1a2413d990240482f234f9083d34f0d2af914a8e02340a82f2342a90e01488083d342a8899142aba0140882f23463d1234d1e023403d12342a2b0342b03bc4f0d01dd824d88808349ee013401d4e3448e0124012e4e4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 6) (nx := s13_x_2) (dH s13_P 8 10 [0x6a9dddd00dd]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 71 = s13_d_3.length := by decide +kernel
def s13_d_4 := dS 994 [0x96d123519d012352a1b0142a1b01352a1b01250123bc5011a2350782f1235efe012351b013bc52a012bc5ecd023bc5083d234083d23bc5083d12356dd123bc563d123463d123bc563d01235011a3bc5011a2bc51b012351b011a252a012352a011a3513d023413d01a23513d0123501a22fd3503d123403d11a23503d0123511a21fd3501d2a012501d011a25019b2f235012a4e3539d123439d0123501d39d123501df52f12352a00912500911a2523d012350123e2f3501d00923521e012352a6a01356a013bc501d6a0235012a2d3597e0123501231f2f5a0e0123525d012352a00813500813bc50080923514d01235e7e0123501237f2f5073d12356a00823512d123412d08123512d01235081ab235f0d2a0125f0d011a25f0d01d0125f0d00912501ab2f235012cbd35099d234099d1235f0d099d235f0d0092f2352a99012599011a2501d9901259900912540d012350123d2f3532d01235f0d9912352af90135f9013bc5f96a0135f9008135f0df91235012ac2f3587e0123501230f2f590e012350e7d12352a88013588013bc56a8801358800813588991235ba01235c7e012350123b4d592e012352b02342b012352b88023588061d235f988123501dd80235d8008235f0dd81235d8881235c901235b7e0123501237fd552e012354a0123588e01235012ec2f3546d01235]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 71) (nx := s13_x_3) (dH s13_P 8 260 [0x11fed11bd0d3ad8add4a0dfe00a1860711a01a0b5a09c0efe0a0b0cfe9a00fed00ffefadd85a0bfe03fe2cddd1d8c7cddd1a1a01adeada0ead0ccbd0afe08fe0609fe07fedad06fe4cddd17dd3c05fe6c00d5c60ddd153ba3a0d00a1d0e53c3ad0d4606d10ad1d4ba1caa00d01fed0a5d0d1ddd144dd124bbfbeb1d1db6a05071ddd0539b8ad1313310d80e3bb8ad10e21d271d07d08d29b2adc1d17a4090d38d1d0dd0ddd040e26a11911d00d00ccdd105332dd10bc42]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 121 = s13_d_4.length := by decide +kernel
def s13_d_5 := dS 93 [0x1b012352a012350123bc5011a23501d0123500912356a012350081235f0d012359901235f9012358801235d801235]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 121) (nx := s13_x_4) (dH s13_P 8 314 [0x21fe20fe1ffe6b4b1dfe4b1efe6bd001bd11aaddd5b3b18fe16fe14fe10fe8c6c3a0cd5bd3bd005ad119a5b19fe6b1afedd1cfe1bfe0d0ac0ddd13fe0b1d161ddd2cfb4b3bdddddd17fe15fe0ddd0d0faea5c1ddd1d1abdd0e02b12fe07c4c0fc00dacd5a02bddd0e1d7add02b0e09c00d1bdfa0dda04fe501d19ddd1e04abaeb40dddd0e04ad118bdd0d04a00dddd0e0d1cdb081ddd1d17bdddd0e1ca02fe11ec11d6d9addd0e0d7a1cadddd1ca0e1cb30e1daadabd0091dddddd1e12a21dddd11d008b12adddd1d12a0e17dddd11ddd0e0d7b1dd00dd11d11e0dddddddd1100]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 13 = s13_d_5.length := by decide +kernel
def s13_d_6 := dS 5 [0x1234]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 13) (nx := s13_x_5) (dH s13_P 8 24 [0xdddd0d0d0d0d1d1d1d1d100d]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 646276407923050744
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s14_B s3_B s3_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,16,32,64,128,2048]
def s14_QM : List Nat := [1,2,4,256,512,1024,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 := dS 5 [0x1234]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s14_P 1 1 [0x0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 786453085251308266
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,32,64,128,512,2048]
def s15_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 := dS 5 [0x1234]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s15_P 0 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 3237011625050123500
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s16_B s5_B s5_L (by decide +kernel)
def s16_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,32,64,128,1024,2048,8192]
def s16_QM : List Nat := [1,2,16,256,512,4096,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 := dS 5 [0x1234]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s16_P 1 1 [0x6e]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 3380566053639302890
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s17_B s3_B s3_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(17361641481138401520,3,[0,1,3],false),(18374966859414961920,3,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192]
def s17_QM : List Nat := [1,4,16,256,4096,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 4 4 127 9 7 128 72624976668147841 9223372036854775807 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,3,2]]
def s17_d_4 := dS 7 [0x11a235]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s17_P 4 1 [0x2]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 1 = s17_d_4.length := by decide +kernel
def s17_d_5 := dS 5 [0x1234]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 1) (nx := s17_x_4) (dH s17_P 4 7 [0x322d9e1ae]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 12154274953883855020
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,8,32,128,2048,8192,32768]
def s18_QM : List Nat := [1,2,16,64,256,512,1024,4096,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 := dS 5 [0x1234]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s18_P 0 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 12163282290579646668
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,8,64,128,2048,8192,32768]
def s19_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 := dS 5 [0x1234]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s19_P 0 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 12172289627275438316
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s20_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3 := dS 5 [0x1234]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s20_P 0 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 16918030148870662856
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s21_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := []
def s21_d_3 := dS 5 [0x1234]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s21_P 0 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 2305641524244728
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,3,11),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s22_B s7_B s7_L (by decide +kernel)
def s22_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,4,5,6,7,12,13,19],[0,1,2,8,9,10,11,14,15,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,16,32,64,128,4096,8192,524288]
def s22_QM : List Nat := [1,2,4,256,512,1024,2048,16384,32768,65536,131072,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_5 := dS 6 [0x12345]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s22_P 1 1 [0x8e]) s22_cfg (LevelN_nil true s22_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 2510047607843552
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (71777214294589695,7,[0,1,2,4],false) := mkSlice (w := 0) s23_B s13_B s13_L (by decide +kernel)
def s23_Z : List SliceD := [(71777214294589695,7,[0,1,2,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[5,6,7,9,11,13,14,15,19],[0,1,2,3,4,8,10,12,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [32,64,128,512,2048,8192,16384,32768,524288]
def s23_QM : List Nat := [1,2,4,8,16,256,1024,4096,65536,131072,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_7 := dS 6 [0x12345]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 0) (nx := []) (dH s23_P 1 1 [0x1cee]) s23_cfg (LevelN_nil true s23_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 3088502393338106
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (12297829382473034410,4,[4,3,2,1],true) := mkSlice (w := 1) s24_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s24_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (14355442858917939,3,[0,2,4],false) := mkSlice (w := 0) s24_B s3_B s3_L (by decide +kernel)
def s24_Z : List SliceD := [(12297829382473034410,4,[4,3,2,1],true),(14757395258967641292,4,[0,2,3,4],false),(14355442858917939,3,[0,2,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,4,5,6,7,11,12,13,14,15,17,19],[0,2,8,9,10,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,16,32,64,128,2048,4096,8192,16384,32768,131072,524288]
def s24_QM : List Nat := [1,4,256,512,1024,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 3 3 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,2,1]]
def s24_d_4 := dS 14 [0x12bc45f912345]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s24_P 3 0 []) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 2 = s24_d_4.length := by decide +kernel
def s24_d_5 := dS 6 [0x12345]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 2) (nx := s24_x_4) (dH s24_P 3 11 [0x1d120e1200d1e]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 12042856372553962
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (12297829382473034410,4,[4,3,2,1],true) := mkSlice (w := 1) s25_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s25_B s9_B s9_L (by decide +kernel)
def s25_Z : List SliceD := [(12297829382473034410,4,[4,3,2,1],true),(14757395258967641292,4,[0,2,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,5,6,7,11,14,15,17,19,21],[0,2,4,8,9,10,12,13,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,32,64,128,2048,16384,32768,131072,524288,2097152]
def s25_QM : List Nat := [1,4,16,256,512,1024,4096,8192,65536,262144,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 2 2 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[1,0]]
def s25_d_5 := dS 6 [0x12345]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s25_P 2 3 [0x1e00e]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 13229100570181580
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,18,22),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s26_B s11_B s11_L (by decide +kernel)
def s26_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,3,6,7,8,9,10,11,12,13,14,15,17,18,19,21],[0,1,4,5,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,8,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152]
def s26_QM : List Nat := [1,2,16,32,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_6 := dS 6 [0x12345]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s26_P 1 1 [0x26ee]) s26_cfg (LevelN_nil true s26_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 166330734654450924
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,18,26),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (71777214294589695,6,[1,0,2,4],false) := mkSlice (w := 0) s27_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (12297829382473034410,6,[1,3,2,4],false) := mkSlice (w := 1) s27_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s27_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (1085102592571150095,5,[0,1,4,3],false) := mkSlice (w := 0) s27_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (17361641481138401520,4,[1,0,3,4],false) := mkSlice (w := 4) s27_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (723401728380766730,4,[4,1,3],false) := mkSlice (w := 1) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SliceProp true s27_R s27_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_9 : SliceProp true s27_R s27_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_10 : SliceProp true s27_R s27_T (67555025218437360,3,[1,0,4],false) := mkSlice (w := 4) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_11 : SliceProp true s27_R s27_T (1085086035472220160,3,[0,1,3],false) := mkSlice (w := 16) s27_B s3_B s3_L (by decide +kernel)
def s27_Z : List SliceD := [(71777214294589695,6,[1,0,2,4],false),(12297829382473034410,6,[1,3,2,4],false),(18374966859414961920,6,[0,1,2,4],false),(1085102592571150095,5,[0,1,4,3],false),(18446462603027742720,5,[0,1,2,3],false),(17361641481138401520,4,[1,0,3,4],false),(14355442858917939,4,[0,2,4],false),(723401728380766730,4,[4,1,3],false),(1080880403494997760,4,[0,1,4],false),(3674993371882992384,4,[0,2,4],false),(67555025218437360,3,[1,0,4],false),(1085086035472220160,3,[0,1,3],false)]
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
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(1,[(3,0,3)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,3,5,6,7,10,11,13,14,15,17,18,19,22,25],[0,1,4,8,9,12,16,20,21,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,8,32,64,128,1024,2048,8192,16384,32768,131072,262144,524288,4194304,33554432]
def s27_QM : List Nat := [1,2,16,256,512,4096,65536,1048576,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 13 13 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[6,8,7,1,4,10,0,11,12,9,2,3,5]]
def s27_d_5 := dS 10 [0x124e2f346]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s27_P 13 2 [0x10]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 1 = s27_d_5.length := by decide +kernel
def s27_d_6 := dS 27 [0xc0e012346a0d01234601210d346]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 1) (nx := s27_x_5) (dH s27_P 13 55 [0x2e41152554e10e75701e22e40e0882e02e92550e71e815544d1e1000e523e0222a2a7e2]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_x_6 := toC16 s27_d_6
theorem s27_n_6 : 3 = s27_d_6.length := by decide +kernel
def s27_d_7 := dS 6 [0x12345]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 3) (nx := s27_x_6) (dH s27_P 13 22 [0xa2e6d442e1d4400a0a1e61a0d1a01ee3]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 8 := lowSearch s27_B s27_l_7 (by decide +kernel)

def s28_T : Nat := 639784856911411440
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (18446462603027742720,7,[0,1,2,3],false) := mkSlice (w := 16) s28_B s13_B s13_L (by decide +kernel)
def s28_Z : List SliceD := [(18446462603027742720,7,[0,1,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[4,5,6,7,11,12,13,14,15,21,22,23,27],[0,1,2,3,8,9,10,16,17,18,19,20,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [16,32,64,128,2048,4096,8192,16384,32768,2097152,4194304,8388608,134217728]
def s28_QM : List Nat := [1,2,4,8,256,512,1024,65536,131072,262144,524288,1048576,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_7 := dS 6 [0x12345]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := levelStep_fast (nl := 0) (nx := []) (dH s28_P 1 1 [0x1aee]) s28_cfg (LevelN_nil true s28_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 8 := lowSearch s28_B s28_l_7 (by decide +kernel)

def s29_T : Nat := 786716693164128938
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,20,22),(2,8,12),(3,4,12),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s29_B s17_B s17_L (by decide +kernel)
def s29_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,3,5,7,9,11,12,13,14,15,17,19,21,22,23,25,27],[0,2,4,6,8,10,16,18,20,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,8,32,128,512,2048,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,134217728]
def s29_QM : List Nat := [1,4,16,64,256,1024,65536,262144,1048576,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_6 := dS 6 [0x12345]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s29_P 1 1 [0x24ee]) s29_cfg (LevelN_nil true s29_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_l_6 (by decide +kernel)

def stop_T : Nat := 3616498391333923498
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,10,14),(3,6,14),(4,4,20),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (281470681808895,8,[2,3,0,1,5],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18374966859414961920,8,[2,0,4,5,1],false) := mkSlice (w := 8) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (18446744069414584320,8,[2,3,0,4,1],false) := mkSlice (w := 32) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (4294967295,7,[0,3,2,4,1],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (17361641481138401520,7,[3,0,5,4,1],false) := mkSlice (w := 4) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (281470681743360,7,[2,3,0,1],false) := mkSlice (w := 32) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (71777214294589695,6,[0,2,4,5,1],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (14757395258967641292,6,[3,2,0,4,5],false) := mkSlice (w := 2) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (18446462603027742720,6,[0,3,2,5,1],false) := mkSlice (w := 16) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (4278255360,6,[0,2,1,4],false) := mkSlice (w := 8) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (17294086455919964160,6,[0,5,4,1],false) := mkSlice (w := 12) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (18374966855136706560,6,[2,0,4,1],false) := mkSlice (w := 40) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (1431655765,5,[2,3,4,1],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (264913582878960,5,[3,0,1,5],false) := mkSlice (w := 4) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (6148914689804861440,5,[2,3,4,1],false) := mkSlice (w := 32) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (14699973487531969536,5,[2,0,4,5],false) := mkSlice (w := 10) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (17361641477096079360,5,[3,0,4,1],false) := mkSlice (w := 36) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (3435973836,4,[0,3,2,4],false) := mkSlice (w := 2) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (225176545447116,4,[2,3,0,5],false) := mkSlice (w := 2) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (14355442858917939,4,[2,0,4,5],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (3689348813882916864,4,[2,0,3,4],false) := mkSlice (w := 32) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (12297641735351828480,4,[1,5,2,3],true) := mkSlice (w := 17) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (18374686483949813760,4,[0,2,5,1],false) := mkSlice (w := 24) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (1347440720,4,[3,4,1],false) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (1426085120,4,[2,1,4],false) := mkSlice (w := 8) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (4026593280,4,[0,1,4],false) := mkSlice (w := 12) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (263882790727680,4,[0,1,5],false) := mkSlice (w := 12) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (264913582817280,4,[3,0,1],false) := mkSlice (w := 36) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (280375465082880,4,[2,0,1],false) := mkSlice (w := 40) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (5787213825698693120,4,[3,4,1],false) := mkSlice (w := 36) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (6124988951712235520,4,[2,1,4],false) := mkSlice (w := 40) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (17294086451893370880,4,[4,0,1],false) := mkSlice (w := 44) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (15728880,3,[0,4,1],false) := mkSlice (w := 4) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (16711680,3,[0,2,1],false) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (3422604288,3,[0,2,4],false) := mkSlice (w := 10) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (4278190080,3,[0,2,1],false) := mkSlice (w := 24) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (211930866303168,3,[3,0,5],false) := mkSlice (w := 6) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (224300372118528,3,[2,0,5],false) := mkSlice (w := 10) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (47850746051952640,3,[1,5,2],true) := mkSlice (w := 17) stop_B s6_B s6_L (by decide +kernel)
def stop_Z : List SliceD := [(281470681808895,8,[2,3,0,1,5],false),(18374966859414961920,8,[2,0,4,5,1],false),(18446744069414584320,8,[2,3,0,4,1],false),(4294967295,7,[0,3,2,4,1],false),(17361641481138401520,7,[3,0,5,4,1],false),(281470681743360,7,[2,3,0,1],false),(71777214294589695,6,[0,2,4,5,1],false),(14757395258967641292,6,[3,2,0,4,5],false),(18446462603027742720,6,[0,3,2,5,1],false),(4278255360,6,[0,2,1,4],false),(17294086455919964160,6,[0,5,4,1],false),(18374966855136706560,6,[2,0,4,1],false),(1431655765,5,[2,3,4,1],false),(264913582878960,5,[3,0,1,5],false),(6148914689804861440,5,[2,3,4,1],false),(14699973487531969536,5,[2,0,4,5],false),(17361641477096079360,5,[3,0,4,1],false),(3435973836,4,[0,3,2,4],false),(225176545447116,4,[2,3,0,5],false),(14355442858917939,4,[2,0,4,5],false),(3689348813882916864,4,[2,0,3,4],false),(12297641735351828480,4,[1,5,2,3],true),(18374686483949813760,4,[0,2,5,1],false),(1347440720,4,[3,4,1],false),(1426085120,4,[2,1,4],false),(4026593280,4,[0,1,4],false),(263882790727680,4,[0,1,5],false),(264913582817280,4,[3,0,1],false),(280375465082880,4,[2,0,1],false),(5787213825698693120,4,[3,4,1],false),(6124988951712235520,4,[2,1,4],false),(17294086451893370880,4,[4,0,1],false),(15728880,3,[0,4,1],false),(16711680,3,[0,2,1],false),(3422604288,3,[0,2,4],false),(4278190080,3,[0,2,1],false),(211930866303168,3,[3,0,5],false),(224300372118528,3,[2,0,5],false),(47850746051952640,3,[1,5,2],true)]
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
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(0,[(0,2,3)]),(0,[(1,2,3)]),(2,[(1,2,4)]),(5,[(1,2,3)]),(0,[(2,2,3)]),(1,[(3,1,4)]),(0,[(3,2,3)]),(2,[(3,2,4)]),(5,[(3,2,3)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(1,[(1,1,2)]),(0,[(0,0,3)]),(2,[(0,0,4)]),(5,[(0,0,3)]),(0,[(2,0,3)]),(2,[(2,0,4)]),(5,[(2,0,3)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(1,[(3,2,4)]),(0,[(3,2,3),(0,2,3)]),(0,[(0,2,3),(2,1,5)]),(5,[(0,2,3)]),(0,[(0,2,3),(1,2,3)]),(0,[(0,2,3),(0,0,3)]),(1,[(0,1,4),(0,0,4)]),(0,[(2,0,3),(0,2,3)]),(10,[(0,0,3)]),(7,[(2,2,4)]),(10,[(1,0,3)]),(2,[(1,2,4),(0,1,5)]),(0,[(1,2,3),(0,1,5)]),(5,[(2,2,3)]),(0,[(2,2,3),(3,2,3)]),(10,[(2,0,3)]),(15,[(2,0,2)]),(10,[(3,0,3)]),(0,[(3,2,3),(2,0,5)]),(0,[(0,0,2),(2,3,5)]),(0,[(2,0,2),(0,0,2)]),(0,[(0,0,2),(2,1,5)]),(5,[(0,0,2)]),(0,[(0,0,2),(0,0,3)]),(8,[(2,0,2)]),(5,[(2,0,2)]),(0,[(2,0,3),(2,0,2)]),(0,[(0,1,2),(2,3,5)]),(0,[(2,1,2),(0,1,2)]),(5,[(0,1,2)]),(0,[(0,1,2),(0,1,3)]),(5,[(2,1,2)]),(24,[(2,0,1)]),(0,[(2,1,3),(2,1,2)]),(24,[(0,0,2)]),(24,[(2,0,2)]),(1,[(1,1,2),(0,4,5)]),(0,[(0,2,4),(0,1,3)]),(0,[(2,1,3),(0,2,4)]),(0,[(0,2,4),(0,0,1)]),(15,[(2,1,3)]),(5,[(0,1,3)]),(5,[(2,1,3)]),(5,[(0,0,1)]),(0,[(0,0,3),(0,2,5)]),(0,[(0,0,3),(3,2,5)]),(0,[(2,0,3),(1,2,5)]),(0,[(2,0,3),(2,2,5)]),(0,[(2,0,3),(2,1,5)]),(2,[(2,0,4),(2,1,5)]),(3,[(0,3,4)]),(24,[(0,0,1)]),(23,[(0,0,2)]),(0,[(0,2,3),(2,0,3),(2,1,6)]),(5,[(3,2,3),(1,2,3)]),(5,[(2,1,2),(1,2,3)]),(5,[(1,2,3),(0,0,2)]),(5,[(1,2,3),(0,0,4)]),(5,[(1,2,3),(0,1,4)]),(5,[(1,2,3),(3,1,4)]),(5,[(2,2,3),(3,2,3)]),(29,[(0,0,2)]),(5,[(3,2,3),(0,1,4)]),(5,[(3,2,3),(2,1,4)]),(5,[(3,2,3),(0,0,4)]),(5,[(3,2,3),(2,0,4)]),(27,[(2,0,1)]),(5,[(0,0,2),(0,0,3)]),(5,[(2,0,2),(1,3,4)]),(5,[(2,0,2),(2,0,3)]),(23,[(3,0,2)]),(30,[(0,0,2)]),(23,[(1,0,1)]),(26,[(0,0,2)]),(5,[(2,1,2),(0,0,2)]),(5,[(2,1,3),(2,1,2)]),(5,[(2,2,3),(0,0,3)]),(5,[(2,0,3),(1,2,4)]),(5,[(2,0,3),(2,1,4)]),(5,[(2,0,3),(2,2,4)]),(5,[(2,0,3),(0,2,3)]),(5,[(2,0,3),(2,2,3)]),(0,[(0,1,3),(0,2,3)]),(0,[(2,1,3),(0,2,3)]),(0,[(0,2,3),(1,0,5)]),(0,[(0,2,3),(2,0,5)]),(0,[(0,2,3),(1,1,5)]),(5,[(0,0,2),(1,1,4)]),(23,[(2,0,1)]),(5,[(0,0,2),(2,1,4)]),(9,[(0,2,3)]),(5,[(2,0,3),(0,0,3)]),(5,[(2,1,3),(0,0,3)]),(5,[(2,0,3),(1,1,4)]),(5,[(2,0,3),(2,1,3)]),(5,[(2,1,3),(0,1,3)]),(5,[(2,1,3),(2,0,4)]),(26,[(2,0,2)]),(5,[(0,0,3),(2,0,1)]),(5,[(2,0,3),(0,2,4)]),(5,[(2,1,3),(1,2,4)]),(24,[(0,0,1),(0,0,2)]),(5,[(0,2,3),(2,0,3),(2,1,5)]),(28,[(2,0,1)]),(5,[(0,0,2),(0,3,4)]),(5,[(0,0,2),(2,3,4)]),(9,[(0,1,3),(1,0,4)]),(1,[(0,1,3),(0,0,4),(1,1,6)]),(5,[(2,1,3),(0,0,3),(2,0,1)]),(8,[(1,2,3)]),(0,[(0,2,4),(0,3,5),(2,0,6)]),(0,[(0,2,4),(0,3,5),(2,1,6)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,3,5,7,9,11,13,14,15,17,19,20,21,25,27,28,29,37,41,45,46,52,53,57,60,61],[0,2,4,6,8,10,12,16,18,22,23,24,26,30,31,32,33,34,35,36,38,39,40,42,43,44,47,48,49,50,51,54,55,56,58,59,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,8,32,128,512,2048,8192,16384,32768,131072,524288,1048576,2097152,33554432,134217728,268435456,536870912,137438953472,2199023255552,35184372088832,70368744177664,4503599627370496,9007199254740992,144115188075855872,1152921504606846976,2305843009213693952]
def stop_QM : List Nat := [1,4,16,64,256,1024,4096,65536,262144,4194304,8388608,16777216,67108864,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,274877906944,549755813888,1099511627776,4398046511104,8796093022208,17592186044416,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,18014398509481984,36028797018963968,72057594037927936,288230376151711744,576460752303423488,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 173 173 274877906943 26 38 274877906944 (ofL [274877906945,18014398509547520,4294967296,281474976711680,67108864,4398046511120,288230376152760320,68719476736,4503599627386880,1073741824,70368744177920,16777216,1099511627780,72057594038190080,17179869184,1125899906846720,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,268435455]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[23,38,15,24,36,27,10,25,26,32,8,19,33,29,5,9],[6,47,113,31,42,17,58,55,37,78,20,34,64,83,28,11],[86,103,101,92,119,71,74,134,118,139,102,90,35,44,69,30],[149,157,1,146,43,77,95,138,52,61,22,63,93,110,161,72],[150,79,106,151,41,131,82,122,80,125,96,104,76,105,123,126],[112,39,97,14,84,3,49,124,0,4,12,40,108,177,140,152],[88,48,85,121,54,68,127,2,53,57,87,56,120,62,158,173],[174,45,46,50,73,115,180,324,353,60,107,160,179,59,109,128],[133,176,65,91,94,141,192,363,391,1037,132,181,286,307,393,395],[418,429,432,905,51,148,187,198,264,305,428,706,1278,154,164,175],[178,182,188,212,254,268,274,277,294,303,319,321,343,351,417,421],[495,543,1035,1036,183,185,204,205,207,242,244,247,253,265,267,272],[273,285,290,292,299,311,316,317,323,334,346,348,349,356,370,383],[388,389,412,534,547,553,565,566,598,644,707,70,130,199,200,202],[206,208,213,215,221,231,232,233,243,245,246,249,250,260,261,275],[278,280,284,288,289,295,302,304,308,310,312,313,314,318,322,325],[326,328,330,333,339,340,342,347,352,357,359,360,361,362,369,422],[424,427,444,445,459,470,485,486,498,529,544,568,569,591,635,639],[672,677,678,698,741,751,872,884,899,900,1034,1047,1102,1126,1152,1153],[1277,1301,1370,1473,21,66,117,129,155,156]]
def stop_d_4 := dS 443 [0x5ae01783560e1785c3570e01e0d78501e0d783ad52c02783ad52c0e0d783505b2783ad505be0d7835a1e027835a1e01235cfde8d12785cfd1c178351ce8d017851c017865e58cde8d127858cd1c17835481c178351cb80783543e125c352c00a783500a5b78351c0097835014c2f783505b225e350184d78352c019278505b1927851c0178352c0d0d278505bd0d27851c013e5e5dcd01182551e0118359a013803f59a013e5e528dcd02459a017835fa0200d351c01358d531d15c336e5125c85e552c0e8278505be827852c079783505b797835cc01797850179e8785]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (dH stop_P 173 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 47 = stop_d_4.length := by decide +kernel
def stop_d_5_0 := dS 1559 [0xb01e9df8565be0124563be023456fb08b1f85648ea011826dcd01245489a01183651e0123469a018ed18369a0118316e69aea0118569a0118c4d56d3dea011826d3d9a0118369a011838a601eb2f29236f5d11d1258569ab801835630d72d12358600a39183569a009183566be0124564828ea024628ea02478d60392349fd6d3d28ea0246280be02456bcdd912346ea008f8456608b1f8369a6011836fa602923601200d358600b39234628dc690246dc690082460120e2f34641e011835628b80e9d45627d36d01185636d1185c356b836d01185660124e24661e01183567cd40d15c3561be012358d676e012358d6012358d413f60e82f12358d628e0154e246a8d612358601392fa3e246488835d1246fae0124562c380278363805b27836012cd2f34631d0118336e6f8e31d11835631d1185c3564831d01183631d011834c64b11825c560118285e56487098160d676098160d670985a160d67098160d4c608e01aed24673a98135601db2f234648019bd1836d0e011823648cc0179186480179e818675cd01db262c0682783605b6827836cc0168278601e8278501e8682786017978350179687836cc6017918660179e8186cc41d01182641d01e8182641d01791836481e8f8246039e81825603979183564869179183638168278363a12c2f3456726d3a125626d3a11825602e3a1183564826d3a124626d3a61246,0x6008592ad3660159e0d366081595c360081597836b0d6008593660086b593601c0d593c8601abdc0d2c86b0d0c0d23c8606bc0d23c860081c0d5936608b159360b1d6b12361c601183660159a93600b6b234606bc0d234620d0159783660a6d159360b1da6d12366045d2934690d0159dac861595cda3c8601200d3c8601bbdda3c86012dbd3c8601e0dda3c861c01da3c862806bda3c8601c9dda3c861c01da3460129da3c8601c9dda3467bead0b1d1262c7b0278367b05b278362c0bb2783605bbb2783601d0d278501d0dbb27860155dbb783660155dd0d1860d7d1593561c013c8613f61c015935690d00815956f3d00859356008592ad356b0d008593560086b59356d91e1d6c456f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 47) (nx := stop_x_4) (dH stop_P 173 109 [0xeb7eb0914cfe70016c3db0030ebd93000bff00bef0ddabab1e7d968fe1d0b8f0b5cfedd7d04d7d67fe0d0002fe02fe50fe50fe0bfe0bfe7990aaf97d005003cfed0dfe42fed66fe29fe47fe023fe65fe0736fe9ddabab935fe7dd0036fe35fe00dd101b]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 := dS 1201 [0xe24670c0108d2670c0119266a0c0108d464833d05ed1460c008108d4670c00813600bd8b12366063e12360582f12783601192f2783660e01783568e0127836012788e2f360a6d127836016ed278360d7d1278362caee12783617d2c02783617d2c0123601bbd2783670e0127893d6012783ad5012783ad93d649e017893d3601e0d783501e0d7893d3601e0d278362c027893d3617d01293d3605b27893d3605b1293d36e8d012785e8d05b1278605b127865e62c05b12361c0178351c01278361c05b1783605b1dc2f783617d05b278368cd5b127836601e0d78361c601783600bd129236e6e01200d36701200d3667d0200d34605b200d3467012900d3691d01200d3611d01200d4601200dc6d4660129a93601200d34962cb8027836b805b27836043e127836012781e2f360128d2f34600a1783503b1278362c0092783605b0927836bae01278360127825e3601d2d2783660184d183620d28017836282c0278362805b278360682f12783646e01278360127800d36011927852801192786700b1192600b11918262c008278360085b278362be012783666e012783601278dbd3633d605ed146280081783690d615925c6f3d6125c36676d125c3690d01278590d01592786acd0127836f3d0127836012782ad36076d12783690d01278c8660d7d1593601e0ddbd3c861c601593600b6b23c8690d60081596f3d60085936,0x7f8d01293611df8d01246f8d12b6d3467017aac530d054d124601fb2f234630d00a1183630d3b11823630d52d12346e0e0184d18560087aac4530d3b082346a7e12e12456ffd7012fe2f69aedc01246480184d183628dc053]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 47) (nx := stop_x_4) (dH stop_P 193 175 [0xe170e6c10b9d064fed9970abf529fe0d3f0d2f9770d9f9a9fea8feabab790d8fa9fe79eb0d6f69feebebdd00d6fdd00dddd99d0acf7efe97dfe0acf79a6fecccc4b0a5fe5dfed0abfdd7cfe0abf0974cfe050dccd05ebd2c02ca4fe77da3fe9d05704fedd7c7c0c4fd70599d7d990c3fd74cfe00c2f09000c1f4cfe24fe41fe41fe97eb0dcddfbfb709000a5f0a5f79eb07706fe506fe06fe6c06fe79724fe24feeb974cfe05eb4cfe]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 267 = stop_d_5.length := by decide +kernel
def stop_d_6_0 := dS 1599 [0x801e818257380179183573861681823705a1e82460981e824570981793457489816823477d8dd8012577d81ced23577d8012a4d577dee0123578cd80d1d23577d801ac3577d80129357012cc2f345711e01234577d801a9357d800a118357283dd079d24573dd079d12457d8642d1234773a123563a1182356a6e3a1234573a1234503f5726d3a124563a0fe12345702e3a1234573a1fe0234575ee3a02345726d3a024563a0e824563a072d23457483a123463a6123463a1234585726d3a01245779e01fed245701fed2af2f4573a1234e4d577c908b12577c901d1d257c901292457c901a9245728c90792f245728c902470d57283dd02456287ee02456a828c90245728c9072d24570ddc90082457c900824c3d57a0dc90082457c900824495728c900845648a0dc901247a0dc9601247c96072d124748c9168246a0dc972e01247a0dc9012426e7c932e0124573ac9124564a01ac345727d4a01185627d4a01183574a011895e564a015b2f183574ae4a01183577cd4a01183574a011815e3574a0672f1183574a1185c356b94a01183574a011835e35727d4a01184574a011895e4574a1185c3457a0d4a01183574a0f72f13457a84a01183574a012934574a01a934574a0118349574a072d118357eae4a0124579a0123457b84a01183574a00a134574a0091183570dd4a013457a0dbad012457709813564b09812457,0x601e81826601e8182476072d1e8247601e868182760194d2460962f12346601791836601791834760179681837cc6017924760179e824760081e824724d601e826601e82c86741d0123641d016818237cc41d0124641d01e824641d0179234741d0123c8601e82c85648ca1e824659e012345701e8248a601e8f82457481e8245860179f8345701791835857039e824560397923457039682c4d45711e0392345703917c23476901791835748691792347fbe01234648891e82460cb1e8246abe01234601e82c5d5601e8285d46e3d01e825601794d2f35603ce82456880126fd45788010ad34574ee012345748881e824648881e868247881db68234748ba168246dcea7d012457a7d01e8245748a7d1682347385a16818237981682344c73]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 267) (nx := stop_x_5) (dH stop_P 173 356 [0x14eabdab0e8a6eab95cfe7d7bfe3e8a3e03eeb1e0deb0e01eeb68fe5cfe00d0b8fdd1e8a1e2a990e10e90eab001e7a0baf7bfe00b8f001d2e1d1e1d003e11e012e911ab1e39eab6615e8a1992d1deab0111eeb1d1a1a11d1a1123cfe03a0a2f4d31e08a8a1ce8a3e09e8a1e01e8a12122118a8a117e8a111e00e10e023310119ab03a3ad01e8a1fafa00e1818161612c2c49920b2211890efa02fe22bc23fe4e4eaea47fe065fe4421a0ddd1a1a221a2d03a124e8a0e5c8a8a1e31200336fe5e02e335fe003a0dd219122c61812c2a2a3a3a1a99310200e8a0e9221a1a02fe02fe4c4c1e02fe224c202fe02fe0e9001a1a03a3a0e21b13002e8b2e313003322009e9c4c29ee9c2cbe9c03a3a1102a2a6e9c03afa001fa4e12]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 1543 [0x981260d477609813660980813474b6012464b6098124760981260d47fa0982345789098160d457e3d09813560981f2d4569ce09813457098194d2457384b0118257738098160d5741d098123470981db234770985a1364b05a12464b0985a12470985a1260d477098134c64b01244c64b0981244c70981260d44c709839234570981e2d345731d0981345709813e1345709813a5e56098105e4560983c345601e2d38d345728aa01183579be01234601aed2346aa098160d457aa098118357013e134560087a2f2456e9ea0124573812b4e3567e9389813577383a12357383a11823573a5a123463a12344c63a123480d573a98123457383a612347b0e0165d2560165d29f2f56165d25c356b0e01281d56011a65d356008165d3564801ded2347019bd1835601e82fbd56add1e824561ed1e82456701e825698d701e826701e87c2601e87c182670194d2560194d182566ad01e8185601e82b5e5601f3e7918357aa01791835701797c1836cc017918560179e8185601e82d4d564837d011823748019bd2347d0e01234648701e826480194d246c9e01234648cc0179247480179e8247480081e8247701db2365cd01db24601beddb246b9e01db2347014a2fdb23470081db2347cc01db24601e8db2460179db2347016827836601ded234760126fd466010ad3466010ad23470c62f12346cc601681827601e82467601e826,0x601e2d2347f901e2d34578801e2d345705a1e2d234731d011835631d011834574831d01234731d380118357062d118234c731d012344c7ebe01234601da2f23467059d135648059d1234722d0118234c7059d12344c770988b135770981d1d3577098562f13572de0981345709813d5d56098372f134570981a934570980a1345709813d4d560981a2d456098172f1345770980813570980811835709812be2f45774b012564b01182564b01182457a0d4b01245774b09815674b09812574b0981182574b1de0124574b0462f124577098160d567098160d45709808160d45772b09813577280981357284b0124570981192457487098136484b01246484b0981247480]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 267) (nx := stop_x_5) (dH stop_P 193 535 [0x10e0d12c2c1003a3a9d9fa0d3f9dd0a0a11d90d2f1dfe1dfed114fe10e1b0e10e34e92e30e9fa997e170e1fa1807fe07fefa1fa1e012201fa001fa00100661fafa11e9190dfe110e8ad9d2a2a0dfe0dfe112c1e1fa0e16161190dfe0dfe12cfafa117efea6fe0bfe0bfefafa1e8203a1fa90dfe31fafa17efe02e11e00e8a11e8a13d11a6fe1e0110e03e8a13d0e121fa1e01fa1e011fafa90dfe7dfe7cfe0bfe0bfe11311317dfe3e11e8a13d13a117cfe0e3a2e11e0dfe1a1a0dfe0dfe13d0e12c2c011fa1fa001fa001fa0010fa6e0d2e12fafa1fa000e90e48a8a0b01fe103a44003a3aa5fe03aa5fe003a0031a1e3a8b1ad1a28b3e41e6c8eea442eea0ecc0e43a00e1000e50e406e41e1001eea003eea2e00e11e4005eea1e0441e01010e3d3e4a4fe9441e8a4e42e31e8a110e42e14416eab115e48a8a3e48a8a1e40e10e8a403a3a5e41e01e45dfe68fe440bfe0bfe5e40c5f5cfe444e8aa4fe0a3fed1d10e30e8a118e8a000e18b00dd130c4f2e1aaaad32fe5e310e31ab3e313eb132fe2e10e31ab32e1eb9770c1f74cfe90bff7a7aaaaa2e00bef00bdfdd00aaaa42fe042fe0e019930edc1e9abab1eb1ebaebeb1ebeb10e04fe768fed0baf96e8a0e2a]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 1608 [0x129f2d45603c92d245603c293456129eb3585601f8f2d456d8e01f834570391285d347aae012345721d0292f2345721d0392345703cf8345603c1f83457788012a4d57788c7d123577c2d012357788012935711d880124578812b6d34578835d0124574809d0123478c8801a935778801a9357a88801a9357734d0123574834d012347a834d0123578801f9d34577fe0123457b9069d12457ace069d12457880128d34573ee0123457069d091245788012a4d45788c7d1234577288801195772888d9135788d9119245709d601234788601a934734d6012347ea88012457a8fa880235760a9d12347dae880124579a88013457ba01292457ba01a92457288ee012457a0dba601247ba6072d1247faba012457ba09d012457ba8801a9457ba34d012457fcdba0124578801a9b4d45734d012b4d4570a9d12b4d457282b01924577282b01357fa2b023457fcd2b02345703961d234570a9d61d23457ece5dd0124573800a118357380119182570c380123473801278363800b12347601bed246601beddb24701db23c867b01db23473801db182375cd3801db2473824d01db237012b2f2346014b2f2346705a8b1237705a1d1d23705a129234705a1a9234705a1192463801b92f23476ae01234570123fd3457c8e012345769e0118d24570118d2bf2f45760118d234705a118d234799e01e2d23472801e2d345701e2d10d3457,0x61e01234572803bd2345701992f23457603bd1234727d40d0118567cd40d011835740d011815e35740d1185c356a840d011835740d0129345740d01a9345740d0118349577de01234574b02ed1245748b90171d247b960171d24748171d23458705d890129347890129c6d457f5d8912934572889011918572889d9118357012358d50cb12923470cb1a923470cb1192460572f123460cb39123470c1d1182357280c1d2345760c1d123478901f8a3d4570cbc1d12347dad6012347dad0cb1234701d3e23488d7a0d22e0124570cb194d2460194d2488d60154e23460472f12346a8d6012347f9601a93476012c4e347f9ea1245857f99a1345857a8d1235856f99a013457a8d01235857a8f9612358748017ed24601a3e23466017ed246039f7d234570]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 267) (nx := stop_x_5) (dH stop_P 216 356 [0xd913886c6c3e80e3f3a000e3a0e800d0e83a3a11002102a2a9a9a2c2c28fe8a68a0fa9e7dddd1e703ee0199330b103e8a5e013969c91136613009e8a00d2e13e0aafe3317a01001fe9c1e28fe4400449c45aafe10e3ad9a9a113e8a0e9ad1e03e8a194e42e11e8a4e44e15e402e41e11e018150e00e500e1320e12121e018150e00e515112c1612c2c30fe30fe1ead1ea2c2c12c2c1e200802201210fa21b1b8812138812a2a3a9931035c106fe06fe0e12020d201279a79a00dd7a7a0042fe097797a7aaaaa4e042fe005e90e3abab10011310011000eba0e11e300331e030e10033e17199337a101e8a0e05992330e1922c61199319932a0e0ffe0e2c1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 := dS 1589 [0x48a7b8d00839345700839f83457ea008245857a80081f8357b8008f834570086bd2345700809f8345700811ad345733d0134585706d009234574806d012347d3d06d01234706d012348a77044d12357044d12348a78c0081f835700812935857008151d3457fb601246fb601f8247601f82a3d4702d60123477601f836608b1235877fa6012376086d12347760391237ea601246ea60391247603912c4d479a6012347a8601f8237a8fa602366012923587286039234760151d234700b123458760081f8347fa60082347600839234706d60123476044d123476039123c87606b1235877b603923476039bb234776901275e57dc69012464828b86902470c6901234748b8690082476901278366900b123470fc12923470fc1a92347023e1234669023e123477ae0123457480184e234704bd11823572804bd2345741e0123457604bd123470174d24e5d578ae0123457b801e9d24572801e9d345728b8024e5d5701892f23457b800824e5d5729d01a934570662f124567ec012a5d5727dec0118257ec11825c35701182f4e3577ec0118357ec125c3457012f4e3457ec074d2456fee0124567b8ec01257b8ec011825736d011835636d01183457b836d0124570121d2f4560124e245679901ac560122d2f3457990128d24570a62f12456b902bd1245702bd0924566ce02bd12457996054d1247fb0174e245703bd1182357,0x28ea0392457280392c4d45703923fd345728023fd3457280392348a728ea024585728ea0124572806bd23457bcd01234603919b2347bcd28012347280399b234770151d235701a92f51d2347b8051d2345700951d234570151d2348a70151d9b2347d3d57d0123470119248a60119f8245703919245628039192457011951d24572803926c4570151d26c457a853d123585753d12370d585753d119245857d91f823457d919b234587d9126c458576afb01f845701f85e2f3457a86a01f83576a0129358576a0151d3457a80120fd35701f8a2d45658e0121ad457a80121ad357fb0081f84570081f8a3d45702d008f83457008f895d34570081f8348a770081f8357fa0082348a7fa008f834577008392357ea00824560083923]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 267) (nx := stop_x_5) (dH stop_P 229 421 [0x191a199d1d91a90b118fe99002a41fe2a0e39241fe2a2a3380fe5592a505221e24fe3e41fe3e8a199eaea1072f1a1a1192a0a3f9a2a2ad19a32e21d220e10101011441e018150e00e58801162ceaea110e451e12e90b0b4e9aefe0e10b99d44109951e018814b4b1e450e42e6c0e9106fe06fe32c714b012c02e3b7ffe2e2ad5110172e9110e931d05110cbcb0f0f10eba110d105d910eef24fe24febad550e199014b4b132b010bfe1088f0edf0ecf0e1331133130e11e30e11e3007d2e02fe07d71e92ecc9b9b009b9b4b2e9cc9cc9771e02fe19933d14e01e02fe09a9a16c6c90eaf99d09a9a0e1adfe0e46feadfe0e3d02fe02fe16fe11e93e32cacfe9950fe0abfe0cc910e50fe11411991e0bfe111e0bfe10fefa0e6f0bfe0bfefa0ecc50fed4c4c0e6f4eccdcc50fe0bfe4c0a0a5c5c11d1a0e0bfe1e91a1a6c6c84b4b0e5f12e9443e10e41449922998a8a441e98a0e9202fe02fed10e801fe01fe0e4f]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 := dS 1608 [0xd01e1d345728b80e1d345728009e1d3457280119e1d4572801e1d6c45728d91e1d34579ad01492f24579ad0123f2f4576cd0118356486cd012347018b2f23457fb01f82403f57fb57d01245701692ff8245702d012a3d45702d57d023457fb01295d457044d12a3d457044d295d34574be01f82457fb01248a6fb01f8248a701f82a3d48a702d012348a7d3d01295d3477fb01f856701f8a3d56757d01f8357702d01f8357701f895d3577044d1f83577fb012567fb01f8257702d01235708b1f8356096d1f8345748086d12347fbfa01245702dfa023457d3d086d12347086d12348a7086d1f834577ea0125648ea012467ea0391257703912c4d5779a012357489a0123479a018ed23479a0123416e79aea0124579a012c4d45703918ed234700e0392348a70392348a06e7039b3e23457039295d3457d3dea01246ea01248a6ea01f82457ea0391248a7eafa01245703912c4d48a7d3d9a0123479a012348a7b8d9a0134579a01f834579a011835857a8fb01f8257a801f82a3d570129f8235705d01292358711d01292585701292c6d5857fa0292356f5d1292358571292b6d358570129c2f34579ab8023457cae01234630d1234586016bd18235700a1f8345700a1183585700a39234570182f1234579a0092345723d03923457012349fd601234589fd7fb2801245702d2802345772801f8357728039235728ea02456,0x601bbd23477b0fdd123476010c2f2347012da34c5e7fce60124697d01c0d23477b01c0d234701bb27836601cb2f2347601245e46601e0d346601e0d23477601d0d26601d0d18267601d0dbb27601d0dbb18276013b2f24600b1234660155d183660155dbb183760155dd0d24760081d0d24777b01bb2377b01bb1823790d0159256acd01592357f3d01592357015922ad357076d159235790d012c85690d01592c857f3d0123c857b0d015923570d7d123c85706b159235777d012c85677d06b12c8571c0123c8572806b23c85701c9d23c85701192c8560081593560081593c857b0d00823c8570086b23c8571dd0123c857076d123c857701d0d256ca00a11835781e01182357cad9126c457aad01192457aad0126c45700a1e1d34570082f12345723]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 267) (nx := stop_x_5) (dH stop_P 248 534 [0x1993dc331003e8a0332e7b8fe711bf7a7aaaaa3e011afdd00aaaa3e01993dcdc1e9abab1eb1ebaebeb1ebeb0e8a0e2a14eabdab0e8a77119f7d3e8a5e03eeb000eeb2e07119f00dd5e706fe1176dfe2e6c06fe11770597b7fe05114f0a6f0100ab5fe0597b6fe0a5f0512e71e172a2a06fe6c1306cfeb7fe00d05586fe97b6fe02b14e91e13dd055915012e71e103ad2e7dd03a110a0a2e045fe2e06cfe86fe11dd9950051330e1441185fe3440550e032a2a335c5c85fe0d212e64fe91e864fe12d06fe06fe906fe1110ef199eaea610df81d8d191881e92e106fe06fe32c714b0ebeb11811e86bfe2e1885bfe2c4e80e2c0518011501180111e90e12e810d0e81557ffe5510111e0991e101fe01fe1db1fe0b0b110e0bd10b61059cd0dd5d0d1a90b9d39a93011911db0fe0b1e132a2a3e92e19aefe18830e1d50d055e9c116c82cea145fe45fe4402a0e40d51fb0e40fff2c4b0e43113e408ef0f0f14e428fe03a3ad30e411dc4040e6d2111e031000e10e33e12e011d310012e059940e11e7cd188d213e05baba81fe906fe1d0512c2c011afe1afe9199d1e9d1a1a9affe]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 := dS 1554 [0x76076d159237615925c3601592783690d6012c8690d601592c87f3d60123c87615925c3c8701592783c8720db0d601237b0d6015923760d7d123c87f6d60159237601bbd23c87601245ec86601e0d3c86601e0d23c8760159230cd720d606b1237606b15923777d6012c8677d606b12c871c60123c8728606b23c87601c9d23c87601192c8600b123c8660081593660081593c87b0d600823c8760086b23c871dd60123c876076d123c8701c0d23c860081c0d23c8790d60124690d60159247f3d601234776015936608b123c870b1d123c867b0d60123760d7d123477606b123777d60124677d606b12471c6012347a8601592376012923c870fdd123c86601a923c8760159234977dd0123c8628606b2347601c9d234700b1234c876008159347b0d6008234760086b23471dd60123476076d1234701c0d234c8716d601293474de60123475de601234720d601593620d60a6d123720d6016ed23720d0b1d123660a6d1234760125d2f34760129da3476012ad2f3477dd012da34767d60234ff2f767d00b2346a867d60234717e6045d23476045d234f03f7a86045d23476045d234497286045d3460159da3c86b0d012da3c87f6d012da3c87012da3c80cd706b12da3c872801da3c860159da34c8706b12da347a8012da3c87012da3c84972801da34c877b0b1d123677b0b1d12377b0b1d123477b0127836f6d012da347,0x60128d2347601d2d1823760184d23472801278366012a4d4600bd12346760119266011918267286011927286011918270762f1234660d9126c4782e0119246b900b12347700b1236700b1234700b118236a800b1234700b1234b03f797d00b1234772800b12372800b11823700b123470d700b11924600b126c4600bd9123476a6012934760081ac347008127836066d081234733d60134633d60081347600812934761d9d23466081d9d234760119246728600813728600811837600811924700b08123470081aed234760192d2466008192d247601abd246601abdc0d24760081abd24724d601192624d00b123660a6d123c8790d6015926acd60159237f3d601592376015922ad3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 267) (nx := stop_x_5) (dH stop_P 287 710 [0x774e1b2e02fe1e011990e770fe77ddcafe4e7dddc8fe0cafe00dada9e0d701e90e10a8f1e90b0b990a8f3e8a0d0e71e91e8a3e91e8a7713bf1e8a1e2a1e00edc772edcbdfe1131173dfe0e6c152f3e714ff8ffe6c6c0e977c9fe97c7fe03b03b8efe151f14cf01071fec4fe14bf97c6fe150f03bc8fe03b1e1d0a7f00110140fdd54e00e3b0e75ffe00d7d5e75ffe070fedddd0e3b4e01e3b7711e6c0e716c112df7149f30110a7f012cf04a5ffe00d7004ac3fecbc7fe00d0057a7a1199312af08afe990e10e9abab171fe0e1ba0e2adebeb171fe02a128f0129f79971feaa17bffe8dfe97c6fe02b2b1e910e910e93dbbfe00596efe1c5fe24fe125f50770e12e8a00bad4a4a5e0d0e7dd0e1d0e0d2e0d1e0c0fe0e0c3fe8dfe118cfedc2fed99c1fe50133104a00d04a4a7d00ddba4e0dbaba2e6c0e710e6c06fe06fe30170103b3b4e78bfe0e11e2ad1130e101bffe3e2a5e0177d2e9110e909fe09fed89fe004a4a101993123f08afe3e2a1e0befe02a2a129f0d04a113e09153fe024fe88fe0d551199132f011331e5d0e2c993dc017010d02e7bdfe0e12a2a17d6ffe552e01d11e011300dc113bcfe123f0e01b1b5e0bcfe0d2e0baba770eba3e0d1e72a2a00baba2e0d0cb0eba7ad0d0399daa0d2b6efe93d2e0bad771e0dbaba2e7ba1e0330d4a0d0e04ad37d2a2a1e01e2a00711311dd7a7a001e77a7aaaaa7e0dc,0x2c2c0ecc19993fed14fed0a8f0a8f77d0e7dd0e0cafecaca1e092fe791fe2e7dddc9fe0cafe3e01e9fbfb1dc0eba0e10e8a0e2a14efbdfb0e8a77cdfed7790fe770078b5e8a5e01edc770edc00dcdc2e053fe0cdfe7790fe77ddba2e8a]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 := dS 1525 [0x84d234728dc02346487011926487280119273ae012346480d9126c4770c012360c0108d2460c0108d23470c0122f2f462ae0c0123470c0972f123477280c01237280c0108d2470c01192460c0126c460c0d9123476a0c01346dc0082346b8dc0082347dc008123474833d013460c008134648728008137480081192470c00812347480192d24648008192d24762e60123477d8d60126760134e23791d608b123776012a4d6700bd123673ce6012378c601d1d237a1d608b1237760c1d123776015bd2377fad60126701e6012377cad60123796e70123620d608b123720d601d1d237760a6d123776016ed237ead60b1d1267ead601267601ac36d8d60124660134e2347fad601246cad6012347ead60124678e0127836012fc2f783620d01278362c012783617d01278360127893d3605b1278362c6012783717d6012783760127893d37605b127837b960174d2477601293676012923791d6012923711d60124611d60129247601292c6d47e8e0129234701200d3460129200d347601200d347a801200d34735d601246b2e6012347cfe6012468c601a92376012dbd3477601a9367601a9237608b123497a8601a92376012923497c2d6012347b86054d1247b80127836601f9d3460b52f12346601eed2347600a11836600a118347603b1182376052d123477066d1236066d118236066d1182347066d72d12347009127836,0xa847d01234747d0123470d7701199b2601199b182647d011924670119278d6ddd011924647dd912346dddd9123460d911918257089d1192461cd0d9126c47089dd9126c470129a2d4569c25d1234577008c1d2357b8008ac456b90087a24630db8008234703b087a2347008097a24633d05ed145633d0272f13457073d087a246b8008d9d245700819b183600809238fd5770192d2560192d18256efd0192d2460192d9ed24612e1234560ddbad012457487012a4d6ffd7012364870c1d1237487015bd2374803b11823748052d123477dc01236dc011a246dc053e1246dc0282f123471aedc012347dc00a12347dc00912464801d2d182374801]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 267) (nx := stop_x_5) (dH stop_P 358 828 [0x8a8a9a9a8a8a2e9a5e8b02fe02fe9afb1e3fb25fe075fe9a74fe056fe9a9adfb8b8b8a8afb9a8a8a9a9a3e8b02fe02fefb9a331e0d9a5e0b099f2e9a0b0b8b8b0ecf9a0b9a000e0b8b0b0bd9a1e08b8b1e0d8b0b0074fed25fe008a8a113e8a02e50e2a50519ff1a0f0efb0e2a00dcdcd0e2a50d7ffe517110e50e2a00e513e0178bfe1776ffe01e5bafe2a2a6c6c2e2a11e92e2a0e970e6c114e2a3e955058e6c2e9772e976c6c9b9b993e7d9d99b9b4b4b90e7992e7d93e799dd9971c1c1e4b1e1c2e75ffe163f00e6b0e04e75ffed73fedccfe1e0170fd2fe195f194f55fe96fe162f159fcbcb0d9f0c3f97792b96fed00c9feaa55fe00d2ecbdd18af95fe7a7a9779aa18afd00ccfe2b95fe7a7aaaaa977d7d9d18af7a0d073fe0ddd55fecbdd54fe188f7a2eaa16ffd1fe96fe95fedd3efe158fd9d0e7d9cbdddd0e0dc8fe7ad2b2b0d8f0c2fcbcbd01e2bb9fe52fecb0e2b0ecb7a7aaa799d7aaa97d02bcbcb11ff87fecbcb0e2b12c2c176f553e12a2a177179f0175f94fe0d0e9110e9199174f32c713173f2a993dcddcddcdcd4fedddc0eff00dddcdd0e0dc8afed4fe1e9ababeb0e9110e994fe077110129f3e50da94fe0d0d132c09fe92e799dd0e977b7b99d9d94dfe992e70ecc9d3fe01e97c7c0e91e19933d5e7cd7c79a9a1e7cda3fe8a8a0004fe04fe977de04fe71e90e7dd1e9d9d93e78a8a0c0c90cffe0,0x1e8a2e46eea8a0e41e8a92e8a1e0dfe443e8a00991e0baba3e08b09a771e8a9a379a4e42e159960a9f0a9f957fe3e91e86c6c1e46c0e7d42e1a6c6c8a8a60fe9a99a9a99d0e4221e91e23e8a1a3fcbfe22503e42e21e8a90e8a5eea1e73e43e0ea01144991e491e42e8a3e41e0dfe1e8a00d1a1efb990e51e1d00134fe34fe1198a8a0e9a19a9a0e19a1e14b4b9a9a13e9a1e19a001fffe1a7f0b11d0b0b0e11e37c31137c18b8b19a1fffe8b0b0b8b8b0b0b1e10e38a8ad6fe9d0fefe2e9a0edf9ad9a08b8b9a9a0e8bfbfb1e8a9a9a75fe9a9a19a007ba074fe1e0d5fe9acaca001e5dfb1a4f56fe]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 := dS 929 [0x7012ee2f5670982f123570c7d8b12357063e123567bfe01256701ca2f256771e01256771e0c1d125770c1d128f2f5701bb2f23457056d129356705d01293605d012923f5e7f8d012923470c7d1292357711d01256711d01295611d05d0124670129c6d567f5d0129357f5d11d012457012929d2f34705d012b6d347012b6dc6d457a8f8d012347735d0125635d0edd12460262f1a923472ee01a9245779dd01a93570129a93569c08b123570eec2d012457c2d0124f2f457c2d01bd123479c012923579ca2e12345701bd1a92347a8c2d012357c8dc2d013457c2d01a934570128c2f456eee0124567b801ac56017aac246054d17a246049d17a246f1d7017a267b9017a26b930d0124630d072d1234730db801182372fe01f9d34575fe01234574801eed23472dd00a11835742e00a11835700a17a183630d00a1234743d054d1245743d00a11835703ed3b1182374b052d12457dfd052d12347052d3ed1234703b17a18237052d17a234730d3b1234603b11823e6d7052d1234e6d7e2e3b1234603b0a118357052d0a13457480164e23478fe01234570128d250d457480128d23476fe0123457700917a2600917a182630d0091246012a2f24560184d18356e0e0184d24577280c1d2357b92807a246]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 267) (nx := stop_x_5) (dH stop_P 430 349 [0x1144101e40e519ff114411449911e9161101e45e144551b7f3e2a4993d01b6f331b5f551e13eea441144e11e9d0e93eea63fe5e2c452a28fe28fe40ffffb99119933dc0024fe24fed9a0e7112e41e1010181e425fe94fe1121131100e25e94b9111e81e188111b4f73eea4e11b4f2e44e957fe1e43e6c6e40e1a1b3f09fe111e6c116c6c1eea3e11e6c441b4f9942e11e6cd991e40e6c2e11e6c0e12e36c6cd11e31382fe018a1b1f0058fe9a9a121011efbd79a962eea3e41e90eea1b1f7d18b0e8a110109fe19a99500dfe0dfe8a8a99a9a9958fe8a8a1aff0e1d318b60fe0e1d33990e04fe0dfe0dfe0e91139a701fbfbeaea14418b5512e42e19e43eea5e8a118a8a30e1be8a1eea1aef2eead6fe93fe8a8aeaead0911e6c2e41e90eea]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ stop_d_6_7)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 stop_l_6_7)))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 1136 = stop_d_6.length := by decide +kernel
def stop_d_7_0 := dS 1660 [0xed8012345087b8d80123508b8d8011823508d80123448d508d800a12345087d8009123508d800911823508b928d8023450828d8023470d50828d8019245728d8026c45728079d23457a828d80234508d80123470d508d801192457079d123457d8008234c3d508d808ab23457d80082344950828d80083457d801234c3d508d81ab23457a8d860123408d86012344908a8d80123585087d81682357d81681823573a1234563ad8123457d80e86824573a0234563a06823457f4dd801234508d801e8245748d81682347d861682347d8168234585083a0123457012ce2f456013c2f345601fed234572801234e4d5080081234e4d508601234e4d7d8168234e4d5087c9012567c9012457c90118256a8c9012457c90124495728c90245628c9012457c90082456c90081245748c901246c9601246c901245857c901682457c972e01246c9012426e67c9012357c90118235728c9023457c900823457c9d8012449508c9d81682457c90124e4d570127fd4e4d57c9012456b94a012345084a01235e345084a01183564a01183457a0d4a01234508a84a012345084a01234495084a072d1234508b84a012345084a00912345084a00813457a0d46d0123450846d0123449508bad0124562b01234577380123573860123473805a12347098123457380981234508aa012345738d8682345738c9012457d80123480d508012381d56,0x690179234508486916823470fc1682347489916823478901e824578901793457488916823470cb1682347f901e82457016823c5d570114e234570168285d347e3d0168235701682f2d45701e82eb45701ab234570179eb345703c6823457f4d88012345088801234afd5088801e824578801e8682450848881682347ba01682457a7d0123457a7d01682345082b0168234508738168235738168182357385a1682347381682344c73898168234508380168182350838017c23473801e82457380179234508483816823473861682347388816823450805a1682347098168234508d801ac2345087d8012a5d3508f1d7d801235087d808b12350891d7d801235087d801d1d235088c7d801235087b9d80123508a87d80123508d80129234508d842d123457d8042d1234508d801a92345087d80123495089cd80123450832]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1136) (nx := stop_x_6) (dH stop_P 173 1957 [0xcee00e3a0e02fe902fe96e02e3ad2d2069fe2e0d92d02fe23e02d2d0e069fe024e03a02fe2290e02e3a01fe1121a1a3e06a6a20e32201ee0d1ad1a069fe03ee00e3a0e16fe1a16fe1e92e1a7e0d1ad1ad024e001fe111a228e08e1a3e0d110b00ee0a7fe14ee35a1e33e0d11d3e022ee31e3abe02111a101fe002e11e06e13e3a0e02e15e0d03e17e36a3e13e0d111a13ee06a6a1e32e0331e6a7e301ee3ad111a3e3a14ee36e94c4c18e04e3a4e4c5e1992e15e03e01fe1194c4c95e001fe01fe0e08e3a1e01fe4c0efa1e02e02fe929ae05e94e2990e21e04c1a4c3e92e1a224e03e91e600d20e3a2e0d22e1a1e2ae001fe01fe110e1a00de1be33e0200fe00fe0e1a09ee01e01fe3e017ee30c1f3512d080014cfe35500fe00fe12e02e3add4cd4cd1e042fe4c4c23feddddae0d00ee00ace0ccccd4cd03e3add68fe0baf7afe67fe1a1a6e0d1e00a0a2e010e0dba5d01002d2a515d050010dd2a502208fedd31a1a06ff50a55d01d1a39a9a9903ad0fa0e4cd1a39a10e4c0efa01a1a0e0bd1a5e04000e0b001a1a0e00e13fe0efe1201ee0d111a1e015ee39e00e0efe2e1aae0111e00e53e136fe013e00e102e10e0112e05e12e00e1aaaa10e0ae11e01e3a0e1d10e01e1a1e01e07fe6a6ad1efa0e1be011203a118e00e53e12efa1a1a0e1002e12200e10e1a4e0115e30e3a3e12e04e13e33fe1100fe9e37e0de209ee0,0xefafa0e4cbcbc1fafa0e4ceaea9623fefafa0e4c9aafe25e8a0dcf28a3e2072f21a0e20e8a24c4c1e02fe0dbf02fe02fe1e4c3e24c20e02fe21e00dcf2d221e02e2fafa21e00daf2440e2bfe11551128a8a21a21a1a0e8a0e1a2e8a8112e8a6a1a1a3e20e8a2e021e051156a6ad2e29e00e22e0a9fe15e42e0440e0a8fe1001e0b69fe3e1a3e20e02008fe11018be4000e40e1a2b2b112c0d7a7a2b2b7a11b24100fe1e01e41e0affe4011de42e00e480fe404003a3a05e22e0d44d403ee203a3a04dd41e2d2d00d1e23e0400e3f07cfe330e22e01a1a331a1e0228a8a1e18a8a3e10ebf200ee313ee0d11d1e3d15e03e3a0e02e12e3d221e00e1331001e248fe48fe1120e48fe148fe48fe8a8a21a8a8a1e32e1a2e34118a8a4436a1a1a3e20e3001e8b11a7fe12e0adfe8b1e0b8b8b4e04eba2e0acfeba010e03a01a248feabfe3e0211d1e22e0d0e0d0040d1e32e0200e24e051152e26a6ad9e05e29e301ee00e0a2e1a09ee09e303ee00e0a2e1a0cee00e0abe06a6ad0e2d10e0a13fe0efe0efe13fe13fe4e01e13fe2bfe02b2b112b2b1131a5110e1a443e13e07a7a2b2b12bbe0d0cee06e3a10fe14c15e00e01fed1d6e14e01e01fe1101fe5e09e2a01fe01fe1a226e12e03e3a01fe8e01e01fe7e01e01fe4e06e3a3e01fecc94c91e0101fe01fe0e1a0daf1a0e16e2ad001a1a6e13e2a022d10e01fe0e122a8fe9e10,0xe00b0b0e10012e01e12e3d115e0d13e00e14e01e8a445e8a3afe0e411bf14e91e40e33e3a0e02e12e3d14e42e16e01e41e301ee03e42e311af111e3a7e02e10e01e3a1e02ebb119f14e42e10e03e43e3a0e02e12ebb6a6a4e42e10e0105fe0e9d0e9d0e13afe3e421e16a1121e4117f441e13e8a3e3a0e02e12ebb6a11ae01e40e14e0d3e42447e03e3a0e02e12ebbd14e43e1411eaea140533d0dd128a8ab5fe9e8a4110e8a6a6a30e231a1a220e35c336cfe10ef120033d3d1e01185fe12e010df00b2e0d0e03e3a0e02e13e0d03e15e36a119e051152e36a6ad9e03a33d0d21023a331a00b0023e41e12e001ee46bfe0e3bfe2e01d3eba003e0b113bfe2e10b0b2e184fe12e3a112d03a0fa10af083fe03bfe5efe0e03a3a4e08e14e00eaa1001e1d110e20e1107f310e05fe3e1106f443e1a0e1d103ab4fe3e013bfe1e8b1e1b3fe1001e0b8b8b0e0b1d5eba2e0aa1123a3a001e12e3d113e07a13e00e14e013a0fad0d0121e0d26afe01a1a6a60cbf8899018800fe00fe0166afe0180d10fe10fed0e2f880a0a00a51803ad4cb2fed0e1f810fff18d1582fe0e415016d018001821582fe440e7a00d03a3a1a22bfe1a2bfe2bfe0a0e0f87bfe52bfe2bfed07e41e1a41a3a331a00bb0fe11eadb2fe020440dff20b8f508fe550d7a180112203a33fe33fe7dfe220e1603afa9642fe603ab1fe0fa2281188112d206a266f,0xd12b9fe03abbbbfafa16fe16fe1074f004e1d1e8b11e310e30e8b1e18b8b0e3001e12e36a113e0d13e00e14e0110e00e131e1001e8b0e1000e10b008b8b0e08a8a52fe5e8a87fe8a8a0e05fe3e131e11a1a220e10e07e10e20e13e011d1100e1001e13]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 1572 [0x23470126fd456010ad3456010ad23457737d01235737d01182357019bd234577cc0168257cc016818257f4dcc01245701e8245640e01e824577ad01e8245701e875d2457701e8256701e8245701e82468d5701e818256701e8235701e8182357701e86825701e8681825798d01e824601e87c24601e87c2457f4d01e82457704d01235704d011823570194d24560d91234576ad0168183576ad01e82457016823b5e57017923457b90179234508c0e017934577017923570179183560179183457017918235701f3e79234508aa01792345080179681835798d0179234701797c2347cc017924570179e82457082d1e82457a8017c2347a801e824576a01e82457016823d4d5701682a2d4570104e2345700817c23470081e8245715d01e8245748701682374837d01234748cc01682474801e82464801e823474801e8682474804d01234748017923474801796823408480081682340801db234601db6823476016823477601682376016818237f4d6012347601234afd737d6012347cc60168247601e8246601e82347601e86824704d601234760179234760179682340860081682340824d601682376016823c8741d01234641d0168234741d6012347601e82457016823c857ca01e82457064d16823450801682348a70168f8234508017c23458701e824585701792345850803968234570391682345086901681823508,0xe90391234508a8e90123585087e93812357e9381182357e9385a12347e93812344c7e938123480d508e938981234508383a123457383a02345748e93812347e938612347e938123458508b2de901234508e90123480d508383a012345080129e2f381d570165d23560165d2381d57011a2381d5700812381d5748012381d66012381d638012381d570165d2345760123481d77017bd2357017bd1823570087bd234570123ef2f5601e92f3456b901c3e23450837e0123560123df2f56011a2f2456016823fbd57015a2f23457add168234571ed16823457010b2f23457701682357016823d5d57016a2f2345798d701682377017c2367017c2347017c182367017c68237017c681823701ded23457f4d017c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1136) (nx := stop_x_6) (dH stop_P 290 2489 [0x2e33dfe113e00e12e07a10e0170e18efe113e00e10e0befe11e02e100aaaa11977c5fe7c4fe970fe2e08cfe0c2fe1eaa00aaaa5efe05efe2e0daa07a53fe0e01aaaa112a2a114e2ad0015001e12e2a1131e1d1101011d1d1aa2eba7a7a1e2aaaaa990e32e2a3dfe2e9baba0e1d2a2a1d2e177c1fe330e12e3132f10e3d119d11dd0e12e9ba11dba998bfe0e1b1e12e8a2e1baba3bffe2a2a135f11e96e1b0e05fe0e13e91e14e91e1b07ee31d2e199c0fe2e3110eba1baba5ffebaba05fe05fe5e01e1d11330e10baba0e1dbaba00dd0511513310eba06ee0ddd10e0bdfe7d000b2e3d1b1b1e00eba0ba0e07ababa1eaa02eaa11001e12e3d111e01100110eba110e06ffebaba0eaa2e7ad1e7a03311e7a2e1b000b4e12e010baba001e7a2e1b000b0b2e7a11001d2e1d0e1d0e100d0e0110eba001eba3bfe3bfe07a7a0e01e7ad12e31e02eba3e7a1e32e02e7a0e00eba0e2a4e96e1b05fe3e33afe0e2abcfe12e95e1b0e3115e3a0e02e12e3d111e01100aaaa3e10e08a8ad31e12e8a2e2a1e8a1e11a1a220e13a331a000e0b1e07a7ababa5eaa2e38afe114e03e10e01012500a8812af0128f2d0efcfe4e12e00eaa5e021188fe11eaa6e0105fe0e2ad1e2a0e8a11d13afe1e1212116efe11a13afed2a6e1443a00dd5115152125f44148fe3e1d0e1d1d1d3e12bd18fe1a120fbf0e0b3a7799bafe074f03abbbbfafacccc,0xd14e42e12e08eeb4e2ce0ea11eea441ceeb1e01ebb0e4ce0eb3e403eeeb4eaea163f7eeb1eea5e41eeb8cfe0bafeeaea03eeb162f44083fe044001beeeb1e01ebb2e42eeb1ebb7e47e0443e0d10e2d103ab4fe006eeb3efe044cefe0eea73fe5eea3e0ebc2fe0e483fe0e40444eeb4e204ee3a00d4002e43e20e0babace044d0e49a9a39e472fec1fe0e1440e16fe3e244d440e1b5c5c31e49e2ccfec0fe0e1440e8a4e92eab992e2a1e93e1a4e3442a2a229e12e41eaa3e12eea2e12e2a2e43e1a2e1441e25e8aab0e415ef2e46a1a1a3e22e8a3e3a0e02e12ebbd14e42e10e03e3a0e02e12ebb6a6a6e42e16e01e42e26a6a4e4be022e00e22e01e43e2be04422991e40e95c5c32e44e1a155f8bfe21a1a4433e8a3dfe2e2a1e95e1b1e19a0e190fe113e010e00e11e03e10e0cbfe10e01d0e130e1abab11d008b8b0e11e3d13132fe2e17772fe330e130e10e305fe1e18ffe12e38ad5eab8b8a8a11eab8b8a8a155f1e8b3eab52fe0e8ab5fe32e18b8b301ee05fe3dfe05fe05fe2e1ab1332e10e8b0014e8b5e1ce31ab2e18a8accfe2e30e16cfe112e8b1c9fe10e05febaba005e1d11330e108b8b0e11e0d10e04eeb13310e8b2e0b9fe02ee0ebdd10e011014cf9ad000b0b14ff2eaad1eaa03311eaa1d33d1d00d1eaa2e8b00d00eaa4e12e012eaa108b8b001aa2e1d0e1d0e100d8b13e02e186fe0e10eaa0e8b002eaa,0xe42e2a0e22e1deab0a0a1eab03ee21eab149f2a6e144b6fe1e2deeb0a0a1eeb05ee21eebc7fe2a6e1446dfe1e21eeb1e0a1eeb1e21eeb0e41eebde2eb147f1446dfe14401102a2a550e2a4dfe13e411ae492fe944099550e9ab9916ff44006e4fa0e4d44e91e49e291fe90e10ebb19a9a11774e41e10e414dfe116e43e32fe7742ebbcefe5e432fec5fe0e4fa0e4cc44abeaea0e41e14e2c6e46e16eab4dfe1eab0bee21eab3dfe1eab2e8a5e20deeab0e2a3e42e31eabd1e46e1bd0e3d0e35e92eab5e1b4e3ae9abab2a1e40ebc1190fe8a8a8efe2e8a2e1448a1e2a0eab1e10e42e10e2a1e40eab0e12e42e12eab0e42e10e42e11e2a4dfe4e42e91e43e17eabdabab5e97eab1e45eea1eabc4fe2e8a3eab9eaea910af448a01ee94ebcbe1992e15e93eea117e99eeaab99eaea9eaea90ebb1d3feab11d2fe2a2e461ebc1e10e416e43eabd1fe944cffe0e473fe5e461eeaab70fe0e410af0e48a4d1eab02ee23e1445c5e2de05fe3dfe2e05fe4d11d40e2a2e90aee21e13e8a05fe333dfe35e20e2a4e92e2a1e9de1b6e311eea1e12e2a3e44e22e16e02e3ad0fe110e61e40e0ae400442e02e3a166feaea2ebbeb3e40e040e2a3e9d11d407ee22e1b159f8a8ac3fe2a0e12e8a5e23e3a0e06e17e02e10e02e11e41e3a1e02ebbcffe3eea1e00e4040e011eb1e4d440e26e8aab0e493fe0e46e22e8a0e12e3a0e02e12ebb,0xe0b41ad2e1ad001a3e00e310011e00e3a7e11e01e200e29fe0029fe29fe331e01e8badfe0b05e0b6e08b3ebaacfe177f03a01a0e29feabfe29fe29fe103a0fbf29fe29fe04bf04bf117a7a10bd1331e1003a3a228e2abe46e19e094fe002e3adeaeadeaea0a0a2e01eea1e0d4fe2e402ee0d6e03eea2e0a110e04e3adeaea0e2be49e0cb4003e2ad1000e27e2a4e26e100d40e0440e24e01e43e27e01e17e0cb11cb1e31e016ee31e17e0ba11cb1e31aee01e11e40e21e00e3a7e12e00e10e03eea2e0a0eea0e0ce3a6aeaea0e2be47e022fe22fe4007e14e0cbcb11cbcb11cb01ee0ce90e12fe0ebc7e112fe12fe2e10e02eea117e02eea0e12fe1eea1e0eaea1e0ae9221a1a4e16fe9e37e0de209ee09e37e0de209ee021511eea001de01ebc05ee05e0a07e0a9e37e0de217ee007ee209ee33e3a0e02e12e316ef14e42e11e08e3a2e41e32e4ae05e42e316df31e43e01b1b044003eba16cf12e40e1000e12e03eeb5e1de01e3a1e02ebb4dfe14e42e10e03e43e3a0e02e12ebb6a6a4e42e10e0115e01e13e24e4be019a0e1d3fe14e40e10e3a3e42e0de709ee01e1aaaa2e00e42e14e7aaaa1e02e42e05e72e2a0e42e11e0aa3e7aa6e01eaa3e75e49e01eaa9e0170e1d2fe12e42e3a2e10e08e470eead1feeaea2e03efe446eaa2e40e040e00a1e40040e53e40446aeaea0e27e4dc8fe40a1040440fe40fe442a2a28e1,0xd20e0b2b0a11cbcb2b0aa03a17ef0e011affe17df8e400e29fe1e0d1e480fe17cf0e01e3a1eba17bf1a01e3a0029fe29fe1a1a1e3a1e8b17af1a3a29fe179fd1a23a3a178fdd21a1a0e2d0e0bd0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 1704 [0x822d05a1234722d012344c7380072f1234738059d1234508b90981234508709813567098134577098123577098123450809813468d5709811823571b0981345709811a3457a80981234508098123449508b809812345080980912345086a098134570980813457098081234508d6e09812345080981234a03f5084b0124564b098124574b09812345080981260d4570362f9812345082b0981234508280981234508480981234760981234709812345850869098123450889098134570981eb345704d0981234508098d9123450873809813577380981235083809811823508384b012457384b098124508380981260d450848380981234083860981234080985a12347380985a12340809812344c73809812344c08b2d0981234508098123480d50809862d123450822d098123450880e09813457380122e2f347380123a5e573801205e4573803c23457380ed12345777e380123577380138d357b2d01238d3450801238d3480d5087aa012357aa01182357aa0118234508a0daa0123450828aa0123450848aa012347aa6012347aa04ed12347aa01234513f7aa1ab23457aa38011823508aa05a12347aa012344c7aa09813457aa0981234508aa0138d34573804ed12347381ab23457f1d7e90123508f9e0123567b9e90123508012b4e356f1de901234508b9e9008234508e9073d0823450800804e23457a8e960123408,0x380123c5d5738a7d012345083801285d347e3d3801235738012f2d45721d3802345738ba012457380114e234508705a1236705a1234705a118236a805a1234705a12344972805a1234705a081234705a123458773805a12373805a118237283805a12340873801234c72838012344c0838144e23457b2d2801234508b2d01210d34508b2d6012347b2df901234508b2d88012345080118d23457b2d05a123473801234d03f7380118d23450838039234573842d12345701e2d23457280123480d5086a0123480d50801210d3480d508008123480d50860123480d7f90123480d508880123480d5083801e2d23450805a123480d77062d12357062d1182357062d11823450831d012345748062d123476062d1234738062d1182350831d3801234508062d5a12347062d12344c7722d01235722d0118235722d01182345084822d01234722d6012347059d12345722d3801182350]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1136) (nx := stop_x_6) (dH stop_P 385 2028 [0x31e1203a1102fe02fefafabbbb1d2e04e10e1a2e14e0d3e1d1e154fe01a1fafad5e0112203adfab4fe0013a010e01fafa110119af1117ef0e1197f011193f3a3e12e07e1fa00e3a100119bffa03a3a183f001d111a0e1196f2a11192f0dfe3e135fe991a1a5e12195f191f118a8ad1194f190ffa96fe02fe61131100b3fed1131100dd10e0111e0b7a117ad1d0e3d0e101ee0113114e3ad10e3a1e1a1e3a5115d1d0e9ad0e17e3a84fe2e3a115c0110084fe117a100fe03a11d50d10117a7a1100fe11d012efa0e1203a1102fe61fa3e055fe1118af1e154fe1a1a182fd5e04e14e37e3a0e12e0111e00e57e1d013e00e12e0111e00e57e1d013e00e12e0111e00e57e1d016e01e12e01e1550e0b3e01e10e0111e00e53e12e00e102e10e0111e00e53e136fe0100e103e17a10507fe110117a17a0d14e00e53e136fe0100e102e100fafa1e08fe114efe2e008fe08fe2e02e3a2efa183f1e08fe004403ee08fed05003a1fa1e08e100b0b0e11e0d0b0b5e05e10100e1d01009e1011e3a0e11e3a3e06e13a1a1a0e1445e10e413e03a183f0e03a3a44009e1011e3a0e14e3a110e06e13a1a1a1e1d7e11e01e1d1fa03a3a4005e1d01a1a0e10e0ae17e03a3a1e14e42e1a0e40e1002e1a6115ea01800ee01e807ee007ee544ea0181155e02eea01ee05eea02ee0cb3e095fe2e0510e41804eaea24bb1e044d1a2e45e0cbcb1aa,0x30e1d2a2a99d15e9fa1a1a2e91156a6e90e4cd98a8a0e10efa914fe9fa03acceaea1e90e0b5e14e91e5c0e10b11d0dfe0dfe11e5c0e1a334e11c9f001a1a0e10e0ae17e05c5c3e19d6afa111efa0e151211818103a3a003a3a01fafa103a3a01b6f1fa1b1ffa11aef57fe0e01aaf00d5fe02e100100101003a3a2e1d1d107fe07fe15d2e103a3a00e107fe07fe110e07fe110e07fe158fe7e10e1a0e107fe07fe0e11e01efa57fe00d9fe1e01baf11b5f1efa0e1de00e07fe1510007fe07fe1151608fe08fe07fe07fe36fe111e1a0d0e1fa3e0fafa1e07fe36fe007fe0d8fe1e01b9f91b4f3efa183f1e07fe5e007fe07fe3e0110e1a1efa5e0d12e1ad1e00e14e1a0efa11efa7e15121101500d101113fe1210e1a2203ad030efa12e1a0efa0e4c1afa3e0d10d3e1ad1e00e1a112e1a1aff1a1a001a1a0e00b75fe01e1a1dd001a22e044107fe1100fedfa18ef50e15107fe100fe0e2a3e9d11dd2a0dfe0dfe1ad111a60fe991a11a9f8a8a1a4f2a0e12e8a18a11a03ee6ad1d1d1a1a2a0dfe0dfe2ad11d0e1a60fe8a8ad6fe1a3f118a8a1918a110efa0e1fafa0e12fafadd5efad39a9a3800fe00fe86afa35fefa96fe30e4c1a7f56fe1a0ffa02fe02fe20efa11fa35fe18df2d1a1afafa0e1a0dd20e03adfa1a1ad10e0110b0b5115d1d0e3d0e15e0b3fece0d10e0110d5115d1d0e3d0e105ee03a00e1d18ff51151513,0xe102e17a7a02e7a006bfe0e097791e01e7a2e3a06bfe3a3a1337a02e3a110e02e1193f3a13e3a0e13a2e100d015c3e01e0b4e11e02e1a2a7a100fe052bfed17a05d17a7a114e2a1ddf0012b0e1aa2a2a7a105d100fe0540e0a07fe07fe111e15fe0e0a1e07fe6a6ad0e2d2e1a01a01a15fed11441017a5e11dcf000e1a7a7a0e12e00e13e7a7e12e01e1012d15fe07fe0a1107fe07fe55133fe1a1a111a8e118ff11e33fe0e14e45e10e1a2e3bfe0a0e0ffe0e0a08fe08fe00fe00fe00d2e0ffe0e0a1e08fe12210e0a08fe1daf1d9f200e0ffe1d8f08fe0a1d7fdbfe1e08fe0e40d2a7a7a117a7a1100fe08fe1107a1100fe0117a17a0d5110e1a445e1011d17a2b2b7a7a17a2e14e2a7a7a0d28fe28fe7a117a7a10d7a117a7a1100fe100e3a11d5f0ffe0a08fe18ef188f557a05e1011d17a7a111a1a3e7a6e10efa4e2a4efa7e1992e1991e1dfe11fa4e91d4f992efa0e1dfe26fe26fe0e4c1dfe99fa1dfe1dfe40efa02ee1dfe99dd0e91d2f3e91154e92efabbbb0e11dfe3134e1d0013e38b8b9e3111e931e14e903ee31d1f091dfefa96d91cff18df2efa110e91a1a3e2a4e9de35c1e1d5c0e1a0e5c4e1d0016e5c2e12e9fa1e102a2a552e2a1ccf992efa4c1e1fafa2e11e91e14fe119fa14fe98a8a14fe14fe099556e91e14fecccceaea00ee14fe114fe8a8a11e34e1dafe000b0b0e11e3d0b0b2e95e31e2a4e9,0x2e0111e00e57e12e00e121100e3a2e04e14e37e3a0e10e0111e00e53e119ff013e00e102e12e0111e00e57e119ef013e00e14e00e53e14efa0e16e0111e00e3a3e12e05e100e3a5e70dee05e70e7ad1d15e04e71e7a117a1e09e17a7a1ababa19e07a3e77a6e71e7a5e01e7abe01e7a9e010e7a9e1d003e0b7e19911d10e7a0e13eba4e12e70eba5e07a117ad1b1b1e70e1a2e07a7ababa4e00e1a0e07a112e1ababade03e13e0ba111a10e7a4e01e15e06e1197f012e01e3a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := dS 1715 [0x57a8ba880124508ba88012449508ba0124b3d57a888012b4d450888012b4d449508012b4d4b3d57ba012456d1e012345772b01235772b012345082b011823572b0123449508282b023457282b012345082b00823457482b0123472b60123472b01234585082b01234d5e5082b01234b3d5082bba0124572b012b4d45786e88012345088801234d5e50870161d23570161d18235700861d23457480161d234760161d23470161d2345850857e88012345088801234313f5080161d234b3d508ba0161d24572b0161d2345083801ac234508380123fbd578be01234575dd0123457385dd0123450873808b12350873801d1d235080d62f1234570ce0123457380123d5d57bbe01234570de0123457f0e3812345738012923450838bdd1234573801a9234508b83801182350838017a23473800a12345083800911823508728380123508283801182350838019b23473801192457380123d4d5738012a2d4573825d12345707d3801235738079d1234508738008123508380081182350812d38123457487380123748283801234083841d01234773860123738601182372838601234083860081234083824d6012373860123c87387b6012340838601bb23408601db23473801db234738601db23408380123c8573801db23450838012348a73801f8234508fa380234573869011823508380fc12347380cb12347f938123458508,0x9d01234578809d0123450888012ebd34508c8d880134495088801a934578801a934495088801a9234508788012349508a8880123495089c880123450834d012345734d012344950834d88012345089dd0123449508b9b88801245082cd8801234508880123448d508069d123457b8069d12345084cd880123450888012345ad508b888009124508728880135772888013450891d8801234508880123470d5088801192457288801192450888d91234572888d91234508880081183578c88012345088801234c3d5082888008134508881ab23457a88860123408886012344908fa8801234508880391234508a888012358508fde0134560125fd456073e1234570a9d1234572801234b3d5080081234b3d508601234b3d7fcd8801234508880a9d1234508a8880123b3d5087ba012567ba012457ba0118256a8ba012457ba0124495728ba012457ba0081245748ba01246ba601246ba012458]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1136) (nx := stop_x_6) (dH stop_P 489 1706 [0xfa011e8f51c8f550a0a10a51e7f51c7f5100f3e05e108ee06e0ffe2efa13e00e12e0111e00e57e11c4f013e00e16e00e53e12efa13e01e11efa0e1a6e06e16a119e0332e00e29fe0e00e0b2e2a3e01eba103a3a12ddfe550a1101011e01e1a0e41e1044dcfe51c2f513fe55079a9a903a1f6f04c110e00e1a4e04e12e26a114e00e5b0e1a0e1d79a1c1f4c4c0efaeaea79a94c4c0efa0557fe0e03a1fa00554efe003a1f5ffa2e00e2052a2a51e24e00eca1e3f0e0221d1120e11e4f710e03fe3e1d7fe663e1a0e12e0111e00e57e11c0f013e00e14e0111e00e57e11bff013e00e1000e1a5e3a44000e21e00e53e12e00e103e12003a3a224405d9fe3e04405d8fe5e01a1a443e00e1a004e11aaf013e00e102e11e0befe10e0130ba0d17a0b0e17a7a7e1199f001000e11e0110e01e1d5fe013e00e1cbfe017a7a001e17a7a00e7a005efe0e0d7a0e097791e01e7a0e05efeaaaa1edf08b133d00175fe3e014ff00ba01e7a00111e33e0babaaaaa1ebf1e7a001101e12e05e12e00e176fe010eba01eef0310eba0b00aa02eaa2e3d1d6e01eaa0e0aa01eaad12e32e011d8b8b0e01dd10b0e18b8e1198f0012e00e13101d10b0aa12e0110e0111e00e4a7e12e01e12210b0b03a3a7e0112e0aaaa7e12e01e101210550a115144129fe5e174fe10e21e1203a0ecc3a9bbbb0efa0e0ae17e0d01e12e0ae17e0d01e105528fe7a,0x413fe13fe0513fe1125113311afe4111a15443e13e0ba11d13bde0201f21faf200550d3d01a1fef1a1f8f44505100fe514ee010fe110fe15e00cfe0cfe88186e14e01e0cfe1186e17e2cfe186e12e03e3a0cfe6e01e0cfe6e02e0cfebe03e0cfecc9cc91e010e0cfe2e14e2ad001a1a6e13e2a011d10e0cfe110cfe0cfe7e14e01a1e0990e02e3a81181a1a3e06a6a60fe0e3d10e01a1a4e0811801a6e04e1a2e02cfe2cfe112cfece085fe16ee33e0d11d1e020ee31e3abe0d111a10cfe2e11e04e10cfe1201d00dd1102be0d111a10cfe6e04e1800fe1000feea00dd22014e0ae8200fe00fed00fe80bee01e0cfe1e015ee31efa7e05112e1a8e01fcf7e01efa36fe01aef7e00efe0efe51510efe0efe1107fe07fe51510e0efefafa0efe1e00efe0efe3e05efa1e0efe3e013fe1e01e92e03adfa1a1a1e0d1a003a1a31e01a1e00e0b1e1ade00b0b51151e38e00b04ee051151e3be03a0d1a51155151a1ad1a5115511e07e381181e07e31efa9e0800fe00fe81e37e0100fe40dbfe0efe110efe0efe1100fe1e01ebbde03e4eaea3e41e05ebbeb7e42e00e45e01e91e47e051151e33e001ee30051151e307ee03ababa115152d41120efe0efe4006dfe0efe122115152d3e081183e0de30e017a7a7550a6a61189912e0111e00e57e12e00e12e0111e00e57e12e00e103e3a2e040e06e15fe2e36a6ad9e05c5c103a3a441,0x44d212f1445505eea6e4110204fea0e1212200e21afed1afe222f45fe45fedffe14411e2a203f0e2200f10e26dfe1e4222f01e29afe1afe1afe0e4209f21220d221f110188d77fe11201205114d0efe77fe0efed210f05501e0efe122107fe0110e13fe00144d0202f1fff0110efe123121cf1881205d001d041144112d3efa218ffafa1e351151d6efabe31335c218f01eaea1ea00dd1101212331d00665e01fcf3e03a215f62e0214f0036fe057fe7e51551205d31afe0d0107fe0411441129e8a4110e8a6a6a8a0e28a1a1a220e8ad60fe21fdf28a0dfe38a213f1a1d7fe20e3a2e0111e01e4d203adfa0221e1afe00661afe1afe661afe1afe1e01afe1afe0e0441e01e61afe1afe0440e0eb40e01afe1afe1180e41401afe08fe110181a21a2201a9e41e040444a112c01d00dd11011b20ef205f21fbf200550d320bf01a18fe1a1f9f4450d5100fe50e0de351151e317ee09e301ee00e0a2e1a0bee01e2a3e00e0a2e1ade00a13fe0e12e0b1e0a6a1a1a220e1a3cfe001e0b20df4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 := dS 1650 [0xc1d123450889015bd2345080b82f123457dbe012345748b7d012347b7d6012347dad0123457b7d0cb12347b7d0123488d789dad012345088901d3e234508a0d8dd012345088dd012344950822e01245604d0cb1234704d0123488d7890194d245789d912345747e012356aa0cb12347aa0123488d7891ab23457a8d0123457f901a93457f99c01234508012c4e3457a8f960123408f96012344908f912348a587f939123458508a8f91235857f90391234508a8f9012358508f961234587480123c5d660123c5d6601234c5d7480e7d1234760e7d123470e7d123458508017ed24564801f7d2347601f7d234701f7d23458508a801285d347a8012f2d4570126d2f34570129eb345701285d34497012bd2f3457012f2d4495721d0234003f5721d0d923457a821d02345727e03c2345703c234013f57aa03c2345703cab23457a803c2345703c234495748e3d0123648012f2d464821d023464821d0123474803c23464803c12347012ed2f346e3d601236e3d60123476012f2d4621d60234621d6012347603c2346603c123476de01234612eb348a5871f8eb3458573912eb3458508a812eb3585701285d34587012f2d4585701f8eb345703912eb3450821d0234585721d012345850803c234585703c123458508612eb3458791d78801235088c7880123508a87880123508880124ad3450888012923450888042d1234508,0x40d011835640d01183457a840d0123450840d012344950840d00813457732d012357732d0123450832d011823574832d01234732d601234732d012345850832d01234203f50802ed12345732d02ed1234508cbe012345732d01234d6d508b90171d245770171d23570171d1823570171d1a2457013a2f23457480171d234760171d23470171d234585080171d234d6d508690171d24578901ac345789012934578901292345083de01234578901a9234508e1e01234578900a134572dd012345728890118357890119245728890119245082889d912345082889008134508fa89012345088903912345084889691234770cb123670cb123470cb118236a80cb123470cb1234497280cb123470cb08123470cb1234587a1d2801234508a1d0081234508a1d60123470c1d123457a1d0cb123478901f83457890]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1136) (nx := stop_x_6) (dH stop_P 550 2019 [0xd8b9e051152e3d1b1b3e7be07aba7e0505021122fe18812d501e59e16e52e11e52e18e2ae1fe443e52e10e51e44e87e45e59e10a3e1d1ae49dfe441e19cfe3e17e2a9e43e11e50e15e85e46e57e17e2a9e43e10e5448e85e13e43e3a0e02e15efa1e10011e00e2553e12e50e14e82e13e53e10e54e19dfe443e52e11e53e19e43e12e0111e00e57e154fe01a1a0e13e3a0e02e12ebbd115e01e40e10e01e53e10e54e1d447e53e11e53e19e43e15e9ade0be508ee001ee51e9a5e514ee001ee53e06e52e8b0cee03e51e9a3e53e00e52e8b05ee001ee51e9a18ee03e51e9a5e51e9a09ee00fee51e9a0fee05e70cee08e7551517e00e13e51156e04e72e5baba15e0be751151e718ee01e113ee01e5112e1bbe051151e7be00e5112e1bbe0be751151e71aee051155e751151e709ee0be71e6b1e71dee014e04aae12e010e51158e10e0518828fe10e52b115183e14a4e10e5111e53e1d3e43e155be0411232f11e56e01e54e07e8234f10e04111a10e54e13e81e00a3e1d10e0188d10e522ef022df5e11e52bd0a2b18fe1a22ff1a13d001a11e52e04e15e53e12e0d11251015baba11d15502b11cbcb111e54e07e8d10e04111a155e11e4500d4111a154111a15441e04a8e12e011e52e01805d69afe0d01d0181afe5159bfe0e41401886b6b9bfe0014001eaea00fe00fe0d055d33d50a20af8110a0a0533dfcfe1ea1e0f,0x6b4e01e14e030fe0551180105251f2213cfe11544045fe45fe1a21a2210016b4e04e2a01250fbaba12e50ad1e1d2e0b1e0a6a1a1a220e1a3cfe001e0bd114410e016b2e06e10124efbaba12e51e01d1051f2e0ae11e01e13d0b11a1a0efdfe11bafdfe0220e109e0ffe2e1ade01efa5e05112e1abe011e34e1330b8b8b11e9a2e72e95e31e2a2e924dfbaba12e9a0b0b1e4c1a1a0e4c0b0bd4c1a111e0b51150e6a4e4c0e1a00e4c2e91e35e12e924cfbaba12e9a3e012e5c334e1330b124bf0e10d0b1a4c11a1a0e12febad0220e11a24af2108fe1201ee0d111a07ee005ee6a0e06e1249f11330e100eba246f00e15e0247f02e1248f119a9a0e10100e15e8ad0e8ad8a3e18a1e11a1a220e10e3a005e1000e10e01e15e09e205ee05e0a0ae0a0e0ae10100d00e15e0d06e100b0b0e14e45e13e00e40e11e45245f55240f523ef13e500402e43e86a6a7e41100e455244f55110e50a0a1e81e41afe505117a1114f1e50e45e84e43e5243f55144023df4a101d00dd1104a156e028fe53b04a3e528fe28fe5d3d02b28fe28fe550e28fe0e51e3a3e5d4493d552b0a1ae2fe1a022fe04523df13b028fe28fed3e0d552e03b04a4a4e001ee51e318ee0be751151e318ee06e17e5115511501ee01e9a3e51e307ee01e70e51151e305ee05041a4111a1501e2a7e607ee22e1b23cf3323af30e12e8a5e23e52e3d8b8b3e9a3e57e,0xfe11551510e26fefafa26fe990026fe26fe3e05efa1e26fe5e01e30b0b51151e37e08b8b8e05e351151e3be03a021a21eaea51a1a1efa1a1a1e051156a6ad1efa0e1a9e01a21a1a001efa5e051152efa1a3e021a21188144333e4260f25ff1e30eea5e1aea3e01ebb4dfe12e41ebc9e0de41e01eeaabab2e45eea2e00eea3e00e40ebb2e73e1ade01e46e2ae0d31e051151e3ab8b8b1e01e8b0e025ef01ee0d31e051151e33dfe1b1b1e01e1b03ee03a01a221181abab21ad1a21a2110e1a121aae01e1a30031e1a0e31e2613e8161e189e10e0a01a0e1da2fe130fe1d30fe2e1d2e10a4e10e0a01a1e130fe05518801257f50a440a0a144110010e53e16a110e24e41e10449efe45fe45fe0221108fe108fe1e10010e57e107fe10222e146e12200e20e1fafa110010e53e12efa10e4c0e11e30fe006630fe30fe0030fe30fe1e06630fe1e04efe2e03a3a25af1e630fe30fe1e0259f04efe1e05e8a255f8a8a0e03fe3e161e11a1a220e1dba03fe0e8a0dfe38a118a8a1d0e03a1fa022ba0b1e06001bacb1e100113253f2b11a1a1441e011e3001130e12e38b8b4e9a9e70dee05e76b6b551517e04e71e6b1151e09e10e5baba19e06b3e76b6e71e6b9e0d6bce01e6b9e010e6b0e2a8e1d00151e2a7e19911d10e6b0e13eba4e12e70eba7e05115d1b1b3e7ba3e0dbaba2e01e7ba0e051151e7baba01ee03e13e0ba11d10e,0x2e02e3ad2e61e01e68dd8ae0dce00ace03e80e3a5e8266f263f81a1a5e00e80a0a0e00e80e0d15d040010dd011d1e90080e1a4e00e1a001a1a0e0115e01efa7e026fe26fe515126fe26]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 := dS 1685 [0x728601234580860081234580860123c85877b6012345808601bb2345808064d1235857769012a5d57690174d24576901292345086901a92345087b86901257b869011825769017a24628b86902457b8690082457487690123748b86901247482869012340848690081234087696012376960118237b8696012472869601234086960081234086901f823450870fc123670fc123470fc118236a80fc123470fc1234497280fc123470fc08123470fc12345877690fc1237690fc11823728690fc1234087690123bfd7286901234bfd083cd28012345083cd60123470184e2345704bd12345701e9d234571b0124e5d570c82f123457b80124e5d572801234e5d5080081234e5d508a829d0123450829d0123449508b829d012457bce01234577ec0123577ec01234508ec01182357ec01182345081bec012457b8ec01245728ec023457ec0082345736d01234577018bd2357018bd18235701d92f234570088bd234579901ac245799054d1245799049d12457f1d799012577b99901257990129234508dfe01234579901a9234508dde01234577990091257990091182579901245ad5723d990124579901d2d2457b9289901245082899009245702bd12345799008092457018a2f2345748990091247b9996012479960091247011c2f34560d82f1234570174e2345703bd1234572801234d6d5080081234d6d508601234d6d7,0x151d234570151d23458508280151d2345082801234c03f50857d012345850828012370d5850801192458572801192458508280126c45850853d123458572853d123458508d91234585728d91234585086a01f834576a01f83458508a86a0123585086a280134585080120fd34570120fd3458508012a2d458570121ad34570121ad34585080391210d34508a801210d35850800812348a700812348a5808b8d008134585080081f834570081f834585080081f8234508700812358508fa00823457fa0082345850800839234570083923458508a800812358508b8008234585080080923458508008110d345850806d012345706d0123458508044d123457044d1234585088c00812358508280081345850812d123458571ab23458576012b5d347601f82347601f82345808760123587fa6012347fa6012345808603912347603912345808a86012358]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1136) (nx := stop_x_6) (dH stop_P 619 2353 [0x1e1e4fe1a1a2e3220e0bfe1e33c1a1a02fe02fe0e4c2e02fe0e002fe02fe1e4c1e26a0e20e1a11990b0b1e4c1e1a223e16fe0e02e1a001a1a0e00e16fe0e30e4cdd1e4cd331a1a6e32e5c51150bfe0bfe1e31e1a0efa1e31e10fe7e12fe1e44e10feae41ecc5e12fe3eea1e4cccc443ecc443e31e4be23e3445e91e43e16fe278f5e82e1a4b4b90e13e93e8d991eea4e81a1a4b4b271f114b0e1a441e1ad1a1a225e81a1a2e10e388eaeaec2e10e2a1e40e62e1278f0e84e12e810e2a1e411d2e84e11e86e10e2a3a99880a265f440d04e42e19e2a6a6a5e43e12661264f5262f4400e126fe221be2a00262f5e22e63e13e8a440e14dfe11e8a2e149fe49fe111e649fe49fe668a8a49fe49fe0e91e8a1e649fe49fe9440e9ab90e8a0e1d149fe1e20e12e2a441e266223e8a1e2111e1a1e8ad998a8a1e18a8a222e12e8a3c111e2995c5c274f5180e8a4e92e20dfe0dfe2e2273f92d4efad1e21e051151d2e204ee0662e28a8a3e90e63e1a0e8a445e00e42e1a6a6a1e42e1a00ee01e8a118a8a30e10e8a1e11e8a8b8b0e1ab16e31e90e4b3e925ff2e30e9d1e12e2a0e1c1e9119931e17e8ababa0e13dfe100ee301ee00e0a2e1a0bee01e2a3e30e0a2e1ade0880a0abe06a6ad2e80e0a821a21a0e05e80ad1126df2e0b0e0a01fe01fe1a1a2e18fed001e0b26bfeaea102d03ad112811321a4110e1a5e13e0ba11d11cbe0,0xb0e71e1002e2a1e3902fe02fe9a133d1331991e16fe1319a11992087f105cccc111e85e70dee05e79b9bdbdb1db15e04e71e9b119b1e09e19b9b1ababa19e09b3e79b6e71e9b5e01e9bbe01e9b9e010e9b9e1d001a1a1e2a7e19911d10e9b0e13eba4e12e70eba5e09b11ba6a1b1b1e70e1a3e0dbaba4e00e1a0e09b112e1ababade03e13e0ba111a10e9b4e01e16e00e93e76e010fe110fe13a3a1e1772e1009b9b1190e79b9b1ecc9b9b5e01e9bcc9cc92e9a902fe02fe5133d13312e93e10fe005e910fe110fe1e19a9a2e19002fe02fe2a3131331999b1305294f221d12e97e34e9292fbaba12e4b990a0a8e90e0a1e86a6e981a1a2991ad986a12e80b0b0ad1a18fe111e1ad2e0b0e0a01fe01fe3e1ad001e0bd18fe1a11eaea103e30a2e84e31e5c1e91e846fe46fe4e328ff328ef821a21a5e34e812e81a1a3e16e2cfed11330a14fe1a31e2a1a1a4e14fe0e1a2e3d001abe30e1d14afe1a1a28df28bf4e33e2a881e30dd39bd11213d4111a1316a339910d911311e62e31e93e33e93e3d6e90efa5e35110e1a6efa3e310fe10fe0e4ce5fe1e4c6e10fe0010fe10fe5e4c12e10fed4c4c9ffe51519ffe51101fe01fe1a331510e0bfecccc50fed4c4c9ffe927ef1e4c2eccd2ecc003ecc27df4ccc2e4c5ccd14fe14fe2eccd30b1a33d50a0a01fe01fe27cf553d33e0bfe1e14c0e1a7e0bfed22e0bfed1a1add21a33,0xfe6a1a1a220e1a3cfe1e0b2a7f0e41e13fe0bd4051331d3e4d550bbaba1ad203a1e06e413fe053e41143e14e4555e41e12e42e18e93112c2c1de3e9fe10e0114e0d1d0e3d0e12b1f3b02abfbadba2a7f6e03b3bae00e10e013103b3b1e11e0d102b8f112b6f3e57e04a4ad112e2adcb2b0f13e1b2aaf12eba1ecb0e03e1bd000eba0e2b2eba0e1cb2b2b0d2b1e12aef2a9f1e2bd1d0e3d1d002a7f1e1cbcb0e2be8fe2a4f2a3fcbcb1e2b0e1ba04a132b1dd1ba1e123df12e4a01e1d14a112e2abad5d11ba4a113310d0dddd11d14a0153e13e0ba11d1d0e12e01e4a2e0bad0e7aaaaa14a7a7aaaaa14a31badaaaa0a2e00a0a1e4a3e00a4e02e9d6e10a0a1e9288f12e62e100ee01e1a291f0031e1a281f1a1a1e20e2a3a99229bf51131311299229af528af534416612e9e5fe2e100e2a1e73e1000e92e14afe4afe1166088f94afe4afe1e94afe4afe27ef0e96602e91e64afe4afe0ecc1e90099be02111a0bee06a6a1e32e05e31e6a1e366e6fe1e928df1e605e901e20e00e21a1a0e924e62229ef1e928bf62e1a2200e92e701e1a001a1a0011e9a1e013e010fe110fe1e19a9a4e1002e71088fe6fe29ef0e1331133130e12e9a3e11e30e5a1e3d13d0e02fe138b8b133170dd10e16fe10e16fe13170e91e78e010fe110fe10e9a0e2a774e2a009b9b1192ecc9b9b1e0d9b6e01e9bcc9cc92e9a1e90e30e2a9930e12e5,0xd3e24fe00d1e22fe12213cfe001add2e0f2bff0100a24fe2adf4422fe22fe24fed50200e22fe5002bfed24fe2edf2ebf2bff15002bfe2adc22fe100fedba0522fe22fe11322fe22fe222aca225100fe2e9f12efbd2a2a2e0dfe11d144fe1e121211d11a144fe5e14403febabad2afbd11244fe132e8f19ababad34bd00fe00fe2800fe13eafe3a6e022d22fe000e42e0203a2222fedd30e13a1e1d140fe120e140fe0e1223e100e122ddc2240fe11d2e0d82e2f5220e01e50a0a552def1e8d01afe0e050e01e1d22dff1100fe0ddada50d22c8f6e0be8d521a11a9e052e01e54e07e8d10e02111a10e52e101ee06a6ad8e82dcf52120a0e02c9f7e052e0130a2bfe2bfe1a921e2f1d22ca5e7ba4e01eda1e7baba7e0502d7f2d5f2d1f2c4f1161fe14a015042d0f1e11afe0e3a1afedd002cdf1afe2ccf2caf2dd20a0a2c1f1afe1afe1120e0a20045fe2abf0051afe00144145fed002d4f2cff2e12d6f1afe1afe1a0e81a20a520a0a1a1e450d42d3f411a0fe4455dada440a1e41e2089f2aaf1101e24e400089fd4d1e11adfbfe00d2e1a001a1e12bfe1a1a0a0a0e0b2a9f01e1a10bddd2d2e1d3e42c0fdada9a9966d41a0d29a7799d21a2c7f1a0500d21ad2e4dd2a8f0550e4000e41226e40e13fe0dd13fe13fe044d13fe1a2e0b1e13]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 := dS 1679 [0xd1235728064d12345089ad01234579ad064d12345080772f1234576064d12347701b9d23570d72f123457601b9d2347064d1b9d23450800e012348a5808012348a5806e086cd0123457f7e0123457012b5d348a70c72f12345850801b3e23458508fb012456fb01f82457fb01f823450801f82a3d457016b2ff823450857d01f823450802d012345702d01f823450801f8295d34508044d1f823450801f82348a701f82b5d34508fb01245857fb01f8245850801f82a3d45850802d012345850801295d3458508701238a67012b5d357701f8356701f8235708b12358571b01f834570125c2f3457096d1234585080174d23458508011af834577fa012357086d123457fa012348a7fa012b5d34508fa01f8234508086d123458508703912357ea012456ea0391245703912c4d4579a01234579a0391234508039126e2f3450803912348a7b8d03912345080391f8234508fa0391234508ea01245857ea0391245850803912c4d4585089a0123458508a801f82357a8fa023560129235857b801f8234508b803923457017a234587016bd2345700a1234585080091f8234508009392345723d012345850828012348a728012348a580828012b5d345082801f823450872801235850828fa02345850828039234572803923458508280391234508a82801235850828b80234585082800923458508019b23458728019b2345808,0xf6d7b60123408601234c5e76003e1234797d601234797d7b601234087601bb2377601bb23408601bb1823720e601234720e601bb234086012340cd7601d0d246601d0dbb247a9e601234760155d234760155dbb23408a8601bb2340860081bb234087b01bb23470b1d1235660119245700b12345701c0d2345701592356015923c857b0d0123c85706b123c857280123c857008123c8572816d01345720d01235677b012357003e12345797d0123457701bb235701d0d24560155d23457ca00a123450881e0123457ca23d01234508ca28b80234508ca28009234508ca01192457ca28011924508ca280126c4508cad9123457ca28d91234508aad012345728aad01234508cab8008234508ca00809234508ca28008134508ca1ab234570e72f12345770124fd357280124fd34508701e1d356b801e1d2345080091e1d2345082801e1d34577064]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1136) (nx := stop_x_6) (dH stop_P 761 2368 [0xa091f091f2bfe1a1a963cfe1a1a2b0a0a2bdd1e1300f2d1f04e2b329f1327f0e3325f1323f0061fe112b2b11cbcb2b2b2d0f96322f02b0a1ad1a022fe00a2b1a18fe0a2cff1ad05328f8321f02001a2b0a2326f21e0a1d0e2ad3e2a911d101fe326f111a101fe2fff2cef5e1242f6e10bd0e1d101fe30bd0e00fe2381ddddd241f024fe24fe0445000e1dd112e2f2cdf223b2b1f1551552e3b31df1e0a000e0a55005ecb1e21ecb2b0f2a2e14420efde25e0a319f6e0a25e0ad11d1eca0a0a004dd11d0a40a0a2e1f2c0f0eca2aff55159cfe510d0d0119922ccf21a10550a311f030ef1d1e1090f18fe111e18fed1a7e130ff1a1a3e16a1332e15e0d15e02111a17b31000e14e0d1e00e1d18fe1150e2a02e2a6a6a4e10030ef18fe12fdf2cbf00fe00fe18fe18fe5e19a77dd2d411d150e4119922caf21a11212110e2a08ff118fe1e1ad1a1e130cf110e0a4e19a776a2d91121018e70eba5e0d0eba1eca2f1f1b1b3e7ba3e05ba300f2f4f11ba0d4a113311e94b13100fe00fe1307f0d2d440550a2f0f81afe1a0a0a202e7f500d4306f5052f8f114180155dada08efba2bfe3e1d0e4bfed9dd0e94bfe2aef002f9f0e4bfeebfe12eef2ecf0e1add114bfed2d2e11ad22fbf0b1a18fe1e1f22a4a22100fe2eaf1059a9920d22f6f209a779292f5f24e33e0d2a5e022a2ad2a1eca4e0dbabad2f3f2a2a2ca2a2a3502e6f,0xa0e0118e034ff134ef0e334df10e0a3b02d7fba34cfba61fe8e01e3b1100fe00fe993e82e06fed1e2a0e6c110cfe10cfe33ef111a10cfe5e184e106fed6c0e1810cfe18135bfedcc0e00fe46fe46fe810e80bd33df1a011001dbaba1101ebeb232bf03ee705ee08e77e0a3e2a4e81100fe00fe1e1ae85e3bd18d810e3b2a2a881dddd1e3be9fe01e10e50e3b1010be0a341f8e0a1e01e81e0d1d1e80e1307f002d6f4d4a0fe0e01e50e08e52e0550a04e0ad0a5441e50a2e50eda552b9f1e5001e50011e81883e11e80a0a1e100fe00fe340f0e01e58e06a119e818812111a9e0500d21a4111a15501a22111a144fe44fe21a2e2a815e80e0a1181884e154e144cb2b8f110ecb1ebc4e40e2b1e43e0a4e41e20e4550502e47e2d2b7f1440ba0a0acbbaba0a0a3e1b2d5fcbcb1baba2ecb0e03e1b33bf000eba00ecb1100fe00fe111e18fe10a4d20a2d4fd445033af01a002dd4d4001a054411306f2d3f1e2b339f1337f0e6336f1335f00a0fe112b2b6f11440e2b4e0a0e2a3e9d1e01fe1e0b1e01fe305f2fef992d2f1a1d0b0b2b5f2a2e19920ff1180f11a05ee6ad0e01fe304f2e0b1e01fe331f991e0b2b4f0e1180f12e1a0e18fed093f00fe00fe1a1a303f1e0b1b1b3326a1a1a330f661e0b2b3f1a89feeaea820b0b9cd0e9c315f30df1a1ad2b2f23ff20bf00d0e5d01e9c1221e1a00101449c1add1a1ad4bfe4bfe1,0x63361f68a8a0e12e8a2e2a1e8a1e11a1a220e12a0dfe38a1360f441367f134b13ecfe35ff443366f200110e51e10e01e403a1d035ef227e05edc12219e01a003add001a2001abe4000e1441e042e02e4221de0ce98100fe00fe2e19e8993a13133100ee02a2a88107ee007ee0a1330e9a1362f335d0d0011339a9a8a8a361fd0200133e0dd0e01a8e01ea2fed0e3d1a5e0d3e02a2a661ce02e0a001a1a03a1a32e01a1a3e05e15fe6a6ad0e2d0e1a5e00e1a30e00e0b1e05e0ffe2e1a01a9e00e404e7a1e30bee01ebcde03e4002eeb225eeb3e2ae02eaa1e31e01104ee07aba32ef7a7aaaaa14a11eaa14a31ba32df88d1e8d6e2c4e9221a1e800fe26fe10b0bae2cd000e1a01eaeaae2a8e931100fe00fe6e15041a4111a1544505021122fe18811232cf106e06fe344f9e06fe309f881a1e06fe2bef1e06fe2e6c16c11a05ee6a06fe06fe34af1343f2e06fe1e6c1e0cfe1131ff0cfe2e4f2dbf357f1a353f1a06fe2bdf6c6c18810e82e0cfed110e80e10e81880a000fe00fe5bfe5bfe88349f3e80e5bfe1e46fe1e86a80cfe00fe00fe31ef1e82daf2355f2352f5bfe2bcfcccce3fe7e819980cfe00fe1e8348f4d2354f440550d833af1a05342f0efe308f0b0b2bbf1e0b2e0efe3e1a0a000e1a0144347f0efe1ad2d9fd1a0efe0efe0a0120a0346f00a4d21a2d8f2351f4345f13fe1ad1ad05d8321f213fe051e00a0,0xfe0effe0e01eaa515100aaaa11dbdb15baba1aa77aa2e738df738bf2e0388f0387f1eaa00aaaa5e0daa0eefe0eefe2e01aaaa112a2a114e2ad0010e09fe1e12e2aaa2c2c151131e1d1101011d1d1aa1eba1e11e2aaaaa7d11dab0e12e9ba11abba77385f0e5a1e12e8a2e1baba301ee5a0eabddba11abba77386f2e31baba0e35ebaabab7e05115d1b1b3e7ba3e0dbaba00deb051151e70eba08ee0d7dba0e04a2c2c1cb7d00dd5a1e1bce0de51e00dee805ee00e2a4e76e1b03fe3e8a1efb372f12e75e1b0e8a0edc8e71eba2e02e3a0e00edc2e1b05ee05e3a0e02e42e76a6a44e3a44de000ee72e3ad2e70a0aae7371f0dddd02ee03b3e00e3a8e70a0a5e74e3ad1d1e70e137af0a0a378f0370fbadba36cf9e01e3b0ababacb0ad13e1b36ffcbba11eba09fe09fe2e1bd000eba00ecb0a09fe09fe2b0adba0e0a11edfe36ef0e2b0ebad1d1e09fe1d0036cf112b06ff2b2b11cbcb2b2b3a2e00ebad0e70eba4e02e3ad11bad1b1b3e7ba3e03a2e0dd0e0dd77ba3e02e3ad11d1e7baba7e01e77e0baba02eba1e70e0baba1e005ee705ee01e0a4e77e0a3e73a5e00e3a2e78e00e7a51511e03eba6e15fe6a1b1b1e70e1ade00e0b5e04e0ffe2e1ababa3e00e3a6e736bf14e49e03e46eabd1eab0bee2abab0e5a1eab2e8a5e2008eeb3e2002ce0d0e4365f6364f4400e1d0e1ae2a364f0015e38a8a1363f62990e092362f,0xbaba09fed52e19911d17a3eba1e14e2ad7a7a00baba5115d1b1b3e7ba04ee059feba3e0ba6e00e0ffe1151e7baba4e0dba0e0d02e738ef138cf9e0ef]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 := dS 1550 [0x2860123470d086011924660119234728601192472860126c479cd601234760d9123472860d91234082882e01234700b12346600b123472800b12347a86a601234086a60123449086a2860134760123d4d6601234d4d76012a2d4660081234707d60123607d6012347a8601210d3408b96008123408760081237760081234086008118237a86008123408600812344908b860082347b8600812340860080923476008091234086008110d3478c60123478c6008123408601234c3d760081234c3d0814d601234714d60081234086073d123476073d081234082860123472860081347286008123408aa6008123408601ab234760081ab2340897d6008123408601c0d234760081c0d234082824d60123724d600812379fe60123620d60123c87601592366015923c87b0d60123c87f6d60123c8760123c80cd7606b123c872860123c876008123c8760159234760159234c808760123c87b0d6012347b0d601234c808606b12347606b1234c808a860123c8760123c849728601234c80860081234c808a816d6012340816d60123449082816d60134720d60123620d601234730e60123630e601234760120d2f46a86012da34086012da34490867d60234667d60123476045d23466045d1234728601da347012da3c86012da34c8777b60123777b601234087b60118237a87b601234087b60081234087b012da347f6d6012347,0x91e60123476083e123477601236012783560127836b91b60124760123d5d6601234d5d76096d1234760174d2347f1d6012347a8760123760124ad347601292347a86012923408a8601294e34086042d1234760fdd123476012ebd347c8d6012344908601a92347601a92344908760123497a8601234979c60123477dd6012347b9b86012477b8601237b860118237b86011a2472cd601234760123448d7600a12347603b12347066d12346b8066d1234776009123760091182371b600912474cd60123476012345ad7b86009124723d6012347601d2d2347b92860123408728601237728601234082860118237a8286012340828b8602347286009234791d601234760123470d7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 1136) (nx := stop_x_6) (dH stop_P 922 2727 [0xd1e7baba5e0da6e0dd1e02e73d6f1de7d1d1e70e13b3cdf3c9f3b03c4fbadba3c0f7e03b3bae03e3b00e13e01333b3b3a4f04a5e7d103d3f113d1f1e02e5ce74a4adbaba15e0d0e2adcbcb3e1b3c3f12eba1ecb0e03e1bd000eba0e2b2eba1e1cb1e09fe4ad1e2bba113c7f3c2fbaba2e09fed1d2e09fed003c0f112be7fe11cbcb2b2b0e09fe3a3f1e09fe1e2b1e1baba0e09fe132b1d1ba0e11e2a3a2f4a4a07e1d0014a1e11e2ad0e2a1e102e19911d1d4a4a0e1ba1e1d6e2a3a1f4a4abadca3a0fd11ba4a114a133d0dddd11d4a11dada0d14ad0d001011d14a779e0baba00ba1e72e02eba1e05e70eee04e7d0d1d12e0d04e76b6b116b8e05e71dbaba0e11e55e70cee08e7551517e06edb1157e08edbbaba15e0be70edb1151e718ee014a2c13b0f3adf3a2fd001d039bf0011d14a1b1ba3acfd03a1f1e713ee01e5bad2e1b8e0d1e05dba51e75e00eba3e00e5112e1bae059fe0eba6e73edbdd51e73abf1bee05dd51e73abf0ba1e051151e7baba0aee05e7d0ba1e03a5f3a0f00baba1e0baba2e7ba2e01eba6e74a4aae0d8e7dddd7e7d0cee05e74a4a007e5d6e739bfd5dd0e5dae03e7effe002e78e0effe7a7a00d0d51517a7a1150d5baba17a770e7a003e7d7a0e0eefe006e71e7a4e0eefe0eba399f2b2b7a7a0394fba5e05a8e7ba00ba4e039bf397f59fe0ba0e0ba3e017a7a111e2ad14e2ad0012b1e10e2a,0xacadada77da77da7778fe0e0dada2e778fe1eda1e0dada7e0dda6e04a1410f055dada514a94e799baba92e79a0e91e70e01e9791b1b177d8e90e71b1b2e70e8a4e99a9a90e1b12e71ebad0d5e01dada112a2a114e2aca151e12e2ada1d553e1cacadada1da55dada1da1e13e2a0e51da13e7112e714e2a4e71e12e2a9710e72e970e12e971e1011d116e2a9a9a9971b770d2e70eba5e03ecad1b1b3e7ba7e059fe0eba1b1b1e03eba0b0eba1e00ebadd0e0d0e7d0175fe00d002e130e1d118e01e1000e12e0186f10e07d1e0100bba0395fba1e051152e7d1d1e0bade03dbf3bff0e0395f0394f2e07d00baba3daf0395f00e70eba3e00eca77cacababacad1b1b3e7ba7e0d0eba1eca77ba4e7bababe00eda774eda0da5e70eee03e74a4a552a52a7e04e73bbf103f3f113eaf2e11e05e71dbaba2e13d4f2a2a3e7d3e73bbf6e73e1f0ddddae0d05ee04ad7e02e73bbf14e7d1d1e70e13f2f3f0f3ebf3e9f03e0fbadba3dcf7e04ad003b0e03aaf3e04ad1e0dd13e1b3dff11cbbaba3a9fbabacbcb09fe2e1bd000eba0112eba1d1ba0e11e2a3a8f14e2ad00109fe2e13cbf2a2a1131e1d1101011d1d1dbaba0e1ba1e13c8f2e2a3a7faaaaddba11ba113e5f3defbabad1d2e09fed003dcf112be7fe0e10102b09fe09fe3a6f3e09fe2b2b00bad0e70eba00ca0e03a5f3e0d11bad1b1b3e7ba7e0d0eba00dd0dd77ba0e0d11,0xe7e042af1428f3e779fe7e0422f041cf0caca55005151caca115177421f55dadacaca77ca77ca2e778fecaca00caca3e0dca2e0429f7427f3e778fe1eca7e0420f041bf0baba12c2c41ff5972e94e79a4e90e02e91e70eba2e73e92e8a6e99a992e72e1b1ca0eba110e2ad11330e1dababa1e1000e2ad0e2a3e1dadacaca1caca11caca3e14e2a0e5baba12c2c41af7d11dfb0e12e9ba11fbba77f0fe0e1b1e12e8a2e1baba8a402f2a2a3e3f11e76e1b0e03fe0e13e91e14e94e1b5e18e2a9a9add72e1b8a8a3eba0efb11baf0feba0e70e8a11ba424f0eba419f0eba2e70eba02fe02fe3e79a9a4b2c2cba4ffe1b1b7ba0e0bfeba425f31e7418f0eba0e7112e2a4ffe0e9baba2e11e7d0e2a005e17e00e10e01e10e0158f13e08b1d0100f1fe2e70eba7e024fe2a2abad1b1b3e7ba3e059febaba7d7dcdcdd0ddc1e7badbadc2e1b00409fdcbad2e1bd00baba3b1fba0e0dc02acf029cf772e0defe0baba00ba00f1fe1e05112e1b00ee0401fdc003e2f3c5f6e72eba00eba0e0dd1b1b03eba2e0dcbadbad0e1bd0e1b409fba3e0bad04a112cd00eda0dada111b0e04eba0e01b1b0e0412fba06e73edb1151e718ee001ee70eda5511501ee06e73edb1151e71aee01e7ba0e01eda1e7baba01ee05e70cee08e755baba17e06edb1157e08edbbaba15e01caca993d04b14b17779fe5e779febe01eda0e515100dada110e5c,0x130e1d0e100dcbcbaaaa0e1b0fe11aa17a17aaaaa2aaababa04e2a30e2ad2a2a3bdf002acbcb0eaa2a2a2eaa3cbf2a2a399f0e2aaaaa2e18e92e1b3e16e2a4b4b0e1dada1444f1443fdada1b1bdadad1eda1330e1441fdababa55dada244fdffe1010da3caf2a2a3bcf0d055441f0e1014a2e1011d1d551e11e2a5503e14a4ad2e2a1d4a4a10e2a2e4ad14a0e2a17a10e7ababa7a17a7a5e1d0010e2b0e1aaaa12a7a1eba3c8f2e2a3b3fbaba7a1e2a7a7a4e2a003bcf02e7aaaaa113e90e7b2e91e35a2e2a0e9d2e11e2a0e7b1e72e90e710e2a2e72e11e7435f1e2a994e2a777b7b11772e977b7b1e7d7b79a0e9439f992e71e7b0ecc9437f01e7434f3e94e70e12e713e93e70e01e2a0e9112e2ad990e00eba1e1000e2ad0e2a2e11e911d17b7b117b7b3e14e2a4b4b77dd0e7ba991153e91e70e19905e79a9a1d6e100d3e30eba0e3cdfe10e30e199d11dd1e7ba11d2e1b77413f0e2a5e92eba6e17731baba3133133111e95a5a3e94e14e91e32e10e90e71e92e73e13e2a112a2a774e2a770c0c1190e75e90e0c0e4b8a8a0c0c9042ff2e9d0c2e79a9a1e711991e7ae8ababa0e14ffe12e8a2e92c2c2e2a0e0c4e94b1e12e2a2e11e911d10c16e1b2e16e2a4b4b1e911993112e1b10e94e35a1e2a1e74e1b4e99a991154ffe4e91e1b33112e1b1d8a8a5e13dfe0e100d16e31e93e1b1cef10e39933423fba14b12e779f,0x1e15e02eca2e1bce00eda1e71eda1e705ee05e70cee03e74a4a551517e0d77d2e7d03f9f43df77431fdddd42df00414f29df7702e4a2e01f3f014bf001ee7dddd5e01e4a7e05e74a7e039cf0e0393f0e01e4a1e76e5455f0e35edb13e6c4a116e73edb1151e718ee002eedb115511501ee01e70e51151e705ee0d2e751151e74ffe1b1b1e01e1b07ee04e9772e2a554edbbaba1e12e2a0e4a11baba0e13e2a454f453f1001151e14e2a005e18e92c112c2c3e16e2a7b7bd1dcaca11cacad1ecad1d0e3d0e1ca440f416f410fcaca0caca2aff0e1010ca3ccf3bef3b5f3bdf0d0ddd055114a12c2cd440f11014a1ca0e1aa2e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 := dS 1645 [0x24570d90812345087aa008123508aa0081182350804ed08123470081234103f50801238fd5612d0080923450812d073d123450812daa1234570081238fd57701ab235701ab182357efd01ab2347019edab234718e01ab24570192d24560192dab245700819ed2347008192d245700809ab23450846d01234c3d50846d1ab234570081234603f508bad0081245715d0119245748f1d7012374891d701237488c70123748a1d701237480123d5d648096d12347480174d2347487b80123748b8011a2474800a1234748b800a1234084803b12347dc012346b8dc0123474870091237481b009124748b800912474823d0123474801d2d234748728012374828b8023474828009234748011924648011923474828011924748280126c47489cd012347480d91234748280d91234080c012346280c012347486a2801347480123d4d648012a2d464825d12346480ed123464807d01236487008123748b8008234748b80081234084800809234748008110d3474814d0123474814d00812340848073d123474828008134748280081234084801ab2347480081ab23408601ac23476054d1234760193e23476049d1234776012a5d37f1d76012377608b123791d76012377601d1d2378c7601237a1d760123776056d123720d760123760b1d1236760b1d12377b96012376012a5d347608b12347601d1d23476056d1234760b1d12347,0xd911823571cd0d912347089dd9123477280d9123508280d9118235081cd280d912340828089d1234728089dd9123408f6e28012345080d919b23470d9123478d70d911924570d9126c4576a012934576a9c01234508a8012a2d457012a2d44957a825d0123450825d0123449508a8c2e01234508ede0124560081ac3457a1d70081235089c0081234508b9b800824570087a2346b80087a2347b8008234e6d7b843d008234508b803b0823450800817a234703b08123450800809250d457b800809245733d01345633d00813457ccd008134570f2e1234570081293457f1e012345700809234c3d508f1e0081234508033e12345714d008092457033e08123450801d9d23457b8073d0824570081234e03f5080081d9d234508011924562800882d345772800813572800811835700819b2347008119]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 1136) (nx := stop_x_6) (dH stop_P 1121 2510 [0x8ee05e9ade0be508ee09a9af4fe5e9af4fe5e05e59e0099f5e9a0b8b8b29ef9a0b0b1e7001e9a70e9add9a0b0b8b0b0b9a9ad2e9a0b0b000b0b0e9a8b8b2e9a0e8a4e0b771e8bd00b7e013e9a6e14e9a2e19a9a12e9a0e0b4e9a0b0b3e19a0b0b3e14e0b778b8b1e01e8b4e25feba0e0bd8b0bd25fe0e0d0e9ad002e130e1d118e00e10e00e12e097fe10e09ad0e00e0b408f77f3fe1be74a6e977415fba994b6c6c0e19906e70e4b4edb43ef2e4b4a4a7edb14b4b271f10104e09fe0e4bbedb4e1baba03eba4b4b1edb16e34a4edbbabad4e12e39b10e36edb112c2c3e13e2a0e54edb0e2a0e971e6c552edb2e2af3fe0edb1db1e14e2a55ddbdb774edb0e101550d2e5478f2e5473f546cf51ecad2e2ad11770e1444f443f151e1000e2ad2e2a7edb0e1550d5505e5474f146bf50eda0e1d0e13e2a454f453f151e14e2a001e6bd116e2ae9fe01d1d10e51e2a170e1d4edbd1d0011d102e52e14e02e76b6bd1d14e03b8f4e2a3d6f01d1d1e12e2ade7d3e7552a52a09ee039ff2e03b8f2e02e7d4edb2a52a3e039ef2a2a0e04edb2a52a4e03b8f1e2a0e971e6c1e5d4edb1db1e12e2a3edb6e7113e7bedb112c2c3e15e2a5e5442f1e5000e5ddbdb333edbdada552b9f101553d5f50d3e50bedbba1e50e15503eba550015003e130e1d4edbbabad002e50e06b10e06edb2a2a5ce7d4edbbaba2a8e03d4f11e039df2a2a0e0,0x77c18b8b19a9a119a9a49af1d6e100d3e30e8b0e3c6fe10e34e7bd1e7b1e5bd11e7b1e5b499f1496f8b9a9a485f483f1e12a1f0e5b0e19a9a318b8b31e7bd2e5bd9a9ad5b5b1e311330e17b5b12e8b484f0e15b3e1499f11d9a9a8b8b1e11e39a9a12e9a112e9a5e19a9a2e13e9a771e9a119a11e9a4e8a8b8b0e103fe16e8a1fffe8b0b0b8b8b0b0b0e19a9a4e30b0b10e0bd10b1e9a3e8b8a8a511fbfb8b8b2e9a1e8b331109a9a72e9a1d8a8a5e1ab0e100d3e8b4e130e10e31cdf10e32e9af4fe1e0495f1494f3e9af4fe3e05e59e0491f48bf00fefe2e9ae6fe1e8b0e9a08b8b1e9a8b4e9a70e9ad8b9a8b8b0e9a0e8b3e8a8b1e9a0b0b3e9a778b8b9ad5efb8b9a9a12efb9a9a47ff0e8b1e12e8a2e18b8b8a01ee03fe4ffe03fe03fe1e12e9a4e11e9a4e8b6e15e9a77dfb9a2e8b8a8a1efb47ff8b0e9a0e8a118a1e03feba2e03fe489f8b03fe03fe2e9a2e8b02fe02fe0e63fe4b03fe8b8b9a8b0e0bfe8b492f31e9a72e9a488f8b1e9a0e1fbfb119a8b8b2e19a9a12e9ad19a9a005e17e00e10e01e10e08dfe13e01d08b8bba0487f2ecad1eca1e9a1eca2e8b486f00f5fe47ef1eca29ff9a9a2e01f4f08b8b001ecadd9ad9add2eca1e08b487f00dca8b8b00e8b00d8bca0e01ecad0e8bd0e8bf5fe47ef8b0e08bd1e01e8b5e0b482f8b4e0d8b001ee51e9a18ee001ee51e9a1aee001ee51e31fee001ee51e9a1,0x8e24e1a0e02eba1e500661e5f4fe79fe1e01e48e53e25fe3eea1e425fe78fe44004efe44adf01e4661eea6e0d40e00e22e01e43e2de06622771e40e99a9a72e44e1a47fff0fe21a1a441a501a3e02e405d9fe004efe4405d8fe1e00e1a0e00ffe112e1ababade00e13fe0e1a449e301ee01e41e30aee084acf1e48144bb001a1a0e41a1e04a7f1a0e0d4fe40e00e4d44e02e4331447e01e3a1e02ebb4abf11ce00e10e05e400bb4e41e3a1e02ebb4aaf92e4eb4e4be00e4040e04e49a0e14a9f116e3a3e4110e43e04e430e14a8f12e43a3a3e03e42e10e00e49a9a11338e42ebb111e4110e416a110e2a3e9d11d44e2a3e90dfe0dfe1a4e41e1a1147df8a8a407f2a0e12e8a2e1441a0e4d0dfe11d2a6e40ebb1e4237f44111e4110e411e742e01e41e744be0441a1a991e40e90dfe0dfe1a2e44e1a47cf406f41a1a441a9a771a2bbbb08fe187e41e0d40e1a0e08fe0e1a44000e0b4e0d111a01a6e04e1a3e8a4ffe2e2a1e75e1b0e15519a115e34fe4b0e34fe134fe2e11e9a15e50e1d119a9a0e1dada154e15512e5d10e50e154e1caca154e15514e511e010e5105e13b3b1d1d0e15e046df1001ee51e9a18ee01e9a3e51e9a05ee07e51e9a03fe8b8b1e01e8b05ee01e9a119a9a1e12e9a4e19a2e19a9a12e9a49ff11e9a14e9a2e100111e9a1e39a9a10e9a49ef10e9a7c7c0e9a8b8b1e7c0e9a0e11e9a0e10105e9a7,0x9fe3af1fe1edc1e2ae3ad3a3adcdc3a3a0e20221d103fe03fe11d73e166d7fe7e23e1213f0e22e1fafa1e239a9ad9a33d400fe00fe49efa0e0bfe492f425fecfeeafe1efa0e202fe223e42e0b416f52e1f50a0a554b9f14e411057a1124b8f1100efe05e40e18e2ad443e52e17e2abe43e155101405d00efe1105111eea1402ee021183e017ee309ff09ff3e8774b6f7eea2e1a0e0a0e1a09ff415f61aea1a1144551052d6fd4a0fe44117a4403a3a13fe13fe5501e4099f94b5f76e46c6c22d65e1a8442d0bee71e41e74aff7220cee043e71e41a1a2d71e44b2f3e91e9a024b3f043e9a2e49a99200e92e43a3a1a9a99200e0dfe9a9921ad07e42e74b2f2e24e01e42e26a6a0e401ee0577000e4c443e67e1a0e22e8a0e4222e93e0b992d0e94e78a8a1e5de22e1b482f00412f0502c8f04e200552e4d4e20e04d01e0b0e41e1a1e0b411f1a4405e40e71e0b2e2a6e00e0b002e25fe0e45511003e120e16a6a6e4111e41e1a3e40b0b8eea0e1a1e25fe1e0b410f42c0f41a0e108fe108fe1e10010e57e107fe0e08fe0220e15108fe4403a3a13fe13fe0e08fefafa05511002e16efa0e4c3e12e91e0b0e93e68a8a577000e4c448a8abbbb0e8a5511005e11e6a1ebb1bb00ebb1140ff2a4e1bbbb1e1a3e4221e0b994aefd0e95e78a8a40e80e1a44504d12fe12fe1bb00ebb40ef0e1a1e2a7e60bee21e03fe4ffe1efb2e8a,0xedcfafa2edc1e05efa1edc8e0dcdc0040443a3a5e17e3a0e10e3a1e10e3a4e05e15e03e3a110e04e150057fe00214f003a1fa044504efe0e0259f003a4bdffa0440e3a14bbf08b8b00487f2e70eba5e0dc11ba4bcf1b1b3e7ba3e059febaba3e03a3a014baf00f1febaba2adcdc1100fe1daf022fe22fedcdc002252a2a51e22e0caca487f9e02e6f00d1e00e20226e3a5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 := dS 1629 [0x7a237b8017a1823730db80123477b80123e6d7b8e2e01234701f9d345601f9d234570c52f12345701eed23457ade0123457017a23448d700a11835600a11834572dd00a123450801ba2f2345742e00a1234508b800a11835700a17a234700a1234e6d7b943d01245743d072d1234508b843d01182350843d00a1234508703b1235703b118235703b11823450803b72d1234508dfd03b1234703ed3b12347052d123457052d3b1234508b803b11823508b8052d123450803b17a234703b1234e6d703b0a123450870091250d57700912a5d5719d009124570164e234570d52f1234570128d234571b01245ad57bde01234577b80091257b800911825700917a24643d0091245723d01250d4570b62f12345701d2d250d457701d2d235701d2d1823571b01d2d24570184d23457a1d7280123508b928b8024572807a234628009250d4577019b2367019b2347019b18236a8019b234747d012346728019b23728019b1823728019b234f5e0847d28012347728012378d728ddd012347012a4d4560c7d1234579de0123457019b23470d740e01192457011975d245770119256701192457011918256082d1192457a80119245772801192572801191825728082d19245701199b24601199b245701192478d601192470d570126c470d570862f123457a853d012345082801234703f50853d0123470d50853d0119245770d912357,0x91d0129235711d01245611d0129245701292c6d457f5d0129234508012b6d345701292b6d34508a805d012347a811d012457a8f5d01234508a84fe012345087042d123570edd42d12347d7e042d1245735d01245635d042d12457b2e0123457a80edd12347a835d012457a2e01234495088c01a92357017b2fa9234508e1e01a9234508012dd2f34579dd01a92345087012ebd357701a9356701a9235708b12349570126c2f3457a801a92357012923495779c0123579c01bd12347c2d01234579cc2d012345089c012bc2f34508a89c012357c8d9c012345089c01a923450801bd1234497c2d0123449508cdd01a9234508b801ac2457b8054d12457b8049d12457f1d7b8012577b9b801257b9017a2467017a2367017a2347017a18236017a1a246a8017a234730d0123467b801]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 1136) (nx := stop_x_6) (dH stop_P 1216 2608 [0xe016ee31e71e45e04c4fbcbc0e71e40e52e06e4770e42eea3e40e00e41e04c3feaea2e74adf444eca3e023eca2a2a35008b8b01e8b0e041fe8b4c5f8b4c2f8b8b330e8b08b3e04bff08b8e0caca003e9a1e41e3a2e04c1fbcbc0e9a1e42e3a6e4001b1b00eba5e03eca4c0f1b1b330e1b0ba3e04bef0ba2e059fe0ebadefb0a0a1efb03ee21efb42cf2a6e144217f1e21dc13edc007e10007fe1e22e199fe1e2441e10010e53e16a110e26e40e12e24e43e2a4e42a2a442ad2a0deefb5e72efb5e1b4e8aae99a9a74e611495f9a9a42af2e8a2e1448a1e2a0efb1e10e42e10e2a1e40efb0e12e42e12efb0e62e10e42e17efb6fbfb5e97efb1e65eea1efb429f2e8a3efb9eaea91f5f448a4e92efb774e2a1e73e1a4e8a12eea2e12e2a2e43e1a2e1fbfb0e72ebc494f428f6215f8a8a4c4f7444c1f9a1e40e60e8a119e42eea0e74eeafb427f25af0e48a8a4c3f740efb4e41e80e8a44bdf48e93e8a3efb72e1b4d44d40e2a2e707ee22eea2a2a3e8ad8a8a424f75e20e2a6e74efbde1b6e8a6efbd1efb9e22e03feae21e03fed1efb2e0dfe5e20e2a5e49eea6e12e2c9e86eea63fe2c400fe00fe4400fefafa05511002e15efa1e21e11efa1e22eaf52a510e41505baba2bfe024fe24fe1122fe22fe113442e9f52a22fe22fe0edc12e8a2e8f8a8a2e1b03fe0e8a424f8a8a4112e8a7e21e3a1e05efa36fe01be01e1004e1,0x9a99694dbf04fe4d5ffa044124daf4d7f4d4ffa00efa0e1d210e24b3f1e10e6a001e100d05b5b15e36a1e1d1e31e21d2e5c5a5a7e155d3e5cd5c5c3e2d9a77d10e4c442e70e9a4e94e9a5e19a9a0e177e40a0a110e64e10e62e11e6111e68e8a11221e1990a0a7e91eea1e86a4e96eead9890e1990ea11ea11eea5511005e16a6a0e100d1eea5e11e1a2d222a2a0a2e81e20551e91e84400ee2d430f2276f821af101016e40e12a2a6e41121114fe12e23e10010e55e12e2d0013e22e62e14cef0e2a3e70e1ce41eeafffe9449ea4cdf2e9661e42e68a8a4d11d45e5a5e24b2f2e26a6a2e21e6a5e20e13e8ad1e5a1e26a2e21e8a118a8a2e311221e15a2e8a113e23e61e20e8a1e1b2e91e1a112e90e2050e9002e1226e93e23e10e9112e8a0e5c4e12e8a4e5c1e1a2e8a5511002e14dfe111ebb3ebc5e1bcbc1bbbb2e10e8a1eeabbbbeaea55eaea002eeaabeaea2ebb4cafbb8eea498f42ff0eea8aeaea99eaea8a8a1e11ebb2e14e8ad111e2118a8abbbbdeabb0e8a55051144dce2497f42ef8a8a0e10ebb505180130fe51505307fd441335f16fefefefe94c7f7e96c2e43e61e94eea2d1e21bee02e23e79e27e90e8a1eba2e9a0e201ee709ee01e7caca2e01e41e04e7caca3e02e42e05e72e2a1e41e03e7ca3e7ca6e01eca7e74adf2e4be01eca9e0442a2a2e42a4c6f4e2a0e42e2a0e42a401e37e08bd8b41fe1e31,0x6a6a442e2a0e42e13e07b3e77b6e01e7b3e74cdf3e72e4be01e7b01ee06a6a02ee71e45e71e6a0bee0be43e14e26a6a3e41e7b3e1d1e39e08b11d1e34ccf16e0313f16ee00e72e41e14cef3e91e9a1e1be42eea2e90eea4e9f74cdf994e3f442e74e7b0ecc44dbf00e1d312e8b4b4f2e131e14ccf114e2f0013e34d9f116e35b5b330e92e41e100e2a3e41e16e4111e9331e93e32e7b4e93e34d6f112e35a0e2ade7c0a0a1e7c03ee21e7c43cf2a6e144d1e21e91e0a0e7c6e90e41e8be27c914421ef144013e04fe007e100d1e21e13e2880a1e40040e52e41e86aeaea0e27e4d43af40a1010441e10010e52e1abab110e26e40e12e6a0e22e6a6e44e2a7e47e103ee7c5eea5e91e7c3e41e7c439f71e63e7c1f6f44b1fe4e5f444e4f1cee7cd0e99a4d4f00e450e9002e12ebb6a6a4e42ebb111e411d0e92112eea6e47c990eea4e3f990e7c4eea3e84e0f44d5f2e4d1e46a1e72e25e41e23e6a7e799211d714401e90e7c1e25e7c3e22e9a90e14434e6c0e15a331e53e26c6cd5e1331509fe50a1a1a01099a99600dfe0dfe4e0f044fad120e8a449a990e10e4c055110016efa0e4c1e11e4fa2e10e04fefafa3e04fe004dff5efa0e04fe7a7a0e4c04fe437f9904fe04fe1e40bee04fe104fe6e1554ddf3e5c0e8b0e5c2e31d6e1004dcf331e5c1e32e1fafa055051156a6ad1efa0e100e4c4a0f436f0e10efadd0e1fafa,0x1160e1503f16e4114411ae430e1502f17e410eaa1e42e13e32fe33ae4111e4116a116eabd5eab5e41eab449f2a2e144226f1441a03ee6a13eabd2aae41e11e1a21144eb1e4eb448f111eeb2e42214e41104e48e12e41e2a2e11e42e14e2a4e46e14f8f00efe1102a2a3ebc0eda446f4224f1162fe442e512990e21108fe44d54f4f005511002e100e120e16a6a4e425e40443e10e41444fff044d211be92ebc6e15e84eda2a2a8811eda1ebc553eda444f2a2e144d144b2fe07ee0a1e51e81e51e83e42e5443f1559afe14400e56e43e5da2e41e0b442ff6fe46e2a7e89e23e15e1b0eda441f4222f1162fe0e45eda44d440eea1eca7e40eca440f4f9f41e1440010e53e122af0010e2b0e17a7ad3e17a17a7a0e1ba8e14faf00102e7a0e122af07fe4f6f15fe15fe43ff115e15fe6a6ad0e2d0e10220011012d15fe11017a0507fe1e120e14f6f11e2d122e1054f5f07a1d1100efe0117a444f7f54f4f50553e19911d10e7a0e13eba4e1ddd0efe100121001e15504f1f9e84b6f1e40e4b91e14f0f4e93e8d1eea6c6c6e41e0b43ef114eff0b4e4fc1a1a4e1f27e81a1a3e14eef32e11e8d3e166114edf73e4114e44f1f0e84e12e866114ecf73e40e1d2e84e11e86e144ecf1e7b5e5a1e44c7f0e44b5f443e7b3e6c4ebf1e5a1221e3d6e6ad5e6ad1101ee74cef10dee01e7d17b7b2e00e43e1d15e77b7b3e04e46e05e7,0x115e40eca452f12e462fe4402e4d6efbd5efb5e41efb451f2a2e144228f1441a05ee6ad1e4d2a40efb2e4fbfb8e4fbfb450f431bf0e1508f12eea2e8d3e83340e9a2e41e86a8447eea63fe63fe44ff431af25cf443505f3d03a3ad3318f25bf445f2fe40a0a112edc001e1dcdc4e1dc0110a0100e11a4e1227f445d0a40e1ddcdc1d042bfe317f16e40e2ad4e2a4e42a42e2a1e42e14e2a4e46e128fe52a4110e414041121e41402eaa]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 := dS 749 [0x29e01234570127d2f345701ea2f234574ce01234575ce012345762e0123457019a2f2345701592f24568ce01234571ee012456cce01234570382f12345707e701235770123213f57750e0123577012375e577012355e57f1d701250d577d8d01256701ced235791d08b1235770123113f67012a4d567012a4d35770c7d123577b1e0123578c01d1d23577012ae2f35770f2e123577c1e012357701fa2f2357a1d08b1235770123903f67012de2f35770c1d123577015bd235770e52f12367fad01256701e0123577cad0123578c056d1235770125fd5670125fd3577073e12357701f82f2357701ac35650e0123457012355e457d8d01245601ced23457b1e0123457c1e0123457fad012456cad01234570e62f123457011b2f234572ce012345701aa2f23457b90174d24577ce0123457b919d0124574dd01234576ee0124567ccd01356a8056d1235789e012345770124ad35738e012345701235f2f457701293567012923571b01293457011a29345705d01292347]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 1136) (nx := stop_x_6) (dH stop_P 1295 1094 [0xa4450a4403ee705ee08e77e0a3e2a4e8112c2c1e1ae8114c8f4b7f0550d1d0e6d1335f00a0fe114a3f472f114410252f4e0a05501ebc1e4111e44a2f471f144011e41e0a0e41e0a5e710ee015ee5470f2e51446c12ee80e546ff111e57e80116e45e546ef111e51e84e4110ce40e1441155512f0e42e1ce02a2a2c2c105ee05e0a07e0a02ee988112c2c4e1be84e02a2a661ce04e0a3e01ebc01ee05e403ee4b4f1fae4bf3fe2e4b278f2e81eaea6afe07ee80e40b0bae2c4e41102e502c2cbe82111a113e80fee5465f6e51441a03ee84e50019e80111a550e1441e1a5522111e40012e59e83e28e06e17e00dee5463f6e51441a03ee84e5462f111e55e84e41103e3a0e06e1be02e13e3a0e02e12ebb6a118e02e19e06e17e03e3a0e02e12ebb6a118e02e10e0ce5455f1e6c0e65e1a81e00e21e00e57e13e04e25e6c3e44e84e18e06e10bee02111a3e017ee39e710ee00eca3e752a52a1e052e04e40e1441155512f2e44e16e44e12e57e16a6a5e42e12e2a9e45e18e47c1e87cae2c4e41102e04fe08e2c04fe011d2118fe18fe3e11e2a511f2eca50cfeaea50afeaea1eca4eea2eca454f2a2e1509f1414482fe06ee0ad111e51e80042e550df140e65e42e5453f1449bfe10100e55e40a0a5e4222eea5e10a0a0e11e40e12a2a2eea5e80e0a3e1a6e1d444eea1eca50bfeaea0e3ae431cf25df440506f44d0e5df2fe,0x2e91eea0b0b981a2e4b5eea6e80eea1104e4b001e13e8be982111a5e11e84b4b0e83e4b0013e82e11e8180110a4b4b2e11e1a8811220012e4b9e83e23e09e4b7e00b0b0e83eea0b0b47bf81a111e0b3eea6e80eea1103e3a0e02e12e36a118e02e10e01e2a7e60bee2fbfb0e5a1efb2e8a5e21e00e21e00e57e13e04e27e09e06fe1e017ee35e01e0b2e3a4112e1a7e00e43e05e52e1a01ee01e45e77e01e40e56e7dbcbc3e47e05e41156e2c4e41105e45e2c0a44e83ebc52c14402a2f8e82e502c2c5e8411d11be8661e43e12e85e54b0e82e101ee547af2e5144103f12ee82e50015e80110a550e141e1102f5e54e455478f5e4519f0e451af03ee705ee06e77e0aae9fbfb2a1ebc1e414a5ffbfb477f2a2e14422cf144101f5e0afb7e0a01ee94ebc8e17e805511003e10022af04400e122bf1e4dcdcd6e11e40010e53e13b3b12e504402e54e13e45474f1440fff44d1e42e2a9e45e16e405511001160e1d16e4111e4115e44e02e1ca449e06e11e51e02e8d11be05e45e5155473f44000a0a341f5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ (stop_d_7_6 ++ stop_d_7_7)) ++ (stop_d_7_8 ++ (stop_d_7_9 ++ stop_d_7_10))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))) (LevelN_append (LevelN_append stop_l_7_5 (LevelN_append stop_l_7_6 stop_l_7_7)) (LevelN_append stop_l_7_8 (LevelN_append stop_l_7_9 stop_l_7_10))))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 1574 = stop_d_7.length := by decide +kernel
def stop_d_8_0 := dS 1655 [0x3458508e938123457e938023457e93801234508e901f92f235756e0123457012381d560123481d57e9012381d57e90123481d508017bd23457e9e012345701c3e23457d9e0123457016823457d801234570168250d34508b901682345087ad0168234508016875d23450870168235770168234508016823468d50801681823571b016823450801681a23450898d01682347017c2346017c682347017c68234508f4d0123457f4d016823450801234afd5737d0123457cc0168245701e8245601e82345701e868245704d01234576ad0168234508017923457017968234508082d168234508a801682345086a016823450800816823450815d0168234508480168234760168234760168234508ca0168234508016823458508690168234508990168234508890168234508f9016823450801682eb345088801682345083816823457380168234508e906823457b9d8012345087d80123577d801234508d801182357d8011a234508a8d801234508d80123449508b8d801234508d8009123450828d802345728d801234508d800823457d8008123450848d8012347d86012347d80123458508d816823457d806823457d80168234508b6e012345701234e4d57d801234e4d508c9012456c90123457c9d8012457d80127fd45752e01234574a012345746d012345738012345738d802345738d801234508e90123457e9d8123457,0x38011823571b380123450838011a23450887d380123450838082d1234508a83801234508380123449508b838012345083800912345082838012345086a38012345083801210d345083800812345083815d01234508483801234738601234738601234508ca3801234508380123458508386901234508389901234508388901234508f9380123450838012eb3450838880123450805a123463805a123473805a123450838012344c71ce3801234508b2d0123457b2d38012345080123480d57380123480d508062d12345738062d123450822d012345722d380123450809812345738098123450880e38012345083801238d34508aa0123457aa3801234508b9e9012345087e90123577e901234508e901182357e9011a234508a8e901234508e928023457e900823457e9008123450848e9012347e96012347e9012]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1574) (nx := stop_x_7) (dH stop_P 173 6563 [0xde3a1e01e11e3d307ee047fe03ee0dd2e03e3a0e022d217fe2e3d225e021148fe1e34e0d0e0d00012f0d1e32e01a1a47fe25e021fe1100d1f330e23e0d2020e09e3be04e2b2e1a10ee03e0ad2e362e3d2e062e07a2e0ae2b6e32e0a6a2e0a2e02e0ad0e0a1e17fe03312e2b0e0a0e17fe0e0a1e17fe1331d00d2b2b00d04a0e0a0e17fe2e0a2e32e010109e32e017fe17fe1a20e1a9e0d2e01e17fe3e0a4fe0e3a3fe33e011e019fe19fe3e0dd0d01fe019fe19fe001fedd01fedd00dd0d00d001fe0d2e065fe0d0d33d0e36a36a3006a36a36a00ee36a6a336a6a3e9d11d01fe01e36a6a2e32111a6a1e30e6ad200d1a09ee35a2e34a3e36a6a336a6a3e30e06a6a0e30e26a6a6e301ee001fe1ad1a07ee0d7e001fe0e0d8e065fe0aee36ce301ee021a22e1a09ee00e27e080e0d0e05dfe37e03c2e09e301ee02112e1a13ee04a0e00a0e0d37e03c5e03e3d3d8e0dd7e0ddddd33d1e0d08ee05a2e04a4e00a0e04a0e01e36a3e060e023fe6e09e301ee0d1ad2e1a11ee04a0e00a0e0d2e3664e0d2e000ee7ad1e7a1e3c5e7a2e2001a1e7ad04e12e0200e2005a5ad00ee7a5e3cdd1e0d1a0e00e29e325ee01e19fe6e14e047fe017fe17fe3c4e033fefafefafe2e1a6e0d22e037fefafefafe0d330e3c3e022e02e19fe17fe1ad2e1a1e00e29e37e0de207ee02be03eacd0a6e25e01e22e09e37e0de207ee02005ee24a0e0,0xb03e2b5efe4c4cb3fe3e01e2bbe01e2b3e00f0f7e00dbf7dfe1e0661e00c3f2e062e05e2b7a7e04e32b1a4c1a0e00e1a02e1a4e01e1a2e051106a330e63e06a6a1e066000e1a0e0d0e2b0e1a6afe0b0b80fe2b7ffe0e1a14e2b0e0a1a1a0daf1a1afcfc0e1a4cfe550e1a222e2b2e1ad000e1a001a1add1a0e07a7a1a1a7e2b1a1a1e2022dd2b1e22b220f8f2baefed22010e21e2b7a7ad1e2b0d9f2a5fe2e20bff557bfe11221a3dd31a21a2e21a1e30e1a2e381136a332e20bdf661a1a3e32e5c2b2d0e2d0023e33c1a1a33dd1a221a2e22e0b21a21a0e2001a2e31e1a332e23e381136a332e268fe660e1a6a1a1a2e23e35e02d22bfe19ee00d8f7cfe00ee02e3a2bfe2d2d22d22081fe5e0d4e02d22bfe1e20e081fe020e01e22e0500e1f0a9fe200e63e023e02e3a2b2d2d2233220e1a3e0d025e0fbfe1a043f1a01ee0fbfe1ad2e1a081fe06ee0dae00d6f0cbf02ee0669e0fbfe1ad2e1ad024e02b1ad2e1a225e022e0d1a3e0500e0f0a8fe1a1a660e1a5cfe000e61e1a23fe1a1e0663e01e37e01e2b1e305ee0acfe005e2b69fe2e35b5b9e07a13ee01e37e02bdd2b1e305ee0abfe05ee01e2b0e00dff0e00d3f2e35a5a9e051feae01e19fe9e33e021a21ad17fe1e00e17fe4e00e6f2e0acac04a0e01e17fe0d2f330eec3e07a1e019fe19fe05e22e0d44d012f17ee24e0012f00def00c9f1e22e0d2d2247fe29e3,0xeaa1e37e03e3a0e01eaa2e3d1b1b1e04eba2e0afeba0ba2e01eaad12e32e07a2eba0e03e3a0e02e12e3d113e0aaaa1e11e01e13e03e12e07a11d220e02eaad013a4e1011d13eaad010e21fe0a114e21fe0a1121fe21fe0e1ec0e1d0e100d21211d1d121fe00aaaa6e142e10e6f0011d02e5c0e32e12e36a0e200d1e2d37e10e3d330e0afe3e10e30010e32e23c3c21e34e2115e3a0e02e12e36a221e01e2d07e13e03e12e03c113e23e3a0e03e160e1d112e0d0100d2e03e10e0d000e0afe7e12e0221e023fe11e00e21e13e3a0e02e42e3d345e044000e4044e021fe0e4d12e30e0d2e41e00afe0e0d0e0d0e121fe0e120e1d16e3a0e03e160e1d112113e0d112e0d4421e4d1e41e12e01e10e03e3a1e05dd52e3d3d3e0d5e0b8fe0b8fe4e021fe110d330e21e0dd0d220e010b0b44e2440b0bba4d11d41aee2d0b0bd0b6e1d441a0afe0afe7a2247fe21d07a7a22d03e13c0e2d0e200d0e01d0b11dba7e144d0e247fe20d010e0afe7e1d0010e09e37e003ee207ee0203ee00afe0afe2e00e30e1a6cfe2b1a31a1a103f1a0e31e1a35e2b6a33660e30c5f661a1a5e30e1ad002e1a4e30a1a1a81a1a0e3de083fe4c4cb4fe07ee00f1f7e0aafea6fe1e0669e067fe6e0d4c4cd0e2bdddd3e00a050e02e2bd4c2b0e01e2b86fe6bfe2b6e04403e2b1e00a0a1e00dcf100e63e07a6e01a331a2b2b1a221a4e00a00a505ce09e2,0x11bbbb36a1e26a6a2e2105fe05fe4405fe05feba4d11d422d05fe1e2dd1e2d0e23afe0e24efe0e2178fae2600ee23e1bd1fe05fe1158fba2e14412df2b9fe7e20edf203a3a05e22e0d11d403ee20d0fe0072fe04e12e01e2005a5a1e24a4a1e24a0e20a0e2d2e262e297fe2e2d2200d42e3a0e02e42ebbd3e21e43e044024e0aa0e4d15ebbd2e43e03a3a003a3a02d241e0d0d44ddd41ebb001e3a004a40a40a44a46a41e26ad1e23a3a01e42e2442441e022640166f00ccfe040c6fe0c4fe2208dfe00132f0023fed0053fe40011ff0220044d0e4d3a22d03e4d0e2d0e20e420e43a3a01e43e201e403e2cffe155f14411ff14400e20330e02eaa1e01eaa2e3d222e02eaa3e00eaa1e32e01e3a0e00e1a4e013eaadaa1e20a0a1e1fc0e2d28e43e10e210eaa4e11e4ac0e42e13e3a0e03e460e2d24e43e00e1a4e0aa0e4d0e4d204e2d0e42e00e42afe2afe22d03e460e2d22e400221e41e03a3a01e43e22e093fecbfe1a1a0e2014403e3a0e02e12e3d114e03e10e03efe05e12e05eaa0e01e3a0e21e02eaad1eaa03315eaad15b5bd0e3ddd1d11e0dd1eaa1331a1fe00d0e03eaa71fe0e370fe08cfe0e012cf052fe7a152fe100acfe00be0afedd3e0afed0afe0afe0e1aaaad11daa0331aaaad1d1aaaad15a5ad0e3ddd1d11e0ddaa11aa2e1b00d0e04e12e087fe51fe187fe100abfe00daa0d11e32e0ddd2eba0e0afe0,0x25b5b225a5a2e12ebb6a221ebb0e23ebb6a6a6e27e10e202eaad1eaa1e24eaa0e25b2e2190f2e21e3a17bfde24e12e3a27a3e23a3a9eaa5a23eaa3efe2eaa0e5aaaaadd0daade5a2176f2aa2e200170f1e5aaa0c7fe1e33e04a1e5abafe2202eead11d43e2d5fe0e2aa0e25a2e218ff2e21e017af44111e32e00eaa03ee24e12e02bafe11aa003efe02e2000eaa1e37e07eaa2e318ef223e00eaa1e32e04a8eba1e0baba1e0baba0e0deaa0a0a0eaa442212eaa0e0a3eea1e41eaa15efaaaa0e0a4e144bdfe1220eaf2eaa3e0a6a10e20e0ad0e0a00e0a4a0e0a2eaa0e0a1eaa13eaadaa2e21e119df0e218df26e43e10e210eaa4e11e44a2e42e15eaa5a5a4e0a3eaa64e2d0e25eaa6202e2d2d0e0a1eaa08ee21eaa92feaa27a7e1446ffe1e28e2a3e9d11d403ee2316cf3391fe36e14431e25a5a1e24a4a1e24a0e20a0e298fe0e2d20ebb3e23c2235c5c335c5c34d11d4225b5b1e25a5a1e2d0e280e21ebb179fae21e34dfe33cdfe32e144323c3e23ae2d8e2d05fe05fe3afed05fe05fed3afedddd3afe205fe05fe6a26a26a26a26a205fe05fe177f2175f23afe2174f216ff1e216efd3fe05fe05fe90fe8ffe3afe14cf147f3afec3fec2febefebcfe6a226ab9fe22adfe1e2a220e05fe6a6a226a6a226a6a3e9d11d3afe6a1e26a6a0e20e5c6a6a226a6a226a6a3e20ebb6a6a0bee211d2fe33159f31e16a1e26a6a,0x3e6a1e2ce0ce20dee05a2e04a2e04a4a1e0d0a4e2d2e0662e25e03e3d24ae02be0d0a1e04a4a1e01e26a5e01e42e22e022e0610ee09e37e0de209ee05a2e04a2e04a4a1e0d0a1e0d2e2662e00e22e000eeaa58fe1eaa1e25eaa5a5a25eaa0e262e298fe2e21e097fe03ee21eaa3efe04e12e027a3e2009e3be04e2b2e1a09ee00e200de2b5dfe2e3669e07a3e03eaa3e16e01eaa0e02e12e36a2e23e5c4e05e28e10e023e1aa442eaa5a5a3e160e26a0e26696fe1e23e10e231eaa2eea0018113e20a2eea2e108e3a0e02e42e319af33e41e0baba042e01eaad15ebbd41e022003e4d0e0d8e00eaa2e33eaa1e01eaa2e3199f1b1b4e03e3a02eba5e0baba0ba1e0aaaa2e01ebb004a4a57fe0eaa60fe01a9f056fe16619ff0ebb198f194f192f118cf11e0182f44aaaa01bbbb11e41e016df00cefe00e12e0bbfe67fe1bbfe1000f1f0e0aaaa2e10eaa510a1510a1e42e11eaa0e11e45eaad7fe010eaa0a110a114a0e160e1197f18e45e10e400eaa4e1aaaa5112112110a2e42e11e058fe115ebb3eaa1e02113e0d3e12ebb196f18e46e10e05eaa1ebb9eaad7eaa1aaf0d6fe074fe46619ef0ebb195f193f191fea55fe466188f0e0181f95fe17cf49eaa1eea5e40e01eaa73fe08efebbbb2e03eaa6efe7a88fe6efe88fe000f0f0011ebb4e3a0e02e12ebb6a6a6e44e14e0aa0e1d13ebbd112e2002e44e04ebbaaaa4e10e,0x9eac03ecb1eea2e02e4be03eac1d5fbe0d9fe00e12fe8e03eacdac1e0aa7e04e34d12fe0e41e2001e25e024e088001c5f10e200e24e06a6a1e0662e20e04acac3e4cb1d9f41d7f21224ecb0a0a3eea4e41a1a1ecb3e24e4dafe40aa441e05e20fee0de2023e020e09e203ee061e25e02d2401ee02e422d2214ee0d8fe8e0d8e01e44e24e01e43e21e02ae02efe0e41c4f42e24e4d4fe40e01e37e01ecb1e33e01ecb0e38e01cef3e03ecb1c3fcb6e38e0aa13ee01e37e0badbacb1e301ee01cdf0cee04a4a1e01c2f1bff6e38e03efeae01e3a9e32e0acacdafe2ddac00cb1e00e42e01ccf4e02b2b00eac0e0a2e32e011e03a3a05e22e0d44d403ee2d0b0bd0b0b41ad2e1ad001a0005ee20effd229e310ee01e3a6e13e02205ee00ecfd5e021104bf1e22e0d0e0d0040d1e32e0224e02e3a4dd41e23e0221e07a7a001c1f12e21e0220e00e5fdae07eac3e05e22e02e201ee0202ee38e035feac0e22e09e37e0de211ee035fe0a4e25e01e23e03a3a3e30a0ad2e01b8f0a0add022d03a3a020a0aac2e200d0d00d0ac0a0a1e32e0d220becb7e32e0a6a121e0a0eac2e02e0ad401e0aacac442212ecb2e0a0eac1e0aacac2eea1e4cbcb00d04a0e0a2eac2e0a2e32e012209e37e0de207ee02be0acac4e25e01e22e000ee300ee48e0444e02eac7e23e40e0ae33e9d11dea0be36a6a226a6a3e20e06a6a02ee2d5e210ee31e,0xb2111a6a0e3c0e2fafa1a3d33d31e13c3c0e6a11fafa312235a5a1e6a4a4a1e6a4a0e6a0a3e6ad6a0efa0e6a0e30e23c11d13c1a1a0e11a1a0e1d0e0bd0b3e16a111e3c1feffafa1a1a0e1d0b0b0e7a5e1d0010e33e203a3a003a3a0fadfa07fe2e0ddddd0d07fed0efadfa03a3a007fedd07fedfafad99fed00dd001e3a0007fe07fe0ad0ad07fe07fed6addfafa66dfa6ad23feddfedcfe7afed2d2e0d00d007fe0d0dfafa0d00d0066fe0011af002d0054fed00d1d1d1e1a03a3a07a117ad1d0e3cd1e1a200dd111d1f0123f02010d0d3ad3ad007fedd07fedfafad1fdf010ddfedcfe13e011af123f2e0111e00e3a7e1d012e00e1d007a7a0e07a0e1d0e1d113c3c2efad1a1ad0023fe112e0d1007a7a2efad14efa2000e1a7e041e02e3a4dd41efa42fe066fe1e01e4f01004403a3a003a3a2e12e0d11ddfafa011e0bd112e1ad001a0d00d04e12e01001005a5ad03a3a4a4ad3a004a10a10a14a16a121216a142feddfedcfe0e053fed11d111a0e1d0e0bd3a7e1dd11d01000e1d0b0b0e7a7e166fe10e0d110e0331eea1dffac41e21dcf1e320e34ecb0a0a1eea60e26a221b9f66224e32eea001ddf1e24e30aeaea8eaea0e2de01ebc03ee0dbfebe01bef00e12fe8e058fe6e0412fe12fedacac2e43e01b8f00a0d050e02ecbd12fe1e4ac3e44e0440e03ecb1e00a0a1e01663e44e00e4221ddf3e44e00a44544ce0,0xa5254f246f51e34e0b8fec0fe0d0e5a7a7add0d7a1e5a7add7a1e5ad00dde5a7a0d1e32e03cfe011bf004a1e5a0e17a7ad11d7a03317a112e1ad000b0b111e32e01e0b4e12e01d4f00125f10e07a0051fe07a7a252f1244f17a7a23bf11e3232f1205f204f1e01e8f10e01e7a11bf125f10e7a1e34e03e0b0e7a1e32e00e7a4e0ba006e7a0e01e7a1e31e02e3ababa02ee7ad1e7a15c5c14e7a2e1ad3a3a1a1e7a51fe3a4e12e3a1d3f3a3a89fe13a3a5a7a3cfe6e7a23af11e5c231f1203f202f1e3a1e7f10e3aaa89fe12e0111e00e7a6e12e00e13cfe05e12e00e3ad000e3ade7a0a0a1e7a100fe00fe14e7a2e1ad1ad1a1e7ad7a6e1d1d1dafe11a5a5a0a2e7a4e0a6a0e0a20e0ad0e0a00e0a2b0a0aaa0a0a17a111a0e1d0b0b5e7a0a4e1201f11f5f1a1a0e1d0b0b0e7a5e1d001d1a1ad117e7a3e0a3e7a22e0a6a0e0a5e7a02e0ad0e0a1e7a100fe00fe12e7a0e0a0e7a0e0a1e7a100fe00fe1dddd1e7ad7a7a2e0a0e7a0e0a4e1d1d11caf136fe1e7a5e1011d17a7a110e1a5e11d2f0e1d7a16e7a0a117a3e1200f11f4f136fe0e11e2a3e6a0e3c3e9d11dd3c3c0e6a995c5c32111a3c3c0e6a22fafa1a330e5c0e6a4a0e6a0a3e6ad6a0efa0e6a1e3c2e3d33d31e16a0e3c0e1fafa31223223e3c0e1d3c0e1a03a3a4e1d001e1a2e124e1d311d5c3e11e3c6a111ffffafa0e1a2e21e2a3c5e6a3e9d11dd6a2e3c1e,0xe1a6e0d1007a7a6efa220e023e00e21e02e3a4257f24af41e20fbf0d3e022dd01e1a002e0b7a112e1a21e0be5fe200e1ad401e2f410260f0b0b2afe2afe0e0b41a249f2e1ae0fe77fe1a0e61a1a6e061a1a23fe1a1a224e00e151fe06e13e3a003a3a4e00e4a7e12e00e10e0be7ad1e7a03311e7a1331d000b4e12e01cef0052fe1005e7a23ff11e39dfe1215f207f1e01eef10e0aa52fe101ee7a51fe7a7a151fd7a7a0e17a7ad11d7a03317a117a1331d00d4e12e01cdf0087fe100d7a0d11e32e0d0d02e7a9efe1248f17a7a23ef11e39cfe1214f206f1e01edf10e03efe87fe1163fddd0e7a1e35e07a7a007a3e0ba0e01e7ad12e32e07a223e03e7a0e01e7a1e33e0babaaaaad000e13e0111e00e4a7e12e00e10e03e12e07a220e0aa112e7ad017a4e1011d17ad1211e3fe11a17a5e126ff11ccf0e125ff018e7a2113e7a0a0a4e1213f00100e1011d0015e30e1d330e7a3e10e300130e1a30e1a2e30e5b3e16a112e3212f000e1a2e26e3c110e00e1a4e3111e03e11e01e1a3e00e3a3e12e36a113e02e26e00e1d000e7a7e11e01100112e00e3a7e1dffe013e00e12113e023fe112e0d3e041e02e3a4255f247f41e33e0441e07a7a00d15efa1a220e012afd007a0e0d0e0d0e17a0e13c0e1d3efad02001f9f01a1e14e0111e00e3a7e154fe113e023fe11210f013e00e17e0b8fe2e07a110d330e3c1e01a223e02e3,0x5e7a1efa9e7a67fe3e7a295ffafa292f290f00287f5e7a281f0272ffafa2e03e7a1d5f006efe88fe00264f025df6e7a242f23df1efae1fe233f228f20bf1e0defe1e9f5e7a0e0aa6efe88fe12efa1e1a2e0111e00e3a3e12e3c6a11227f013e00e11e07a0e1d12efa1e1a2e0d11e0d13e04efa7a7a2e10efa3e1a5e11a1a0e15a5a10e5b3e16a112e3c226ffa12efa6a113efa6a0e1a0e1001e0b7a7a1e00e21e06e7a1e24e00e0b0e7a1e21e0221e01e3a222e02e7a1e00e7a1e31e01a1a2e00e1ad00259f3e05e7a2e1a6e06e7a2210e7a3e120e1263f0b0b5e7a0a0a4e1225f441a1a111e0b4e1d000e1ad0e124ef0e17a7a2b2b117e7a3e1022d17a1e27a7a3e120e1262f7a12e7a2b7e1224f44123e1d212e21a0e1220e15a5a10e5b3e12e26a119afe661a1a0e1d020e7a5e1d00221e11e3211d13e21e0b2e10e2001a1a1e11a1a1e11e20e15a0b0b0e5b3e16a112e2222f6612e34e3c1e1dd002200e29ffe280f0e20261f025cf0e2ffe25af04258f24cf41e299fe0076fe0e022d020e7a227a112d223c3c220e1a0e0114e023e021e02e3a41a24bf2e1a221f01a5e02e0b7a7a00d100d1a1a3c3c1efa0e1ad0e01f8f0e023fe11e07af]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 1608 [0x1245740d012345732d012345732d99012345080171d23457990171d234508b98901234508789012357789012345088901182357a88901234508890123449508b8890123450889009123450828890123450889008123450848890123478960123478901234585088969012345080cb12346890cb12347890123488d7a1d0123457a1d890123450801234303f570062f123457b7d0123457b7d89012345088dd012345704d890123450801e3e23457aa8901234508a8f901234508f9012344950848f9012347f96012347caf9123457f912345857f90123458508f9890134570123c5d5601234c5d570e7d12345701f7d2345788012345701285d346e3d012356e3d0123457012f2d456a8012eb34508012eb344950821d02345621d012345703c2345603c12345748012eb3476012eb347ca12eb345712eb345857012eb3458508b98801234508788012357788012345088801182357a88801234508880123449508b8880123450888009123450828880123450888008123450848880123478860123478801234585088801eb345710e012345701234b3d578801234b3d508ba012456ba0123457ba8801245788012b4d45792e012345789012345789880134572b01234572b88012345080161d23457880161d2345083801250d34508b938012345087ad3801234508380175d23450873801235773801234508380123468d508,0x1f8234585087012358571b0123458508011a23458508fa0123457fa0123458508039123457039123458508a801235857b801234585080091234585082801234585086a012345850801210d3458508008123458508601234587ca012358576901250d4577690123577690123450869011823571b69012457a86901234508690123449508b86901245728690123450869008123450848690123476960123476901234585080fc12346690fc123476901234bfd73cd012345701234e5d5729d0123457ec0123457018bd23457b99901245779901235779901234508990118235799011a2457a8990123450899012344950899009124572899012345089900812345084899012347996012347990123458508c6e012345701234d6d579901234d6d50869990]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1574) (nx := stop_x_7) (dH stop_P 669 6459 [0x80e0d0e061fe32e02b3f0e023e09e301ee08112e1a11ee04a0e00a0e0d32e0d0e027e05e601ee01e1cfe1e60cee05a2e04a2e05e1cfe4e63e020e023fe1e0de3051f11051f1e328ee04e603a3a3e31a31a2e0dd0d0efe1efa1e0b0efe1ad2e1add00d1a0d00d00efe0d1e32e01a00128f1e01e3a000efe0efe0a1a0ad0efe0efe6a1a1e36a1a42fe217f1e023fe1a2e07a1a2128f01ee00efe0d0d0e3d34e0e8fe6e05dd51e37e020e8fe03a3a05e22e0d44d43e21e3a00e20a0e24a8e21e097fe00ee2d21e0d00d040d1e32e07a2e202e25e05dd51e307ee040d0d330e21e07afee8fe0d6e03e7a3e15e03e1a7e0111e06e7a2e36a110e03e5c5e00e17a3e17a13c1a1a0e11a1a0e15a5a15e7a0a0a0e16a112e3c22ef661a1a0e10e7a2e1d001e1a2e18110a118110a1105e3a2e041e06e7a1e33e044001e7ad13e30e0b222e0d11e0dd9e00e7a1e31e03a3a6e0ba1e06e7a1e34e03e3a2e0baba07a7a2e01efa07a7a01fafa1291f00288f0285f00282f00e12e0dbfe00bbfe100266f025ef07a7a4a4a25bf7a00243f11efae2fe122df22bf20df20cf00661f6f01f3f10e058febbfe107a7a2e10e7ad1d2e1510a1510a11e7a2e1001e7a117a3e140e1265f015e7a0a110a114a3e122cf22af10e61100e10e7a4e17a7a1a222e15110a115110a111e067fe115efa7a7a2001a4e0111e02e7ad113e0d7e19bfe013e00e1,0xe3bd0e3b2e0fd06ffe014411e3bddd220222a9f0d01e3b2cef12c7f0e22c4f0e12bdf227bfe44d5e6ebfe662e3662e341136a331e60e11a223e32e5c5dd53ebfe1e66e3232d3d2e31e6ebfe2e61e35dd53d1e64e3666e3ea1136a331e60e11a2236a6a1e3223e3dd2e6002e62e3f9e0402d8f02cdf600e21e02bcf2bbf00e24e02e3a5dd5d6d3e62e3f3e0d0d1e020242fe099fe2e0d1afe0e0662e3f4e05dd52e6dbe0d43e0402d7f02ccf600e61e0e9fe1a002aef20023fe1a1e097fe43e01e37e01e3b1e31e02e3ce012cf005e3b2cbf2e35b5b4e02b9f0e02adf14ee01e37e03bdd3b1e31aee01e3b0e02d6f0e02caf2e35a5a4e02b8f0e02acfbe01e3a9e33e0d254f6ffedd3b000e58e01e50e01e3b2c9f330eec1e02b7f02abf00e59e305ee051151e318ee0d7e09e3be05e3b1e312ee03e0ad2e3664e0d0e023e0ae3b6e32e0a6a16e3b0e0a0e27fe0e0a0e27fe2e81e3b22e0ad0e0a1e27fe1331d00d3b3b00d01e50e27fe0e0a0e27fe3e10e50010109e33e0d2b2f2a9fdd27fede01e53e02c6f0e3a0fe31e02b5f02a8f00e503a3a3e0dd0d0cfe03a3a00cfedd0cfed00d0d00d00cfe0d2e0268f08afe3e36a36a3006a36a36a00ee36a6a336a6a01ee62e38111a6a1e36a6a2e612ee36a6a332e6a5e6336a6a336a6a6e301ee00cfedd0cfe10ee00cfe0e0d3e02b4f0e02a7f07ee33e69e301ee08dd81e314ee,0xe14a0e120e1d1ce421e4327f447e10e411e501ee62e7324f0031cf05030ff00e63e03a3a052d25e602d01e501ee63e21e3a00e2d0e255de60323f0031bf04030ef05e6269f2e21e00e3a0e24a0e20a0e2de61e00e254fe0e21e501ee62e73a3a05dd55e60322f0031af05030df05e6d0d01e501ee63e71e3a0055d4d455de6001e3a00550a40a455de61e0321f00319f04030cf05e61f9f1a005ffe40023fe1a0053fe4003e5d2e54a2e55b2e9ad9a02ee51e9ad0d2e0d0d6e50dee0dbe03e7dd1e04a4a1e05a2e7dce7551151e7d0d2e0d0d5e030bf0dee0dbe006ee54a0dee55e8ce502ee01e5d3e50008ee84a4a08ee5d02ee5411d4d01ee81e3a2e05e14a0e0d2e00a0a1e04a0e10a0e14a0e1ec0e1d4e8d12e0411d15d0d00d0d2e5d01e107e12e511440335e82f6f3e30e65e3b6a331e60e11a224e36e82f5f82f1f4e30a31e80e3de01e62eef11ee02d2f602e64e02c0f0e02b0f7e01e63b3b55d5d0e051e00a04a3e05e81e3b308f2fdf3b2edf5e06e51e00a0a1e02d1f100e61e02bff444e06e82ecf5eafe1e00e50e01cfe1cfe013e3bbe64e3b3e63e3b5e62e6f01e3b00ee01e3bbe02d0f602e64e05e3b2bef0e02aff3e0d0e3b2fcf3b3b2e1f3b2ddf14414e3b0e0a2d3f4a2cff12c8f0efc2c5f0e11a221a442e3b2fcfd332f1fd00eafe550254fd0e040a2b2f1dd40011e3b2fcf3b32f5f3d0d02ecf0dddd1,0x100d112112e455348f55344f5342f513e54a550a0a3e84e43b2e5441e84e4255f400e50a44d444e547e8d5e40e5347fd4400e513e5d41e5221e54a550a0a3e84e43b02ee51e35e500ee04a2e5340f5ce9a33df0e0339f14ee0be75dd51e34e0341f17ee04a4a1e033ff33efce733cf0e0338fbe00dee55e80fee505ee04a1e01e5d3e5007e80bee5428fe4d4dde83b554a06ee54e08e84255f4dd3e5d000e45e30e01e526ff442e03b3b04a550a0a6e833bf0337f0e0de351151e32bee02dcf0e01e501ee62e755050a0a55e60d00d050a0a05e626ef0c1fe0ae506ee80fee51e0a1e51e0a4e85e5d551e0a1e51e0a8e814401e501ee62e70e0b001e49e6001e500550a40a455de61e0d00d040d05e61a044007a1a0024001e501ee63e24a4a1e25a5a1e20a0e2555e6d225e62e202e29e61e0d00d040d05e67a2e202e23e005ee65e3b1e30cee0de3b61fe332e64e07afe0e023e05e5abe62e5336f332f55e5a1e650313f3e34a0e5a2e026cf08bfe0ae75505e60326f0031ff05e626bf0bffe01e56e6550a50a00a502e59e807ee51e0a4e85e531ef551e0a8e814404e504ee80a0a550a0a550a0a550e0a1e501ee62e75505335f330f55e60325f0031df050312f05e626af0135f014a0e5d0e50a0e14a0e1fc0e1d16e432df1e4328f441e1314f1e10e410e54e1d113e50a11d443e52e11e54e14a0e5d2e5221e5d0e10a0,0x23fe1a0e01e17e01e6b13315e0371fce08cfe004e6b0e01e335ef3e0d0fe0e01eef08ee0318f0e01e17e06b116b13311dee0366f0e04a0e01e335df3e072fe0e01edf1e0320f0e01e3a2e04e12e0363f10e0d11d16b2e14e0369f007e6b1e03e6b0a0a4e10e01010e53e013d4e35e00e3a3e12e32e031312e30e5b3e10e02e30e0221be60e5a6b6bdd0d6b1e5a6bdd6b1e5ad00d01ee5a6b0d1e32e0270f013bf004a1e5a1e17e06b116b133120ee0364f0e06b0e01e335bf3e0354f0e034ff04a3e0be6bbe05e6b15c5c10cee05a005e6b0e01e5c35af3e0353f0e034ef1e001ee6b0a0a0e1cfe2e81e6b0a0a1e1cfe1881d00d1e6bd00a0a0e1cfe3e10e50010105a5a0a2e6b4e0a6a10e80e0a3b0a0ad0e0a20e0a0e51e011cfe5e0d006b6b4e04e10e010152e00e3a5e1d01d1d13e54e04e0a2e022e06a2e109ee022e0d2e0a188119ee03e6a1e603ee08111a661e6a9e04a0e00a1e6a7e0d0e0212ee00e2a001e6a02ee60e73a3a08111a6a6e60d00d01e11e63e010105a5a1e6a4a4a1e6a4a0e6a0a3e6a0e3d0e6a20e6a0e63e0165e0d0e0d03e100e13e01012e00e3a5e10e3d1d13e65e04c1a4c1a01ee0d1ad2e1a15ee04a0e00a0e0d6a1e0669e023fe03ee0d0e0d07e14e0112e00e3a3e1d11660e18dfe0100d1123fe111e05e207ee0d0a1e04a4a6e25e0ae22e00e21aee0d0e0d07e11e0115e00e3a7e1dffe0,0xd00d026fe0d1e32e01a0221e01e3a0026fe26fe0a1a0ad26fe26fe5e3cdd1e0d1a0e01e3c1e21a30e00e1a0e6a9e326fe0d333e00e1a6e08111a1e31e6a5e02e203a3a3e3d1e22e0d44d41e2d0e21e3a00e20a0e24a5e298fe2e21e0d04ee21e0d00d040d0381f1e22e07a2e202e2001a25e02111a1e31e6a0e00e1a0e6a01ee340d0d22e03c0e1a5e06b6b5e8161e160e15a5a16e6b6a112e6331a220e10e6b2e1d88001e8182e10e8001e80a11de01e608ee0370f2e04a2e04e63e018cf0e01f3f4e02e16b6b551510e05004a2e00a1e05e81e6b1157e036ff005e50a0a1e04e80e04413e06e81511e050e10e50e03e6b6e04e64e6b3e63e6b1e6378f2e01e6b00ee01e6b3e036ef006e6b4e61e04e6b0e055fe0e0defe1e010e6b3e150e136df6b13e6b0a116b6b3e13b11a220e10e6b4e1dd10e01152e1d110110110a111e6b3e1011d10e6b116b6b3e150e136cf6b12e6b011211011d7e13b1356f221e14e611660e1660e15a5a10e5b3e12e66a11331a220e10010e3a5e1d613e62e1d11011011211611e612e60554e12e62e164e15a5a10e5b3e16a112e6331a2210112110116a1e11e0d30fe0e02e6edfe5e036bf002ffe2ffe1e0ecfe051e62e020e076fe2e02e3a5115d1d3e6edfe3e0351f0d023fe076fe3e0202000e60e066edfe4e051152e6dbe034df40036af002afe2afe1e0367f051e62e020e01a0e0221e,0x4e1c3e63e1c1e63adf2e61e1c4e07e61e1cbe060039af006e65e1c393f0e0388f03ee03e6a3e62e08111a3e61e6abe02e6a09ee01e64e6a387f2e00e11cfc111e1a6e14e1c0a0a2e1398f551e1a114e2a2efc6a11d001a1a1e100110a11d110112e2afcfc1e16a1e1011d11c21220e1228e11e1cd113e205e1397f5513e20e2a3e9d11d49fe25b5b32111a3a8f2663a6f1a4e6ad11d2e6a1e33a4f333a2f32e166312232e6ad115a7e6a0e61e6a0e24e6a98fe1e6a0e2d23e022d2200e20e0224e05039df022e02e25e02e3a81126a221e60e1a5e01e2d01e21a62e00e1ad0e1a4e08111a2e66a1a1a221e00e1a8e05039cf0e1a396f000e60e1a00e1a0e038cf1a1e0d43e03e1c9e01e1c1e3d11e01e1c4e38e070fe002e1c1e37e0392f0e0385f12ee01d1e39e01c111c1e3d11e016ee31e1c0e039bf1e37e0391f0e0effebe01e3a6e36a1332e15e02111a11c311c1c9e14e084e12e0390f0eefe0e09e3be04e1c2e1a09ee06e1c2e3d2e062e0d0e023e07e1c4e0a01eeec2e02e0ad0e0a0e39fe2e81e1c22e0ad0e0a1e39fe1eecd00d1c1c00d0882eec2e0a2e32e01014e02e6a0e30e6a1e15e02110e1a31de31e84e32e038bf0382f04ee0059f111a18ee0381f0e07e6a1e32e0332e6a4e61e05e68e0dd4e62e08dd85e6d12ee00a0e0884e63e020e038cf7e03a3a05e3c2e0dd0d26fe1efa1e0b21a21a2e3c22001a0,0xe1a3b8f0e1a31a1a6a1a1a31a1a6a1a1a222e9bd1e9b02e31e9bd2e3d00d1e9b6e3371f5e371fe334e9b3e31e035ef0e316cf0e39dfe05ee34e5a0e39b9bd11d9b02e39b119bd2e3d00d1bee33d1f0e34a3e31e035df0e391fe0e39cfe14e5b1e9bce36a19911d19b002111a19b139b9bae1883d8f332e9b6eec3e9b0a0a0e10e30013130e10e5a9b9bdd0d9b1e5a9bdd9b1e5ad00dde5a9b0d1e32e0271f0140f05b5b1e5a0e19b9bd11d9b02e39b111a6a2e3d001a1bee36a6a336a6a3e30e06a6a336a6a330e6a4e5b02ee9bd1e9b6a2e35e9b6a2e3d3a3a1a08ee30e5a5e9b3e30e3a6a6a336a6a336a6a1e301ee9b0a0a1e9b6a2eec5e9b6a2eecd881a9b9b33d31e1ecec0e6a1188313135a5a1e0a4a4a2e0a2e6ad0a0e80e0ad0e0a20e0a0e84e34e0a08ee302e3d0e0a1e5afed6e322e3d2e0ad2e3d88d1aee300ee67e38dd8d6e611ee34a0e30a0e361fe5e32e6ad0e320cee34cdd4cddd6e321a21a3d3e3d24c4cd1a11ee34a0e30a0e35dfe7e3d30e4c0e36a09ee34d44d4be30a0e24a8e21e12fed02ee2d0e210ee36e1c3b3f9e1c3a9f661a1e1c3a3f32e166313134e1c5e6a0e62e6a38af1a1a3e4b1e3d2e6ad6e6ad4e6a2e1c01ee01e63aef18e01e601ee067e0395f0e059fe7e01e6d11c1c881813e00a050e02e1cd15e61c2e811888e13e1c1e00a111e82e0394f444e04e66a2e82214e00a01e800ee0,0x3d2e100366f100dd0d1e4a0331dd9efe192fe1dd4ad1e4a1331d00d2e4a00e4a3e1341f030bf0010104e4ad2e2a2e0d0d02e4a9e301ee01e0a1e36e04a4ade05e4a9e0d12ee05e9b00e5b10ee06e9b2e33e5b4e0331e6a1e31e606e60e73a3a03eef6e603e9f003e5f02e63e010103dff03d7f03a3a4a4a3d4f3a1e06e63c4f10fe56fe13bbf10fee2fe10e61e2ad2e69b9b88182e1880a1880a13e9b4e69b2e8118167e13def2a2a5e9b0a110a114a1e11e63c3f44114e2a6a11333e8222e10e8331e86a112e9b8e64e9b3e63e9b3edf6e65e9b3e4f02e63e03e9b272f08efe03ddf03d6f4e9b1e06e65e9b3c2fcc74fe93bafcce1fe90e601ee08111a05ee06e6a3cdf1104e6a3c0f2e6a6602ee0dbe061fe1e6a0e2a9b1fc12e1a5e13dcf2a2a4a4a6e2a3c8f551e1a114e2a6a112efcd001a1a2e16a113113116a118e2a9911d19b10e20e10e27e13dbf2a2a2e9b3113e26a5e13c7f5513e20e2a3e9d11d4afe35b5b32111a3ebf2663eaf1a33e8f333e3f32e166312236e6a3cbf113c6f2e6a3bff4e6a0e2d09e6a0e66a6a1e38e6a5dfe1e6a00661e0d220e60e23e7f3e2f0e20e03daf03d5f0e2ffe3d3f053d2f3caf5001e63bef202fe4e23320e9b2281126a221e60e1a0e01106a6a1e2331e200661e0d2e1a0e603a3a08111a6a1a1a3e60e1a3e6f3e1f0e6001a1a0103d9f01a0e2afe1a1a51a3c9f0e1a1e63bdf,0x40f1a438f436f1a41af40ff1ade2bd6ad1a18fe18fe66d1a6a1add01a0d407f1a0e0a1e2b3fbf2e2b1a18fe18fe1a372f343f310f2defe3fe1a1d8fc5fe3dfe0e2b01d8f6e2bd2b0a2b0e0a18fe0a0a1ad0a0ad0a2bf2fe6e0a2b2b11437f40ef1e2bacacd1e0a1e2bd1d0eecd1d00406f112b3faf2b2b0a0a2b2b345f315f11acac2b2b2e0a6e2a1e4a1e0ad0a100fe00fe11e4ad0a23e0a100fe00fe1435f421f419f4ffe1e4a3f9f0e4a3e1344f342f314f12ddf11d7f17ffe3e4a35fe9e0ad2e0a0e4a04e0a15b0e2a5a4e2a6a1ecec2e1611d13ffeec121211d11a13ffeecec11434f79fe7e144d2a2a4a4a0e2ad112110a112110e3ffe0a0a2e1d00133e15b0e2a5a5e2a2eec6a19911d143fe1ec21211d11a143fe10eec433f78fe1e2a2116a112116a5e1d00138e182e12ecad0d1e3a23d2f2d0ecfe0dd0eca2d2258f2dddd31fedd0420f0404fca3f8f0e5031fe31fe5500d0d2ecaddd0a0a20a0ad2d20e31fe0e0ad4ad1d0eecd12efe404f00d0d1d1d01e54e07e8dd0e021a21ad55d1e00e56e0dd1e00a0a1e04a550a0a0e5d88ecec2e82efe2e01e54e02e84e00a0a1e0dd000a0e54abe82257f2dd5531fe0e0f0fe000e56e02edad0d1e3a21a21a6d0367f0dddd0edadd21a2dd1ad2efedd404f00d1edadd40a0a1a0a0a4dd1a4a0a0ad1e2efe133131fed00da3f7f0e502efe2efe55001d40d4102e33d1f13,0x2e3bd00a2e3a80a0ad06e0a3b3b110e3b5e01e3bd1d0eecd0e145af0a0a44ff0a3b422f414f42cfdd406f3b3fff550a0a3b3b15316f511e51e3b5e4ad00a2e4a62e0ad11e00a02e0ad0ad0a1e81e4a45ef2e0a458f0a188143af00412f1e4a3fef0e4a3e10e50010103e4a6be0a0e4ad2e0a04e0a1e5004e2a6a19e8d14e82111a1883e18e0d11e00a0a1e04a110a0a4e8d0d3e05b0e2a5a5e2a2e86a13e8d14e81e2a0e80a0a1e86a16e82111a18181888e15111e80e100eecbd1eac6e2448f0ade2411f21ecb3fdf2ecb1e2373f442dff273f2e2aecb35fe0a9e2d0e203e2023eac2ecbdcb0aac0e0a20a0ad40a0ad0aac3e0af2fe0e0aacac11439f410fcb3fcf440a0aacac44111ecb2b2bf2fe0eac2e0a1331d0042cf1100eac00ee2bd1e2b1a18fe18fe1a7e2b445f0e1a4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 := dS 1569 [0x34508008175d23450870081235770081234508008118235787d0082345787d008123450800882d2345700882d1234508a80081234508008123449508b800823457b800812345080080923457008091234508008110d34577be00812345080872f0812345088c01234578c008123450801234c3d570081234c3d50814d012345714d0081234508073d123457073d0812345082801234572800813457280081234508aa008123450812d012345712d008123450801ab234570081ab23450846d0081234508715d0123572815d0123450815d00812345083fe0123457cee0123457010a2f2345748701236481b01234748011a234748b801234748009123474828012347486a0123474801210d34748008123476012346b9601234776012367601234760123468d7601182361b60123476011a2347a86012347601234497b860123476009123472860123476a6012347601210d34760081234724d60123660123c86601234c8716d60123476012da3477b6012347601bb23477601235728601234508600812345080123c85616d01234577b012345701bb23457ca7012357ca011a234508cab801234508ca0091234508ca2801234508ca0081234508ca60123470124fd345701e1d23457064d123457ca064d123450801b9d23457ca01b9d234508012348a6012348a587012b5d3457012b5d3458508b8d012345850801f823457,0x1b00912457a800912345084cd0123457012345ad57b80091245723d012345721e012345701d2d234572801250d34508b92801234508280175d2345087280123577280123450828011823572887d02345728082d2345728082d1234508a8280123450828b80234572800923457019b234628019b234728019b234508280123478d791d01234570123470d57280123470d508011924560119234572801192457280126c4579cd012345753d01234572853d012345080d9123457280d91234508a86a012345086a01234495086a280134570123d4d5601234d4d57012a2d45600812345725d012345700ed12345707d01235607d0123457a801210d345088de0123457c2e01234570081250d34508b900812]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1574) (nx := stop_x_7) (dH stop_P 1136 6756 [0x1e17e01e4a1e31e04a15ee01e4a4e38e0485f0e0482fbe00fee9b5e0d1e9b00e30e81e30e6a5e9b6a0e30e6a1e30e6ad001a0fee302ee6bd0a4e031e05a009e6b02e6b1e01e36a1e05e6bd33dd2e022e0486f08ee00e6b9e000ee7ad1e7a0331a8e7a2e1ad001ade7a6a1a1e36a1add1e0d1a0e01e7ad1e7a3f3f0a1e32e07a0014bf001e7a214bf0e0ae7a1e35e00ace03f3f0a1e35e0f5fe0e02f5fe0e000eeaad1eaa1e2ceaa8e21e0d25eaace21eaad1eaa1e32e07a22eaa2e20e06eaa1e31e01eaa1e00a8e02eaa1e32e07af5fe0d5e0be5a2e0468f1e4a5e5a1e4a1e5a43ef00418f6e4a1e32e0275f0c8fe00e4a0a0a1e4a0e0a332e0a47cf6e2a02e0a46ff0a1e00a0a1e4a033145cf2e0a451f0a0dd00a0a1e4a133143df00f1fe6e4a0e0a0e4a3e1346f0317f0010100aee1c2e6a3e9467f1e1cecec3e6ad6a00e6a5e1cecec3e6ad1a20e6a43cf881a1e1c401f2e1c6a0eec1e6a2eec1188313132e1cd4e2a1e0a4e2a335e181146ef11cec1100fe00fe145bf111a11cec1100fe00fece1881e54e02e80a0a2e00a3e840a0a450f0a55416f000e51e05e53b3b04a550a0a6e8d0d03b3b0e00e502ee3bf3fe0a465f2e3b463f0e845ff83e3b3e04e3bd6add8866d86ad0e0a2e3b449f1e3b446f88441f43bf423f00415f413f2ddd2d407fd1e3b400f3b3b01e3b3e0f880363f00e5311f002e53e3b274f0149f0,0xbaaa2e1b00d0e0aa03f4f1e32e051fee4fe003efeba00e4fe0baba00be5a4b4f5a5ad3e5a0eaa04ee71e4a9e74a4a01ee002ee74a7f0e04a4f4e01e4a4e74a4a552a52a3e04a8f00a0d050e00eca9e71eba3e71ebaca5e01eca4abfca3e74a9f000e60eba00eba5e03e3a0e01ecad1b1b3e7ba6e02babadbaba0e00edabe73a3a2e7ba3e03e3a0e01eda1e7baba0e0da9e01eda4aafda7e71a0e020e04a5f1a1e0d43e04a4aae5a0e4a0e04a8f0a0add5e5ad0a0ad1e5ad00d4a4a0e5a1e4a1e32e0277f0c9fe00fee75e6b1e5ad0cee05a9e0d0a02e6bce720e04a5f6e0ce5a3e7ad1e7a3e5a7e7a2e1b001a7a7a0e5a1e7a1e32e07a0baba000e5ade7a5e5adba1e0d1a0e01e7a2ba0000eeaad1eaa1e21eaa3e5a6eaa5e5ad2e21e0d23eaa00ee2aaaa0e5a1eaa1e32e07a22eaa2e200ee02a2a88107ee05e0a03e0a2e057e0490f00e80e048ef7e048af0e0484f1e04e0a62e0a2e04e34e81131881e15e03e84e2a5e86a112e81e01a220e00e13ffe31331149ef495f5e1440e34a4a6e2ad0012e34e2a6a11220e148df6611a220e1221e3d11e30e2a43fe1310e349df494f7e2ad00131e13e31e18e2a48cf6611a2216a6a1e3223e31e0dd0e0493f0057e06ecad1d0e3d10493f3e0d0d02eca048ff22048bf00660e0489f220e0221e0dd5e0dd493f0e05eda13310d1e058e0d4002eda01a222e01a220486f1a1e0d43e,0x1062f533f3e5a52af1b77509f508f4a1d1d14a15ad1d91e7500f10e31e11e5a3a2f1177311b1b39cfe133d1330bee5a0e5b7d7cacadd0dca1e7badbacad0e1bd1b0519f0e0f6fe4fcfca03f8f03e2f772e0280f0baba004f5fca04ebf4e0f2e74dcf004d0f0baba0baba002ecadbaddcacaddd1b775a5ad7dbaf7fef6fe4fcf2e072febadd005a5ad04b9fbadddba00be75dd52e7d19ee04a4a1e0dd1e0d2e75a5e7d01ee03e7dd1e04a4a05ee755dba52e762fe3e0507f27ee07d7dadadd0dda1e7dadddadd77ddf6fe4fcf0e0d0dadadddddadadd1e7ddddd0e0da03f7f03e1f772e0e5fe00cbfe001edfd00dd004f4fda04eaf4dff6e74c9f004b5f004c3fd00dd000eda5e5ad00d0e32e027ef0cafe09e5a6e4adae4a5a4a4a1e5a04dbfd0dd1e5adddd1e5ad00d4a4a3f6f1e32e027df0152f04a6e5a4cff3e5a0e4a02ee5a004daf100dd00d100e4a1e5add4c7f14bcf1dd4a4ad1d0e4a1e5ad00d7e4a003f6f12e32e010102e4abe5a4cef3e5a0e4ade76bdd6b1e5ad20ee0dd1e04a4ace74b9f0e04c3f9e03e7dd1e04a4a005e5ad00ee755dd51e5ad0d2e0d0d0d12ee0dd00ee04c8f5e00e5a7a7add0d7a1e5a7adba7a2e1b00d7a03f5f1e32e027cf0baba00ce5ad2e5a4b4f0e5a2e7adddba7a7a5e5adba1e0dd2e051fe27cf3efeba005a4b4f1e5aaaaadd0daa1e5aaaaadddbaaaaa5e5ad5ad5adba1e0ddaad,0x73131303ee5a2e5b1e4ad91e7552f1d4b53ef1d4b535f1333d1f1d1335e5a1e7541f77538f52ff00510f3e5f772e0282f0cefe05e74cdf04c1f00e4ad77d0e4adddd0dd004dbfddd04a4ad171e4a0e02e4a1e74a4a551f1546f0e4a177152ef0050ff4a4a003fef4a4a1e12e010104a4a004e7f17e74ccf04c0f04a4a1e0d11e7552f10e4ad5529f1d5506f100366f1d11e04daf1d500f8fe04a02ee74a4a3e0d2e0d01e4a1e728ee01e73e4ad4a4a540f77537f52df0050ef1e4a3e4f772e03e4a281f073fe05e71e4ad4ad4a4a4cbf04bff00e4a1d00ee751151e5a536f11cee04a4a1e0dd7e7d0e0d02ee002ee7d0e74a4e7064f11064f53ff6e7522f2e7500f2e11e5a3e035df2e70110100bee5a0e5b2e4ad1e4a12c2c10e4a545f0e4a12c2c152cf51bf512f50df0e4a3f9f4e1348f12e1f11d9f180fe0e4a4e2f3e2a4def2a4d6f2a4caf2a4b6f2a1e4a545f1d13131535f1dd010d506f10e4a019efe1d10102a4c7f1d2a01545f4a4a3153ef131d2e10d529f101dd4ad1e4a11b1b12e4ad1e4a2e1b51afba50cfd10192fe107e1347f12e0f1babaaefed2a014bcf102a0e4a4e1f3e2a4ddf2a4d5f2eba0e4a1d0e5a99d11d063f1e5ad1ba11063f2e5a533f152bfba7750bf50af1e13e3f0e5a0e17731baba303ee5a0e5b4a1d1d14a15a533f1d91e7522f12e391fe1d1333e5ad5ad0e5a0e199d11d062fd2e5a1b1,0xe3a3e00bee75e3b1e5a0bee0ce3bae73a3a008e3a9e5abe3a6e2b2e1a0cee3abe2b5e5c8e3a07e3a9e5abe3acecb5e2be3a6e22e3a0e210ee3a1e9a59bf9a9a594f58ff0057df3e9f9a9a2e0285f016df059a9ad4a4a55d5d0d50be4af8fe3e4a558e9a7e51e5b593f105ee04a2e5d57e9ad0e0d17ee000ee9a0e11fe0e9a2e51e4b11559af6e9a588f2e9a576f2e11e5b3e035ef2e9a01101009ee5b0e5a4e7bd1e7b1e5bd11e7b2e5b592f158ef8b9a9a57cf57bf1e13e8f0e5b0e19a9a318b8b32e7b14b4b5b592f1dd1e9a588f12e316cf1d13301ee5b5a5e5bdd1e5b2e0cd1e0cd2e5b1e0c592f3e5b58df8b9a9a57af0b2e0c14b4b5bd1d8b1e9a576f10e31e11e5b3a4f119a9a318b8b39dfe133d13309ee5b0e5a2ecad1eca1e9a1ecad0e8bd8b0583f0e0575f574f1eca3e7f9a9a2e09ffe0a1fea1fe005ecaddd8b9a9a5b5bd9ada1feda575f574f2e0d0fea1fedd0003eeca62fe5ecadd1eca01ee52e9ad04ee04a2e5d2e5d2e9a5b5e9ada00d2e0d13ee03e5d2e54a4a6e9a01ee52e9aca3e0579f25ee02edad1eda1e9a1edadd9a9ad0b575f574f0e0d05edadd1e9ad0bcadd0e01eda3e6f9a9a2e00b0093fe001eef0b00dd000deedaf7fedada2e4af8fe1e4a1e5a1e4a1e5a62fe00f7fe0e4a1e32e051fe03efe001ee5a0e4a1e5a1e4a562f1e4a557f2e5a1e4a542f2e5a530f77511f1e11e5a3a3f117,0x2e61221a6a6a01d0e6a0b0b1e677d2e1a662e0b8111a6a1a1a2e64e0b51ad0e40e21e60e0b4fff61a1dbf1a1a5b4f11a1a0d01e505ee67eca4e63e21eca62fe2eca5e61e2005a5a200eecad227e6221e00e254fe0e2ba0b0b49e2d7e22e0b0e42e1a0e6ba575f0b0bf6feba4493f404f45e281fe1a1a441ade22e63e260b0bba6d0e4d42e6003e60e45501e44e6574f4fcfedfe662e3f0076fe440d020eda3e4d222e61e02d0dd01e1a002e0b08fe112e1a76fe1e0b4fbf005b3f401eaf410d0b0bdada0e0b51ad2e1ae0fe77fe1a3e0449e301ee01e41e3ae0403f9e0286fae04a4a1e0d0a6e38e060e027e04d44e02e433d441e02e41e0d46e0da0e4d0e41a223e400e40e053fe41e03a3a003a3a2e12e0d11d41ebb004a4ad0e3a5a5ad04a10a10a14a16a166d0ebbd6ad1211e097fe443a3a02e4bbbb11e42e0216329f640573f004faf01492f0402f3e134df0e02e2f01eaf23fe11e2f1044affe000e4dada44d03e46644d1a2e4004d1e401e460e43a3a02e4bbbb1442e0572f4f9f1e41a1a44b1fe401eaf4105a6f41e01e1a4e013fe1ad2e1a01a7e0d42e050d0d1a1a660e1a5cfe00e9fe1a1a23fe1a0e003ee706ee0f8fe7e77e3a003a3a1e07e74a4a551512e01e3a0e04e70eba3e062fe000eca2e74e3a0e24e06ecad1b1b3e7ba6e03e3a0e03e7ba0e05eda1e7baba9e0f7fe000eda2e73e3a003a3a003a3a0e,0x441ad0d99d9a02e465d1f7e60d2d024e49a9a71e41e65d1f0e23e45b5b31e42e26a6a2e457bf50af1a21a221a1a443d020eda2e40e26e602d070b0b71e6d02ee60e70e0b7721a21a65d1f223e62e0b81a5caf1a5c7f4e6226e69957af0b0b509f78494f78fe81e63a6f2e61a02201a1a5b5f5a8f1a0b0b1e61e0b21a21ad5e2662e0b21a252e20e65e0b8111a6a1a1a4e29e60e0b508f21a1a221a1a221a1a3131e514ee21e0b0e42e1ad2d21e0579f00507f050f0fe08e21a1a4405e42e71e40eda0e02e41e7448e01e46e71eda3e57e01e1a3e05eda2e72e0b0eda2e7d002e5ae0deda0a0a0eda2e82eda1e0a2e1a0e42eda506fdada0e0a4e155eafe1441a2eda3e0a6a10e80e0aca0a0a0e500e0ad0e0a0e42e1a1e44eda0a0a3e1a41e0b505f4405f41a1a441a2eda2e1ad441e50e41a404eda3e0a3eda32e0a6a16eda0e0a0eda0e0a0eda2e81eda1e50eda0e0a0eda448810e42eda504f2ad2e0a07e1552e4f144b0fe1eda442441a2e40eda4e4d1e45eda0a44da0e48811e4da503fd4404b2fe1445a7f1e2a3e6a02ee6779a9a71e4660e6a2e61578f9a9a502f71e16a6e61221a770e9a0e6a4a0e6a0a2e6a00ee600e6ad0e6a4e40e1ad63e49a9a71e41e66a6a2e4577f501f1a641a1a441a0551e40e1ace604d01e2a61e6a04ee61e0b2111a6a6e6770e9a0e6a4a0e6a0a3e6a0e21e7576f9a9a500f71e1660e6a,0xa2e50a0e54a3e8be45512f5419f1225dff1e53e2ca6e4257f42e05e601ee021151e208ee00e2005a2e04a4e00a0e0554e68e01e27a1e09e301ee02d251e30aee00e27e04a0e00a0e0d3300ee67a00e24e01eda0e60edace75d2f1a1a01e1a00e1a0e05eda2e66a1a1a0e03e9a0e022de0dada5e8775daf2e1a0e65eda6a1a1a3e60e1ada511f61a1dcf1a1a3131eda1e8d880e63e1a0e80a41e80a1a881a84e0da4e58e7ba1e03e51e06e51e6baba0e03e502ee0be755003e65bff2e60e01e5006e65bff61e057df00510f05e6288f044001f3f5baf005b1f4001e51e6dada5544544550a4550a44d500e55e82eda0e40e847e50a440a444e8440e550ff50412f0e014401e56e80e40e50edacaca441eda0e4367f506eda4e64eda3e65eda3e65bef3e6beda6e65bef63eda2e51eda50ef05e62e6f03eda287f04400defe5b9f005b0f40009ee77eda1e72206ee002ee756e00eda0e02e42e22e45eda3e2ae01e46e71e52e023ee78eda2e75c0f0e02eda0dee06e73eda2e1a5c0f022e00eda2e75cef000e60e1a1e05eda2e1a222e03eda00ee041eda2e1a1e44eda0e0a3e1a21e0b50df44ffe41a1a441a2eda2e1a5ccf44660e45e51eda0e41a401eda441e22e40eda2e40e21e41eda1e50a441eda1e21e4da50cfd22020f8f1447bfe79a9a3e7d02ee6779a9a71e43e65c4f60e2757cf9a9a50bf74495f79fe43eaf6e61a,0xe02200e20e0426f001e200ca0e051ff0050d00e22e02e25e02e3a22fe2d2d22330e203e21e054fe0203a3a003a3a2e12e0d11d40fe1efa03a3a021140fe2e2005bbf004a4ad0e3a5a5ad040fe40fe0a10a140fe40fe6a11e26a123fe11e042fe20ef7a16632ef23e0587f00521f01499f0425f3e1351f0e02e8f01200e2000e2dd002200e20cacad5d0d5d42df51e276fe0099fe1e21e0586f520f498f424f375f2e7f1e2022d022d3a2240fe112d0e2d0e25bbf23e03e24e41e0b51bf5421f1e54a550a0a0e55e3f1a1a0efc3e45e1f113e52e1ad44003e41a40e0dada5dada444e522e8be40e551afd2201e5da444a550a0a0e55e2f880e23e45e0f112e5de22e1b583f00519f050420f00eee28e63e23e65d0f2661e501ee62e755050a0a55e60582f00518f050a0a05e628df0173f0ae506ee80fee51e0a1e51e0a4e85e5517f551e0a1e51e0a8e814401e501ee62e75505dd57e60581f00516f05041df05e628cf094fe01e505ee67eda2e6223e6deda5e6221e61edaf7fe2eda5e61a0220023fe1a0053fe4009e301ee05dd51e34e0580f04ee028bfae04a0e00a0e0de67afe0e027e05e601ee051151e63e04a2e05a0e04a0e00a0e0de623fe0e021e057ff04ee01f8f5e0ae75505e6057ef00514f05e628af2201e56e655220a00a502e59e807ee51e0a4e85e5513f551e0a8e812204e505ee80e20a0a550a0a550e0,0xe70eca6e72e23e75e2ae02eca1e21eca5fcf223e720e53e000eecad1eca1e22eca8e253e21ecad2eca0e22e3a1e23a3a5aca26eca5fbf2e25b2e2da221e3a0e25e8f0e2deca0a0a1eca05ee21eca529f2a6e1552ecf1e25a5a22eca4e0ad2e262e2da2e200e2d0e24eca3e0a3eca22e0a6a16eca0e0a0eca0e0a0eca2e82eca2e0a0eca0e0a3eea1e41eca528f2ad2e0a01ca0e0a4e1552ebf12282fe0eca3eea3e40eca5e21e4ca527f4042df4442bf2102fd2a26eca3e25faf0e25f9f23e45f5f112d03fe03fe44fe603fe03fed6dd6d44fe203fe03fe6a26a26a2666a203fe03fed2d244fe2665bcf1e25a3f58cf03fe03fe526f4b2f44fe49cf42af44fe377f662eaf6a226a28ef220fcf1e2a220e03fe6a6a226a6a226a6a01ee60e20e9a6a6a226a6a222e6a5e60bee21158bf9a9a525f71e16a1e26a6a2e66a1e26a6a2e2ba03fe03fe4403fe03feba6d44d4de2d2e268e21b1b58af03fe03fe524fba449bf429f4376f662e9f5e2101f2dd1e2d03fe1e244fe0e2d0e25bcf224e65f4f0e25e7f0e279a9a401ee65e272e24e63e27589f9a9a523f7449af428f45e61e2100f25a5a1e25b5b1e280e2d0e2f9fe22662e230e25e6f0e21e2a01ee603ee21588f9a9a522f71e15e61e25a5a1e24a4a1e250e20a0e2f9fe22662e200e2d0e29e301ee02d222fe1e2ae0427fae00e21e04a2e05a0e050e00a5e38e07a00e27,0x21e00e2ae06eca6a225e72e9a1e21a1a3e0caca5e877619f220e60e2ca530f23a9f2103f5a5a26eca6a223e60e231121eca5e82eea3d2f800e20a21e80e28e59e71eba3e59e06e5606f1b1b3e6ba0e03e56e02e60eca5e755008e65bff6058ff0052ff05e62eef0291f04400616f0611f0554a4a60df500605f6600f7e65bff62e018cf45f3f5eff001e51e6caca554450e4d50550a4550a40e51e83e52eca0e40e81e4552ef5043af552edf00615f045e50a440a440e5604f140e61e40e01101e58e8221e4ecfe5022dada443ecabe64eca3e65eca8e65bef67eca52df01e6378f2e63eca290f04400614f0610f6eca603f65fff7e65bef65eca2e055fe45f2f5eef009e707ee0de707ee05e23e75e24eca15ee713ee09eca5fef3e75c0f0552e06e74eca4e75c0f00e20eca5e7bababe06eca602f221e70e1a2e51e040eca3eea1e4ca52cf4435f26afe613fca23eca0e21eca601f220efc3e45f7f1121eca3e24e4258f400e579a9a3e7d02ee67758ef9a9a52bf7449ef434f43ebf6e6d0ce24e60de25e63e26e679a9a71e2dde66e204e22e60e958df9a9a52af7849df433f81e23a8f2e61e209e26e66e20e5acacadd0dcade5a2d2ca2e2005bdf1e5aca0432f1e33e0d1e5a28ff2202eead44d41e240d6e77e207e20040431f00e23e0d0051ff01e200ca0e2608f0e25fdf2e25a2e25bdf221eca1e00e25e9f0e20ecaa,0x1e2a6e6445b5b71e43e64e6a627f1164e6a1e7593f5b5b536f71e11e61221a0e6a61cf115ade60e24e6f9fe1e6ad2e60e2aea17eea1a4e0c0a0a3eea551a1a7e14e2a6a11221eea6612e84efc3e101ee0c0a0a1e0c6a2efc5e0c6a0efc0e2881a1e0c535f2e0cfcfc0e6a11882f1f1221a6e0c2e6ad0a0e80e0a0e800e0ad0e0a4e0c3e0a4e0c8e25e0c02e2d0e0a1e0cd10ee21e0c534f2ad2e202e11e23acf11882f0f1e20e2a3e9d11d49e25d1f23e6a2e22e6a1e5a592f5b5b533f5a2e166ebfe1e26a2e2d5a9e20e6224e6d2e279a9a71e2d00ee609ee27591f9a9a532f7849ff43ff81e23abf2e61e2770e9a0e250e20a0e2f9fe226e67e200e2d0e29e37e0de23e003ee32ae050e00a5e25e05e23e015c5c31e2d2e235c5c3bbd11dead4e24a4a1e25a5a1e20a0e255e298fe2e21ebbd09ee21b1b590f33531f31e13e23aaf11bbbb36a6a4e201eca0e20ecace7617f4e]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 := dS 1058 [0x123457049d1234570123fbd560a72f12345701c92f23457add012345701ed12345719e01234570127e2f3457b8e0123457012fd2f3457701250d35770175d235770123cf2f5767e70123577012a5d357f1d7012357708b1235791d7012357701d1d23578c70123577d2e012357a1d70123577056d1235710e70123577b9012357012a5d345708b12345701d1d23457d2e0123457056d12345791e0123457083e123457cde0123457a52f01234577012356b91b0124570123d5d5601234d5d57096d1234570174d2345719d01234570162f123457011a250d457f1d0123457787d0123570b72f123457bee01234570f62f1234577082d12357ccd0123457f0e01234570144e23457a87012357a81b01234508a8011a2345080124ad3457a80124ad34508012923457a80129234508a801294e34508bdd0123457a8bdd01234508042d123457a8042d1234508012ebd3457c8d012344950801a92345701a9234495087012349571b0123449508011a23449508a8012349579c01234579c0123449508cdd0123457cdd0123449508b9b80124577b80123577b801234508b801182357b8011a2457a8b801234508017a2346b8017a2347b801234e6d72cd01234570123448d57b80123448d50800a123457b800a123450843d0123457b843d0123450803b123457b803b12345080091250d457700912357700912345080091182357,0x1ac23457054d1234570193e23457952f0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1574) (nx := stop_x_7) (dH stop_P 1580 3950 [0xeea1e41e7b53df2ad2e0a017b0e0a4e1442f4f122107f1e2a2e6a0e22e6a7e44e22e47e1d2a2a6e7b4e23e42e179a9a400ee6dd4e6779a9a71e42e22e6771e9a77880a40a4883e61e6a6e67599f9a9a53cf744a1f442f41e637af2e6293f22106f379fd04d40d1e4d1e40e6a4e23e91e41e23e6a5e6598f9920e1443d0e9d9a2e40e21e60e22e663bf262ef26e3d1e303ee0211d1e3622f23e006ee30e21e04a2e05a0e050e00a0e05dfe3e39e07a00e23e00e1d212e25d6f116a1e10eba5b0e35a5a2e10e6a221e16630e23e30e3a3e1622f22d003e21e33c0e15c5c35e3c35c5c3fad11dd1e3c25c5c3211d2e2fafa5d3f334a4ad0e5c5a5ad3510a10a1515e3c379f11efadd1e3c2e3597f3353bf31e12e3c11fafa311e230e20e1d212e25d5f15b5b115a5a2e10e6a221e166d1e2110e6a3e2d322d5c5e1dfafa23e33e23e5a7e0c62df1e0c62e5b5e0c24e5b617f2665d2f1a28e0c0e6a5e5b621f2e6a2e5b0e5a2e0c5b5b0e5a1166312230e6a61ff111e6d6e60e79a9a7625f9e6771e9a776625f6e61e7594f9a9a538f71e63aef2e61bcbcb4fee2fe10161ef102e2ad2e60c0c88bcbc1880a1880a2e13e2a4e60c2e811812e64e0c0a110a1151e12e69e14e2a6a11223e82210e8221e80a3e12e0c8e64e0c3e63e0c624f9e69e0c6624f6e63e0c2e81e0c537f71e63adf2e63e0c292feaeab3fee1fe90ea61dfea09,0x8e07a00e23e01e2b3e1022d12b1e22b2b0e15e0a221e2b7a8e1552f7f3e26e7b659f9e7b619f0e45daf41e7b542f5a2e1662f6f1221a658f5a6a4e7b5e6a0e6440e663ef5e6a1e5ad2e6ad7e6ad3e6a2e7bae6779a9a72e6625f4e6159bf9a9a541f73eef6e614483fe657f0651f79a9a4a4a64ef2a776625f9e60156fe163af102e2a1e6d17b7b1e42e1880a1880a12e2ad15e67b4e4882e45e1656f2a2a5e7b0a110a111e83e41e12e2a4e66a6a3e42e10e80a11e8211be64e7b3e63e7b2e6624f4e65e7b540f73edf6e63e7b295f445efe655f0650f6e7b6624f6646f6641f6e63e7b2e8063cf74fe4639f632f041e2a7e63e6a1e61e25b5b71e46e61e6a1159af5b5b53ff71e11e66a0e60e1221a654f09e6a1e61e6a8e602e6a3e42eea2e43e1653f2a2a4a4a5e2a3e41e12e2a4e26a6a3e42e10e82d0e5a7b7bdd0d7b1e5adae5a2d27b1e5a623f2618f2005d9f5d4f1e5a7b0444f03ecf1e5a3e0d1e5a294f2206a6a220eead11d4220e6aae5ace25d8f2e21e16a0e20e14433d1e5a1e27b0e2647f0e2623f0e2640f20e70e21e5b1e30e2630f0e202ee7bd1e7b220e6a03ee25d7f21e5bd2e7b6a0e20e1445c1e20e5a3e7b3e263ff20e9a0e21e5c0e262ff0e2de7b0a0a1e7b03ee21e7b53ef2a6e1442f5f1e25a5a27e7b2e2dd1e2664e200e2d0e24e7b5e0abefc5e7b02e0ad0e0a0e7b2e81e7b3efc0e7b0e0a3,0xe38e01ecb23e01e42e11e0a444ecb0a0a3e15e40e1a0ecb4e12e40a0a0e10e0aaa1100eeaad0eaa44eaea11eaa5eea1e45eaa5a5ad6eaa6a166d121d6ad137df10401d4aaaa045eaa54cf2eaa4e144305f24ef14410ff10ef0e0a2e43eaadaa10eaa0a0a1e1fc0e1d16e40e11e0a1e1a0eaa4e13e400e13e0a0cee0c2e6a3e966ff1e0c6a0e20e81e26a6a0aee21e0c54af2e0c222e6a1e26a6a1188302f1e21e522e855222e50a2e85e455549f662f2205301f1e5da444a552e0a7e2d11502eeda66ef0a66df1eda550e2888edad4eda6a41e26ad0e22eda66af1eda2e2442441e55eda548f2eda3eff223b0f37cf34bf55300f2fef37bfd04d40d296f2210df1eda66af441e2dada54e0a1e4221eda0e51e0a1eda1e29e40eda547f661f2265ef42fff1442f7f9e4a62e0ad11e50a02e0ad0ad41e83e4a2ebc1e41e4a546f4a668f2e0a03e1552fdf1446bfe1e56be0a0e4ad8e0a2e2a3e86a27e87e46e11e5d112e21e54a110a0a1e13e42e15e2abe81e2a0e83e26a28e80e13e2ae19e21e4a1e2d03ee21e4a545f4a663f0e24e1442fcf1e22e4a4e0ad2e0a23e0a00ee7ad1e7a12212e7a663f1e7a2e25e4f25dbf1e7a544f2e7a4e134af12fbf11e284fe5a5ad00ee7a6a11e26a1dd010d37bf1084fe3e7a0e21e7ad3e1d22d17a1e27a7a111e22e122d7a12e7a07e1d5513e29e3be05e2b1e26e02e2b8e01e2be2b5e3,0x26e00e5ade01e21e2b4e06e2bd332e5a9e07a00e23e09e3be05e7a1e21e02e7a3e5a3e7a5e38e02e7a07ee00e22e000ee72e4a05ee7693f2e062e050cee00e4a3e74a4a552a52a000a054e004ee7dca9e75eca5e75cef08ee00e5aceca9e71eca0e56e0be300ee06ecb1e36e02e5a2ecb0e38e0299f2e00ecb4e03ecb5e38e01ecb23e09e3be02eaa3e5a3eaa5e38e05eaa1e33e00eaa7e02eaa0e3be0259f2e05e4a1e80e4a2a2a8811e41e4a551f4a2e144308f14486fe5e0a4a3e0a23e0ad115e4a690f10e80e0a68df68cf0a0a0e51e0a0e500e0a67df5e0a62e0a2e85e44e11e54a110a0a1e13e41e14e2a2e86a1168bf443e52e10e50a11d110e52a2a3e81e2a6e85e1a7e14e2a6a112e868af812e86a113e80a0e1a2e10aee7b2e6a3e9d1e7bfcfc3e6ad400e6a5e7bfcfc0e6a2efc0e82e41e7b550f2e7b6a0efc1e6a01d6a6a1144307f1221a8e2a01ee47e14e2a1efc0e0a24e42e100eecad0ad2ecad0e8d85a5ad9ecad4ecad6adea8866d86a40e0a4eca669f4eea5e5f555ccf41eca553eca54ff1eca447fcaca3f0f883b2f37ff37ef5333f5306f37df40ddd04298f4485fe0e0a1eeadca42eca1e0a1ecadeaea0efcae4caca54ef40a0e1d141eca669f2eea0a0a0e40e0a02e40a40a1e52e0a4a3e80a3e89e4554df50a155d12e53eeaca0e41e0a2e40a409e301ee05eea6e03ecb8e0297f2e0aecb35fe0a6,0x22e555ff59e8d2e202e20dee55e86e03e500ee0ae5604ee8d0e023e010ee5692fbe84a2e55a2e567e562e8dae820e5d2e555ef0e50ce814400e0a1e505ee69eca9e61eca55cf2eca5e61e200decade61e00e2d0e21e505ee69eda8e600eeda02ee61eda55bf2eda5e61a0440029df1a00d43e005ee65e6b1e66e02e6bde05a0000ee6b4e68e020e029df5e005ee65e3b1e66e02e3bde0de3bde6d0e023e09e61e4a5e61e4af8fe05e667fe058fe01e51e64a4a550a50a00a500dee5557f6e51441a03ee5698f66696f04ee84e6a5e84a1e81e501ee62e755050a0a55e6059ef00556f050a0a05e629cf01aff0ae506ee80fee51e0a1e51e0a4e85e5555f551e0a1e51e0a8e814401e501ee62e70e0b001e49e6001e500550a40a455de61e059df00554f040461f05e61a0220029bf1a00d4000e53e7d02ee60e21e500e20a0e255e2f9fe225e62e209e24e61e059cf00553f040460f03f1f6e6d2e202e2006e3d1e603ee051151e662bf2e68e308ee050e00a0e061fe33de6d0e027e05e601ee051151e63e04a2e05a0e050e00a0e0de629bf0e02ae061fee06e11fe2e68e5b5e11fe08e9a1e6a0dee06e11fe05ee66e11fe6a6e61e11fe552f73e80e6a2e611ddf11a4e11fe8e80a0a880a0a880a0a880e0a9e04a4a6e707ee002ee754e08e74a4a2e43e00a050e00bee75eda2e21e0dedabe72eda0eee09e3de3a0e02e2b1e,0xe58e74a1e500555e03e0a6e51e807ee51e662cf0e8d5d8e556df53f2f4e801d4e5144b7fe08ee81e6d6e60e755765af6e615a2f5556cf71e63b4f2e611e1f1117f07ee80e50a0a1e86a5f1e80a0a880a0a880a0a883e0ade51e8be5d2e86ae80a3e556bf55e8e6fe44b6fe5505dbe56bef7e56b3f1e51e2a1e50e82a2a552a1ebc1e415a1f5556af2a2e15530af1446dfe5e0a0ecad7e0ad01e0a4a4a1e0add1e0a661e0a66ef66df0a0a0e500e0ad3e0a02ee55e8ae57e80a0a2e5569f55e8d2e50529ff44114f01ee56b8f3e51e2a1e50e82a2a552a2a8811e415a0f55568f2a2e155309f144b5fe5e0ada3e0ad2e0a6aaf11040e50e0ad10e80e0a68df68cf0a0a0e500e0ad3e0ade01e80cee002ee8d0e0d1e000ee506e50e2a2e00e82a2a552a2a88161af005dcf059ff00567f02e10e500101000e3a3e0a0e6bd2e0a03e0ad01e0a4a4a1e0ad10e80e0af3fe465f0a0ad0e0ad0e0a52e0ade57e84a2e5d2e562e8dae8d0e5d2e5566f07e814400a0a01ee5d5e5055ce02a2a88107ee05e0a03e0a2e056e0dd1e0661e048ef0e0d0e0d1e02e0a2e4a8e61e4a659f6e61e4a562f71e63b3f2e611dff16cfe8e4ad8e80a0a880a0a880a0a880a0a07ee88e6be87e59e60dee53e83e6ad528e5561f2e56a4e801d4e51441a12ee566cf3e802ee562e5d2e86ae80a3e5560f1e5464f7e81a441a5505d16ee56ce8ce52be80e,0x4ee4b6a5f6e8be4b8e64a8e87e4b65df6e65ddf0e8d824e4b571f6e4b3b7f6380f4e808d0e8e7feeaea119f6e4bde8de4b65cf7e8de4b4a01ee80a3e4b570f6e4b3b6f2e81a221a8808d04ee8ce4b07ee84e4bde22e4b56ffba9e8d2e202e201ee803ee4b6e02e4b04ee30aee8d0e023e06e4bde8ae4b65bf8e84a2e4b5a01ee4b4aae820e8d2e4b56efae4b3b5f2e81eaea30e0a1e501ee65e5a50a0a55e64a4a1e5a50a0a05e62a4f01b5f01e505ee67eda8e600eeda02ee6dada0e5a2eda5e61a044002a3f1a00d4001e505ee61eca3e5a6eca5e6d226e63eca3e2ce6caca0e5a2eca5e6d2e202e200be3b01ee3a0e02e3b1e64e00e5a5e3be01b3f000e3b4e06e3bd3300ee6d0e027e005ee65e6b5e62e6b3e5a6e6bde62a3f0e02de3be01b2f2e014ee52e1a0bee3aae502ee9a07e3a0aee513ee9a8e214ee3a13ee58e9a2e5a2e501ee04aae502ee9ad0e023e0be34a001e5a5e57e30eee52e31e5be02e502ee016ee762df771e9a12ee05e76c1f881e9a0e04a4a55152e119ee71e50cee00cee59e706ee53e0d0d4e80dee008ee505ee705ee005e]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 552 = stop_d_8.length := by decide +kernel
def stop_d_9 := dS 324 [0x1250d3457b901234577ad01234570175d234577012356701234570123468d57011823561b0123457011a2345787d0123457082d123457a80123457012344957b801234570091234572801234576a012345701210d345700812345715d012345748012346601234660123457ca0123457012345857690123457990123457890123457f90123457012eb3457880123457380123457e90123457016823457d80123457]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 552) (nx := stop_x_8) (dH stop_P 173 2588 [0xfedd27fed33dd00d0d00d027fe0d2e38ffe00e1ffed012af00d2f01bfe00afe00afe01bfe027fe27fed0dd21fe0ddd3668c8cd3d0dd0dd6afe0dd66fe00e1ffe7a38fe38fe37fe3c38fe38fed3cd3c37fed38fe38fed37fedddd37fed3c3cdd38fe38fed37fedd37fed3c3cddddddd38fe38fedd37fedd37fed3c3cddddd10af83fe5efe0d1fa7fe47fe65fed1bfedd38fe38fe2dfe2dfed38fe1bfed37fe37fedddd37fe37fedd1e3cdddd1ffed1ffeddd0fcf47fe65fe82fe0d1fa7fe019fe19fe3e3d2ac2e0dd0dac022d219fe19fe20fe2d2ac1e2d200dd20fed20fe20fed20feac20fed1e32e0ddd7efe235fe20fe1bfe20fe0afe20afe20fe1bfe21efe1efedacd2dddd21fe2d28c28c2d2d01ffe21ffe0d2d7efe2d35fe20feaa0afe0afe21fe20afe0afed2d221fed0afe0afed21fedddd21fed22d1bfe22dfe2dfed0e0afed1bfedd21fe21feddd221fe21fed28c8cd28c2ddd2d21ffed1ffe2dd20afe0afed2d221fe2e2d2d7efe36fe2dd0afe0afedd21fedd21fed22ddddd0d1f23fea7feddd007f0bef0bdf68fe20fe19fe19fe3e3d317fe2e0dd0d17fe033d20fe19fe19fe20fe17fedd17fed33ddd00dd20fed20fe20fed20fe17fe20fed1e32e047fe65fe35fe20feddd1bfe20fe2dfe20fe2dfe20fe1bfe20fe17fe17fed20fedd1efe20feddd38c20fe8c8cd3d20fed01ffe20fe1ffe0d20feddddd20fe,0xf06e4a1c8f4ad3606375fe0d0606072fe0dd106f0dd5cfe08e4ad4ad4e4a1c8f3e4aecec1b7f0aececdd5e4a6d55fe0a60add1efed1e1efedececd1e4add89fe0a0ebf0add1efed1e1efedececddddd1e4ad3e4ad1e1efe1bbfececd5fe190f17cf17bfd0fe166f159fbdfe84fe0d8f0bff35b5b31e8cd2e8c65b5b36dd6d5afed2e8c35b5b35afedd5afed2e8cd66d3d33d35afe3d32e8c56fe318ff6636ffe3a9fe3d1bfed35b5b2dfe2dfed35a5a1efe3d6ad31efe6a8c56fe3d31e64efe6ad30eaf6ad352fe6a0e6019fe19fe3e3d1e8c2e0dd6d39fe1e8cd6019fe19fe039fedd39fe1e8cd8cd66d0d00d039fe0d056fe3e8c1e0bcfe00d6f05a5a1e5b5a5a39fe39fed0dd1efe08cd3d01e6150f0dd100f0dd3cfe00e603a3a003a3a06d61cfe2e0dd6d1cfe1e603a3a01cfedd1cfed66dd66d0d00d01cfe0d0d660617af0e68ffe012df0a8fe0d1bfed02dfe02dfe2dfed01bfe01cfe1cfeddd01cfe1cfed01e6dd175f8ffe0d00e5fdd0b7fed0e61e501ee62e719fe19fe05dd55e60d00d05d0dd02e6d2e612cf069fe01bfe0e60afe0e61efe1efe1e6ddce6d0e6d0e6d661e57e62dfe2dfe1e6d1bfe1e6dd1e61efe1efe1e68c2e6d02ee600010f010f000dfdd00df1e6d1ffed2e1ffed1ffed2e1ffe0d00d000dfd0dd02e614ff3e1ffe158f08afe00d3f0019fe19fe3e3d327fe2e0dd0d27fe1e6019fe19fe027,0x94f6692fec1fe85fe220c5f0c4fd5add2ffe2ffe4a4ad2ffe5a231fe31fed2dd4a2ddd2668c8cd6d2244fe0fe77fe0e6dd0e5f2dd6afe21e501ee62e75505dd52e6d2e6020cf001fcf0501ccf05e6c0fe00dff05a0e64a0e64a4a1e6dd1e6d2e68c5e6d66d0e6d0e61e57e64a0e65a0e6dd1e64a4a09ee6005502d252e6221f3e622cf6020bf001fbf050dafe01e6d2e6d2e68bfe220da2afe2afe2efe62afe2afed6d62efe62afe2afed6dd6d2efe1e6dd2afe2afedd2efedd2efedd66dde0fe77fe0e6d65ad1e2afe5ad2efe2efedddd2efe2efedd1e6ddddd0e699fe20af2afe2afe1faf1f0f2efeddfe1caf2efe1bef661a9f193f6691febffe10ff10ef0def0c3f0c2fb7feddddd66fed00ee4ad1e4a1e5a5e4a1e5ad00d4a4a1e5a1e4a1e32e0135f0aafe0209f5a5a3e4a8e5ad0e5a60e5ad0e5ad0e5a5e4ad1e4ad5b5bd1e4ad5b5bddddd1e4ad9fe5b5bd6fe192f95fed3fecdfebefe10df0dcf0c1f01ee4ad0e4ad5a4a4adddd4ad5a5ad4add4ad5a5addddd4adcfe1c9f4ad8fe5a5a1a7f191f17efd2fe90fe53fe6bfe0dbf4cfed4a5add2e5ad5ad5ad5ad5a5e4ade5a1e4a1bfe1bfe00d1e4a2e5a1e4a1bfe1bfe2e4a1e5ad00d1bfe8e4a1e32e0132f00daf01bfe1bfe4e4ad4a9e5ad0e1bfe60e1bfed0e1bfed0e1bfe03ee4ad1e4a033d5e4ad33dd00d1e4ad1e4a1c8f4a4a1e30017df0d1fe005ffe00d9,0x5a1e4a1e32e070fe2205a5a3e4a8e5ad0e5a60e5a0e4ad0e5ad01ee5a3e4ad1e4a2e5a7e4a1e5a25ff25ef00234f233f5a5a3e4a8e5ad0e5a60e5a2e4a0e5a1e4a1e32e0c3fe00e1f05a5ad0d0e5a00ee4ad1e4adfcfcd4e4a289f0e4ae5fefcfc26df25df24af23ff232f1e4a201f1e4a1d0f4a4a1c2ffcfc57fe198f181f170f3efe8dfe86fe0e0f0c9f6e4a289f4add1efc26cf0add60a6d9bfe0a0e4add89fe0add5cfe0a9e4a289f3e4a62e4fe262d25e4a6d9efe262dd4ad1e4ad22d6e4ad1e4a2e2249f2231f1e4a200f4add106f20ebf2dd1e4a1c1f2260fe197f180f16ffcefe8cfe22a4fe5a5b5b3e5ad1e8c65b5b5a6dd6d3ffe1e8cd65a5b5b5a2d23ffe2e8c26af8c25cf266230f22ff5a20ff5b5b1fff5a3ffe1e9f1cff3ffe1c0f2e8c196f6673fe13bf22a3fed5ad5a5b5b4a4ad5b5a5a3ffe3ffed2dd4a28c26af8cdd1e6e3fe20e6dd0eaf2dd100f25a5b5b5a1e8cd2e8c65b5b5a6dd6d43fed2e8c5a5b5b5a2d243fe26af3e8c25bf26622ef22df5a5a1e5b5a5a43fe43fed6ad243fe43fe8cd2d21e69afe6a1e5a20ef5b5b1fef5a43fe1e8f1cef43fe1e8cd7fe8c195f6615efc2fe225dfe52fe6ad2d23cfe6aca2ffe2ffe31fe62ffe2ffed6d631fe62ffe2ffed6dd6d31fe1e6d22ffe2ffedd2d231fed0e2d26248f0e6e0fe77fe217f20df2ffe2ffe1fdf1f1f31fe1e7f1cdf31fe1bff661aaf1,0xc98fe66cffec7feb6feb2fea6fe3e4a1e5a1e4ad81e6e7fe0ad8e4fe0ad826cf0ad81b7f0ad875fe0ace4ade64a4a0e5a2e4a5e64a4a0e5a2e4a5e6147f0b1fe05a5a4e4ad4ace6d0e6d0e6d0e6d0e6ae5a4e4a2c5f1e4a3e63e4a8e5a8e4a1e5a264f6623af5a5ad5ad0e5a4a4a0e5a1e4a1e32e05a5ad5ad0e5ac6fe00f8f064a4ad64a4ad1e62a4f4a4ae6fe283f66271f263f66e2fe218f212f4a4a207fdefe1c6f661b1f19bf6693fec5fe6dfe81fe7dfed4a4add66d0e4addddddddbe4ad4a65e4a0e61e4a2e83e4a29cf4a28cf0e4a282f66270f262f66e1fe1e4a206f0e4a1ebf4a1d7f0e4a1c5f6658fe19af66163f3dfe114fb0fe7cfe5e4a0e6d51e6e7fe0a0e4ad59efe0ad59bfe0ad555fe0ad572fe0a9e4a2aef64a0aee64a4a3e61e4ad2e6d61e4a5e61e4a205f4ad2e6d61e4a5e68efe0affe05e4a1e69e4ad3e4a281f6626ff261f66237f5e4a204f4a1c4f661aff199f66162f3e4ac4feb5fe80fe0cbf0e53e5ad03ee6775b5b5a529bf28bf51e626ef2e65adffe00203f5a50dbfe01c3f6e671fe0aefe05a5a0e5b0e64a4a1e6dd7e6d0e6d0e6d0e6d0e65a5b5b5a1e6d07ee61e5b5a0e6d0e64a1e61e5a5b5b5a829af28af8280f6e6e3fe2e69afe65a210f5b5b202f5a81eaf1d5f81e61aef2e64efe2e6150f6140f6cfe7ffea5fe00ee4ad1e4a1e5a4a4a1e5a2e4a1e5a260f2009dfe9cfe4a4a0e,0x2e5a5e4a3e5a00ee4a2c6f1e4a1e5ae8fe661e5b0e5a5e4a1e5a272f5a5a1e5b0e5a266f6623cf4a4a0e5a2e4a1c7f3e5a1e5b5a5a2e0149f00fbf06e4a2e8c5e4a2b8f1e4a2adf2e8c5e4a9ffe2e8c265f6623bf1e4a208f2e4a1e8c1b2f8]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 36 = stop_d_9.length := by decide +kernel
def stop_d_10 := dS 7 [0x123456]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 36) (nx := stop_x_9) (dH stop_P 173 62 [0x1e4a8c2dfe2dfed1efed8c1efed2dfe2dfed1efedddd1efed8c8cdd2dfe2dfed1efedd1efed8c8cddddddd2dfe2dfedd1efedd1efed8c8cddddddddd]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 3616498391333923498
def wit : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [11, 9]⟩, ⟨.or, [11, 6]⟩, ⟨.not, [1]⟩, ⟨.and, [10, 14]⟩, ⟨.not, [13]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [17, 12]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 33) (p2 := 37) (p3 := 39) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130670__k13

theorem PEqualNP.Outside.V_meta_130670__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3616498391333923498 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3616498391333923498 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130670__k13.upper, PEqualNP.Outside.V_meta_130670__k13.lower⟩
