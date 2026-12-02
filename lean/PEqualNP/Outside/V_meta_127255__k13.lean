import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127255__k13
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
def WT : Nat := 0xffffffffffff0000fffffffff500f500ffffffffeecceeccffffffffecccecccffffffffe000e000ffffffffaf00af00ffffffffa000ff00ffffffffa000f0f0ffffffffa000f000ffffffff5f5f0000ffffffff32303230ffffffff22202220ffffffff22003300ffffffff20202020ffffffff0e0e0e0effffffff0a0a0a0affffffff0a000f00ffffffff00aa00aaffffffff0000ff00fffff0f0f0f0f0f0ffffececffffececffffcccccfcfccccffffa0a0aaa0a0a0ffff88aaaa008800ffff88aa22000000ffff00ff00000000ffff000affff000affff0000fa000000ffff0000eecc0000ffff0000ee000000ffff0000af000000ffff000033000000ffff000032300000ffff00000f000000ffff00000e0e0000ffff00000a0a0000fff0ff00fff0ff00ffaa0000ffaa0000ffa0ffa0ffa0ffa0ff5fff00ff5fff00ff55ff55ff00ff00ff55ff55aa00aa00ff50ff50ff50ff50ff0eff0eff0eff0eff00fff0ff00fff0ff00ff00fc00fc00ff00ff00f500f500ff00ff00f100f100ff00ff00ec00ec00ff00ff00cc00cc00ff00ff00a000a000ff00ff0055005500ff00aa00ff00aa00ff00aa00af00aa00fefcfcfcfefcfcfcfefcf0f0fefcf0f0fefceeccfefceeccfefcccccfefcccccfef4fef4fef4fef4fef0f0f0fef0f0f0fdfffcfcfdfffcfcfdfff0f0fdfff0f0fdffccccfdffccccfdfdfcfcfdfdfcfcfdfdf0f0fdfdf0f0fdfdccccfdfdccccfdfcfdfcfdfcfdfcfdf0fdf0fdf0fdf0fdccfdccfdccfdccfd00fd00fd00fd00fcfcfcfcfefcfefcfcfcfcfcecccecccfcfcfcfca800a800fcdcfcdcfcdcfcdcfcccffccfcccffccfafafafafa00fa00fafafafaf8f8f8f8fafaf0f0fafaf0f0fafaaaaafafaaaaafafa0000fafa0000faf0faf0fbf0fbf0fac8fac8fac8fac8faaafaaaf888f888fa00fafafa00fafafa00f000fa00f000fa000000fa000000f8aaf8aaf8aaf8aaf7f5e0e0f7f5e0e0f5fff5fff500f500f5fff5ffa0aaa0aaf5ff0000f5ff0000f5f5f5f5f5f0f5f0f5f5f5f5f500f500f5f5f5f5f4f4f4f4f5f5f5f5a000a000f5f4f5f4f5f4f5f4f5f0fff0f5f0fff0f5f0f0f0f5f0f0f0f5f05500f5f05500f5c4f5c4f5c4f5c4f5aaf5aaf5aaf5aaf5a0f5a0f5a0f5a0f555f000f555f000f50af50af50af50af500ff00f500ff00f500f000f500f000f5005500f5005500f4fef4fef4fef4fef4f4f4f4f4f4f4f4f3f03300f3f03300f300f300f300f300f2f0f0f0f2f0f0f0f200f200f200f200f1fff0f0f1fff0f0f1f3f0f0f1f3f0f0f1f10000f1f10000f0fff0ffa000a000f0f0ffffa000aa00f0f0f0f0fafafafaf0f0f000f0f0f000f000f0f0f000f0f0f000f000fa00fa00f000f000f500f500f000f000f300f300f000f000a000a000efefaaaaefefaaaaeefceefceefceefceef0eef0eef0eef0eeeeeeeeee00ee00eeeeeeeee0e0e0e0eeeeeeeececececeeeeeeeee0e0e0e0eeeee0000eeee0000eeceeeceeeceeeceeecceeccfefcfefceecc0000eecc0000eea0eea0eea0eea0ee0eee0eee0eee0eee00eeeeee00eeeeee00ee00fef0fef0ee00cc00ee00cc00ee000000ee000000edeeedeeedeeedeeecffa0a0ecffa0a0ece4ece4ece4ece4eccceeeeeccceeeeecccecececccececec44ec44ec44ec44ec00ff00ec00ff00ec00ee00ec00ee00ec00ec00ff00ff00e8e0eaeae8e0eaeae6e4e6e4e6e4e6e4e4eee4eee4eee4eee0f0e0f0e0f0e0f0e0e0eeeee0e0eeeee000e000e000e000dfdf0000dfdf0000dfccdfccdfccdfccdf00df00df00df00ddffddffdcfcdcfcddffddffd0f0d0f0ddffddff80a080a0dcfedcfedcfedcfecfffcccccfffcccccfcfcfcfcececececfcfcfcf8a8a8a8acfcecfcecfcecfcecfccffcccfccffcccfcccccccfcccccccf8acf8acf8acf8acf00cc00cf00cc00ceceeeeececeeeeecececccccececccccdefcceecdefcceecdcf0000cdcf0000cdcdcccccdcdcccccd00cd00cd00cd00ccffccff88aa88aacccceeeeececeeeecccceeeecceeeeeecc00cc00ff00ff00cc00cc00ee00ee00cc00cc00cf00cf00c8eac8eac8eac8eac8c0c0c0c8c0c0c0c3f0c3f0c3f0c3f0bb33bb33ba30ba30bb30bb30bb30bb30ba30ff30ba30ff30ba303030ba303030b8aab8aab8aab8aab300b300b300b300afafafafaf00af00afaf0000afaf0000af8caf8caf8caf8caf0f0000af0f0000af000000af000000aaffaaffa0f0a0f0aaff0000aaff0000aafaaafaaafaaafaaaaaaaaafafafafaaaaaaaaaafaaafaaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa22202220aaaaaaaa22002200aaaa8888aaaa8888a8ffa8a8a8ffa8a8a8aaa8a8a8aaa8a8a8aaa0a0a8aaa0a0a8aa88aaa8aa88aaa8aa8888a8aa8888a8aa00aaa8aa00aaa8a8a8a8a8aaa8aaa8a88888a8a88888a800a800a800a800a0f0a0f0a0f0a0f0a0a0ffffa0a0aaa0a0a0ffffa000ff00a0a0ffffa000aa00a000ffffa000aa00a000f0f0a000f0f0a000f000a000f000a000aaaaa000aaaa99aa99aa99aa99aa999a999a999a999a8a8a88888a8a888888aa88aaa8aaa8aa88aa88aa8aaa8aaa888888888a8a8a8a777f0000777f0000775533007755330075ff303075ff3030757530307575303075007500750075007350735073507350666c666c666c666c666466646664666466606660666066605fff5fff5f005f005f5f5f5f020002005f5f000a5f5f000a5f5f00005fff00005f5f00000a0000005f555f555a505a505f550f005f550f005f4c5f4c5f4c5f4c5f0f55005f0f55005f0a5f0a5f0a5f0a5f0055005f0055005af05a5a5af05a5a5a5a5a5a5af05af05a005a005a005a0057ff000057ff0000575757575700570055ffffff0000000055ff55ff00aa00aa55ff55ff00a000a055ff00aa55ff00aa555555551010101055445544554455445500ff005500ff0055005500ff00ff0055005500f5f0f5f055005500f500f5005500550077007700550000005500000050ff505050ff505050ff000050ff00005070507050705070505a505a505a505a45cf44cc45cf44cc44ce44ce44ce44ce3f0f33003f0f33003c1e3c1e3c1e3c1e3b0a3b0a3b0a3b0a333333333230323033003300300030003300330003000300323230303232303032300000323000003222322232223222313330303133303031313030313130303130313031303130310031003100310030aa30aa30aa30aa30303030ba30ba3030303030323032303000ff003000ff0030003300300033002a2a2a2a2a2a2a2a232223222322232222f022f022f022f022aa22aa20aa20aa223022302230223022222222020202022220aaaa2220aaaa220222022202220222002200f2f0f2f0220022003230323020202222202022221fff00001fff000013331333000000001313131300000000121212121212121211ff000011ff000011331133103010301130113011301130111100001111000010ba10ba10ba10ba0fff0fff0aaa0aaa0fff0fff0a000a000faa0faa0faa0faa0f0fffff0a00aa000f0f0f0f0c0c0c0c0f0f0c0c0f0f0c0c0f000f00000000000eee0eee0eee0eee0e0eeeee0e0eeeee0e0e0c0c0e0e0c0c0e0e00000e0e00000d0f0c0c0d0f0c0c0c0ccc0c0c0ccc0c0c0c0c0c0e0e0e0e0aff0a0a0aff0a0a0aaa0a0a0aaa0a0a0a0f0a0a0a0f0a0a0a0a0a0a0aaa0aaa0a080a080a080a080a00ff000a00ff000a00faf00a00faf00a00aaaa0a00aaaa0a0000000a00000005ff000005ff000005aa05aa05aa05aa050500000505000003030303020202020302030203020302030033000300330002aa00aa02aa00aa02220222022202220202aaaa0202aaaa020222220202222200ff00ff00f000f000ff00aa00ff00aa00fe00fe00fe00fe005a005a005a005a00320032003200320000ffff0000ff000000ffff0000aaaa0000ffff000000000000ff00ff00ff000000ff00f000ff000000cccc0000cccc00000000ffffaaaa00000000fa00fa0000000000ee00ee0000000000af00af000000000032303230000000000e0e0e0efffffffffa00fa00ffffffffee00ee00ffffffffa0aaa0aaffffffffa000a000ffffffff88aa88aaffffffff33003300ffffffff0f000f00ffffaaaaafafaaaaffffa8aaffffa8aaffffa0aaaa00a000ffffa0aa0a000000ffff000000000000fffcfffcfffcfffcffecffecffecffecffe0ffe0ffe0ffe0ffdd0000ffdd0000ff55aa00ff55aa00ff30ff30ff30ff30ff0aff0aff0aff0aff00ff0000000000fefefefefefefefefeccfeccfeccfeccfcfffcfcfcfffcfcfcffccccfcffccccfafafafaf0f0f0f0faf0aa00faf0aa00fa00ff00fa00ff00fa00aa00fa00aa00f8f8f8f8f8f8f8f8f8f0f8f0f8f0f8f0f5ffaaaaf5ffaaaaf5faf5faf5faf5faf3f3f3f3f3f0f3f0f3f3f3f3f2f0f2f0f3f3f3f3f0f0f0f0f3f0f0f0f3f0f0f0f1f1f0f0f1f1f0f0f100f100f100f100f0fff0ffa0aaa0aaf0f000f0f0f000f0f050f050f050f050efccefccefccefcceeccffcceeccffccee00ff00ee00ff00eceeeeeeeceeeeeeeceeecececeeecececeecceeeceecceeecececececcceccceccceecceccceecceaeaeaeaeaeaeaeae8eae8eae8eae8eadfdfccccdfdfccccddff0000ddff0000dddd0000dddd0000dd00dd00dd00dd00cfcfcfcfcfcccfcccfcfcfcfcf00cf00cfcfcfcfceccceccceeeceeeceeeceeece44ce44ce44ce44ce00ce00ce00ce00cdcecdcecdcecdceccffccffc0f0c0f0cccccccceecceeccc8fac8fac8fac8fabb00bb00bb00bb00ba00ba00ba00ba00b3a0b3a0b3a0b3a0b0b0b0b0b0b0b0b0af0faa00af0faa00ab00ab00ab00ab00aaf0aaf0aaf0aaf0aaaaaaaa00aa00aaaaaa0a0aaaaa0a0aaaa8aaa8aaa8aaa8aa00aa00ff00ff00aa00aa00fa00fa00aa00aa00af00af00aa00aa000a000a00a0ffa0a0a0ffa0a0a0aaa0a0a0aaa0a0a0a2a0a2a0a2a0a2a0a0a0a0a000a000a000ff00a000ff00a000aa00a000aa00a000a0a0a000a0a08a888a888a888a8888aa888888aa88888888888888aa88aa888088808880888077770000777700007755775570507050753075307530753066446644664466445fff00aa5fff00aa5f5f5f5f5f005f0055f055f055f055f055555555444444445550555055505550545454545454545450f0f0f050f0f0f050f0505050f050505050505050f050f05000500050005000444c444c444c444c3333333322222222332233223322332233003300f3f0f3f03300330022002200323032323230323230ff303030ff30303033303030333030230023002300230022220000222200002200ff002200ff0022003300220033002200222222002222220000002200000020222022202220222020aaaa2020aaaa121012101210121011ff11ff10f010f0113300001133000010f010f010f010f010301030103010300fff00000fff00000f000f000a000a000e040e040e040e040c0f0c0c0c0f0c0c0b0a0b0a0b0a0b0a0af00af00af00af00aaa00aa0aaa00aa0a00aa000a00aa000a000f000a000f0005af00aa05af00aa050a050a050a050a040e040e040e040e030303030300030003030303020002000300ff000300ff0002aa02aa02aa02aa00cc00cc00cc00cc00aaaaaa00aaaaaa00220022002200220000ffff000022000000ffff00000a000000f0000000f0000000aaaaa0a0aaaa0000000033003300000000000aaa0aaafffffffffcfcfcfcfffffffffaf0faf0ffffffffececececffffffffa0a0f0f0ffffffff02000200ffffccccffffccccffff0000faf00000fc54fc54fc54fc54fc00ff00fc00ff00faf8faf8faf8faf8faf0fff0faf0fff0f5fff5ffa0a0a0a0f5fff5ffa000a000f2f2f2f2f2f2f2f2f0ff0000f0ff0000f0f0f0f0a000a000eeeeeeeeeecceecceeeeeeeeececececeecceeeeeecceeeeeecccccceeccccccecececececeeeceeddccddccddccddccdcdcdcdcdcdcdcdcd0d0d0d0d0d0d0d0cfcfcfcf8a008a00cfcf0000cfcf0000cdcfcccccdcfccccc8cac8cac8cac8cabbbabbbabbbabbbababababababababaaf00aa00af00aa00aaffaaaaaaffaaaaaaaaaaaaaaa0aaa0aa00aa00faf0faf0aa00aa00bb00bb00a5aaa5aaa5aaa5aaa0aaaaaaa0aaaaaaa0aa00aaa0aa00aa777500007775000070507050705070505fff5fff0a000a005a505a505a505a5057ff00aa57ff00aa575500005755000057005700570057005555555555005500550055005f005f0050f000f050f000f04c4e4c4e4c4e4c4e3f1f00003f1f0000333333330000000032323232323032302222222222002200222222222020202020aa20aa20aa20aa2020202020202020131300001313000011001100110011000f0000000f0000000a000a0a0a000a0a0000f0f050f0f0f00000aaaa00aaaaaa00000000ffff000000000000faf0faf0000000000f000f00ffffff00ffffff00ffffcccceeccccccff00ff000f000f00fe00fe00fe00fe00fcfff0f0fcfff0f0fcfc0000fcfc0000faf00000faf00000f5f50000f5f50000f0fef0fef0fef0feeeeecccceeeecccce8e0e8e0e8e0e8e0e2e0e2e0e2e0e2e0ddddccccddddcccccccccccceeeeeeeecc44cc44cc44cc44c0c0c0c0c0c0c0c0abaaabaaabaaabaaaaaaaaaaa8a8a8a8aaaaaaaa88888888a0a0f0f0a0a0f0f0a0a0a0a0a0aaa0aa8a008a008a008a0088aaaaaa88aaaaaa4c4c4c4c4c4c4c4c323033303230333032003200320032002a0a2a0a2a0a2a0a2200aaaa2200aaaa1f001f001f001f00123012301230123011101110111011100f0f0f0f0f000f000f0a0f0a0f0a0f0a0f00ff000f00ff000a0a00000a0a0000050f0000050f000000ff00ff00000000000000000a0a0a0affffffffaaa0aaa0ffffaaaa00000000faf0fafafaf0fafaf1f0f1f0f1f0f1f0ec00ec00ec00ec00d0f0d0f0d0f0d0f0cf00cf00cf00cf00cecccecccecccecccdcccdcccdcccdccccfcccfcccfcccfcc0f0c0f0c0f0c0f0aa0aaa0aaa0aaa0aaa00aa00a000a000a2a0a2a0a2a0a2a08aaa8aaa8aaa8aaa3333303032303030300030003000300013001300130013000f0f0f0f0a0a0a0a0a0a0a0a0a000a00080a080a080a080a000e000e000e000e0000aaaa0000aaaafffff0f0faf0f0f0faaafaaafaaafaaae0eee0eee0eee0eeccccccccfcfcfcfcb8bab8bab8bab8baaaaaaaaa0a0a0a0aaaaaaaaa00000000aaa0aaaaaaa0aaaa575700005757000055555555000000004c4c44444c4c444430323032303230320c0c0c0c0c0c0c0cffffffffaa00ff00fff50000fff50000fcccfcccfcccfcccfc00fc00fc00fc00f0f0f0f0faf0faf0f000ff00f000ff00eeeceeeceeeceeecddffddff00000000dcfcdcfcdcfcdcfcccceccceccceccce5f5f5f5f0a000a004c444c444c444c4433333333330033003300000033000000030300000303000000ff00ff00aa00aa0000ff000000ff000000f0f00000f0f0ffffaaaaffffaaaaffff88aaffff88aaf5fff5ff00000000f0fff0f0f0fff0f0ddffccccddffccccccff0000ccff0000c8c8c8c8c8c8c8c8aa88aa88aa88aa88a8a8aaaaa8a8aaaa54fc54fc54fc54fc444444444444444430ba30ba30ba30ba0f0c0f0c0f0c0f0c0a0aaaaa0a0aaaaa0500050005000500ffffaaaaaaaaaaaaffff00aaffff00aaff55ff00ff55ff00f5fff0f0f5fff0f0ccffccccccffccccafafaaaaafafaaaa5f005f005f005f005af05af05af05af0555555555050505030103010301030101f1f00001f1f0000ffffffffe0e0e0e0fafafafafaf0faf0ee44ee44ee44ee44bbaabbaabbaabbaa888a888a888a888a5a5a5a5a5a5a5a5a55aa55aa55aa55aa222022202220222000fa00fa00fa00fa00000000aa00aa00fefcfefcfefcfefcfef0fef0fef0fef0fcfcccccfcfcccccf5f0f5f0f5f0f5f0afaaafaaafaaafaa888888888888888855ff55ff50f050f00200020002000200f8faf8faf8faf8faf5f5f0f0f5f5f0f03333333322002200ff00ff00f000f000cfcfcccccfcfcccc33333333303030300e0c0e0c0e0c0e0c00f000f000f000f0ffffffffaa000000c0e0c0e0c0e0c0e0000a000a000a000affff0000aaaa0000f500f500f500f500eee0eee0eee0eee0cfcccfcccfcccfcc5f5500005f55000050fa50fa50fa50fa0e000e000e000e00ffaaffaaffaaffaafcfefcfefcfefcfe32103210321032108a8a8a8a8a8a8a8a00000000f0f0f0f0faf0f0f0faf0f0f0ba30ba30ba30ba303230303032303030ffffa0aaffffa0aa5fff00005fff00000f0f0f0f0a000a000202020202020202ffffffffaaaaaaaaffff00000f0f0000ffccffccffccffccfa50fa50fa50fa50ff00ff00aa00aa00af00af00af00af00a000a000a000a0000000ffff0000aa00f2f0f2f0f2f0f2f0cecececececececeaaaa0000aaaa0000aa00aaaaaa00aaaaaa000000aa000000ffffffffcccccccc77550000775500000300030003000300ffffffffa0a0a0a0f0f00000f0f00000a8a8a8a8a8a8a8a80c0e0c0e0c0e0c0ef0faf0faf0faf0fac8c0c8c0c8c0c8c000000000ff00ff00ececeeeeececeeee44ee44ee44ee44ee00000000aaaaaaaaeccceccceccceccc00ff000000ff0000ffffffff22002200a8aaa8aaa8aaa8aaffff0000ff000000fff0fff0fff0fff0ffffffffff00ff00fffffffff0f0f0f055ff000055ff00005050505050505050ffffffff0a000a00ff000000ff00000000ee00ee00ee00eeaaaaaaaaa0a0a0a0aaa0aaa0aaa0aaa055005500550055003333000033330000f3f0f3f0f3f0f3f033303330333033305555000055550000aaaaaaaaaa00aa000aaa0aaa0aaa0aaaa0a0aaaaa0a0aaaaaa00ff00aa00ff000f0f00000f0f0000fa00fa00fa00fa0032323232323232325f5f00005f5f0000fafafafafafafafaff550000ff550000ffff0000aa000000f000f000f000f000eceeeceeeceeecee50f050f050f050f00a000a000a000a00eecceecceecceecc55ff55ff0000000022002200220022000e0e0e0e0e0e0e0eee00ee00ee00ee00e0e0e0e0e0e0e0e02222222222222222a0aaa0aaa0aaa0aa0f000f000f000f00cceecceecceecceea0a0a0a0a0a0a0a088aa88aa88aa88aa330033003300330032303230323032303030303030303030fcfcfcfcfcfcfcfceeeeeeeeeeeeeeeeecececececececec0a0a0a0a0a0a0a0afaf0faf0faf0faf0ffffffffaa00aa0000aa00aa00aa00aaaa00aa00aa00aa00ff00ff00ff00ff00ccccccccccccccccffffffff00000000ffff0000ffff0000f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaa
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
def s0_P : List (List Nat) := [[0,9,14]]
def s0_d_2 := dS 90 [0xe5d6803b1e413fb4134ce4134d4e1328ea43d9013054d1309d013038130a3e43044d2f3041dd304bdd322d4813]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s0_P 0 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 15 = s0_d_2.length := by decide +kernel
def s0_d_3 := dS 76 [0x680414e5d0414041584089d414ea0414280414041b94a8041414d0414e8041404481422d0414]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 15) (nx := s0_x_2) (dH s0_P 0 18 [0x2ddddd1ddddddddd0d]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 12 = s0_d_3.length := by decide +kernel
def s0_d_4 := dS 4 [0x413]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 12) (nx := s0_x_3) (dH s0_P 0 12 [0xdddddddddddd]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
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
def s1_P : List (List Nat) := []
def s1_d_1 := dS 10 [0xd4e120a3e2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s1_P 0 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := by decide +kernel
def s1_d_2 := dS 22 [0x68013089d1314d01304813]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (dH s1_P 0 2 [0xdd]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := by decide +kernel
def s1_d_3 := dS 4 [0x413]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (dH s1_P 0 4 [0xdddd]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 2893606913523066920
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,32]
def s2_QM : List Nat := [1,2,4,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 63 2 6 64 65 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1]]
def s2_d_1 := dS 11 [0x28e8222da82]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s2_P 0 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := by decide +kernel
def s2_d_2 := dS 21 [0x28043a8043e801322d013]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (dH s2_P 0 4 [0x10dd]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := by decide +kernel
def s2_d_3 := dS 4 [0x413]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (dH s2_P 0 4 [0xdddd]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 3182967604875373612
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32]
def s3_QM : List Nat := [1,2,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_1 := dS 9 [0x2dd124f82]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s3_P 0 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := by decide +kernel
def s3_d_2 := dS 20 [0xea413a8413e841344813]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (dH s3_P 0 2 [0xdd]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := by decide +kernel
def s3_d_3 := dS 4 [0x413]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (dH s3_P 0 4 [0xdddd]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 3327647950551526958
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32]
def s4_QM : List Nat := [1,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 := dS 4 [0x413]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s4_P 0 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 4485090715960753726
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,16,32]
def s5_QM : List Nat := [1,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_1 := dS 9 [0x8c124bdd2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s5_P 0 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := by decide +kernel
def s5_d_2 := dS 20 [0x2841341b93e841344813]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (dH s5_P 0 2 [0xdd]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := by decide +kernel
def s5_d_3 := dS 4 [0x413]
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
def s6_d_2 := dS 4 [0x413]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s6_P 0 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 198161407307416256
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[6,7,9],[0,1,2,3,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [64,128,512]
def s7_QM : List Nat := [1,2,4,8,16,32,256,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 8191 3 13 8192 67117057 549755813887 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_5 := dS 5 [0x4154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s7_P 1 1 [0xeee]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 209983536720642794
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,5,6,7,9],[0,2,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,32,64,128,512]
def s8_QM : List Nat := [1,4,16,256,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 1023 6 10 1024 1127000493261825 1152921504606846975 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_4 := dS 5 [0x4154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s8_P 0 0 []) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 282042230286975978
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,5,6,7,8,9],[0,2,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,32,64,128,256,512]
def s9_QM : List Nat := [1,4,16,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_5 := dS 5 [0x4154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s9_P 1 1 [0xaee]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 623758066183571624
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,32,128,2048]
def s10_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 4095 4 12 4096 68736258049 281474976710655 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 := dS 5 [0x4154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s10_P 0 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 646276407923050744
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s11_B s4_B s4_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,16,32,64,128,2048]
def s11_QM : List Nat := [1,2,4,256,512,1024,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 := dS 5 [0x4154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s11_P 1 1 [0x0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 777445748555516618
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s12_B s6_B s6_L (by decide +kernel)
def s12_Z : List SliceD := [(71777214294589695,3,[1,0,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,64,128,512,2048]
def s12_QM : List Nat := [1,4,16,32,256,1024,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_3 := dS 5 [0x4154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s12_P 1 1 [0x0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 786453085251308266
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,32,64,128,512,2048]
def s13_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 := dS 5 [0x4154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s13_P 0 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 791519712142691068
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s14_B s3_B s3_L (by decide +kernel)
def s14_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,4,5,6,7,9,11],[0,1,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,16,32,64,128,512,2048]
def s14_QM : List Nat := [1,2,256,1024,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 := dS 5 [0x4154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s14_P 1 1 [0x6e]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 1776697163244902568
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s15_B s4_B s4_L (by decide +kernel)
def s15_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false),(3689348814741910323,4,[2,0,3],false),(17361641481138401520,4,[0,1,3],false),(12297829382473034410,3,[1,2,3],false)]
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
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(1,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(1,[(0,0,1)]),(0,[(3,0,2)]),(1,[(2,0,1)]),(0,[(3,1,2)]),(1,[(0,0,2)]),(1,[(0,0,1),(0,0,2)]),(0,[(0,1,2)]),(2,[(3,1,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,5,7,11,12],[0,1,2,4,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,32,128,2048,4096]
def s15_QM : List Nat := [1,2,4,16,64,256,512,1024,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 16 16 2047 5 11 2048 17600780175361 36028797018963967 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[2,0,3,1,4,12,6,8,13,7,5,11,17,9,10,16],[18,19,20,21,26,27,14,15,23,24,25,28,30,31]]
def s15_d_2 := dS 15 [0x2a38893388996d3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s15_P 16 1 [0x8]) s15_cfg (LevelN_nil true s15_T 1) rfl rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
theorem s15_n_2 : 2 = s15_d_2.length := by decide +kernel
def s15_d_3 := dS 126 [0x2a71e414ece0891407b891468089b5d4a0d048942aa84894a848996d409da8089403889303889540438894a8038894e868089481d041dd41bd0489404f8894]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 2) (nx := s15_x_2) (dH s15_P 16 12 [0x2a85a4dd848844]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 16 = s15_d_3.length := by decide +kernel
def s15_d_4 := dS 167 [0x17d04891504891b5d571e0489152a0489150489196d5bc0489156804894a0d04155042dd155a80489468a8045509da801550381540438155a8038155e8048915e8680155041dd1551bd041550448891504f8155]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 16) (nx := s15_x_3) (dH s15_P 16 72 [0xdaca101b3b9aad0101d50b3a5d5d7a51100ba2ad0dd8811fa2aea9a8a0077d0e4dd474d77d37a02ad0dd405a4d4]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 21 = s15_d_4.length := by decide +kernel
def s15_d_5 := dS 41 [0x489146804155ea04155a804155e8041550448155]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 21) (nx := s15_x_4) (dH s15_P 16 121 [0xe12b2e0d5d51e0ba0dddd59a2a500d1a1e030aa8a31e1a3300d226a0e00e24a4a3a1120232d0e200d90d020e0771e92233d6addd3006d66d332231e6d00d22330ad1e0a200d44231e233]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 6 = s15_d_5.length := by decide +kernel
def s15_d_6 := dS 5 [0x4154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 6) (nx := s15_x_5) (dH s15_P 16 19 [0x1e1d2e1d0031e1d00d3dd3]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_l_6 (by decide +kernel)

def s16_T : Nat := 3092331279373970154
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s16_B s4_B s4_L (by decide +kernel)
def s16_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,32,64,128,512,2048,8192]
def s16_QM : List Nat := [1,4,16,256,1024,4096,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 := dS 5 [0x4154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s16_P 1 1 [0x0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 3093457196460944110
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,32,64,128,512,2048,8192]
def s17_QM : List Nat := [1,16,256,1024,4096,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_3 := dS 5 [0x4154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s17_P 0 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 3380566053639302890
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s18_B s4_B s4_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(17361641481138401520,3,[0,1,3],false),(18374966859414961920,3,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192]
def s18_QM : List Nat := [1,4,16,256,4096,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 4 4 127 9 7 128 72624976668147841 9223372036854775807 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,3,2]]
def s18_d_4 := dS 7 [0x489155]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s18_P 4 1 [0x2]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 1 = s18_d_4.length := by decide +kernel
def s18_d_5 := dS 5 [0x4154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 1) (nx := s18_x_4) (dH s18_P 4 7 [0x322d9e1ae]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 12162156373492672712
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s19_B s6_B s6_L (by decide +kernel)
def s19_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,6,7,11,13,15],[0,1,2,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,64,128,2048,8192,32768]
def s19_QM : List Nat := [1,2,4,16,32,256,512,1024,4096,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 := dS 5 [0x4154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s19_P 1 1 [0xe]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 16918030148870662856
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s20_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3 := dS 5 [0x4154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s20_P 0 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 3088012767066248
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s21_B s7_B s7_L (by decide +kernel)
def s21_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,7,11,12,13,14,15,17,19],[0,1,2,4,5,6,8,9,10,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,128,2048,4096,8192,16384,32768,131072,524288]
def s21_QM : List Nat := [1,2,4,16,32,64,256,512,1024,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_6 := dS 6 [0x41525]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s21_P 1 1 [0x1cee]) s21_cfg (LevelN_nil true s21_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T : Nat := 3092909029784828
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,0,4),(3,17,25),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s22_B s14_B s14_L (by decide +kernel)
def s22_Z : List SliceD := [(71777214294589695,5,[0,1,2,4],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,4,5,6,7,10,11,12,13,14,15,17,19],[0,1,8,9,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,16,32,64,128,1024,2048,4096,8192,16384,32768,131072,524288]
def s22_QM : List Nat := [1,2,256,512,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_5 := dS 6 [0x41525]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s22_P 1 1 [0x1ee]) s22_cfg (LevelN_nil true s22_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 38556058864122504
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,1,9),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (281470681808895,4,[3,0,1,2],false) := mkSlice (w := 0) s23_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s23_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s23_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (723401728380766730,3,[1,3,4],false) := mkSlice (w := 1) s23_B s4_B s4_L (by decide +kernel)
def s23_Z : List SliceD := [(281470681808895,4,[3,0,1,2],false),(14757395258967641292,4,[0,2,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(723401728380766730,3,[1,3,4],false)]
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
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[3,7,9,11,12,13,14,15,19,23],[0,1,2,4,5,6,8,10,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,128,512,2048,4096,8192,16384,32768,524288,8388608]
def s23_QM : List Nat := [1,2,4,16,32,64,256,1024,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 4 4 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[3,0,2,1,4]]
def s23_d_3 := dS 9 [0xd4d1fd014]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s23_P 4 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 1 = s23_d_3.length := by decide +kernel
def s23_d_4 := dS 16 [0xd4d041551fd01525]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 1) (nx := s23_x_3) (dH s23_P 4 2 [0x4d]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 2 = s23_d_4.length := by decide +kernel
def s23_d_5 := dS 6 [0x41525]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 2) (nx := s23_x_4) (dH s23_P 4 10 [0xd11220d31e0]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 66146525053124586
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s24_B s11_B s11_L (by decide +kernel)
def s24_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,5,6,7,8,9,10,11,12,13,14,15,17,19,21,22,23],[0,2,4,16,18,20,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608]
def s24_QM : List Nat := [1,4,16,65536,262144,1048576,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 := dS 6 [0x41525]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s24_P 1 1 [0x0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 198383508656278720
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,24,25),(1,4,6),(2,2,6),(3,2,10),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s25_B s15_B s15_L (by decide +kernel)
def s25_Z : List SliceD := [(12297829382473034410,7,[1,2,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[6,7,10,11,14,15,22,23,25],[0,1,2,3,4,5,8,9,12,13,16,17,18,19,20,21,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [64,128,1024,2048,16384,32768,4194304,8388608,33554432]
def s25_QM : List Nat := [1,2,4,8,16,32,256,512,4096,8192,65536,131072,262144,524288,1048576,2097152,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_7 := dS 6 [0x41525]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 0) (nx := []) (dH s25_P 1 1 [0x22ee]) s25_cfg (LevelN_nil true s25_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 210261713162534890
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s26_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (1085102592571150095,4,[0,3,1,4],false) := mkSlice (w := 0) s26_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (4919131752989213764,3,[2,3,4],false) := mkSlice (w := 2) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (5787213827046133840,3,[1,3,4],false) := mkSlice (w := 4) s26_B s4_B s4_L (by decide +kernel)
def s26_Z : List SliceD := [(18446462603027742720,5,[0,1,2,3],false),(1085102592571150095,4,[0,3,1,4],false),(3472328296227680304,3,[0,3,4],false),(4919131752989213764,3,[2,3,4],false),(5787213827046133840,3,[1,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_4
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,5,6,7,8,9,10,11,12,13,14,15,17,19,21,22,23,25],[0,2,4,16,18,20,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,8,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432]
def s26_QM : List Nat := [1,4,16,65536,262144,1048576,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 5 5 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,2,3,4,1,5,7]]
def s26_d_4 := dS 26 [0x8a041ca50415b13f5041cad0d5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s26_P 5 0 []) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 3 = s26_d_4.length := by decide +kernel
def s26_d_5 := dS 24 [0x41ca558a0415260415d0d26]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 3) (nx := s26_x_4) (dH s26_P 5 12 [0x65d41120dd]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 3 = s26_d_5.length := by decide +kernel
def s26_d_6 := dS 6 [0x41525]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 3) (nx := s26_x_5) (dH s26_P 5 25 [0x1e0d2e014141e02122e11e0d2d1e32e2]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 282300615519563498
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (6148914691236517205,7,[1,2,3,4],false) := mkSlice (w := 0) s27_B s15_B s15_L (by decide +kernel)
def s27_Z : List SliceD := [(6148914691236517205,7,[1,2,3,4],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,5,6,7,9,10,11,13,14,15,17,19,21,22,23,24,25],[0,2,4,8,12,16,18,20,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608,16777216,33554432]
def s27_QM : List Nat := [1,4,16,256,4096,65536,262144,1048576,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_7 := dS 6 [0x41525]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 0) (nx := []) (dH s27_P 1 1 [0x1aee]) s27_cfg (LevelN_nil true s27_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 8 := lowSearch s27_B s27_l_7 (by decide +kernel)

def s28_T : Nat := 623969172416153768
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13),(4,14,30)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (281470681808895,5,[1,0,2,3],false) := mkSlice (w := 0) s28_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (12297829382473034410,4,[1,2,4,3],false) := mkSlice (w := 1) s28_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s28_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s28_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (18374966859414961920,4,[1,0,2,4],false) := mkSlice (w := 8) s28_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (264913582878960,3,[1,0,3],false) := mkSlice (w := 4) s28_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6 : SliceProp true s28_R s28_T (12297641735351828480,3,[1,2,3],false) := mkSlice (w := 17) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_7 : SliceProp true s28_R s28_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_8 : SliceProp true s28_R s28_T (14699973487531969536,3,[0,2,4],false) := mkSlice (w := 10) s28_B s4_B s4_L (by decide +kernel)
def s28_Z : List SliceD := [(281470681808895,5,[1,0,2,3],false),(12297829382473034410,4,[1,2,4,3],false),(14757395258967641292,4,[0,2,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(18374966859414961920,4,[1,0,2,4],false),(264913582878960,3,[1,0,3],false),(12297641735351828480,3,[1,2,3],false),(13889313184910721216,3,[0,3,4],false),(14699973487531969536,3,[0,2,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_8
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,5,7,11,14,15,19,21,23,27],[0,1,2,4,6,8,9,10,12,13,16,17,18,20,22,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [8,32,128,2048,16384,32768,524288,2097152,8388608,134217728]
def s28_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 9 9 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[7,8,0,6,5,1,2,3,4,9,10,11]]
def s28_d_3 := dS 31 [0x4ae0154ced2a414048975e4d4d2a414]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s28_P 9 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 4 = s28_d_3.length := by decide +kernel
def s28_d_4 := dS 58 [0x475e155ced0489152a489125489196d25d4d0489152a41525a8048925]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 4) (nx := s28_x_3) (dH s28_P 9 8 [0xad1a0ad9dd]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 7 = s28_d_4.length := by decide +kernel
def s28_d_5 := dS 71 [0xd4d04155c4d0415581d0412504891250489152658e041556041526a804152622d041526]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 7) (nx := s28_x_4) (dH s28_P 9 57 [0x11a3322d311003343221e03e100e100d4112e09ddd4132d31e03311002233d3]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 9 = s28_d_5.length := by decide +kernel
def s28_d_6 := dS 6 [0x41525]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 9) (nx := s28_x_5) (dH s28_P 9 35 [0x2d2e2d0e244d11dd2d1e21e11e02e388d577d566d]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T : Nat := 624022086413252808
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,4,12),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s29_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s29_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (281470681808895,4,[2,1,0,3],false) := mkSlice (w := 0) s29_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s29_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s29_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s29_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_7 : SliceProp true s29_R s29_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s29_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_8 : SliceProp true s29_R s29_T (67555025218437360,3,[0,1,4],false) := mkSlice (w := 4) s29_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_9 : SliceProp true s29_R s29_T (12249977906276641280,3,[1,2,4],false) := mkSlice (w := 9) s29_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_10 : SliceProp true s29_R s29_T (12297641735351828480,3,[1,2,3],false) := mkSlice (w := 17) s29_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_11 : SliceProp true s29_R s29_T (14699973487531969536,3,[0,2,4],false) := mkSlice (w := 10) s29_B s4_B s4_L (by decide +kernel)
def s29_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false),(71777214294589695,5,[0,1,2,4],false),(281470681808895,4,[2,1,0,3],false),(18374966859414961920,4,[0,1,2,4],false),(18446462603027742720,4,[0,1,2,3],false),(2459565876494606882,4,[2,3,4],false),(3472328296227680304,4,[0,3,4],false),(11574427654092267680,4,[1,3,4],false),(67555025218437360,3,[0,1,4],false),(12249977906276641280,3,[1,2,4],false),(12297641735351828480,3,[1,2,3],false),(14699973487531969536,3,[0,2,4],false)]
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
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(6,[(0,0,2)]),(0,[(0,1,3),(1,0,4)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[3,6,7,11,12,13,14,15,19,21,23,27],[0,1,2,4,5,8,9,10,16,17,18,20,22,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [8,64,128,2048,4096,8192,16384,32768,524288,2097152,8388608,134217728]
def s29_QM : List Nat := [1,2,4,16,32,256,512,1024,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 14 14 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[6,7,11,1,10,8,2,5,0,9,12,16,4,3,13,17],[21]]
def s29_d_4 := dS 20 [0x1ae41525962f0c152d55]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s29_P 14 0 []) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 2 = s29_d_4.length := by decide +kernel
def s29_d_5 := dS 116 [0x48c2f1526049c2f1526c4d0415413f6c4d53e4155c4d6b0415653e41525040c15c13f600c152d55040c157ad6c4d040c550152d525172f41525]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 2) (nx := s29_x_4) (dH s29_P 14 37 [0x6200d1420e02114410e43e12e064ad660e10e43e0221e0a]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 12 = s29_d_5.length := by decide +kernel
def s29_d_6 := dS 98 [0x6b041526041527ad6c4d04155c4d041526040c155040c152681d0412581d04152604891257a041526041523ed60415fc26]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 12) (nx := s29_x_5) (dH s29_P 14 212 [0x30e26a6232230e2d001e22e933220e45522d45a231e23e47e001ee154d501a2e0d2e1d4450e01a64e03e10e5223661e0d442e12e0556d501a9e0d00de165d55d62e00e5223445e0d6005e17e0de15252331e02e92323e5332e00e1554420e01e22e93e01e3036e03e35e1335e13e00e62e20e00e21e7001e25e00e62e02e7d1e462a2a63a36e01e32e05e7]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_x_6 := toC16 s29_d_6
theorem s29_n_6 : 12 = s29_d_6.length := by decide +kernel
def s29_d_7 := dS 6 [0x41525]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := levelStep_fast (nl := 12) (nx := s29_x_6) (dH s29_P 14 26 [0xd3d30dd0dd0dd0d3d0d030d2e000ee]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 8 := lowSearch s29_B s29_l_7 (by decide +kernel)

def s30_T : Nat := 17215832976402345184
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
def s30_Z : List SliceD := []
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := fun _ h => by cases h
def s30_C : List (Nat × List (Nat × Nat × Nat)) := []
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[5,6,7,10,11,13,14,15,17,19,21,22,23,25,26,27,29,30,31],[0,1,2,3,4,8,9,12,16,18,20,24,28])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [32,64,128,1024,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s30_QM : List Nat := [1,2,4,8,16,256,512,4096,65536,262144,1048576,16777216,268435456]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 0 0 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := []
def s30_d_4 := dS 6 [0x41525]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s30_P 0 0 []) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def stop_T : Nat := 6340858175249465568
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,5,13),(4,9,25),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (4294967295,8,[4,2,1,0,3],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3689348814741910323,8,[4,5,0,2,3],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (18446462603027742720,8,[5,2,1,0,3],false) := mkSlice (w := 16) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (1085102592571150095,7,[5,4,0,3,1],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18374966859414961920,7,[4,5,1,2,0],false) := mkSlice (w := 8) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18446744069414584320,7,[4,2,1,0,3],false) := mkSlice (w := 32) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (4294901760,7,[2,1,0,3],false) := mkSlice (w := 16) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (281470681808895,6,[2,1,5,0,3],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (12297829382473034410,6,[4,5,2,1,3],false) := mkSlice (w := 1) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (4278255360,6,[4,2,1,0],false) := mkSlice (w := 8) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (3689292520605548544,6,[5,0,2,3],false) := mkSlice (w := 16) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (18374686483949813760,6,[5,2,1,0],false) := mkSlice (w := 24) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (71777214294589695,5,[2,5,0,4,1],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (17361641481138401520,5,[1,5,4,0,3],false) := mkSlice (w := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (217020518514230019,5,[4,5,0,3],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (2459565876494606882,5,[4,5,2,3],false) := mkSlice (w := 1) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (18374966855136706560,5,[4,2,1,0],false) := mkSlice (w := 40) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (4278190080,5,[1,2,0],false) := mkSlice (w := 24) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (1095216660735,4,[0,2,1,5],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (14355442858917939,4,[5,0,2,4],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (723401728380766730,4,[5,4,3,1],false) := mkSlice (w := 1) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (1080880403494997760,4,[4,5,0,1],false) := mkSlice (w := 8) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (3674993371882992384,4,[4,5,0,2],false) := mkSlice (w := 8) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (572662306,4,[4,2,3],false) := mkSlice (w := 1) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (858980352,4,[0,2,3],false) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (2863267840,4,[2,1,3],false) := mkSlice (w := 17) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (2459528347070365696,4,[5,2,3],false) := mkSlice (w := 17) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (61680,3,[1,0,3],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (4042260480,3,[1,0,3],false) := mkSlice (w := 20) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (225176545394688,3,[2,0,3],false) := mkSlice (w := 34) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (264913582817280,3,[1,0,3],false) := mkSlice (w := 36) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (144680345676153346,3,[4,5,3],false) := mkSlice (w := 1) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (723390690314813440,3,[5,3,1],false) := mkSlice (w := 17) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (868082073854803968,3,[4,0,3],false) := mkSlice (w := 34) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (1080863910820577280,3,[5,0,1],false) := mkSlice (w := 24) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (3472275313511104512,3,[5,0,3],false) := mkSlice (w := 20) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (3472328295419215872,3,[4,0,3],false) := mkSlice (w := 36) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (3674937296789962752,3,[5,0,2],false) := mkSlice (w := 24) stop_B s4_B s4_L (by decide +kernel)
def stop_Z : List SliceD := [(4294967295,8,[4,2,1,0,3],false),(3689348814741910323,8,[4,5,0,2,3],false),(18446462603027742720,8,[5,2,1,0,3],false),(1085102592571150095,7,[5,4,0,3,1],false),(18374966859414961920,7,[4,5,1,2,0],false),(18446744069414584320,7,[4,2,1,0,3],false),(4294901760,7,[2,1,0,3],false),(281470681808895,6,[2,1,5,0,3],false),(12297829382473034410,6,[4,5,2,1,3],false),(4278255360,6,[4,2,1,0],false),(3689292520605548544,6,[5,0,2,3],false),(18374686483949813760,6,[5,2,1,0],false),(71777214294589695,5,[2,5,0,4,1],false),(17361641481138401520,5,[1,5,4,0,3],false),(217020518514230019,5,[4,5,0,3],false),(2459565876494606882,5,[4,5,2,3],false),(18374966855136706560,5,[4,2,1,0],false),(4278190080,5,[1,2,0],false),(1095216660735,4,[0,2,1,5],false),(14355442858917939,4,[5,0,2,4],false),(723401728380766730,4,[5,4,3,1],false),(1080880403494997760,4,[4,5,0,1],false),(3674993371882992384,4,[4,5,0,2],false),(572662306,4,[4,2,3],false),(858980352,4,[0,2,3],false),(2863267840,4,[2,1,3],false),(2459528347070365696,4,[5,2,3],false),(61680,3,[1,0,3],false),(4042260480,3,[1,0,3],false),(225176545394688,3,[2,0,3],false),(264913582817280,3,[1,0,3],false),(144680345676153346,3,[4,5,3],false),(723390690314813440,3,[5,3,1],false),(868082073854803968,3,[4,0,3],false),(1080863910820577280,3,[5,0,1],false),(3472275313511104512,3,[5,0,3],false),(3472328295419215872,3,[4,0,3],false),(3674937296789962752,3,[5,0,2],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(6,[(3,1,2)]),(2,[(0,1,3)]),(0,[(0,1,3)]),(1,[(0,2,3)]),(6,[(0,0,2)]),(1,[(2,2,3)]),(2,[(3,1,3)]),(0,[(3,1,3)]),(6,[(3,0,2)]),(1,[(0,2,4)]),(2,[(0,3,4)]),(0,[(0,3,4)]),(6,[(0,2,3)]),(1,[(2,2,4)]),(0,[(1,1,2)]),(6,[(1,0,1)]),(0,[(2,1,2)]),(6,[(2,0,1)]),(1,[(1,3,4)]),(1,[(3,3,4)]),(1,[(1,1,3)]),(1,[(1,1,4)]),(1,[(3,1,4)]),(3,[(2,2,4)]),(4,[(1,2,4)]),(4,[(3,3,4)]),(3,[(0,2,3)]),(3,[(2,2,3)]),(3,[(2,3,4)]),(3,[(2,1,4)]),(11,[(1,2,3)]),(4,[(3,2,4)]),(11,[(3,2,3)]),(9,[(0,1,3)]),(5,[(0,3,4)]),(2,[(0,1,3),(0,3,4)]),(0,[(0,1,3),(0,3,4)]),(4,[(1,3,4)]),(4,[(1,2,3)]),(0,[(3,1,3),(2,4,5)]),(11,[(3,1,3)]),(9,[(3,1,3)]),(0,[(0,3,4),(0,1,5)]),(1,[(0,2,4),(1,3,5)]),(2,[(0,3,4),(1,1,5)]),(0,[(0,3,4),(1,1,5)]),(0,[(0,3,4),(3,1,5)]),(0,[(0,3,4),(2,1,5)]),(1,[(0,2,4),(1,1,5)]),(1,[(2,2,4),(0,2,4)]),(1,[(1,3,4),(0,2,4)]),(6,[(0,2,3),(1,1,4)]),(6,[(0,2,3),(1,0,4)]),(2,[(0,3,4),(3,1,5)]),(6,[(0,2,3),(2,0,4)]),(6,[(0,2,3),(1,0,1)]),(6,[(2,0,1),(0,2,3)]),(11,[(1,1,2)]),(9,[(1,1,2)]),(9,[(2,1,2)]),(1,[(2,2,4),(3,3,4)]),(1,[(2,2,4),(1,3,5)]),(1,[(2,2,4),(2,0,5)]),(6,[(2,2,3),(1,0,1)]),(6,[(2,2,3),(2,0,1)]),(7,[(2,3,4)]),(9,[(0,2,3)]),(17,[(0,0,2)]),(10,[(0,2,3)]),(17,[(3,1,2)]),(1,[(3,3,4),(2,2,5)]),(17,[(0,1,2)]),(3,[(0,0,2)]),(3,[(0,0,3)]),(3,[(2,3,4),(0,2,3)]),(3,[(0,2,3),(3,4,5)]),(3,[(0,2,3),(1,0,5)]),(4,[(1,2,4),(3,3,5)]),(2,[(3,2,3),(0,3,4),(1,0,6)]),(26,[(1,0,2)]),(23,[(0,0,2)]),(25,[(1,0,1)]),(3,[(0,0,1)]),(23,[(2,0,1)]),(6,[(0,2,3),(0,0,2)]),(26,[(1,0,1)]),(3,[(0,2,3),(2,0,5)]),(2,[(0,1,3),(0,3,4),(1,1,6)]),(0,[(0,1,3),(0,3,4),(1,1,6)]),(9,[(1,1,3)]),(9,[(1,2,3)]),(9,[(3,2,3)]),(6,[(0,2,3),(0,0,4)]),(11,[(1,1,3)]),(9,[(2,1,3)]),(6,[(0,2,3),(3,1,4)]),(3,[(0,2,3),(0,0,2)]),(2,[(0,3,4),(1,1,5),(3,2,6)]),(0,[(0,3,4),(1,1,5),(3,2,6)]),(6,[(0,2,3),(3,0,4)]),(0,[(0,3,4),(3,1,5),(2,1,5)]),(1,[(0,2,4),(1,1,5),(0,0,6)]),(9,[(0,1,2)]),(9,[(0,1,3),(1,2,4)]),(2,[(0,1,3),(1,2,5)]),(6,[(0,0,2),(1,1,4)]),(4,[(1,3,4),(3,2,5)]),(9,[(3,1,3),(2,1,3)]),(3,[(2,3,4),(0,2,3),(2,0,6)]),(3,[(0,2,3),(3,4,5),(2,2,6)]),(6,[(0,2,3),(0,1,4)]),(3,[(0,2,3),(3,4,5),(2,0,5)]),(6,[(0,2,3),(2,0,4),(3,0,4)]),(5,[(0,3,4),(1,0,3)]),(5,[(3,0,3),(0,3,4)]),(2,[(0,3,4),(0,1,3),(1,2,6)]),(6,[(0,0,2),(1,1,4),(0,2,3)]),(6,[(0,0,2),(2,1,4),(0,2,3)]),(7,[(2,1,3)]),(9,[(2,2,3)]),(17,[(0,1,2),(1,0,3)]),(17,[(3,0,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[5,6,7,14,21,22,23,25,30,33,35,37,38,39,46,48,49,50,51,52,53,54,55,56,57,58,60,62],[0,1,2,3,4,8,9,10,11,12,13,15,16,17,18,19,20,24,26,27,28,29,31,32,34,36,40,41,42,43,44,45,47,59,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [32,64,128,16384,2097152,4194304,8388608,33554432,1073741824,8589934592,34359738368,137438953472,274877906944,549755813888,70368744177664,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,144115188075855872,288230376151711744,1152921504606846976,4611686018427387904]
def stop_QM : List Nat := [1,2,4,8,16,256,512,1024,2048,4096,8192,32768,65536,131072,262144,524288,1048576,16777216,67108864,134217728,268435456,536870912,2147483648,4294967296,17179869184,68719476736,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,140737488355328,576460752303423488,2305843009213693952,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 160 160 68719476735 28 36 68719476736 (ofL [68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[23,17,25,31,26,18,34,29,27,33,36,14,19,32,16,64],[3,50,7,107,47,22,72,63,95,10,6,46,109,65,35,37],[51,5,75,43,42,68,62,71,57,1,87,30,81,100,119,53],[78,55,114,69,105,97,24,117,66,96,70,118,38,61,122,92],[143,86,121,56,108,115,131,76,21,84,124,113,130,132,79,90],[67,41,88,83,144,137,82,154,28,127,91,112,4,99,141,135],[73,58,89,94,101,93,133,136,147,106,98,48,123,39,103,475],[160,174,102,129,59,398,0,410,80,128,161,49,163,395,44,353],[546,52,110,164,185,399,2,12,45,139,372,423,547,11,15,77],[85,206,217,247,249,292,362,442,579,823,9,120,134,162,165,166],[169,173,203,211,248,254,346,403,404,443,477,479,125,179,191,197],[199,205,226,239,400,405,421,424,447,472,478,524,754,54,111,175],[176,177,180,181,189,190,192,193,196,198,201,207,228,229,238,255],[256,257,266,278,281,289,304,308,318,322,325,350,401,402,407,409],[412,414,417,419,437,445,446,450,456,471,476,578,740,744,796,865],[1131,40,60,104,140,167,172,182,183,186,187,200,208,212,227,231],[233,242,243,244,259,282,290,294,305,309,314,320,324,331,333,347],[351,363,369,374,380,397,411,416,418,430,431,451,453,459,467,501],[553,554,555,566,571,602,693,719,720,722,751,763,874,933,1045,1051],[1052,1077,1078,1079,142,149,168,170,171,188]]
def stop_d_3 := dS 35 [0x679147e46ab1808d4679157e463880d08d4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (dH stop_P 160 1 [0x4]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 4 = stop_d_3.length := by decide +kernel
def stop_d_4 := dS 342 [0x7dbd061d35ebd0b813527d61c3d08530d64c3da6d527d61c3d356ab106e3560d61c3d3560d01e6e35d864147e5679150dda56ab18b4d3569a2f1823598641823f5eb67950d35d864157e5679150d08598641923f5693907925d86d9d2356791850d353a41ec99591d6ee042563a38199563880db4d3563818208d551d6d9d23563818623f3563818b3d350c4e5213d50f89e2f53563a4f89959b3a41995986f825b53c986f835986f82085]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 4) (nx := stop_x_3) (dH stop_P 160 16 [0x4c42fedd409ff40fed144d00e42efe]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 35 = stop_d_4.length := by decide +kernel
def stop_d_5_0 := dS 1470 [0xd3812086b6dfa6381365c6381b4d3660381271d6603880d23660e601823660d9d1823616d63818236646d3818236b6d63818236638182b4d3651d63818236396038182660381820866038124ed6603813b3663a38123666c3812364b63812366381b3d3560381a93670381208676381208660e01852360d9d185236703818236763818236390381852603818520867eb03823670386a2366038125b660389c23691d603823660386a236986381236f3d6038236e863a419962904d0123642e021d1536021d26e52369fe015236d2d0f85236afe015236c80c9d5236980f85213d623d980f85360f8c4e52363c0f85353c0f815363c980f85360f8f1d523612e3c015364b0f852360f2d158a936290f2d1a936eb0f2d12360f2d1c0d2367780123670c9d12361960499086604f899086d1d60f8208663a448199663a4f82086196042da69b04199086d1d9b0120869b015820869b3a4120869b0412da6789b012369b018582369b0b8120862960f82086299b0120862960f825b6299b0125b602d9b012369b019c23629986f823698648125b6d2d6481236196045d23619d864236986f8235986f812363c986481366481f1d23688986f8236607912364b64812368860f820869864812086719642086764f82086889b0120867296f8236986f85236280c9d5236d6d0f8523608a2f15236286489c236286486a236d6d6481236,0x6791b923660dcd1236d9d8612367d961a9367b0d612367d96120866b81b92086662f60410866041a23f086a863a419964fe35d6041635d604199651da86cb236604ddd182635d60418267fe6041268bd601236604e92f12691d60421c69864121c67ebc90b8367ebc904367c9046a36462f604108678c9601836c960cb1836c960b81367c90410867c90418363a3803d523603803d52367eb079236669d38123634d63812366381713f2366381208d55ee6381236603895d236ac60381086603819908663a3812086b6d6381208663812b4d08660381993616d63812086646]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 35) (nx := stop_x_4) (dH stop_P 160 110 [0x2a42a11bcfe166fe40d20044c4c00ee1dfebcfed04e1dfe0d066fe0e0d0dd30e02efe46e1dfe1e0d0044002efe72efe765fe2efe77d2efe01fe7440e7d40fe42efe749fe49fe42fed042fed0036fe063fe4063fed2e2efe036fe40fe41e2efed2a42efe36fed24411fe2efe711fe11fe2efe]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 := dS 1483 [0x683c986136689861a4d3698666d1236683c601366066d123698670d12364b64167e364b6791236684b6123637d6b812364b6b812366061dc0d2367bd60b8136d8d6b8123633d98612366b81f1d2363c60b8136a0d6b8123629d0b81236b2d014e123639d8679126396079126683998612673970d41267fb412086acd8641086d864150d086d867912086607912086ac2a641086ac9864108698641a4d0866898612086724d412086986b812086760d01236760d6123669607923668699862366939d80426688869390260ab185236d8641850d36d86791823660791823678663e1236786013b360fd786123678d86123678d86182362a7861823678986123668986182366882f11823678601a9366014e123678b2d01236778390126778396126778012086786012086778612086753d04236a8d53d052367853d0523640d60b8136740d041086740d041836707b12086a8d0185236707b1823620e9861236986491a4d36ea63a41996b0d9861236041ec99086b0d01ec20863a41ec2086b0d6012086702d061d236e6d60419962869acb23628eb6b823628661db8236286b81208628696b8236286b818236c2d045c5d36c2d045d5236079185236c2d0452da62867912360b834e12369868c12360791e9236a80dcd5236b0d01eca9367b0d01a9367d99a1236d960199086f0d04199086d96012da6f0d0412da678f0d01236,0x78601271d6786012da6a8d53d602367853d60236362f60410867840d601836607b66e236ac607b10863907b12086a8d6018236607bc5e236296869390267860125b66898665d126eed986415b668986125b698641a4d5b6986b8125b668986c7d236689869c23691d6aa423691d12d0423669390495826604dd12366015e12366005e12366025e1236ebd8679236679150d35ebd8642366479150d3625d01d60136eb607923660f8792369b079123601d60791366079150d365a4b612365a679d12365a2cd6013698dd2d612365a60e7d236a1d986123632e641236f5d98612366819d61236]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 35) (nx := stop_x_4) (dH stop_P 174 48 [0xd09ff09ff689fe66d609ef73fe0e685fe22efe2efe62efe62efe12efe0409ef87fed73fedd1187fe5d485fedd037fe437fed091f30]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 := dS 1092 [0xd2b2f15236e52f015236bfe015236075d16e52362ad84194d262ad8412da62ad84182363c066d15367f8d012367ebd041367dbd0b813675de0c0d23674b061d236733d3c0136726d0b8136ebd0415364b061d523606d636d1236636dab12366ab1b4d358fd6292f123634d6ab123627d6019908660c82f199086641c3da6d086641c3d6ad08627d6012086cad30d60499630d60499a6d6bad30d64199630d64199c3d639d6041996604dd1208606d1a6120861a6ab1208660ab120866040dd1996604103d9965bd601208627d601993606dfa1a6136fa1a6ab1361a64106e36fa60ab13660d60137e3660d396012660d4a6013660d601208660d8ee601260fd60d6123660d601271d660dfa6013630d696049963fe64123659679150d36d8679194d26dedd8641da6d864150dda6d867912da66079194d26607912da606d1a6182361a6ab1823660ab18236786aa12367857d01236781a6123678601023f36784ee61236786372f1236ebe78612367863c2f12367860124ed6784b61236782cd601361be7801236786012533f6786012ed367843d612367868cd12367812d0123678636d123678673d1236781a618236784b61823660cb12ed3668cdcb1236636dcb12361a6cb182367860141d36787ee012367801e6e23678601c5d3660cb1c5d3678601218d660cb1218d630d60418996ac786010867860199086786019936,0xcee0452360f4e03d5236dee04523625d01d0082f1360d7d79150d36eb079550d365c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 35) (nx := stop_x_4) (dH stop_P 183 47 [0x89fe08dfe0c2f8dfed2efe3d2efe73ae1dfe0e48cfe1174fed74fed1dfe1dfe105fed8afe2d3dd09ef4afe85fe09efd4afed40b8f4ddfbfe]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2))
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 406 = stop_d_5.length := by decide +kernel
def stop_d_6_0 := dS 1512 [0x4237719045a9377190b85237719c804237719042b2377e0d0412377880f8236704816a23772c048123704091a93619045a93604f85a93604091db2370b8091236190b852360b8f852366fd19604237604481990871960420861960412087604f82086d1d6048120876048158208763a4481208759196042376044812da76047a2f123719604182377860481237604818582379b601582379b04120869b60412087599b0412379b041182376fd604123760415d2f2379b60b812372960f823629604812087299b01236299b601237296048125b702d60481237604819c2372960b812372998648123760486d1237d86448123760421d12375a60481237719645237c6d19604237e0d1960423719c8604237196042b2378860f8236604816a237986481236889864812378860f852372c6048123771964236719641237764f8236764815823764481db23719045208604f8520861960452087604f85208788604812087764481208704818585237889b6012379b041520872960f852377296481237299b0152379864815237280486a5237d6d048152372864481208728644818237289b641237282964812372888648123704098b2f123719045a13f2370409121c604091521c71904521c6bac904136c9040913619c9045361963d045237ba03812360380912360380915237190385236e8086d15237e8021d15237290f85236,0x880f809236880f8095237064df8523604813ad523705d0f85236c80486a52370c9d15236980f85236980f8152373c04815363c9804815370481f1d523712e9801523788980f8523704810ed52370ab152363fd04815237079152364b04815237021d1585237ba009158237ba0f8582360f809582360f80958523726d0481536cbd048152377ffd190423751d7190423771904a936719041a937704f8a9367048158a93771904db2377ffd0412377041603f23770f2d1582377290f2d123704f2d1a93604f2d1db2377190b82367190b8123770b8f82367eb048123770481c0d2370b8f2d1236704162d237c6d719042377e0d190]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 406) (nx := stop_x_5) (dH stop_P 160 615 [0xd770b2f0d7f49fe0d5f0afe1e4dd4e4d87fe4c3fe0afed86fe2ad0e485fe71e4765e06fe60e76637fed67fe70a2e346e366000e78e37372e31a3e31a2e0bfe20e0bfe20bfe5e6221e620e60d2f057fe11030d2f4391fe00d1f440ebb44dd2e40091fe0bfe1e40bfe5e60061e46677fec2fe6691fe44dd9e0cd1109e0bfe01e0bfe5e600644600d618fe662a1e11e29e61e203e0c1e06e60e92e089fe4a7a0ccf68fe90fe8ffe2d0e0fdfe2d1e8c0caf0edc8c8c0c1fe228c2e08bfe0066fed75fe18c8c8efedd00c3f076fe88fed8c0c2f037fe50e011fe8dfe1bdfe05a5a8cfe08efebffe338cfe332dd1edcd0d2e074fe0e08afe0110dbffe0d0d00150ba0d1e0c1e11fe004411fe008bfe0bbfe0fffe4411fe11fe73fe00b8f00d8afe01fefe0e0c0fe44bffe4afe1e0c0d0e0cdd4abefe11fed37fe67fe11fe11fe36fe63fed004ababadba40dba037fe6688fe6440021feba1d00d88fe0d1e01e21fe004421fe00bcfe664421fe21fe73fe085fe3e011fe21fe36fe40feba00dd00fefebabad436fed2a2ad4baba607065fe0021fe30fedd0fdfe1e0bfe005e6066febbfe0066223e60066432a2a771e05e92e701e91e0fdfe0bcfe066fe070dfcfe1ddddcdc05a5a0fcfe0e0cd0011bbfe07065fe0d14400dd40fe1ad36fe7d8c05a0039a311fed9a36fe21fed9ad77007700663e200e63e03e31e00e90e4770e40e907,0xe93e42e900e70e03e6771e61e4662e92e47740e9440dcf677d2e977fe11fe64fe90dd0e473fe65fe00d8f40d6f3e449fe]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 1588 [0x915237720d041a937720d0b8123720d6041208720d6041823720d60491237720d641237702d041237e0d0421d5237e5d021d15237a2d021d1523722d021d15237d2d048152370409100d3604095b2f123750e04091237aa409123604091323f3604091fc2f23704091503f23778009123678009162d237040912c33f69be040913607b091236040913b360409184d23750e0415237aa40915237d80409123704091c2f12375a00912369a040912377801523678009152370486d09123704091f9d237ba04162d237ba290091237190453b361904113f523719045e13f3619045d52361904500d361904c1d523719aa4523619d8045237199a045237ba190b8236c6d190409237bae0d1904237190486d5237190421d5237ba1904f9d237ba19c804237e0d19040923719040962d23719c804092371904092b237bae0d04123704f853b3615d0f852363a4f85236083df852366c4f85236ba0b8f823604f80921d237290f809236290f8095237ba04f8213d604f809213d604f8095213d7ba23d04f83623d04f8093623d04f809537b8d04f80923704f80907e237ba0f8382360f838092360f83809523704f821d5237e0d04f80923704f80962d237040921d1237c804f80923704f8092b23704f862d5237e0d04f8523704091213d6040915213d719045213d6ba23d0413623d04091361923d0453619b8d045237ba880f8236,0xf3d038523644d03815237704381a93770479123770b8381237707d04123778803812376043812087604381823760475d123729603812376038491237886038123760381fc237764381237043818523728604120872860418237a2d14d0152377e804d012377e86801a9377e8f5d012377e8011d1237e804d015237e86070d1237e8604199087e8686012087e863a4120874bd60412087e860412da7e860a7d1237e878601237e8686018237e8604912087e86011d1237e8d864123780e6041237e85a601237a2d6041237e8070d152377e86861237e8641db2377e86412087e86801852377e8649123728e8641208728e8641823728e86491237c0e68015237729680123772904125b770419c237729049123798041525b79804]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 406) (nx := stop_x_5) (dH stop_P 221 317 [0x33692fe00604400d6633066d334e0d3d193fed321fe21fed1d0d30e41e00ddf078fe20078fe00c4fe0d4e0445137fe004a00e400edc00e40e0357fed0057fe0055dc4a4a5500e300e304a00e9700ddddbdfe7d1e30e2799227057fe2c03e3110550e4700113ffe3ffe7057fe2c0e7071e0221e30bfe89fe2e2788fe70e470bfe073e01e78e07e61e21e6003e6001e27e60700707e61e49e622745e63e0700e90e4770e40e9070e06e3a66001e90e701e91e070703e33e6220e937e3a73737707046e366000e78e373737707070e077070770701e700771e01e67e205e63e0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 1509 [0x9c960416c96041086c960413087c96041836c960449137c9604131b7c96041fc377c9641367c9604137c90415086c90418536c90415a33f6c91a64136c90ab1536d8641236d8604123778e0381523703852d23f3663e03815237a8e0381536038153b36bbd38152363a38152363a038152376c38152366c038152379cd3815236038152723f6038152e23f60aa2f38152370381013f523769d038152370ca2f381523734d038152374b0381523743e0381523716d0381521b733e038123633e038152370381813f23698e03815360381541d36e4d03812360381dc2360381dc52371ee0381523703866e52360a03812360a038152370381a3d23648e038152603815208d6e8e03812360381c03f23670381236ed770bd03812377038123f23f770381a93670381b3d3670da2f1236707912367038791237bb70381237707d038123703815a93603815b3d3660381236ed70bd6038123716d6381236646d381236b6d638123663812b4d3639603812682d603812376038120866038123087fa603812375c6038123760381823602d60381237603875d1237bb6038123760381231b76b6038123760381ca23707d603812376038117e23716d63815237646d3815237763812367603812373903815263960381527038152086603815208703818523660381852370b82f3815237038c5e5236bae03852360386a52369803815237,0xf2e6041237a86046a23798a864123760b3e41237f3da8604237a86041a937a8604db237a860b812376041ddd5277a8041208735d0415267a8641208735d6041527a80480d523778a80185237a80cb1852377a80418237fbd041852377a8641823739a80418527a8041852087c8ec2d045237beec2d0452376bec2d0523698041521c70a04121c60a041521c7fa604121c75c604121c729604121c760449121c76041ca21c788604121c7c93a041537562f041536c9046a536c998041537c944d041537e4dc904136c9041dc367c9099d1367c90b81367c904b8137701d04136702e04136788c904137c90b8153602e0415363]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 406) (nx := stop_x_5) (dH stop_P 236 603 [0xfe0a9a9acbfedcdcc8fe9a8c889a9a512ac7fe104fe59a980e077800f1f080f0f09afe79fe00f1f0594fe72fe5050edf0a0850ecf1e0ccfe70e60a61e711001104fe10e04fe0e1639fed4accfed33ffe2e2b1d060e8c81e3a8811ff51a75277660e255223630e6d63311bf0e6d336656e63a0e63d30e76611bf5e3a5521e5220e5cbfe5d0e523a5dd55339afe2e523a2e56622e62cbfe39afe3d53a77d5771e8d0e53a3a771e566552550e640e3a1e4c1e51e60054437fe003e06fe24fe24fe3e47665afe1e03e724fe706afe6d24fe24fe6afe0e8cd0e46659fe659fe0665e03e06fe115f64114f7769fe0f6f71e6001ee06fe2e075e32e074e075e06fe01e4c70e07665e008ee06fe3e01e42e6c9fe60e42e60f5f40e60e362a2ad0e63337fe60ebf663660eaf30e766c9fe8e06fe0e0d4344d0330e0109f397fe02e3ad04c002e4c0e62fe00108f62fe96fe06afe0e04c4c10cf107f6695fe05e659fe00d1e4c3e30e010bf0d4106f36bfe00e4c0e10fe0fcf1e24fe8c08c8cd24fedd08c109fddd8c8c008c0fbfc8fec7fe4d06afedd0d59fe0d0d3d6d00d0ddddd5add1e379fe94fe11fe0d0e8f0f6fc5fe00e24fe4d0d0d01e621fe21fe0e6fd092fe00e24fe660624fec7fe694fe1e24fed3e60e0c8fe379fed4337fe3e024fe10fe0edf6e7d8cd090ecf5a5a33d00d0d5a0ddd31e05e06fe3e90eaf0e6f093fe70e6,0x150e6f00ccfe54493fe2504a92fe14a514c9fe04a04a11bf1d37fe9a0e2b1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 := dS 1526 [0x6041e93b367801e95237aa41e9236aa41e952371a41e9236d841e9236d8041e92370791b952375a01e92360dcd152369a054d15237680e3e15237d90153b36f8ed9015237d901c1d5237d9aa15236d9d8015237d99a01523751d7d9012377d901a936b0d01ec2367b0d01ec237041eca9367d901db237041dbec2377b0d012367b0d0b812370b81ec2367c8d9012377d9012b2377d9015a9377b0d015237041e9a936d9015a936b0d01ec52370b81e9236b0d0152366041b999087d96012086f0d0412086f0d6041208759d960123759f0d0412376041b92da7d96011823778601b9237f0d04118237d8641b92375a601b9237c8d9601237d96012b2377d96152377d9612366b81b9236041e92086d90152086d9601520877641b92087f0d0415208709d0153b36a83a403d5237a80403d5237a86c4f7d5237a804f7d5237041b2f152373ca8041537a804f1d5237a804fdd5237a80a0412d5d776fe04136700b2f12367eba80b823778bd0123670b87912377eba8042377a8046a2378bd0152366041ddd26a860495d237aca86041087a8604199087a863a41208735d60412635d60412087a860419937a86041271d7a860480d23778a86018237a860cb1823751da8641823739a86041827a8604182087fbd60418237a8604125b7a86049c23747d604123791da860423769a041218d769a0412087a860413b37f1e6041237,0x286041a9372860b8123772804120877286412087728696423728693904527286904520877286418237728aa41237286aa41237aa4131d523751dc2d045237289de045237286041c5d3728ea045c5d3728604db237286045d123728ea045d52377590412da77590418237704a7d12375907915237d804152da7d80418523759c2d04523728fbd0452370419d2f2367280412da72860412da728ea0452da7728041823728d864123728079152379808c152377048c1a93770434e123770b88c123770424e123778808c12376048c120876048c182377de604123729608c123788608c12377648c1237054d153b36041e9523f36041e92da67801e923]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 406) (nx := stop_x_5) (dH stop_P 294 412 [0x1d5091fd3091f500d50e0146f44a0fe0d00d0024fe7d2fe559a9a0a755d0143f0033d0e039ffe33dd1fe70a20141f0bfe0bfed710a0011d1fe1d03e01fe22884a4a1afe2c110e20a225e6550e413ff6d70afecffe110eba9dfe8dba880a0082e27133f722701afe0702e1afe0e20e1afe3e01afe013df4411d2e40e6d44cefe9e0d057fe0132f274cefe7441e11e28e04a7ad0fe4ffe139f2d0e09cfe2d3e013fe13fe0138f133f0137fd2ad2c2c136f9dfed0660133f2ad6d2cd002c009cfed0e2d0e00e49a00c0c0ba012ff660a0a1e0771e09cfe0d2ad0001fe01fe0118f08117f40101fe01fe74774b00a01bfe77dcdc71e43e620e61e03e6069bfe99fe3e6125f0e6099fe63120f0ebf11ff0eaf6125f001e04fe001110fe128f2b2b4a5110f1bfe1dc10ff1d12cf12af4a5d4ffe10efd010df18c127f9a9a1bfed001bfed1504fe04fe4a5101fe98fe1bfe15dcdc105f072fe5104f11df0cafe129f11cf102fd0fdf72fe35050fcfd0d50fbfcafe5d4a5dcdcc6fe50e8f04a0123fc5fe4e14a5101fe5afe115]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 := dS 1531 [0xd604131b7740d64136740d6041373940d0415640d041508640d041853638d607b1237607b1231b7767b12367607b12373907b15263907b1523707b15208607b1852362a041520872a041852372ce6041237295a60123729070d1523772968612372968390152772904120872968018523776419c23768986152379804152087fb04915237791d041237704172d23770491582376044913b3715d604912376083d4912376042c2f12376087d4912375a60491237786015237604916a2379864912369860491237764172d2377649158237604491a93760b84912373904915852770449120870491858523770b8d92f1237f0d041a936f0d0b81236ea604199087ea63a412087b0d601236b0d601ec237041ec20866041ec20877ea6412087b0d6015237041ec520870cc41223f360cc413b360cc41a9360ccb812360cc412086728eb0b8237728061db8237702d0b8123770b844e1237728eb04237728046a23728eb0b8523728061db852372860495d237ac2860410872860419908760412e2f2087e6d604120872860419937286041271d72860480d2372869396042728696042087287860182372860cb182372869a4182372839604182728604182087287860123728604125b7286049c2372891d604237667d04120872860413b37285a601237286046a2372898641237d6d604123728f3d604237286b812362864b81237,0xc87860123778615d0d2377780152377786152377860f82f123778601d6e237e8d78601237d3d78601237786012b23778601e9237c878601823778608918237788860123778601fc2376888601823777861236778611823777864123776cb11823776864182377641858237778601237604118a937604db1823760b81182377fd604123778d6041823778601d0d237b2d0411823778390152678390415276839041852778396015277801520867041182087604118208778601520877641182087788a015237788a60123760442d182378fe6041237bc60b81237041cdd5267bc04120870cd04152678bc01852377bc041823753d04523653d0418523740]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 406) (nx := stop_x_5) (dH stop_P 330 375 [0xd94e1afe72c75cfe0a918fe01afe80a2cddd0a12a2a3d163f160f1afe1afe2c0e1afe01afed00164f162f167f25fe00d455038b8b147f0d00165fd0088d0e2dfe0d2e7162f45fed010d0160f8d2a2c7001152b2b4a15cf4437fe9a2b59ad5fedcdc159f9a50e815df158f6cfed6fe157fd5d2a5d2a158f12fe12fe2e56630e62bd5fe36cfe3d53a2b0e12fe77d5771e8d573a524fe1e51e63324fe159f3157f53a337fe24fe51e24fe1e7d55a5ad2ad550514aba31afe00a80031afe550e150a1afe1afe0331e02a2a1afe872a2ad1e2a55d0c0c00501afe50e2a52a2a55003e20e63e00e6154f7a4a152fd0150f004411fe0014ff1afe1afed0e01afe00151f02d00d00d1e0d01ffe1ffe21afe07007066223e10e90e0992e0d3fe14ef14afd04a30141f00d3fe014af701d4fed4a100091f502c14cf0d31e063fe00140fe009a0d1fe336fe5110dd9a149f148f147f001e4baba11300]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 := dS 1527 [0x8730d60415997acc860410876041cc2f2087d86412086d86041208760487d120876073e4120875a60120865a60412087e1e60412087ac604891087fae604120872a64120862a60412087ac88604108760416a208798641208698604120876888601208724d0415208763a0415997768641208776415820876041a90866041db208760b812086604b81208778d60412087b2d0412086b2d60412087d8641230872a64123087986412308760d01523660d6015237604142d20876960413b3788d696042376960484d23769d86423669d860423769986412377696458237696041a93769604db2376960b81237c869390426886939041276939045852776904120877696412087690493d523776455d1237390455d152760418e2f237595a6012375960b8123759b2d0412376041cd2f237759041208738d5969042377596904237d8041520876079152371a04185237cfd0418523778015d0d2377808918523768880185237fb0418523777801236778011823777804123770cb11823776804182377041858237786012367860118237789a0152379a0cb152376041183b3788d6041823760484d182376097d118237d86418236d860418237d8641182375a60118237cfd604182372a64182362a60418237986411823738d78601237bb7860123778601231b778601b6e2376b78601237d4d786012377860127ad3778601ca237,0x4b6412364b60412374b641582372fd6412366011d158237d8641582375a601582378bd86412378b2a641237604185e237d86412310d77670d41237724d6412377a0d641237729d0412377070d4123704d60412377fb641237686041a937604158a937f5d604123733d60b81237eb60b8123760b81c0d2376061db81237986b812369860b81237eb60412376041c0d2376860b8123760b81582377fdb2d041237b2d041f5e2376041f5e23739d86412639d86041272a39641262a396041273960416a273998641266888396012739070d4152724d390415271a04152087e3d04152087fb0415208776804120877041582087604184d208760483d120]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 406) (nx := stop_x_5) (dH stop_P 366 414 [0x7bfe2a4e5d2ad002a67fe5137fe0d34e2a330e0331100e6511afe186fdafe0118cf304a043fe1afe1afe078fe066185f50e6454bfed043fe0d3fe0ebaa3fe0d0323fed04ad114afbad0dbaac17bfba00baba110e5bd1e0c0e0d0e41500c1d0d330330d2b2b0e52b2ad0e52bd9fe510d00e50e9a010187f00e5ac0ac0e50092fd108d05507185f5170d4a981e1184f250d52b1e5d2ad115dcdcd04a4a1e1180f250d59a2e5017ff21d517df2a01e5d2a17bf112afefe50e1d1dafe02e1d54a4a5e1504a4a1e1149f12ff2ad0074fe0112a2a003e4a11652b3a59a4500e74bd25fed8774b05fe13fe13fe551e656d9fe5dd156f013fe513fe148f13fe8b8b50e2ad513fe13fe10fe5d5510014a604a604a0e2bd6fe550edc724fe24fe99d2fe55d2a2a1afe355a1afe1afe2c1e1afe011fe1afeba0e02dfe45fe1afe1afe01afe872cba880a0016ff01fe002c2c16cf0e2a655d2ad5d16df2a62c2c2ad7fe0e2a335cfe0169f7d825fed82dfe2dfe1e25fed4b]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 := dS 1568 [0x915827ac60449108760449199087604172d2087d1d604912087604915820876044919937d1d604912376074d49123769604958237693904491276055d491237786049123760491858237604919c23760474e123739d60412376041e5e237f0e6041237e2e6041237efd6041237abd6aa41237bfd64123660ab152370e4e152363cd6412363cd6041237c843d641237c86aa41237c812d041237604176e2374cd6412364cd6041237d8641230b7d864123c7e701dd864136d864150d3625dd861236d86791236d86479123701d60413601dd8604137d8604150d3725dd860123760791236604791237d860791237c86079123789ec80412370ce60412372c5a6012375ad2d60123798d5a6012375a60ccd1237a2d5a6012373be5a6012375a60482f1237d2d60412379ed2a641237d8641234c72a641234c731e604123788a1d601237886aa412378812d04123760404e123760413ad2376041b5e23719d6412365a6016a23790d9864123798641230b79864123a7e73c986413698641a4d361cd9864123798641f1d2373c6041363c986041376041f1d237d2e60412376860413b376815d60123760464e1237686083d123701e6041237686064d12376805d6012376888606a23768986123668986012376888986123768886e2d12372bd6412362bd604123788070d15237886070d12376041583b375fd6041237604186e237,0x29683960127ac29604108729686012087296939041272968601823729686065d12769604125b760411825b7eed2960415b7296860125b76041303f2376860a4e123790e6860123760411d2f237604c7d65d127604c7d125b7786019c2373960419c2760419c208729786012372968609c23760465d19c2760419c25b7296898612372998641a4d3729986b81237986465d1269864125b698641235b79864c7d1237986419c23798604125b760449100d37604ab2f12376076d4912374be60412376aa449123712d044912371a644912376041803f2376049152d237604491423f376041ec2f2376041903f23790d91d60423791d604230b77860172d237fb60491237604491f6e3739604172d2739604]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 406) (nx := stop_x_5) (dH stop_P 408 402 [0xfbfe187f07fe2dfe094f17ff017df45fed53169facfe2dfe7efe01abfe1bcf7efe0a7fe25fe25fe2dfe045fe2dfe7efe5cfe1b8f2dfedacfe1bcf2efe1b8f2efe5cfe00feac6ffe155f1ba00feac5dfe00d02e5ac00eacd5d2a2e5d2ad5545d156f05cfe0d2abefe5dc4a4a0301b7f62fe4a1b6f0325fe25fedd0052a2dfe5aafe45fe05003aafe2ad002a2a552a2a0544d1533d13a5e50e9a664c776650fe771e3a1e51e600544d00604a64e51e6005650d0e02b1e56655660e2b183f0e6173f2b2b3e6e0fe1adf6111e2a660062ad6189f182f6172f24fe0e6d1e62a6637fed6d2a1e53e61acf7dfe2b2b5451fe1d4437fedd24fe24fe669ffecffe2a196f188f181f178fd8fed36602a2a0dd00e60dd1a1ad1a9fed21fedefe1abb14a2adbdfe511a8fe1baba01acaca7fe4e2a0e5b0eac54d0dbaac19dfba1e50eba2e4a6fe4ac17ef0e4155facac556baba3eac64bfe0d03bfe3dfe0e41e53e5bba87fe4dbfe442a2a86fe054437fe11d1187f17df177f169fdd00156f198f4bfedd00dbaba0c1e51e60051137fe0d]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 := dS 1597 [0xcd1237a2d78601237786070d12379ad7860123778601237ed748d78601237786011ad237f978601823778600c1823702d786018237786bd60123778601234c7787a6012377860123ed379ad60cb123760cb1237ed748d60cb123760cb11ad237f960cb1823760cb0c18237687a601823768786018237a0d6041823778601858237fb6041823778601582378b7860123760411841d37f6d60418237786012310d7784a601237604e1d182377867c0123751d7860123751d60cb1237604118c5d376045d1182377869a0123769a0cb1237604118218d77839601267839601182778396041273960cb11827683960418273960418582782d78601237ac6041180876041189908730d6041820876049dd18208778601208678601182087786041208760cb11820876860418208760418582087604118993730d60418237786012308778fa60123760493d18237785c601237604118271d75978601823759786012376041182da76041cdd26acbc60410870cd6041260cd6041208778bc601823753d60423653d6041823740d604134c78b40d6041373940d6041640d604108640d6041308740d60418368be607b1237607b123d33f78b607b1237646d07b123739607b12639607b1237607b12086607b123087607b182366bd607b1237607b1234c7cbe604123729a1d601237296aa412372912d041237604f92f1237296070d1237,0x30d696042376960493d237696041271d73960455d12760455d120875943d641237596aa412375912d04123760417e2f237ac5960410876041cdd208759693904266041582da7ded596041da76041203f23760a7d15823759d864150d3759d86791237d864194d26d86412da6d864123da75960791237d8604194d27d860412da76041182ed373de6011823768cd411823760ecd1236604ecd123760ecd118237636d41182376041703f23743d641182376aa411823712d0411823757d04118237604b1d182371a64182361a604182371a64118237673d4118237c9e604182376041852d237e3d60418237aad7860123778601230b7f97860123708e786012377860123633f77860192f1237fce7860123702d7860123778d2d6012377860b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 406) (nx := stop_x_5) (dH stop_P 449 361 [0x8af096f04ad04a2b2b4a0e2b12fe184f12fe5050e2ad9fe508af510fe511f7f01f9f2b1f6f173f1d1f8fe5fe172f37fe2e52b2ad00d3e5d2ad55651f4f1f3fd8fe6510d051bfe2ad4a1e2f1daf2c2c1e0f1d9f5534fe52c2c80fe7ffe1e1f01eff071fe01eef72fe5b0feaffe1e565572fedd72fe5d1edf462570fe01e1fd71fedd70fe25feddddd2dfedd3d25fe2efed2dfed25fedddd0dd425fed2cd4a0125fe25fe4d2dfe0d25fed04d42a2a02c55a3304a1d6f0e025feddd00e4fe25fe0129f1d2f49dfedd2c2c2dfe1d1f1afe14cf01d0f0badd10fefbfefbfe164f163f45fe2dfefbfe02dfe0045fe170f1cefdc14a1cff1cdf4ffed0dd2dfe2dfe162f160f045fe0014a1ccf01fe025fed2dfe02dfee3fe16efd2a2c16cf2dfe1caf16dfd2a1e52b2b1bfedc1c4f180f11c7f559a9a1bfe0e51bfe51501c6faefed7feadfe55d6fe5d2ad2aadfe552b5512fe12fe0e5d5fe5d512fe12fe5d0e2a336cfe531c1f3d5524fe55e1fee1fed5e1fe0e5159f53a5dd0e2a33157f53d300a8fe4a04aba4a4a00ba3198f]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 := dS 1598 [0x495d582376041af2f23760f3e158237cad604199087604199a6d0876041996ad087bad64199086bad60419908764199c3d086604199c3d08760412a6d087604126ad08730d604199630d6041992760454e1208739d6041208760419f2f2087f9e604120876041bc2f2087604b1d120871a64120861a60412087673d412086dae60412087604152d2087e3d6041208730dd1d6041276041d5e208762e60412087ac6860410876860419908768d1d6012087687a60120876040dd12087a0d604120876070d412087ac604158087604158990874fd6041208760418f2f2087fb6041208724d6041208763a041996604103d20876048dd120876041e1d2087cad60419937604199a6d376041996ad3760454e12376041d5e237686041993768d1d6012376040dd123760415899374fd6041237fa604b1d137fa1a64136fa1a604137687afa60137ffe6041237fa60412933f77a604193d37dce6041237604193d2087f960474d1375ae60412376041403f237686074d123760474d1208760282f41237686041271d7604158271d7a1e6041271d760d60123660d60180d23760d604123760782f180d2376860480d23760480d582374a604180d37604180d208760d5c601237604180d271d7fa604180d376041a03f237605dd158237691a6423669396045827ac6960410876960419908730d696042087696045820876960419937,0x4d0b812367fb0b812370b811ed236782e0412377c8097d1237747d0412379ce8804123704d880123674b041237726d0415377cbd041237a0d0415a937fb0415a93737d0b8152374b0b815237061dc0d52367bd0b81536d8d0b81523733d980152373c0b815360b81f1d52370b8b7d1236a0d0b8152370b81a5d236fb0b815237bed64100d3664100d77e36bbe604123760582f412373bd6aa412376aa47dd12376040a2f12378de604123706d1a612361a6ab12361a64ab12371a636d4123760ab12368fd64123660e4e123670e6412367a6070d1237669d415823734d64123634d64158237a1d601582376aa41582371a6415823726d60413660415824ed7aee604136396070d412724d396041278ce60412377ce60412376860495d2376]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 406) (nx := stop_x_5) (dH stop_P 507 440 [0xbaba78fe0e23fe43fe63d6630eba0e304a0e0baba23fe78fe0034fe6655377d5666efe043fe21ff6dfe71133e63e966a3fe7d0ebaa2fe7afe2efe70a0e7babadbfe40e703baba3bfe1e7643fe18cf43fe0e71e3713622660e52e6111e63e35520e504a04a1e0ba50e09bf20ef207f661f2f0e621ef641dfe1dfe461dfe20df206f661f1f4c66099f099f1e646621df1e4525dd664c4c42e4cd2e3a21af4c81fe204f3a3a1f0f66005535544d003a53a3a3e56644e51e61108fe08fe3a3a6e544d113a001e33e530e51e33e5352dfe186f03214f7a4a14a213fd4ffe217f216f11212f098f3e150e1552e14ffed17a1e1211f097f5d5d0e10e517a17a1515d05dddd1fbf1cff4a4a7a7a4a4a210fd4fe7a7a0e1bfed8c5dcdcd5104fe523e504fedd1104fe50d252e055104a51120bf4a4a1d45fe185f518cdafe17a154f12cfc4fe90fe7a7ad4fe20af4e1dd0105fe014a14ad01fe15fe01fe4a14a4a3e5dd21e5dd21bfe44105525fe25fed201f25fed200f1fcf25fe17af179f025fe00d0cfed0d1fdf1fcfdd2ad25fe361e52e6565aafe1fbf05fe7a4ad08af05fe05fe4a]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 := dS 1612 [0x410f2f2372a59d415237041ee2f5237c52f0415237b52f0415237d62f0415237e62f0415237c8d06dd152374b077d452371a046a5237d8046a52372a046a523714d47d0152370682f4523637d046a523798041500d379856d41523798041c1d237a1d9801523732e0415237980b1d15237041ae2f52371cd3c041537f5d9801523798011d152370182f415237f52f4152367844d0152376872e015237c8d680152376819d015237683c01536683c98015376898015a4d3768980b7d1237689801d6e237066d1523698066d1523788066d15237a62f0415237f62f041523739e041523734d0ab15237b62f0415237dbd4b0415374b041567e374b079152374b046a52374b011d15237684b015237fb04153b37fb3a4152379ee0415237fb6c415237072f04152370a9d1a5d5237d8041541d37d8041dc2374a0ab15360a0382f412370a04199d5d69bd0a0412d5d70a0412033f6f8d0a012360a0412833f60a0412433f6d80a41236d80a041237980a41236f8d015236f8d0a0152370a04125ed60a041525ed78a07915237688a98152378822e01523770ab12367a1d0158237726d041367a0d041a9377fb041a937737d0b81237747d0b8123774b0b812370b811edc0d2377061dc0d23677bd0b81367d8d0b8123772933d01237729061d12377290b8125b770b819c237733d980123773c0b813670b81f1d2377a0d0b81237,0x41b03f00d361ce04152370ba2fab152370f8ab5236005e15236c62f0415237025e15236d8041e03f23714d01d04153701d22d04153725d01d04153725d01d01536ba07912360d7d7912360d7d7915237eb07952360f8795236d80d7d791237ebd8079523701d07915360791550d36ebd804523704791550d37c80d7d791237ebc80795237aae07915237d8041c1d237d3d07915237d8097d152375cd4152365cd0415237032d4152da75a4b0152375a079d152375a2cd0153698dd2d0152375a0e7d5236a2d0ccd152379a0412d2f23742e9a0415379a0426e52379a0d3e41237a2d61e01523722d075d1523791d9a04523752e075d15237952f9a0415379a0416e52370fa2f15236592a04194d27592a0412da7592a0418237592ad8412372a04152da76cd]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 406) (nx := stop_x_5) (dH stop_P 546 467 [0x1e35006774e66e40e7661b2f5664e7661b1f5075650e61acf66d6773337fe60e72e37799fe1abf4e63e9661aaf769fe37231f61b0f7230f99fe0e7667dfe4e6dd2e6e0fe651fedffe77221adf2e650713ff0afe7550e470ad0074a51a6f7111a1a11a7cfeba1a4f8770aa9fe70def22ef0bfedefedba0acac7007ba0a0a09df09df0a022df070ddf0bfe70722cfdacac7007ba00a00d771e3ae8fe0e7fe4ae6feddd54a09df03550e650550e65660577577577542fe7baba1e50e6354a4aa8fe7ddfe0509cf09cf047419ff70a550a01afe2c70a0aa7fe70a3c3dfe771e419df3c7228fa6fe74b2efe0a0a23fea5fedcfed4b23febaba56656650e1421af73550e6534fe09cf71a4fe56669fe196f76635772a2a50a2efe70a0a51e615661357880e47550e4746e4c72e1c7a10e7a4a4a70e54a4a87227f25fe0033771e0551e655447070e2a1e5bd25fe82e711001137fe0c4c4c0e42e64602e3221f5534fed34fe666efe43fe04a652fed666dfe3baba33e6d614efd6633a3fe633a2fe0e67afe078fe14ef77fe1e046fe23fe2efe23fedba1e4dbfeba0e4baba33bfe18cf43fe]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 := dS 162 [0xd3e413b3604dd15236e6d81e0452375bd0152365bd3a015237c2e0403d52375fe3a0415373a0f4e15237015e15236dad91e04523711e01523611e6c01523792e04f7d52376c0ea2f152370d82f1500d36]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 406) (nx := stop_x_5) (dH stop_P 563 39 [0x117661b4f235f1afe2dfe1afe72dfe8d234f60e8c860e8cd7661b3f233f1afe25fe1afe25fed63773e3a]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ (stop_d_6_3 ++ stop_d_6_4))) ++ ((stop_d_6_5 ++ (stop_d_6_6 ++ stop_d_6_7)) ++ (stop_d_6_8 ++ (stop_d_6_9 ++ stop_d_6_10))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 stop_l_6_4))) (LevelN_append (LevelN_append stop_l_6_5 (LevelN_append stop_l_6_6 stop_l_6_7)) (LevelN_append stop_l_6_8 (LevelN_append stop_l_6_9 stop_l_6_10))))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 1515 = stop_d_6.length := by decide +kernel
def stop_d_7_0 := dS 1626 [0x4f85237044815213d723d04481537b8d0448152308f97a0481537c87a0481523087a0f85236c888048152308ba88048123788009481237880094815230819880485237880f85236880f8485237064d481523705d0481523704816a5237980481523788984815237889804815230888e2d4815237f4d0481523704812ad52372c048152370481a5d5237c80481585230804815852b2308ba048158237ba04815852308009481582370094815852308190485852370f848585237fb0481523771904236719041237704f82367048158237704481a937704481db2308704f2d123770b84812377c804481230870409123771904523771904152308704f852377880481237704815852308044815a93704481db523080b8481523719604236196041237604f8236604815823760448120875960448123086044811823089b60412372960481237c860448123086044812b230819604523719604152308604f85237886048123788604815230860481585230876448123704481520876044815208080448118523089b604152308296048152308ba28041237280409123728040915230828880481523082864481237286448152308590448152308baa8041237a804091237a8040915230819a804523704481521c7c90448153763d04481523080384815237c8e8048152308e8048152b2308e80f85236290481523720d04815237,0x6b190452371904ca5237f7e190452371904523233f71904dc2f52376ae19045237190495e5237c6d1904523719045513f237e0d1904523790d1904523719045230b719f904523719040c523719c804523781d19045237190452b237190489523704195e5237e0d0415237ba1904236ba190452371904092361904095237c6d19044852308e0d1904485230820d19048523719c804485230819044852b2308ba19041237ba19041523081904091237190409152308e0d04481523080414ad2360414ad5237d9015236bb04f8523704f85231b76b04f8523704f8ca5237ba04f8236ba04f8523704f80923604f809523704f8485213d723d04f848537b8d04f8485230804f848507e23080f838485237c804f8485230804f84852b2308ba04f8123704f809123704f80915230819]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1515) (nx := stop_x_6) (dH stop_P 160 2367 [0xd8c0d0200d0e0d2288fe6e0c5fe00e6f0dff008bfed5a93fe0dd0dbf00d6f0c4fe05ad5ad0dcb073fe92fe0e4d1e20b2f6e0d0d2e23dd330def00ddf3e0c5e23dd3000e1d6e0c00d11fe0e04487fe1e0dd0d04afe0d44dd10d0ccf0d00c2fe5a30fed00590fe0d0011d91fe5ad0cbba1e06e4c1fe69fe4e00c3f08dfe08e4d3d3d3838d3d376fe099883311558385e25e5a2257fe0caf3e05a5a2e28ffe60e05a4e00c2f08cfe4e20e5a3336fe0bffe1e06600d21fe0e04486fe1e074fe6b6bfffecbcb4490fed10100d0d3e01dcb076b01befe00d35a5a75fe077338afe6b6e2dd00d61e4d0e08bfe0eba4afe0e0cbcb220ebbd1e0ccbcb0e0ae7110007fe07fe00d0e9d93e703e96e0115ddd0d0c0fe7008b2c0885a85a70dd0c0c0d00b8f2e00ecbdd07d01d03e35e25e3dada04eda3e33e04e3acb354e3cbcb55cbcb8ec86fedda1ad7005a5a1e40e31e0d3d0dd00e26e3cb3da5ad00cbcbda585a070afe701e32e04a4a0e9fdfe668e465fe1e30e602e63e95e067fe0e966fe3a3a4e253d31e064fe2e30bcfe525cbcb55cbcb2a2a49fe7e0fefe0e9fcfe3a3a2e2bbfe3d31e042feae36e74a4a00dd00d330e1a1e703e95e02e2d622d522d331a1a0e99e34e3a65d66005706e7d600dd00d330e1a1e7ce303fe03fed0070d03fe0719e2de03fe0fee436fe003fe03fe8e0d92e0770e40e9177071e003fe5e3a30e92e1a,0xe9d770e42e7d8e31a5e31e7ec996bfe90fe1a1a7730e9d1e7d3e78e31a5e30e1aebeb6670e3d1a1a3e465fe1e3120f6e3779bfe00739bfe66373e464fe1e311ff0e9339bfe5e373d49fe11ef730e72e342febe30e1a0e736e7d600dd003fe03fe331a1a01ee31e01a5e3d40e3d30e9b1e30fee29e09afe5e410ef0e0c1fe0d33cbfe5e29e0be4118f3a3ad115f3310df076fe114f3311e04e3bce21e3b07ee0117f0e23e60e010cf0e08ffe03e43b1e33b5e399fe4398feaaaa112f075fe1e21ebb2dd22d62bb44d7e4110f20ecb2cb0114f06d6098fe10ff8efe5e23dd30e4dd8e0c6e0dbbbb2e23cbd33e0109f0cb0e2a1e02e4dd00d60e4dd09c1e06b6bcbcbd0cb0e0cbcafe660097fe6bfe02a5e2397fed36e0c4e00fdfbbbb2e23cb0faf33e05afe0cb0e2a1e08e4c1fe69fe03d3d1e00fcf2d8e46afe0d0069fe8338d3d376fe311d83a3a8833983311e0be696fe63e0660e08ffe64e00fbf66226e61e059fe0600600d62e46bfed0e6b006b6b00cbcbaaaacb0cb00d36675fe7437aa3e26ebbd522d822d61e74477e4cbcbd088686078efe1e06ebbdcb00d0e9d93e42e93e06b6b0aee0c9fe006e4c1fe6e26e3d394fe5e26e0c8fe394fe0ebf3376fe5e28e3c4fe351e04e5ace23e5a9e25a5aae0c7fe3e20e5a330e0f2e08ffe03e45a1e35a5a0e043e31e00f0f0dbf33c6fe6b6b0e8f075fe2d14a4a7a2e2dd00,0xd9e0be6136f63e0666e08e61e059fe062e0ce214ff0014cf2e2d2fe3d37e2d5e0147f09ee002ee214efd3fe214af3149f39efe3a0fe322cffe9dfe3e036fed4e0146f7e06e7d600dd2e913bf330e7003fe3e95e02e2d622dd0e3138f0e9403fe8e36e3a6d137f03fe6009efe70066a0fe6d0bfe7003fe6e7d600dd1e7303fe3e342fe9e36141f803fe6009efe70066d6d1fe87003fe8e24a4a0e9d0fe66ae4120f3e365feae37e62e03e3add31e013df0e9139f3a3a4e253d33e411ff1e91e064fece3d3d339efed3013cf525cbcb55cbcb990011ef9049fe1e013bf0e9138f3a3a2e2137f0bfe0bfe0e3a91e042fe3de02e3a66d0003fe03fe335e08e74a4a00dd00d330e1a1e703e95e02e2d622d522d331a1a0e99e36e3a65d1a1a6008701e216fe1e3a7ecc1e3a3e40e6447be2de16fe0eee4cefe416fe16fe7e469cfe0e6ebeb00136f91e40e90e6b0e01e7cb3e0cffe99cbcb2e40e95afe774e00e7cbcb9dfe10cb000bfe8e46afe770e00e7ec1e90e7007701e6deec1e02e496fe6657fe0caf0eec2e9133f0e7cefe70e03eec12ef128f0036fe7e7d600dd4e95e459fe1e736fe1e900e742e7d60e7077d5e43e7d94e47740e90ebb0e42e70077d4e9d1e9ec9995fe77fe89fe9bdfe91a1a1e0dd0e00ccfbefe0e0d4d3e489fedaaaad3e71eba7baba0e700d6b68fe744aaaa0baba78e42e9baba3e716fe3e3a1e1ad,0x20e0bfe223e86e45e80e23e8ae42e824e07e8d0bfe0bfe2e7168f084e033e2d0e83387e03e84e1efe0bfe0bfe1e3ae3a223e45e80e3a0bfe0bfe87e40e91e3a888e30bfe2e30bfe0d2f0bfe7e80e0bfe00e0ad0e0a166f000e81e90e3a0e89e30e0bfe3106f0d1f30bfe0bfe6e832e0a167f000e8001e8d88221e80bfe0bfe8e35e80bfe88d7e0d83e0ae86e20e3a0bfe0bfe2e72e3a7e24e1efe0bfe0bfe3be4cafec2fe5e832e0ad0088111e800e8330e0bfe1e91e3a888e35e8331e0a080088d0bfe91fe03e850e80e91e3a888e312e30e97e51e30ae350e897fe50e83e53e0a1e0afe80fee29e04e4d5e0163f330bfe5e20bfe7e030bfe0bfe163f1e06e46afe00bfe2e083389e211ee02e3a164f3a1fe5e09e205ee43164f3a1fe38380bfed645fe07da1fe9efe162f74e003fe1e3a3742fe3e3d6fe15cfd008701a0088d0bfed5fe7001a1e05e49e28e30bfed339006cfe331d0bfe0bfe0e3116cfe3889983310e03e3add3be04e3acb355e0d3d338833cbcb55cbcb8d589efe6708e27e838315ee08e25e53855181de09e29e03fe17ee03e90e70991e0772e22e95e073e2d3e60e76e6d73e03e62e0d74e0be64e26e61e4d0e7d272e20e74e2de6cefe73e4667e24e0150f00d4fe01ee4148f06ee06e60e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 1661 [0x15237720d041237720d0415230820d604123720d604152308041bf2f523702d041523720d08c15237e808c152370410d2f5237e804152333f7e8043a2f1537e8041a2f152308e8038152370448153b37040c2f1523715d048152373a448152370448184d52308046b2f15237083d48152376c4481523704481500d37044815ad5230804db2f15237076d481523704481c1d5230804fb2f15237aa44815237045a2f1523768d04481523088ae0415237048152d52370486d152370486d481523082cc8048152308d80448152308047b2f15237087d481523767d448152370421d152370421d481523085a048152379a04481523089ae04152370481b5d52370435e12360435e1523704a5e5236041a5e523704e7d5236041e7d5237ba04481f9d2308ba0b8481237bac804481230804481f9d5230890d0409123704091230b7f90409123704090c123728e040912370409123d7e75be04091237043b2f09123730e04091237e0d040912370409162d237044a2f091237bb0409123704091231b76b0409123704091ca23790d0409152308040915230b08c80409123781d04091237040912b237040989123704091523d7e0830e040915230804162d52370409162d52308e0d04094812308040948162d230829009481237c80409481230804094812b2308ba040912370448162d523082900948152308bb1904523719045231b7,0xabe041523768de80415230809e0415237e8011d15237c8e8011d152308e8d80415230880e0415237e867d415237dbe0415237e85a015237e89a04152308a2d041523729e04152377e868012377e8041a9377e8041db23087e80b812377c8e804123087e8680152308e80415a937e8041db52308e868601237e86041208759e860412308e86041182308e860491237c8e860412308e860412b2308e868601523087e8641237e804152087e86041520808e80411852308e8604915230828e864123728e86415230859e804152308e8041521c7e8c9041537e863d04152308c0e0415237041003f523768094e15237d0e68015237041df2f523768084e15237e80415f6e37e80b8152372968015237729041237282904152308290465d152729041525b70419c523729049152372998415237299804152308e8041525b7e8049]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1515) (nx := stop_x_6) (dH stop_P 366 1948 [0x40fe701e76ebbd9fecb2e9ec99cbc3fe1a1a0ebb0e913e7d0e71175f166f5acb0700a7030bfe0bfe990e31e92e3a00338330ae30e72e350e31a1e31a7e303ee2388318ee03e5bbbb35e20e3883de08e27e838315ee06e81136e83804ee38e27e80bfe0bfe315ee06e81136e80bfe0bfe04ee306cfe06160f607d8fe6e7165f0e9154f90e41e91e06b6b5afe0cb1e0d6fe66006cfe705cbcbd8fe0886860702e377d774e253d6e35e73e9d775078e0d72e01e22e56e20e3a2e55e433e21e3a1e58e30550e02e72e97e073e2d1e73e90077de0721e5223e737d37e422e53e737d3be4351e30e94e3a2c7e30e597fe50772e52c4e2a178f00507707220e50e3535dd2e2c00cb0175f108f2c0e3500e9d0e9d55221e3a1e5033d6e30550e02e72e9ce073e2d1e71e9de01e13e737d37e46e7bbbb7705ee4525cbcb55383cb775d885070d30e5110772e5cb0e5004e2ad005351e30e94e3ad6e307700ebb0e50e3535dcb2e18fe00cbcbd110e97e3a1e501e508e3250e055004e5cbcb06e83388000e850e8d83e2c108f2c08810cbcb0e5355d0a1fed2fe6cfe172f700cb09ffe15df143f170f70e0152f0e916ff1e00e70e95afe770e0715cf141f1d0057700cbcb9ffed5fed1fe1705e236cfe170f30e49bfe16ffae06e23cbd32e05afe0cb3e0d2c088cb813ff70d151f0cbcb00bfe0bfe0e03e76e02e973e2d1e71e0bfebe01e9,0xe52e94a1e7073e9d2a2a7003e54e9196f76e8114e550fe7e9d2c0889890a2e9d0eaa2e50e90e07bfe1e73eba1e72e2a0e00e0c771e470d0d0e72e06e7554a4a2e91e01e902eaa0e42e94eaa36e01e43e3d44d04bfe3bfe3314bfe3113bfe8447733133e0d3d0d04bfe1e01e44e3115d0990a0a7311551180773e506ee388d2a2a70880e4a4e52e90afe87e3a30e82e1a7e30e42e94e9b2e03e5be96e03e37e70667be33e74661e92e71e47556686e03e72e4661e90e01a1a5e31e26ebbdafe52216ef0e9159f991ebb1e91e20e702ee22e99e00e4a2e0158f92e00ebb0e90ecb0e00e71e21e4a2e0157f991ebb990e07000a0a7700117bf08868607de2778839e4770ebb2e4156f92e40e91ecb1e40e741e21ebb2e2155f61e74471e4baba774427e71122188f5225cfe330e1a1e7ae315566881a708e711800ee05e91a1a1e71e31a1a7e31554a4a5169f84fe73e21a1a5e71153e03e7099be05e2185f179f0168f83e70990e071e0a5e21a7e66e42e61e7cdfe79e4154b66005703e26e7115ce40e71e36e71a1e31a7e31e60773e606e605e60e0afe5bfe67660d7f0a0a0afe0afe63fe0afe6172f162f600863fe070e639cfe606178f167f60d6f7220a07cb4e95ebb00330ce312e31a1a1e71e3118e30ecb2e30e1a0ebbae30ecb307705ebb009ffe08d800a0fe1ebbdccfed73ecb0d5f00ecb40fedcb9ffe45fea0fe001,0x72e35e7551175e300aafe1a9f70770e50e900e70e0a80887dfe70e470a0a0afe0afe651fe1e78a77118e65bfe770a0a5e30e92e32e1a2e32e75e00fe5e39c1a6f0e9002e74e00fe1e91a1a0e73e9c0700700e9c999c7cfed70774a4a0e74e00fe4e90a0a2e35e7550085e35e3a5e30e01b7f44a9fe3d3dfe0d3e44a4a11e00fe46efe461e41e00fe42e9cd003bfe06defe331e6b1e02e46dfe061e9c2e6b9c1e49c9c3e6b0d6003bfea9fe03dfe073a3adaaaa0e72e43e75e00fe48871e4070defe0887000e3a001b1f31abf0a9fe4e3d441e31eaa330e0dcdd00d074f0a7fe5e01aaf0a8fe04a4ad01150a3fe08c2e0107fe07fe0d0d7dfe51fe005d0d9c019df0107cfea2fe5a330044a6fe01eaa0d0e019ff447afe08eaa0dd0d005d09c011da9fe099ddfe3d00eaa0d00a8fe0019ff2e02e44bfe06004e0c09c9c440e00fed09c9c7e0c5e91e06e755112e91e0d00701155107fe07fe070d088785ad0702e532e0d3d0d3e3da00e24e39c332e0dada9c9c007070e0afe81e91e07e70667be33e746674e32e706681e4dcfe5e00e4a3e50e38835e06e811335e4b1e0be342e8d00ee3008e40e80e40e80e46e811551e31e00e3be00e7ae372e43e74e00fe2e91e41e91e03e74e4113e91e9c2e6b3dfe0e11fe1e01e702e96b0e750fe77d5e00e4aa5fe01e433bfe198f30a4febaba9c0e49c9c2e0c000a380778380e72e02,0x771e41e71abe6cdfe40e3a700]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 1583 [0x41521c77c041521c78a041521c7704121c6604121c66041521c7bbc9041537c9041531b7c9041534c788c9041537c90415fc378bc9041537c90415310d78ac90415377c9041367c9041537c90415d0d37c9604136c96041537c904153733f7c9b2e041537c90415913f37c904b4e1537c91a0415377c9041237c96041237b2e041523704b4e1523763d0415234c088b63d0415230863d04152310d08763d04123763d6041237042a2f15237d8041523788e03815237aad038152370381523043f70381537e23738d03815237bb0381523703815231b70381b6e52376b03815237d4d038152370381527ad370381ca52377be0381523703815236ed70bd03815237038152c23f3707d038152370381517e23716d038152378b03815237038152310d746d038152374a03815237b6d03815237038152b4d377c038152378a038152377038123670381523703815d0d2376038123660381523720d0381523707d04152376bd0381523703815234c77a038152370381523ed37880381523703815fc23770438123770438152308604381237604381523087280412372860412372860415230804131d5237590415237e804153b37e83a4152374bd0415237e804184d52308e86c415237a0e0415237e8041500d37e80415ad52308fbe0415237e8041c1d52308e8a1d015237e8aa4152373bd0415237e80485d152308e80b1d15237,0xa8041dc237a8041dc523084aa8041ca5308a80a041237a80a04152308a8041a3d237041bd2f523774aa8412377a87c412377a8041a9377a8041b3d377a804db2377a8099d12377a80b812377a804b8123087d8041237788a80412308a80415a937a804db5237a80b815237fee041523739a860412782da860412308a860412087a86041230808faa860412308a85c60412308a86041823729a860412308a8604491230859604123769a041237bba860412308a86041231b086ba860412308a86041ca230888a860412308a86041fc23087a86412377a86041230839a860415208a804152087a86041520808faa804152308a85c04152308a804185237a86041852308c2d045236041ca521c77a041521c788041521c74a0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1515) (nx := stop_x_6) (dH stop_P 442 2735 [0xf61e4c7e60e1a44cdfe71e40d0e0d1e4cd1e6d1e68e38e41eaf61e0be4c6670e3a2e7441e00e61e36e4c5a5a8e31e4c5e3b03d0d443001e3b5e4c5e306d0d66d3e6d36dd35a7ffeaffe0d605e6d663066007ffe6affe0770d0e6d5e60e1a665bfe7665a65e4c3b669e30e604c4c405e5a03d0d443001e5ad0e0d00d4d441e5a3e3d0ddd0d44d0e5ad5a33dd33b7ffeaffe0dd0d44d1e5ad3d305add660d6d605a5ad0d7d7d07447001e5ad5ad33773660003fe3e37e7366703e31e61c6f2a2a6e70e1a5e90afe0071e1a3e03e7d6601e1ad993e1a3e02e70077006e91e1a1e77e01e91e77e42e70e4661e90e41a1a3e71e43e73e6d6e91e1a3e77e411e71e17fee2fe7efe06e73e1ad991a1a3e7d002e73e6d4e91e1a0e72e1a077d6acfe1e01e47e01e4330ce3d431d336d00abfed1130d6600abfe7437733772e01e47e01e43303e30e04337e0d3d35d33dd00abfe51130d0d00d099d377337703e35e25e33eda02eda3e30e0d3ddada5e26e315a5a14fe14fe0a38311550eda6e9a02ee3da1e0ffe0e4a4e54e0a6670e01fe723e74e00fe4e90a0a2e70071e03e7112e91e9c74e04a4a0e74e00fe4e90a0a700881e72e43e70e61e71e9c71e42e74e44e9baba30e73e36e7551175e306672e35e7551175e31554a4a7000e9004e7070e0a0e70e00e7007005e704e94e01a1a3e755114e90a0a566700e77e3a2e4772e40e0a,0xfe2e525d20e5a554d44d6d62abab55d71e51e5ad853377468e5771e65e93e3a3e71e3aabab66d74e633772e3a0e2b4e3a1e2b5e676642e3a4e51e71e63e93e3a1e92e70e3a66d60e3a0eab5e60e1a66d71e3a223e3a1e21e61e44e20e34fe9e43e622e61e21e5a2e42e26fe6e5660e20e55e42e26fe3e51e2b5e3a0e2b0e4a661a8e61e2a2e3a5e92e1a7e62e76e40770dbdb14fe14fe656561e14fe71edb6e61c6f6060eda3e650e65530e50edb4a4a2e50e5a2e2a52fe46fe6002e51e5a1e78e62e2a62a2a770a3e6d6d881edb8a664e2b6e61e0afe5bfe760e0a04e6774e08e60e72e02e4c1e97e4c666e91e4c4e72e65e95e45e7664c77d605e61fed061fe3e7ae00e4c66e07e633773e061e71f3f1e0f3e706e9d000e7d1e7d3e60e767e9d7077d7d20df7671fe0e062e4c0e70e84fe00376e0660e76680fe0e75e62e7dd77d0774c4c665e4d0e4cd76e633772e41e4c8e6994435e4771e61e74e65e76670fe06674e96e4cd6601e1a1cff1e92e03e7677d001e1a9e9077d1fbf1eff1e93e70e16fe331faf1eef44e7d6671e1a3e4d004e73e61cef45e1a3e77e41a2e70eec1f2fb0fe1a6e73e1a1cdf2e9d002e73e6e3fe71e1a2e92e1a077d635fe0d335e01edf1daf4e4cdd00d69e30e7be4c666e91e0d1e4d44d0600d0d08e97e04c6e01ecf1d9f4e4cd6601e48fed48fe033770e0472e3ae4cdd00d69e3005e41eb,0xeabfe62a2a65edb26fe26fe5e601e652fe0e60e0258f3251f04ae6fe44affedada0edbd3a3ad0d3146fe1db10fe24ef515112a2a1d5f80edb90d5e9d1e8c0d99110e9228f790e1955110e907fe0e91d4f990e0ad0924dfd1515112a2ae4fe51192b2b774470660e6c2b2b99d17744770e2b5a5ad00d0d2e5a227f85a5a550e5ad0e5a1d2f1bcf5a880ddd30e51d1f559e211ee02e3ad3d0d5e03e73e4a4e63e766b1fe06671e92e73e32fe2e70e32fe662e93e32fe0e4a2e94a241f1a6e704e9d00720e1c1e73e23e7dd00e4a9e31e73e21e70e2662e1c3e32fe4a4a0e60e00e4a2e25a5a8e31e4a5e3b0e4a1e32fe2e31e4a1e25e305ee4a5a4a4a1eca5e5a0eca32fe32fe222e33eca00e04fe225e312ecad22d0e5a33dd05e4a22d1e5ad4a4a04a4a6602e4a0edb2e4a7227000e5a33770662e2b50e2b6e92b222e75e2b4e94477dab7622cfd1e78a1e70e08fe7753e99e08fe1e762e9234f51a2e73e1ad2e9d222e73e2b3e90e64477d6e8fe1e73e271e2662e92e08fe2e722d2622d2524e99e08fe2eab8a7761e3a2e25a5a5e34e3a0e3b1e08fe1e32e08fe1e32e08fe34fe622e634fe641e3a0e2b2e6d46dd45ae7fee6fed66d661e2b1e6d664622e7fe6e6fe1e60e2b3e60e1a66d766558a0e6d0e61e23b667e30e62e3a0e5a1e08fe2e31e25e3d25dd20e5ad5a335d43be7fee6fe253a22e3a53a4225f3a3a26fe26,0x60e3b0e4a4e6da4e625bf2e602e62e00e4a33239f668e4d1e32e60602e6d3e600edb0e4a66238f66112e6dba66e5fed66da2e600ebfe2e6d30e04a237f5b5b3aefebaba61c7f001e61edbe9fe66113e60e066e5feaefe66da4e652fe46fe0e6004a234f44e2fe3d31c6fba336646625cf0e620edb0e4a668a66116e63c3c661f1f766886336625bf0e3b0e4a8e6880e966ebfe0e600edb4a4a0e9233f66116e6d0e95bfe0e9da63e09e2bbe02210fe10fe0010fe26cfdbdb231f210fe2e23e01e9f010fe0010fe5115008c2e0d10fe0e04a5101e8f8c8cddbdb513dd0004fed04fe04fe0e8c0e08c26bf258f256fdd8c0eca8c8c230f58c0e7a1e8c07fe07fe8c8c1e7f1c4f8c8c6ffe8c51264f52d2e04fe0ffe113efe3efe4a4a022ff101e6f26fe61246f5441e5f26fe33120fe126fe60d3d61245f5441e4f5113d00d007ef07ef72fe72fe0d5a5add33251f24ff5a5a22ef50e5ad0e5a1e3fe1fe5a5dfe5a50e5a00244f5441c1f0d3d25ff35d3d3005efe22df42a1adfe2a2a1c0f5530e5dada0e0ffe0eca3e55a2e2a52fe46fe0e51e15a5a0e10ecad2e10e5a007cfeadfe00e1d332e104a5101e0f1edb5132d004fe04fed113efe3efe4a22cf1071fe14a54480fe26fe331d12e2bb1fe515112a2a70fe00241f5447efe3dd335d3d304ae8fe12a112a2aacfe00db256f2e624ff0edb0e4a66e7fe66112e60c0c667ff,0x2e91e32e04a4a0e923af3a3a1e2551133e0206f2e30904a5151130e14fe2a2a205f2b2b7714761b1e01e3a0e0d663e0248f0338a3a3a8e4202f2e351130e2b900247f515112a2a201f50e2b663e32e00e4a338a666e2b3e0200f2e38e9a0bee35e46e3a5e626fe26fe60e07e3a4e41e6be2b43e620edb0e4a66e9fe66112e63c3c661f8f1c9f66da4e625cf2e60e42e62e20e4a66d668e41f7f40e3a4e626fe26fe2e602e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := dS 1571 [0xe9ca237041e9523e7e08041e9185230804196e523792d041e9237041b9c1d52308041e9230b7041e95230b08aa41b95237f9041e92371a41b95237c8041e9237d841b95237d8041b952308041185237041e92b2375a01b952379a41b952379a041b95230888041e92370e3e415237041fe2f5237041e9fc237bbd9015237d9015231b76bd9015237d901ca5237d9015230b7f9d9015237c8d9015237d90152b237b8ed9015237e8dd901523720dd901523792dd90123692dd9015237d901e9236d901e95237d988015237d9015fc237e8d041523792d054d123692d054d15237054d1e9236054d1e9523792d04158237041e958237041e95852308d9015852377d9012367041b9a937041ec2367041ec2377041dbb9230870b81b92377041e92377c8041b923087d9015237041b95a937041ec52370b81b95237d96012366041b92087f0d041236f0d6041237596041b92308604118b923086041e9237c86041b923086041b92b2308d960152377641b9237041b9520876041b9520808f0d0415237f0d60415230892d2804123728041e923728041e95230828d9015237a804153b37bbda8415237a83a415237a83a04152308f1e0415237a86c415237a86c04152308a89cd415237f2e0415237a80464d152308a8046a523798a8041523080b3e415237f3da8045237a844d041523081fe0415237a8041541d37e4da8041237,0x280415c5d372804db523728045d15237289a415237289a041523087590412375904194d5275904152da7590418523704a7d1523759d841523759d8041523087592804123085928604123085928ea04523085904131d23759041c6e2372804152da7280418523728d841523728d804152308ace04152370424e152377a08c152378808c1523708c15852377048c12377048c1523086048c12376048c152308288808c152308041b953b370415f2f5237041de2f523704146e23604146e52370092f1523604142d5237097d15236041e9236041e9523738e041e9237041e923e7e799e041e9237041be2fe923759041e9237041e918237e8d041e9237041e996e237bb041e9237041e9231b76b041e9237041]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1515) (nx := stop_x_6) (dH stop_P 643 2049 [0xe01e42e8bd8b00da00d07006b06b00291f8b2e0600aee22a0f3e2329df29af30292f04ee02d04a4a7a2e26ffed1e007fe3e08c2e029ff029ef028df9e210ee06e69e064e0d0d2e2329cf298f31e0664e2551134e011600d2ad0d1297f15dfed2cd00e5ad5e20e5a3e2a8b8b4e0290f03e52e5a2e2a8b8b295f2a61005d0e0115ad0294f18fe05a5a65e2d3d33292f293f4e028ff028ef2e20e38830d5e06e2dad1e00c0e028df1e68b228b30e8bd08b00ae1c1100d50e0ad1e007fe3e00e0a00115d2ad028cf1e05e61e001ee27e65e060d2e08b8b1e07e85e3dada02eda383e03e82e3a85a5a6e3838b8b8115a5a1e05e0a2e3a8385e3966263f0e620eab4a4a0e98a66116e6d0e921df990e0a0e00e4a6e621cf5e3661e0db904fe04fe0e6d0e96e621bf0e93edb04fe00e8cd04a240f1021af80edb2e2b96262f0e96e2b8a3e66e90eda1e426fe26fe0e6d60e4a8e6219f7661edb626fe233d14a8a44218f80edb664e30e4a38a7e6217f1e30e6261f0edb0e6117e600770a0a0edb41775b5b3dbaba71e927bf260f001a0e923ef799552e91cdf9988025ff0249f23df441ccfd0e6d6680afe364e91e5b6e1a4eba25ef1a99baba9625df60e4a4e6e3fe99880e01e633d04a23cf441caf80edb0e62a9e2b4e91a1a0e90eda091e3a2e02e32e04a4a991b1b3a3a1e2551133e0208f6e32e04a4a0e9eafe668e4207f3e32e6,0x5a115e82e8bd8b0e88b296f6688ececd1e0a50fe0a0a3e17e80a5a5a1e615aecfed8b5a880a03b3b1e2a21fe6e08e43880e2a1e01ebad2e05e41e3881eba01ee06e40e2a8b8b3e2a01ee00e41e2a8b8b1e2a8e070e0772e22e95e073e2d72e277001e99e02277223e722e85e40e70e23e722e89e45e7d77d1e84e0d78e0225e3a3e70e3a73a77e403fe0e82aaf295f5e830e8d002e0a5e8330e803fe03fe3388d2a9f294f01e0a50fe0a0a0e04e72e42e90e00e7007700e93e02e42e90e00e75e35e73730e82e1a5e00bee49e238837e04e2883835e05e20e38835e08e27e838315ee0ce21e8383838305ee02e42e90e00e7001eec776e03e41e94e02e7000e701e75e03e54e99e001ee409ee238837e04e288baba33e0be20e38835e08e27e838319ee0ce21e8382a2a38303ee04e8ce30eea0e34e833881e38be388b8b33773386e7376e31e1a9e39e20fee02b3f2e23d2aff30292f02adf2e02e21134fe2dad1e43c3e460e22b0f20e8b28b9e29e5a5e0d10ee05e2da0e8b2adfd5e00e8b0e062e0d28b2e20e38b2aef31e02abf08b008bdadad23fe0e6d1e02e4dad0d006b06b1e0608b8bd08b00291f08b5e2da0e8b3e01e8b661e02a6f28b2e20e38831e02a3f08b0e2a2aaf30fe68b8bdada665a5e2d3d30e0292f293f6e02a5f2d2e20e38830293f2a2f0d2e07e82e8bd50e8d1e43c3e40e802ee2de5a1e02a2fd03e,0x9f663e302dbf5dfe2d8f1d02daf6d0e30e5dada0e8381e388d30e8661e0add8d6e8554a4a4e0a990e8000a0ad5dfe5a5a880e50e803e0a5a5a0e8be64e80e3b6d6880e20a0ad0e388330e73e50e3006e32e0a3e58e0aeffe50e0afe5003e3aae40e72e41e3a14e92d1f2ccf00e702e911e7d1e732e9bbe31e09e4ae3d4d3310d02cbf311d0d02cbf74b4b330a0a71e09e43e35e0d3dd335d002cbf31150d0d0990a0a3357008807e82e8b2c6f50e82baf1e0ad3e01fe0e802ee22e0a9e066de22e87e4888e27e838315ee08e25e53836c6c81de08e27e838315ee0ae9a00ee38e27e838315ee09e29e5a15ee001ee25e5a00ee0551e03e52e0a5e053e2d0a2e20a0a002e0ace02e53e21e52e85e40e83e21e52e89e450e8da500e8d84e54e0a2c1f2c0f6e8332e80e5ad1e0a01e0a085a5a8b5a85a1e2a11fe5e02e50e3880e2a5e00e41e2a381e2a7e0552e1ffe6e23e0a5e053e2d0a2e23e0a9e04e21e52e85e46e86e22e89e4250e055005500e5a1e5d2e07e41e93e2a4e04e2880e8b7e066e20e38835e01514fe14fe1ffe1ffe2b8f2a5e81ffe8851e8ae02c4f82e08b885177102c3f5e2dd0e82b7f2e00a1e91e22e55e23e54e0a2c2f3a3a8e2d6ae3a5880e10e84e50e05e0a2c1f2c0f8003e8d64e81e683e6d2b6f0afe6297f88225a00d6e82e5a0e80e8b0e850fe85e2c8b5a5a0e8b85a5e8331e82bef1e0a080088,0xa0adad8d888e9a4e0a661e0adad3b3b2e81eda0e80e60a0adad8d888e9a4e0a661e0a80a1e5a4e8111e82eda5a5a880a0080e388660e14fe0e4a2e5f2e9a8bb2fe03bfe2e3f066dada30eda55338814fe4e54a5e0adb2e8d514fe14fe3e54e0a2e1f2e8d4e501e0a2e0f84e71e2a2e0a0e72e0ad2a0e0afe0a70a5e62e50e83b3b86556c6c2a2addbd3d602dcf2d]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 := dS 1665 [0x88077d45230828046a52372888046a52308289804152308d6d04152374de041523728f3d0452372844d04152308041dd2f5237e9e041523728041541d37e4d2804123728041dc23728041dc52308280a041237280a0415230828041a3d237728041230b08728041a937728041b3d377280465e23772804db237728041db2308728099d12377280b8123772804b81230872a041237728c80412308728880412308280415a937280b8152372804b8152308286041230b08283960412782d2860412308286041208728604123080828fa60412308285c6041230828696042372860418237286041182308282960412308286044912308667d041237bb2860412308286041231b086b2860412308286041ca230828c8604123082860412b2308288860412308286041fc230872864123772860412308283960415208280415208728604152080828696045230828604185230828044915230828c2d04523728d728041230828d286041230828041213f5230828aa41523728aa04152308280415d13f37d9e0415237041ff2f523770410ad23760410ad237758d04123758d60412370418d2f523704392f15237281a41523704131d523f33f0804131d5230b08c804131d23704131d2b23704131d5234c08041cf2f52378b04131d52308704131d237604131d23728d04131d5230851d286041230851d28ea045230851d04131d237,0x604491231b086b604491230881d60449123086044912b2308604172d5230888604912376049158523087644912377604491230839044915270449152087044911852308ea04153b37ea3a4152370f72f415237ea6c415237cde0415237cfe04152370d72f4152377ea041a9377ea0b812377f0d041237ea0415a937ea0b815237ea604120876041ec2377ea641237ea04152087ea60415208086041ec5230818e0cc412370cc4123b33f7bde0cc412370b72fcc41237e0e0cc412370cc455e1237bb0cc412370cc41231b76b0cc412370cc41ca237880cc412370cc41fc2370455e1523770cc4123760cc41237e0e04152372804153b37283a041523080414e2f5237e6d0415237280483d152308286c04152308dad04152372ae041523728041c1d523082843d4152372873d4152372832d415237285a01523728c1e41523728]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1515) (nx := stop_x_6) (dH stop_P 747 1732 [0xe2e23e00e10fe1151e06ffe3d9a9a335dd008c008ca7fe88fe0030af305f2f5f2f4fd4a4ad51150e0a3feeefe00e8c1300f52d03110ffe0ffe4a4a015520fe310d3d6c51311533dd32f3f3e35dfe0e3a3e350e3d00d05a00d19df73fedd332d9f2f0f555a5a005a2feedfe0e5a335d03e5a11e5a087fe0d3d2fcf02cdf3f1fe35d30da0a6fe3132a7afe01e35e15e30e1d332e10e9a3352d03110ffe0ffe4a20fe3316c6c51311532d8f2e3115d005a33110e5a086fe3dd002ccf3d35d3da3112a009a2f4f32f3f2f0f35e9a0e04bfe2cbf0664eda32edaddda01eda5a5adada0e02f5f32d9f660edad3a3ab3fe0d0e5a19a82fe80a511550e9a3e0ad6ffe906e1c55114e0a99d02f1f0a51155115ddd81e50d80a32e508303778701e300e34e02e3a2ecf32dff7e30f0fe03302eef0881e9a1e4b30e48fe5e82edf4e0a0e033dd00a0a00330e082e1c8e34a880e1b3e3a4a4a85e31e4b6c50e9a0e4a4e56e4b60e6c6e71136e9ae32e204ee35e6c552e201ee38e56c6c221e3a0e20e34fe3e4661e6c22e6c1e23e56c6c0e20e53e426fe26fe2e5ae9a3e3a1e2a6e3a8e7112e0a0e71e0a8e40e8be3a2e80e2033100332edf5e32eda30e85a5a32e82e307704e72e2a2e9ae39a9adbdb4e9aae3da3a3ada33dada5504a4a1e57e35a1e33e50eda1e35dada1d30edb2eaf2b3fe02e7f5a5ad2e9f442e6f5ad1e3882ddf32e838,0x2a01ee261e2a5e01e54e9ce06e6ce06e48e61e9ae05e61e00e61e0162e0d66224e61e0d01e6555e20e5a3e2a164e0d03e50e5a4e2a660e75e03e54e91e00a0ada2fff82888e9a4e0a66da0a33804a660eda8e9a00ee30e80ada0ffe1e84a4a885e9a4e0a66834377baba7da338661eda20fe888e9a4e0a66dada1e39e9a9e3889a9a1ffe1ffe000e81e3a83e306e61e35e61e3da2fefecec1e0a8e9a0e862e0a004e82e3080e71e0a316f2fdf800e0abdfe1e505e0a99ecec1e702fcf80e3a8da02d6f99388babaf1fe0a89fe1e88a88113e5b2e0a110e0a990e37705e5b9e3da2faf0e0a0081e4a0e9882eda33830eda4e9a3e2a1eda8e3da2a8e9a4e0a6602e1c8e34a880e03e3a1185e31e07e1c6e32eda00a3e03e0a2e3a1155e300a311550e9a1e00e81c7e26e311800a311550e6cdada5e39e9a5e30f0fe1e0334462265e9a0e46efe2d5f4663e6c2f7f2eda0e42e3a1e27e4663e6c22eda3e34a2e3da3a3a0eda3da30eda0060061e4a000e6dada30edab3fe0eda311e6da3e3b3e35e9a5e31eda0da02edadd60065e9a00baddba661eda002f9f2f6f2edad30033bfe3baba6dfe2d3f002f8f335e9a7e3da0e3adada5a5ada3da6000eda0e303d02d1f3baba3bfe08844da2f7f82889e9a0e477466da0dddada2f9fda2f6f60069e9a00ba77ba660830e02f8f377baba77002eef1e0332e010fe0030bf306f9a9a6ff,0x4d1e0d002e4d2a2a3ffe01d00d3110e2ad00110d333f87321fe21fe001e2acb1e5d2eaadd7e5332f32ff755932df01e3ffe1ebb62ad652a2ad7e2a5ecb001e0c19ff2a032ef0a4fe0d3e4d3ffe2a1e28fe4e010fe882a53e2ad500ee0ae72e07fe5e91e2a2e9d2a2a107fe07fe72a02c3880e2a70d2283e22e631ff66111e64e01fe2e29002e90e12e90a0a00ee23e69e01e2882e2110e60e488ae27e65e40e98e03e4aeecae01e48e1a9e00e63e23e63e42e62632bf2e63e04e66b0d00661e4632af2e63e06e60e00e0c64e0d66224e61e0d06000e61e283e22e631ef66111e64e41e063e02e431df660e14e90e02d0d228c3e0323f7a4a4a1e28c8c4e0325f324f05e21e5add3e02e20e8b0e5a4e0d0d2e23e5a1e08b8b0323f1e60e03e62e08b0066223e600e63e908c8c02e92e2b4fe500e10e94e0d05110321f1e0d00e1ffed0e0661e01e52e97e063e2d1e67e91e67e03e62e24e67e42554e23e6be461e2a5e01e54e97e09e63e2a8e0661e01e52e9ce063e2d5e6de04e24e67e43e22e63e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 := dS 1607 [0x7886960412308696041fc2308696045852308769641237769604123086939041527693960415208690415208769604152080869fa04152308695c0415230860455d152308596041231b085960412b230875964123775960412308596041d0d2308593904152759041520875969045237604152da7d86415237d8604152308f904185237040c185237c80418523704891852378804118523087801523678011852377804152370cb118523768041852370418585237704118237604118237604118523089a0411852308bb6041182308604118231b086b6041182308604118ca2308d3d60411823086041e9182308c860418237c860411823086041182b23086048918237886041182308604118fc23087860152377860118523087860415230860cb1185230868604185230860418585230876411823776041182308604118d0d2308390411852739604118520804118520876041185208088a04118523088a6041182308bc6041231b087bc6412377bc6041230839bc041527bc04152087bc04185237604152b7e740d6041537607b152372a64152372a604152308296041231b0881d29604123082960412b230829686015230872964123772960412308293904152729041520872904118523086041525b760419c523089864152379860415230891d041523704172d52377a0491523788049152370491585237704491237,0x7a041520878804152087680415208704158520874a041520877c041520877041208660412086604152087ac6041508760415990876041dc20876b604120876041ca208730d60415208086049dd1520808c86041208781d6041208760412b20876048912087d1d604152080888604120876041fc208768604152080860415852080863a041520808764120867604120876041d0d208760415993730d604152308c86041230808604891230808d1d60415230888604123080804193d52370474d15237fa6041ca37fa04152087604193d5230860474d15230804180d5237045dd152375c0415208760415271d7604180d523088a60412087604142d2378a04152087604142d52308bb6960412308696041231b086b6960412308696041ca2308c86960423]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1515) (nx := stop_x_6) (dH stop_P 830 2474 [0xffe19fe00e1ffe824ef5e80110e5d01ffe10fe550aae1c10a0a290f54e1c50e0ad1e0a07fe1e0add00a0a10a24df0110e5d2ad89550d05a8b8b0e5a8d0100e5ad83a5dbd04a35bf10354fda552e650edb0e4a6635af66112e60c0e2a353f1e2a2e63352fe66dbb5fe335ef04a359f44352fdada53a3d46fe5510fe10fe5dbdb5358f553e2b0e10fe00e2a351f0e2a9a5dbdbd5db3e9d5d99357f55111e50e907fe0e934ff0e934df95a5ad2ad0e5356f3e5dd0e534ef2a2a34cf50e4a2e50e5a3e2a2e4a0edb0e4a5e50e5a2e2a6612fe5d50e5a3e2ad6d63d855d71e51e5ad83e2a66e5d5d2e50e5a3e2ad6d63dd55d75e51e5ad5a3e2a665e9a0e5a4e2a0e31e52eda551eda30e9ad3d30055dada450e04aba39fe39fe4abadd014a3ba348f347f99345f7d0343f05ffed4e2a0e39fe0e4a3e565344f2e2a1e9c2e02a4afe0346f0a4fe04ababa54458fe039fe0e2ad4e03e510fe880e2a0507fe055e9d2a2a7003e54e9342f7070d80a3552e4a3e54a4a3e2a1e4a1e00e4a5e590a0a2e2a4a4a0110e55ffed899880e50a90eb9fe3e5baba2e2ad2a0e54e2ababa0c0c4eba2e0c00ebabefe0d07bfe52e410e0771e2a340f2a894e81e2a3e0a1e0afe85e73377000e850fe7733ff2c07710e7444e93e44e5441e74402e9cbaaaa1ebb0e92eaa7bfe4e754e91a3e933efaa7d3e01e43dd30e4da4fe4e0c2e0cb6e4cbcb0e2a,0xef0e2a8b534cf50703adf3880e52e877884b4b7e8989877884b4b7367f3abf38bfdf3fe5ffe9882e92e4b70a72e0a70a76e89882c7f2c5f2e8d0e83aaf3a4f9883a3f8253f01e0a6e70a72e0a3a9f2c2c772e0a2e4b1104e0a0075e83388002e82a4e0a50fe1e0a3a8f2c0883a2f8252f1e4bd0a0a1e2c3a7f5addfe0a1e52e0a5a1e852e805e0a3a6f2c8d0a8afe1e1ffe3e0cfeb2fedaddd033ff0d0dd662e8b62d9f6251f8b8b5a5a8b8b1e32e8b5a8b4e15fe2e5dd5e2c015a5a5dfe5a19fef2fe0e355a5a8b8b0110e55ffe01ffe1ffe0a3555a5add8b1e80a0e5a85a394f010101ffe1ffe1cfed0110d5a393f08391f44125a5ad0110e538ef40cfe4b386f01365f2cd5a155384f08b80a355383f0e2a5a5a8b0e55a5a2e2add4e538df2a5a5a555a5ad5a5a55d2c385f18fe3355d5382f0e2ad5d1e532e58b8b381f037ff3318fe0e5d0a0110e2a380f0ddddddddd11fe385f11fe366f37ef38af378fd372f370f836df736cf7369f884b4b7367f366f9889ddd11fedd0a70a7d11fedddd37df80a9835ff0d2cd2c37cf36ff0a0a770a0110332c2c3318fe0e2a5ffe37bf80a32a2ad2c2c37af36ef0a3345f0a4e5379f80a5530a32df1e1ffe5112e5ddd0333f0cd0dd1ffe368f0e65657e8b5a8bd000e8b2f0f24ff1ffe36bf3b2fe35efd1cfe010e5ad2cdd005ad5ad0d1e81e1ffe000e80e1ffe0e8d8d88080d81,0xfe20fe3a3a9a9a0a9a9a663bef81e400fe2cfe72e473e84e0cfe4e5d1e0a00e0a880cfe0cfe1cfe00e0cfe8254f3e75e41e91e50e88e44e7110e7a1e51e1c2e7112e4a3e5113e2a8e15e59882e2a112110e5d00cfe81c1c4b3880e5251e17a4a4a2e28c03cef2e02e15e2ce0d15a5a33365fdada2e4a0e05e17a5590a0a4e00e5a559a9a0a0eda3380e13fe0103add313fe011013fe3d212155605fe05fe21103c3f13fe5513fe13fe555a50e2add663e5a521fe3c2f21fe0e2ad33018fe02a2a13fe0110553c7f3c1f9933980e6d13fe3bff0e65660e13fe2e60e2a63bdf08b4e632e62f3f613fe3c0f3b4f313fe13fe0e8bd3a3ad3d01011e05fed50e10fed13fe10fed13fe10fe82fe10fe5e05fe0010fe0e13fe1e2a10fe3bcf01002e13fe5513fe559011083e90e52e9d8c2f1f2e97117b4fe59115e9100155d10fe0e51100a5633d71550e05fe656fe90e54b0110dd737733720fe58d04a6d2a35a14a0665560e50e9a0e4a3e58b4e2a1eda5da5a5ada9a3b6f3b4fb2fe04a66520fe2ad3d04ad6889a54e9a882e2adb8360f883e0ad5362f0a3e54e0a3b3f5d5d0e5a0e52e2a6635df5a52e4a3e54a4a3e2a2e4a0e9a0e4a5e59882e2a4a4a1edb4e61e2a4e50e650e615e61edb50edbd62e0f515002a2ad866885e4b0e80cfe0cfe2e50e0cfe3e0ad3e82e53e4b0cfe54b812e88b0e50e5a3e0a2e0f0e8333e5d53a,0x58f1e005ee4a7a117eca1e7a9e07fe1eca2e26ffe08c1e04e7a8c5f2fe2e2a0e12e4a3e5113e2a4e14e590a0a2e2a111e4a3f0f113e7f3e3f11dcdc1e13e290a0a90a770a0e4a6e12e7a0eca3e53f1f4a54a4a554a4a513ddf0e52e4a114e590a0a50a775110e4a3e54a4a2e2a1e18e7a90a0a2e2a114a4a1e12e4a0e18c1d101d07a000e51514a4a1e5111e2a55102e17a7a3e53e7a11d4a890a5115511551154adb90a00a0a5d51190e511d4a4a2e512e2add5002e5b4fe0e54a4a110a0a2e4a2e10e2a1d0300f001d13e4a0e10e5d1d1107fe10011264f0e1d9911d5d4a4a1e58c8c3e2ad5d505110e8c1e5290f0e5114a00a701150007fe07fed53dff2a2a74fe02e2a1104a4a2e58c5d0e2add5002e51e07fe3e4a0e12a2a111e2a112a3e011d07fe3dcf090a70a5115570a751153dbf0d77590a0a7d102e17e4a1e11e4a1e1d2ad2a4e13bff5368f2e2a03ee17a114a4a5e1323f2f4f28df256f2aa8fe8bfe2a4e13c0f3b6f36bfb5fe0346f32ef01e4ad117a7a0e18c1d107fe07fe11dd113e4a1e1d008c5e0d0d11550e7a0eca1e50e7a4a511551154a10e55e10e4a5e598850a775119a9a9985500550e9a1513efe000ffe0ffe4a4a0d0150ffe003efe3efe4a4a0d1039fe39fe0a0a755e0153e04a4a0d0ae9a8e4b9a0e20fe663e95e41e91e70e96e45151e15e5118e7a771e7a2e1c117153e72e7a2e1c2e71e12,0x3e92e73edc1e73e52e93edc2e4a2e912a2a1e73e54e9342f007e72e0a3f5f07fe70a4e7551172e0a00be71155e93f4f07fe077d0a1e71e56edc3e70e7a0e12e1c4e0775e20e13e52e1c3edc7e4a1e10e4a2edcd0d03e12e22f5f02]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 := dS 1615 [0x3d604152308afd041523704156e5237c86041230b08c860412387e086041add237ead604123760411d1237d8641236d86041237c8d8641237c8d860412308c8632d41237c86032d412308632d41523760487d12376073e412375a6012365a6041237e1e604123710e60412376041b5d2372a6412362a6041237c8604123764196d5237c86041234c08604891234c0890d8860412308886041230b088860412397e0860464d123705d6041237886077d41230860416a2378860416a2308986412369860412378898641237889860412308886e2d4123760416a523086e2d415237f3d6041237bb6860412308686041231b086b6860412308686041ca2308687a601523086888601237688860152308604b7d1237a0d60415230829d0415237070d4152376070d4152308bb6041582308604158231b086b6041582308604158ca23082c60412372c604158230860415827e23086041a5d237c860415823086041582b2308fb60415230824d6041523088bc8604123088b60489123086041541d37f6d604152308c860412310d084a6041ca376041e1d5230876864123776415823776860412308760415823086041a9366041db23760b81236604b8123778d6041237b2d041236b2d6041237c83960412739604891278839604127683960415208396041585208604195d52308f904152087040c152087c8041520870489152087,0x2960419c2308299864123729986041230890d6044912308604491230b08f96044912308604490c1230860449123e33f0840e604123740e60449123086049b2f123720e604491230891d6041237604172d23760449172d23087a604912376049158237fed604491230839604491276044912087604491230808fa6044912308696044912308604491182308296049123760413b3688d604123715d6041237604184d23760483d12376041500d3760415ad23760476d152308656d0415230803e04152377cd041523767cd041523086041c1d237a1d60415230843d64152376aa4152376aa0415230812d041523712d60415230857d041523760485d1237604b1d1523081a64152371a604152308673d415237a2e0415237093e41523768d6041237604152d52308e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1515) (nx := stop_x_6) (dH stop_P 1015 2478 [0xa1e59e3d4e32e50551e32e2aeaea0e350e18fedd050e18fed18fe18fe0e3412f03f6f33acf0341f5151135a7113417f3f9f3def01107d004a05d004a030e01eca3e24a51136e45e10e4a3e50e38831e0119a9a998311550e9a151d000ffe0ffe4ad05141e15e5110e26e151139a9a0a0e9a33860e0c66bc3dcf637af348f0c0ebc2e60e0c656d2e602e61efc1eea000e60e0cfc3dbfd5333f53c7f379f0c332f5eea00a9fe0c03f5f33a7f3dfe0d006d3d3411f44406f31d104bfe0d0c75fe03f4f33bfe33ff333a6f033ef410f431407f33405f03ee1d4d47e122f7f225cf1e40e13daf5e13c6f5377f545331f4ce1d0407f060e5a52fe646fe6b3fe625bfdefe8efe13d9f3b3b051e33c5f376f0e603ee1dddd7e10e42f9f2f6f291f0ebfe0c0c58fe0dd0e13d8f3e13c4f3b9f375f363f6b0e1f58fe0e08e13dd35e1d0d03e12f8f05e0c4e03d7f6e058fe330f2e0c2e03d6f3373f7e18e3374f355e0de407ee23dd3be03d5f03d4f2e133b8f371f31e07e13374fd31e05e13c3f10fe0e51553e12e2add5001e5000e56e13e2ad5d500e50e10fe1e502e2a2e15513fbf0e03c2f1e2a00552e110fe5d0e2ad05ce0d0bc10fe36ef347f075115510fed55115fcd8853c1f8032ff70110e51ffe1ffe99880e53e1c2e71150e73e54e0ad0078e1c3e54e9155d072e4a0e0a150e0a3e54e0a3b3f0052e93e4a3e54e915534df05,0xf0e9a4a4a01e3a8e30eda5a5a5530e58e12e2a52fe46fe6002e51e5a1e8b5a5a4e2a1e604a4a0d004a4a004ad0441f05153d3d00dd5d4a4a5440f01505baba0e10e535d344431f8e45e51e1430f2e43e52e10e535d0e2ad458e421fe21fe0e2a18febaba04a4a05112e51d0e18fe0e21fe0e18fe0f1fe0267f2fdf260f18fe77fe3fdf3e2f318fe18fe0e518fe336fbaba1042ff355baba2eacdd054455e0c42ef2e0c3fcf053e1f3d1f2e53c8f5396f50e0c335f2a00bad0d5b5bd5b5bdbadba0e0c40af5e0c42df2e02e42fcf025ff1e0c0ccf1e03e0f00334f0eba1e0d4d2e43f1fed3000e1409f6e0c42cf2e2a2eba005ba02e5b5ba4e2a002a68fe54411e050e042bf0e01e500e2a0c00e50110e51ba89988551a1a9001baba1e54e45112a2a2faf25df1e2a8e12e2ad002e2a0ebc5134dd00d1130d31d1430f066511368776684430f4774b13fbf3dff21fe37ff66dd0e21feddddd2eaa1e021fe21fe427f21fe21fe0e121febcbc993adf0343faaaa21fe21fe428f104a4a2e50e5a3e2ad6d600e531e50e5a2e2a66416f00a30a3115665a5a1e0af4fe500a0a0e4a5e507e0a661e4bd6e0a2e4b2e5a3e0a50fe2e0a414f5a1a4f0a665a5ad2c00e5a5ffe418f3faf0a349f0a31513fcfc4dd113031d15113eaea21fe2a2a90fe3e50efc4a4a2e518fe0e2add5001e5000e521fe3318fe18fe41ffd02a2a41df3304a4,0xe61e2b620e2b3f8f8a663b1f55112a2ad70e2b1e05e64e011e64e50e652b2b4e3a1e12fe0e4a551a7e61e2b1a1a0e2ad71e3a1e651e05fe6e504e67703e3a1e530e5ae12e2add5002e51e5a5113ea5c7377334b4b79a9a3f7f34b311550e9a1e4b9a50e9a0e4a5e517e4b668e1efe2e5aae4b0cfe550e0cfeddd52e14a466f01505660e11e51e1550d0020fe06e50e15513e52e10e512e2add60e01e5000e504a4a051150118fe18fe52a2a41ff0e2a51fe02a1a9f8e2a662e2b6d2e6db2a44cf2a566562a41ef6401fdb53eef3d3f2e53caf6539df39bf2e2adb6d6d66d3e6d2a6dd2a2adbdb046fe6dbf6fe419fdb566562d8f297f62a7dfe0d6f2a400f3edf33c9f39cf30edb4a4a0d5d0e1d50110e0d51feddd1e2a0edb331e51e61165652e66e2a66512ad155656601e565001e652fe60e5d46fe60e01e51e13fe5e50e654e1ce313ecf3033af33339f7e10e5a00d33af02e13ebf3307ee121fe2fef296f21fe0e13eaf3e121fe3baf39af21fe8e118fed442f21fedddd18fedd34af5e121fe18fe41df18fe18fe1a6fc3fe18fe13e9f18fe34af338f18fe7e12a2a18fe18fe11d007cfe3318fe18fe13e8f336e16e36e1550e3a3e53e14e3a53a00e3a2e504a4a0511ce37e2aeaea1e9a5e5a9a344bf353a3a2e33fff9a53e5f3d2f2e50e5a398f5a1e2a33d39a1e3a6e3dada0e5a3f5fe39a1e3a5e33fef3e4f0e3397,0x33f32a2a47bf30550e4553a3a1e00e51e41e50e40e544e500355a5a2a32a32a7afed00487f482f353547ef47af0033ef332f1e0cd44330f01e28fe10fe2ad2a500d54e047df4e2a3ffe3ffe3e02a0dd00e07fe51158c2ad2ad2a52a2ad0e2a107fe07fe1aaf2a04e2a32ef2a4d2e04a4a0d001552e4d2a2add030e2cd32c2c0e2ad0d11fe11fe001e2aa4fe3e5d0e0335f334f0e503ee1f8fe01fe426f01fe7e122fff2263f1e01fe10eca3e13cdf53a1f501fe533df55e1ca1ca3ccf3a0f9e10425fd0d000ffe300500f7fe1e0ca033cf7e13425fd3115e0be1d0424f0020fe0d13f3f253a3a3cbf39ff7e13d424f31e1433f414e413f2f2e433bf2e12e52e5a55111e55e10e4a5e50e5a33773ae13e2a2e4a50e1553e5a1e65113fcfc0a0a773374a311502e4a1e84a1e0ffe0e4a4e51e82e2a663e84a19fe19fe8e82e5a3e87702e4a000e5a84a4a8e13e2a2e4a50e11e53eca887711449f0bcbc7705115570a75e246cf4a4a32e01e4a1e2880e01e4a004a4a7e2bb6fe4a4a62fe448f4a4a0db4ad2e4acadb0e4a770088772e4adb00e4a511502e4a3e05fe10fe10fe46af13fe13fe4a447f13fe13fe4a4a1eca5e05fe0eca1e4a0edb337701e4a13fe13fe4a00eca02e4a0e54a54a4a1e3efe0e1a5e50e13fe2e2a4a4aae11e2a1e3ad1e3a2e52e3a1e500e5115110e567c77660a0a770e53e2b4e655666e50e650e615,0xd0ddd355479f49bfd1e2a1e5d2ad1e0cd055dd3e5d5d5335f2a2a2e02a0d8fba54458fe0e0d334f048df3d42a3d2a2add4a4a2a04a48cf5a0dd2a5152a53a0e5d032ad2a2ad4d02a2a480f05455bbbb0e28fe0e535d3453e42a2a147ff42e28fe0e535d36e4bbbb1e46e5bbbb2a11fe11fe2c47cf2cdd2a2a301f266f1e2a340f2a04a4a051152c2e2af9fe002e2a04a4a051152a2af3fed2c0101488f484f3333ff3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 := dS 1635 [0x41234c087a696041230869604582378b6960412308693960412782d6960412308696041208769604123080869fa60412308695c6041230860c72f4123760455d1237596041230b08596041234c085960415823088b59604123085960412310d0859396041275960412087596041230808596960423759604194d2760412da65960412da759604123da0860416e2f237a9e6041237604a7d123759d864123759d8604123089ad6041182308604118237ed0848d604123748d604118230860411ad23760411ad182308604118230b08f960418237f960411823086040c18237604118234c087a604118230878601236786011823778604123778604118230860411872d230860cb118237686041823760418582376041185823088b60411823086041182310d084a604118230867c04118230851d604118230869a041182308396041182782d60411823086041182087604118230808fa60411823085c60411823085960418237596041182308bc6041234c088bbc6041230839bc604127bc60412087bc6041230808bc6041823760412b7e640d60413640d6041237607b12366047b123790d2960412308296041230b082968601237293960412729604120872960412308082969604123082960411823082960465d127604125b629604125b7296041235b08604a4e123790e604123729604c7d1230802d604123760419c237,0xfb604123724d604123702d604158230860415872d2308862f6041237604141d36f6d6041237f94a6041376041e1d2376839604127396041582782d686041230882d6041582308604195d237604f3e1237ac6041086604199086604199208730d604120876049dd12087f9604120876040c12087d1d604120877a604120876860412087604158208763a04120874a6041208767c04120876041993630d6041237d1d6041237686041230808604158230808f9fa6041377afa60413768fa60412308fa6041582308fa67c04137fa60412087fa262f60412308604193d237fa604193d230860474d1237fa60474d12308685c604123085c60415823084a5c6041375c604120876041271d65c6041271d7fa5c604137a1e5c60412308604180d2375c604180d23086045dd1237f969604237696]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 1515) (nx := stop_x_6) (dH stop_P 1191 2879 [0xe53a512fe0ffe0ffe4a4a04ccf104c3f3d2fd0e2a3335ef0e54cbf1e5dd0e54c2f2a2a398f397f0e51eca5e5a1eca53a3a2e31eca1e3a5e301eca2e50e5a2e2a0e4a0e5a12fe12fe3d3e3d312fe5e3d12fe5dd50e5ad5a2e2a3b35af359f3a53a52e3a53a30e3a2e51e12fe0e5a553a3a30e3a6e5661e12fe4e3a53a00e3a2e53a53a55e5ad3d353a3a3e3d3d1e3a5e3dd5dd2e50e5ad5a2e2a3b353f352f04a4a05112e3d3d353a3abe39e2a332a04a441f5453d3d00dd5d4a4a504a440f4b9f4b7f11fe4b5f3dfe348f1e011fe11fed11fe4b4f4b0f4aef4adf0e11fe4a5f42ef42df4a2f0011fe11fef3fe11fe4a6fd0e04b6f1e2a00552e2cfe10fe54a8f0e2a3fcf00e507fe05d5d2a2a0dff02e2a346f5002e58c54a7f0e2a3e1f3e0f0e5450e04a4a03d1f11fed11fe11fe05fe4b3f553c8f2c4a6f0d19fe4b2f355396fd0e02e2a002e54abf54a4f5ca00e2a49ff00e57eca5dcdc59e07fe1eca2edc303f0269f2e01eca2e5d5d2e2a0e4ad5d2a2a0dcf3e2aa5fe5002e54aaf54a3f0e2a49ef49af0e545005549df51e2cfe0e535d344dae47e500fe00fe01fe01fed2e43e500fe00fe0e2cfe0eca1e535d0e2a443f40e50e11fedd552c49cf11fe2a2a0dbf3e53bfe50050eca3e52c0e2a423f422f0e504a4a05112e5f3fed0e2c0e11fe2c2c11fe11fef1fe0267f302f268f2c0dafdd32c2c0e52c479f198f344f,0x5fed2cd4a9f11fed11fedd2c11fed4a6f2dfedd2dfed25fe25feddd4daf4d9f11fe4f9f299f4f5f309f26ff4f1f4e6f0e11fe4daf11fe4d3f3aaf37df0e2cd505fd2cd2cd2cd2c11fe2c501f2c2c1acf0eaf2c4f0f4e5f2c4a6f47bf2c3a9f37cf04a4a051152a2a0e2c48bf44ef007cfe330e2c48bf2c505f503f2a2a5a2a2a3a4f48bf2c30dd0d44ddd2a2a1e2cf3fe3a4f0e2c04f8f04f4f308f26ef2c2c4eff4e4f0e32a32a3a8f37bfd2cd1e2c1abf2c4eef4e3f334b5f2c3a7f37af552a2a2c5ad5a1e52a2a0e2c5a5ad0e2ca2fed2cc6fe4edf4e2f3535332c47af3a6f379f2a2a2c2cd05a5a0e3d001011cfed100114ad5ad01ffe155d01015a5ad0cfed44120e5dd13fe13fe26df3d1cfe0376f2cd3dd15a307f19fed055a5a8b8b0e15fe2e5ddd0488f0d0dd0101306f26cf0e10fe510fe51ffe1ffe3e19fef2fe19fed0f2fe05fe1ffedd04a4a7a5115dd1e5ddd0484f07fed0dd010264f305f26bf19fe19fe0e8c58c536bf368f1cfed05fe05fe0e19fe4a4a0d5ad019fe155d40e1cfe5a5add419fed3a550cfed0e2a5a5ab2fe2e55a5a0e2a39df39cf0e5d2a0e5a19fed39bf304a4a004a4d0f444c0f44bf04a4cff444c8ff5fe04a12fe12fe550e10fe0e2adbdb4cef550e11e10fe00e2a4c6f0e2a3fff3fef1e512fed512fed512fe12fe0e8c5b5fe5dd54cdf550e7a1e8c07fe0e2a4c4f0e2a3e5f3e4f0,0xef3edf0e520fe50ffe12fe12fe4a4a03d3fd08af0e53b4f555a0e50e2a3caf3c9f0e54d2f5a0e510fe0e59a2e5ca0ffe519fe2e2a53df539f0e57eca51bfe1bfe51eca51bfe1bfe58c2ad2a1eca51bfe1bfe58c2dbf29bf8c2adffe0edf2a01eca2e58c54d8f2e2a0e4ad0e58c0e52e5f50ffe0ffe2e54d8f2e2a53cf538f0e520fe50ffe0ffe5553bf04a4a1e520fe520fe20fe5520fe50d020fe50e20fe8e59a9a20fe5520fe3e59a9a0050eca1e51cfe2e2a468f467f0e504a4a0511502a2c2c52a2ad0e2a51fe02a1adf8e2a2e3f2a5561e5d2ad5655ddb55dd3e539df39bf4e2a046fe56520fe2adda3dd39cf319fe4a517f50cf01cfed04a19fe4e0fd2c516f50bf52ffd52df51cfe550cfe0cfe0e15fe0e520fe50055dd551150e01e51cfe5515f50af14ddf2cdd527f3a2e15fe1e51cfe51cfe1cfe550d551cfe0106e50cfe0cfe51cfe1cfe0e5514f509f0ffe0ffe19fe19fe4a0522f0dddd1e15fe0e51cfe513f508f51cfe1e55a5a0cfe0e51cfe1cfe1e5ddd4e5155a5a521f45a1cfe1cfe20fe20fedd3a3a1e5d5512f507f5dd0e530e50cfe0cfe04a4a004a50ff051550ef0506f4540e525fed25fe2dfe2dfe11fed11fed25fe25fe11fe2dfe500f4fdf2dfe4fcf25fe25fe4faf11fe304f299f11fe4f2f2dfe4ecf4e7f4dff2dfe4def25fe25fe4dcf11fe4d9f3a4f11fe3abf37ef378f2dfedd2dfed25fe2,0xfed056af00e20fe474f1bfed20fe20fe3a3a54ef4ddf9a9a515355d6e2cfe3dd31e2cfed454e42cfed2e447ff00fe00fe5150550566f355ff4adf0653d30565f35558f3355ef0557fea5511e555df44ce17a557a7a2e51e10e58c555cf2e2a2e17eca1e7a0eca2edcd2ad2a1eca2e230df2271f1edc7e7a54df54dbf2e2a0e17a557a3e51e10e5564f555af2e2a2e15511e5559f2a2a0e18e205fed5561cfe6e15fe2e5ddd0558f0d0ddd1cfe010130cf270f15fed559f1cfe31cfe1cfe0e50cfe0cfed415fedd3550cfe7e28fe32ad30e4d55e48e2abbbb3a550e3a1e5665a5a0e55a0e53ad3a2e53a3a04a4a004a53a513a3a53354354e3555f551f53347ef33c7f3e32c30101510fe10fed30bf10fe05fe05fe544f10fe510fe10fe4b6f47df13fe13fe05fe05fe8c2e05fe0e2a10fe54cf0100119fe10fe1e05fe8c13fe19feddd8c58c8cd30af8c05fe05fe8c58c8c3c0f3bff7a4a4a051150e2a8c54bf0300f001f2fe8c3add30e05fe0e19fe4a4a0505fe63d51cfe1cfe1e05fe605fed5561cfe0e05fe552e05fe4e3a53a1e313a3a03a3a6e56604a4a0511ce3dd32c2c3347cf33bdfddd50ffe0ffe0e19fe4a466f04a4a004a44cf330543f051e2c540f41ef04af6fe04a0ffe0ffe20fe59ad04a419f544f10fe0e59a552e1bfe19fe2e2a401f400f0e54d5f0ffe5d50ffe0ffe8c0e53b6f54d7fd2e5f2fe2e2a3e,0xfe0ffe552f4e9f4a4a8c8c51154a4a0587fd0d0030ff57a7a5caca8c1eca8c5111e8c0d00d08c12fe12fe8c4e8f057a54a4a7a57a7a0e57a57a7a2e511d4a4a0e50edc5d0dd55d03e57a550e7ad4a4a551e8c0d00d0514e511cacad1eca058ef07fe07fe0f1f0007fe483f4a4a0051158c587fd8c4a4ad00e0fe0007fe07fe7a552edc58df0edc0e22e511dc4a4a50edc5dc52edc2e5ddd07fed0e07fe8c8c1b1f07fe008c4e3f4b7f07fe3f5f3dcfd4a4a8c51150e07fe8cd008c58cd5ddd4a4ad5115000e8c07fe07fe00a3fe0d07fe0f0f00d5484f5551f4e2f07fe482f3f4f3dbf7a7adca7a7a0eca328f275f1b0f79fe3e7a8c30ffd8c0e0fed08e1255dcdc3e20e5117a4a4a0e28c0d2e02e1251e2117a7a0e25251edc0e155222e57a0eca0e7a2eca5dd51e7a501fed557af01fe577f01fecaca0e7a1e10e7a230ef2272f1e01fe7a0eca3e7a550f54e1f501fe5481f50e11bfe1bfecaca0e0ffeca0ffeca0ffeca54ff4e0f4a4a8c8c1eca2e1bfe4a4a0576fd0477f0e0ffe30e0ffe0ca1e0579f1e007fe07fe480f4a4a001eca2e2cfe3576fd34a4a5e04dd00d4a4a304a4a04dd4a4a304a4a001e51e131e556cf2e255ddd6e55a55572f0e41e50e15556ff0550e00e51e44e50e4d0569f5153d3513556af351e40e51101ee7a557a57a7a512e5110e7a0e58c556df505568f07a7a1e151d515520fe7e1bfe1e5d2,0x32e04333e0585f3502f048af0412f1e0d438e45a5a2e351135b1f584f2e3417f04a4a0511ae32c311fe330d2c2c540f421f2a2a501f3e3550e32e2a350030eca33d550e11e3002e35a5a0e3420f30e52e02ecade404ee20eca3e2354fff31e00e14e0ca34fef4a4a5e28e3112e50e14e31e13e44e55a559e200ee0580f151334fbf9a9a29fe0e010fe0e010fe4eef4b9f0bcbc008c2e29fe0e010fe1e0510fed51e01e2bfe000e10fe6e0d5488f5555f4edf0487ffcfc1e007fe08c8c5aefbc35d307fe355acf335adf05abffc7e15fe1e5d05acf0dd0101313f278f19feca319fe19fe0e54a4a5e28fe32ad30e28fe00d53e06e2a4a4a5eca590fdc589fdc1eca2312f2277f1edc0e1554f546f4ebf4d6fdc4b8f486fdc0e1ca04ee7a5a1f2eca5dd51eca54ffed558ff4ffe588f4ffe1eca583fca5dddd5329f311f2a1f276f4ffe1b2f0f5f4ffe0e7a1e5553f54eaf54ffe5485f50e4a0e7a1eca0e55a0fca57a7a558cd557a7a550d017a57a7a51e12e7a6e511cacadcad0eca8c593fca0ffeca0f]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 := dS 1580 [0x937704158a937768041b3d37704158b3d3770417f2f2377f5d0412377041dbc0d23087041db582308759041db2308733d0b812377eb0b8123770b81c0d2377061db812377290b812377980b81237733d04b8123087eb0412377041c0d237704b81c0d23087680b8123770b815823772904b81230872cc8041230870411d12377d3dc80412308759c80412308c8eae0412377041b5d23772c88041230870416a237717d8804123087298804123087688801237704b7d12377a0d0415230804d041523772c04123772c0415823087041a5d2377c80415823087fb04152308704142d237680415a937e5d0415a937041585a937089d415a93714d0415a93722d0415a937f5d041523733d0b815237eb0b8152370b81c0d5237061db815237290b815237980b815237eb0415237041c0d5237680b8152370b8158523704992f152376841e01523704692f1523759e0415237604100d3660476d1237656d04123703e604123767cd041237a1d604123743d6412366aa412366aa04123712d604123757d6041237604b1d12371a6412361a6041237f91a641237673d41236f9673d41237a2e60412376093e41237604152d237e3d6041237afd6041237604156e237f97a604137687a601237604fcd1237a0d604123729d60412376070d41237604158238ed08f4d6041237f4d604158230860412ad237604158230b08f96041582308,0x7ae0415237880e9d152370e9d15852378a041500d370ee04152378aaa4152370a72f4152378a1a4152370fe0415237041ed2f52378ad84152378ad8041523082a8a4152378a0416a523088a9841523768888a015230822e0415237041fd2f5237c80442d5237048942d52378804142d52308bce0415237041ef2f52378803dd152376803dd15237704100d3670476d1237756d0412377a1d0412377aa041237704b1d123771a041237704152d2377e3d0412377f97a041377687a01237704fcd12377a0d041237704d041237704158238ed087f4d0412377f4d04158230870412ad237704158230b087f90415823087fb04123770411ed237704158c0d2308704141d367f6d0412377f94a041377041e1d237768041a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 1515) (nx := stop_x_6) (dH stop_P 1462 2320 [0xf494f4a4a0eca5e05fe0e12fe33496fd01eca3e4a0e12fe1e552cf2a2a4a4a0e12fe0e5a3e50e05fe2e2a2e4a3e29feae3a6e429fe59af575f3a3a52bfd3a3a0e56605ee04fe645b6f40e04fe599f04fe04fe574f2e26fe556f6552af528f545493f41e04fe225f0e26fe3e6d46dd452b2b1d55e226fe26fe4e3a1e42598f573f3a3a529f661e25a3a3a9e4d43a3a0e51151e04fe0e563e51e6111e04fe2e6562e5ce210ee0597f3e235527f32e0d0221e61e43e5250e20e53e426fe22e512fe12fe3a3a1e52e3a5660e12fe0eca555a5e3a2e12fe00e2ad0e2a471f3a1e52e05fe6e3a53a0013a3a03a3a0e51e3a55664e2bfe1e33e2bfe8e32bfe595f35492f33525f3491feaea1e20e322594f3524f9a9a5e28e315a5a1e530e59a9a0e1bfe0eca3e52e5a3e2a46ef46df0e55e15fe2e5a550492f00102e51e30cfe0cfe1e3a3e51e10e42e3a55000e41e50e01e51e4000e3a29fe29fe58df572f3a3a506f66003a3a2e44adf6e3a5bcf3a1e408fe08fe330e29fe0e5ae4d51e48e5661e30e058bf3504f0416f1e01e48e315a5a5532e2af4fe50050eca3e52e5a3e2a42af429f0e5d2c5a5a04a4a051152a2a0e2cf3fe2c518f0e2c1b3f2c015a5a5b2f58af332c4baf2c2c33414f418f03005b8f0d08fe08fe3a2e45e5eaea0e2bfe0e5443a3ad450e03e5333a443ad02e2bfe04ee37e5eaea0e00e3d0e0d331e43a3ad0,0x365d9f445cdf310afe11e001ee47eda0da2e70e3c0e6411f73c0e77e60e7d2270fee3c3e75eea440e71e3c410f277d3c763ee3c4e640ff71e0a6e64e0a0072e60e90e640ef75d3f5e75d0f660e13e9d0070e5b1e91eba40df315f90a1e96e5b2e900ba1e76eea5cefea6e95d6f99ea40cf077d0a79e5bd991994a4a0e9d66115e61eba40bf314f99babad061e99c58fe2a2a770e39fe4a4a4e7004e9baba6b6bd2e5b40afba409fbaba6b6b1eacd5b5b6eac1e06bad0eba770e8991eba408f890a1e95e5b2e0a111e90081e77eea3e923fe23fe407f0770afe0a72e60e90e6406f76b5e7d5e613e7d002e75eeadea4e90eea1e71a996b405f077d005e73ebc5e6ce3001e63e3112e35e05e6de038e05eea5e31e7a1e5a7e7a53a3a1e33e08fed3ad3a3a5e37a1eca2e50e5a335499f30e1335e2bfe3e00e35e0ca35498f33497f4a4a01e36e27e30ca0e4a0e5a50eca334a4a0e0ffe0eca3e50e5a2e2a2e4a5a5a0e15fe0eca2e15fe0e5a00d498f010e5a19fe1eca331e4a0e29fe005b8f0e0ca4bef04a4a5e29fe1e04a4a1e05496fd59e2ae00eca3e2354af52ff303ee00e4a05ee04fe62fe05b7f004fe0eca3e04fe00e04fe0dd004fe0eca3e04fe62fe549f52ef62fe04bdf495f04a4a1eca0e04fe8e22eef004fe3e01eca2e25e04a4a0ca0e4a0eca05fe05feca05fe05feca05feca05fe1eca05fe05fe548f52df4bc,0x60e23fe65e2f002e640ff2e6baba6630eaea660e30e614a8b8b330e6ba665edf5e9f0ebc4e6ea6d000e63340ef65e5f665b5b60eba31bf27ffba10bf04a4a2e5bea0ebad004eba40df2eba1efc1eeababa0e6ba5f0f6ba0319f0d23fe98feeaea5e3fdea23fe23fe40cfea3e6d6ba1160e4a66d66111e60eba31af65ecfbabad08eba40bf6ddba00ba0e39fe0e4ad01e00fe6319fd600baba9c9c0e058fe9c0e0d2e5b6b6b1eacd5b5b2eac6bad0eba9c0eba0e040af409fba0e0babaeaea323fe5b5b60eba317f27cfba10bf04a4a2e5bea0eba110eba5e0f004eba408f2eba1efc1eeababa1e603bfe05ddf23fe98feeaea30eea407fea3baba6323fe0e6ba663dfe6b0ebc4e61ebcea66d000e600406f1e6d0e61efc1eea00662eea3ba3b3bba06dfe0d00eaead32eea00405fea1eba04acbcb0e066ba331ebcae6ea066daafe30fe5e62a2a0da30fedda457f6614a8b4e311330e11efc0eeace35eea2a2ababa661a304a4a04e5beaea0eba1e60eba0babad316f27bfba95fe7eba18fe0ebaeaea3dba004acb1e02e6ba6b3dfe1e063ebcaa600e65def661ebc4e61e30fe0066f4fe5e65d0f7655416f311f4fe5daf445cff50e3b1e6d60a2e6413f1b4f1e0a2e63b3b3e61ebc4e0a0e3b630fe30fe6bfe1efc1eeababa66d003bfe1eea55336baba6331efc0eea00ee3eaea3ea1e35cef3ea55eaeababa6633412fd1d11,0xfeda5a553e6118fe9889985fbf6e5b0c550eba0aad71a1a5faf1d5e02e3a0e5aae300ee9a00ee310e8da0e504e0a001e54e37003883380e71e36e02e4b1131e06e36e71100ee301e72e01e302e70e00e76e3550e03e31e11e3b7e134fe661e32e08fe1e3a5e303ee15a11335e2afe3e07e35e4a04a02e35e25e05e4a02e4a0e38fe005f8f005e38fe1e04a4a1e01e4a02e4a5e2f0fe2e01e4a2e25e07e4acaca2e4a3e38feae66e45e646222e3a2e23b669e4d40e3a2e604fe04fe2e64e2afe1e33e2afe8e35eea3ea1e3a5e27e31e9a22e9a661e230e34fe3e20e4661e31e41142e10062e466448e3a0e166442e608fe08fe330e38fe0e34fede45e6551e01e3a3e01e47e35f6f445e6f0416ff4fe0e3b1e61b8f23fe0ebc4e64e23fe66f4fe004e65e5f23fe6413f0e603005f8f08fe08fe62e40e2afe0e34fe44661e41eea42eea3364462e2afe04ee35eea550e00e3d00331e46631e00e436e0d438e43b3b2e35f5f445e4f0412f315ddf11efc0eea4e30eea7e3eaea3ea1e35e3f3ea3eababa66332e02e4a11ee403ee10e0117e08e46e9a02e4a330e08fe337e44e3a3b3a3a11557a7a0e17e2ae47e37e9a09a60e3c661b7f3c0ebc2e60e3c6d222e6411f2e61efc1eea440e63c3c446efe2d3c99fe5eea410fea3e41e3a1ebc4e41e3a2e642e63e2afe3e40e66e45eea4ea1efc0eeace35eea3ea1e61b6f23fe0ebc4e,0x1e20e3a0e0a7e22e3a1157e40552e96e40e90ebb0e40e5001e51e41a1aae3a330e53e22e55a5a8e3008e9aae30e24a3e2bcaca088004a4abe2bde0225e604fe04fe2e3a3e29e2b9e48e9ace35e652fe550e60e50e4d46]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 := dS 1666 [0x3088b041a5d52308047c2f152370a82f4152373ae0415237880a9d152370a9d158523700e041dc237044c2f1dc23721e041dc237046c2f1523704b92f15237c8041541d37c8041dc23704185e523700e0415237d804152310d0804891541d3704891dc2370be041523788041541d3788041dc23704e82f1523721e041523768041541d37e4d6804123768041dc23768041dc523086851e01523704a92f1523704158541d37e4d0415823704158dc23704158dc5230869e04152374a0485d15374a04b1d15374a1a0415374ad84152374ad8041523082fe0415237041ad2f52374a98415237852f0415237687a4a01537efe0415237680a0412370a041582370a0412d5d69bd0a0412379fd0a0412370a041edd237162f0a041237b0e0a0412370a0445e1237c80a0412370a04891237880a041237680a041523080a04158523080a04152d5d79bd0a04152308041edd52370a041edd523080445e152374a0a0412d5d74a04152d5d768041a3d23704158a3d2374a041525ed749d0a04123749d0a0415230849d041a3d2379fd04152370417d2f52377a041e1d53788041e1d52308cce04152370a041e1d2370a041e1d52308041e1da3d237f904b9d1537c804b9d152308b0e0415237041103f5237680b9d15237d87c415237d87c04152308987c4152370410e2f5237041ce2f52370de015236c804e9d152308044b2f15237,0x6898015237688898015230868880e2d1523086ce041523770e04152372bd04152376ba0d04152308a0d041ca52308dfe0415237880bcd152370c3e412360c3e4152370415853b375fd04152373a041585230804186e52376c041585230804158313f5230869d04158523080410ed523734d04152370410ed585230834d04158523083fd041523719e04152372c046a52372c011d152374b04152372c4b041523082c079d41523084b041585230843e04158523082fd041523704158c1d52308a1d01585237aa04158523080485d158523080b1d15852371a0415852308011d1585237d804158523085a015852379a0415852308083e41236083e415237d8e04158237041584ad237041584ad52308aadfb04152308bbfb04152308fb0415231b086bfb04152308fb041ca5230826d041536cbd04152378bd8041523088b2a04152]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 1515) (nx := stop_x_6) (dH stop_P 1533 1848 [0x5b4e40e7601f552e5b043e71e06e78a551e01eba8837e03e80e40e75e40efa6e32e48e02e4b11ae341e31e077005e29fe6e353d34e73e37e073770e31e7ad5e1c7e71c1c0117a7a2e21c1c282f1e04e7a608f1c1c2e2a111e7a05fed350e35e05fe8e38851c1c0e59a2e1bfed5e82e2a603f602f50e01e57e8d8788080088181c330e850cfe15fe550e3532e12fed7338a550e18e30e570e02e2a4e0d4e73880e7601f054e06e7882a2a1e04e2a1e011c1c0e58e12e2add50e01e5000e50e10e50e18e30e50e31e50550e370e03e2a7e13880e7d058e07007705115530a35113073773150773e5113e2a110e7a4e590a0a2e2a1e15505fe90e514e85e0cfe0080e0cfe0e8d1e0a00a0a0cfe15fe00e0cfe0110e5d080a3551e07e41e93e2a4e02e1c3e20e5006e1c2e02e10e71e56edc3e70e7a0e12e1c4e02e61e35e05e66e33efc4eea00ee320e81e73e23e75fef5fdf00e4a9e30e22e32e21c383e0d0e80e8abe4511309980d5511554e2b3e66e04a4a0e88a6e6ae39a1e1bfe0e4a4e54e0a66be9a00ee34e8000e300ee47003883380e71e36e02e4b1131e06e39e200ee01c18833800511300a0e9a33802ee9a02ee33e98e32e7077001e75e00e4a4e54e95b5b2e06e71102ee30e76e31e72e43e33e8ae61e2b56550e4770e2b2e71e42e76e5b1e4de9a01ee4ae23e80e0cfe9e4ae27e898917ee46220e59e20e9883be4,0xaea41df1a771a1a6e92e35afcfc7007700a0a71e003ee1a5e21e1a09ee05e25e1a5e23e1a9e04e7ce30eea0e36e73700ee35375517350e4c51351715134d0dd11307766566d331d15151177877504ee1a3e08fe5f7f5dcf35b5f54e1a11df3303ee8a1a1a5dbf2a2a11cf0772e56e1a0afe0afe005f6fe0770e4788dbdbf5fe330edb9a9a0703360ef1e86e22e9be06e22e0a7e02e80e98e2551157e012e90e02e71e0a0e4a1e02e7d0e04a4a1e71a1a4e00e50e0a4a1e0ffe0e4a4e54e0a60cf0e0ffe0e50e4a0e12fe0e4a4e5ae30e51e75e00e4a4e54e91e037e9ace36e71153e01e7ce30e14a4a1e0a1150e10e4a4e54e0a60df001e50e0a4e15e50e05e0a60cf005be2b9e0a6641af88dbdb334a0e0ffe0e4a4e53e0a0afe0afe0e9a6d6d419f87070e4711e93e10e4a4e5ce30e50e4a2e15e50e001ee3be9aae300e90e41e77e00e4a4e54e91e00e51e73e03e76e45e91e0beac5e9ae00e74e00e4a4e54e92e0991e71e37e04a4a3e755116e344e34e75e30e602e601e76e34e7554a4a6e3077070a0a11554a4a0e32e40e74e03e31e06e711500ee07e71133e8de34e7ce30eea0e307e74a4a00ee307711554a4a5e35e7551155e33e8771e3a14e3a5511550e800ee08fe1e352e3ad30e3a3e21b3a3a53e866113e655603f1e51e4b56550e47602f69a4e655e88a1e5005e6770afe0afe5e9a4e50e003ee30e542e75b,0x775fbf6b42ef343f42dfd7dd71e6b8877dd1e00a5d3fdd0a42cf760e6bba77dba6b6b42bf6b0eba653e3a0775e63e2ffe2e3a08fe08fe3e45bdf5407701a7e65e4cdfe41e3a330afe0e642af5429f07708a66110e63b3b6e61e0afe5bfe761e0a331513115330773e5ae3110e06600661e41e0a0ba9e0de45e21e5a09ee05e20e5a2e2a7e21e5a9e01e75eea5e9ea426f277613f0a766ea425f0a2e74eea2e9d007ea0612f773377330a0a2e75eea3e9ea424f077d0a7ea2610f7337733752efc5bbf0e72e07ea5770e8771e52e85b5b5e2ffe665eaea55d02a2a127f08fe08fe3a3a74e45baf5481e44c4c7700e8a0e4551154e4cdfe4d0e0a52eea63a5b9f1e72e471e4bea2a2a125f5e1efe7e1ad00534e44e1efe551152e45e30eba2a2a0e70e1a1e9616f50e62a2a1e60e80e1a615f5614f0afe770e55ddf423f5422f880e0afe123f07708a8ad0e1d55005ddf1e38800e0afe5bfe7d0e0a577eaea1a1a73dd550ea1a1a7570afe5533d421f1e70e47700733ea0e700770075e3420f51e3778811550033532e1a5e30e73fcfc4e70e1a5f8f5b8f71a5e27fe0e305b7f1e73e0730eea3e7553efaae3a5b6f32e470e50e1a3eeb3e641ff71a003341ef70e477002e75eea2e1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 := dS 1707 [0x413e2f5237c859d0415230859d0489152308ede04152370414f2f52377a011d152377ad8041523082a7a0415230888041500d378856d041523081de041523731e041523788041c1d23788a1d01523788aa041523080404e152372de0415237880b1d15237881a041523085ce04152376de0415237e3d880415230849e04152370413d2f523788d8041523082a880415230888472f04152308880415123f3788272f041523080413ad5237c8d0415237880413ad52308c8d8804152308041b5e523719d0415237d8d88041523082c077d4523788011d15237884b04152308f9046a5237040c6a5237c8046a523704896a52375a016a523747d041523717d046a52378801b5d52378837d0415230890d9804152308980415230b08f9980415230898040c152308c8980415230898048915230898041523a7e083c0415363c98041537980415a4d371cd9804152308041f1d523798041f1d52308883c04153788041f1d52308aed98041523082c980415230817d9804152308fad9841523788046a2f52378804e7d5237c80e2d4152308dfd0415237dfd88041523082c0e2d415230829e2d41523788041525b7d2e04152370411e2f5237ade44d04152308041fdd523744d041fdd523086804153b376815d015237683a041523080464e1523768083d15237686c0415230801e041523768064d152376805d015237688806a5237,0xb9e041523704792f152374cd0415237c80485d1237c84b04152308c8079d415230882e0415237d80415230b08d8041523c7e0801d04153601dd8041537d8041550d3725dd801523707915236047915237d807915237d80479152308c801d041537c807915237c804791523088add8041523082cd804152308d3dd8415237d3dd804152308c8097d15237c83ce041523088ad032d41523082c032d41523085932d41523759032d4152308c804152da704bb2f152372c5a0152375ad2d01523798d5a0152375a0ccd15237a2d5a015237d2d0415237e5d9a0415230814d9a0415230822d9a041523089a0415218d7599a0415230861e9a04152308a2d9a041523080475d152379a0475d15230852e9a0415230804c92f15237062f04152379ed2a04152308592a041237592a041523080444e15237045c2f15237d80415234c082a0415234c08c8d1e041523086cd0412366cd0415237]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 1515) (nx := stop_x_6) (dH stop_P 1575 2025 [0x85e90a1e95e0f267f88d90994a4a99881155111e9002e90e0a0eba2e5d1e9637f51e2a0eea500331eea1a1a0e90e35702a2a73d550335441f70e681d4d08383badd0440fd77ba07713b3b810e50e10d6560e50e64b4b77550e1062df30fe30fe33550e60d660043ff0baba73eac3e8baba55e3c626f1e3c3e01fe3cbaba43af5488285f0e3c12cf4405ee8a44625f0eba43ef5439f0eba12bf87783c3c2eba62ff88ba1e3c5d2f0eba52e5b6e4624f2e443dfba2e41eac8a5b5b4e464b4b0eba1eac44ba43cfd66ba6630fe05d3f23fe23fe6e8008330e8ba1e81e23fe0e0a23fe23fe438f0880afe8284f0a12af03d043bf84b23fe3baba0a5d1f51e7baba5ba4e70eba8850eba442e503700533baba550e10055ea30fe30fe73d3550e630fe62cf3e5b0c3e2a62bfba001e75e03e54e92e01e75e03e54e91e030fe30fe60057e02e3a1157e01eba77baba50e30fe7d01e52e2ad050e4a2e94a2a2a1e73e54e9196f0056f9fe3e98a66118e61e0afe5bfe990e0a8e9a00ee3630e2a8b8b1e85e0cfe000e850fe83e2c8b2c00e8b8283f10d08b2c32a2a0e70e0a0e6f8fe71e0a6e62e0a2276f7fe1e62e0a0e72e60a0a1ebc670e8c0a70770a30a33e74e63e0a1ebc76434f0770a1e6990e6433f7d773e611e74467070770a30a30e6432f0e76e66e0a00760e72e6431fd71e6440e766430f7742e8d71e471177ba42ff1a6e9,0x71e3a44df34a4a48fe48fe3e3dd3d3b3bd0e9a559a9ad34cf666e7003353301e31e7ae31e86ecc2e97e044cf077070e473644f44bf077005665609e20cee00eca3e235d3ae03e54a4a3ae03e50e38835e06e81100ee30560d030d0e07ecc38835e06e81150e8be0771e62e866500e71e612e4b1e50e474540e5110e3a445990e52e9151a1e73e54e9636f22507635f08335664a2a2a1e73e54e9d0057baba44af1a6e75e1a2eba00752e94a2a2a3e70e4a2e9634f54a449f7110e9001e71e0a633f72e4a448f74a4a2a2a0e7ba5ba52e76e5b5e90ebafe4a4a446f077ba4a50e73e54e9d005773e6566501e62e911e7631f551a1a7663cf65ba5771e3a0e76e63e2ffe2e3a50e3a1e78e62e71e3a34b077baba566ea2a2a6e70e1a5e9d0055e7ae1ababa55baba51a7550e47663bf05335363af0077005570e00e71e00e11e7baba5ba76e12e90eba01fe01fe553ffe3ffeba2e01e85eea76e4b0eea1e0aea445f088d0a132f628f4e41e2cfe5e438832e4d0eba70eea661ebabbbb1e43e8ae5beaea5e90e85b5b444f0889890a9acac627f4e4443f52e41eac0e8a8e43880e5b1eac0e2a0eba77baba02eba2a2a772e2a638f9963df54e62a2a1e62e92eeb62df5577111a1a7d616f550533773e4b0e85b5b50a71e515e0ad3e50e82e5b54b1a1a74eba2a2a9cfe550e1a5e0ad3e50e92eba5d1a1a91e88e5b0e9ba442f9889,0xf60e4b3e6462f645cf6600a0a0d66441e606e60a0a0afe0afe5bfe60afe0e72e24fe1e60e96e66e7d66dd7d99d624fe7724fe76675fcfe5fe6645bf3b2f62d7f2bff60afe77617f6e7007332e9007e7660afe3e9aefe45af0a0a0e0afe770afe0e6dd2e6461f6459f6624fe776d0e6d1e6e5fe6e60e0afe2e2f663d6460f7daefe0afe0afe4e653e82e67756562e52e6dd66458f677d6e6770afe6660f62e2f13866770afe0afe770afe55110a7d055ea30fe30fe7363bf03e62c1f52e865ef60e50e4d2c0f0afe65ff65df50e85e1f50e83e54e0ad0050e600515dbea5660afe63e50e8d659a56065cfd0e4a0e84a50e83e54e0a2e1f5d51e75ebb003301e31e7ae3ea455f2e90a5e71a1a0e8d7d0e7ba454f1e0ad4b4b5eac1e0a990e0a658f2e0acb453f0ebb0e9d8e7d9fecb72ecbec0e9d0e90a0e71e0a2e4b10eba09fe09fe2e0aba452f771e5b3e0a656f79c451f1e9d70e39fe4a4a0e74e00fe2e90a0e70ababa44ef0e0a189f1e0a8a4b4b5eac4e0a2eac77ba8890e09d19090ba00a01b9f0652fcbcbacac0a00650fd15ad70eac1e4a8c8c5e1265f0a0a8e1caca265f90a0a90a770e0a9a9a0a35514a366ba00a0651f0dcbcb39fe39fe77cfed714a0a0a1e75ebb002e90991ebb1e9cbadfe00ecb7d1175fd5a3ffe3ffe7adfe0764efacac0a00d14ad15ad9c9c3e79e61e55e3a2b2b2e3a2e12fe1aae60e1a66d,0xe9a20fe668e9a6e4b553e700ee61e7662a2a770a70a60e8a1e6468f5467f661e2b0e8a3e2b5e60e066d760e0a114e3a0e56e13a3a5511360afe615f550afe0afe001556000e55e2f2a2e0a1e4b1e2a6e0a776661f466f01e2b77110a0a76d465f06672b2b0a70e2b1e82e62e7665788687785e9fe6645ff56886d77d05ee8a1e6464f545ef0e87766e9fe6e6670fd66668f76652e60e2b7e6463f645df661e2b8a662b2b5e60e466667f665]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 := dS 834 [0xe5d04153b37089d4153b3714d04153b3722d04153b370474e1523739d0415237041e5e523762e04152370415e2f523781e3a04152308e6d3a0415230804103d52373a04103d52308c2e3a041523084bd3a04152308048dd152373a048dd152308f0e0415237e2e0415237efd041523772e041523791e6c04152308dad6c04152308041f7d52376c041f7d5230892e6c04152308a0e6c04152308046dd152376c046dd1523080ae041523768e041500d37041500db23f37bed041500d37041500d77e37fde041523704eb2f1523723e04123623e04152370982f415237a52f041523713e04123613e0415237abd0415237abdaa0415230857daa041523083bdaa04152308047dd15237aa047dd1523080416f2f5237bfd041523704592f15237d52f0415237eee041523706d1a0152370ab1523604ab152371a0ab152371a04ab152308f90ab152370acd412360acd415237f90acd4123704892f152373cd04152370416d2f523704492f1523704136e23604136e5237c843d04152308c8aa04152308c8041c1d237c8572f04152308c80672f4152308c80415f13f3704176e5237]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 1515) (nx := stop_x_6) (dH stop_P 1654 997 [0x1e77e42e91ebb0e98e4cb0e744745e39e9a5e32e01e15e3a0e10e4a6e633772e3a3e7be63e7559e3a225e3a5ccf53a0eab7e60e1a66d71e3a14a0e2110e611e6d1e6ae36e3a5cbf52336e9aae36e71153e01e7ae39e20cee00eca3e21e5a7e05e21e5aae05e51e5a5e02e0a3e52e0a2e4a55d054e01e4b55116e0a779e20cee00eca3e23513fe3ae03e54a4a3ae03e50e30e2b5e04a50e4a4e50e2b2e2a1e4a472f4a4a50e4acaca52b2b0e4a5c8f70704a0a0a6e71153e03e700e98e05c7f1e70706e73e2a2eea1e67eaea2a2a772a3a3a9a9a5e3a471f50e3a1e9a3a3a8e9a3e3a770e2a2e0a3e57e0a5566556650a0a1e42e0a0e4b001e3a116e0a0e6556651e2b6e62e2a60e9a08fe08fe3e45c4f60e3a00a0a01a6e64e3a06fe06fe400ee06fe6e66e766d4499d61e4c60bf0efafe0e45f9f665c0f470f2e3a7761bf8e71153e47e76642e9ae406fe06fe44e3a5c3f60e3a4c776224f66fafefafe8e6440e3a445c2f70e46677662e72e3a1e74e62e71e3a9e2de05e60dee05e65e07e69e01e20e52e64e20e52e42e51e21e78e62e2a62a2a662a3e646ef546df1e2b8a664e2b5e60e466d760e2a6e9ace36e71153e41e7ae39e29e5a15ee001ee25e5ade046cf513fe13fe4a8800e2bb6fe6650e800e13fe1e14a51e83e12e0a661f5510e560e13fe15504a6000e56e656e14e0a65651e75eea5e93e4bea469f077d4b7,0x69e01fe5e5b884e01fe0e62e0a0ebafe4a4a0e98a66115e6ae01fe0e5b0e0a6e01fe2e5bdbaba0e12e0a2e01fe0a8e01fe8a5b5b5eac1e0a2e01fe1e7ce62e0a6478f0660a70a0e2b96477f6603e98a66117e6000e9d990e0a1e8ae5beaea4e91eba476f0889890a90a8e08a5b5b5eac4e0a2eac779e9a8e07e3668c8c688f3013fe13fe0a0a9a9a0a0ffed804a663e85e0cfe0081e0cfe88d1e0a00e0a880a8b15fe662e8b0e8289f10d08b13fe13fe28af80a15fe38685f60e8cd04ad10d0a0a9c7700704a0a0a5e73e02e91ebb0e98e0cb1e700704e6475f71e0a6e64e0a0066474f661e2b8a66117e60e066d760e0a61eba473f890a1e95e5b2e0a111e9008629f4e41eac8a5b5b5e433880eba2eac77663681f3213fe13fe889a20fed8661e85e0cfe000e8d1e0a00a0a8b15fe662e8b0e8287f12d48b13fe13fe288f15fe3867ef633d14a8a44d889c7447baba]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5))) ++ ((stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8)) ++ (stop_d_7_9 ++ (stop_d_7_10 ++ stop_d_7_11))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 stop_l_7_5))) (LevelN_append (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8)) (LevelN_append stop_l_7_9 (LevelN_append stop_l_7_10 stop_l_7_11))))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 1725 = stop_d_7.length := by decide +kernel
def stop_d_8_0 := dS 1648 [0x15231b086ba804152308a8041ca52308a80415234c087aa80415230888a804152308a80415fc23088ba804152308a804152310d084aa804152308a87c041523088aa8041523087a80412377a804152308a80415d0d2308a86041237a8604152308a804b95237041521c6c9041536c9041523763d041523703815236043815237280415237bbe804152308e80415231b086be804152308e8041ca5230890de804152308e80415230b08f9e804152308e8040c152308c8e80415230881de804152308e804152b2308e80489152308e8680152377e80412377e804152308e86041237e860415230828e804152308e8a8041523080494e15237d0e04152370484e15237fede80415230829041523729e80415230820d041523720de804152308041bdd52371bde804152308bb0448152308044815231b086b044815230804481ca5230890d0448152308044815230b08f9044815230804480c152308c8044815230881d04481523080448152b23080448891523082be041523704cb2f15237fad0415237ba041236ba04481237ba0448152308040912360409152370409481237040948152308190452361904152371904485237190448152308041a6e523704f8523604f848523704f8481523087a04815237880481523704815852377044812377044815230860448123760448152308280448152308a80448152308e804815237,0x287c04152308288a0415230872804123772804152308280415d0d23082860412372860415230828ea04523728d280415230828041523133f080410ad5237280410ad5230858d041523758d280415230804131d52372804131d5230851d2804152308280415c6e2308590415237592804152308041b9523720d2804152308048c1523728048c152308bb041b952308041b95231b086b041b952308041b9ca5230879e04152370411f2f5237d3d041523792d04123692d041b923792d041b952308041e9236041e95237041e9b9237041e9b952308041b95230b08f9041b952308c8041b952308041b952b230888041b952308041b95fc2308d9015236d901b95237d90415237054d1b95237041b958523087041b92377041b9523086041b92376041b9523082804b9523728041b952308bba804152308a804]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1725) (nx := stop_x_7) (dH stop_P 160 6528 [0xdee2111e2dd226e81a00df1a9b29bae0d0fee02e2dd2d22dde6a1e06afe2e17fec7fe2e17fe3e6a6e20dafc2fe2c1fe8afe6a6a0e17fe63fe1e17fe0dee2dd1e2dd2e2d22d2e2d1ad1a9b9b6bfe8e20f1f2e063fe3e0d0dee05e2d1ad1a6e2d0efe22dd1e2d1a5e2d0e9d3a3a2e2dcbcb0e1a9b1e3a92e00def0e1a03fe3e064fe02ee301ee2d2e2dbbbb906ee2d16fe13ee479fe44c6fe2efade40e7007707fafa71e97fafa7dcbcb96e71d0ecbddec0d99decd91e02e491fecbcbfffec0fe086fe090efb1e7d0e7d70e09c5fe7d99168fe177cbcb40fe7ddd0d040fe1e7009907fafa2e7d0e7d1ad91a9d1a0e92e3ad1ad1a0e06e7dd0dd1a1a36fe336a6a64fe0e1ad336a6ad1a1e02e458fe57fe076febffe1a1a36fe331ad1e31e1a0dee2dd1e2d3bce4d0eee0d2e23cbd3aaaad1e0d0e04afe6e2dcbcb38e23ecbdcb22dd22d0efe0e2dcb4e0d2e04afecb8e0d2cb2e20e3cbd1aaaaacb1e0d0cb00cb0dee2dd1e2d5ace4d1e0be285fe00ee0d3e23dd36b6bd00d2e04afe6e2d3d38e2111e2aaaa22dd22d5a0e2dd4e0d002e2dcb0e237fe8e0d2d2e20e367fed1a6b6bdfb40fe0d1e0cbcb6e2dda22dd229b0e36a1e3ad005e3dd2e37e02e3acbcbd221e1a36fe33001e36e2d0efe22dd22d991a1a1e3a9005e91e39e0d0e9d3a3a2e2dcbcb0e1a9b331e0d2e303ee2d014fd014f02ee2d03fe14ee4d00d1e04efb,0xfe42fe09fe2cbcbdcb8cfe0e1a42fe09fe09fe3cbcb1e92e3aeb4e92e3a1133d2fe4dfe335bfe334e1ad332336a1e3a91e3033d00ee3de28a0e20e8bbbb3de010ee2dd1e2111e26a6a1e2dd7e0ae27e8bbbb3aae20ebb8a8a228a8a228a8a2aee402ee255cbcb3de015ee2aaaa226a6a1e2dd7e09e19e6b6e273fe2bcfe1e001ee1aa2e10dee29bfe118f1e210cf97fece4c4fe08ee07e23cbd3aaaad0fe1e0d5e05e2dcbcb3be2d0fecb22120f117f2210bf0efe0e20f6fcb4e078fe8e06e20e3cbd1aaaaacb1e068fe0cb2e02e2dd2d22d2dd2d22ddddddeaa6e20b2f2fefe2169fe4eaa3e2d4dfedcb22dcb1e2d4dfe2dd25225d4dfedcbdcbd4dfe227b4dfe7bd228a51e28a4dfe0e26adccfe4dfedd6a4dfe0beeaa7e269fecb22aaaa287fe2fdfe22cbcb5eaa0dee211ff99fe1e298fe96fe7e23dd36b6bd0febe40e1f2e0d10ee05e2d3d38e2dcb2e211ef115f22109f95fe6e20e3114fd1a0ecb220f5fc9fe4e00e0f0040fed03ee02e2dd2d22d9e9b6e20dcf0d2f20caf74fe2e0dd2d22ddddd1e9b66fe0e9b2e2998822822d1ad922d3a1e2d1ad8d1ad8d1a03ee9b6e20dbf0d1f290fe8bfe229b9b2266fe1a3e07b97b3228a31e28a3ad31813d80e23e9b1e1a3e9b0dee2dd1e2dd9e2c8fe13ee02e3ad3d17fe17fe6bfe00d5e05e2d3d36e2dd22dd4e26bfe1e3a92e00dff303ee02e3acbcbd221e1a36fe335e,0x2e47071e00e336fe0e06e739c9c0e9d333e1a5e01e44e08e410e0d06e838309bae0111f4e01e03fe18ee03be02e40efe0efe71e1a8e0d0e7d772e4d9c9c0e3d339b339b33228e71122d4fe4dfe22137f0e9110f91e70997e0772e22e91773e27b775e073e2d5ebb221e90e23ecbd3e76ebb14cfcb22136f0e910ff99d73e01ebb994e0d78e0223e76ebbd3fecb22cffe82210ef0efe1e74477e43e70e3a7d3d772e21ecb1e4d0e7d272e20e74e20ebb77bbbb2e76ebb14afbb1e23ebb8a0e79dfe82210df621ebb79fe74e47de4228e71122159f149f2212bf330e1a1e7ae377d772e2dcbcb0e3d332e21e1a1e0d4e35e7cb77d1e92e27b7b1e2d771227b7b5e21122158f148f2212af0e96a6a7e70994e0d78e01e23e78a22111e21122157f522129f0e3a6a3a3a0faf2e743a3a8e42e20e3acbcb722d773e28a0e7c6fe775e41e3a3e7dcbcb38e21122156f522128f334e1ad31e26a2e70e31e4d00ee3cb3cb314a4a88115511d5fe1147f4dfe13cf6a127f8cbfe86a6acafe5afeeb59feebeb93fe49feebc3fe8dfe0e1a49feebeb2992722733cbcbdd0efe228220efeccfe114f80c5fe9d1eebd2267fecb4e96ebb146fcb33cdfe331e1a0ebbae30e93ebb0e3d31e1a221e1a00e3d0e3d33220e329924ebbeb0ecb314a4a11ebb2cb23ecbdcbd2ecba0fecb13bf6a125f89afe86a6a102fbbbbdcb3e09fecb09fe09fe92,0xe9311551194e1ad330336a3e30e70077074479e03fe1e02e4acfe1b9f01b6fe0fe04ee03fe0e003fe03fe2e7a8fe0e4ddfe4a7fe070dcfe72e03fe001e1a1e03fe111f03fe0335e09e4d0eee08e47afe0e03b8e0d2e439cd30e0d0e0dffe03dfe03e6b1e01e4d9c9c31e0d1e0dffe9c6e04e43e9c3dfe9c004bfe00efe5e0d49c2e40e39cd31e0a6fe09c009caaaa9c6e6b5e09e4d7e05e41a9fbe0d001e43dd30e0d0e0dffe5e08e43bfe0e05a6e0101eaa1e01e4d3d31e0d0e00e4d9c0e07dfe6e0d0d21e40e351fed31e0a2fe0d09c9c1e04e4111e0aaaa00dbfe05a4e00e9c3eaa33e0dd2e35e02e4dadaa5fe00e300e35e01e439c9cd3e0189f333e1a6e9b33e01e37e0d0e9d432e4d9c9c33e0184f1e32e92e40efe0efe91e1a00e33e09b9b333e17fe7e02fe0e8a2e88a0e40e83832e03e4d0e010e06a0e0d00ee0d1eee0ae02fe7e89899e4d0eee44e02fe2e48a8a448a8a448a8a448a8a4e44e02e51e00e4559c9c32e08e4aa006a0e0d00ee0d1cee00e78e06e43e95e0d773e42e9d77aaaa7aa2e700772e51e9744559c9c9beaad1eaa2e02e4d9c9caaaa0d090eaa40fe0011d07b77b7bd7008a71e48a70e06a943fe7d96a7aad76bdd0e78e03e477002e940fe5e0d0e72e42e9d776b6b70e9c2e87788447e83839e9b03fe2e9b3e02e4dd0dd1e30e9b36fe1e07b77b3008a31e48a7d31713d70e09bd30e1a3be0,0x58a56e6a1e1a1eaf5d0efe1a1ad0efe0500efe35fe5dddddddddddd9e6ad1ad1ad1ad1ad1ad1a1a17fe1e6adddddddddddddd0e6a1a1ad64fe1a0e70077074479e6a00e1a7b0e1a8a70e40e1ad0e1a12e1a6e17fed0e1ad0e1ad0e1ad0e1ad0e1ad1e1a17fe17fe8e1a1e02e4dd0dd3e1a9b33e17fe184f064fe0e1a9e1b9e6a01ee9b6e2ddadadd6a0e06a6a2e3de1bd31edad80e03e9b2e1a000e72e06e755112e90e00e72e02fe2e95e01773e07b0e73e02fed5e00fe006e93e0d79e03e9cd770e02fe7b7b0e04e00fe2e91e0440e72e43e75e00fe48870e41e72e00fe37d2e7d472e4d772e41e9c0e74e02fe0e00fe7700fe00fe3e78e43e78a44111e41170e4111e48a8a448871e406e37e701174e30e7d772e02fed9c9c8e3d332e01e1a5e79c77d3e9d71e02e73e0d79e07b7b1e0d770e02fe7b7b4e70112e91e01e02fe2e74e43e78a44111e41174886a0e44e7d9c9c73e4d772e4d773e48a7730e43e7d9c9c00ee33e72e41174e1ad31e46a3e39c39c0e03fe5dfe1b1febeb49fe1a14a4a8811551156a886aeb49fe1a1a07707227339c9c1eebd7d0d0051fed70efe008000efe43fe789c6e33e931191e9c4e32e97229c9c4e3d33000e3d31e1a001e1a077072270e9ceb0e9c3d9c3e09fe03fe03fe09c9cd9c1b0f09fe09fe42fe1a14a4a8811809c03e9cd9c71e9c6a886acb42fe1a1a39c9c2e97223eb00ee33,0xefedd05aeafe23af3b3bdbdbd0e3b1edb5e6d0efe0efe001e600eafe0efe23af0e0efe00edb0e4a0efe0efe21ff66110e620ff0efe0efe2edb3e3b6b6b0efe0efe1eff1e2f0efe0efeda0efe1edbd66abab2e61e3bd0efe0efe0e1a0efe0efed90efe0efe5a0efe6a6a1edb81fe0efe1edb5e23b3e0efe7e40e0efe0e32e00e4a3321ef3a3a2e2d3e0efe3e01eef2e31e25e5a0e01e43301e5a04af0e004af000e26fe222e5a3e0d0ddd0d22d0e5ad5a33dd03beafe23af41fe41fe1e5ae7feca1e5a21df215f1e5a31fe31fe4e5aaaaa1e5a1edf1e1f1e5a80fe5a5ad0e5ad0e5a0dd0d22d1e5ad0d0e0dbdb660d0efed0efe00e5a0ababd9d9d0d22d001e5ad5ad339900efe0efe115a5ae6fe4a5a5a21cf55a0e15a5a20ef51e5a113e5aaaaa5a5a1ecf1e0f5a5a70fe5a35fe51e5a111e5a5e012ee417fe07ee0de6ad03e6a0e06a6a1e7b2e4aababd9e6a1e7bdabab1ad4a4a2e1a1e7bdababddd4a4add0e6a1a1a1a6ffcfe1aabddab5e6aab1ad1ad1ad2e1aabddabdddddd0e6a1a1a7cfebbfe1aab8ad8ad8ad8a0e6a1a1a8ad1ad8a33fe8a9eab8a1e33fe0e8ade6a1e78a1e33fe8a8a77662e1a1e28a1e33fe8a8a22d66d51e6a1e42eab3e8ad0e8a10e8a1e6a2e40e8ad0e8a2e33fe0e8adb561edb2e5be6adb1ad1a5661e2a2e1adbdddb56655d0efe0efed50e6a1a1a1a4f65fe1a00efe7b57b0efe058a5252,0xeab0e4a668a66116e6fafa66203f766880eab5e633990dd66d0666a6a1edbd64edb4eab4e699660e425ff6623ef066235f0e621eab231f7668a66114e68a661661666a1e6fafa66200f7668801eab00990e05e1abe01a1a1e01e1a7b993e07b7b0e9226f71a2eab212f111a3e01e8f1a1a0e0a000e1a1e95e41a1a1e41eab230f0e98a8a1a1e455111a3e41e7f1a1a442e90e40efe0efe91e1a40e96e48a1a1e41e1a1e91e17fe251f23df0e1a01a910e922ff0e9225f71a0e11a55110e1a1e17fe1e5f1a1a9b9b2e9d2293e1ad2e9d0090e1a1eaf99d990e1a1e93e6d91e1a1e90e0efe1e099d0efe23cf0e1a00edb4a4a0e9224f66110e6d992edb1a1a5e0efe1e17fe1e4f1a1a9b9b1a26e0992e07b7b0e952fe292e2211f1193e01f8f990e0a4e20efe0efe900e900e95e01b1b993eab03eabd22d00efe00d0d04e98e04e31b330e07b7b0e946fe3a3a2e2210f1133e01f7f2e32d3e33e2ebfe62e33e022ef0338a3a3a1e2551133e0e5fe2e33e2dd00d0efe9e31b331e03e2259f62e3a6e20efe0efe235f20e3a20e3a1e43e222df23a3a8a3a3a1e255113a3e41f2f41e3a8a3a3a6eab1e00e62e33e022cf033221f3a3a1e2551133e01f1f2e35e25a5a8e3d331e25e3b0e01e4330333e0d0e2d22e3b3e0111e3be8fe4a1e3b220f216f1e3b114e3b6b6b1e3b1f0f1e3f1e3b71fe3b3b1edbd66d660e3bd0efe0efed0,0xe07e86a6a5e80883e8bd882e8bd8b2e80e8b0e8d1e0a00a0a2a5f1e0a09fe1e0a08088d8d8b27ef6a6a886a6a1e02e41100d5009b008b029df1e0fb00ec4e01a4e03e4d0ba3e029bf076a886a8b8b5e01e43e04e43e8bd8b02e8bd8b088b8b6a09b8b08b0e029cf1e0fb9e01a02e2dd0d22d003fed0d2203fed03fed03fe6e2292f28af0286f27df0274f003fe1e02e4d0d0d003fe1e00dee2dd1e0dd006e83830274f05ee003febe0fb02ee01e41e02e4b30a32e08e4d0e0d0e003fe0e0293f13ee08e410e0d0e09b0e06a9e00dee2dd1e0dd006e83839b09bce0111f0bee01a3e06e88b8b36e8d0dfe00dd1e09b9b1e01a1e86a4e0ad04e1a7e01a7e30cee271fe6e0d4e06b05ee03b7e0d2e2d0d038bd30e0d0e027cf002ee23e8bd8b0d8b8b30da1e0d1e06b2e027cf8b2e062e0d28b4e2d08b6a886a1e0d08b008b0cee280fe6e0d4e0aa05ee05a8e0d3e2d0d03dd32e027cf002ee2111e0d50d3d3070fe1e0d1e0aa0e0d8b4e05a4e0d0d4e2d0d6a886a1e08b8b5e012ee49b0bee02e3a8380e6a2e00e6a6e2dda00dd7e86a86ad1e09b5e05e6a2e02e3a831e0a1e1aabab1e9db241f0e900eab7b7b0e9228f792eab0edb0e9b8fe0e9206f990a0a0e92eab6e9db0090edb7b91edb6a0e93eabd0e64edb7e9d9099d9dab96240f0e90d993edb6a990eab7b7b0e9227f66116e63afe0e9205f990e0a1e646623ff0e62,0xe0a08b8b3e210a0a3e07b3e0a5e08b3e2d1e1c1e8b2e03e8bd7e1c2e8b2c5f8b8e0a2abf1e03afe9e00e0a0227e82e8b2c4f8b0e82aaf1e4fa3e40e83e20e8bd882e28b8b3e85e40e80e23e88e211222c3f51e2111e28a5e81e42a9f1e4fa9e40e89e27e838301ee010ee2dd1e0111e01b00fb2e0d5e009ee28a8a228a8a2e28a0e20e83a83a8a1e28a8a28ee48e27e88b8b3de015ee2eefeedfe00d00fb2e0d5e003ee13b0296f06e2277f03b1e0de1aa2e10cee2277f6e02a1f4e029af05ee03bbe2d02bff038837e005ee22bff8b088b8b30da1e02a0f1e0299f7e068e2d08b6a886a5e02e2dd0d22d05a2bdf02baf225ad5ad5a0e02e4d0d05a0295f06e2128cf0aa280f0276f05a1e03e2d5d8b00d51e2d5007b57bd008a51e28a51e05a2bcf05225a2b8f55a5a2b4f8b5a5a35fe55a5aecfed5a5a0e02e42b0f5002adf8b0029bf500d2a005a0294f07e228cf8b00280f5008b8b00150275f05a1e00bee2102bff7e2276f883835e029ff4e0298f0fee05a3e002ee2d8bbe20e8b83830275f86a86a1e029ef1e0297f01ee05a05e88b88d0e07b7b1e010e87b0e014e21100dd7e86a5e0a2a8f1e027fe6e0d86e06a6a4e210e28a0e21122d50e22e3a2e0a2a7f1e4fa446e3a2e20e3a8b8b81882e21b1b5e0ad3a3a2e26e81188d50e86a2e82a6f1e0aeb0a0a28bf27ff6a6a886a6a5e86a6a1880880e8b35fe5e0add8,0xe1b0e76c6c48a8a44d8a8a2e33e1b0e8a22d6c6cd52e1b8a8a6e33a84e1efedada0aee35e1b8a0e3a6c6c827e3ae1b7e86c6c3a6e76c6c2e0a1e28a0e1b0e2d6c2d51e3a1e42e1b3e8ad0e8a10e8a1e40e8ad0e8aab8a8a0e84e3a3e88a881b1b0e3a83a4e0a3a2e80e3adada823e0ad3a3a0e23a53a55fe55fe5da2e555fe55fe7b37bd55fe55fe8a3a2323a8a335feb3fe555fe3d2e3ad53dda303dadaeffe31355fe3d353a3a2e2a2e2f303d303e3d355fe2e3addadad5036a3dada6a6e300a0a1e3a8807ee3d355fe1e3a2f8fda33b3fe5317e31e0adad8d7e8dda3115e0a62e8d880e1b1edad889b0e0ad0e0add835fe8800a0a00e3a0e806ee34a4a11e3ab0fe331eda2e7fda6e32e80a0a1e57e85adada5a5a0e0a1e4b1e2a2e0a80a0a884b4b55ddada5efe55a885a0a51fe67fe0a11d87b87b7bd8088a828288a8b0feb3fe5ecfed800a43fe8d0a0881fedd1e0add8d7e8d588dda4e0a5a5a1b0e8d4e833d3e0add80eda0dee2111e0eefeedfe009e6a06aae0111f4e0fb0aee06a6a3e039b9b7e35e83830e80e9b18af1e36e83dada801e33e1a0e70077074471e92e4b30a3007b77b3008a31e48a7d310a13d0a3e9b6e0d2e9bd6e9bd0e9b18af9b9b1e02e4dd0dd0e32e1a2e9b189f1e9b1e0a2e3adada0a1e9b001e3ad9b9b00ee32e0a2e3a0a30a3e018af339b1e3008e1c11002c6f50e0a2acf1e0b8fe3e00,0xe08e3a4e2dada820e820e81e43e28a88221e3a1183e43a3a6a886e1b00da5e36e280fe70fe1e38e02e3a1155e324df332e23d2e3a0e01e433033005e23b1e03b3b3e04a313f4a30030bf31e2309f3a2e07afe32ddf3000e3b1e14fed6c6cd6c6cd3dadd3d0dadd080feb4fe31bf82fe2ebfdadad3dada14fe14feda01e6cddada3ddada0e0da00b4feda31bf600604a4a01e6c2fdfda33eda82feda2ebf0e04bfe2dcf06600a0a0d6c6c1b1b2e6c6a6adada2f6f8dada9b9bdadadddada70feda35fe81eda6a6a1eda5e271fedada9e30eda2e35e225bf331eda5e32e23d2e3a0e01e433033005e25a1e05a331a9f085fe00d0ddd0d22dd32eafdd33dd071feb4fe31bf00ca312fca30030af31e2308f3a2e03bfe32dbf3002e5a12fafd35efe2eaf0dd0d22dd3d3d0d1e0ddadda05a005a7dfe37fe1b1bd0ad0ad88228006a6ad82e5f8d33a5fed0dada04a4a052252fcf53112faf1135efe52eaf0e0dbfe2daf02e5a0eda11335fe589e228ee02e3a2f9f32e9f0e01e1a232f0d01e4b33dd80880e1b7b4e8f1fe4a4a4e0a94e8ddada803e0add80e033e1bd0e833880a07ee31e07b881b1b3e3a4a4a85e37e1b0e8a3e1b3e8ad8a0e6c8a8a2e88a0e1b0e86c6c3227e1b8a0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 1515 [0x41234c77a60412376860412376041582378b604123760412310d74a604123767c0412373960412682d604123760412086604123087fa60412375c6041237696041237596041237604118237bc60412372960412376044912377041236bb60412376041231b76b60412376041ca23790d60415230860415230b08f96041523086040c152308c86041237c860415230881d604123760412b2376048912376048915230860415234c087a604152308886041237886041523086041fc23768604152308604158523088b604152308604152310d084a60415230867c041523087641236760412376041d0d23739604152782d6041523080415208660415208760415230808fa0415237fa6041523085c04152375c6041523088a04152378a60412378a604152308696041523085960415230804118523760411852308bc6041523082960415230804491523760449152308bbea04152308ea0415231b086bea04152308ea041ca5230888ea04152308ea0415fc23087ea0412377ea04152308ea6041237ea6041523080e72f4152370cc412360cc415237041613f236042dd15237bb2804152308280415231b086b280415230828041ca52308280415230b0828f90415230828c8041523082804152b2308280415234c08287a04152308288804152308280415fc23082804158523088b28041523082804152310d08284a04152308,0xc88a041523088a0489152308888a04152308688a041523088a04158523080972f415237dde04152378a762f0415230804142d52378a04142d52308043dd1523790d70412377041230b77f90412377040c12377041234c777a0412377680412377041582378b704123770412310d774a04123777c0412377041a9367041b3d3670465e12377041db2377099d123670b81236704b8123760412367c8041237704891237788041237768041523087041585230878a0412370415a936041db52370b81523604b8152376041523778d041523741e0415237680415d0d2308041585d0d230890d60412376041230b7f960412376040c12376]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1725) (nx := stop_x_7) (dH stop_P 833 6832 [0xad0a0a3edad0a0a0e1b7b7b0e0a4e6c4e0a991e6c44da322f823e85e6c0e477461e81e6c1e8338d0d008d81edad31eda0e84e1b0e6c3e86c6c0e486c6c321f06c6c8823e88a886e6c8a883e6c8a880e4774665e8da88d2e88e4bd8088310f830ff33340f331f6a6a883e1b0e03e1b7b7b4e8303f113e0a0e1a884e4b4e3a3e80e3adada4e0a305f0e3ad03e88a88111e3a113e0a0e1a0e26e1b6a2e0a336f320f6a6a7e834e0ab2fe2e3f88d07e8302f530e14e0a0e1a0880eda18835fe3e83e6c0e80e6ad1e0a9b1e0ad80882f4f82f3fda31ff6a6a7e8effe883eda35fe88301fda30e14e0a0e1a2e1c000a0a001e0a01e0ade00a0a0e07b0a0a7b0a0a07e1c300f113e0a0e1a004e4b7e488221e80e4dada840e840e82e42e88a881e4551183e42e0f4b4b0e1a8a883e48a889b9bda0ec1e9b335f31ef1a001a9b86fe00a0a88228006a6ad8d8d3dadad00a5fe077071155115001e9b2dff72d9f0e1a2e2f73dba8dba343fe781e14fe3e6cdda8dada6ada3da9b0eda1e0dadadda31df1a001a1e14fe1e6cdda33edadda81eda000e9b0e1a6e8dada302e39b9b1e31a1e31a5e35e830dfe0dfe83e9b5e01e1a2def2e328e00a0a0e07b7b4e1c2fef114e0a994e2dada0a00e0a00e0a5e0abab0a0a3e1b03e1bd22d0da00d0d04e0a8e04e3ab0e37b0a0a0e03e3a110a5e3288ae45e8dd00dda6e39e28a0e3a1185e3ab33,0xeaad997bfeaaaa1e02e4dcbcbaaaa0315f0900cbcb2eaaa2fe1eaa02ad0d442a2add2a04a4a052250e06eaa5a2ad5a55d54eaad0e2adcbdcb001aaaa1aafaad02a2ad72a2a7440e2a92ad91e07bfe2a2a0eaacbcb0660e098e2369f500e10e93e00e92e22e98e07b991990e093e2d3e60e92e66e0d92e090e0d91e0119e2368f66111e64e01e62288e2367f66111e61e43e26e61e4d265e2166d662e264e25e69e488e2366f66110e68a8a1e211220e64e401e90e01a5e02e4365f500e12e1aec0e0fb5e02e44e94e0360f99d994e03e44e96e01a3e02e4d91e0111e0364f66111e6ce009ee43b06ee21e3b00ee0d0e23e60e0d0e0373f0284f0d2e05e66e4373f6068e2362f61e0112e3b8e0d66226e61e0d06006279f665e0de49e25aae0d3e21e5a2e0373fbe21e5aae0290fd005e21e5a1e02e2d60e05a4e0d0d4e21e5a1e0665e2b5fe51e0112e5a4e0288fd0be2be6a01ee49e28a8a220e8a4e6a18ee41e25e6a0e01e41e1a00dd0d22d0e6a1a1add05e21e6a2e01362f0aab5fe3e2d5d600d61e2d6de6a0e02e4d500d62e1a0e07b57b6008a61e28a66e6a1e1a360f5d6007e2d600d51e6a3e016001514ee12e1a9e1aa11e6a9e01e49e6a2e08e4d0e0107ee1a17ee01b1b1e0a14fe324f907e1c0e14fe4e0a90e0a2e1b6e0a14fe000a0e14fe7b31e14fe7b0e0a3e1bd0e6c4e14fe4e0a1e00a0ad1b0ada323f900a,0x6a0e8ad0e8a00e8ad0e8a5e13e5111e2a55126e1d1558a55111e53e2f882e2a3e1d11e50e25a5d2e2a0dee1de06e10dee2aaaa006a0e0effebe09e20eee0d3e2353acf2e2a1100ee25a0e0d8e04e10e03e5112e2a7e1d03e5353adf2e2a8e15a0d2e00e156fedd56fed3a3ad55d53e5ad3d35ad3d6d63317f5ad56fed9d9d56fed66d333d9f5a51e5a39936604a4a05225b5fe51e5a111e5a0e2a5ad01001ecfe3c8f5a0ffe5d3e55ad3e2ad5d5dd855d0a5e5d5a5f0fe83e2adada1155d4a3e52fcf553c8f2e2add50e5a2e80a0a884b4b819fe19fe7b87b819fe19fe8a81e1cfe8a8085a5a0e8beefeedfe2c9f2c1f1e8d0e8d8d85a8b8bd5a5af0fe35fe1e0a2e4bd8b8b0addd0a2c2c392f8fbd2c2cd0a0ad0a0a80a0a884b4b83adfd8b8bdd5a5a8b8b081d5a2e5f88234f5a0a1abfbdfe0a19fedd19fed1cfe1cfed04a4a0522500d0e5a113bef280f5d55d5d5add55a55d2cd2cddd0389faad0dd3acfd8bd8bd0101316f233fd8d0ad0ad884b4b8dd1e5af0fe853a6f5a50a398f382f0a8b8b3efe5d2e50e5a3e2ad6d63ddb55d95e51e5ad5a2e2a66115a5ad4a5a5ad55110e520ef50e5aaa0e2ad0e2add5a35fe5505d3e5dd2e2ad2a2ad5d50aa88fed055d75e595d90eaa7bfe0e2a9c9c1155d4a3e50e05a5d0e2add50e00e7007701ebb1e974472acbcb9007b77b7008a71e48a7006eaa6a7d9d76a2e9d2eaad7,0xf2558a552e20e3a8851e411ee1d0cd0c0e1409f3e13e9f3def3b4f3aaf0c39cf386f0c03ee1aa05ee1d0d0de1373f0b4fe31bf27cf0eafe23af0c0cdffe04afe00c03e141df1408f8e13b3e8f82fe3ddf3caf3b3f3b3a9f003dfe39bf38ef385f005e1d2e17a2e15a0e1d0e1aaaa1e1dd1e10bee2d2e05a1aee0407f3e2d0d033dcf3b2f31e0ce1d2e1d2e1d2e100d0d02e23e10e031af0239f1e05e10e03e7f3e6f3dbf53b1f3b0f3a8f50039af5384f2a000aee17bf5fe2e13e5113e2a5e17b7b5e590a0a2e2a11f5fe12e50e05a5d2e2a3e19e7b1e11e7bd11dd11d1e7bd1107fed1107fed07fed07fe1e7bd11d3f3fd11dd372f319f27bf238f07fe1adf0b8f07fed14a4ad57a7a1ecad5d11e7ad1d4a4ad5115d5d1d1d5d4a4a2a5115d507fe07fed107fe07fed2ad2a14a4ad51153f5f5d1d11d1371f318f27af237f2a1acfbefe2a1e13fdf51e13f8f53f3f3f5f53e5f3e4f3daf53aff3aef3a7f507fe07fe399f5383f2a07fe50e153e1d4a2e13e06e7a3eca4e7ad4a4a5a14a4a1d11dd4a4a014a4a1d1102e14a4a108e10e4a4e10090a0a9077005ee18aae18a6e178843e10e8a2e131fe31fe288e9fe1e42e12e8a1e31fe5e16a0e8ad0e8a00e8ad0e8a5e16e7ad0e5151155151141556e1d152e18a1e53e3f88547742e10e53e31fe3e25a5d505d01eee178841e28a6e131fe31fe288235f1e43e17b7b4e8a0e2,0xfe556a3e2a1105e13eca006e104a4a004ad11dce0113e03e4a3e01e4a2e1001a0a0a1a1e04e13e5151155e4453f1e4112e41e1423f1558a554e41a881a1e4391f4553e12e43e1463f1445456e48a51e48a552e1dd051155eaa452f1eaa2e02e431ef023df0eaafffe0042bf0540ef401f2e53ecf53bcf51eaa388f0eaa2e1ca5cad00d51e1d55ad447f5dd5a50e1dddd0e0d0aaaa2e03eaa0e13e51150e10e2a451f2a2a2e1aac0fe1e1422f15e51a53d1f1a1eaa390f0e2a7e10e05a5d0e2a395f394f55d0553e03eaa0bee1d2e15a7e12eaa2e02e42e1aaaa031df023cf1e00e140df3e10e03ebf2a3bbf2a3eaa0e10dd0d44d1e5adaadd5eaa5a00438f6f8fe60e0feaa83fe83fe42af7421f740cf07447001e5a3ccf0a3b6f33dcfe739df1eaa6604a4a05225d51e5a111e5a0eaa5ad005ad51e5add1e5a0dd0d44d04a4a05225d5d11311dd53d3d33eaa0e5aaaaa00f9fe0dfef7fe0dfe00dbfe0daabffe47fe47fe429f7420f740bf88448001a1ad43fe85392f8389f1a1a56a6a3eaf83cbf83b5f31eaa38ff7387f00dfe0dfe7e2d11d1e04e25e11e4a4e290a0a91e0116e22e10eca004a05a1e0be103e1d01e13e03e7acaca4e1d005a04ad1135e06e28e11e4a2e20e30a0a31e0116e2d0e5251138e46e141ff053e28a550e38831e0113e20e7a2e11e05a0d2e02e12e23e51156e4119e23e17a7a225251e43e241e,0x3c3f2e2a9e14e5a467f11005e11e4a2e1000e5a337701e4ad15a2e1d4a4a2e11e5a0e05ad0d005ad51e5add2e5a7e13ecad4a8e14a4a11480f115ad4a4a014a466f110d4a04a4ad4ad14a02e1d4ad3e4ad4a50e11e4a2e1006a881a1a770be10e51155151155126e1427f1558a55112e56a6a553d5f851a1a7742e10e5d553e147df550e45d0dd55d055d558a55d558a550e15e52e5a0e10e5d552e12e5a5511550d441e122d051e1426f15e51e5a3d4f851e5ad55d550e5a47744e15ad1511512a469f151155a2a443f5a143ff43bf151155a320f27ff5a2a1b1f8dfe2a42df15413f404f2e56a3edf5a53c0f3bff6a2e2a2e1ca5cad11d51e1d50e102a447f5d2a05dddd050dd5efe50e5a056ab5fe6a55efe5ae13e2a6e1425f15e56a6a553d3f83e2a7e10e5a12e2a3d7f3d6f55d0550e5a0556a5535fe5502ee12e35e15e30e1412f3e12e5a3339ff38bf3de13e5a00e1d0e1325f0e100e1d0eee1b6fe6e1d1d2e1aa118fe18fe5a18fe442f5a5e102e1b1fe15a31ff27ef5a18fe1b0f8cfe18fe0e1411f4e1d15a5a3dff3bef5a5a18fe39ef38af18fe4e15e5a00e5aca0e5ad50e10e5a1e13468f151133e5a03d5a5a3343ef311e3a3e5ad5ad5a5a05a5a2e342cf15410f403f2e52e5a3bdf2e5a5efe5eefe5a280f5a5a2e2a3e13e5ae1d15a5a7e2a2e103a2f53a1fd5051e1424f15e51e5a3d2f5a51e5a35fe55ed,0x9fe5ad5add1cfe1cfed5a4d7f5efe4d6f19fe2cd2cd1cfe1cfe2cdddd2c2c4acfdaad2c2cd5a2cdd5a19fedd19fed1cfe1cfed5a5a1d0281fb1fed5a329f328f281f246f5a2c1b3f8efe2cd19feddd19fed1cfe1cfed2e5add5a4d0f5a2c4c3f4a2f2c3caf3b4f3b3f3a53a55e5a3efe3d353a3a3e3d33efe1e3a5e3d3efe5dd2e52e5ad5a1e2a3b3aaf3a9f7a7a1e5adca1e5add1e5a7a7a4e5aaaaa1e5add1e5a46df46cf5a5a5efe5a5a05400dd054455eaad1eaa2e02e4327f0245f0eaa0c2f00d05dd2e5d5d50eaa4a1f0eaa3dfe39cf39bf7a7ad0ca5dcadd00d51e4d55add5dd5a5aa4a1faa45ff45efdd0e028fe28fe400dd0d44d00ca2acad00dd1e4d2a5add2add5a2a1e0d5eaadaaaa4a1faaaa1e02e4326f0244f001d2eaa1b2f1eaad02add0d442ad2ad2a2e0d1eaa38ef386f385f9e19e6b6e271fe03b1e003ee1aa05ee1457f044bf06e2324f0241f1e0110eca4e13f1f53c6f2e2ace1caca11caca11caca11caca2e10e01eca2e03e7a17e7ad6e1d2e15a6e1d2e106e1456f044af002e10e7a0eca4e2323f0240f3e01e10eca4e13f0f3e0f3c5f3abf03a0f38df006ee1455f4449f46e2322f223ff1e40e1417f5e13eff53c4f54538cf4be15a0e1d0e100e1d0e17a7a0e20e10e208ee147df2e15a6e1463f2e144454f4448f41e243af0e10e25e17a7a2321f223ef1e40e1416f113fef4e1226e7a3eef5,0xf00e1de7af6fe05ee7ad0d06e232ff024bf1e07a7acaca4e7a511f54dcf2e2a0e1f6fecaca6e7a5a0ecad0eca00ecad0eca4e1d7acacadddcacadd7a7addcaca07fed7a7a07fed07fed07fe7acacadd7a7ad375f32ef285f24af07feaafe8ffe07fe0e7a528f7a7a51ff510f504f4dbf4d2f07fe4c6f4a6f07fe41df409f408fca7e7adca7e7ad2eca5aca7a1eca4e7ad2eca007a1eca4e7ad0d01e12e7a1eca7a7a3e232df0249f1e03e7acaca5e7a50ff503f4daf4d1f04c5f4a5f00e15e7ad6e7ad2e7ad4d45e7ad2232cf2248f1e40e7ad4e7a51cf550ef54d9f5454a4f40e16e7a51cf55ad4f6f5dd5a5444b1f5dd441e7a4e105ee7ad4d41e2d0e7a0e232bf2247f1e40e7ad7a7a51cf3e7a50df54d8f2e2a0e13e7ad7ad1e7ad55ad4fcf5dd5a5444bdf5d2a444e105fe05fe3a56fe1e5ad2e5a56fe3d3d3a3a30e5ad0e3d356fe2e3a32af0e5a2e3d56feddd56fed3a3ad5a502f1e5a334c4f4a3f33b3e9f3e8f00e5aca0e5ad0e5a13e5a00e5ad0e5a325f0e5a00e5a3c9f5a5a0ffe520fe0ffe0ffe5ad5a520fe20fe50ffe2ad2a520fe20fe55a2ad5a0ffedd0ffe520fe20fe55a2eaf282f5a2a1b4f75fe2ad0ffe5dd2e55ad5a4d7f4d6f5a2e2a82fe3def3ddf7a7ad0ffeca5dcadd0ffe0ffed51515d53c9f4d7f4d6f02a4bbf5d2a0547bf47afdd0e5a15fe15fe1cfe0e19fecadcad19fe19fedd1e1cfedd1,0xa0eca4e2331f05a1e0d2ecadca7a0eca3e7a5a50af4f2f5a04c9f4b5f00e1ce7a5a2e7a55bf2e7a5a4550f41e2548f0e7a3e3a1e40e7a53bf7a7a52df2e7a517f5a54f1f4f0f5454b4f40e15e7a0e5a2e4554f5d3a44ddd3a22d0d2308f5d54f6f5d54fcf51e12e5ace7a5a9e7a3e5a44d0e5a5e23e5ad305a5a2e30e7a53af3e7a0e5a4eff1e5ad5d5a5a3354b3f40e104e7a5e01eca1e00eca3e7a1aee01eca1e00eca3e7a516f509f4eef4d5f1e00e17e7adde455af08ee40e7a538f7a7a52cf2e4515f54edf50e44aaf440e14e7a3e4554f0e45abe44b1f0e44bdf429fe29fe405e5a1e0d4eaa0e5a3e06e3a1b6f1eaa546f0544f537f52ff052bf44522f0e5a4e6f5a334c8f1eaa3b438ff8fe00e5aca0e5ad5a0e40e5a1eaa5a5ad30e00e5ad0e5ad0e5a2bfe2bfe40e0ca3cad00dd1e4d303d0d4438eaa1e5a1eaa3e03e43bfe300d2e30eaa76fe00545f0543f536f52ef052af44521fd34bbfd4acfdd3514f3508f4e5f4e4f30eaa4a9faaaa6bf9fef7febe29e005ee20eca3e2513f507f4e3f4d4f1e011ae2caca00caca6e04e11e7a07e7ad4e2d2e05a002eca07ee407ee20e1000eca3e23506f4e2f31e00e15e0d02ee405ee2534f3e2520f2354e1f31e0119e25a0e0d8e04e17e2de40fee2308f0e25a5e44e2533f22529f2e23a54e0f51e42e1be7ad0d02e2330f024cf1e01e7a512f505f4ddf4d3f04c7f4a7,0x1f0e6b91fe00de13bba58dfddba3bd110e6b1e03dfedbe1aaaa4e1aa110e0bcbc607e6d65e6b0e600438f6f8fe1b9f6b04a4a2e6d61e3b111e3b0e6b6d0060770587f66fafa6e61e6b578f76aaaa60e3b166d660e3bfcfc0dfe01eea04a4a01eead0dfed3e0dfed0dfe3d0dfe0dfe33e6b0e60e6b0dfe00f9fe0dfef7fe04bfe0d6b57fe0770585f80dfe0efa1e0dfe1a1a1e0dfe579f81e0dfe38831e6b577f70dfeaaaa0dfe5e0de40fee23b0e0d8e004ee10e01142ff017ee1dddd9e1434f1377f334f289f250fd1b8f77fed13ee13b3b00ee13bde1d0a08579f802e0a9e1433f13b3b35fe80881fe662f6f8824ff60a1b7f0ccf0a13ee16b6bdddd9e1432f1376f333f287f24ef6bd68fed1dee12e06a7d9d76a905ee12e6bd0e6bd0e6bce1431f10332f0900aa73e6ba6fe068fe0e6b0bee1b6fe2e15a5a03eeaa6e23e10e070fe05a1e03e17b7bf5fe8e10e05a5a35fe5ecfe3c8f5a5a5eaa17ee133033009e1430f103303e307ee12e0573f3d3006a31e06a315ee1575f0cee006ee10e0573f0e06ade01e43b5e6d1e01a0064e30e63e02e3ad333e06a2e66e31e01e46b0dfe0dfe1e01e4d333e01a330e0dfe02ee30e0dfe4e02e10e5abe7a2e35e25e37a0eca3e7a0e5a334caf4b6f00e10ecad7a5a6e7a1e00e5ad0e5ad30e00e5ad0e5ad1e5a01ee7a1eca5e7ad2eca007a0eca3e7a5a0551f0dca02ecadcadca7,0xcfe0e6b000e3b4a0e3bd60e40e3b1e6b3b3bd30e00e3b1ebc5b1f665aff3e60e6b59ef6b6b5a438ff8fe3b3bbcbcd0e3b2afe2afe40e04a34ad00dd1e4d303d0d4438e6b1e3b1e6b3e03e47afe300d2e30e6b58fe001efc5b0feaea5aefeaead30dfe0dfe5a0fd1330dfe5aaf30e6b59df6b6baaf9fef7febe10eee003ee10e01ae24a4a004a4a6e08e107e1d4e2d2e03b000e4a3e119ee07a06ee4a0e0115e0d11ee4ebfe3e09e23b0e0d8e004ee10e0117a7a9e10eee4259f3e4be2309f0e23b6e404ee10e40dee1d3cd3c5e137af33ff291f258f3cabfe0d8f3c00ee1434f07ee1d4d46e233ef2257f1e400ee17a1aee13e3b03d0e3b1e12e3a33df3e3b5ffe303b3b2e39e13e3b5e15a1aee1d623fe23fe5a0fd06623fed65e13b3b82fed028ef252f6633cf33bf28ef256f623fe1bcf0d7f23fe7e11e3b9e1433fbe18e6b2e02e433af0255f1e0be16b11aa05ee1dddd5e1379f339f28df254f6bd0d5fdbe10e6b432f0dee13bddbadd3bbade1d0e6bd0e6b4e12e4338f0253f003dfed3e6b6ffe00d5f0e6bbe12e6b4e1431f119e7a9eaa6e280fe05a1e00e7af6fe3e7a5a5efe3c9f5a1eaa06ee1630fe58af65e16336f28bf630fe5dfec3fe30fe02ee130fe30fe58dfdd630fe30fe252f60d0682fed7e16a8e1b6fe11d18ee13e3b03d0e3b5e13e3b5ffe303b3b2e37e14e3b5e15a05ee1591f1e6b2e02e4335f025,0x115511555e1b6fe556a6a555d3f83e2a2e14e512e2add50e05505535fe556a5505539e1333e2a1e3d3300e35e15a556a0e35d2f336a6a33033b0fe3305e31e2a5d6f2a2a2e05e1aa551a05d1f0aa0e05cef0e07e10e35d0e2ad054e0aaaa0aaaa550e044d2e365e02e45a5a1e31a1a0e05cdf5e01e3a55112e34e06a33d334e00e455116e30dfe9e02e4aaaa01a1a1e05cff3009e30bee1de47e25e1228a8a228a8a18ee407ee1de010ee27a7a006a0e0dbe01e2a69e255114e39e25a5a000e36e0effe330e22e14fe1e6c007b37b8008a81e28a335fe81edab0fe35e8d8dadad33e02e4ddada0d3005cff3033033006e2588fdada3f4f3f2f006a3006a303303e34e25511556e3da00ee23f4f3f2f06a0e303ee01e41e01e42a9c9c32e08e4aa00e9c0e06a0e0d8e0d2e0d17ee02e10e3bbe12e35e15e305ee15a2e4ad13b6e11e00e3bd0e3bd30e08e4a3b01ee11e4a5e1d2e4a0010e4a3e13b05baf002e4ad4a10e4a4e2340f03b1e00fee17a00ee13b2e15c3f2e1645b9f41e15b3f0e13e3a1e45e10e3b2e45bdf34fed644d61e2309f3a03ee17abe12e3bce13b9e13e3b44d0e3b5e13e3bd303b3b2e30bee15a1104e15e01e4a1e00e4a3e119ee009ee10e09e1dde45c2f08ee44e13e45bdf0e43b9e401ee10e47e138fe38fe405e3b1e0d4e6b0e3b3e06e3aa]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 := dS 1677 [0x5237880416a5230817d8804152308980415237889804152308fad88041523080e2d415237880e2d4152308298804152308f3d04152373ee041523744d0415237bb6804152308680415231b086b680415230868041ca52308687a015237688801523704fcd1523704b7d15237a0d04152370bcd415237bb0415852308041585231b086b041585230804158ca52308041585238ed08f4d0415237f4d04158523080412ad52372c04152372c041585230804158527e2308041a5d5237041585230b08f90415852308c804158523080415852b2308b1e041523720d041585230804158a6e52308fb04152378bc8041523088b04891523088b88041523088b68041523088b0415852308041d03f5237041ac2f523704a9d15237041541d36e4d041236041dc236041dc5237f6d0415237c804152310d080489152310d0851e04152378804152310d086804152310d080415852310d084a041ca537f94a041537c84a041523084a04891523087a4a041537884a04152308684a041523084a04158523080a0412360a04152374a0a0412374a0a04152308041a3d2364a041a3d2374a49d04152308041e1d52374a041e1d5230804b9d15237c87c041523087c0489152308887c04152308687c041523087c04158523084a7c0415372ee04152370413f2f523704e9d1523790d8a041523088a0415230b08f98a041523088a040c152308,0x73d415237f9073d415230868d041523704152d5237e3d04152370412f2f5237c80415230b08c8f9041523088adc804152308c804152387e08041add5237c8041add52308ead0415237eadc8041523082cc8041523080411d15237c80411d152308d80415237c8d804152308d3dc804152308032d415237c8032d415230859c8041523080487d1523767d04152370872f4152375a0152365a0415237c1e04152379a041523710e0415237c80415237041b5d52372a041523704196d5237041f03f5237cae0415237c80415234c08048915234c08d1e041523759d0415237f97a041537c87a041523087a048915230890d8804152308880415230b08f9880415230888040c152308c88804152308880489152308aed88041523088804152397e080464d15237880464d15230805d041523705d880415230888077d41523082c88041523080416a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1725) (nx := stop_x_7) (dH stop_P 1500 5566 [0x2a005e15e08a02ee405ee2d1e21e8a38831e000ee25fdf0e05f5f8e04e15e22e8a181133e09e2d052e11e8a0e38831e07e22e11e05fcf05f4f2e01aee1d0d09e17a10341f025cf1e001ee18a6e101ee013ee27a1005fbf0e05f3fbe020e88a8a4e39e2d0e80e8a111e8114e37e2dd00d60e00e36e01b330bee1bd81e6cd38e1b886c6c34e0d2e1bd6c6c0d3005eff3033033006e25b2f6c6c547f439f3e1b6a303303e322e80e8a111e8113008a8aae301ee2dd00d6c006a0e39e0de02fed2e4d00fe00fe3de02fed00e00fe0e06a0e0d4e09e4d17ee00e11e81e150e13e51e81a1a85e7f88e10e80770dd80e2888a882882888a881559e11e3a078e3a0e14e50e3a6a6a558a552556a0e3a9932e11e75e41e74e545451efa5e4f0e42e14e53a880e7d452e48a553e48a552e70e47e3a1e70e46672e3addfe441efa6e7c551150e42e3a8a773e46a778e8115000e7be42e70e40dfe0dfe80e48a81e41a3e81efa5e3f2e40e03e811312ee44e8a3e409ee25efa0bee1de415ee22e8a6a0e2d02ee40fee210e2d7e2883a83a8a8aae4d4e4aa18ee405ee2dbbbb901ee21ebbd0e2d0e26a8e2d5e4d16ee4000e4a8e25a5a6e31e4ad3a3a6e19e01e4ad01e4a3ae14a4aae0d4a004a4a0e0d4a02e4a9e27a7a06a884e0111e3a0e4118e27a7a1e3a1e43e24e53e4d3a3a5e28a55d550e233e13e53e355ce25a5a1e30e6a1e2d37e4,0xd31e4a634f82e0621f3d3006a33e1b0a3e1d0a3e1d0e4a3e0a4a4a4e0a110a0a0e143bfd0a0a3e4ad0a0a0e11e4a3e14e0ad000a33e1d33e1d0e4a5e90e1d333e4a6a330e11e4a3e1ae30e94e3ae02fe0e7b3e02fe0a4a4a3be0627f13ee08e41e4a62cf0e0621f0e06aae03e1d03e1d0e4a4e92e01e78e0d773e0d770e01e4a3e14e92e03e7cd44d0600d0d04e9d1e01a2e71e38e0d333e06a330e07b7b4e70a116e303e5cd44d00dfe00d0d07d333e01a8e711de300ee002ee18aae18a0e10e78845e143af1e12e8a28825ff1e413e8a1e11e8a1e18e8a1efa0e13e81132e7112e32e25b3f11548f55e318e8a6a7e8a5f2f444e0bd2e8a12e8ad77d8e8a6a1e8a0e5111e80e188153e860cf550e12e81a1a85f1f88e18a0e50e80770dd80e0880885faf88d88088110e34e18a553e15e38e3a0e10e560bf550e12e36a6a33033d3305e30e03e81135e0617f17ee05f8f01ee44e8a01ee43efa0e51e41e75e44e760af552e11a05f7f2e08e18a550e3880e7d055e05f0f55d550e04733d2e70e07e3a3e7615f609f00600f63e31efa5eef6e08a771e455112e34e06a33d330e042e88a88111e8117e3be44e7614f608f005fff0dfe001a1a1e05eff3009e303ee7ad0d06e2343f025ef1e00e7ad3e7adddd0dd0111e7a0bee1d2e1d6e1d2e100d0d06e22e17a7a0342f025df1e03e17b7bd6e12e8a6ad5faf5dd6a5005f0f5d,0x33eeb0e0dfe01e81e1ad0e0ad002e83eea5e8eb886e09fe2e0dfe1a1a1e82e1ad86e1a1e09fe088d0dfe442f1a881a1a0a0a92fe9e29e1a0dee05e1a03ee2dd1e0116e1abe06e83830e003fe5e31a0e31e1a6e730dfe0dfe83e02def1e36e8d0dfe00dd7e83839b09b9b1e3293f2e38e01a1e30d400dd0d44d0dee1a3e02e45b8f589f054ff441f8e1a0ddf0e00e1a4a0e1ad8a1e1a111e1ad0e1a1de1a6a2e1a9b1a1a0e10e0a110e4a43ff6e14e0ad000e0a4e16e0a11081e4a00a1e4a1199e14e9110e4a43ef0d00e94e11e90e6a1e4a094a4a3e92e11e76e06e14e93e04e12e9aa0e063ef4e00e4a0e01e4a2e71e0a6e05e70a112e90e04e70662e96e04a71e06aae711d2e9be04e700dfe0dfe70e04a81e01a2e91a1a0e063df2e00cee10e4aae101e4a28ee00fee21e4ad2e04e84a4a94a4a2aee003ee20a4a4a901ee21e4ad0e0d0e06aae2d5e0d14ee02e0b0e7b0e1228a0b2e7b8a228a637f11632f0e02e462ff11062bf0625f07b7b0e0b3e25b5f1154af43df0347f0263f1e003ee162af0624f06e2346f0262f1e0de17a2e12e7a0e7bbe7ad4a4ad5e7ad4a4a0629f0623f05e20e10e7a0345f0261f1e02e7a03ee13e7b7e10e4a6e1636f2e1631f1634f2e4a6a55e162ef2e10062cf2e4a00628f0622f06e22e17a6e10344f0260f1e0de1b4e84a4a35e1b94a4a33033006e25b4f4a4a549f43cf03303e3de1b,0xc5e9fc44bf07764af0a4e72efc4a81efc1a7e9fc00773e5cd0e74efcd773eea1a3e75eeace90077d5c70dfe44af077649f0a744efc5eea440e70efa0dfe449f288648ffa1e72eea1a1a1e0dfed80dfe0dfe2e82e7d000e81eea3e83e5c5eea8a883eea1a5e83e70e877eaea448f0eaea8288647ffa73e80dfe88d1e01e1a4e84a4a1a2e0659f4e90088d5bef555f0881a1a7ae5c7e8eaea1a9efa16fe2efa1e5c8a0efa0e45bdfeaea554f54881a0efac6fe442e5c3e8ad50eea0e8a1efa8a8ad8a0e40e8a7e5c1a0e8eaea0e1a16fe3e1a335bcf553f4881a1a4e7d0dfe0dfe83e4656f77d00800ee5c3e8ad1a0eea24ee1a1e5c2e45bbfeaea552f544d307e1a0e8f440e81efc1e57e80dfe0dfe1a9eebec2eeb877884b4b5558df0dfe0dfe447f51a881a0eebc5feebebfcfc4a84a8fcfc8a81eea8a80e1a09fed8ebd7dd080d43fe5e80e1a882e1aec3e1a58cf446f1a881a1a6e7330e0dfe09fe88654f77d002e83eea5e8eb0e83e1aeb1e8652f5e9088d0dfe445f1a881a1a7ea5ea1efc2e500e1a4a0e1a8a50eea0e1aeb22ee1a33642f3fc3eaea5558bf0dfe0dfe444f51a1ad307e1a0e6f335e80dfe88d3e04e5c0e1a5c5c4e8111a7e8d88e1a0e27fe0088d335baf551f0881a1a0a0a78e5c1a0e8115be4b335b9f550f2881a1a4e7d0dfe0dfe801eefad0e7d007e811881e1a8e0a58af443f1a881a1a93fe5e83,0x6bbaba1e068cf0752e9592faaaa6e7004e96efe6dfe77d0710e7d4e7002e9390f77baba0e00bee101eeeb9e1458f11a34bf88266f1a1eeb0aee15eebd90809348f810ee16e07e19e003ee27a7a06e11a0e0dbe007ee101eeaace1aaaa034af0265f3eaa01ee16eaa1ad348f2add1a2a5eaa0e17c7c2e72e0abc457f70a5e71ebc2e0a000e72e7c6e9bc0070ebc4a71ebc1a0e73e7cd0e73ebc2e6d71e3afe2e71e0a0077d7c76456f70ad773ebc1a2e76e62e0a0074e60efa0e6455f7fa0e77e60e7675f221e76e61efad0e7d0071a1a1ebcd71ebc0e74e7c9e667df84efa1e766454f06677fa0e76e68a771771771a0e60e7674f227be7cbe16fe1e7c617f0efa0e45c2f6655af453f1e3a8efa67df80e16fe6efaddfe42e16fe1efa8e16fe0e40e16fe5efa0e72ebc1e69eecbc77bc76675d6f591f66452f451f0eec2e9d0e7d70e1a2eecd99dd7ddcfe77eec0ebc6eec672f3eec110eecbe7cbe6a2e7c3e8ad0e8a10e8a0beefa7e7c8a0efa0e45c1f66559f51e6a44d3a00e8a1e460a0a1ebc2e5be6abcbc4a54a0abcbc8a515158a56e6a0beeebbc0a0abc56655590f66450f51e6a05d60644ef51eeb00a0a000a0a0d44d9e6ade9b3e02e45c0f58ff0558f44ff3e6a1e9b1e04a0a4a3008a31e48a0ad310a1344ef0a3e6a5e9b2e1a9e29e6a7e2d2e03e6a01ee2111e0dd003e6a1e1a111f05ee02e6a9e05c5c7e71ef,0xb88712eba44715ee167df2efa1e18a6e1463f148890efa79fe442e12e8a1efa1a0e8ad0e8a0e1d8a0e40e8a0e12e97112a2a2e78a772e12e90e5b444e7442e910e5b0070e15e5bec4e95e5b1e1a10e1aaa0eba462f351f1a1a99d02e93e5b6b1f991a1a1e909fe0eba33952e9595f2a2a1e74e5d99662f2e9695f768df6e71a1a0e9d77d0070e1a2e89981e5b084a84a8088a818188a81e1a0e09fe2e9d0e8d8d8babad1a662feb89e09fe1d3e09fe1eec4e09fe899884b4b85d8f594fbaba461f45af0934df808d99350f88269f1a0e09fe94fe09fe09fe1e94e5b4e51eba193e09fe67cf91eba460f0baba934ff9ba2e91e5b3e1a662f996a8f1a1eba9ba91a2e9593f2a2a6e73e1ad1e9694f336e7ebeb0e1ad77d007eb77acac40eb9feba01e5b0dd0d44ddbabadbe6b67bf1e6b2e0619f0e45ebf45d7f06bbaba45ff395f45ef394f034ef0268f2e6b0edf1e04aba4ad00d8ad5b4411d48aba3e6b2e01ad34dfbadd1aba2e6b1157bf0e6baa6efe6dfe1eba67af2e5b45df545cf6b6b0ecf70ebf0770d5b5b110e5b1e6b1e01abad1a0e6b11babaaaaababadba01e5b00ebadbadbaba693f0baba6efe6dfe71e01e75e03e54e9d07007e7aa55d0e9d0e95cef1e0aa7703ee2dbaba3de001ee2111e0aaaa1e0d0e01a07ee4459fce01eba679f2e01e46b6b0ebaaa0ebad01aaa00114e445bf50e00eaf5e04e5bdba3baba,0xa0a3e4a00a0a6e14e0ad000a36e14e1a0e10992e4a1e1a0e11e4a3e1ae93996d3f1468f0d01aae20e7b3e2d4a4a313ee005eeccdd1e0111e01a0e0dbe003eeccd4a4ad13ee005eeccd00e4a0e01a0e0dbe00e13e8111a5efa16fe2efa1e0b45c3f1155bf54881a0efa0faf442e0b3efa3e8afafa1e8a1efa06e8a1e45e8a0e40e8a5efa0e8112e4b2e8115eb5afe0e14e54e4b84b86e10e81eebd0e4bd0088a884884888a882e94e18a553e11e1a5e9551155d01a1a1e94e54e1a8a1a1e2ffe1a1a1e2ffe33501e1a2e91467f1a76e14e96a5f000e7d775e14e1ad007d71e1ad71e1a79e1d4a4a3e9d76e27fe2e9077d14a4a466f27fe7d773e4ad776e14e96a4f0071e1770efa0e7667115fa1e74e56a6a776aef81e76a3f221e74e53efad0e7d007d778a77d778a0e70e13e74e16e9155d01a1a6e73e1a6adf991e1ad77d771a1e76a2f227113e2a6612a2a59fe0e14e56a6a556acf81e2a6a1f5690f50e14e5111eeb6b0f0e2ad0050e1a6eeb0e99e11e1a3e9aa1a1a6a7f0e1a155d01a1a95e13e1a6abf990e1aebeb1aebeb551a1e96a0f33512e912a2a70e14a4a4e54e9696f004e7002e90e1d0070e073e1d7e5b1e94eba2e9077d14a4a465fba70e01e4a5e12e90eba0070eee12e8a6e11a0e8ad0e8abefa67ef2efa03ee1464f148826af44d8a00e8a0efa0f0f442e13e51a1a7d1eba1e73eba55d0baba75e18a2e5,0xe8d4e8302f553d3f3e0a660881cee18e1a9e15e1ace1474f13e1ae1fe303e1ad7fe339e16e6ade12e3ce1325f11e6a0e1a1c4f35cfe3306ee17a7a325f13e6a1e1ae1fe3d32e1a07ee1de007ee17a7a004e6a6e07e13e02e6a7e013ee1472f1ec353f2b3fec9e109fed6aafecdddd1fee1ec0e09fe652f0e09fe9e1471f11a0a0a1a09fe09feadfe7167f0e09fe03ee13e09feeb71e09fe0e1d0a0700a1c0f707ee1de0be14e0352f07ee27a7a06e11a0e0effebe007ee15aae15ad651f5a02ee1b1fe15a2f4f2f3f2b2f2b1f5ad1c1f166fd3e17b7bd01ee17a7ab1fe15a5a35fedecfe3c7f5a5a0d1c0fddd0d02ee16e6a6e18a5e12e1a1e18a6e146ff12e3a771a2e12e8ace10e1a0e8ad0e8ad0e8a00e8a07ee10e6adeeb9e1b6fe11e6a1eebde11a1a1e15eeb81fe6080635fe80e72efc1eea00e1a4a0e1a8a1a0eea0e1aeb1a0eea0eee1a6a7fae1a3377fc3eaea73596feaea46ef2a1a1a7efe307e1a164f339a9a3a2e14fe1e6cbe6a14fe36d9f36cef3a3a36bcfdada3e3643f314fe1e3a5d9f35ffedada46df3a2f46cf3a1f2e6a2e314fe14fe4ad4a314fe14fe8a31e6c8a3ab0fe3115ffe0eda35fedd3e6a1e1a7efe3d32e1a0dee2111e0eefeedfe0002ee6a15ee046af005e6a2e00cee10e4aae101e4a2aee0decc4e84a4a1a15ee003eeccd00e4a0e04a01ee01a6e12e0a4a4a6e0a6d8f0a0a6d4f1469f00,0xcee18a8a07d8a8a2e4b9e147ef18a8ad8a08a8a668864b774b2e17e67e4b66554b4b85e18a1e515e4b686814ee12e0a1e18a6e147df168860a770a2e12e8a118a1e100e8ad0e8ad0e8a00e8a0e11e81151e18a882e14e0a6864e8d5513e0a68680e152e859bf2a2a16ef0e83e50e80eeb661f0e0a6fcf86f6f6e80e1a6acf1e0ad8d80e1a0e72ebc1e60e96e6bcbc4a74a7bcbc8a717178a71a1a7eebbcbc3eeb6d0f2eeb6b0f5eeb654f1a1a661febebbc77bc76672a59af6647cf2a1a0a0a1a00ae2fe707d0a0aaefe1eeb64e0ace62e0a62a2a660a1c7f2e0a5e61e1a661f0a0aebeb660a60a2b2b62edb1e6db6d3e63b663b3bdb0afe6dafdb6cff660afe6bdf660afe60afe653f6db644f633fdb61df61cf665edf5ecf5dbf5daf252f6647bf3d7f47af3d6f6b2fe2e3f2b7f2b6f60afe1c6f16df0afedbdb4a64addbdbd8ad61611d68a66a611252f0edb2e3bdbdb163b3baaaad0afee2fe6dddd0afe0afe35fe2edf2ecf5e6479f5478f0e80a0a1d66111e610e61a3e6ebeb66dd60a0a66d6db1e63b2e6d60afe6fbf6faf662edf2ecf806650e8599f50e83e54e0add8007e82b8f555d3f88eb0e0ad0e0a6635fe88ce26e6de001ee2111e06a6a1e010e01a07ee4475f0e0354f8e02e60a0a12e610e66a4e6d61a1e6477f5476f1e80d606e6d6081fe0e60086f5f6f4f850e8598f55e85a5a4e0a2edf2ecf88dd810,0xce26e601ee001ee2111e0dd1e010e01a07ee4563f488f0e0355f8e01e20e8a2e20e8a111e210e6d3e61e48a3e2562f53a3a4e23e63e4ab0e63e8abe1ae6a9e12e1a9e1485f10e6a1a1a1caf173f1ade16e6a1e1a6bff5d61a1ad60506482f50bee5c6bff1a0eea02ee1aae5c01ee1a1e5c2e45c5feaea55ff484f441c9f307e1ad8fe449e1b9e6a5e1b6c0f6c6c2e36e1b225c4f6c6c55ef483f2e6a2e3de1bd31e6c482f4b1e6a3e41c9f3d32e1a0dee2111e0dd0004ee6a18ee45e6a2e089e1716f4a4a1e82e18e0ad88d14a4a480f6a8ce11e4a3e14e0a70af008112e62e0a81153e870ef550e15e0a6862e88a883e14e0a6228ae10e8150e14a4a4e54e0a6fdf86f7f4e8d5513e0ad8d80e183e1d00ee63e0a8866884a4a47ff0e11e4a5e14e0a686802ee12e8aae18a]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 := dS 242 [0x4153b3688d041523715d0415237bbd04152373a041523704184d52370483d152376c041523709cd415237041500d360415ad52370476d1523756d04152370772f415237041c1d5237a1d041523743d0415237aa04152370485d15237f90485d15230804b1d15237f904b1d1523081a0415237f91a04152308]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1725) (nx := stop_x_7) (dH stop_P 1826 913 [0x4a570f498f2e6a2e3de1bd31e4a497f81e6a3e01d2f3d32e1a9e2be6ade001ee2111e0dd004e6a08ee02e6a5e00eee10e4a6e1716f04ee16c9f2e16c5f2e4a0584fe2a65af2a9e1494f102e4a48df584fe357f2bef84fe2a1d1f177f2ade7c2e4b4a4a1a9e7c6c8f5e27fe659f1a1a5e7c05c9f4a4a56df493f00a0a1a1a1d0f1e27fede7cd0a1e4a6c5f7003e7c0e4ad0a1e01cef703ee2718f4a4a3de000ee256cf492f0e0356f3e003ee2dd1e0111e01a0e01be005eeab717f4a4a48fe5eab6c7f4a4a048fe0658f0ab2e7b5eab5e0f05c8f4a4a56bf491f56af490f0310f30ff2bbf0ab01cff0175f00abab3e7b8eabdd1e4a48dfd003eab001cefddd000e4a07ee170ef02ee11e8a04ee162a657f66c2f52ffe2ffed2a2ffe2ffe1e1620f6e148cf11e3a05d3a03a487f3a3a1cdf3a2a114e61e17e65566476e3a0e10e51e10e8a0e10e65651e3a00ee7c6e6de7c6c2f71617d601eefa6c4f5efa656f1a1a0e8a1e7c61ff0efa0e45c7f66567f48bf1e3a44e3fe744d0a0a1ccf1efa0e74e0a0e1a118e68a2e72e0a6e3a2e0a3e63e42e8a2e3a00eeab6e65eab6c3f66464655f42eab61ef3eab5def25c6f66566f48af565f489f2305f3a2b9f3a3a1e45eab6a6a217f5eabd61e2b487f6223eabaaaad4e3fe6dddd440e8a1eab0e8a68a3e3a564f50e3a1eab0e8a118e6fafa66d71e3a1eab6e68a68a8a0e3a0e8a0e2,0x13ee1685fd66ffd9e14a0f1381f35ff2d8f273fd1daf183fd18ee12e0a10e7b7e149ff198890a990a0aee10966ef8d908d9080935cf817ee1684f2e3afe9e149ef100a0a90e3afe181f0007ee11a966ef7d91a70e1d0a1e07ffe707ee1de09e17e0272f0e003ee27a7a06e11a0e0dbe017ee1683f066df012e7bae17a7a380f035ef0271f270f01d9f0180f00113e7bae16e7a1ad35cfddd1ad007ffeddd0037ee1d60866cf802e0a9e149df106359f808d668860aaffe17ff0a1fee11a7d966cf71a901ee1681f2eface149cf1435bf49441d5f744dba0efa17df4415ee1680f466bf402ee17a7a37ef235af226ef26df21d6f4dafe4401ee16e7a1ad359fddd1ad441d5fddd440cee1de007ee17a7a1e0d0e01a6e0be17e026cf7e00e0b3e1d18abe6a1e0b8a1ad1a6cdf112e1a1e0b8add8a5e2f5ccf11572f49bf0e6a1a1a1d4f17bf1a0dee1de6a04ee16cbf2e4a3e1a9e149af102e4a497f80e6a1a1ae4fe17af1a9e5cbe1ade5c6cbf80e4a4e1a5e5c02ee1a5e5c05cbf4a4a571f499f3e1a1d2f303e1a178f009e1b9e6a5e1b6ccf4a4a2e31e1b4e25caf4a]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 474 = stop_d_8.length := by decide +kernel
def stop_d_9 := dS 304 [0xbb04152370415231b76b0415237041ca523790d04152370415230b7f90415237040c15237c8041523781d041523704152b2370489152370415234c77a04152378804152370415fc2376804152370415852378b041523704152310d74a04152377c04152378a04152377041236704152370415d0d237604123660415237ea0415237280415237041b95237a80415237e80415237044815237]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 474) (nx := stop_x_8) (dH stop_P 160 2150 [0xcfed60fe7bdd7bdd60fe60fedd1e53feddddd6ad123fddd6adaaaa77fedddaaaa0e22fe2e2dd2d22d9e6a0e02e4d0d2e1a6e2dd2dd6a12ef2e6a1e03cfe0e6a7b0e6ad0e6afa0e6add1e6ad22fe4e6afb0e6ad0e6a9bfe6a6a1b1b44fe4efe4efedd4efed44fe44fed4efe6ad6ad44fe44fe6ad6ad6a4efe9bd9bd44fe44fe9bd9bd9b6a9b9bd9b9b4efedd4efed44fe44feddddddd6ad6a96fe95fe6a6a9b69fe63fe9b4efe4efe7bd7bd4efe4efedd1e44fedddd22fed22fedddd96fe95fe9b9b68feddd9b9b0e6a2e2dd2d22d3cfe27b27b23cfe2d2fa2fa2d2d2d22fedd22fe2dddd26ad6ad226ad6ad6a96fe93fe95fe0e02e4d0d0ddd0fb267fe2fbdfb06a0d6a6e2dd2dd2e6add6a0ecf6a1e0abab33feb7feb7feddb7fed33fe33fed9e6ab7fe1ad1ad33fe33fe1ad1ad1a1a17fe1e6ab7feddb7fed33fe33feddddddd2e6ad6a1a0d2f40fe1a3cfe3cfe1e6ad7b1e6add1e6a4cfe4cfe1e6ad0e6a22fe3e6afbfb1e6add1e6ad6a6a02fe02fefa00dd0dfafad0dd0dfafaddddd9efbd1efb2e02e4dd54fedd54fed54fed0efb36fe0efb3cfe54fe7b07b54fe3cfe0d54fe1efad4d54fe22fed22fe54fedd6a54feddd54fe6adfb36fe1efb2e2dd2d22d2dd2d22ddddd3cfe27b27b23cfe2d21efad2d2d22fedd22fe2dddd6a2ddddd2d6add1efbd2efbd5efbdfbfb36fefbfb6e2dd008fdd008fd008fd2efbd1efb,0x5e0bd110d0d0111e7b0e0b3e21b7f116efe16ef2137f20f5f1e09e0bd2e0bd2e0bd11d1e0bd2e0bd110d0d06e0be4fe221b6f116dfe16df2136f2c9fe1e06e0be4fe2dddd11d1d1e2fe26ad9afe2dd6a2fafac0fe2d02efa05ee0bd11d5e0bd114d4d41e2e4fe2e0b22aafe11a3fe16cf2cffe2c8fe1e46e0bd2d21e145fe8a6a2129f8ad26a8afafac2fe4d22efaae1dd1d11dd11d0e02e4d110d0d05e2151fe0e1a1fe15df29dfe2c7fe1e0117b27b211d21e1d21adfdefea1fe15df6ad117f2dd6a2fb04afe2d0fb25e1dd1d11d16bd1d116bd6bd6b1dd1d11d14ef133f104f0f1f6b0d7f65fe6b1e1d11d11d1d1d6b1dd1dd7fe5cfe0bee1d2e1d6e1d2e16b6bd6bd6b6e1d0e1d7fe15cfe1d4fe132fcafe0f0f6b0d6f64fe6b5e1d2e14cfe5e16a0e1d0e1fbfb1e1dd1e1d0dee1185f8e1d2e22fe6aae1d2e22fefb2e22fed0d06e1d6fe3e22fe169f22fe2cefe279fe1e07a7a31fe41fe41fedd41fed31fe31fed41feaadaad31fe31feaadaadaa41fedd41fed31fe31fed14cf9cfe102f94feaa0d5f49feaad41feddd41fed31fe31fedddddaaddaadd7fe5cfe0e10e41fed60fed22fe41fe60fed22fe0e31fe22fed11dd60fed53fe53fedddd22fed22fedd60feaadaad53fe53feaaddaaaad22feaaaadaadaa60fedd60fed53fe53feda1fe15dfd22fed22fe22fed22fed3fe12ff97fe0edfaac3fe42feaa3cfe3,0xfb6ad0e6a11fcf1eff11e7f11affe1caf1abf11178f177f3e6ad6ad6a6a1a1a58fefffe1afb7e0b2e12e7bd7b5e1d2e7b6a7b0b0e7b3e0bd11d1e101eefbd2e7bd05e0b01bcf11a5fed9fe013df00faf1efb01ee0bd2e0bd11dcefa217f2efb1e0b1e6f0e0b0e46ffe11198f175f413cf45afe0efb66fefbfb4e0b3efa1e1e8fe0efa81fe0efa6a3efac0fe0efac2fefaae1dd1d11dd11d7efb110efb216f2efb11fbf1edf11e5f111d6f1c9f1aaf1150fe173f150f13bf10bf6afe0efbfcfefbfb117bd7bd11dd1e1dd0efb6ad209fddd6ad0e1dd4afeddd77fed16ee1d2e16abe1fb117efb5e1d2e1d2e1172f114ffd0fe98fe59fe1efb7c7cfa83fe83fedd83fedfafad9e6a1efbd2efbd4efb2e6a83fe1faf1ecf83fe1e4ffafa1d5faefe5dfe1a9f19ffa4fed8fe0e6a1a1a0d8f1efb10e6a7b0e6ad6a0efa0e6ad0e6a10e6a1efb6a6ad0e6ad0e6a5c5cfa47fe47fedd47fedfafad47fe47fe7b1a7bd47fe47fedd1efad1add11a1dd1a47fe6ad6adfafa6ad6ad6acefb1e6a3efb47fe1f9f1ebf47fe1e3ffafa1d4f1c7f1b9f7dfea7fe196f170fd1a68fed67fedd1a1a139f105f6a0efbbbfefbfb05ee0bd11d5e0bd110d0d00b0b1e7b3e21b8f117bfe16ff2138f20f6f1e07b7b6e0bd20e10e7b6a0e7bd0e7bfb0e7bd0e7b0e17b7e0bd7b3e0bd7b12e7bd7bd7b0b0e7b3e1d2e7b6a7b0b0e7b3e0bd11dd2e7bfb,0xfe75fefabe16a0e1d0e1fb0e1d0e1d0e1d1dee1255f2e16aae1e8fe2e1fafa218ffa20effa1e11eaf6e1181f1e2fe2e145fe1151f9ffecbfe0fbffa0e1f8efefaae1be6a5e0b235f112e1a5e0b1cff1c0f1119df180f0e6a1a1a0e0f0c3f1a0e7bd0b6a6e0bd6a0e13e6afb0e6ad0e6ad0e6ad1e6ace0b112e7bd7b7e11e7b5e0b25bf116ad2e7b27fe27fe0b0e7b3e0b234f1127fe6a27fe205f6ad2e7bd7b0b0e7b3e0b1cef7efe11a6fe17ff6a141f10ff6a27fe0dff0c2f27fe06ee0b6a6aebfe116a1e0b238f2e0b233f11fa6afa204f6a1e0b1e9f2e0b1cdfacfe11dcfe17ef6ad1fe10ef6afa0def8dfefa5e0b0e6add1e1255f8a2efa81fe8addfafadd9afe8add129f8a9e12e6a1e0b3e6a6e0b6a6ad6a0e10e6a8e0b232f11fa3e6afafad0e6a5e0b1ccfabfe113dfe17df3e6ad6ad6a6a1a1a0ddf8cfefaae16ad1d116a16a0e16a6a1eb23cf1237f11eb231f11eb6aeb203f6a11fdf1f0f11e8f117ffee3fe1acf11dafe17bf6a13ff10df6aeb0dcf74feeb117bd7bd11dd1e1dd0e6a0e1ebeb209fdddebebdd117fddd123fd04ee16ade12e1a9e117af10e6a1a1a0dbf8bfe1a00ee12e6afb0e1d0e1d0e1d1aee1b1fe3e16a6e1d1d2e1fb1fb2e16a09fe202f6a5e1d2e1d2e1179f16a9efe10cf6a09fe0daf8afe09fe9e17e6a0e16a110e6a7b0e6ad6a0e10e6ad6a6a1e11aeafe1e9fe111a230f111a3e6a,0x16ee121bfb8fe211fb8fe9e1184f1154fa0fe11df6bfeb8fe92fe76feb8fece17b7b117b7b117b7b117b7b117b7b110e7b17e0bd06ee1d2e16aae1d2e1fbae121af3afe210f3afed2e1d110e7b7e1183f1153fd2fe11cf0fdf3afec4fe8ffe3afe16ee1219ffa20fffa9e1182f1152f143f11bf0fcffa78]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 34 = stop_d_9.length := by decide +kernel
def stop_d_10 := dS 7 [0x415236]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 34) (nx := stop_x_9) (dH stop_P 160 59 [0x2e0bdd3cfed4cfe4cfed3cfedd3cfed4cfe4cfeddddd3cfefbdfbd4cfe4cfefbdfbdfbdfbdfb3cfedd3cfed4cfe4cfedddddddddddfbddfb]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 6340858175249465568
def wit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [11, 5]⟩, ⟨.or, [12, 7]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [14, 10]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 33) (p1 := 41) (p2 := 57) (p3 := 59) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127255__k13

theorem PEqualNP.Outside.V_meta_127255__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6340858175249465568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6340858175249465568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127255__k13.upper, PEqualNP.Outside.V_meta_127255__k13.lower⟩
