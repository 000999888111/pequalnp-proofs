import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127633__k13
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
def w4 : Nat := 18446744069414584320
def w5 : Nat := 18374966855136706560
def w6 : Nat := 18374966859414961920
def w7 : Nat := 17294086451893370880
def w8 : Nat := 18446727516610621680
def w9 : Nat := 18446463633819955440
def w10 : Nat := 67555029245030640
def w11 : Nat := 17294086455919964160
def w12 : Nat := 1080880403243335680
def w13 : Nat := 17361641477096079360
def w14 : Nat := 1152657617521213440
def w15 : Nat := 18442521884381737200
def w16 : Nat := 4919131752989213764
def w17 : Nat := 17216961135462248174
def w18 : Nat := 264913582878960
def w19 : Nat := 18446479095702159360
def w20 : Nat := 18446742978492825600
def w21 : Nat := 3435973836
def w22 : Nat := 17365863666171248640
def w23 : Nat := 280375465082880
def w24 : Nat := 12297641735351828480
def w25 : Nat := 280375465148160
def w26 : Nat := 1148435432488366320
def w27 : Nat := 14757395255531667456
def w28 : Nat := 18446744072277895850
def w29 : Nat := 6148914689804861440
def w30 : Nat := 1085102592318504960
def w31 : Nat := 17216961134316923562
def w32 : Nat := 18446687779573189836
def w33 : Nat := 1080880403494997760
def w34 : Nat := 281470681743360
def w35 : Nat := 1080880407521591040
def w36 : Nat := 6148909172203540560
def w37 : Nat := 18446727512315658240
def w38 : Nat := 12682048588313438890
def w39 : Nat := 71777214277877760
def w40 : Nat := 71777154148331760
def w41 : Nat := 18446744009285038320
def w42 : Nat := 17294086456171626240
def w43 : Nat := 3689345503322124336
def w44 : Nat := 18432388630850633676
def w45 : Nat := 12658122850220812970
def w46 : Nat := 3472328296227680304
def w47 : Nat := 12659530246579202730
def w48 : Nat := 18446726485818408960
def w49 : Nat := 14973571339616308428
def w50 : Nat := 3674993371882992384
def w51 : Nat := 18374966855388368640
def w52 : Nat := 18446480126494372080
def w53 : Nat := 18446650250148948650
def w54 : Nat := 263882790666240
def w55 : Nat := 14757382013288497344
def w56 : Nat := 18446726485818470400
def w57 : Nat := 17361377598347735280
def w58 : Nat := 1085102528146636800
def w59 : Nat := 18374686483949813760
def w60 : Nat := 12249790989299875840
def w61 : Nat := 17361657973812818160
def w62 : Nat := 18374950362462289920
def w63 : Nat := 281406257295600
def w64 : Nat := 48038393173158570
def w65 : Nat := 1030792212720
def w66 : Nat := 264913582817280
def w67 : Nat := 18374967885928919280
def w68 : Nat := 18432388629994982604
def w69 : Nat := 4294963440
def w70 : Nat := 263882790727680
def w71 : Nat := 14974415777431342284
def w72 : Nat := 18374950366740541440
def w73 : Nat := 18446727516610560000
def w74 : Nat := 3674993371027341312
def w75 : Nat := 13835269164950670540
def w76 : Nat := 18446687775278235648
def w77 : Nat := 18446725307565779626
def w78 : Nat := 6144129543331660868
def w79 : Nat := 17361640450346188800
def w80 : Nat := 15982430432990658508
def w81 : Nat := 71776119077928960
def w82 : Nat := 6125175870115086080
def w83 : Nat := 12249978636421081770
def w84 : Nat := 17365598692458823680
def w85 : Nat := 18378908604574924800
def w86 : Nat := 18446479095702163200
def w87 : Nat := 18446674740052488432
def w88 : Nat := 1080880406679309516
def w89 : Nat := 14974415773995368448
def w90 : Nat := 47850746051952640
def w91 : Nat := 17294086455329344716
def w92 : Nat := 18229723555195321596
def w93 : Nat := 18374702976624234240
def w94 : Nat := 18422817605466914560
def w95 : Nat := 18446480186623918080
def w96 : Nat := 16492674420480
def w97 : Nat := 16496952672000
def w98 : Nat := 13889313184910721216
def w99 : Nat := 13902824190759727344
def w100 : Nat := 18446462603027804400
def w101 : Nat := 4042322160
def w102 : Nat := 3689292520605548544
def w103 : Nat := 12249977906276641280
def w104 : Nat := 14987926782471883980
def w105 : Nat := 16492674416640
def w106 : Nat := 280375465086720
def w107 : Nat := 18374702972346040320
def w108 : Nat := 4278255360
def w109 : Nat := 6076574518398440532
def w110 : Nat := 13892690936372972748
def w111 : Nat := 14916149564758032384
def w112 : Nat := 18374966859163299840
def w113 : Nat := 18374966859414896640
def w114 : Nat := 18446650592314698410
def w115 : Nat := 18446690201934692352
def w116 : Nat := 14766965408178031820
def w117 : Nat := 18446479160126668800
def w118 : Nat := 9838301035402668714
def w119 : Nat := 14699973487531969536
def w120 : Nat := 17216923606038006988
def w121 : Nat := 18374966855136710400
def w122 : Nat := 18446479155831767040
def w123 : Nat := 18446727576740167680
def w124 : Nat := 264978007326720
def w125 : Nat := 2459528347070365696
def w126 : Nat := 6124988953138320640
def w127 : Nat := 14916149568230969088
def w128 : Nat := 17289301307138157226
def w129 : Nat := 18446463629524992000
def w130 : Nat := 47851476196393130
def w131 : Nat := 1152641064717250800
def w132 : Nat := 2459565876494606882
def w133 : Nat := 14973571336180334592
def w134 : Nat := 18229723550950883328
def w135 : Nat := 18446479095702224640
def w136 : Nat := 16557098926080
def w137 : Nat := 1084258154755919628
def w138 : Nat := 1152657557391667440
def w139 : Nat := 1224997791487771716
def w140 : Nat := 3674993374463315148
def w141 : Nat := 4611756388316890180
def w142 : Nat := 4919127337762832448
def w143 : Nat := 5788621222057082880
def w144 : Nat := 9838263505978427528
def w145 : Nat := 9847833801217706154
def w146 : Nat := 11574427654092267680
def w147 : Nat := 12288259087233755784
def w148 : Nat := 12297818344407081120
def w149 : Nat := 17293804976630329070
def w150 : Nat := 17361641477111808240
def w151 : Nat := 18216212549346315468
def w152 : Nat := 18379189044211875840
def w153 : Nat := 18446742978492829440
def w154 : Nat := 18446742978492890880
def w155 : Nat := 4026593280
def w156 : Nat := 1229781834440708112
def w157 : Nat := 3458817290378674176
def w158 : Nat := 9847871184613059242
def w159 : Nat := 14771750482783227084
def w160 : Nat := 14916149568180636672
def w161 : Nat := 17289019829011803886
def w162 : Nat := 17361376567555522560
def w163 : Nat := 18158790778715962368
def w164 : Nat := 18374966858559310848
def w165 : Nat := 18388477860985712688
def w166 : Nat := 18446656111347673770
def w167 : Nat := 18446727513174650928
def w168 : Nat := 16492674481920
def w169 : Nat := 187647121205930
def w170 : Nat := 723401728380766730
def w171 : Nat := 868082074056920076
def w172 : Nat := 1085102596360827120
def w173 : Nat := 1152657620384524970
def w174 : Nat := 4630896978790990916
def w175 : Nat := 6072070849782105156
def w176 : Nat := 6124988952857560132
def w177 : Nat := 6173026616167038720
def w178 : Nat := 11577242446977477290
def w179 : Nat := 12321755120565660330
def w180 : Nat := 13522676909374845696
def w181 : Nat := 17294086455919902720
def w182 : Nat := 17348130475289395392
def w183 : Nat := 17361641477904543792
def w184 : Nat := 18374966858572680396
def w185 : Nat := 18398611856975790080
def w186 : Nat := 18442521880339415040
def w187 : Nat := 18446674533894045888
def w188 : Nat := 18446726481523507200
def w189 : Nat := 18446727581035069440
def w190 : Nat := 18446744073441177600
def w191 : Nat := 18446744073456906480
def w192 : Nat := 18446744073709486080
def w193 : Nat := 224355347647692
def w194 : Nat := 263887068921600
def w195 : Nat := 71793706952294400
def w196 : Nat := 1084258154705587212
def w197 : Nat := 1152657621563535600
def w198 : Nat := 3458817291183992832
def w199 : Nat := 3688504376876347440
def w200 : Nat := 5787213827046133840
def w201 : Nat := 6196671613727866880
def w202 : Nat := 9847683537491853312
def w203 : Nat := 13889313185112837324
def w204 : Nat := 14770906264816647420
def w205 : Nat := 14973571339666640844
def w206 : Nat := 14987926779035910144
def w207 : Nat := 17289019827866479274
def w208 : Nat := 17289301308283481838
def w209 : Nat := 17364456273855836410
def w210 : Nat := 17577817561787068656
def w211 : Nat := 18085043209519168250
def w212 : Nat := 18216212545910341632
def w213 : Nat := 18374702976624295680
def w214 : Nat := 18374950366740480000
def w215 : Nat := 18374966855992357632
def w216 : Nat := 18374966857988876800
def w217 : Nat := 18446727512332370160
def w218 : Nat := 18446727579603476650
def w219 : Nat := 263882790731520
def w220 : Nat := 67555025218437360
def w221 : Nat := 70932780707282172
def w222 : Nat := 72041097068544000
def w223 : Nat := 3689292726763991088
def w224 : Nat := 3689348813882916864
def w225 : Nat := 4629771061704279108
def w226 : Nat := 4991190446538769476
def w227 : Nat := 5764695485109781572
def w228 : Nat := 6148914690950186052
def w229 : Nat := 11596945995831746800
def w230 : Nat := 14699973487545339084
def w231 : Nat := 17294086452145032960
def w232 : Nat := 17298044694006005760
def w233 : Nat := 17364456230906163440
def w234 : Nat := 17364467268972116730
def w235 : Nat := 17721934948970067440
def w236 : Nat := 18158790774488039424
def w237 : Nat := 18158790777910643712
def w238 : Nat := 18432332555757604044
def w239 : Nat := 18442521884633399280
def w240 : Nat := 18446744072850558156
def w241 : Nat := 17587891077120
def w242 : Nat := 88304527626320
def w243 : Nat := 280375465144320
def w244 : Nat := 13511005849006128
def w245 : Nat := 14355223815585792
def w246 : Nat := 57421774858276044
def w247 : Nat := 67555025218498800
def w248 : Nat := 1080880403494993920
def w249 : Nat := 1080881434035548400
def w250 : Nat := 1081144286285725440
def w251 : Nat := 1148435432740028400
def w252 : Nat := 1152939097938216004
def w253 : Nat := 3458817293814648012
def w254 : Nat := 3472328295419215872
def w255 : Nat := 3472328299461538032
def w256 : Nat := 3473172733234249728
def w257 : Nat := 3674937296789962752
def w258 : Nat := 3684563521093382912
def w259 : Nat := 3689345506758095088
def w260 : Nat := 4995975594157294660
def w261 : Nat := 5764414005838103620
def w262 : Nat := 6072070850050544708
def w263 : Nat := 6076574518128952388
def w264 : Nat := 6076855997400630340
def w265 : Nat := 6144129543616877892
def w266 : Nat := 6144317044709195724
def w267 : Nat := 6148914669761679440
def w268 : Nat := 8093056836796698704
def w269 : Nat := 11529390970792225450
def w270 : Nat := 11719107999768421026
def w271 : Nat := 12288071586141437952
def w272 : Nat := 12288259233262643882
def w273 : Nat := 12297834901506009770
def w274 : Nat := 12302333051089369786
def w275 : Nat := 12610271371172249600
def w276 : Nat := 12610271374024419840
def w277 : Nat := 13527593624727698106
def w278 : Nat := 13527611216913742522
def w279 : Nat := 14178673876263027908
def w280 : Nat := 14699973484109365248
def w281 : Nat := 14700029562624999168
def w282 : Nat := 14719114662126079180
def w283 : Nat := 14771525306237779968
def w284 : Nat := 14771750698387243008
def w285 : Nat := 14902075604643794638
def w286 : Nat := 14983704594003063024
def w287 : Nat := 15914838024376868060
def w288 : Nat := 17207390840222969548
def w289 : Nat := 17293804975485004458
def w290 : Nat := 17294086455114645504
def w291 : Nat := 17294102948594380800
def w292 : Nat := 17361376567555584240
def w293 : Nat := 17361588498421825728
def w294 : Nat := 17365599723251036400
def w295 : Nat := 17365846003834071722
def w296 : Nat := 17365863669034560170
def w297 : Nat := 17506321826814554866
def w298 : Nat := 17940362863843014904
def w299 : Nat := 17940925822386501882
def w300 : Nat := 18086450604530117290
def w301 : Nat := 18216212550151634124
def w302 : Nat := 18229723554386857164
def w303 : Nat := 18230567992201891020
def w304 : Nat := 18374686483949879040
def w305 : Nat := 18374910784321932288
def w306 : Nat := 18374950366740545280
def w307 : Nat := 18384537008625352448
def w308 : Nat := 18389322083230547712
def w309 : Nat := 18432107379212156928
def w310 : Nat := 18441958780061024204
def w311 : Nat := 18442521884633395440
def w312 : Nat := 18446462603027795148
def w313 : Nat := 18446462603027804160
def w314 : Nat := 18446462603027808000
def w315 : Nat := 18446480189487229610
def w316 : Nat := 18446480190918819840
def w317 : Nat := 18446650245854003200
def w318 : Nat := 18446655017562603520
def w319 : Nat := 18446686903399861248
def w320 : Nat := 18446687779573137408
def w321 : Nat := 18446687985731632380
def w322 : Nat := 18446691078108073164
def w323 : Nat := 18446691232726905072
def w324 : Nat := 18446726485818474240
def w325 : Nat := 18446727516610560240
def w326 : Nat := 18446727516610572336
def w327 : Nat := 18446727579603479210
def w328 : Nat := 18446742978492887040
def w329 : Nat := 18446744004990074880
def w330 : Nat := 18446744069666246400
def w331 : Nat := 61680
def w332 : Nat := 4278251520
def w333 : Nat := 4294963200
def w334 : Nat := 16496110390476
def w335 : Nat := 17523466629360
def w336 : Nat := 74785115882564
def w337 : Nat := 211109668506828
def w338 : Nat := 211161208114380
def w339 : Nat := 211930866303168
def w340 : Nat := 225176545447116
def w341 : Nat := 261747905588974
def w342 : Nat := 263886226640076
def w343 : Nat := 264913582817520
def w344 : Nat := 264913582829616
def w345 : Nat := 280439889592320
def w346 : Nat := 281470681805040
def w347 : Nat := 9570149210390528
def w348 : Nat := 9570295239278626
def w349 : Nat := 57421771435671756
def w350 : Nat := 66991920646062284
def w351 : Nat := 67571521919447280
def w352 : Nat := 67818908009103600
def w353 : Nat := 70932776479359228
def w354 : Nat := 71777217141189290
def w355 : Nat := 72056494543077120
def w356 : Nat := 216176081504318208
def w357 : Nat := 1080880403444665344
def w358 : Nat := 1080880403495059200
def w359 : Nat := 1080880404300316416
def w360 : Nat := 1080880407269928960
def w361 : Nat := 1080880407285657840
def w362 : Nat := 1080880407538299120
def w363 : Nat := 1080880407538302960
def w364 : Nat := 1081144286285664000
def w365 : Nat := 1085099281151364108
def w366 : Nat := 1085102592520621068
def w367 : Nat := 1085102592571146240
def w368 : Nat := 1085103558938849520
def w369 : Nat := 1148435428461773040
def w370 : Nat := 1148435428713492720
def w371 : Nat := 1152657617700129450
def w372 : Nat := 1152657617735912652
def w373 : Nat := 1152657617789583360
def w374 : Nat := 1152657621547806720
def w375 : Nat := 1225035174023017216
def w376 : Nat := 2449958197859975168
def w377 : Nat := 2449995581255328256
def w378 : Nat := 3038287259199220266
def w379 : Nat := 3458817291234325248
def w380 : Nat := 3526372316402430192
def w381 : Nat := 3689292730199961840
def w382 : Nat := 3689348801857007664
def w383 : Nat := 4340410370284600380
def w384 : Nat := 4991471925810447428
def w385 : Nat := 5711777382034326596
def w386 : Nat := 5787213827113505876
def w387 : Nat := 6124988951712235520
def w388 : Nat := 6158391016886304768
def w389 : Nat := 8102064173492490352
def w390 : Nat := 8598779065535889408
def w391 : Nat := 9838300889373780616
def w392 : Nat := 9847833655188818056
def w393 : Nat := 9857254562875572428
def w394 : Nat := 9982943851654580874
def w395 : Nat := 10127624197330734220
def w396 : Nat := 10199720274292420492
def w397 : Nat := 11574427654260697770
def w398 : Nat := 12259548055487031808
def w399 : Nat := 12288221703838402696
def w400 : Nat := 12297829383618359022
def w401 : Nat := 12297829383904688890
def w402 : Nat := 12297834880031173290
def w403 : Nat := 12297834880031174570
def w404 : Nat := 12297904167588916974
def w405 : Nat := 12321760618123799210
def w406 : Nat := 12369888076307807146
def w407 : Nat := 12587190073825341102
def w408 : Nat := 12731870419501494448
def w409 : Nat := 13455272147882261178
def w410 : Nat := 14699960293405805772
def w411 : Nat := 14757451334060670924
def w412 : Nat := 14757451343509585920
def w413 : Nat := 14766965554206919918
def w414 : Nat := 14771750701823216844
def w415 : Nat := 14916149569036287744
def w416 : Nat := 14973571340471959500
def w417 : Nat := 15046755950319947984
def w418 : Nat := 15925008661554986752
def w419 : Nat := 15992000582201049036
def w420 : Nat := 16204198715729174752
def w421 : Nat := 17149931685391944704
def w422 : Nat := 17207353456827616460
def w423 : Nat := 17221746281935448746
def w424 : Nat := 17293822573129236480
def w425 : Nat := 17294086455919968000
def w426 : Nat := 17294086455970296576
def w427 : Nat := 17348130476094714048
def w428 : Nat := 17361394091022151920
def w429 : Nat := 17361641480329937088
def w430 : Nat := 17361641481138339840
def w431 : Nat := 17361641481340517628
def w432 : Nat := 17361641481390063600
def w433 : Nat := 17361658038237327600
def w434 : Nat := 17365863668866785450
def w435 : Nat := 17365863669405892812
def w436 : Nat := 17365863670214492160
def w437 : Nat := 17651002172490708212
def w438 : Nat := 17940740374288552016
def w439 : Nat := 17940928021409757946
def w440 : Nat := 18226345803934399728
def w441 : Nat := 18229723554993205488
def w442 : Nat := 18374686483949875200
def w443 : Nat := 18374950362713948160
def w444 : Nat := 18374966859414900480
def w445 : Nat := 18422818334185269930
def w446 : Nat := 18432388626559008768
def w447 : Nat := 18442258001591070960
def w448 : Nat := 18442521880591077120
def w449 : Nat := 18446462809186185264
def w450 : Nat := 18446463630383984688
def w451 : Nat := 18446475848706886668
def w452 : Nat := 18446480122199408640
def w453 : Nat := 18446480126494310640
def w454 : Nat := 18446515585744367856
def w455 : Nat := 18446650592601029306
def w456 : Nat := 18446655767750290090
def w457 : Nat := 18446656089872837290
def w458 : Nat := 18446674735757524992
def w459 : Nat := 18446674736616517680
def w460 : Nat := 18446687981436665856
def w461 : Nat := 18446687982295658544
def w462 : Nat := 18446687984872639692
def w463 : Nat := 18446691073813118976
def w464 : Nat := 18446725305847792708
def w465 : Nat := 18446725376285256362
def w466 : Nat := 18446725376571587258
def w467 : Nat := 18446725377430580974
def w468 : Nat := 18446726407077407402
def w469 : Nat := 18446742974197923840
def w470 : Nat := 18446742978492891120
def w471 : Nat := 18446744009285042160
def w472 : Nat := 18446744073692839680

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
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w144,w146],[w170,w132]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w144,w0,w2],[w132,w0,w2],[w146,w0,w1],[w170,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 4 [4112]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w1,w2]]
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
def s1_d_1 : List (List Nat) := [[w1,w420],[w287,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w1,w17,w2],[w132,w1,w2],[w146,w1,w2],[w200,w1,w2]]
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
def s2_d_2 : List (List Nat) := [[w0,w1,w2]]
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
def s3_d_1 : List (List Nat) := [[w1,w297],[w285,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w1,w17,w2],[w132,w1,w2],[w1,w2,w211],[w170,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [12816]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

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
def s4_d_1 : List (List Nat) := [[w0,w98]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w0,w98,w1],[w0,w98,w2],[w0,w98],[w171,w0,w1],[w46,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 1 [14]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 5 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 5) (nx := s4_x_2) (decHints s4_P 5 [274960]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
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
def s5_d_1 : List (List Nat) := [[w0,w279],[w270,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w146,w0,w1],[w170,w0,w1],[w0,w98,w1],[w171,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 9114861777597660798
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16,32,64]
def s6_QM : List Nat := [1,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 3 6 2 4 1365 4095 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,5,10,1,2,3,4,6,7,8,9,11,12,13,14]]
def s6_d_2 : List (List Nat) := [[w144,w17,w2],[w0,w1,w297],[w0,w1,w417],[w0,w1,w437],[w0,w408,w1],[w146,w1,w211],[w0,w285,w2],[w0,w279,w2],[w0,w287,w2],[w395,w0,w2],[w0,w98,w92],[w407,w1,w2],[w270,w1,w2],[w409,w1,w2],[w394,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 15 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w144,w0,w1,w2],[w0,w1,w17,w2],[w132,w0,w1,w2],[w16,w0,w1,w2],[w146,w0,w1,w2],[w0,w1,w2,w211],[w170,w0,w1,w2],[w200,w0,w1,w2],[w0,w98,w1,w2],[w0,w1,w2,w92],[w171,w0,w1,w2],[w46,w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 15) (nx := s6_x_2) (decHints s6_P 17 [802390081202897678,3877659]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 12 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 12) (nx := s6_x_3) (decHints s6_P 12 [196441185604656]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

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
def s7_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 553388248247699374
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (1085102592571150095,5,[0,1,3],false) := mkSlice (w := 0) s8_B s6_B s6_L (by decide +kernel)
def s8_Z : List SliceD := [(1085102592571150095,5,[0,1,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,5,7,8,9,10],[0,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32,128,256,512,1024]
def s8_QM : List Nat := [1,16,64,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_5 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [2558]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 767875453316237992
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,5,7,9,11],[0,1,2,4,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,32,128,512,2048]
def s9_QM : List Nat := [1,2,4,16,64,256,1024,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [142]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 790393795055717112
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,16,32,64,128,512,2048]
def s10_QM : List Nat := [1,2,4,256,1024,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [110]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 2013139751509433328
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,4,[2,3,0],false) := mkSlice (w := 0) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (6148914691236517205,3,[2,3,1],false) := mkSlice (w := 0) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s11_B s7_B s7_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,4,[2,3,0],false),(14757395258967641292,4,[0,2,3],false),(6148914691236517205,3,[2,3,1],false),(18374966859414961920,3,[2,1,0],true)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_3
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(1,0,1)]),(0,[(2,0,2)]),(1,[(3,0,2)]),(0,[(2,1,2)]),(1,[(3,0,2),(1,1,3)]),(0,[(2,1,2),(2,0,3)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[4,5,6,7,8,9,11,12],[0,1,2,3,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [16,32,64,128,256,512,2048,4096]
def s11_QM : List Nat := [1,2,4,8,1024,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 10 10 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,2,3,1,10,11,6,7,8,9,12,13,4,5,14,15],[16]]
def s11_d_2 : List (List Nat) := [[w17,w235,w6],[w16,w229,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [152]) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 2 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w0,w1,w235,w6],[w229,w0,w1,w6],[w126,w1,w235,w6],[w126,w229,w1,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 2) (nx := s11_x_2) (decHints s11_P 4 [38996]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 4 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w0,w1,w2,w211,w6],[w200,w0,w1,w2,w6],[w103,w1,w2,w6],[w126,w0,w1,w2,w6],[w126,w1,w2,w6],[w0,w1,w11,w2,w6],[w33,w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 4) (nx := s11_x_3) (decHints s11_P 21 [8526492831758494491,146314864241]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 7 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 7) (nx := s11_x_4) (decHints s11_P 21 [797877454353859342,100202848903227]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 2301374525774766064
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,4,[2,3,0],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
def s12_Z : List SliceD := [(3689348814741910323,4,[2,3,0],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[4,5,6,7,8,9,10,11,12],[0,1,2,3,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [16,32,64,128,256,512,1024,2048,4096]
def s12_QM : List Nat := [1,2,4,8,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [190]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 2304189318492200954
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) s13_B s6_B s6_L (by decide +kernel)
def s13_Z : List SliceD := [(3689348814741910323,5,[0,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12],[0,2,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096]
def s13_QM : List Nat := [1,4,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_5 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [3582]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 2948776850784790764
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s14_B s2_B s2_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(18374966859414961920,4,[0,1,2],false),(17361641481138401520,3,[0,1,3],false)]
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
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,0,2)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,5,6,7,11,13],[0,1,4,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,32,64,128,2048,8192]
def s14_QM : List Nat := [1,2,16,256,512,1024,4096,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 4 4 511 7 9 512 18049651735527937 9223372036854775807 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s14_d_3 : List (List Nat) := [[w378,w1,w2,w6],[w0,w1,w127,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 2 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w0,w98,w1,w2,w6],[w46,w0,w1,w2,w6],[w0,w119,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 2) (nx := s14_x_3) (decHints s14_P 8 [288575808]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 3 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 3) (nx := s14_x_4) (decHints s14_P 9 [6465558553806]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 3233633873789201632
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s15_B s2_B s2_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[2,1,3],false),(18374966859414961920,4,[0,1,2],false),(17361641481138401520,3,[0,1,3],false)]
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
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,0,1)]),(1,[(0,1,2)]),(0,[(0,0,2)]),(0,[(0,0,1),(0,0,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [32,64,128,1024,2048,8192]
def s15_QM : List Nat := [1,2,4,8,16,256,512,4096,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 8 8 1023 6 10 1024 1127000493261825 1152921504606846975 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,2,5,1,6,8,10,3,9,4,7]]
def s15_d_3 : List (List Nat) := [[w0,w98,w119,w2],[w0,w1,w127,w2],[w46,w0,w119,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 3 [674]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 3 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w0,w98,w1,w2,w6],[w46,w0,w1,w2,w6],[w0,w119,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 3) (nx := s15_x_3) (decHints s15_P 21 [2598053782834141443,6623524]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 3 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 3) (nx := s15_x_4) (decHints s15_P 15 [7027714515300909838,1505]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 4534631067787607790
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s16_B s4_B s4_L (by decide +kernel)
def s16_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,4096,8192]
def s16_QM : List Nat := [1,16,256,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [94]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 7704087667619293930
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s17_B s5_B s5_L (by decide +kernel)
def s17_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,32,64,128,512,2048,8192,16384]
def s17_QM : List Nat := [1,4,16,256,1024,4096,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [158]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 9146387456032931566
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (17361641481138401520,5,[0,1,3],false) := mkSlice (w := 4) s18_B s6_B s6_L (by decide +kernel)
def s18_Z : List SliceD := [(17361641481138401520,5,[0,1,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13,14],[0,4,8,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,4096,8192,16384]
def s18_QM : List Nat := [1,16,256,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 15 12 4 16 18764998447377 281474976710655 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_5 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [3326]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 9849522676848167088
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s19_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s19_B s2_B s2_L (by decide +kernel)
def s19_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(17361641481138401520,3,[3,1,0],true)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [16,32,128,2048,32768]
def s19_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,1,2,3]]
def s19_d_3 : List (List Nat) := [[w144,w1,w2,w6],[w220,w0,w1,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 2 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 2) (nx := s19_x_3) (decHints s19_P 4 [12546]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 9851774511022115000
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s20_B s7_B s7_L (by decide +kernel)
def s20_Z : List SliceD := [(71777214294589695,3,[0,2,1],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,16,32,128,2048,32768]
def s20_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_3 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 9867537350239750384
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s21_B s7_B s7_L (by decide +kernel)
def s21_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [16,32,64,128,2048,32768]
def s21_QM : List Nat := [1,2,4,8,256,512,1024,4096,8192,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 12172289627275438316
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s22_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_3 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 12316407014408104684
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s23_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := []
def s23_d_3 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 16918030148870662856
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s24_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := []
def s24_d_3 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 121596691751108492
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (1085102592571150095,6,[1,0,3,4],false) := mkSlice (w := 0) s25_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s25_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (6148914691236517205,6,[3,1,2,4],false) := mkSlice (w := 0) s25_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s25_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (14757395258967641292,4,[4,3,2,0],true) := mkSlice (w := 2) s25_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (18446462603027742720,4,[3,2,1,0],true) := mkSlice (w := 16) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (3689292520605548544,3,[3,2,0],true) := mkSlice (w := 16) s25_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (4919131752989213764,3,[4,2,3],true) := mkSlice (w := 2) s25_B s7_B s7_L (by decide +kernel)
def s25_Z : List SliceD := [(1085102592571150095,6,[1,0,3,4],false),(3689348814741910323,6,[0,2,3,4],false),(6148914691236517205,6,[3,1,2,4],false),(17361641481138401520,5,[0,1,3,4],false),(14757395258967641292,4,[4,3,2,0],true),(18446462603027742720,4,[3,2,1,0],true),(723401728380766730,4,[1,3,4],false),(3689292520605548544,3,[3,2,0],true),(4919131752989213764,3,[4,2,3],true)]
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
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(2,[(0,0,3)]),(1,[(0,2,3)]),(0,[(3,2,3)]),(2,[(1,0,3)]),(2,[(2,0,3)]),(1,[(3,2,3)]),(2,[(3,0,3)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,7,8,9,10,11,12,13,14,15,16,17,18,19,21,23,24],[0,1,4,5,6,20,22,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,8,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,2097152,8388608,16777216]
def s25_QM : List Nat := [1,2,16,32,64,1048576,4194304,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 16 16 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[5,0,1,2,16,3,4,9,17,6,8,18,11,12,19,10],[13,7,14,15,20,21]]
def s25_d_4 : List (List Nat) := [[w0,w159,w2,w59,w6],[w355,w0,w1,w2,w6],[w25,w0,w159,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 3 = s25_d_4.length := rfl
def s25_d_5 : List (List Nat) := [[w81,w0,w1,w2,w59,w6],[w0,w1,w2,w59,w6,w154],[w0,w411,w2,w6,w3],[w25,w81,w0,w1,w2,w6],[w81,w0,w159,w2,w6,w3],[w0,w159,w2,w6,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 3) (nx := s25_x_4) (decHints s25_P 13 [50852696446117892]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 6 = s25_d_5.length := rfl
def s25_d_6 : List (List Nat) := [[w0,w1,w2,w59,w6,w3],[w0,w1,w2,w6,w3,w154],[w25,w0,w1,w2,w6,w3],[w81,w0,w1,w2,w6,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 6) (nx := s25_x_5) (decHints s25_P 106 [5857858626256073591,3653180162019950673,1011147182725802800,6927433469457915931,8075235971943235595,10593504291280608000,6130005708318028345,1038221248512001]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 4 = s25_d_6.length := rfl
def s25_d_7 : List (List Nat) := [[w0,w1,w2,w6,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 4) (nx := s25_x_6) (decHints s25_P 19 [2441336037041050082,4057540714846]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 144114818742222762
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,24,26),(2,24,28),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s26_B s13_B s13_L (by decide +kernel)
def s26_Z : List SliceD := [(1085102592571150095,6,[0,1,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24],[0,2,4,6,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,8,32,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216]
def s26_QM : List Nat := [1,4,16,64,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_6 : List (List Nat) := [[w0,w1,w2,w6,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 1 [10494]) s26_cfg (LevelN_nil true s26_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 553572820172320652
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (1085102592571150095,6,[1,3,0,4],false) := mkSlice (w := 0) s27_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (3689348814741910323,6,[0,3,4,2],false) := mkSlice (w := 0) s27_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s27_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s27_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s27_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (723401728380766730,5,[1,3,4],false) := mkSlice (w := 1) s27_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (1085086035472220160,5,[0,1,3],false) := mkSlice (w := 16) s27_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (71777214294589695,4,[0,1,4,2],false) := mkSlice (w := 0) s27_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SliceProp true s27_R s27_T (14757395258967641292,4,[4,3,2,0],true) := mkSlice (w := 2) s27_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_9 : SliceProp true s27_R s27_T (2459565876494606882,4,[3,4,2],false) := mkSlice (w := 1) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_10 : SliceProp true s27_R s27_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_11 : SliceProp true s27_R s27_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_12 : SliceProp true s27_R s27_T (3689292520605548544,3,[0,3,2],false) := mkSlice (w := 16) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_13 : SliceProp true s27_R s27_T (14699973487531969536,3,[4,2,0],true) := mkSlice (w := 10) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_14 : SliceProp true s27_R s27_T (14757170082422194176,3,[3,2,0],true) := mkSlice (w := 18) s27_B s7_B s7_L (by decide +kernel)
def s27_Z : List SliceD := [(1085102592571150095,6,[1,3,0,4],false),(3689348814741910323,6,[0,3,4,2],false),(12297829382473034410,6,[1,2,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(17361641481138401520,5,[0,1,3,4],false),(723401728380766730,5,[1,3,4],false),(1085086035472220160,5,[0,1,3],false),(71777214294589695,4,[0,1,4,2],false),(14757395258967641292,4,[4,3,2,0],true),(2459565876494606882,4,[3,4,2],false),(3472328296227680304,4,[0,3,4],false),(11574427654092267680,4,[1,3,4],false),(3689292520605548544,3,[0,3,2],false),(14699973487531969536,3,[4,2,0],true),(14757170082422194176,3,[3,2,0],true)]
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
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(3,[(0,0,3)]),(3,[(2,0,3)]),(0,[(1,0,1)]),(0,[(3,0,1)]),(1,[(0,1,2)]),(2,[(0,2,3)]),(2,[(3,2,3)]),(1,[(3,1,2)]),(5,[(1,0,1)]),(2,[(1,2,3)]),(3,[(2,0,3),(1,2,4)]),(5,[(0,1,2)]),(2,[(2,2,3)]),(3,[(1,0,3)]),(3,[(3,0,3)]),(0,[(0,2,3),(1,0,4)]),(5,[(1,0,2)]),(0,[(0,2,3),(3,0,4)]),(0,[(0,2,3),(1,1,4)]),(5,[(3,1,2)]),(0,[(0,2,3),(2,1,4)]),(0,[(3,0,1),(0,2,3)]),(6,[(2,1,2)]),(5,[(3,0,1)]),(6,[(3,1,2)]),(2,[(1,2,3),(0,2,3)]),(5,[(0,1,2),(1,1,2)]),(5,[(3,1,2),(1,0,3)]),(10,[(0,0,2)]),(5,[(3,1,2),(2,0,3)]),(0,[(0,0,1),(1,0,1)]),(5,[(0,0,1),(1,0,1)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,3,7,8,9,10,11,13,15,17,18,19,21,23,24,25,26],[0,1,4,5,6,12,14,16,20,22,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,8,128,256,512,1024,2048,8192,32768,131072,262144,524288,2097152,8388608,16777216,33554432,67108864]
def s27_QM : List Nat := [1,2,16,32,64,4096,16384,65536,1048576,4194304,134217728,268435456,536870912,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 47 47 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[9,5,13,3,14,10,7,6,11,1,20,21,23,12,47,48],[15,49,4,52,40,55,19,24,27,51,57,16,54,56,58,59],[60,101,0,2,50,70,93,53,61,64,66,73,80,82,83,84],[92,94,95,22,26,62,65,67,68,69,71,74,75,77,79,81],[85,96,100,102,17,42,63,72,88,91,98,109,112,113,118,119],[125,139,18,29,76,78,86,87,89,90,104,106,107,108,110,115],[116,28,34,38,97,99,103,114,117,120,127,128,147,149,164,169],[25,32,41,43,105,111,121,122,123,124,126,129,130,137,138,140],[143,144,145,148,150,151,152,158,159,160,162,8,30,31,33,35],[36,37,39,44,45,46,131,132,133,134,135,136,141,142,146,153],[154,155,156,157,161,163,165,166,167,168,170,171]]
def s27_d_3 : List (List Nat) := [[w64,w24,w80,w2],[w83,w24,w80,w2],[w64,w180,w1,w2],[w60,w0,w419,w2],[w389,w24,w80,w6],[w396,w24,w2,w6],[w145,w1,w438,w6],[w64,w118,w2,w44],[w64,w298,w44,w3],[w268,w202,w1,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 10 = s27_d_3.length := rfl
def s27_d_4 : List (List Nat) := [[w102,w60,w0,w2,w44],[w24,w0,w116,w2,w6],[w118,w24,w120,w2,w6],[w177,w0,w1,w2,w3],[w64,w24,w1,w2,w94],[w83,w24,w1,w2,w94],[w24,w0,w80,w2,w59],[w81,w24,w0,w80,w2],[w64,w82,w24,w1,w2],[w82,w83,w24,w1,w2],[w24,w0,w80,w2,w6],[w118,w24,w2,w6,w44],[w64,w24,w1,w2,w44],[w83,w24,w1,w2,w44],[w272,w24,w1,w2,w6],[w0,w180,w1,w2,w59],[w158,w24,w1,w2,w6],[w64,w50,w24,w1,w2],[w50,w83,w24,w1,w2],[w64,w24,w1,w234,w6],[w50,w60,w0,w120,w2],[w60,w0,w1,w2,w310],[w60,w0,w1,w2,w307],[w125,w60,w0,w2,w44],[w60,w0,w116,w2,w6],[w64,w60,w1,w2,w94],[w60,w24,w0,w80,w2],[w177,w24,w0,w1,w2],[w177,w0,w1,w2,w6],[w177,w60,w0,w1,w2],[w177,w0,w1,w2,w94],[w258,w60,w0,w1,w2],[w60,w0,w180,w1,w2],[w83,w24,w116,w2,w6],[w83,w24,w282,w2,w6],[w83,w24,w1,w233,w6],[w24,w0,w116,w233,w6],[w82,w0,w116,w2,w6],[w90,w24,w0,w80,w2],[w391,w24,w80,w2,w6],[w265,w24,w80,w2,w6],[w146,w24,w80,w2,w6],[w200,w24,w80,w2,w6],[w103,w24,w0,w80,w2],[w130,w24,w0,w80,w2],[w137,w147,w24,w1,w6],[w169,w145,w1,w299,w6],[w118,w0,w2,w59,w44],[w64,w102,w0,w2,w44],[w64,w144,w2,w44,w3],[w158,w1,w439,w6,w3],[w268,w158,w1,w6,w3],[w202,w158,w1,w2,w6],[w64,w118,w1,w2,w6],[w64,w83,w1,w2,w6],[w64,w0,w116,w2,w6],[w64,w1,w298,w6,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 10) (nx := s27_x_3) (decHints s27_P 23 [4546015948258888507,14756253862448448439,3010199816942017]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 57 = s27_d_4.length := by decide +kernel
def s27_d_5 : List (List Nat) := [[w60,w0,w1,w2,w44,w3],[w102,w60,w0,w1,w2,w6],[w201,w0,w1,w2,w44,w3],[w50,w201,w0,w1,w2,w3],[w102,w103,w0,w2,w44,w3],[w137,w103,w0,w1,w44,w3],[w0,w1,w209,w6,w185,w3],[w0,w1,w209,w59,w6,w3],[w0,w116,w2,w6,w3],[w0,w1,w2,w185,w44,w3],[w50,w0,w1,w2,w185,w3],[w102,w24,w0,w120,w2,w6],[w60,w0,w1,w2,w94,w3],[w24,w0,w1,w2,w59,w94],[w81,w24,w0,w1,w2,w94],[w0,w1,w2,w59,w94],[w24,w0,w116,w2,w6,w3],[w90,w82,w0,w1,w2,w3],[w24,w0,w80,w2,w6,w3],[w82,w24,w0,w1,w2,w59],[w81,w82,w24,w0,w1,w2],[w0,w80,w2,w6,w3],[w102,w82,w0,w1,w2,w6],[w271,w0,w1,w2,w6,w3],[w266,w0,w1,w2,w6,w3],[w147,w24,w1,w2,w6,w3],[w102,w24,w0,w2,w6,w44],[w24,w0,w1,w2,w59,w44],[w81,w24,w0,w1,w2,w44],[w24,w0,w1,w2,w6,w309],[w245,w24,w0,w1,w2,w6],[w0,w180,w1,w2,w6,w3],[w202,w0,w1,w2,w6,w3],[w257,w24,w0,w1,w2,w6],[w24,w0,w1,w283,w2,w6],[w50,w24,w0,w1,w2,w59],[w81,w50,w24,w0,w1,w2],[w118,w24,w1,w2,w6],[w24,w0,w1,w2,w6,w308],[w24,w0,w281,w1,w2,w6],[w64,w24,w1,w2,w59,w6],[w64,w24,w1,w2,w6],[w24,w0,w1,w2,w6,w238],[w81,w83,w24,w1,w2,w6],[w83,w24,w1,w2,w6],[w24,w0,w1,w159,w2,w6],[w125,w24,w0,w120,w2,w6],[w60,w0,w1,w120,w2,w6],[w82,w0,w1,w120,w2,w6],[w50,w24,w0,w120,w2,w6],[w24,w0,w1,w421,w2,w6],[w24,w0,w1,w2,w6,w310],[w350,w24,w0,w1,w2,w6],[w375,w24,w0,w1,w2,w6],[w125,w118,w24,w1,w2,w6],[w376,w24,w0,w1,w2,w6],[w24,w0,w1,w2,w6,w307],[w347,w24,w0,w1,w2,w6],[w24,w0,w1,w418,w2,w6],[w125,w60,w0,w1,w2,w6],[w125,w82,w0,w1,w2,w6],[w125,w24,w0,w2,w6,w44],[w90,w60,w0,w1,w2,w6],[w64,w60,w24,w1,w2,w6],[w24,w0,w1,w422,w2,w6],[w82,w60,w24,w0,w1,w2],[w60,w24,w0,w1,w2,w94],[w60,w0,w1,w2,w6,w94],[w60,w0,w1,w2,w94],[w60,w24,w0,w1,w2,w44],[w50,w60,w24,w0,w1,w2],[w90,w24,w0,w1,w2,w94],[w82,w0,w1,w2,w6,w94],[w258,w24,w0,w1,w2,w6],[w90,w83,w24,w1,w2,w6],[w90,w24,w0,w116,w2,w6],[w24,w0,w1,w116,w2,w6],[w24,w0,w116,w2,w6],[w90,w24,w0,w282,w2,w6],[w90,w24,w0,w1,w233,w6],[w90,w82,w24,w0,w1,w2],[w90,w82,w0,w1,w2,w6],[w90,w24,w0,w1,w2,w44],[w90,w50,w24,w0,w1,w2],[w82,w24,w0,w80,w2,w6],[w24,w0,w1,w80,w2,w6],[w24,w0,w80,w2,w6],[w82,w393,w24,w0,w2,w6],[w271,w24,w0,w1,w2,w6],[w266,w24,w0,w1,w2,w6],[w147,w24,w1,w2,w6,w44],[w147,w24,w1,w2,w6],[w50,w24,w0,w2,w6,w44],[w137,w24,w0,w1,w6,w44],[w24,w0,w180,w1,w2,w6],[w202,w24,w0,w1,w2,w6],[w169,w145,w1,w2,w6],[w0,w2,w163,w44,w3],[w137,w147,w0,w1,w6,w3],[w388,w0,w1,w2,w6,w3],[w145,w0,w2,w6,w44,w3],[w118,w0,w2,w6,w44,w3],[w102,w0,w2,w59,w44],[w137,w0,w1,w59,w6,w3],[w64,w0,w1,w2,w44,w3],[w83,w0,w1,w2,w44,w3],[w272,w0,w1,w2,w6,w3],[w145,w0,w1,w299,w6,w3],[w390,w0,w1,w2,w6,w3],[w158,w0,w1,w2,w6,w3],[w158,w1,w2,w6,w3],[w64,w50,w0,w1,w2,w3],[w50,w83,w0,w1,w2,w3],[w118,w0,w1,w2,w59,w6],[w398,w0,w1,w2,w6,w3],[w64,w102,w0,w1,w2,w6],[w0,w1,w234,w59,w6,w3],[w64,w81,w0,w1,w2,w6],[w64,w0,w1,w234,w6,w3],[w90,w64,w0,w1,w2,w6],[w64,w144,w1,w2,w6,w3],[w399,w0,w1,w2,w6,w3],[w83,w0,w1,w2,w59,w6],[w60,w83,w0,w1,w2,w6],[w392,w0,w1,w2,w6,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 57) (nx := s27_x_4) (decHints s27_P 345 [482133944829194299,3006628339909368732,2435537166689116354,2616506041475182796,14177933829631770656,3084970249565519877,16051403927736747029,270333699125088267,12388014570249127728,13644829946823109708,278604474205655147,12751449124003688577,12460632999114686701,13389373203282899904,71699912813756666,4548909537796616463,17356217984091019703,2236512803627068464,18269822700623961354,1102815954975576093,9653535761790640378,5832935638462053677,3102136530173743375,1135464692994593856,12697050193219015165,1153397675648987151,16436063809972422749,6856332362293377988,5068188026295935562,15254290101529558053,6664567002841133607,3407834041393356224,17347280971718717689,9325837548628503920,1131233206120923388,4488890969094]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 125 = s27_d_5.length := by decide +kernel
def s27_d_6 : List (List Nat) := [[w377,w0,w1,w2,w6,w3],[w348,w0,w1,w2,w6,w3],[w125,w0,w1,w2,w6,w3],[w132,w0,w2,w6,w44,w3],[w132,w0,w1,w2,w59,w6,w3],[w130,w103,w1,w2,w6,w3],[w103,w0,w1,w288,w2,w6,w3],[w0,w1,w288,w2,w6,w3],[w60,w0,w1,w2,w6,w3],[w201,w103,w0,w1,w2,w6,w3],[w201,w0,w1,w2,w6,w3],[w103,w0,w1,w2,w6,w44,w3],[w103,w0,w1,w2,w44,w3],[w50,w103,w0,w1,w2,w3],[w102,w103,w0,w1,w2,w6,w3],[w81,w103,w0,w1,w2,w6,w3],[w0,w1,w413,w2,w6,w3],[w130,w0,w1,w209,w6,w3],[w0,w1,w209,w6,w3],[w90,w0,w1,w2,w6,w3],[w130,w0,w1,w2,w6,w185,w3],[w0,w1,w2,w6,w185,w3],[w130,w0,w1,w2,w44,w3],[w130,w50,w0,w1,w2,w3],[w130,w0,w1,w2,w59,w6,w3],[w24,w0,w1,w120,w2,w6,w3],[w0,w1,w120,w2,w6,w3],[w125,w24,w0,w1,w2,w6,w3],[w60,w24,w0,w1,w2,w6,w3],[w24,w0,w1,w2,w6,w94,w3],[w0,w1,w2,w6,w94,w3],[w90,w24,w0,w1,w2,w6,w3],[w82,w24,w0,w1,w2,w6,w3],[w82,w0,w1,w2,w6,w3],[w24,w0,w1,w2,w6,w44,w3],[w50,w24,w0,w1,w2,w6,w3],[w102,w24,w0,w1,w2,w6],[w24,w0,w1,w2,w59,w6],[w81,w24,w0,w1,w2,w6],[w24,w0,w1,w120,w2,w6],[w125,w24,w0,w1,w2,w6],[w60,w24,w0,w1,w2,w6],[w24,w0,w1,w2,w6,w94],[w90,w24,w0,w1,w2,w6],[w82,w24,w0,w1,w2,w6],[w24,w0,w1,w2,w6,w44],[w50,w24,w0,w1,w2,w6],[w169,w0,w1,w2,w6,w44],[w169,w50,w0,w1,w2,w6],[w0,w2,w92,w6,w44,w3],[w0,w1,w2,w163,w6,w3],[w353,w0,w1,w2,w6,w3],[w147,w0,w1,w2,w6,w44,w3],[w147,w0,w1,w2,w6,w3],[w50,w0,w2,w6,w44,w3],[w102,w0,w2,w6,w44,w3],[w0,w1,w427,w6,w44,w3],[w137,w0,w1,w6,w44,w3],[w137,w0,w1,w6,w3],[w0,w1,w2,w59,w6,w44,w3],[w0,w1,w2,w59,w44,w3],[w81,w0,w1,w2,w44,w3],[w0,w1,w2,w6,w309,w3],[w245,w0,w1,w2,w6,w3],[w50,w145,w0,w1,w2,w6,w3],[w145,w0,w1,w2,w6,w3],[w257,w0,w1,w2,w6,w3],[w0,w1,w283,w2,w6,w3],[w50,w0,w1,w2,w59,w3],[w81,w50,w0,w1,w2,w3],[w118,w0,w1,w2,w6,w3],[w0,w1,w2,w6,w308,w3],[w0,w281,w1,w2,w6,w3],[w102,w0,w1,w2,w59,w6],[w64,w0,w1,w2,w59,w6,w3],[w64,w0,w1,w2,w6,w3],[w0,w1,w2,w59,w6,w238,w3],[w0,w1,w2,w6,w238,w3],[w81,w0,w1,w2,w59,w6],[w81,w83,w0,w1,w2,w6,w3],[w83,w0,w1,w2,w6,w3],[w0,w1,w159,w2,w6,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 125) (nx := s27_x_5) (decHints s27_P 1749 [18913799328301570,4822823625425410,1319838373443027506,2368930847557288418,1234232730256018946,144717722634297568,1234599902933418210,2368911068661571616,2598578175254470658,12746899232990996003,2766167069977459365,1306348804586363665,2314963030470495078,7726785004851855712,2011708256073814272,459666232929979272,3107494488900108904,1009770307768746594,95156272324542721,2513323194705920017,3450076370821719359,16509653428773999184,12331424992381051329,11592847229959864354,1594900838350981899,5840641092771162650,2449993394044474193,1009107583457362192,16149917231879299074,2017656622418693664,1153268967494790583,16149910603971956960,1215990599175708960,5479486720418426914,3592848182840968630,147700356748593939,1020863763141956114,11637496006493544977,17032951412677463746,15935427704067704863,1599447908742135906,2237847939362773857,2022113083071377928,4116027207678233860,3683153888916152563,16213025923130205199,8579415358821178880,13836098133409460689,2464314316582858755,18170566939461229082,2234296671434054263,12913815826075688205,2238582634438332592,8579393530284273854,15064390588038520369,16176205343678849091,10691376213594128,11745123476997412367,9804543427797321487,20617981833740529,3388465120214450364,17352644460951904002,13668740534150631331,4826784723444395429,18243891851831668767,3599554516508199778,3525389830034666527,13265385889884733745,16208660940850147824,5908476300200231920,2238696868805865728,17506370269712796851,2239679136995143743,6901198389507079348,1292964170574033149,2238835676057141754,292412119255610100,17365703163061936880,2662155261321871135,7057668497904505679,595873832979489264,1225664579475833072,6985153397373559280,7057668750791660272,3315832614535037952,9313797248617824513,1153453686543024260,3315010035440878606,4733875989855804932,1302145363244818688,1303375867447092257,7273912769782489736,1306930245714116898,17451697114424873089,2377936135021667685,4546820338676226,3959573097993032977,121600831013265632,2244554108833174514,7936896093864862278,17591062498372399107,2385537476467024419,2676585402813530545,10026440290186969666,2683622306598778098,2689250295042810894,4749083776051727954,2605700880365660292,13483252513691026976,435639976204759988,16303791797656756708,153124726828573488,4767291382440711200,145401553357648866,1237962338994557154,1018114942262453359,2256654166416171252,6156157907607248903,3688712050639908622,5711092507600750191,8031873127709414389,2468487227926450728,15285252611978302223,8498890777224876584,17745084144309822564,959071170836311492,1153205469896123424,27626402896302769,17295180122933956865,146770697181520004,2671217328819189007,2332919720013081358,5913263909420904944,16497290295842570785,17650928423826862114,8008282100177023008,460281689216852090,221130541706973218,12310301512058040112,18036822847011841693,2604826543843642564,2234364235766440768,166951100198138445,2319602589548676098,7223529720152014690,2311843053295559155,12835452455012495106,15346947064057623984,6701919743309624383,2311790422806826532,236979202]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_x_6 := toC16 s27_d_6
theorem s27_n_6 : 82 = s27_d_6.length := by decide +kernel
def s27_d_7 : List (List Nat) := [[w132,w0,w1,w2,w6,w3],[w103,w0,w1,w2,w6,w3],[w130,w0,w1,w2,w6,w3],[w24,w0,w1,w2,w6,w3],[w24,w0,w1,w2,w6],[w169,w0,w1,w2,w6],[w0,w1,w2,w92,w6,w3],[w0,w1,w2,w6,w44,w3],[w50,w0,w1,w2,w6,w3],[w102,w0,w1,w2,w6,w3],[w0,w1,w2,w6,w239,w3],[w33,w0,w1,w2,w6,w3],[w0,w1,w2,w59,w6,w3],[w81,w0,w1,w2,w6,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 82) (nx := s27_x_6) (decHints s27_P 747 [6880425010282414569,1010689643769627568,16149310191971504131,12764378602578774466,6777921519894659096,1131181287930552544,1225132004010426654,14268744749087195408,12494593393990589189,1154243877557770417,18167767454171917326,72372113902871308,72076289512442033,9084325643588391425,991055805931373309,18064236477029986319,131466391847047057,16216900412283818318,3243734128600679216,3806559918039773952,873612497403580206,1013276918458413537,1157426208310300958,1167278046466278864,15018675592875794737,436726216390934039,17464414072757260441,2845003031662539410,13837594020730255283,17086740806909890313,1085450115420758768,11026517848927503828,689170149194860800,3393760639750996217,10664277057139618331,3387534716093552911,2540909933393552417,1295417181046776623,1666185797622208201,877994271072788704,775188433907162910,10378836713958063149,8211788805075173484,7720628977058932036,13047653373756248080,17451996258646850343,990880380930355762,17438502907011126018,5919858578298146944,2373363069941379811,16223414266831249454,3635855323938754899,1517763996996948533,5805106338223678750,13483342845467254353,12966332501348564666,2176596997285440575,17729473539422052839,3760342622619760161,2194785142642192174,13817696718953772515,284292969165427216,3609444160278508274,15125070116572962574,2821256904807854634,2820136630820679438,3175355704178]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_x_7 := toC16 s27_d_7
theorem s27_n_7 : 14 = s27_d_7.length := rfl
def s27_d_8 : List (List Nat) := [[w0,w1,w2,w6,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_8 : LevelN true s27_T 8 s27_d_8 := levelStep_fast (nl := 14) (nx := s27_x_7) (decHints s27_P 42 [14175292636278274249,10127250647604053688,14499809117935017161,14374425424670209986,377652]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 9 := lowSearch s27_B s27_l_8 (by decide +kernel)

def s28_T : Nat := 790657471688014536
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s28_B s15_B s15_L (by decide +kernel)
def s28_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,6,7,9,11,12,13,14,15,19,20,21,22,23,25,27],[0,1,2,4,5,8,10,16,17,18,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [8,64,128,512,2048,4096,8192,16384,32768,524288,1048576,2097152,4194304,8388608,33554432,134217728]
def s28_QM : List Nat := [1,2,4,16,32,256,1024,65536,131072,262144,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_6 : List (List Nat) := [[w0,w1,w2,w6,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [7678]) s28_cfg (LevelN_nil true s28_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T : Nat := 2013385011321961216
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,10,14),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (6148914691236517205,6,[2,3,4,1],false) := mkSlice (w := 0) s29_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s29_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s29_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s29_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (18374966859414961920,5,[4,2,1,0],true) := mkSlice (w := 8) s29_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (2459565876494606882,4,[3,2,4],false) := mkSlice (w := 1) s29_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (3472328296227680304,4,[3,4,0],false) := mkSlice (w := 4) s29_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_7 : SliceProp true s29_R s29_T (5787213827046133840,4,[3,4,1],false) := mkSlice (w := 4) s29_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_8 : SliceProp true s29_R s29_T (18374686483949813760,3,[2,1,0],true) := mkSlice (w := 24) s29_B s7_B s7_L (by decide +kernel)
def s29_Z : List SliceD := [(6148914691236517205,6,[2,3,4,1],false),(14757395258967641292,6,[0,2,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(17361641481138401520,5,[0,1,3,4],false),(18374966859414961920,5,[4,2,1,0],true),(2459565876494606882,4,[3,2,4],false),(3472328296227680304,4,[3,4,0],false),(5787213827046133840,4,[3,4,1],false),(18374686483949813760,3,[2,1,0],true)]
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
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(2,[(3,0,3)]),(2,[(0,2,3)]),(1,[(0,1,3)]),(4,[(0,0,1)]),(5,[(0,1,2)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[8,9,11,12,13,14,15,20,21,22,23,24,25,27,28],[0,1,2,3,4,5,6,7,10,16,17,18,19,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [256,512,2048,4096,8192,16384,32768,1048576,2097152,4194304,8388608,16777216,33554432,134217728,268435456]
def s29_QM : List Nat := [1,2,4,8,16,32,64,128,1024,65536,131072,262144,524288,67108864,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 14 14 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[5,6,4,0,7,1,2,12,9,13,14,3,10,15,16,17],[8,11]]
def s29_d_4 : List (List Nat) := [[w250,w0,w1,w11,w162]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 1 = s29_d_4.length := rfl
def s29_d_5 : List (List Nat) := [[w126,w1,w162,w2,w6],[w0,w1,w11,w162,w6],[w0,w1,w424,w162,w2,w6],[w250,w0,w1,w162,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 1) (nx := s29_x_4) (decHints s29_P 31 [1461216289858928873,6604266510240280804,41319]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 4 = s29_d_5.length := rfl
def s29_d_6 : List (List Nat) := [[w126,w1,w2,w6,w3],[w0,w119,w2,w6,w3],[w0,w1,w11,w2,w6,w3],[w0,w1,w162,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 4) (nx := s29_x_5) (decHints s29_P 83 [2171262970121566176,6620336395277953192,221835421097533920,7039708831241216515,4747122877475463606,14851251178173251809,16225084860684919147,1]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_x_6 := toC16 s29_d_6
theorem s29_n_6 : 4 = s29_d_6.length := rfl
def s29_d_7 : List (List Nat) := [[w0,w1,w2,w6,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := levelStep_fast (nl := 4) (nx := s29_x_6) (decHints s29_P 18 [4277947624350169822,1378836090499595]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 8 := lowSearch s29_B s29_l_7 (by decide +kernel)

def s30_T : Nat := 2304430111538739962
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,28,30),(2,0,4),(3,16,24),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s30_B s18_B s18_L (by decide +kernel)
def s30_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,4,5,6,7,9,11,12,13,14,15,17,19,20,21,22,23,24,25,26,27,28],[0,2,8,10,16,18,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,8,16,32,64,128,512,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456]
def s30_QM : List Nat := [1,4,256,1024,65536,262144,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 511 23 9 512 (ofL [18049651735527937,144397213884223496,2256206466940992,262657]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_6 : List (List Nat) := [[w0,w1,w2,w6,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 1 [9470]) s30_cfg (LevelN_nil true s30_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 7 := lowSearch s30_B s30_l_6 (by decide +kernel)

def s31_T : Nat := 9838316454335264944
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s31_B s19_B s19_L (by decide +kernel)
def s31_Z : List SliceD := [(71777214294589695,5,[0,1,2,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[4,5,7,11,12,13,15,19,23,27,31],[0,1,2,3,6,8,9,10,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [16,32,128,2048,4096,8192,32768,524288,8388608,134217728,2147483648]
def s31_QM : List Nat := [1,2,4,8,64,256,512,1024,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_5 : List (List Nat) := [[w0,w1,w2,w6,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 1 [174]) s31_cfg (LevelN_nil true s31_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)

def stop_T : Nat := 1152675148432388272
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,32,40),(4,0,16),(5,6,38)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,9,[5,4,1,2,3],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (281470681808895,8,[0,1,5,2,3],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (18374966859414961920,8,[0,4,1,5,2],false) := mkSlice (w := 8) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (3689348814741910323,7,[4,0,2,3,5],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (14757395258967641292,7,[0,4,5,2,3],false) := mkSlice (w := 2) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18446744069414584320,7,[4,1,0,3,2],false) := mkSlice (w := 32) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (17361641481138401520,6,[3,5,1,4,0],true) := mkSlice (w := 4) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (93823560602965,6,[5,2,3,1],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (225176545447116,6,[0,5,2,3],false) := mkSlice (w := 2) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (280375465148160,6,[0,1,5,2],false) := mkSlice (w := 8) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (1229782938247303441,6,[4,2,3,5],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (3674993371882992384,6,[4,0,2,5],false) := mkSlice (w := 8) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (3689348813882916864,6,[4,0,2,3],false) := mkSlice (w := 32) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (6148914689804861440,6,[4,1,2,3],false) := mkSlice (w := 32) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (56294136361779,5,[2,5,3,0],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (264913582878960,5,[3,5,1,0],true) := mkSlice (w := 4) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (281470681743360,5,[0,1,2,3],false) := mkSlice (w := 32) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (4919131752989213764,5,[5,4,2,3],false) := mkSlice (w := 2) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (9838263505978427528,5,[4,2,3,5],false) := mkSlice (w := 3) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (14699973487531969536,5,[0,4,5,2],false) := mkSlice (w := 10) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (1224997790627664128,5,[2,4,5],false) := mkSlice (w := 8) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (1229782937960972288,5,[2,3,4],false) := mkSlice (w := 32) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (361700864190383365,4,[5,4,3,1],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (868082074056920076,4,[5,4,0,3],false) := mkSlice (w := 2) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (6148820867675914240,4,[2,3,1,5],true) := mkSlice (w := 16) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (17294086455919964160,4,[5,1,4,0],true) := mkSlice (w := 12) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (17361376567555522560,4,[3,5,1,0],true) := mkSlice (w := 20) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (37529424241186,4,[2,3,5],false) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (56075093029632,4,[2,5,0],false) := mkSlice (w := 8) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (56294136348672,4,[2,3,0],false) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (93823560581120,4,[2,3,1],false) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (150117696964744,4,[2,3,5],false) := mkSlice (w := 3) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (224300372118528,4,[0,5,2],false) := mkSlice (w := 10) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (2449995581255328256,4,[4,2,5],false) := mkSlice (w := 9) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (2459565875921944576,4,[4,2,3],false) := mkSlice (w := 33) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (4919131751843889152,4,[4,2,3],false) := mkSlice (w := 34) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (9799982325021313024,4,[4,2,5],false) := mkSlice (w := 11) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (9838263503687778304,4,[4,2,3],false) := mkSlice (w := 35) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (211930866303168,3,[0,5,3],false) := mkSlice (w := 6) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (263882790727680,3,[5,1,0],true) := mkSlice (w := 12) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (5787125522518507520,3,[3,1,5],true) := mkSlice (w := 20) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (6124895494649937920,3,[2,1,5],true) := mkSlice (w := 24) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (14699749187159851008,3,[0,5,2],false) := mkSlice (w := 26) stop_B s2_B s2_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,9,[5,4,1,2,3],false),(281470681808895,8,[0,1,5,2,3],false),(18374966859414961920,8,[0,4,1,5,2],false),(3689348814741910323,7,[4,0,2,3,5],false),(14757395258967641292,7,[0,4,5,2,3],false),(18446744069414584320,7,[4,1,0,3,2],false),(17361641481138401520,6,[3,5,1,4,0],true),(93823560602965,6,[5,2,3,1],false),(225176545447116,6,[0,5,2,3],false),(280375465148160,6,[0,1,5,2],false),(1229782938247303441,6,[4,2,3,5],false),(3674993371882992384,6,[4,0,2,5],false),(3689348813882916864,6,[4,0,2,3],false),(6148914689804861440,6,[4,1,2,3],false),(56294136361779,5,[2,5,3,0],false),(264913582878960,5,[3,5,1,0],true),(281470681743360,5,[0,1,2,3],false),(4919131752989213764,5,[5,4,2,3],false),(9838263505978427528,5,[4,2,3,5],false),(14699973487531969536,5,[0,4,5,2],false),(1224997790627664128,5,[2,4,5],false),(1229782937960972288,5,[2,3,4],false),(361700864190383365,4,[5,4,3,1],false),(868082074056920076,4,[5,4,0,3],false),(6148820867675914240,4,[2,3,1,5],true),(17294086455919964160,4,[5,1,4,0],true),(17361376567555522560,4,[3,5,1,0],true),(37529424241186,4,[2,3,5],false),(56075093029632,4,[2,5,0],false),(56294136348672,4,[2,3,0],false),(93823560581120,4,[2,3,1],false),(150117696964744,4,[2,3,5],false),(224300372118528,4,[0,5,2],false),(2449995581255328256,4,[4,2,5],false),(2459565875921944576,4,[4,2,3],false),(4919131751843889152,4,[4,2,3],false),(9799982325021313024,4,[4,2,5],false),(9838263503687778304,4,[4,2,3],false),(211930866303168,3,[0,5,3],false),(263882790727680,3,[5,1,0],true),(5787125522518507520,3,[3,1,5],true),(6124895494649937920,3,[2,1,5],true),(14699749187159851008,3,[0,5,2],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(1,[(0,1,3)]),(0,[(1,2,3)]),(0,[(3,2,3)]),(0,[(1,1,2)]),(0,[(0,3,4)]),(0,[(3,3,4)]),(0,[(1,1,3)]),(0,[(3,1,3)]),(0,[(0,0,3)]),(2,[(0,3,4)]),(1,[(0,2,3)]),(0,[(2,0,3)]),(2,[(1,3,4)]),(2,[(3,3,4)]),(2,[(2,3,4)]),(0,[(3,1,4)]),(0,[(0,0,4)]),(1,[(0,2,4)]),(0,[(2,0,4)]),(0,[(2,0,1)]),(5,[(0,3,4)]),(6,[(0,0,1)]),(8,[(0,1,3)]),(5,[(2,3,4)]),(8,[(0,1,2)]),(0,[(1,1,2),(1,1,3)]),(0,[(0,0,2),(1,1,3)]),(12,[(0,2,3)]),(12,[(3,2,3)]),(0,[(3,3,4),(0,3,4)]),(0,[(0,3,4),(1,1,5)]),(1,[(0,3,4),(0,2,5)]),(13,[(0,2,3)]),(0,[(0,0,4),(0,3,5)]),(0,[(0,3,4),(2,0,5)]),(0,[(0,3,4),(1,1,3)]),(0,[(3,1,3),(0,3,4)]),(0,[(2,0,3),(0,3,4)]),(0,[(3,1,4),(0,3,4)]),(0,[(0,3,4),(0,0,4)]),(0,[(0,0,4),(3,3,5)]),(0,[(2,0,1),(0,3,4)]),(0,[(3,3,4),(1,0,5)]),(0,[(3,3,4),(2,0,5)]),(0,[(3,3,4),(1,1,3)]),(0,[(3,1,3),(3,3,4)]),(0,[(3,3,4),(0,0,3)]),(0,[(3,0,3),(3,3,4)]),(0,[(0,0,4),(3,3,4)]),(15,[(0,0,1)]),(1,[(3,0,3)]),(0,[(1,1,3),(0,2,5)]),(0,[(1,1,3),(3,2,5)]),(0,[(1,1,3),(3,1,3)]),(0,[(0,0,3),(1,1,3)]),(2,[(0,3,4),(1,1,4)]),(0,[(2,0,3),(1,1,3)]),(0,[(1,1,3),(3,1,4)]),(0,[(1,1,3),(0,4,5)]),(0,[(0,0,4),(1,1,3)]),(0,[(2,0,4),(1,1,3)]),(0,[(1,1,3),(2,0,1)]),(0,[(1,1,3),(0,0,5)]),(2,[(1,1,4),(0,3,5)]),(2,[(1,1,4),(3,3,5)]),(0,[(3,1,3),(0,0,3)]),(2,[(3,1,4),(0,3,4)]),(0,[(3,1,3),(2,0,3)]),(0,[(3,1,3),(0,0,4)]),(0,[(3,1,3),(2,0,4)]),(0,[(0,0,3),(2,4,5)]),(1,[(0,2,3),(2,4,5)]),(0,[(0,0,3),(1,1,5)]),(0,[(2,0,3),(0,0,3)]),(9,[(0,2,3)]),(0,[(3,1,4),(0,0,3)]),(1,[(0,2,3),(0,2,4)]),(0,[(2,0,3),(1,2,5)]),(0,[(2,0,3),(2,4,5)]),(0,[(3,1,4),(0,0,4)]),(11,[(0,2,3)]),(1,[(0,2,4),(0,3,5)]),(0,[(0,0,4),(1,3,5)]),(11,[(1,2,3)]),(12,[(1,2,3)]),(5,[(3,3,4)]),(0,[(0,0,4),(2,3,5)]),(11,[(2,2,3)]),(12,[(2,2,3)]),(1,[(0,2,4),(2,3,5)]),(11,[(3,2,3)]),(0,[(0,0,4),(1,1,5)]),(0,[(0,0,4),(3,1,5)]),(37,[(1,0,1)]),(0,[(0,0,3),(1,1,2),(1,1,3)]),(0,[(0,0,4),(1,1,2),(1,1,3)]),(21,[(1,0,2)]),(0,[(0,0,4),(1,1,2),(1,1,5)]),(27,[(0,1,2)]),(0,[(0,0,4),(0,3,5),(0,0,2)]),(0,[(0,0,4),(1,3,5),(0,0,2)]),(0,[(0,0,4),(2,3,5),(0,0,2)]),(0,[(0,0,2),(0,0,4),(3,3,6)]),(0,[(0,0,4),(1,3,5),(3,0,2)]),(0,[(0,0,4),(2,3,5),(3,0,2)]),(0,[(0,0,4),(3,3,5),(3,0,2)]),(2,[(2,3,4),(3,3,4)]),(0,[(0,0,4),(0,3,5),(2,0,6)]),(9,[(3,2,3)]),(2,[(3,3,4),(0,3,4)]),(0,[(0,0,4),(2,3,5),(0,3,5)]),(0,[(0,3,4),(2,0,5),(0,0,4)]),(20,[(3,0,2)]),(0,[(3,1,4),(0,3,4),(1,1,3)]),(0,[(0,3,4),(0,0,4),(1,1,3)]),(0,[(3,1,3),(0,3,4),(0,0,4)]),(0,[(0,3,4),(0,0,4),(1,3,6)]),(0,[(0,0,4),(1,3,5),(0,3,5)]),(5,[(1,3,4),(0,3,4)]),(0,[(0,3,4),(0,0,4),(2,3,6)]),(0,[(0,0,4),(2,3,5),(3,3,5)]),(15,[(2,2,3)]),(0,[(3,3,4),(0,0,4),(1,0,5)]),(13,[(3,2,3)]),(0,[(0,0,4),(3,3,4),(2,0,6)]),(0,[(3,3,4),(0,0,4),(1,1,3)]),(0,[(3,1,3),(3,3,4),(0,0,4)]),(0,[(3,3,4),(0,0,4),(1,3,6)]),(0,[(3,3,4),(0,0,4),(2,3,6)]),(1,[(3,0,3),(0,2,4)]),(0,[(0,0,3),(1,1,3),(3,2,6)]),(0,[(0,0,4),(1,1,3),(3,2,6)]),(0,[(3,1,3),(0,0,4),(1,1,3)]),(0,[(3,1,4),(0,0,3),(1,1,3)]),(0,[(3,1,4),(0,0,4),(1,1,3)]),(0,[(0,0,4),(1,1,3),(0,4,6)]),(0,[(0,0,4),(1,1,3),(0,0,6)]),(8,[(0,1,3),(0,1,2)]),(0,[(0,0,4),(0,3,5),(1,1,3)]),(0,[(0,0,4),(3,3,5),(1,1,3)]),(0,[(0,0,4),(3,1,5),(1,1,3)]),(0,[(0,0,4),(1,1,3),(0,5,6)]),(0,[(0,0,4),(1,1,3),(3,5,6)]),(0,[(3,1,3),(0,0,4),(0,3,6)]),(0,[(3,1,3),(0,0,4),(3,3,6)]),(0,[(0,0,4),(1,1,5),(3,1,3)]),(2,[(0,3,4),(1,3,4)]),(13,[(1,2,3)]),(0,[(0,0,3),(0,0,4),(2,3,6)]),(1,[(0,2,3),(0,2,4),(2,3,6)]),(2,[(3,3,4),(1,1,5)]),(13,[(2,2,3)]),(0,[(0,0,4),(1,1,5),(3,1,4)]),(12,[(0,2,3),(1,2,3)]),(11,[(0,2,3),(1,2,3)]),(5,[(3,3,4),(1,0,5)]),(0,[(0,0,4),(2,3,5),(1,1,6)]),(0,[(0,0,4),(3,3,5),(1,1,6)]),(0,[(0,0,4),(3,3,5),(1,3,5)]),(12,[(2,2,3),(1,0,4)]),(0,[(0,0,4),(2,3,5),(2,1,6)]),(0,[(0,0,4),(3,3,5),(1,2,6)]),(0,[(0,0,4),(3,3,5),(2,2,6)]),(12,[(3,2,3),(1,0,4)]),(0,[(0,0,4),(3,3,5),(2,1,6)]),(0,[(0,0,4),(3,3,5),(2,0,6)]),(0,[(0,0,4),(1,1,5),(3,1,5)]),(36,[(1,0,2)]),(37,[(1,0,2)]),(21,[(3,0,1),(1,2,3)]),(8,[(1,0,1),(0,1,3)]),(20,[(0,0,2),(1,0,2)]),(33,[(1,0,1)]),(13,[(0,2,3),(1,2,3)]),(2,[(2,3,4),(3,3,4),(1,1,6)]),(10,[(0,2,3),(0,1,4)]),(11,[(2,2,3),(1,0,4)]),(20,[(0,0,2)]),(10,[(0,2,3),(3,1,4),(2,0,5)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,5,7,12,13,15,16,17,19,20,21,23,24,25,27,28,29,31,36,37,38,39,40,41,42,43,44,48,49,50,51,52,53,54,55,56,57,58,59],[0,1,2,3,6,8,9,10,11,14,18,22,26,30,32,33,34,35,45,46,47,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16,32,128,4096,8192,32768,65536,131072,524288,1048576,2097152,8388608,16777216,33554432,134217728,268435456,536870912,2147483648,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488]
def stop_QM : List Nat := [1,2,4,8,64,256,512,1024,2048,16384,262144,4194304,67108864,1073741824,4294967296,8589934592,17179869184,34359738368,35184372088832,70368744177664,140737488355328,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 222 222 33554431 39 25 33554432 (ofL [1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[12,29,9,6,35,11,8,15,23,10,25,64,42,20,40,33],[18,13,19,30,92,52,39,32,124,28,65,34,27,202,4,22],[132,63,56,70,66,71,53,206,117,199,57,160,136,127,141,60],[75,128,21,38,193,2,41,200,196,129,131,83,1,98,125,151],[76,55,67,49,102,113,150,163,0,24,167,319,440,97,59,51],[114,134,217,47,86,179,189,126,130,222,233,50,78,139,149,306],[504,152,368,36,73,135,153,226,229,234,250,119,225,228,317,329],[337,399,400,408,472,77,111,213,224,236,237,239,247,248,281,303],[311,324,341,395,417,710,14,82,231,238,246,249,254,255,257,261],[262,263,293,302,310,314,338,350,365,370,389,415,443,479,44,54],[180,212,219,223,230,232,235,245,252,275,286,287,291,297,299,318],[322,327,328,333,345,346,371,376,377,378,393,404,409,416,419,423],[709,105,107,240,242,244,251,256,258,259,266,269,270,271,272,273],[274,276,278,282,283,285,289,290,307,308,312,320,326,332,340,352],[353,369,379,381,392,401,414,444,473,474,557,577,587,593,639,708],[16,159,181,227,241,243,253,260,264,267,268,277,279,280,284,294],[295,296,301,304,305,323,325,334,335,339,342]]
def stop_d_3 : List (List Nat) := [[w1,w7,w77,w41],[w1,w295,w5,w8],[w139,w2,w5,w9],[w139,w2,w5,w19],[w252,w7,w15,w3],[w1,w31,w7,w52],[w2,w5,w9,w466],[w0,w91,w5,w87],[w88,w0,w5,w87],[w21,w0,w7,w323],[w14,w6,w464,w8],[w173,w17,w67,w3],[w173,w17,w5,w9],[w141,w7,w2,w318],[w38,w1,w7,w52],[w0,w75,w7,w52],[w17,w7,w52,w28],[w16,w29,w7,w52],[w1,w7,w52,w457],[w338,w0,w7,w52],[w17,w296,w5,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 21 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w1,w128,w7,w15,w3],[w1,w128,w2,w5,w9],[w1,w128,w2,w5,w19],[w21,w0,w7,w2,w115],[w21,w10,w0,w2,w115],[w1,w423,w2,w5,w19],[w0,w91,w5,w32,w8],[w21,w0,w7,w32,w41],[w88,w0,w5,w32,w8],[w0,w1,w7,w76,w41],[w1,w7,w5,w77,w8],[w12,w1,w5,w77,w8],[w1,w2,w5,w77,w41],[w40,w1,w2,w5,w77],[w1,w2,w5,w77,w48],[w1,w7,w15,w3,w77],[w1,w7,w2,w77,w20],[w1,w2,w5,w9,w77],[w10,w1,w2,w77,w20],[w1,w2,w5,w19,w77],[w1,w2,w295,w5,w3],[w58,w1,w2,w5,w77],[w23,w1,w31,w7,w8],[w1,w31,w7,w3,w41],[w1,w31,w7,w67,w3],[w18,w1,w31,w7,w20],[w139,w7,w2,w5,w3],[w139,w2,w5,w15,w3],[w10,w139,w2,w5,w3],[w12,w139,w2,w5,w3],[w31,w2,w5,w68,w9],[w31,w2,w5,w68,w19],[w252,w7,w2,w5,w3],[w31,w7,w151,w15,w3],[w1,w31,w7,w5,w9],[w1,w31,w7,w2,w19],[w26,w1,w31,w2,w3],[w26,w1,w31,w5,w3],[w26,w1,w31,w7,w3],[w26,w1,w31,w15,w3],[w63,w1,w31,w7,w3],[w1,w31,w7,w61,w3],[w31,w17,w2,w5,w9],[w223,w31,w2,w5,w9],[w12,w1,w31,w5,w9],[w10,w1,w31,w2,w19],[w49,w31,w2,w5,w19],[w1,w207,w2,w5,w19],[w78,w27,w2,w5,w9],[w78,w27,w2,w5,w19],[w140,w0,w2,w5,w9],[w140,w0,w2,w5,w19],[w175,w27,w7,w15,w3],[w253,w0,w7,w15,w3],[w0,w27,w1,w7,w52],[w277,w27,w2,w5,w9],[w0,w2,w5,w9,w461],[w0,w2,w5,w459,w87],[w21,w0,w7,w5,w87],[w21,w12,w0,w5,w87],[w0,w99,w91,w5,w3],[w88,w0,w99,w5,w3],[w227,w1,w7,w15,w3],[w0,w1,w91,w5,w9],[w21,w0,w286,w7,w3],[w21,w0,w1,w7,w52],[w1,w2,w5,w9,w455],[w88,w0,w1,w5,w9],[w0,w1,w7,w9,w329],[w38,w1,w11,w5,w9],[w261,w38,w2,w5,w3],[w14,w38,w1,w5,w9],[w38,w1,w2,w5,w9],[w14,w0,w104,w5,w9],[w14,w0,w75,w5,w9],[w14,w16,w5,w53,w8],[w14,w16,w6,w317,w8],[w14,w0,w1,w5,w87],[w14,w269,w1,w5,w9],[w14,w0,w17,w5,w9],[w14,w16,w0,w5,w9],[w17,w11,w5,w9,w28],[w16,w29,w11,w5,w9],[w371,w0,w1,w5,w9],[w0,w1,w22,w5,w9],[w17,w2,w5,w3,w218],[w16,w22,w5,w53,w8],[w14,w0,w1,w22,w9],[w0,w1,w22,w5,w87],[w0,w17,w22,w5,w9],[w16,w0,w22,w5,w9],[w33,w17,w5,w9,w28],[w33,w16,w29,w5,w9],[w0,w1,w434,w5,w9],[w363,w0,w1,w5,w9],[w25,w138,w0,w1,w4],[w1,w7,w5,w166,w8],[w0,w1,w7,w52,w4],[w54,w138,w0,w1,w4],[w23,w131,w14,w0,w1],[w23,w38,w1,w7,w8],[w23,w0,w75,w7,w8],[w23,w138,w0,w1,w4],[w23,w17,w7,w8,w28],[w23,w16,w29,w7,w8],[w17,w7,w3,w41,w28],[w16,w7,w53,w41,w4],[w16,w29,w7,w3,w41],[w1,w7,w53,w41,w28],[w17,w2,w5,w3,w327],[w1,w2,w5,w166,w48],[w17,w2,w5,w3,w315],[w17,w7,w67,w3,w28],[w16,w29,w7,w67,w3],[w173,w0,w1,w67,w3],[w18,w38,w1,w7,w20],[w18,w0,w75,w7,w20],[w18,w17,w7,w20,w28],[w18,w16,w29,w7,w20],[w47,w1,w13,w5,w9],[w179,w1,w13,w5,w9],[w1,w13,w5,w9,w114],[w30,w1,w5,w9,w114],[w179,w1,w7,w5,w9],[w0,w230,w7,w5,w9],[w26,w179,w1,w5,w3],[w26,w0,w230,w5,w3],[w0,w1,w231,w52,w4],[w1,w289,w7,w15,w3],[w0,w1,w7,w323,w4],[w17,w7,w5,w9,w28],[w16,w29,w7,w5,w9],[w173,w0,w1,w5,w9],[w38,w1,w7,w5,w9],[w0,w75,w7,w5,w9],[w1,w7,w5,w9,w114],[w193,w0,w7,w5,w9],[w17,w7,w2,w19,w28],[w16,w29,w7,w2,w19],[w1,w7,w2,w166,w20],[w14,w0,w1,w52,w4],[w173,w149,w2,w5,w3],[w38,w149,w7,w15,w3],[w141,w275,w7,w2,w3],[w141,w38,w7,w15,w3],[w38,w1,w7,w2,w318],[w26,w38,w1,w5,w3],[w26,w38,w1,w7,w3],[w26,w0,w75,w5,w3],[w26,w0,w75,w7,w3],[w14,w0,w1,w5,w52],[w38,w17,w7,w15,w3],[w16,w38,w7,w15,w3],[w14,w0,w1,w7,w52],[w26,w17,w2,w3,w28],[w26,w16,w29,w2,w3],[w26,w17,w5,w3,w28],[w26,w16,w29,w5,w3],[w0,w17,w7,w52,w4],[w16,w0,w7,w52,w4],[w0,w1,w7,w52,w28],[w29,w0,w1,w7,w52],[w0,w1,w7,w452,w52],[w69,w0,w1,w7,w52],[w26,w17,w7,w3,w28],[w26,w16,w29,w7,w3],[w26,w17,w15,w3,w28],[w26,w16,w29,w15,w3],[w63,w17,w7,w3,w28],[w63,w16,w29,w7,w3],[w17,w7,w61,w3,w28],[w16,w29,w7,w61,w3],[w1,w2,w5,w9,w465],[w45,w1,w22,w5,w9],[w178,w1,w22,w5,w9],[w0,w49,w22,w5,w9],[w0,w110,w22,w5,w9],[w0,w1,w22,w5,w52],[w0,w1,w294,w22,w5],[w12,w17,w5,w9,w28],[w12,w16,w29,w5,w9],[w0,w1,w296,w5,w9],[w12,w1,w5,w9,w114],[w193,w12,w0,w5,w9],[w362,w0,w1,w5,w9],[w1,w2,w5,w9,w166],[w17,w2,w5,w9,w114],[w341,w0,w2,w5,w9],[w16,w2,w5,w9,w114],[w2,w5,w9,w114,w467],[w336,w2,w5,w9,w114],[w0,w404,w2,w5,w9],[w10,w17,w2,w19,w28],[w10,w16,w29,w2,w19],[w161,w2,w5,w19,w28],[w174,w143,w2,w5,w19],[w385,w143,w2,w5,w3],[w226,w29,w2,w5,w19],[w49,w207,w2,w5,w19],[w17,w2,w300,w5,w19],[w16,w143,w2,w5,w19],[w1,w2,w5,w19,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 21) (nx := stop_x_3) (decHints stop_P 64 [2242263854293843487,3115879551514829310,18171764999871861748,4545254896575233986,2592032429727224829,8057776941994988095,2301887772663731449,8010702945810109695,17581560312476186363,17910539733369683535,43058589119434651]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 202 = stop_d_4.length := by decide +kernel
def stop_d_5 : List (List Nat) := [[w109,w1,w2,w5,w9,w4],[w0,w1,w2,w134,w5,w9],[w1,w128,w7,w2,w5,w3],[w1,w128,w2,w5,w15,w3],[w10,w1,w128,w2,w5,w3],[w12,w1,w128,w2,w5,w3],[w0,w1,w89,w7,w15,w3],[w0,w1,w89,w2,w5,w9],[w0,w1,w89,w2,w5,w19],[w21,w0,w111,w2,w5,w115],[w21,w0,w2,w5,w115],[w21,w0,w111,w7,w2,w3],[w21,w10,w0,w111,w2,w3],[w46,w0,w91,w2,w5,w3],[w21,w46,w0,w7,w15,w3],[w21,w46,w0,w2,w5,w9],[w88,w46,w0,w2,w5,w3],[w21,w46,w0,w2,w5,w19],[w21,w0,w2,w5,w6,w115],[w0,w1,w7,w2,w115,w4],[w10,w0,w1,w2,w115,w4],[w0,w1,w284,w2,w5,w9],[w21,w50,w0,w2,w5,w9],[w0,w1,w284,w2,w5,w19],[w21,w50,w0,w2,w5,w19],[w0,w2,w5,w32,w167,w8],[w21,w0,w7,w5,w32,w8],[w21,w12,w0,w5,w32,w8],[w21,w0,w2,w5,w32,w41],[w21,w40,w0,w2,w5,w32],[w0,w91,w2,w5,w3,w32],[w21,w0,w2,w5,w32,w48],[w21,w0,w7,w15,w3,w32],[w21,w0,w7,w2,w32,w20],[w21,w0,w2,w5,w9,w32],[w21,w10,w0,w2,w32,w20],[w88,w0,w2,w5,w3,w32],[w21,w0,w2,w5,w19,w32],[w21,w58,w0,w2,w5,w32],[w14,w0,w1,w5,w32,w8],[w0,w1,w22,w5,w32,w8],[w0,w1,w7,w32,w41,w4],[w0,w1,w7,w5,w76,w8],[w12,w0,w1,w5,w76,w8],[w0,w1,w2,w5,w76,w41],[w40,w0,w1,w2,w5,w76],[w1,w2,w5,w77,w8],[w0,w1,w2,w5,w76,w48],[w0,w1,w7,w15,w3,w76],[w0,w1,w7,w2,w76,w20],[w1,w7,w2,w5,w3,w77],[w1,w2,w5,w15,w3,w77],[w0,w1,w2,w5,w9,w76],[w10,w0,w1,w2,w76,w20],[w10,w1,w2,w5,w3,w77],[w0,w1,w2,w5,w19,w76],[w12,w1,w2,w5,w3,w77],[w58,w0,w1,w2,w5,w76],[w1,w2,w5,w77,w20],[w18,w1,w31,w2,w5,w8],[w1,w31,w7,w5,w3,w8],[w12,w1,w31,w5,w3,w8],[w23,w1,w31,w2,w5,w8],[w1,w31,w2,w62,w5,w3],[w1,w31,w2,w5,w3,w41],[w105,w1,w31,w2,w5,w3],[w40,w1,w31,w2,w5,w3],[w54,w1,w31,w2,w5,w3],[w1,w31,w2,w5,w67,w3],[w65,w1,w31,w2,w5,w3],[w1,w31,w2,w107,w5,w3],[w18,w1,w31,w7,w5,w3],[w18,w12,w1,w31,w5,w3],[w18,w1,w31,w2,w5,w20],[w139,w2,w5,w3],[w31,w7,w2,w5,w68,w3],[w31,w2,w5,w68,w15,w3],[w10,w31,w2,w5,w68,w3],[w12,w31,w2,w5,w68,w3],[w31,w7,w2,w151,w5,w3],[w10,w1,w31,w7,w5,w3],[w12,w1,w31,w7,w2,w3],[w1,w31,w2,w5,w3,w48],[w1,w31,w7,w2,w15,w3],[w1,w31,w7,w5,w15,w3],[w1,w31,w7,w15,w3],[w1,w31,w7,w2,w3,w20],[w23,w1,w31,w7,w2,w3],[w10,w1,w31,w2,w15,w3],[w12,w1,w31,w5,w15,w3],[w63,w1,w31,w2,w5,w3],[w10,w1,w31,w2,w5,w9],[w1,w31,w2,w5,w3,w9],[w1,w31,w2,w5,w9],[w10,w1,w31,w2,w5,w85],[w10,w12,w1,w31,w2,w3],[w10,w12,w1,w31,w5,w3],[w10,w1,w31,w2,w3,w20],[w23,w10,w1,w31,w2,w3],[w12,w49,w31,w2,w5,w3],[w12,w1,w207,w2,w5,w3],[w12,w1,w31,w2,w5,w19],[w1,w31,w2,w5,w3,w19],[w1,w31,w2,w5,w19],[w12,w1,w31,w2,w84,w5],[w1,w31,w79,w2,w5,w3],[w58,w1,w31,w2,w5,w3],[w23,w1,w31,w2,w5,w20],[w1,w31,w2,w61,w5,w3],[w1,w31,w57,w2,w5,w3],[w23,w0,w27,w1,w7,w8],[w0,w27,w1,w7,w3,w41],[w0,w27,w1,w7,w67,w3],[w18,w0,w27,w1,w7,w20],[w78,w27,w7,w2,w5,w3],[w78,w27,w2,w5,w15,w3],[w10,w78,w27,w2,w5,w3],[w12,w78,w27,w2,w5,w3],[w140,w0,w7,w2,w5,w3],[w140,w0,w2,w5,w15,w3],[w10,w140,w0,w2,w5,w3],[w12,w140,w0,w2,w5,w3],[w0,w27,w2,w5,w68,w9],[w0,w27,w2,w5,w68,w19],[w0,w1,w7,w212,w15,w3],[w175,w27,w7,w2,w5,w3],[w253,w0,w7,w2,w5,w3],[w0,w27,w7,w151,w15,w3],[w0,w27,w1,w7,w5,w9],[w0,w27,w1,w7,w2,w19],[w26,w0,w27,w1,w2,w3],[w26,w0,w27,w1,w5,w3],[w26,w0,w27,w1,w7,w3],[w26,w0,w27,w1,w15,w3],[w63,w0,w27,w1,w7,w3],[w0,w27,w1,w7,w61,w3],[w0,w1,w31,w2,w5,w9],[w0,w27,w17,w2,w5,w9],[w381,w0,w1,w2,w5,w9],[w223,w0,w27,w2,w5,w9],[w12,w0,w27,w1,w5,w9],[w10,w0,w27,w1,w2,w19],[w45,w27,w1,w2,w5,w19],[w0,w1,w133,w2,w5,w19],[w0,w27,w49,w2,w5,w19],[w0,w1,w2,w5,w446,w19],[w0,w1,w91,w5,w3,w8],[w21,w23,w0,w1,w7,w8],[w21,w0,w1,w7,w3,w41],[w88,w0,w1,w5,w3,w8],[w334,w0,w1,w2,w5,w3],[w342,w0,w1,w2,w5,w3],[w21,w0,w1,w7,w67,w3],[w18,w0,w1,w91,w5,w3],[w21,w18,w0,w1,w7,w20],[w18,w88,w0,w1,w5,w3],[w176,w1,w7,w2,w5,w3],[w176,w1,w2,w5,w15,w3],[w10,w176,w1,w2,w5,w3],[w12,w176,w1,w2,w5,w3],[w21,w0,w99,w2,w5,w87],[w21,w0,w2,w5,w87],[w21,w0,w99,w7,w5,w3],[w21,w12,w0,w99,w5,w3],[w74,w0,w91,w2,w5,w3],[w21,w74,w0,w7,w15,w3],[w21,w74,w0,w2,w5,w9],[w88,w74,w0,w2,w5,w3],[w21,w74,w0,w2,w5,w19],[w227,w1,w7,w2,w5,w3],[w157,w0,w91,w2,w5,w3],[w10,w0,w1,w91,w5,w3],[w0,w1,w7,w91,w15,w3],[w227,w1,w91,w2,w5,w3],[w0,w1,w91,w5,w15,w3],[w21,w157,w0,w7,w15,w3],[w21,w0,w1,w7,w5,w9],[w21,w0,w1,w7,w2,w19],[w21,w26,w0,w1,w2,w3],[w21,w26,w0,w1,w5,w3],[w21,w199,w0,w7,w15,w3],[w21,w26,w0,w1,w7,w3],[w21,w26,w0,w1,w15,w3],[w21,w63,w0,w1,w7,w3],[w21,w0,w1,w7,w61,w3],[w88,w0,w1,w5,w15,w3],[w21,w0,w204,w2,w5,w9],[w0,w400,w1,w2,w5,w9],[w0,w1,w2,w5,w450,w9],[w21,w0,w17,w2,w5,w9],[w21,w0,w2,w5,w9,w321],[w21,w12,w0,w1,w5,w9],[w21,w10,w0,w1,w2,w19],[w10,w88,w0,w1,w5,w3],[w88,w45,w1,w2,w5,w3],[w88,w0,w49,w2,w5,w3],[w88,w0,w1,w2,w5,w19],[w88,w0,w1,w2,w84,w5],[w21,w45,w1,w2,w5,w19],[w21,w0,w49,w2,w5,w19],[w21,w0,w2,w5,w19,w322],[w14,w0,w17,w2,w22,w3],[w14,w16,w0,w2,w22,w3],[w17,w2,w5,w3,w56,w28],[w16,w2,w5,w53,w56,w4],[w16,w29,w2,w5,w3,w56],[w0,w17,w2,w5,w3,w95],[w16,w0,w2,w5,w3,w95],[w0,w1,w2,w5,w95,w20],[w70,w17,w2,w5,w3,w28],[w70,w16,w29,w2,w5,w3],[w26,w0,w1,w11,w3,w4],[w0,w1,w7,w9,w154,w4],[w25,w0,w1,w7,w9,w4],[w35,w0,w1,w6,w9,w4],[w14,w0,w1,w6,w9,w4],[w0,w1,w7,w9,w471,w4],[w106,w0,w1,w7,w9,w4],[w0,w1,w7,w5,w9,w4],[w39,w0,w1,w7,w9,w4],[w0,w1,w7,w135,w8,w4],[w25,w36,w1,w7,w8,w4],[w25,w0,w55,w7,w8,w4],[w25,w43,w0,w7,w8,w4],[w25,w131,w0,w1,w7,w4],[w25,w0,w17,w7,w8,w4],[w25,w16,w0,w7,w8,w4],[w25,w148,w1,w7,w8,w4],[w0,w1,w11,w5,w9,w190],[w10,w38,w1,w11,w5,w3],[w14,w0,w1,w11,w5,w9],[w14,w38,w149,w2,w5,w3],[w261,w38,w2,w6,w3,w4],[w14,w141,w276,w2,w3,w4],[w14,w141,w38,w2,w5,w3],[w10,w14,w38,w1,w5,w3],[w10,w38,w1,w2,w5,w3],[w14,w0,w149,w2,w5,w3],[w14,w260,w0,w2,w5,w3],[w10,w14,w0,w104,w5,w3],[w10,w14,w0,w75,w5,w3],[w14,w0,w17,w2,w19,w4],[w14,w16,w0,w2,w19,w4],[w25,w14,w0,w17,w8,w4],[w14,w0,w17,w5,w3,w8],[w14,w16,w6,w53,w8,w4],[w25,w14,w16,w0,w8,w4],[w14,w16,w0,w5,w3,w8],[w14,w0,w1,w5,w53,w8],[w14,w0,w1,w6,w317,w8],[w23,w14,w0,w1,w8,w4],[w34,w14,w0,w1,w5,w8],[w23,w14,w0,w1,w5,w8],[w40,w14,w0,w1,w5,w3],[w18,w14,w0,w17,w5,w3],[w18,w14,w16,w0,w5,w3],[w18,w14,w0,w1,w20,w4],[w65,w14,w0,w1,w5,w3],[w18,w14,w0,w1,w5,w20],[w14,w0,w1,w5,w9,w4],[w14,w78,w1,w2,w5,w3],[w14,w0,w99,w1,w5,w3],[w14,w0,w17,w5,w15,w3],[w14,w16,w0,w5,w15,w3],[w14,w0,w1,w2,w5,w9],[w10,w14,w0,w1,w5,w9],[w14,w0,w1,w5,w3,w9],[w14,w0,w1,w5,w9],[w10,w14,w0,w1,w5,w85],[w10,w14,w269,w1,w5,w3],[w10,w14,w0,w17,w5,w3],[w10,w14,w16,w0,w5,w3],[w14,w0,w1,w57,w5,w3],[w0,w1,w11,w5,w87,w4],[w0,w1,w11,w112,w9,w4],[w10,w0,w1,w11,w19,w4],[w0,w17,w11,w5,w9,w4],[w16,w0,w11,w5,w9,w4],[w0,w1,w11,w5,w9,w28],[w29,w0,w1,w11,w5,w9],[w0,w27,w1,w11,w5,w9],[w21,w0,w1,w11,w5,w9],[w12,w0,w1,w5,w9,w4],[w69,w0,w1,w11,w5,w9],[w17,w2,w5,w3,w86,w28],[w16,w29,w2,w5,w3,w86],[w0,w17,w2,w5,w3,w123],[w16,w0,w2,w5,w3,w123],[w17,w2,w6,w3,w218,w4],[w96,w17,w2,w5,w3,w28],[w96,w16,w29,w2,w5,w3],[w0,w1,w2,w5,w3,w218],[w33,w0,w1,w22,w5,w9],[w264,w1,w2,w22,w5,w3],[w0,w17,w22,w5,w3,w8],[w16,w22,w6,w53,w8,w4],[w16,w0,w22,w5,w3,w8],[w0,w1,w22,w5,w53,w8],[w124,w0,w1,w7,w8,w4],[w124,w0,w1,w22,w5,w8],[w34,w0,w1,w22,w5,w8],[w23,w0,w1,w22,w5,w8],[w40,w0,w1,w22,w5,w3],[w18,w0,w17,w22,w5,w3],[w18,w16,w0,w22,w5,w3],[w65,w0,w1,w22,w5,w3],[w18,w0,w1,w22,w5,w20],[w0,w1,w7,w22,w9,w4],[w10,w14,w0,w1,w22,w3],[w0,w1,w22,w5,w9,w4],[w78,w1,w2,w22,w5,w3],[w0,w99,w1,w22,w5,w3],[w0,w17,w22,w5,w15,w3],[w16,w0,w22,w5,w15,w3],[w0,w1,w2,w22,w5,w9],[w10,w0,w1,w22,w5,w9],[w0,w1,w22,w5,w3,w9],[w0,w1,w22,w5,w9],[w10,w0,w1,w22,w5,w85],[w10,w0,w17,w22,w5,w3],[w10,w16,w0,w22,w5,w3],[w0,w1,w57,w22,w5,w3],[w23,w40,w33,w0,w1,w4],[w33,w0,w1,w5,w87,w4],[w251,w0,w1,w5,w9,w4],[w33,w0,w17,w5,w9,w4],[w33,w16,w0,w5,w9,w4],[w33,w0,w1,w5,w9,w28],[w33,w29,w0,w1,w5,w9],[w33,w0,w27,w1,w5,w9],[w21,w33,w0,w1,w5,w9],[w69,w33,w0,w1,w5,w9],[w142,w36,w2,w5,w3,w37],[w156,w36,w2,w5,w3,w37],[w23,w36,w1,w7,w8,w4],[w36,w1,w2,w5,w9,w4],[w23,w0,w55,w7,w8,w4],[w23,w43,w0,w7,w8,w4],[w43,w0,w2,w5,w9,w4],[w0,w278,w2,w5,w3,w37],[w25,w131,w0,w1,w13,w4],[w35,w16,w6,w53,w8,w4],[w106,w0,w1,w7,w8,w4],[w16,w42,w6,w53,w8,w4],[w25,w0,w1,w7,w41,w4],[w25,w40,w12,w0,w1,w4],[w138,w0,w1,w6,w3,w4],[w0,w1,w7,w5,w95,w8],[w54,w14,w0,w1,w5,w8],[w54,w0,w1,w7,w41,w4],[w131,w14,w0,w1,w5,w3],[w23,w131,w0,w1,w7,w4],[w38,w1,w7,w5,w3,w8],[w0,w75,w7,w5,w3,w8],[w23,w14,w0,w1,w7,w8],[w23,w0,w1,w7,w41,w4],[w23,w0,w1,w7,w9,w4],[w23,w0,w17,w7,w8,w4],[w23,w16,w0,w7,w8,w4],[w23,w148,w1,w7,w8,w4],[w23,w0,w1,w7,w8,w28],[w23,w29,w0,w1,w7,w8],[w23,w0,w1,w7,w37,w8],[w69,w23,w0,w1,w7,w8],[w138,w0,w1,w5,w3,w4],[w0,w17,w7,w3,w41,w4],[w16,w0,w7,w3,w41,w4],[w0,w1,w7,w53,w41,w4],[w0,w1,w7,w3,w41,w28],[w29,w0,w1,w7,w3,w41],[w138,w0,w1,w7,w3,w4],[w34,w0,w1,w7,w41,w4],[w0,w1,w2,w5,w9,w37],[w23,w40,w12,w0,w1,w4],[w23,w40,w0,w1,w2,w37],[w405,w1,w2,w62,w5,w3],[w0,w410,w2,w62,w5,w3],[w17,w2,w5,w3,w41,w28],[w16,w2,w5,w53,w41,w4],[w16,w29,w2,w5,w3,w41],[w1,w2,w5,w53,w41,w28],[w105,w17,w2,w5,w3,w28],[w105,w16,w29,w2,w5,w3],[w0,w1,w2,w5,w3,w327],[w17,w2,w93,w5,w3,w28],[w16,w29,w2,w93,w5,w3],[w0,w1,w57,w5,w3,w95],[w0,w1,w2,w5,w95,w48],[w54,w1,w2,w5,w3,w166],[w337,w54,w0,w2,w5,w3],[w54,w17,w2,w5,w3,w28],[w54,w16,w29,w2,w5,w3],[w0,w1,w2,w5,w3,w315],[w17,w2,w5,w67,w3,w28],[w0,w17,w7,w67,w3,w4],[w16,w29,w2,w5,w67,w3],[w16,w0,w7,w67,w3,w4],[w0,w1,w7,w67,w3,w28],[w29,w0,w1,w7,w67,w3],[w249,w0,w1,w5,w3,w4],[w249,w0,w1,w7,w3,w4],[w0,w1,w79,w5,w9,w4],[w65,w17,w2,w5,w3,w28],[w65,w16,w29,w2,w5,w3],[w17,w2,w107,w5,w3,w28],[w16,w29,w2,w107,w5,w3],[w18,w14,w0,w1,w5,w48],[w18,w38,w1,w7,w5,w3],[w18,w0,w75,w7,w5,w3],[w18,w14,w0,w1,w7,w20],[w18,w0,w17,w7,w20,w4],[w18,w16,w0,w7,w20,w4],[w18,w0,w1,w7,w20,w28],[w18,w29,w0,w1,w7,w20],[w26,w0,w1,w13,w3,w4],[w35,w0,w1,w5,w9,w4],[w10,w47,w1,w13,w5,w3],[w30,w0,w1,w13,w5,w9],[w39,w0,w1,w13,w5,w9],[w10,w0,w1,w13,w19,w4],[w0,w1,w13,w5,w152,w9],[w0,w17,w13,w5,w9,w4],[w29,w0,w1,w13,w5,w9],[w0,w1,w13,w5,w129,w9],[w30,w47,w1,w5,w9,w4],[w47,w1,w2,w5,w9,w4],[w30,w0,w71,w5,w9,w4],[w0,w71,w2,w5,w9,w4],[w0,w1,w42,w5,w9,w4],[w39,w30,w0,w1,w5,w9],[w197,w0,w1,w6,w9,w4],[w0,w1,w42,w6,w9,w4],[w197,w0,w1,w5,w9,w4],[w30,w397,w1,w5,w9,w4],[w30,w0,w17,w5,w9,w4],[w30,w29,w0,w1,w5,w9],[w30,w0,w1,w5,w129,w9],[w25,w10,w58,w0,w1,w4],[w21,w0,w2,w5,w6,w87],[w39,w0,w1,w7,w5,w9],[w35,w38,w1,w2,w5,w3],[w39,w26,w0,w1,w5,w3],[w0,w1,w7,w6,w52,w4],[w26,w0,w1,w112,w3,w4],[w26,w0,w1,w231,w3,w4],[w26,w0,w1,w6,w52,w4],[w26,w0,w1,w232,w6,w4],[w26,w0,w17,w6,w3,w4],[w26,w16,w0,w6,w3,w4],[w26,w0,w1,w5,w3,w4],[w39,w26,w0,w1,w3,w4],[w12,w0,w1,w51,w9,w4],[w26,w0,w1,w51,w3,w4],[w26,w0,w1,w6,w9,w4],[w1,w31,w2,w5,w6,w9],[w0,w1,w22,w5,w6,w9],[w0,w1,w22,w6,w9,w4],[w26,w0,w1,w6,w85,w4],[w26,w45,w1,w6,w3,w4],[w26,w178,w1,w6,w3,w4],[w26,w0,w49,w6,w3,w4],[w26,w0,w110,w6,w3,w4],[w26,w0,w1,w42,w3,w4],[w26,w0,w1,w6,w19,w4],[w26,w0,w1,w84,w6,w4],[w10,w0,w1,w42,w19,w4],[w265,w1,w2,w5,w19,w4],[w1,w31,w2,w5,w6,w19],[w0,w1,w2,w5,w453,w4],[w179,w1,w2,w5,w19,w4],[w0,w414,w2,w5,w19,w4],[w179,w1,w2,w5,w19],[w0,w230,w2,w5,w19],[w78,w1,w7,w15,w3,w4],[w78,w1,w2,w5,w9,w4],[w78,w1,w2,w5,w19,w4],[w0,w1,w182,w5,w9,w4],[w196,w0,w1,w5,w9,w4],[w0,w1,w7,w5,w87,w4],[w12,w0,w1,w5,w87,w4],[w0,w1,w2,w5,w458,w87],[w14,w175,w1,w2,w5,w3],[w175,w1,w7,w15,w3,w4],[w1,w289,w7,w2,w5,w3],[w0,w1,w206,w7,w15,w3],[w0,w1,w286,w7,w3,w4],[w0,w1,w7,w15,w9,w4],[w12,w0,w1,w7,w9,w4],[w26,w0,w1,w7,w3,w4],[w10,w0,w1,w7,w19,w4],[w0,w1,w7,w9,w20,w4],[w0,w17,w7,w5,w9,w4],[w16,w0,w7,w5,w9,w4],[w0,w1,w7,w5,w9,w28],[w29,w0,w1,w7,w5,w9],[w14,w0,w1,w7,w5,w9],[w0,w1,w7,w9,w41,w4],[w0,w1,w7,w5,w129,w9],[w69,w0,w1,w7,w5,w9],[w10,w38,w1,w7,w5,w3],[w10,w0,w75,w7,w5,w3],[w0,w17,w7,w2,w19,w4],[w16,w0,w7,w2,w19,w4],[w0,w1,w7,w2,w19,w28],[w29,w0,w1,w7,w2,w19],[w12,w17,w7,w2,w3,w28],[w12,w16,w29,w7,w2,w3],[w38,w1,w2,w5,w3,w48],[w0,w75,w2,w5,w3,w48],[w63,w0,w1,w7,w48,w4],[w335,w0,w1,w7,w3,w4],[w17,w2,w5,w3,w48,w28],[w16,w2,w5,w53,w48,w4],[w16,w29,w2,w5,w3,w48],[w1,w2,w5,w53,w48,w28],[w0,w1,w7,w57,w20,w4],[w1,w7,w2,w5,w3,w166],[w0,w1,w7,w2,w95,w20],[w54,w38,w1,w2,w5,w3],[w54,w0,w75,w2,w5,w3],[w0,w1,w7,w447,w3,w4],[w38,w1,w7,w15,w3,w4],[w0,w104,w7,w15,w3,w4],[w26,w14,w0,w1,w3,w4],[w38,w104,w7,w2,w5,w3],[w38,w75,w7,w2,w5,w3],[w38,w149,w7,w2,w5,w3],[w141,w38,w7,w2,w5,w3],[w275,w38,w1,w7,w2,w3],[w354,w38,w1,w7,w2,w3],[w38,w1,w7,w5,w15,w3],[w38,w1,w7,w15,w3],[w38,w1,w7,w2,w3,w20],[w23,w38,w1,w7,w2,w3],[w0,w75,w7,w5,w15,w3],[w0,w75,w7,w15,w3],[w0,w75,w7,w2,w3,w20],[w23,w0,w75,w7,w2,w3],[w26,w14,w0,w1,w5,w3],[w0,w38,w1,w7,w15,w3],[w14,w0,w17,w7,w15,w3],[w14,w16,w0,w7,w15,w3],[w26,w14,w0,w1,w7,w3],[w0,w1,w2,w5,w52,w4],[w0,w1,w7,w2,w52,w4],[w26,w0,w1,w2,w52,w4],[w26,w0,w17,w2,w3,w4],[w26,w16,w0,w2,w3,w4],[w26,w0,w1,w2,w3,w28],[w26,w29,w0,w1,w2,w3],[w0,w1,w7,w5,w52,w4],[w26,w0,w1,w5,w52,w4],[w26,w0,w1,w232,w5,w4],[w26,w0,w17,w5,w3,w4],[w26,w16,w0,w5,w3,w4],[w26,w0,w1,w5,w3,w28],[w26,w29,w0,w1,w5,w3],[w63,w0,w1,w7,w20,w4],[w0,w1,w7,w15,w52,w4],[w26,w0,w1,w7,w52,w4],[w0,w1,w7,w3,w52,w4],[w0,w1,w7,w52,w4],[w26,w0,w1,w7,w232,w4],[w26,w0,w17,w7,w3,w4],[w26,w16,w0,w7,w3,w4],[w26,w0,w1,w7,w3,w28],[w26,w29,w0,w1,w7,w3],[w26,w0,w1,w15,w52,w4],[w26,w0,w17,w15,w3,w4],[w26,w16,w0,w15,w3,w4],[w26,w0,w1,w15,w3,w28],[w26,w29,w0,w1,w15,w3],[w26,w0,w1,w186,w3,w4],[w63,w0,w17,w7,w3,w4],[w63,w16,w0,w7,w3,w4],[w63,w0,w1,w7,w3,w28],[w63,w29,w0,w1,w7,w3],[w17,w7,w2,w3,w20,w28],[w16,w7,w2,w53,w20,w4],[w16,w29,w7,w2,w3,w20],[w1,w7,w2,w53,w20,w28],[w138,w0,w1,w3,w20,w4],[w0,w17,w7,w61,w3,w4],[w16,w0,w7,w61,w3,w4],[w0,w1,w7,w61,w3,w28],[w29,w0,w1,w7,w61,w3],[w351,w0,w1,w7,w3,w4],[w23,w17,w7,w2,w3,w28],[w23,w16,w29,w7,w2,w3],[w10,w17,w2,w15,w3,w28],[w10,w16,w29,w2,w15,w3],[w63,w17,w2,w5,w3,w28],[w63,w16,w29,w2,w5,w3],[w274,w1,w2,w5,w9,w4],[w26,w0,w1,w2,w9,w4],[w10,w0,w1,w2,w52,w4],[w26,w0,w1,w5,w9,w4],[w10,w1,w2,w5,w9,w114],[w193,w10,w0,w2,w5,w9],[w58,w0,w1,w5,w9,w4],[w0,w1,w2,w5,w9,w460],[w277,w1,w2,w5,w9,w4],[w0,w1,w412,w2,w5,w9],[w45,w1,w2,w5,w9,w4],[w0,w49,w2,w5,w9,w4],[w12,w45,w1,w5,w9,w4],[w12,w178,w1,w5,w9,w4],[w12,w0,w49,w5,w9,w4],[w12,w0,w110,w5,w9,w4],[w12,w0,w1,w5,w52,w4],[w12,w0,w1,w294,w5,w4],[w12,w0,w1,w22,w5,w9],[w12,w0,w17,w5,w9,w4],[w12,w16,w0,w5,w9,w4],[w12,w0,w1,w5,w9,w28],[w12,w29,w0,w1,w5,w9],[w12,w0,w1,w5,w129,w9],[w69,w12,w0,w1,w5,w9],[w0,w1,w2,w5,w9,w95],[w267,w1,w2,w5,w9,w4],[w382,w0,w2,w5,w9,w4],[w1,w2,w5,w9,w114,w4],[w0,w2,w5,w9,w462,w4],[w0,w17,w2,w5,w129,w9],[w16,w0,w2,w5,w129,w9],[w0,w1,w2,w5,w9,w114],[w1,w2,w5,w9,w114],[w193,w0,w2,w5,w9],[w0,w401,w1,w2,w5,w9],[w69,w0,w17,w2,w5,w9],[w26,w0,w1,w5,w85,w4],[w10,w0,w17,w2,w19,w4],[w10,w16,w0,w2,w19,w4],[w10,w0,w1,w2,w19,w28],[w10,w29,w0,w1,w2,w19],[w26,w45,w1,w5,w3,w4],[w26,w178,w1,w5,w3,w4],[w26,w0,w49,w5,w3,w4],[w26,w0,w110,w5,w3,w4],[w26,w0,w1,w5,w19,w4],[w26,w0,w1,w84,w5,w4],[w26,w0,w1,w22,w5,w3],[w10,w45,w1,w22,w5,w3],[w10,w0,w49,w22,w5,w3],[w10,w0,w110,w22,w5,w3],[w10,w0,w1,w22,w5,w19],[w10,w0,w1,w84,w22,w5],[w10,w178,w1,w22,w5,w3],[w23,w10,w58,w0,w1,w4],[w10,w17,w2,w3,w20,w28],[w10,w16,w2,w53,w20,w4],[w10,w16,w29,w2,w3,w20],[w10,w1,w2,w53,w20,w28],[w23,w10,w17,w2,w3,w28],[w23,w10,w16,w29,w2,w3],[w45,w161,w2,w5,w19,w4],[w174,w45,w2,w5,w19,w4],[w143,w45,w1,w2,w5,w19],[w45,w161,w2,w22,w5,w3],[w174,w45,w2,w22,w5,w3],[w12,w174,w143,w2,w5,w3],[w0,w161,w2,w5,w19,w4],[w226,w0,w2,w5,w19,w4],[w0,w49,w2,w5,w19,w28],[w29,w0,w49,w2,w5,w19],[w0,w133,w49,w2,w5,w19],[w0,w161,w2,w22,w5,w3],[w226,w0,w2,w22,w5,w3],[w12,w49,w207,w2,w5,w3],[w0,w17,w2,w22,w5,w19],[w16,w0,w2,w22,w5,w19],[w0,w1,w2,w300,w5,w19],[w143,w0,w1,w2,w5,w19],[w0,w1,w57,w5,w19,w4],[w0,w1,w2,w5,w19,w463],[w0,w17,w2,w84,w22,w5],[w16,w0,w2,w84,w22,w5],[w368,w0,w1,w5,w3,w4],[w17,w79,w2,w5,w3,w28],[w16,w29,w79,w2,w5,w3],[w58,w0,w1,w57,w5,w4],[w58,w17,w2,w5,w3,w28],[w58,w16,w2,w5,w53,w4],[w58,w16,w29,w2,w5,w3],[w58,w1,w2,w5,w53,w28],[w0,w1,w428,w5,w3,w4],[w17,w2,w61,w5,w3,w28],[w16,w29,w2,w61,w5,w3],[w0,w1,w57,w5,w3,w123],[w17,w57,w2,w5,w3,w28],[w16,w29,w57,w2,w5,w3],[w370,w0,w1,w181,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 202) (nx := stop_x_4) (decHints stop_P 914 [12987685326421095604,4577625481403429556,14728730588987912637,14047078819248937755,13312489849024148656,950006014469619480,17425268286592849073,2112090357156213142,1286744290229419807,2098099059332813085,16425140418372316945,4545492112649813823,3455384957180919582,9867673724144078622,17436124944293513663,10368677486882958321,10304548019122463480,4612997678921533178,1444743658909135915,14029843326716281900,16435038846392946460,16418875140086899961,17506009554451440885,99001065205711540,17536978520026972767,6907797310329052632,17681069414961380818,15050371305853185812,3232445446072131341,18198923077528767855,17941936209224740088,5494387128301207569,11514855371875232587,13545919959592298224,16086044504904392652,1612020659768839632,5698460146636328748,4950849057512687090,428492570485759787,1485981942195098527,18140281534003215247,8004573976337882921,3890142400267363838,17609017328147168655,936114496952754005,11523585063620835231,10879904106458057200,10023652967426732107,1021223698799740084,17532281291451144987,13303355464695861129,17425751455778748916,13419876550959558716,13870992291883577812,13400354228329913842,17416498037077527455,17401811238681091953,17591587605382131479,5457039998826791453,16080092365027848235,2279417288755509793,17493334691815928039,9004612503247904629,6880651553128183903,17604319395602985464,14960100684605214588,13021049202928482040,5422419296694622708,2157475112275279263,17676511932107054931,6864329841856229369,18419602757847578361,18041300389247180709,17632801742455795574,12690987600832302643,16112494210780695291,14940685909666296129,17415346050139692538,17748610316938358716,11825880322517991271,12610628985787643519,8642455410402092272,4946111225630209028,14720930498962508843,9796084738463318495,18216986949166872703,14917362312390963676,15842751668273545725,1531148813586874443,12676783437990551483,8428292376622001395,16081277035486367532,1040884909535840081,3208003238058467116,18050312920507020095,5899650769439809346,12983727055837666813,11464472235458278323,13966594374859959538,6901191059455653042,12614021802413258492,2158543111304740084,17609601441519218470,18203380497711751113,5052469249413458496,17825774567230497247,17352499235224847901,13527453134273611293,18138636587135530111,18114004688039960321,16581687988772914717,2159247142506586026,4592451621545435078,15479118098031644325,14961427864760268797,8205529895905205754,1005835298093342197,12643607423175613805,15563454058585896950,9151864687717514367,18190566089274915582,17771194362822254474,9358381198334877447,16124889907974381040,16653734736212718209,17546551875664511455,17618609464712224513,9358330620784271349,17834087393510563318,11166199892407500602,11164707148097322879,58561204762647503,2157258822269698527,14963242684576035414,16129675035775304944,17892647346022514305,4604963593629190173,2161621902770009078,17478997554125463337,10511235632700972808,9509440633377256135,2159546016908624271,16125452907098090665,2158367417821623649,3195618354637253849,4541594003404730156,4604963593629172982,17573438256649827318,3034850780348239656,2950859586910375723,10439078177796912015,16094209187592674811,5257567595663324833,1850729587609255229,116705206143]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 692 = stop_d_5.length := by decide +kernel
def stop_d_6 : List (List Nat) := [[w109,w1,w11,w2,w5,w3,w4],[w35,w109,w1,w2,w6,w3,w4],[w109,w1,w7,w2,w5,w3,w4],[w10,w109,w1,w2,w5,w3,w4],[w0,w1,w11,w2,w134,w5,w3],[w35,w0,w1,w2,w163,w3,w4],[w0,w1,w7,w2,w134,w5,w3],[w10,w0,w1,w2,w134,w5,w3],[w0,w1,w2,w92,w5,w9,w4],[w0,w1,w111,w2,w6,w115,w4],[w0,w1,w2,w6,w115,w4],[w0,w1,w111,w11,w2,w3,w4],[w14,w0,w1,w127,w2,w3,w4],[w0,w1,w127,w42,w2,w3,w4],[w1,w128,w2,w5,w3],[w0,w1,w89,w11,w2,w5,w3],[w0,w1,w89,w2,w22,w6,w3],[w33,w0,w1,w89,w2,w5,w3],[w35,w0,w1,w89,w2,w6,w3],[w0,w1,w89,w7,w2,w5,w3],[w0,w1,w89,w2,w5,w15,w3],[w10,w0,w1,w89,w2,w5,w3],[w12,w0,w1,w89,w2,w5,w3],[w21,w0,w111,w2,w5,w3],[w21,w46,w0,w7,w2,w5,w3],[w21,w46,w0,w2,w5,w15,w3],[w21,w10,w46,w0,w2,w5,w3],[w21,w12,w46,w0,w2,w5,w3],[w14,w46,w0,w1,w2,w5,w3],[w0,w1,w11,w2,w165,w3,w4],[w46,w0,w1,w2,w22,w5,w3],[w0,w1,w2,w5,w6,w115,w4],[w0,w1,w7,w2,w165,w3,w4],[w10,w0,w1,w2,w165,w3,w4],[w0,w1,w111,w2,w5,w115,w4],[w0,w1,w2,w5,w115,w4],[w0,w1,w111,w7,w2,w3,w4],[w10,w0,w1,w111,w2,w3,w4],[w46,w0,w1,w7,w15,w3,w4],[w46,w0,w1,w2,w5,w9,w4],[w46,w0,w1,w2,w5,w19,w4],[w50,w0,w1,w7,w15,w3,w4],[w50,w0,w1,w2,w5,w9,w4],[w50,w0,w1,w2,w5,w19,w4],[w0,w2,w6,w32,w167,w8,w4],[w21,w0,w2,w5,w32,w8],[w21,w0,w7,w2,w5,w3,w32],[w21,w0,w2,w5,w15,w3,w32],[w21,w10,w0,w2,w5,w3,w32],[w21,w12,w0,w2,w5,w3,w32],[w21,w0,w2,w5,w32,w20],[w0,w1,w2,w5,w32,w56,w4],[w14,w0,w1,w6,w32,w8,w4],[w14,w0,w1,w2,w5,w3,w32],[w0,w1,w11,w5,w32,w8,w4],[w0,w1,w22,w6,w32,w8,w4],[w0,w1,w2,w22,w5,w3,w32],[w33,w0,w1,w5,w32,w8,w4],[w35,w0,w1,w6,w32,w8,w4],[w0,w1,w42,w6,w32,w8,w4],[w40,w0,w1,w2,w6,w32,w4],[w0,w1,w7,w5,w32,w8,w4],[w12,w0,w1,w5,w32,w8,w4],[w0,w1,w2,w5,w32,w41,w4],[w40,w0,w1,w2,w5,w32,w4],[w0,w1,w2,w5,w76,w8],[w0,w1,w2,w5,w32,w37,w8],[w1,w2,w6,w77,w8,w4],[w0,w1,w2,w5,w32,w48,w4],[w0,w1,w7,w15,w3,w32,w4],[w0,w1,w7,w2,w32,w20,w4],[w0,w1,w7,w2,w5,w3,w76],[w0,w1,w2,w5,w15,w3,w76],[w0,w1,w2,w5,w9,w32,w4],[w10,w0,w1,w2,w32,w20,w4],[w10,w0,w1,w2,w5,w3,w76],[w0,w1,w2,w5,w19,w32,w4],[w12,w0,w1,w2,w5,w3,w76],[w58,w0,w1,w2,w5,w32,w4],[w0,w1,w2,w5,w76,w20],[w1,w2,w5,w3,w77],[w18,w1,w31,w2,w6,w8,w4],[w1,w31,w2,w5,w3,w8],[w18,w1,w31,w2,w5,w3],[w31,w2,w5,w68,w3],[w1,w31,w7,w2,w5,w3],[w1,w31,w2,w5,w15,w3],[w10,w1,w31,w2,w5,w3],[w12,w1,w31,w2,w5,w3],[w1,w31,w2,w5,w3,w20],[w23,w1,w31,w2,w5,w3],[w259,w0,w1,w2,w5,w3,w8],[w18,w0,w27,w1,w2,w5,w8],[w0,w27,w1,w7,w5,w3,w8],[w12,w0,w27,w1,w5,w3,w8],[w23,w0,w27,w1,w2,w5,w8],[w0,w27,w1,w2,w62,w5,w3],[w0,w27,w1,w2,w5,w3,w41],[w105,w0,w27,w1,w2,w5,w3],[w40,w0,w27,w1,w2,w5,w3],[w54,w0,w27,w1,w2,w5,w3],[w0,w27,w1,w2,w5,w67,w3],[w65,w0,w27,w1,w2,w5,w3],[w0,w27,w1,w2,w107,w5,w3],[w18,w0,w27,w1,w7,w5,w3],[w18,w12,w0,w27,w1,w5,w3],[w18,w0,w27,w1,w2,w5,w20],[w78,w27,w2,w5,w3],[w140,w0,w2,w5,w3],[w0,w27,w7,w2,w5,w68,w3],[w0,w27,w2,w5,w68,w15,w3],[w10,w0,w27,w2,w5,w68,w3],[w12,w0,w27,w2,w5,w68,w3],[w0,w1,w7,w2,w212,w5,w3],[w0,w27,w7,w2,w151,w5,w3],[w10,w0,w27,w1,w7,w5,w3],[w12,w0,w27,w1,w7,w2,w3],[w0,w27,w1,w2,w5,w3,w48],[w0,w27,w1,w7,w2,w15,w3],[w0,w27,w1,w7,w5,w15,w3],[w0,w27,w1,w7,w15,w3],[w0,w27,w1,w7,w2,w3,w20],[w23,w0,w27,w1,w7,w2,w3],[w10,w0,w27,w1,w2,w15,w3],[w12,w0,w27,w1,w5,w15,w3],[w63,w0,w27,w1,w2,w5,w3],[w10,w0,w27,w1,w2,w5,w9],[w0,w27,w1,w2,w5,w3,w9],[w0,w27,w1,w2,w5,w9],[w10,w0,w27,w1,w2,w5,w85],[w10,w12,w0,w27,w1,w2,w3],[w10,w12,w0,w27,w1,w5,w3],[w10,w0,w27,w1,w2,w3,w20],[w23,w10,w0,w27,w1,w2,w3],[w12,w45,w27,w1,w2,w5,w3],[w12,w0,w1,w133,w2,w5,w3],[w12,w0,w27,w49,w2,w5,w3],[w12,w0,w27,w1,w2,w5,w19],[w0,w27,w1,w2,w5,w3,w19],[w0,w27,w1,w2,w5,w19],[w12,w0,w27,w1,w2,w84,w5],[w0,w27,w1,w79,w2,w5,w3],[w58,w0,w27,w1,w2,w5,w3],[w23,w0,w27,w1,w2,w5,w20],[w0,w27,w1,w2,w61,w5,w3],[w0,w27,w1,w57,w2,w5,w3],[w18,w0,w1,w2,w215,w8,w4],[w0,w1,w2,w5,w3,w167,w8],[w0,w1,w2,w5,w3,w167],[w21,w18,w0,w1,w2,w5,w8],[w21,w0,w1,w7,w5,w3,w8],[w21,w12,w0,w1,w5,w3,w8],[w21,w23,w0,w1,w2,w5,w8],[w21,w0,w1,w2,w62,w5,w3],[w21,w0,w1,w2,w5,w3,w41],[w21,w105,w0,w1,w2,w5,w3],[w21,w40,w0,w1,w2,w5,w3],[w21,w54,w0,w1,w2,w5,w3],[w21,w0,w1,w2,w5,w67,w3],[w21,w65,w0,w1,w2,w5,w3],[w21,w0,w1,w2,w107,w5,w3],[w21,w18,w0,w1,w7,w5,w3],[w21,w18,w12,w0,w1,w5,w3],[w21,w18,w0,w1,w2,w5,w20],[w176,w1,w2,w5,w3],[w0,w1,w7,w2,w5,w184,w3],[w0,w1,w2,w5,w184,w15,w3],[w10,w0,w1,w2,w5,w184,w3],[w12,w0,w1,w2,w5,w184,w3],[w21,w0,w99,w2,w5,w3],[w21,w74,w0,w7,w2,w5,w3],[w21,w74,w0,w2,w5,w15,w3],[w21,w10,w74,w0,w2,w5,w3],[w21,w12,w74,w0,w2,w5,w3],[w0,w1,w7,w91,w2,w5,w3],[w0,w1,w91,w2,w5,w3],[w21,w157,w0,w7,w2,w5,w3],[w21,w10,w0,w1,w7,w5,w3],[w21,w12,w0,w1,w7,w2,w3],[w21,w0,w1,w2,w5,w3,w48],[w21,w0,w1,w7,w2,w15,w3],[w21,w0,w1,w7,w5,w15,w3],[w21,w0,w1,w7,w15,w3],[w21,w0,w1,w7,w2,w3,w20],[w21,w23,w0,w1,w7,w2,w3],[w21,w199,w0,w2,w5,w15,w3],[w21,w10,w0,w1,w2,w15,w3],[w21,w12,w0,w1,w5,w15,w3],[w21,w63,w0,w1,w2,w5,w3],[w21,w10,w0,w204,w2,w5,w3],[w21,w10,w0,w1,w2,w5,w9],[w21,w0,w1,w2,w5,w3,w9],[w21,w0,w1,w2,w5,w9],[w21,w10,w0,w1,w2,w5,w85],[w21,w10,w12,w0,w1,w2,w3],[w21,w10,w12,w0,w1,w5,w3],[w21,w10,w0,w1,w2,w3,w20],[w21,w23,w10,w0,w1,w2,w3],[w12,w88,w0,w1,w2,w5,w3],[w88,w0,w1,w2,w5,w3],[w21,w12,w45,w1,w2,w5,w3],[w21,w12,w0,w49,w2,w5,w3],[w21,w12,w0,w1,w2,w5,w19],[w21,w0,w1,w2,w5,w3,w19],[w21,w0,w1,w2,w5,w19],[w21,w12,w0,w1,w2,w84,w5],[w21,w0,w1,w79,w2,w5,w3],[w21,w58,w0,w1,w2,w5,w3],[w21,w23,w0,w1,w2,w5,w20],[w21,w0,w1,w2,w61,w5,w3],[w21,w0,w1,w57,w2,w5,w3],[w262,w1,w11,w2,w5,w3,w4],[w0,w1,w11,w2,w212,w5,w3],[w0,w1,w206,w11,w2,w5,w3],[w14,w198,w0,w1,w2,w5,w3],[w0,w17,w11,w2,w22,w3,w4],[w16,w0,w11,w2,w22,w3,w4],[w14,w0,w1,w2,w22,w3,w4],[w14,w0,w1,w2,w22,w3],[w33,w14,w0,w17,w2,w3,w4],[w33,w14,w16,w0,w2,w3,w4],[w70,w0,w1,w2,w5,w56,w4],[w25,w0,w1,w7,w2,w56,w4],[w0,w1,w2,w51,w3,w56,w4],[w18,w0,w1,w11,w5,w56,w4],[w97,w0,w1,w11,w2,w3,w4],[w18,w0,w1,w2,w5,w56,w4],[w0,w17,w2,w5,w3,w56,w4],[w16,w0,w2,w5,w3,w56,w4],[w0,w1,w2,w5,w53,w56,w4],[w0,w1,w2,w5,w3,w56,w28],[w29,w0,w1,w2,w5,w3,w56],[w23,w0,w1,w2,w5,w56,w4],[w34,w0,w1,w2,w5,w56,w4],[w241,w0,w1,w2,w5,w3,w4],[w0,w17,w2,w6,w3,w188,w4],[w16,w0,w2,w6,w3,w188,w4],[w0,w1,w2,w121,w3,w56,w4],[w70,w0,w1,w11,w5,w8,w4],[w0,w17,w2,w6,w3,w95,w4],[w16,w0,w2,w6,w3,w95,w4],[w0,w1,w2,w5,w3,w95,w4],[w0,w1,w2,w5,w3,w95],[w70,w17,w2,w6,w3,w4,w28],[w70,w0,w17,w2,w5,w3,w4],[w70,w16,w29,w2,w6,w3,w4],[w70,w16,w0,w2,w5,w3,w4],[w70,w0,w1,w2,w5,w3,w28],[w70,w0,w1,w2,w216,w3,w4],[w70,w29,w0,w1,w2,w5,w3],[w70,w0,w1,w2,w5,w8,w4],[w70,w0,w1,w2,w5,w20,w4],[w35,w14,w0,w1,w2,w3,w4],[w35,w0,w1,w11,w3,w8,w4],[w374,w0,w1,w2,w6,w3],[w38,w1,w7,w2,w6,w3,w4],[w25,w0,w1,w7,w11,w8,w4],[w0,w1,w7,w11,w15,w3,w4],[w0,w1,w7,w6,w3,w9,w4],[w0,w1,w7,w6,w9,w4],[w25,w10,w0,w1,w7,w3,w4],[w0,w1,w7,w2,w3,w135,w4],[w168,w0,w1,w7,w2,w3,w4],[w35,w0,w1,w7,w3,w8,w4],[w25,w0,w1,w7,w2,w48,w4],[w36,w1,w7,w2,w6,w3,w4],[w25,w0,w1,w7,w2,w8,w4],[w0,w17,w7,w6,w3,w8,w4],[w16,w0,w7,w6,w3,w8,w4],[w0,w1,w7,w6,w53,w8,w4],[w148,w1,w7,w6,w3,w8,w4],[w36,w1,w7,w6,w3,w8,w4],[w0,w55,w7,w6,w3,w8,w4],[w43,w0,w7,w6,w3,w8,w4],[w131,w0,w1,w7,w6,w3,w4],[w25,w0,w1,w7,w8,w4],[w34,w0,w1,w7,w6,w8,w4],[w47,w1,w7,w2,w6,w3,w4],[w25,w0,w17,w7,w2,w3,w4],[w25,w16,w0,w7,w2,w3,w4],[w10,w0,w1,w11,w5,w3,w190],[w14,w0,w1,w2,w51,w3],[w0,w1,w11,w51,w3,w8,w4],[w155,w25,w0,w1,w11,w8,w4],[w38,w1,w11,w2,w5,w3,w4],[w38,w1,w11,w2,w5,w3],[w0,w104,w11,w2,w5,w3,w4],[w10,w14,w0,w1,w11,w5,w3],[w14,w38,w149,w2,w6,w3,w4],[w14,w141,w38,w2,w6,w3,w4],[w14,w276,w38,w1,w2,w3,w4],[w14,w38,w1,w2,w5,w3,w4],[w14,w38,w1,w2,w5,w3],[w38,w1,w2,w5,w3],[w14,w0,w1,w160,w2,w3,w4],[w14,w0,w1,w104,w2,w5,w3],[w14,w0,w149,w2,w6,w3,w4],[w14,w260,w0,w2,w6,w3,w4],[w14,w0,w160,w104,w2,w3,w4],[w14,w0,w104,w2,w5,w3,w4],[w14,w0,w104,w2,w5,w3],[w14,w0,w75,w2,w5,w3],[w14,w0,w1,w15,w3,w4],[w14,w0,w1,w2,w19,w4],[w12,w14,w0,w17,w2,w3,w4],[w12,w14,w16,w0,w2,w3,w4],[w0,w1,w2,w5,w3,w316,w4],[w14,w0,w17,w6,w3,w8,w4],[w14,w16,w0,w6,w3,w8,w4],[w14,w0,w1,w6,w53,w8,w4],[w25,w14,w0,w1,w8,w4],[w14,w0,w1,w5,w3,w8,w4],[w14,w0,w1,w5,w3,w8],[w34,w14,w0,w1,w6,w8,w4],[w18,w14,w0,w17,w6,w3,w4],[w18,w14,w16,w0,w6,w3,w4],[w18,w14,w0,w1,w5,w3,w4],[w18,w14,w0,w1,w5,w3],[w14,w0,w1,w13,w2,w5,w3],[w23,w14,w0,w1,w2,w3,w4],[w25,w14,w0,w17,w2,w3,w4],[w25,w14,w16,w0,w2,w3,w4],[w14,w0,w1,w5,w15,w3,w4],[w10,w14,w0,w1,w5,w3,w4],[w14,w0,w1,w2,w3,w20,w4],[w34,w14,w0,w1,w2,w5,w3],[w14,w0,w1,w2,w5,w68,w3],[w14,w74,w0,w1,w2,w5,w3],[w14,w0,w1,w5,w15,w3],[w10,w14,w0,w1,w2,w5,w3],[w10,w14,w0,w1,w5,w3],[w14,w0,w1,w2,w5,w3,w20],[w23,w14,w0,w1,w2,w5,w3],[w36,w1,w11,w2,w5,w3,w4],[w43,w0,w11,w2,w5,w3,w4],[w18,w0,w1,w11,w5,w8,w4],[w25,w0,w1,w11,w13,w8,w4],[w101,w25,w0,w1,w11,w8,w4],[w0,w1,w11,w2,w5,w3,w37],[w25,w36,w1,w11,w8,w4],[w36,w1,w11,w5,w3,w8,w4],[w25,w0,w55,w11,w8,w4],[w0,w55,w11,w5,w3,w8,w4],[w25,w43,w0,w11,w8,w4],[w43,w0,w11,w5,w3,w8,w4],[w23,w0,w1,w11,w8,w4],[w25,w0,w1,w11,w37,w8,w4],[w69,w25,w0,w1,w11,w8,w4],[w23,w0,w1,w11,w5,w8,w4],[w0,w1,w11,w5,w3,w41,w4],[w40,w0,w1,w11,w5,w3,w4],[w34,w0,w1,w11,w5,w8,w4],[w0,w1,w11,w5,w3,w37,w8],[w69,w0,w1,w11,w5,w3,w8],[w97,w0,w1,w11,w3,w8,w4],[w0,w1,w11,w121,w3,w8,w4],[w0,w1,w11,w5,w67,w3,w4],[w65,w0,w1,w11,w5,w3,w4],[w18,w0,w1,w11,w5,w20,w4],[w18,w0,w1,w11,w20,w4],[w0,w1,w11,w239,w100,w4],[w47,w1,w11,w2,w5,w3,w4],[w0,w71,w11,w2,w5,w3,w4],[w78,w1,w11,w2,w5,w3,w4],[w0,w1,w11,w210,w5,w3,w4],[w0,w99,w1,w11,w5,w3,w4],[w10,w0,w1,w11,w112,w3,w4],[w45,w1,w11,w2,w5,w3,w4],[w0,w49,w11,w2,w5,w3,w4],[w0,w1,w11,w2,w5,w19,w4],[w10,w12,w0,w1,w11,w3,w4],[w10,w0,w1,w11,w15,w3,w4],[w369,w0,w1,w5,w15,w3,w4],[w63,w0,w1,w11,w5,w3,w4],[w0,w1,w11,w2,w5,w9,w4],[w10,w0,w1,w11,w5,w9,w4],[w0,w1,w11,w5,w3,w9,w4],[w0,w1,w11,w5,w9,w4],[w10,w0,w1,w11,w5,w85,w4],[w10,w0,w1,w11,w3,w20,w4],[w23,w10,w0,w1,w11,w3,w4],[w0,w1,w11,w61,w5,w3,w4],[w0,w1,w11,w57,w5,w3,w4],[w0,w1,w133,w2,w22,w6,w3],[w0,w1,w205,w2,w22,w5,w3],[w33,w0,w1,w133,w2,w5,w3],[w17,w2,w6,w3,w86,w4,w28],[w0,w17,w2,w5,w3,w86,w4],[w16,w29,w2,w6,w3,w86,w4],[w16,w0,w2,w5,w3,w86,w4],[w0,w1,w2,w5,w3,w86,w28],[w0,w1,w2,w216,w3,w86,w4],[w29,w0,w1,w2,w5,w3,w86],[w0,w1,w2,w5,w86,w20,w4],[w0,w1,w2,w5,w86,w4,w192],[w124,w0,w1,w2,w5,w3,w4],[w0,w17,w2,w6,w3,w123,w4],[w16,w0,w2,w6,w3,w123,w4],[w0,w1,w2,w62,w3,w123,w4],[w0,w1,w2,w5,w3,w123,w4],[w0,w1,w2,w5,w3,w123],[w96,w17,w2,w6,w3,w4,w28],[w96,w0,w17,w2,w5,w3,w4],[w96,w16,w29,w2,w6,w3,w4],[w96,w16,w0,w2,w5,w3,w4],[w0,w1,w2,w6,w3,w218,w4],[w96,w0,w1,w2,w5,w3,w28],[w96,w0,w1,w2,w216,w3,w4],[w96,w29,w0,w1,w2,w5,w3],[w0,w17,w2,w6,w19,w4],[w16,w0,w1,w2,w6,w19,w4],[w16,w0,w2,w6,w19,w4],[w0,w1,w2,w6,w19,w4,w28],[w29,w0,w1,w2,w6,w19,w4],[w0,w27,w1,w2,w6,w19,w4],[w21,w0,w1,w2,w6,w19,w4],[w0,w1,w2,w5,w6,w19,w4],[w0,w1,w2,w5,w19,w4],[w108,w0,w1,w2,w6,w19,w4],[w39,w0,w1,w2,w19,w4],[w0,w1,w2,w22,w5,w51,w3],[w10,w33,w0,w1,w22,w5,w3],[w264,w1,w2,w22,w6,w3,w4],[w0,w1,w2,w22,w237,w3,w4],[w0,w1,w2,w22,w303,w5,w3],[w256,w0,w1,w2,w22,w5,w3],[w0,w17,w22,w6,w3,w8,w4],[w16,w0,w22,w6,w3,w8,w4],[w0,w1,w22,w6,w53,w8,w4],[w0,w1,w7,w22,w3,w8,w4],[w124,w0,w1,w22,w6,w8,w4],[w0,w1,w22,w5,w3,w8,w4],[w0,w1,w22,w5,w3,w8],[w34,w0,w1,w22,w6,w8,w4],[w18,w0,w17,w22,w6,w3,w4],[w18,w16,w0,w22,w6,w3,w4],[w18,w0,w1,w7,w22,w3,w4],[w18,w0,w1,w22,w5,w3,w4],[w18,w0,w1,w22,w5,w3],[w0,w17,w7,w2,w22,w3,w4],[w16,w0,w7,w2,w22,w3,w4],[w10,w0,w1,w7,w22,w3,w4],[w10,w0,w1,w2,w22,w3,w4],[w14,w0,w1,w7,w2,w22,w3],[w0,w1,w7,w2,w3,w189,w4],[w124,w0,w1,w7,w2,w3,w4],[w0,w1,w2,w22,w214,w3,w4],[w0,w1,w2,w22,w5,w3,w189],[w0,w1,w2,w5,w3,w189,w4],[w124,w0,w1,w2,w22,w5,w3],[w0,w1,w22,w5,w15,w3,w4],[w10,w0,w1,w22,w5,w3,w4],[w34,w0,w1,w2,w22,w5,w3],[w0,w1,w2,w22,w5,w68,w3],[w74,w0,w1,w2,w22,w5,w3],[w0,w1,w22,w5,w15,w3],[w10,w0,w1,w2,w22,w5,w3],[w10,w0,w1,w22,w5,w3],[w0,w1,w2,w22,w5,w3,w20],[w23,w0,w1,w2,w22,w5,w3],[w23,w33,w0,w1,w5,w8,w4],[w40,w33,w0,w1,w5,w3,w4],[w34,w33,w0,w1,w5,w8,w4],[w65,w33,w0,w1,w5,w3,w4],[w18,w33,w0,w1,w5,w20,w4],[w33,w78,w1,w2,w5,w3,w4],[w33,w0,w99,w1,w5,w3,w4],[w33,w0,w1,w2,w5,w9,w4],[w10,w251,w0,w1,w5,w3,w4],[w10,w33,w0,w1,w5,w9,w4],[w33,w0,w1,w5,w3,w9,w4],[w33,w0,w1,w5,w9,w4],[w10,w33,w0,w1,w5,w85,w4],[w33,w0,w1,w57,w5,w3,w4],[w242,w142,w2,w6,w8,w4],[w142,w36,w13,w6,w3,w8,w4],[w142,w36,w2,w5,w3,w8,w4],[w142,w36,w2,w6,w3,w37,w4],[w156,w36,w13,w6,w3,w8,w4],[w156,w36,w2,w5,w3,w8,w4],[w156,w36,w2,w6,w3,w37,w4],[w35,w36,w1,w6,w3,w8,w4],[w66,w36,w1,w13,w6,w8,w4],[w25,w36,w1,w13,w6,w8,w4],[w36,w1,w13,w5,w3,w8,w4],[w39,w36,w1,w13,w3,w8,w4],[w34,w36,w1,w13,w6,w8,w4],[w25,w36,w1,w2,w5,w8,w4],[w36,w1,w2,w62,w6,w3,w4],[w36,w1,w2,w72,w5,w3,w4],[w40,w36,w1,w2,w6,w3,w4],[w36,w1,w2,w5,w6,w3,w37],[w36,w1,w7,w5,w3,w8,w4],[w23,w36,w1,w2,w5,w8,w4],[w36,w1,w2,w62,w5,w3,w4],[w40,w36,w1,w2,w5,w3,w4],[w34,w36,w1,w2,w5,w8,w4],[w36,w1,w2,w5,w3,w37,w4],[w36,w1,w2,w5,w3,w37],[w36,w1,w150,w6,w3,w8,w4],[w36,w1,w2,w6,w3,w217,w4],[w108,w36,w1,w2,w6,w3,w37],[w39,w36,w1,w2,w3,w37,w4],[w97,w36,w1,w2,w6,w3,w4],[w35,w36,w1,w2,w6,w3,w4],[w10,w36,w1,w2,w6,w3,w4],[w36,w1,w7,w2,w5,w3,w4],[w10,w36,w1,w2,w5,w3,w4],[w35,w0,w55,w6,w3,w8,w4],[w66,w0,w55,w13,w6,w8,w4],[w25,w0,w55,w13,w6,w8,w4],[w25,w0,w55,w2,w5,w8,w4],[w0,w55,w2,w62,w6,w3,w4],[w0,w55,w2,w72,w5,w3,w4],[w40,w0,w55,w2,w6,w3,w4],[w0,w55,w2,w5,w6,w3,w37],[w0,w55,w7,w5,w3,w8,w4],[w23,w0,w55,w2,w5,w8,w4],[w0,w55,w2,w62,w5,w3,w4],[w40,w0,w55,w2,w5,w3,w4],[w0,w55,w2,w5,w3,w37],[w97,w0,w55,w2,w6,w3,w4],[w35,w43,w0,w6,w3,w8,w4],[w25,w43,w0,w13,w6,w8,w4],[w43,w0,w13,w5,w3,w8,w4],[w39,w43,w0,w13,w3,w8,w4],[w34,w43,w0,w13,w6,w8,w4],[w25,w43,w0,w2,w5,w8,w4],[w43,w0,w2,w62,w6,w3,w4],[w43,w0,w2,w72,w5,w3,w4],[w40,w43,w0,w2,w6,w3,w4],[w43,w0,w2,w5,w6,w3,w37],[w43,w0,w7,w5,w3,w8,w4],[w23,w43,w0,w2,w5,w8,w4],[w43,w0,w2,w62,w5,w3,w4],[w40,w43,w0,w2,w5,w3,w4],[w34,w43,w0,w2,w5,w8,w4],[w43,w0,w2,w5,w3,w37,w4],[w43,w0,w2,w5,w3,w37],[w43,w0,w150,w6,w3,w8,w4],[w43,w0,w2,w6,w3,w217,w4],[w108,w43,w0,w2,w6,w3,w37],[w39,w43,w0,w2,w3,w37,w4],[w0,w278,w2,w6,w3,w37,w4],[w97,w43,w0,w2,w6,w3,w4],[w35,w43,w0,w2,w6,w3,w4],[w43,w0,w7,w2,w5,w3,w4],[w10,w43,w0,w2,w5,w3,w4],[w66,w0,w1,w2,w5,w8,w4],[w18,w35,w0,w1,w6,w8,w4],[w18,w0,w1,w13,w5,w8,w4],[w18,w39,w0,w1,w13,w8,w4],[w18,w40,w0,w1,w2,w6,w4],[w54,w0,w1,w2,w5,w8,w4],[w18,w0,w1,w7,w5,w8,w4],[w18,w40,w0,w1,w2,w5,w4],[w35,w0,w1,w2,w72,w3,w4],[w131,w0,w1,w13,w6,w3,w4],[w25,w0,w1,w7,w13,w8,w4],[w0,w1,w13,w6,w135,w8,w4],[w66,w35,w0,w1,w6,w8,w4],[w35,w0,w1,w6,w135,w8,w4],[w35,w0,w17,w6,w3,w8,w4],[w35,w16,w0,w6,w3,w8,w4],[w35,w0,w1,w6,w53,w8,w4],[w35,w148,w1,w6,w3,w8,w4],[w35,w0,w1,w72,w3,w8,w4],[w35,w0,w1,w5,w3,w8,w4],[w34,w35,w0,w1,w6,w8,w4],[w0,w1,w13,w213,w6,w8,w4],[w66,w0,w1,w13,w5,w8,w4],[w66,w39,w0,w1,w13,w8,w4],[w23,w0,w1,w13,w6,w8,w4],[w25,w0,w1,w13,w72,w8,w4],[w25,w0,w1,w13,w5,w8,w4],[w40,w0,w1,w13,w6,w3,w4],[w23,w0,w1,w13,w5,w8,w4],[w0,w1,w13,w5,w3,w41,w4],[w40,w0,w1,w13,w5,w3,w4],[w25,w0,w1,w2,w51,w8,w4],[w0,w1,w2,w72,w51,w3,w4],[w0,w1,w7,w51,w3,w8,w4],[w106,w0,w1,w2,w51,w8,w4],[w0,w1,w2,w443,w51,w3,w4],[w0,w17,w42,w6,w3,w8,w4],[w16,w0,w42,w6,w3,w8,w4],[w0,w1,w42,w6,w53,w8,w4],[w25,w0,w1,w42,w8,w4],[w0,w1,w42,w5,w3,w8,w4],[w34,w0,w1,w42,w6,w8,w4],[w25,w30,w0,w1,w5,w8,w4],[w40,w30,w0,w1,w6,w3,w4],[w23,w30,w0,w1,w5,w8,w4],[w40,w30,w0,w1,w5,w3,w4],[w0,w1,w2,w6,w9,w4],[w25,w0,w1,w2,w62,w8,w4],[w25,w0,w1,w7,w5,w8,w4],[w25,w10,w0,w1,w2,w8,w4],[w25,w12,w0,w1,w5,w8,w4],[w25,w0,w1,w2,w5,w41,w4],[w25,w40,w0,w1,w2,w5,w4],[w25,w40,w0,w1,w2,w8,w4],[w25,w0,w1,w2,w5,w37,w8],[w69,w25,w0,w1,w2,w5,w8],[w25,w0,w1,w2,w121,w8,w4],[w148,w1,w2,w62,w6,w3,w4],[w0,w1,w2,w72,w5,w3,w37],[w69,w0,w1,w2,w72,w5,w3],[w97,w0,w1,w2,w72,w3,w4],[w0,w1,w2,w72,w121,w3,w4],[w0,w17,w2,w62,w6,w3,w4],[w16,w0,w2,w62,w6,w3,w4],[w97,w0,w1,w2,w62,w3,w4],[w195,w0,w1,w2,w5,w3,w4],[w195,w0,w1,w2,w5,w3],[w23,w0,w1,w7,w6,w8,w4],[w0,w1,w7,w6,w3,w41,w4],[w40,w0,w1,w7,w6,w3,w4],[w40,w12,w0,w1,w6,w3,w4],[w0,w1,w2,w5,w6,w9,w4],[w23,w40,w0,w1,w2,w6,w4],[w97,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w306,w5,w3,w4],[w40,w148,w1,w2,w6,w3,w4],[w40,w0,w1,w2,w121,w3,w4],[w40,w0,w1,w2,w6,w9,w4],[w40,w0,w17,w2,w6,w3,w4],[w40,w16,w0,w2,w6,w3,w4],[w40,w0,w1,w2,w6,w53,w4],[w34,w40,w0,w1,w2,w6,w4],[w0,w1,w2,w62,w5,w3,w37],[w97,w0,w1,w2,w5,w3,w37],[w23,w0,w1,w7,w2,w8,w4],[w0,w1,w7,w2,w5,w3,w37],[w54,w0,w1,w7,w5,w8,w4],[w131,w0,w1,w7,w5,w3,w4],[w14,w0,w1,w7,w5,w3,w8],[w23,w0,w1,w7,w5,w8,w4],[w23,w0,w1,w7,w8,w4],[w0,w1,w7,w5,w3,w41,w4],[w0,w1,w7,w3,w41,w4],[w40,w0,w1,w7,w5,w3,w4],[w34,w0,w1,w7,w5,w8,w4],[w0,w1,w7,w5,w3,w37,w8],[w69,w0,w1,w7,w5,w3,w8],[w0,w1,w2,w5,w9,w8,w4],[w23,w10,w0,w1,w2,w8,w4],[w10,w0,w1,w2,w5,w3,w37],[w23,w12,w0,w1,w5,w8,w4],[w40,w12,w0,w1,w5,w3,w4],[w34,w12,w0,w1,w5,w8,w4],[w23,w0,w1,w61,w5,w8,w4],[w23,w0,w1,w57,w5,w8,w4],[w0,w1,w57,w2,w5,w8,w4],[w23,w0,w1,w2,w5,w41,w4],[w23,w0,w1,w2,w5,w9,w4],[w0,w1,w2,w5,w9,w4],[w23,w0,w1,w2,w62,w8,w4],[w23,w40,w0,w1,w2,w5,w4],[w23,w40,w0,w1,w2,w8,w4],[w23,w0,w1,w2,w5,w37,w8],[w69,w23,w0,w1,w2,w5,w8],[w69,w0,w1,w2,w62,w5,w3],[w195,w0,w1,w2,w62,w5,w3],[w0,w17,w2,w5,w3,w41,w4],[w16,w0,w2,w5,w3,w41,w4],[w0,w1,w2,w5,w53,w41,w4],[w0,w1,w2,w5,w3,w41,w28],[w29,w0,w1,w2,w5,w3,w41],[w34,w0,w1,w2,w5,w41,w4],[w105,w0,w17,w2,w5,w3,w4],[w105,w16,w0,w2,w5,w3,w4],[w105,w0,w1,w2,w5,w3,w28],[w105,w29,w0,w1,w2,w5,w3],[w40,w0,w1,w2,w5,w3,w37],[w69,w40,w0,w1,w2,w5,w3],[w40,w0,w1,w2,w5,w9,w4],[w34,w40,w0,w1,w2,w5,w4],[w34,w0,w1,w2,w5,w37,w8],[w66,w0,w1,w2,w5,w37,w8],[w0,w1,w2,w5,w3,w37,w329],[w97,w148,w1,w2,w6,w3,w4],[w97,w0,w17,w2,w6,w3,w4],[w97,w16,w0,w2,w6,w3,w4],[w0,w1,w7,w121,w3,w8,w4],[w106,w0,w1,w2,w121,w8,w4],[w0,w1,w2,w62,w121,w3,w4],[w17,w2,w93,w6,w3,w4,w28],[w0,w17,w2,w93,w5,w3,w4],[w16,w29,w2,w93,w6,w3,w4],[w16,w0,w2,w93,w5,w3,w4],[w0,w1,w2,w93,w5,w3,w28],[w0,w1,w2,w93,w216,w3,w4],[w29,w0,w1,w2,w93,w5,w3],[w222,w0,w1,w2,w5,w3,w4],[w222,w0,w1,w2,w5,w3],[w0,w1,w2,w93,w5,w20,w4],[w18,w0,w1,w2,w5,w73,w4],[w0,w1,w2,w213,w5,w3,w4],[w66,w0,w1,w2,w5,w73,w4],[w66,w0,w1,w2,w5,w20,w4],[w194,w0,w17,w2,w6,w3,w4],[w16,w126,w2,w6,w3,w122,w4],[w194,w16,w0,w2,w6,w3,w4],[w194,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w6,w122,w20,w4],[w0,w1,w2,w5,w122,w20,w4],[w18,w35,w0,w1,w6,w73,w4],[w18,w35,w0,w17,w6,w3,w4],[w18,w35,w16,w0,w6,w3,w4],[w18,w35,w0,w1,w5,w3,w4],[w18,w0,w1,w13,w5,w73,w4],[w18,w39,w0,w1,w13,w73,w4],[w18,w0,w1,w13,w6,w20,w4],[w0,w1,w13,w5,w67,w3,w4],[w65,w0,w1,w13,w5,w3,w4],[w18,w0,w1,w13,w5,w20,w4],[w18,w0,w17,w42,w6,w3,w4],[w18,w16,w0,w42,w6,w3,w4],[w18,w0,w1,w42,w5,w3,w4],[w65,w30,w0,w1,w5,w3,w4],[w18,w30,w0,w1,w5,w20,w4],[w0,w1,w7,w6,w67,w3,w4],[w0,w1,w2,w107,w6,w20,w4],[w18,w0,w1,w7,w6,w20,w4],[w18,w0,w1,w2,w5,w48,w4],[w54,w0,w1,w57,w5,w3,w4],[w54,w0,w1,w2,w5,w48,w4],[w54,w0,w1,w2,w5,w3,w95],[w54,w0,w17,w2,w5,w3,w4],[w54,w16,w0,w2,w5,w3,w4],[w54,w0,w1,w2,w5,w3,w28],[w54,w29,w0,w1,w2,w5,w3],[w54,w0,w1,w2,w5,w20,w4],[w0,w17,w2,w5,w67,w3,w4],[w16,w0,w2,w5,w67,w3,w4],[w0,w1,w2,w5,w67,w3,w28],[w29,w0,w1,w2,w5,w67,w3],[w0,w1,w7,w5,w67,w3,w4],[w0,w1,w7,w67,w3,w4],[w18,w0,w1,w2,w5,w9,w4],[w65,w0,w1,w79,w5,w3,w4],[w65,w0,w1,w2,w5,w9,w4],[w65,w0,w17,w2,w5,w3,w4],[w65,w16,w0,w2,w5,w3,w4],[w65,w0,w1,w2,w5,w3,w28],[w65,w29,w0,w1,w2,w5,w3],[w65,w0,w1,w7,w5,w3,w4],[w65,w12,w0,w1,w5,w3,w4],[w0,w17,w2,w107,w5,w3,w4],[w16,w0,w2,w107,w5,w3,w4],[w0,w1,w2,w107,w5,w3,w28],[w29,w0,w1,w2,w107,w5,w3],[w0,w1,w2,w107,w5,w20,w4],[w18,w0,w1,w7,w2,w20,w4],[w18,w0,w1,w7,w5,w48,w4],[w18,w14,w0,w1,w7,w5,w3],[w18,w0,w1,w7,w5,w20,w4],[w18,w0,w1,w7,w20,w4],[w18,w10,w0,w1,w2,w20,w4],[w18,w12,w0,w1,w5,w20,w4],[w0,w1,w2,w5,w19,w20,w4],[w18,w0,w1,w79,w5,w20,w4],[w18,w58,w0,w1,w5,w20,w4],[w35,w263,w1,w2,w6,w3,w4],[w35,w0,w1,w2,w237,w3,w4],[w0,w1,w13,w6,w3,w9,w4],[w0,w1,w13,w6,w9,w4],[w25,w10,w0,w1,w13,w3,w4],[w25,w0,w1,w7,w2,w73,w4],[w0,w1,w7,w13,w15,w3,w4],[w35,w0,w1,w2,w214,w3,w4],[w35,w47,w1,w2,w6,w3,w4],[w35,w0,w71,w2,w6,w3,w4],[w35,w0,w1,w42,w2,w3,w4],[w35,w172,w0,w1,w2,w6,w3],[w35,w0,w1,w133,w2,w6,w3],[w35,w406,w1,w2,w6,w3,w4],[w0,w1,w2,w5,w3,w135,w4],[w168,w0,w1,w2,w5,w3,w4],[w35,w45,w1,w2,w6,w3,w4],[w35,w0,w49,w2,w6,w3,w4],[w35,w0,w1,w2,w6,w19,w4],[w35,w0,w1,w5,w15,w3,w4],[w10,w35,w0,w1,w5,w3,w4],[w25,w0,w1,w2,w5,w73,w4],[w23,w0,w1,w2,w5,w73,w4],[w47,w1,w13,w2,w5,w6,w3],[w47,w1,w13,w2,w5,w3],[w10,w30,w0,w1,w13,w5,w3],[w360,w172,w0,w1,w2,w6,w3],[w172,w0,w1,w231,w2,w6,w3],[w0,w1,w13,w5,w6,w9,w4],[w10,w0,w1,w13,w186,w3,w4],[w0,w1,w13,w2,w5,w19,w4],[w10,w12,w0,w1,w13,w3,w4],[w10,w0,w1,w13,w15,w3,w4],[w361,w0,w1,w5,w15,w3,w4],[w63,w0,w1,w13,w5,w3,w4],[w0,w1,w13,w2,w5,w9,w4],[w10,w0,w1,w13,w5,w9,w4],[w0,w1,w13,w5,w3,w9,w4],[w0,w1,w13,w5,w9,w4],[w10,w0,w1,w13,w5,w85,w4],[w10,w0,w1,w13,w5,w152,w3],[w10,w0,w1,w13,w3,w20,w4],[w23,w10,w0,w1,w13,w3,w4],[w0,w1,w13,w61,w5,w3,w4],[w0,w1,w57,w13,w5,w3,w4],[w25,w0,w1,w2,w51,w153,w4],[w0,w1,w2,w51,w3,w48,w4],[w0,w1,w7,w2,w3,w153,w4],[w106,w0,w1,w7,w2,w3,w4],[w0,w1,w2,w51,w3,w9,w4],[w0,w1,w2,w51,w9,w4],[w10,w0,w1,w2,w3,w153,w4],[w106,w10,w0,w1,w2,w3,w4],[w106,w0,w1,w2,w51,w153,w4],[w47,w208,w42,w2,w6,w3,w4],[w225,w47,w42,w2,w6,w3,w4],[w47,w1,w42,w2,w5,w3,w4],[w10,w30,w47,w1,w6,w3,w4],[w47,w1,w2,w5,w152,w3,w4],[w47,w1,w7,w2,w5,w3,w4],[w10,w30,w47,w1,w5,w3,w4],[w25,w47,w1,w2,w5,w3,w4],[w10,w47,w1,w2,w6,w3,w4],[w10,w47,w1,w2,w5,w3,w4],[w47,w1,w2,w5,w3,w20,w4],[w23,w47,w1,w2,w5,w3,w4],[w0,w1,w160,w42,w2,w3,w4],[w0,w208,w42,w2,w6,w3,w4],[w384,w0,w42,w2,w6,w3,w4],[w0,w160,w71,w42,w2,w3,w4],[w0,w71,w42,w2,w5,w3,w4],[w10,w30,w0,w71,w6,w3,w4],[w0,w71,w2,w5,w152,w3,w4],[w0,w71,w7,w2,w5,w3,w4],[w10,w30,w0,w71,w5,w3,w4],[w10,w0,w71,w2,w5,w3,w4],[w0,w1,w2,w5,w3,w324,w4],[w219,w0,w1,w2,w5,w3,w4],[w0,w1,w42,w5,w15,w3,w4],[w10,w0,w1,w42,w5,w3,w4],[w0,w1,w2,w5,w117,w154,w4],[w0,w1,w2,w6,w117,w469,w4],[w0,w1,w2,w5,w117,w20,w4],[w25,w10,w30,w0,w1,w3,w4],[w30,w0,w1,w5,w6,w9,w4],[w10,w197,w0,w1,w6,w3,w4],[w10,w30,w0,w1,w6,w9,w4],[w30,w0,w1,w6,w9,w4],[w10,w30,w0,w1,w6,w85,w4],[w30,w0,w1,w2,w5,w9,w4],[w10,w197,w0,w1,w5,w3,w4],[w10,w30,w0,w1,w5,w9,w4],[w30,w0,w1,w5,w3,w9,w4],[w30,w0,w1,w5,w9,w4],[w10,w30,w0,w1,w5,w85,w4],[w10,w30,w0,w1,w3,w20,w4],[w23,w10,w30,w0,w1,w3,w4],[w30,w0,w1,w57,w5,w3,w4],[w25,w0,w1,w2,w5,w48,w4],[w25,w0,w1,w7,w15,w3,w4],[w25,w0,w1,w7,w2,w20,w4],[w25,w0,w1,w2,w5,w9,w4],[w25,w10,w0,w1,w2,w20,w4],[w25,w10,w0,w1,w2,w9,w4],[w25,w10,w0,w17,w2,w3,w4],[w25,w10,w16,w0,w2,w3,w4],[w25,w45,w1,w2,w5,w3,w4],[w25,w0,w1,w2,w5,w19,w4],[w25,w58,w0,w1,w2,w5,w4],[w0,w1,w2,w5,w6,w87,w4],[w0,w1,w7,w5,w6,w9,w4],[w45,w1,w7,w2,w6,w3,w4],[w0,w1,w7,w2,w6,w19,w4],[w35,w14,w0,w1,w2,w5,w3],[w35,w0,w1,w7,w15,w3,w4],[w38,w1,w7,w2,w5,w6,w3],[w26,w0,w1,w2,w6,w3,w4],[w26,w0,w1,w5,w6,w3,w4],[w26,w0,w1,w7,w6,w3,w4],[w26,w0,w1,w6,w15,w3,w4],[w26,w0,w1,w6,w3,w4],[w0,w1,w7,w112,w15,w3,w4],[w63,w0,w1,w7,w6,w3,w4],[w0,w1,w7,w61,w6,w3,w4],[w0,w1,w2,w5,w51,w9,w4],[w10,w12,w0,w1,w51,w3,w4],[w10,w12,w0,w1,w6,w9,w4],[w0,w17,w2,w5,w6,w9,w4],[w16,w0,w2,w5,w6,w9,w4],[w0,w1,w2,w6,w445,w9,w4],[w387,w0,w1,w2,w6,w9,w4],[w103,w0,w1,w2,w5,w9,w4],[w126,w0,w1,w2,w5,w9,w4],[w0,w1,w2,w5,w6,w9,w28],[w29,w0,w1,w2,w5,w6,w9],[w0,w280,w1,w2,w6,w9,w4],[w246,w0,w1,w2,w6,w9,w4],[w0,w119,w1,w2,w5,w9,w4],[w0,w27,w1,w2,w5,w6,w9],[w21,w0,w1,w2,w5,w6,w9],[w12,w0,w1,w5,w6,w9,w4],[w12,w0,w1,w6,w9,w4],[w0,w1,w2,w442,w5,w9,w4],[w106,w0,w1,w2,w5,w9,w4],[w69,w0,w1,w2,w5,w6,w9],[w10,w12,w0,w1,w6,w85,w4],[w10,w45,w1,w2,w6,w3,w4],[w10,w0,w1,w2,w6,w19,w4],[w10,w26,w0,w1,w6,w3,w4],[w12,w26,w0,w1,w6,w3,w4],[w10,w12,w45,w1,w6,w3,w4],[w10,w12,w0,w49,w6,w3,w4],[w10,w12,w0,w110,w6,w3,w4],[w10,w12,w0,w1,w42,w3,w4],[w10,w12,w0,w1,w6,w19,w4],[w10,w12,w0,w1,w84,w6,w4],[w10,w12,w0,w1,w22,w6,w3],[w10,w58,w0,w1,w6,w3,w4],[w106,w10,w0,w1,w2,w9,w4],[w0,w27,w1,w2,w6,w9,w4],[w45,w1,w42,w2,w5,w3,w4],[w45,w1,w2,w5,w6,w19,w4],[w45,w1,w2,w84,w5,w6,w4],[w45,w1,w2,w22,w5,w6,w3],[w0,w49,w42,w2,w5,w3,w4],[w0,w49,w2,w5,w6,w19,w4],[w0,w49,w2,w22,w5,w6,w3],[w0,w110,w2,w5,w6,w19,w4],[w0,w1,w42,w2,w5,w19,w4],[w0,w1,w42,w2,w84,w5,w4],[w0,w1,w42,w2,w22,w5,w3],[w0,w1,w2,w22,w5,w6,w19],[w0,w1,w2,w5,w19,w154,w4],[w0,w280,w1,w2,w6,w19,w4],[w246,w0,w1,w2,w6,w19,w4],[w0,w119,w1,w2,w5,w19,w4],[w0,w1,w2,w5,w44,w19,w4],[w349,w0,w1,w2,w5,w19,w4],[w0,w27,w1,w2,w5,w6,w19],[w21,w0,w1,w2,w5,w6,w19],[w220,w0,w1,w2,w5,w19,w4],[w108,w0,w1,w2,w5,w19,w4],[w219,w0,w1,w2,w5,w19,w4],[w0,w1,w2,w5,w19,w4,w472],[w39,w0,w1,w2,w5,w19,w4],[w39,w0,w1,w2,w5,w19],[w78,w1,w7,w2,w5,w3,w4],[w78,w1,w2,w5,w15,w3,w4],[w10,w78,w1,w2,w5,w3,w4],[w12,w78,w1,w2,w5,w3,w4],[w0,w1,w7,w68,w15,w3,w4],[w0,w1,w182,w5,w15,w3,w4],[w0,w1,w2,w5,w68,w9,w4],[w10,w0,w1,w182,w5,w3,w4],[w10,w196,w0,w1,w5,w3,w4],[w0,w1,w2,w5,w68,w19,w4],[w0,w1,w7,w210,w5,w3,w4],[w0,w99,w1,w2,w5,w87,w4],[w0,w1,w2,w5,w87,w4],[w0,w99,w1,w7,w5,w3,w4],[w12,w0,w99,w1,w5,w3,w4],[w74,w0,w1,w7,w15,w3,w4],[w74,w0,w1,w2,w5,w9,w4],[w74,w0,w1,w2,w5,w19,w4],[w175,w1,w7,w2,w5,w3,w4],[w14,w0,w1,w2,w151,w5,w3],[w0,w1,w7,w151,w15,w3,w4],[w0,w1,w206,w7,w2,w5,w3],[w14,w157,w0,w1,w2,w5,w3],[w157,w0,w1,w7,w15,w3,w4],[w0,w1,w7,w2,w5,w9,w4],[w10,w0,w1,w7,w15,w3,w4],[w10,w12,w0,w1,w7,w3,w4],[w10,w0,w1,w7,w5,w9,w4],[w0,w1,w7,w5,w3,w9,w4],[w0,w1,w7,w5,w9,w4],[w10,w0,w1,w7,w5,w85,w4],[w10,w14,w0,w1,w7,w5,w3],[w10,w0,w1,w7,w3,w20,w4],[w23,w10,w0,w1,w7,w3,w4],[w45,w1,w7,w2,w5,w3,w4],[w0,w49,w7,w2,w5,w3,w4],[w0,w1,w7,w2,w5,w19,w4],[w0,w1,w7,w2,w19,w4],[w12,w0,w17,w7,w2,w3,w4],[w12,w16,w0,w7,w2,w3,w4],[w12,w0,w1,w7,w2,w3,w28],[w12,w29,w0,w1,w7,w2,w3],[w14,w0,w1,w2,w5,w3,w48],[w0,w1,w7,w15,w3,w48,w4],[w23,w0,w1,w7,w2,w48,w4],[w0,w17,w2,w5,w3,w48,w4],[w16,w0,w2,w5,w3,w48,w4],[w0,w1,w2,w5,w53,w48,w4],[w0,w1,w2,w5,w3,w48,w28],[w29,w0,w1,w2,w5,w3,w48],[w23,w0,w1,w2,w5,w48,w4],[w34,w0,w1,w2,w5,w48,w4],[w0,w1,w7,w57,w5,w3,w4],[w0,w1,w7,w2,w5,w3,w95],[w54,w14,w0,w1,w2,w5,w3],[w54,w0,w1,w7,w15,w3,w4],[w54,w0,w1,w7,w2,w20,w4],[w38,w1,w7,w2,w5,w3,w4],[w0,w104,w7,w2,w5,w3,w4],[w14,w0,w1,w7,w15,w3,w4],[w14,w38,w1,w7,w2,w5,w3],[w38,w1,w7,w2,w5,w3],[w14,w0,w104,w7,w2,w5,w3],[w14,w0,w75,w7,w2,w5,w3],[w0,w75,w7,w2,w5,w3],[w14,w0,w1,w7,w5,w15,w3],[w14,w0,w1,w7,w15,w3],[w14,w0,w1,w7,w2,w3,w20],[w23,w14,w0,w1,w7,w2,w3],[w26,w0,w1,w2,w5,w3,w4],[w26,w0,w1,w7,w2,w3,w4],[w26,w0,w1,w2,w3,w4],[w26,w0,w1,w7,w5,w3,w4],[w26,w0,w1,w5,w15,w3,w4],[w26,w0,w1,w5,w3,w4],[w0,w1,w7,w15,w3,w20,w4],[w23,w0,w1,w7,w15,w3,w4],[w63,w0,w1,w7,w5,w3,w4],[w199,w0,w1,w7,w15,w3,w4],[w26,w0,w1,w7,w15,w3,w4],[w26,w0,w1,w7,w3,w4],[w26,w0,w1,w15,w3,w4],[w63,w0,w1,w7,w3,w4],[w0,w1,w7,w186,w15,w3,w4],[w34,w0,w1,w7,w15,w3,w4],[w23,w0,w1,w7,w2,w20,w4],[w0,w17,w7,w2,w3,w20,w4],[w16,w0,w7,w2,w3,w20,w4],[w0,w1,w7,w2,w53,w20,w4],[w0,w1,w7,w2,w3,w20,w28],[w29,w0,w1,w7,w2,w3,w20],[w0,w1,w7,w3,w20,w41,w4],[w65,w0,w1,w7,w3,w20,w4],[w34,w0,w1,w7,w2,w20,w4],[w0,w1,w7,w61,w5,w3,w4],[w23,w0,w1,w7,w61,w3,w4],[w0,w1,w7,w61,w3,w4],[w23,w0,w1,w7,w57,w3,w4],[w23,w0,w17,w7,w2,w3,w4],[w23,w16,w0,w7,w2,w3,w4],[w23,w0,w1,w7,w2,w3,w28],[w23,w29,w0,w1,w7,w2,w3],[w0,w1,w2,w5,w15,w9,w4],[w10,w0,w1,w2,w15,w9,w4],[w10,w0,w17,w2,w15,w3,w4],[w10,w16,w0,w2,w15,w3,w4],[w10,w0,w1,w2,w15,w3,w28],[w10,w29,w0,w1,w2,w15,w3],[w0,w1,w79,w5,w15,w3,w4],[w63,w0,w1,w2,w5,w20,w4],[w63,w0,w17,w2,w5,w3,w4],[w63,w16,w0,w2,w5,w3,w4],[w63,w0,w1,w2,w5,w3,w28],[w63,w29,w0,w1,w2,w5,w3],[w0,w1,w204,w2,w5,w9,w4],[w10,w274,w1,w2,w5,w3,w4],[w10,w0,w1,w2,w5,w449,w4],[w244,w0,w1,w2,w5,w9,w4],[w10,w0,w1,w2,w9,w20,w4],[w23,w10,w0,w1,w2,w9,w4],[w0,w1,w2,w5,w152,w9,w4],[w10,w12,w0,w1,w2,w9,w4],[w10,w12,w0,w1,w5,w9,w4],[w10,w0,w1,w2,w9,w41,w4],[w10,w0,w1,w2,w5,w129,w9],[w69,w10,w0,w1,w2,w5,w9],[w12,w0,w1,w5,w3,w9,w4],[w0,w1,w2,w5,w9,w20,w4],[w34,w0,w1,w2,w5,w9,w4],[w69,w0,w1,w2,w5,w3,w9],[w0,w1,w2,w5,w9,w321,w4],[w223,w0,w1,w2,w5,w9,w4],[w12,w0,w1,w2,w5,w9,w4],[w12,w0,w1,w5,w9,w4],[w0,w1,w57,w2,w5,w9,w4],[w54,w0,w1,w2,w5,w9,w4],[w0,w1,w2,w5,w9,w41,w4],[w0,w1,w2,w5,w129,w9,w4],[w0,w1,w2,w5,w129,w9],[w69,w0,w1,w2,w5,w9],[w345,w0,w1,w2,w5,w9,w4],[w10,w0,w1,w79,w5,w3,w4],[w10,w12,w0,w1,w5,w85,w4],[w10,w45,w1,w2,w5,w3,w4],[w10,w0,w49,w2,w5,w3,w4],[w10,w0,w1,w2,w5,w19,w4],[w10,w26,w0,w1,w2,w3,w4],[w10,w0,w1,w2,w19,w4],[w10,w26,w0,w1,w5,w3,w4],[w12,w26,w0,w1,w5,w3,w4],[w10,w12,w45,w1,w5,w3,w4],[w10,w12,w0,w49,w5,w3,w4],[w10,w12,w0,w110,w5,w3,w4],[w10,w12,w0,w1,w5,w19,w4],[w10,w12,w0,w1,w84,w5,w4],[w10,w12,w0,w1,w22,w5,w3],[w10,w58,w0,w1,w5,w3,w4],[w23,w10,w0,w1,w2,w20,w4],[w10,w0,w17,w2,w3,w20,w4],[w10,w16,w0,w2,w3,w20,w4],[w10,w0,w1,w2,w53,w20,w4],[w10,w0,w1,w2,w3,w20,w28],[w10,w29,w0,w1,w2,w3,w20],[w10,w0,w1,w79,w3,w20,w4],[w10,w58,w0,w1,w3,w20,w4],[w34,w10,w0,w1,w2,w20,w4],[w23,w10,w0,w17,w2,w3,w4],[w23,w10,w16,w0,w2,w3,w4],[w23,w10,w0,w1,w2,w3,w28],[w23,w10,w29,w0,w1,w2,w3],[w45,w1,w2,w5,w19,w4],[w45,w1,w2,w84,w5,w4],[w45,w1,w2,w22,w5,w3,w4],[w45,w1,w2,w22,w5,w3],[w12,w45,w161,w2,w5,w3,w4],[w12,w174,w45,w2,w5,w3,w4],[w12,w143,w45,w1,w2,w5,w3],[w45,w1,w2,w5,w3,w20,w4],[w23,w45,w1,w2,w5,w3,w4],[w0,w1,w49,w2,w5,w19,w4],[w0,w1,w49,w2,w22,w5,w3],[w0,w49,w2,w5,w19,w4],[w0,w49,w2,w22,w5,w3,w4],[w0,w49,w2,w22,w5,w3],[w12,w0,w133,w49,w2,w5,w3],[w0,w110,w2,w5,w19,w4],[w0,w110,w2,w22,w5,w3],[w0,w1,w2,w22,w5,w19,w4],[w0,w1,w2,w22,w5,w19],[w23,w0,w1,w2,w5,w19,w4],[w34,w0,w1,w2,w5,w19,w4],[w0,w1,w2,w5,w19,w322,w4],[w54,w0,w1,w2,w5,w19,w4],[w124,w0,w1,w2,w5,w19,w4],[w0,w1,w2,w84,w22,w5,w4],[w0,w1,w2,w84,w22,w5],[w12,w0,w1,w57,w5,w3,w4],[w0,w1,w79,w5,w3,w41,w4],[w0,w17,w79,w2,w5,w3,w4],[w16,w0,w79,w2,w5,w3,w4],[w0,w1,w79,w2,w5,w3,w28],[w29,w0,w1,w79,w2,w5,w3],[w267,w1,w2,w5,w3,w20,w4],[w65,w58,w0,w1,w5,w3,w4],[w23,w58,w0,w1,w2,w5,w4],[w58,w0,w17,w2,w5,w3,w4],[w58,w16,w0,w2,w5,w3,w4],[w58,w0,w1,w2,w5,w53,w4],[w58,w0,w1,w2,w5,w3,w28],[w58,w29,w0,w1,w2,w5,w3],[w34,w58,w0,w1,w2,w5,w4],[w0,w1,w57,w2,w5,w20,w4],[w23,w0,w1,w2,w5,w3,w95],[w54,w0,w1,w61,w5,w3,w4],[w0,w17,w2,w61,w5,w3,w4],[w16,w0,w2,w61,w5,w3,w4],[w0,w1,w2,w61,w5,w3,w28],[w29,w0,w1,w2,w61,w5,w3],[w23,w402,w1,w2,w5,w3,w4],[w23,w0,w1,w2,w5,w3,w123],[w105,w0,w1,w57,w5,w3,w4],[w0,w17,w57,w2,w5,w3,w4],[w16,w0,w57,w2,w5,w3,w4],[w0,w1,w57,w2,w5,w3,w28],[w29,w0,w1,w57,w2,w5,w3],[w0,w1,w181,w311,w3,w4],[w0,w1,w2,w113,w9,w4],[w0,w1,w2,w113,w19,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 692) (nx := stop_x_5) (decHints stop_P 4791 [5778216995015861155,3208531197606522635,4259029490878042335,4264939612427504667,4599299900952166406,5765933413139727089,1437280508988093616,5783761852870881855,13005123650242681199,17600072036907016007,3454823588101618644,4588292805260261118,12888827019721438222,12706115022377471812,4399436341508111553,14965938565061523055,1079681914850114764,17415905260466761676,15967791959275254001,14768425982136414783,1005922159505504623,14757355873888906332,16252102713644743791,2128822398677291441,18424756018988053071,13823517237657178098,1581431031433478427,17536757586899050287,10017678211539028952,1395876128858643217,63607923615412219,339001335129026561,6196591648562241297,5701203864490956272,6869662733657130482,17937949462505725424,18154323595088607473,13833683801874771729,2215763259444698621,1233160685162213149,13771640290942970859,17338590005838410015,7346039345422688021,11462805226721505951,17938293930745388017,8013576284765473009,17359404518171826686,17384190262700198924,18094615300556316537,11461132947089724369,16232627946589775602,11486981289294225734,14920740304473288983,4410413947042401810,14119067410604606449,15288386693102244308,2167162782711586627,2440678316729562063,1347775512457727760,17591586913601436145,5546006041052041524,7853684107523470577,17545920922764907585,127222562309849629,16074544559576838414,4651097449883553408,18268275930138460799,11309024617581691983,17915113676253819951,16105117815555399541,12982540995213270514,5734768560991489858,18405958102149298885,9651975149926482425,11959645119622766476,17373816296738337247,6883188889356142861,16069035893389734905,5007768592545890625,3266502479215386382,18144832452078126159,16117284714121899783,9165939387437599777,1016756970286193140,16858146870596014096,1729223274229862431,17312947342352127871,11469335827504513475,1275677513223511547,5989208903340856383,275023313351012527,17487347556198650324,12627234429108613511,4632883979908065778,9208739754445143872,4629737659337802752,1725654693392136688,17423305474768642527,14973427462778085324,17329821047761198325,13600536305116054813,5642095263414534079,6791784556617680591,2161674447372620865,9160250934557651317,11681768726830849522,17545769413179143487,1837341122951630773,9153374789849326047,17349306104762301690,15927085386167276829,12654262622103753183,15050848526044971764,15479118063275212246,16131283765047062765,5052467582232031841,17681658908350676639,997933305413194525,17421599434759337295,7358305664384340765,8511225789246725932,17897831774681894444,14265540905819473181,17631525599573598687,18041947163944007197,15326264150376706375,4743837685798270129,4908175911924206276,17384422103458902188,7052580760820106781,17748594811689893070,14728737587884706918,2160823471471451918,14635775971666550773,2846217886515264705,6205391022412001531,1509788551275093489,6264941986179995377,1980272050221176561,18329486597368770811,13163789695781826999,6863752964926538753,1949144138297843198,289762956729827588,4949934004257627636,17758220097486310404,12879309552735846343,4806099348166784066,3117250398418745524,4807509225136895924,2159387957116218235,13310584075559940039,12654177348262343089,8991188102446071975,16476611727350318155,18428291927840278452,2157367020515751709,9358203121046892312,4043669340660702704,16138070131794436047,16075178715875903313,633230240467775873,5430651059559071615,14532835123922489163,10148565449941235448,2159247288487239424,584888075076886391,16131066482072092447,15942949347199356545,2161125846565518911,16077531180214955832,9358442493786323585,2161113602849635805,2735252739518926649,481719262485281919,997426229681492447,9510679093915541312,3227106966367231788,17492457809550348036,17578326475161970973,16081449499926585132,8354953339990834817,17426993195602344879,14505929532920234293,5420348928593305082,7642028990476382283,14812328156996807852,18266520856928263674,5709801395095458856,11664265147822653913,14725114875907546610,14728723844035450431,359387222922435342,4597165996560736204,14707833565573266166,70874296133682240,766811230058388980,16070126623261346724,12151238774011594913,13524461542183596219,5377825283077314477,15050935525447950155,17632855940038516551,11050430803742865949,676588171587954523,2157289735604445663,2160779900385250266,842256398119816154,52893235143225531,18022839055968870879,15716982480591511432,1126427377333744095,11664054458248191819,18032688951118117390,9489611266125863709,16094490645587949644,11177354967715280561,12330277072054497759,18207797051008179419,15914333409761614621,17420450076781687263,14893931574884871958,13969919417939507877,5515373127144316400,912840588627391003,5452253087233100714,12302615622657445802,13969900669812064735,13334583096104459764,17634244691878862667,16090054874076511261,6749401580616632257,3361009935703809450,13970090915372530251,13527296083332177397,17790549658280043748,13455537129939401392,6559705958169433051,16088083844768330900,2137591624619113665,13555259011519916079,12302617855285576159,24992084715522891,13334579791434350757,814777401914292876,17345309106660495583,17341879614533794845,18289198350058097933,15123011719483297053,5556865597963050481,17785241857051447775,2458591258706279709,4513963482728496570,16078482535364667711,12373307783517172433,16118013336963728890,15123046837783346129,18140167107954679292,2160832677454522918,1918534316105785309,5556862622603777018,1922704847146973707,16095140079015227404,16878961413088871137,12264135085746167283,18279017954532253627,2159724371334000874,17996911524868943774,16135304540678241821,1017234338877406433,17383311949236872954,12875144440537392106,13482399658322025249,12256255706381622075,13740963297877930779,13451319127477547953,12804785636921251377,3583367432996785777,2169392633231383313,3039279807067052834,16932886564076106267,15122978907973356315,12768182276370313003,12857668572970425249,1962191968793402877,8663675340232268663,12943409339596241368,3475245291680312130,17511088127563784671,4193048766719856413,17428714070599659999,1998361768135733425,1294155644573703995,1953311122759212859,5700980923477990899,17866306865092489695,17374697094017834769,16077320656821103645,1869520790364469729,800359921510906327,361336715003949114,13470793903656712197,17428724656954612545,846428190047935995,411181193489658034,2160867861479682527,17428659261487664095,16068891042790710782,3311751034553892081,16131645306965787648,12755002302656278530,13831081191214679108,3310220816293037125,14779471730159860480,4259028371410460187,14761895980957383628,14757410652128330684,11581746072678878428,17295563146678438734,1081711493479342125,17582861825038364159,16091412003228176429,17871091977896830722,4624627282627760173,795900665270764255,10389234452688123231,13847989115231902481,16127440817426992027,795993839415049730,12687449254193332959,1237918846711795465,17375219349957251807,17345898596779720749,3314385031407939885,16163751049541890113,820489742564011504,17357077164127656715,16118715093417431341,3313825653042577154,860238040597192673,12870637021460107999,3312907849108041213,16113211160964292544,16087618736080404226,17375695852105020434,2462889246473451729,18019710873696871135,3312913399049395538,2512921928005771040,7074580119792266739,1088493980870976223,3313544177468452340,2169392633114041841,15110615658154545593,16077245998206931889,910340599917436576,3405336641847671131,4270451258187267394,13310865265995227871,12803931253660955832,13545403520099789360,795922925510992607,2183034354930999179,18082157501354129931,1877068570113831051,12880503991269929392,1310271703575834110,5598501367964584779,2139737363016925595,860801033281700122,16076428099179262687,8003791489042849842,12732978732073047797,3665661408674011968,13096662996136603664,16104884472449313211,17846390908554965554,807039280783272733,15842779325170490120,3175208212531784833,9525921411857386992,16085541950911165151,2194295062214546738,13525351174718020386,13275348146733630397,18076564738461678465,18285137561994879789,1445483054556672813,12881072135148614367,411030131398730269,12252786832336503883,17994188246863688160,3311192679685120813,3310552244131444851,4263802412977926146,4251756179813515976,13885188848584601823,16110270805675019045,3310461336205261362,3665898408363876291,3313579361934638015,1228355354653489668,4818812964367626431,13992109284872433139,18312444724922172127,14786126177041904173,16106048715911081461,13766371266001762626,12734417516286455281,11197636711215803888,3665820033721764619,11172194455254281723,2157539828872295103,868616573906049981,13887204452067721951,5971527033781287678,17343684519441314498,5971685342294293330,16122937197075901939,1445404491135259474,4818641529062776027,14898684710581620418,13669215150328169166,5971732652367102201,5971636963790479140,5971670388226313140,13209866171327000053,13007853624730173250,3310247168406007284,3311504919962509189,4818640818423390069,339059896562156222,3117699494145437172,5405644661873303501,4952924811675172036,13021364463652031492,16076815890976621748,11676502522502062674,1445422500186276545,3189443514042813198,16514135040530330335,16088194131525583280,1964904600590683986,16148583418053991172,124325875838341553,13023665939077071280,4399438161321638661,13510150997499681787,12804526347768245307,17393709903610052733,17465767501942949421,7124635365524846125,12994624342189886276,5425505367543393780,3314264355131239924,10821574533981593462,16090032583686644447,14280344196517534562,3312506238999604721,18216996918530334630,13527610133091149597,16138136865152285104,3189868443514703714,13867391583851213535,17469201243709058558,17603427648685463085,4949528269724854061,5415347636700148447,8277364652755435588,13813614141711336627,13536491367629369789,17758501846201905775,2159959200308610861,3312523830635467022,18289038019878117271,17086084634063379399,85002959144999691,12817109059127139291,14352406529186741124,15505315039439183882,868132865112286767,16072116391308998324,16029119472450190962,8277354378593284287,1742323556198919677,11177383523658789599,1005009561447678911,9430304713169825804,3187410743808148164,13919597502664835807,3170734451322646706,3209334032625229584,12944255017095863132,16658241638661557923,5371519119386168247,12943351599912088287,1838277373899881123,12911723572008893360,18051235803899300768,14424462820555601965,12950256321733475116,16135403703719084739,18339465871949482370,17763005560996945714,2257133306269136941,17492755639702404081,3310927612769737005,16096760061024414761,17382520120829920818,13190502013296392493,3198561647303831675,3314616199660475103,16100928812639525650,7578989478708970898,10583354334397796794,12734370908035689975,14496519383811698160,18416028018863346399,17411724891335363117,1886430600279858449,17022458813761168095,13974321861955077048,17072068921549308852,1972273425232432684,4277323687051324430,1982888815351268040,10316651023610343903,9430405828097023482,8210875446294359546,5977318727448727099,16087124787254638367,17952156939147392945,1948711990498916909,3310887754918731255,11736251083983609658,14568577046569168377,11736165030930784991,13520614478670853048,3314546930432486899,4317313768760490970,11185021665752047419,11791316882040533471,4193056052752917306,12951448936893096671,12889246935069477985,16869127384450080240,13202780263944617152,14173637049842531531,16076494584034606508,2158398212619871922,17594291806531608325,13308945225812729683,13381002819800446460,8876015280367676924,16108019064399321887,14545416095242516561,16126751646837563138,841275249681496498,18094667449560931825,18406738532631260204,12804510879292836653,14640622603109871089,5849600038651593183,17708399029496165087,18189836713570809885,12889219798814910493,17714557892323716607,15356695024159816493,18016865934605408895,16086327873254730797,2161026191726605250,5740317933984595822,16090224332027943162,3312611791348824033,16117307717191666468,16725802079501548482,2170169608874685839,17456761311118090719,16139825715043326253,12298800553849983186,17497292818706449119,838306008790699053,4408452026603380922,17785523469735482079,12253023748038325533,15194930935294368523,15027718061138316551,16072511247427120624,3312910858495850194,13631818208434642861,16131100008128896779,17090597442095369938,1021751772613501663,2157239344042996916,16347818355045895150,16121656016494262466,16135867436882590002,3313016410823587042,801128340632091502,9092198870207947487,3310383095530532346,16117870667682012558,16347971822524087266,17634705582271114748,15326264927528676909,18138998198836735473,17500895470373805357,3665826548761439728,4552561923284479486,16117751806171996895,12592591914295753698,338531601703686367,12321053830894108812,3312984540043881969,3313010151307534159,17500828920183971827,3310344681334713847,3360233839257320079,18082760694967754717,3313447202833022765,17359818752953343791,16070019913319661357,17500719461933456882,13446621685382843310,2323277981721574896,14352399438712079327,832934982147050251,17727258093990596363,16109444002530422845,16102952497346968067,13380404549840138402,2158843664123575803,16071952518833495849,3314372110842723587,1431882164245618637,2746619713951972850,18006200341102825951,16072126290389306276,4465340880936367635,13408305745148108689,1431875351841995184,16230406893913325051,13534125404049400287,17491886480063970233,8277599888464617005,16073978121641991160,4463106674700188018,2585049959678271266,1314486229435624946,17520093215237829343,17345828228304199435,4464232571516009003,7052481151933603666,13447950951539875317,1315859361858369968,1387917454381163487,1459975117138633695,1604090236495078367,17817048963748406239,4463081920786673483,4463082358638120370,7124426064414117298,1432094370173280013,13024759759065008971,16302464487952367092,5423116183077262303,14926018874758341599,10101004222849560062,17492296590975540060,16093877373985564717,3312699750485979443,3737758729762594028,16073578927943269875,4467398067643873810,7151149486778097747,9456981762467159852,3737966332884902367,17875595460961235658,3737920886715703128,3737725962119495165,3543753755617148415,17529099521407783647,16115601255834797117,16097059099722775953,4890887773067261763,4467222146187129545,18359842931711261523,2967297671945831485,4890878675240869676,14127581957028004095,16074822563404726514,13482542680499945410,3327075172716037135,3185520429870357275,16069986362294588127,13920051606646030178,16112651578426078175,4465969375257148914,827586945509989123,17677718203543925727,16106347774833812797,17343557340661218145,16110851361576264509,11888469336634817107,18398295078419125215,16119295632352473917,4466783441332858979,7196720584927207190,8948088632918752754,17312927568222184415,16074541136825239101,4463458516576628835,4818647358200078118,7196495347765689850,4465428840359124758,16076271631533470102,16111132825050019683,1973666327541183267,7196500845320233951,4466689450983177724,795811251809804278,4463325182353620394,4463262826511982343,18284859996239497990,14703672738891814461,16086266597777129695,12816980438320804211,18136686052028857844,12451562320732087837,17614667995932115116,16102407121401763645,17902898455344362913,17345983040435623741,14610835271592908349,7420370741074804218,11578962229658111180,792716322810957306,16114073022397309919,4466853810379029363,12732630381133352167,2157429896553406649,13544362560110976874,1428716970632035825,16073705776907661489,4463266448238575475,17691229275606474552,9502410761896740925,17418630599036583411,1462394711641777725,4463516097630691276,4466657431375830920,1838559144903434104,3313442628361399793,9502335527389617926,12976035870405426107,9502336982598565364,18267689799728974668,1218291803354133053,18339748360572601311,3173135531914360893,13876680258083587039,13405838511025926590,13097508686303310049,176685084553697]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 1178 = stop_d_6.length := by decide +kernel
def stop_d_7 : List (List Nat) := [[w0,w1,w2,w6,w187,w8,w4],[w18,w0,w1,w2,w6,w187,w4],[w109,w98,w2,w6,w3,w4],[w383,w0,w2,w6,w3,w4],[w109,w1,w11,w2,w6,w3,w4],[w109,w1,w13,w2,w6,w3,w4],[w109,w1,w2,w5,w6,w3,w4],[w109,w1,w2,w5,w3,w4],[w39,w109,w1,w2,w3,w4],[w0,w1,w11,w2,w134,w6,w3,w4],[w0,w1,w11,w2,w92,w5,w3,w4],[w35,w0,w1,w2,w92,w6,w3,w4],[w0,w1,w13,w2,w163,w6,w3,w4],[w0,w1,w2,w236,w6,w3,w4],[w0,w1,w2,w163,w5,w3,w4],[w0,w1,w2,w134,w5,w6,w3],[w0,w1,w2,w134,w5,w3],[w0,w1,w2,w236,w5,w6,w3,w4],[w221,w0,w1,w2,w5,w6,w3,w4],[w221,w0,w1,w2,w6,w3,w4],[w0,w1,w7,w2,w92,w5,w3,w4],[w10,w0,w1,w2,w92,w5,w3,w4],[w0,w1,w2,w236,w5,w3,w4],[w221,w0,w1,w2,w5,w3,w4],[w0,w1,w111,w2,w6,w3,w4],[w0,w1,w127,w11,w2,w3,w4],[w0,w1,w127,w13,w2,w6,w3,w4],[w30,w0,w1,w127,w2,w6,w3,w4],[w0,w1,w127,w2,w5,w3,w4],[w1,w128,w2,w6,w3,w4],[w0,w1,w89,w11,w2,w6,w3,w4],[w33,w0,w1,w89,w2,w6,w3,w4],[w0,w1,w89,w13,w2,w6,w3],[w0,w1,w89,w2,w5,w6,w3],[w0,w1,w89,w2,w5,w3],[w21,w46,w0,w2,w5,w3],[w14,w46,w0,w1,w2,w6,w3,w4],[w46,w0,w1,w11,w2,w5,w3,w4],[w46,w0,w1,w2,w22,w6,w3,w4],[w33,w46,w0,w1,w2,w5,w3,w4],[w35,w46,w0,w1,w2,w6,w3,w4],[w46,w0,w1,w42,w2,w6,w3,w4],[w0,w1,w2,w5,w6,w165,w3,w4],[w0,w1,w2,w6,w165,w3,w4],[w0,w1,w111,w2,w5,w6,w3,w4],[w0,w1,w2,w5,w165,w3,w4],[w0,w1,w111,w2,w5,w3,w4],[w46,w0,w1,w7,w2,w5,w3,w4],[w46,w0,w1,w2,w5,w15,w3,w4],[w10,w46,w0,w1,w2,w5,w3,w4],[w12,w46,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w6,w319,w8,w4],[w50,w0,w1,w7,w2,w5,w3,w4],[w50,w0,w1,w2,w5,w15,w3,w4],[w10,w50,w0,w1,w2,w5,w3,w4],[w12,w50,w0,w1,w2,w5,w3,w4],[w21,w0,w2,w6,w32,w8,w4],[w21,w0,w2,w5,w3,w32],[w0,w1,w2,w6,w32,w56,w4],[w14,w0,w1,w2,w6,w3,w32,w4],[w0,w1,w11,w6,w32,w8,w4],[w0,w1,w11,w2,w5,w3,w32,w4],[w0,w1,w2,w22,w6,w3,w32,w4],[w33,w0,w1,w6,w32,w8,w4],[w33,w0,w1,w2,w5,w3,w32,w4],[w36,w1,w2,w6,w32,w8,w4],[w0,w55,w2,w6,w32,w8,w4],[w0,w1,w293,w2,w6,w8,w4],[w0,w1,w13,w6,w32,w8,w4],[w30,w0,w1,w6,w32,w8,w4],[w0,w1,w2,w305,w6,w8,w4],[w0,w1,w2,w5,w6,w32,w8,w4],[w0,w1,w2,w5,w32,w8,w4],[w39,w0,w1,w2,w32,w8,w4],[w0,w1,w2,w6,w76,w8,w4],[w0,w1,w2,w6,w32,w37,w8,w4],[w35,w0,w1,w2,w6,w3,w32,w4],[w0,w1,w2,w6,w32,w73,w4],[w0,w1,w42,w2,w6,w3,w32,w4],[w0,w1,w2,w5,w6,w32,w20,w4],[w0,w1,w2,w6,w32,w20,w4],[w0,w1,w7,w2,w5,w3,w32,w4],[w0,w1,w2,w5,w15,w3,w32,w4],[w10,w0,w1,w2,w5,w3,w32,w4],[w12,w0,w1,w2,w5,w3,w32,w4],[w0,w1,w2,w5,w32,w20,w4],[w0,w1,w2,w5,w3,w76],[w1,w2,w6,w3,w77,w4],[w1,w31,w2,w6,w3,w8,w4],[w18,w1,w31,w2,w6,w3,w4],[w1,w31,w2,w5,w3],[w0,w1,w2,w6,w3,w454,w4],[w255,w0,w1,w2,w6,w3,w8,w4],[w0,w1,w2,w6,w320,w8,w4],[w259,w0,w1,w2,w6,w3,w8,w4],[w18,w0,w27,w1,w2,w6,w8,w4],[w0,w27,w1,w2,w5,w3,w8],[w18,w0,w27,w1,w2,w5,w3],[w0,w27,w2,w5,w68,w3],[w0,w27,w1,w7,w2,w5,w3],[w0,w27,w1,w2,w5,w15,w3],[w10,w0,w27,w1,w2,w5,w3],[w12,w0,w27,w1,w2,w5,w3],[w0,w27,w1,w2,w5,w3,w20],[w23,w0,w27,w1,w2,w5,w3],[w228,w1,w11,w2,w6,w3,w4],[w33,w228,w1,w2,w6,w3,w4],[w0,w1,w290,w2,w6,w3,w4],[w372,w0,w1,w2,w6,w3,w4],[w0,w1,w11,w2,w164,w3,w4],[w0,w1,w2,w435,w6,w3,w4],[w33,w0,w1,w2,w164,w3,w4],[w359,w0,w1,w2,w6,w3,w4],[w0,w1,w426,w2,w6,w3,w4],[w0,w1,w290,w2,w164,w3,w4],[w357,w0,w1,w2,w164,w3,w4],[w386,w1,w2,w6,w3,w4],[w0,w1,w183,w2,w6,w3,w326,w4],[w0,w1,w2,w6,w3,w326,w4],[w344,w0,w1,w2,w6,w3,w4],[w0,w1,w183,w2,w6,w3,w8,w4],[w0,w1,w183,w6,w3,w8,w4],[w18,w0,w1,w183,w6,w3,w4],[w0,w1,w2,w215,w3,w8,w4],[w18,w0,w1,w2,w215,w3,w4],[w0,w1,w2,w6,w312,w8,w4],[w0,w1,w2,w6,w3,w167,w8,w4],[w0,w1,w2,w6,w3,w167,w4],[w21,w18,w0,w1,w2,w6,w8,w4],[w21,w0,w1,w2,w5,w3,w8],[w21,w18,w0,w1,w2,w5,w3],[w0,w1,w2,w5,w184,w3],[w21,w74,w0,w2,w5,w3],[w21,w0,w1,w7,w2,w5,w3],[w21,w0,w1,w2,w5,w15,w3],[w21,w10,w0,w1,w2,w5,w3],[w21,w12,w0,w1,w2,w5,w3],[w21,w0,w1,w2,w5,w3,w20],[w21,w23,w0,w1,w2,w5,w3],[w262,w1,w11,w2,w6,w3,w4],[w0,w1,w11,w2,w212,w6,w3,w4],[w0,w1,w11,w2,w301,w5,w3,w4],[w0,w1,w206,w11,w2,w6,w3,w4],[w14,w198,w0,w1,w2,w6,w3,w4],[w198,w0,w1,w11,w2,w5,w3,w4],[w0,w1,w11,w2,w22,w3,w4],[w33,w0,w1,w7,w2,w3,w4],[w33,w14,w0,w1,w2,w3,w4],[w70,w0,w1,w2,w6,w56,w4],[w0,w1,w7,w2,w6,w3,w56,w4],[w155,w0,w1,w2,w6,w3,w56,w4],[w18,w0,w1,w11,w6,w56,w4],[w25,w0,w1,w11,w2,w56,w4],[w0,w1,w11,w2,w5,w3,w56,w4],[w34,w0,w1,w11,w2,w6,w56,w4],[w0,w1,w11,w2,w6,w3,w188,w4],[w18,w0,w1,w2,w6,w56,w4],[w0,w1,w13,w2,w6,w3,w56,w4],[w101,w0,w1,w2,w6,w3,w56,w4],[w0,w1,w2,w5,w3,w56,w4],[w34,w0,w1,w2,w6,w56,w4],[w0,w1,w2,w6,w3,w188,w56,w4],[w0,w1,w2,w6,w3,w188,w4],[w333,w0,w1,w2,w6,w3,w56,w4],[w241,w0,w1,w2,w6,w3,w4],[w70,w0,w1,w11,w6,w8,w4],[w70,w0,w1,w11,w2,w5,w3,w4],[w54,w0,w1,w2,w6,w3,w4],[w0,w1,w2,w6,w3,w95,w4],[w70,w0,w17,w2,w6,w3,w4],[w70,w16,w0,w2,w6,w3,w4],[w70,w0,w1,w2,w6,w3,w4,w28],[w70,w29,w0,w1,w2,w6,w3,w4],[w70,w0,w1,w2,w6,w8,w4],[w70,w0,w1,w2,w5,w3,w4],[w35,w0,w1,w11,w2,w3,w4],[w0,w1,w11,w2,w6,w3,w48,w4],[w0,w1,w7,w2,w6,w3,w190],[w14,w0,w1,w7,w2,w6,w3,w4],[w14,w0,w1,w7,w2,w6,w3],[w0,w1,w7,w11,w6,w3,w8,w4],[w25,w0,w1,w7,w11,w2,w3,w4],[w0,w1,w7,w11,w2,w5,w3,w4],[w0,w17,w7,w2,w6,w3,w4],[w16,w0,w7,w2,w6,w3,w4],[w0,w1,w7,w2,w6,w3,w53,w4],[w10,w0,w1,w7,w6,w3,w4],[w35,w0,w1,w7,w2,w3,w4],[w0,w1,w7,w2,w6,w3,w48,w4],[w0,w1,w2,w6,w3,w48,w4],[w0,w1,w7,w2,w6,w3,w8,w4],[w0,w1,w7,w6,w3,w8,w4],[w18,w0,w1,w7,w6,w3,w4],[w30,w0,w1,w7,w2,w6,w3,w4],[w25,w0,w1,w7,w2,w3,w4],[w34,w0,w1,w7,w2,w6,w3,w4],[w0,w1,w11,w2,w5,w3,w190],[w0,w1,w11,w2,w112,w3,w4],[w0,w1,w11,w2,w51,w3,w4],[w0,w1,w11,w2,w6,w3,w313,w4],[w0,w1,w11,w2,w6,w313,w4],[w155,w14,w0,w1,w2,w6,w3],[w155,w0,w1,w11,w6,w3,w8,w4],[w155,w25,w0,w1,w11,w2,w3,w4],[w38,w1,w11,w2,w6,w3,w4],[w0,w104,w11,w2,w6,w3,w4],[w14,w0,w1,w11,w2,w5,w3,w4],[w14,w0,w1,w11,w2,w5,w3],[w14,w38,w1,w2,w6,w3,w4],[w38,w1,w2,w6,w3,w4],[w14,w0,w1,w104,w2,w6,w3,w4],[w14,w0,w104,w2,w6,w3,w4],[w14,w0,w75,w2,w6,w3,w4],[w12,w14,w0,w1,w2,w3,w4],[w0,w1,w2,w6,w3,w316,w4],[w14,w0,w1,w6,w3,w8,w4],[w18,w14,w0,w1,w6,w3,w4],[w14,w0,w1,w13,w2,w6,w3,w4],[w14,w0,w1,w13,w2,w6,w3],[w101,w14,w0,w1,w2,w6,w3],[w25,w14,w0,w1,w2,w3,w4],[w14,w0,w1,w2,w5,w3,w4],[w14,w0,w1,w2,w5,w3],[w34,w14,w0,w1,w2,w6,w3,w4],[w36,w1,w11,w2,w6,w3,w4],[w43,w0,w11,w2,w6,w3,w4],[w18,w0,w1,w11,w6,w8,w4],[w0,w1,w11,w13,w6,w3,w8,w4],[w101,w0,w1,w11,w6,w3,w8,w4],[w25,w0,w1,w11,w2,w8,w4],[w0,w1,w11,w2,w5,w3,w8,w4],[w34,w0,w1,w11,w2,w6,w8,w4],[w0,w1,w11,w2,w6,w3,w37,w4],[w36,w1,w11,w6,w3,w8,w4],[w0,w55,w11,w6,w3,w8,w4],[w43,w0,w11,w6,w3,w8,w4],[w25,w0,w1,w11,w8,w4],[w0,w1,w11,w5,w3,w8,w4],[w34,w0,w1,w11,w6,w8,w4],[w0,w1,w11,w6,w3,w37,w8,w4],[w69,w0,w1,w11,w6,w3,w8,w4],[w18,w0,w1,w11,w2,w5,w3,w4],[w18,w0,w1,w11,w5,w3,w4],[w0,w1,w11,w2,w6,w3,w73,w4],[w25,w0,w1,w11,w13,w2,w3,w4],[w0,w1,w11,w13,w2,w5,w3,w4],[w0,w1,w11,w2,w6,w3,w100,w4],[w0,w1,w11,w2,w6,w100,w4],[w101,w25,w0,w1,w11,w2,w3,w4],[w47,w1,w11,w2,w6,w3,w4],[w0,w71,w11,w2,w6,w3,w4],[w30,w0,w1,w11,w2,w5,w3,w4],[w23,w0,w1,w11,w2,w3,w4],[w0,w1,w11,w2,w5,w68,w3,w4],[w74,w0,w1,w11,w2,w5,w3,w4],[w0,w1,w11,w2,w5,w112,w3,w4],[w12,w0,w1,w11,w2,w5,w3,w4],[w0,w1,w11,w2,w5,w15,w3,w4],[w0,w1,w11,w5,w15,w3,w4],[w0,w1,w11,w15,w3,w4],[w10,w0,w1,w11,w2,w5,w3,w4],[w10,w0,w1,w11,w5,w3,w4],[w0,w1,w11,w2,w5,w3,w20,w4],[w0,w1,w11,w2,w3,w20,w4],[w23,w0,w1,w11,w2,w5,w3,w4],[w34,w0,w1,w11,w2,w5,w3,w4],[w0,w1,w181,w2,w6,w3,w4],[w373,w0,w1,w2,w6,w3,w4],[w0,w1,w11,w2,w113,w3,w4],[w0,w1,w205,w2,w22,w6,w3,w4],[w33,w0,w1,w133,w2,w6,w3,w4],[w33,w0,w1,w205,w2,w5,w3,w4],[w0,w17,w2,w6,w3,w86,w4],[w16,w0,w2,w6,w3,w86,w4],[w0,w1,w2,w6,w3,w86,w4,w28],[w29,w0,w1,w2,w6,w3,w86,w4],[w0,w1,w2,w5,w3,w86,w4],[w0,w1,w2,w6,w86,w4,w192],[w124,w0,w1,w2,w6,w3,w4],[w403,w1,w2,w6,w3,w4],[w0,w1,w2,w6,w3,w123,w4],[w96,w0,w17,w2,w6,w3,w4],[w96,w16,w0,w2,w6,w3,w4],[w96,w0,w1,w2,w6,w3,w4,w28],[w96,w29,w0,w1,w2,w6,w3,w4],[w96,w0,w1,w2,w5,w3,w4],[w45,w1,w2,w6,w3,w4],[w0,w1,w2,w6,w19,w4],[w33,w0,w1,w2,w5,w3,w330],[w33,w0,w1,w2,w51,w3,w4],[w33,w0,w1,w7,w2,w22,w3,w4],[w33,w0,w1,w2,w22,w5,w3,w4],[w33,w0,w1,w2,w22,w5,w3],[w0,w1,w2,w22,w303,w6,w3,w4],[w256,w0,w1,w2,w22,w6,w3,w4],[w0,w1,w22,w6,w3,w8,w4],[w18,w0,w1,w22,w6,w3,w4],[w0,w1,w7,w2,w22,w3,w4],[w0,w1,w2,w22,w6,w3,w189,w4],[w0,w1,w2,w6,w3,w189,w4],[w124,w0,w1,w2,w22,w6,w3,w4],[w0,w1,w2,w22,w5,w3,w4],[w0,w1,w2,w22,w5,w3],[w34,w0,w1,w2,w22,w6,w3,w4],[w33,w0,w1,w5,w3,w8,w4],[w34,w33,w0,w1,w6,w8,w4],[w18,w33,w0,w1,w5,w3,w4],[w0,w1,w13,w2,w6,w448,w3,w4],[w33,w0,w1,w13,w2,w5,w3,w4],[w33,w0,w1,w2,w6,w100,w4],[w33,w0,w1,w2,w5,w51,w3,w4],[w33,w0,w1,w7,w2,w5,w3,w4],[w33,w0,w1,w2,w5,w68,w3,w4],[w33,w74,w0,w1,w2,w5,w3,w4],[w33,w0,w1,w5,w15,w3,w4],[w10,w33,w0,w1,w2,w5,w3,w4],[w10,w33,w0,w1,w2,w3,w4],[w10,w33,w0,w1,w5,w3,w4],[w33,w0,w1,w2,w5,w3,w20,w4],[w23,w33,w0,w1,w2,w5,w3,w4],[w34,w33,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w436,w6,w3,w4],[w33,w0,w1,w2,w113,w3,w4],[w142,w36,w2,w6,w3,w8,w4],[w156,w36,w2,w6,w3,w8,w4],[w242,w36,w1,w2,w6,w8,w4],[w36,w55,w2,w6,w3,w4],[w43,w36,w2,w6,w3,w4],[w36,w1,w13,w6,w3,w8,w4],[w25,w36,w1,w2,w6,w8,w4],[w36,w1,w2,w72,w6,w3,w4],[w36,w1,w2,w5,w6,w3,w8,w4],[w36,w1,w2,w5,w3,w8,w4],[w108,w36,w1,w2,w6,w3,w8,w4],[w39,w36,w1,w2,w3,w8,w4],[w34,w36,w1,w2,w6,w8,w4],[w36,w1,w2,w6,w3,w37,w4],[w142,w36,w2,w6,w3,w4],[w156,w36,w2,w6,w3,w4],[w36,w1,w13,w2,w6,w3,w4],[w36,w1,w2,w5,w6,w3,w4],[w36,w1,w2,w5,w3,w4],[w39,w36,w1,w2,w3,w4],[w0,w55,w2,w6,w187,w8,w4],[w0,w55,w13,w6,w3,w8,w4],[w25,w0,w55,w2,w6,w8,w4],[w0,w55,w2,w72,w6,w3,w4],[w0,w55,w2,w5,w6,w3,w8,w4],[w0,w55,w2,w5,w3,w8,w4],[w39,w0,w55,w2,w3,w8,w4],[w34,w0,w55,w2,w6,w8,w4],[w0,w55,w2,w6,w3,w37,w4],[w43,w0,w13,w6,w3,w8,w4],[w25,w43,w0,w2,w6,w8,w4],[w43,w0,w2,w72,w6,w3,w4],[w43,w0,w2,w5,w6,w3,w8,w4],[w43,w0,w2,w5,w3,w8,w4],[w108,w43,w0,w2,w6,w3,w8,w4],[w39,w43,w0,w2,w3,w8,w4],[w34,w43,w0,w2,w6,w8,w4],[w43,w0,w2,w6,w3,w37,w4],[w43,w0,w13,w2,w6,w3,w4],[w43,w0,w2,w5,w6,w3,w4],[w43,w0,w2,w5,w3,w4],[w39,w43,w0,w2,w3,w4],[w66,w0,w1,w2,w6,w8,w4],[w18,w0,w1,w13,w6,w8,w4],[w18,w0,w1,w2,w5,w6,w8,w4],[w18,w0,w1,w2,w5,w8,w4],[w108,w18,w0,w1,w2,w6,w8,w4],[w18,w39,w0,w1,w2,w8,w4],[w35,w0,w1,w2,w6,w3,w8,w4],[w25,w0,w1,w13,w2,w6,w8,w4],[w0,w1,w13,w2,w72,w6,w3,w4],[w0,w1,w13,w2,w5,w3,w8,w4],[w39,w0,w1,w13,w2,w3,w8,w4],[w34,w0,w1,w13,w2,w6,w8,w4],[w0,w1,w7,w13,w6,w3,w8,w4],[w35,w0,w1,w13,w6,w3,w8,w4],[w35,w0,w1,w6,w3,w8,w4],[w66,w0,w1,w13,w6,w8,w4],[w25,w0,w1,w13,w6,w8,w4],[w0,w1,w13,w72,w6,w3,w8,w4],[w0,w1,w13,w5,w6,w3,w8,w4],[w0,w1,w13,w5,w3,w8,w4],[w39,w0,w1,w13,w3,w8,w4],[w34,w0,w1,w13,w6,w8,w4],[w0,w1,w2,w51,w6,w3,w8,w4],[w0,w1,w2,w51,w3,w8,w4],[w0,w1,w2,w6,w100,w8,w4],[w101,w25,w0,w1,w2,w6,w8,w4],[w101,w0,w1,w2,w72,w6,w3,w4],[w0,w1,w42,w6,w3,w8,w4],[w25,w30,w0,w1,w6,w8,w4],[w30,w0,w1,w5,w6,w3,w8,w4],[w30,w0,w1,w5,w3,w8,w4],[w39,w30,w0,w1,w3,w8,w4],[w34,w30,w0,w1,w6,w8,w4],[w23,w0,w1,w2,w6,w8,w4],[w25,w0,w1,w2,w72,w8,w4],[w25,w0,w1,w2,w5,w8,w4],[w25,w0,w1,w2,w6,w37,w8,w4],[w69,w25,w0,w1,w2,w6,w8,w4],[w0,w1,w2,w62,w6,w3,w8,w4],[w0,w1,w2,w72,w5,w3,w8,w4],[w0,w1,w2,w72,w6,w3,w37,w4],[w69,w0,w1,w2,w72,w6,w3,w4],[w0,w1,w2,w62,w72,w6,w3,w4],[w0,w1,w2,w62,w6,w3,w4],[w332,w0,w1,w2,w72,w6,w3,w4],[w195,w0,w1,w2,w6,w3,w4],[w0,w1,w2,w72,w5,w3,w4],[w0,w1,w7,w5,w6,w3,w8,w4],[w10,w0,w1,w2,w6,w3,w8,w4],[w12,w0,w1,w5,w6,w3,w8,w4],[w23,w0,w1,w2,w5,w6,w8,w4],[w0,w1,w2,w62,w5,w6,w3,w4],[w0,w1,w2,w5,w6,w3,w41,w4],[w105,w0,w1,w2,w5,w6,w3,w4],[w40,w0,w1,w2,w5,w6,w3,w4],[w40,w0,w1,w2,w6,w3,w8,w4],[w40,w0,w1,w2,w6,w3,w4],[w34,w0,w1,w2,w5,w6,w8,w4],[w0,w1,w2,w5,w6,w3,w37,w8],[w0,w1,w2,w5,w6,w3,w37,w4],[w0,w1,w2,w5,w6,w3,w37],[w69,w0,w1,w2,w5,w6,w3,w8],[w136,w0,w1,w2,w5,w6,w3,w4],[w0,w1,w7,w2,w5,w3,w8,w4],[w0,w1,w7,w5,w3,w8,w4],[w10,w0,w1,w2,w5,w3,w8,w4],[w12,w0,w1,w5,w3,w8,w4],[w23,w0,w1,w2,w5,w8,w4],[w0,w1,w2,w62,w5,w3,w8,w4],[w0,w1,w2,w62,w5,w3,w4],[w0,w1,w2,w5,w3,w41,w4],[w105,w0,w1,w2,w5,w3,w4],[w40,w0,w1,w2,w5,w3,w8,w4],[w40,w0,w1,w2,w5,w3,w4],[w34,w0,w1,w2,w5,w8,w4],[w0,w1,w2,w5,w3,w37,w8,w4],[w0,w1,w2,w5,w3,w37,w8],[w0,w1,w2,w5,w3,w37,w4],[w0,w1,w2,w5,w3,w37],[w69,w0,w1,w2,w5,w3,w8],[w136,w0,w1,w2,w5,w3,w4],[w0,w1,w150,w2,w6,w3,w8,w4],[w0,w1,w150,w6,w3,w8,w4],[w0,w1,w2,w6,w314,w8,w4],[w0,w1,w2,w6,w3,w217,w8,w4],[w0,w1,w2,w6,w3,w217,w4],[w108,w0,w1,w2,w6,w3,w37,w8],[w108,w0,w1,w2,w6,w3,w37],[w34,w39,w0,w1,w2,w8,w4],[w39,w0,w1,w2,w3,w37,w8,w4],[w39,w0,w1,w2,w3,w37,w4],[w136,w39,w0,w1,w2,w3,w4],[w0,w1,w292,w2,w6,w8,w4],[w0,w1,w2,w304,w6,w8,w4],[w34,w0,w1,w2,w6,w37,w8,w4],[w34,w0,w1,w2,w6,w37,w8],[w69,w34,w0,w1,w2,w6,w8],[w97,w0,w1,w2,w6,w3,w8,w4],[w66,w0,w1,w2,w6,w37,w8,w4],[w0,w1,w2,w62,w6,w3,w37,w4],[w97,w0,w1,w2,w6,w3,w37,w4],[w97,w0,w1,w2,w6,w3,w4],[w0,w1,w2,w121,w6,w3,w8,w4],[w0,w1,w2,w121,w3,w8,w4],[w273,w1,w2,w6,w3,w4],[w0,w1,w2,w306,w6,w3,w4],[w136,w0,w17,w2,w6,w3,w4],[w136,w16,w0,w2,w6,w3,w4],[w70,w18,w0,w1,w2,w5,w3,w4],[w0,w17,w2,w93,w6,w3,w4],[w16,w0,w2,w93,w6,w3,w4],[w0,w1,w2,w93,w6,w3,w4,w28],[w29,w0,w1,w2,w93,w6,w3,w4],[w222,w0,w1,w2,w6,w3,w4],[w0,w1,w2,w93,w5,w3,w4],[w18,w0,w1,w2,w6,w73,w4],[w66,w18,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w213,w6,w3,w4],[w66,w0,w1,w2,w6,w73,w4],[w66,w0,w17,w2,w6,w3,w4],[w66,w16,w0,w2,w6,w3,w4],[w66,w0,w1,w2,w5,w6,w3,w4],[w66,w0,w1,w2,w5,w3,w4],[w66,w39,w0,w1,w2,w3,w4],[w18,w0,w1,w2,w444,w3,w4],[w18,w0,w1,w2,w6,w100,w4],[w0,w17,w2,w6,w3,w122,w4],[w16,w0,w2,w6,w3,w122,w4],[w126,w0,w1,w2,w6,w3,w122,w4],[w1,w2,w6,w3,w456,w4],[w194,w0,w1,w2,w6,w3,w4],[w0,w1,w2,w5,w6,w3,w122,w4],[w0,w1,w2,w5,w3,w122,w4],[w39,w0,w1,w2,w3,w122,w4],[w18,w35,w0,w1,w2,w6,w3,w4],[w18,w0,w1,w13,w2,w5,w3,w4],[w18,w39,w0,w1,w13,w2,w3,w4],[w18,w35,w0,w1,w13,w6,w3,w4],[w18,w35,w0,w1,w6,w3,w4],[w18,w0,w1,w13,w6,w73,w4],[w18,w0,w1,w13,w5,w6,w3,w4],[w18,w0,w1,w13,w5,w3,w4],[w18,w39,w0,w1,w13,w3,w4],[w18,w0,w1,w2,w51,w6,w3,w4],[w18,w0,w1,w2,w51,w3,w4],[w18,w0,w1,w42,w6,w3,w4],[w18,w30,w0,w1,w5,w6,w3,w4],[w18,w30,w0,w1,w5,w3,w4],[w18,w39,w30,w0,w1,w3,w4],[w54,w0,w1,w2,w5,w6,w3,w4],[w0,w1,w2,w5,w6,w67,w3,w4],[w65,w0,w1,w2,w5,w6,w3,w4],[w65,w0,w1,w2,w6,w3,w4],[w0,w1,w2,w107,w5,w6,w3,w4],[w18,w0,w1,w7,w5,w6,w3,w4],[w18,w12,w0,w1,w5,w6,w3,w4],[w18,w0,w1,w2,w5,w6,w20,w4],[w18,w0,w1,w2,w6,w20,w4],[w54,w18,w0,w1,w2,w5,w3,w4],[w54,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w67,w3,w4],[w65,w18,w0,w1,w2,w5,w3,w4],[w65,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w107,w5,w3,w4],[w18,w0,w1,w7,w2,w5,w3,w4],[w18,w0,w1,w7,w5,w3,w4],[w18,w10,w0,w1,w2,w5,w3,w4],[w18,w12,w0,w1,w5,w3,w4],[w18,w0,w1,w2,w5,w20,w4],[w343,w0,w1,w2,w6,w3,w4],[w18,w0,w1,w150,w6,w3,w4],[w263,w1,w13,w2,w6,w3,w4],[w35,w0,w1,w2,w302,w6,w3,w4],[w0,w1,w13,w2,w237,w6,w3,w4],[w0,w1,w415,w13,w2,w6,w3,w4],[w35,w254,w0,w1,w2,w6,w3,w4],[w10,w0,w1,w13,w6,w3,w4],[w0,w1,w13,w2,w6,w3,w48,w4],[w0,w1,w7,w2,w6,w3,w73,w4],[w25,w0,w1,w7,w13,w2,w3,w4],[w0,w1,w7,w13,w2,w5,w3,w4],[w0,w1,w13,w2,w6,w3,w135,w4],[w168,w0,w1,w13,w2,w6,w3,w4],[w35,w0,w1,w2,w6,w3,w73,w4],[w66,w35,w0,w1,w2,w6,w3,w4],[w35,w30,w0,w1,w13,w2,w6,w3],[w35,w30,w0,w1,w2,w6,w3,w4],[w35,w0,w1,w13,w2,w6,w3,w191],[w35,w0,w1,w13,w2,w5,w3,w4],[w35,w0,w1,w416,w2,w6,w3,w4],[w356,w35,w0,w1,w2,w6,w3,w4],[w35,w0,w1,w2,w6,w3,w135,w4],[w0,w1,w2,w6,w3,w135,w4],[w168,w35,w0,w1,w2,w6,w3,w4],[w168,w0,w1,w2,w6,w3,w4],[w12,w35,w0,w1,w2,w6,w3,w4],[w35,w0,w1,w2,w5,w3,w4],[w34,w35,w0,w1,w2,w6,w3,w4],[w25,w0,w1,w13,w2,w6,w73,w4],[w0,w1,w13,w2,w214,w6,w3,w4],[w0,w1,w13,w2,w5,w3,w73,w4],[w39,w0,w1,w13,w2,w3,w73,w4],[w34,w0,w1,w13,w2,w6,w73,w4],[w25,w0,w1,w2,w6,w73,w4],[w0,w1,w2,w214,w6,w3,w4],[w0,w1,w2,w5,w6,w3,w73,w4],[w0,w1,w2,w5,w3,w73,w4],[w39,w0,w1,w2,w3,w73,w4],[w34,w0,w1,w2,w6,w73,w4],[w0,w1,w13,w2,w213,w6,w3,w4],[w66,w0,w1,w13,w2,w5,w3,w4],[w66,w39,w0,w1,w13,w2,w3,w4],[w47,w1,w13,w2,w6,w3,w4],[w0,w71,w13,w2,w6,w3,w4],[w0,w1,w42,w13,w2,w6,w3,w4],[w30,w0,w1,w13,w2,w5,w6,w3],[w30,w0,w1,w13,w2,w5,w3],[w39,w30,w0,w1,w13,w2,w3],[w172,w0,w1,w13,w2,w6,w3],[w172,w0,w1,w2,w6,w3],[w23,w0,w1,w13,w2,w6,w3,w4],[w25,w0,w1,w13,w2,w5,w3,w4],[w0,w1,w13,w5,w6,w15,w3,w4],[w0,w1,w13,w6,w15,w3,w4],[w10,w0,w1,w13,w5,w6,w3,w4],[w0,w1,w13,w2,w6,w3,w20,w4],[w0,w1,w13,w2,w5,w186,w3,w4],[w12,w0,w1,w13,w2,w5,w3,w4],[w0,w1,w13,w2,w5,w15,w3,w4],[w0,w1,w13,w5,w15,w3,w4],[w10,w0,w1,w13,w2,w5,w3,w4],[w10,w0,w1,w13,w5,w3,w4],[w0,w1,w13,w2,w5,w3,w20,w4],[w23,w0,w1,w13,w2,w5,w3,w4],[w243,w0,w1,w2,w6,w3,w4],[w25,w0,w1,w2,w112,w3,w4],[w0,w1,w2,w6,w3,w328,w4],[w0,w1,w2,w112,w3,w328,w4],[w243,w0,w1,w2,w112,w3,w4],[w0,w1,w7,w2,w51,w6,w3,w4],[w0,w1,w2,w51,w6,w3,w153,w4],[w0,w1,w2,w6,w3,w153,w4],[w106,w0,w1,w2,w51,w6,w3,w4],[w106,w0,w1,w2,w6,w3,w4],[w25,w0,w1,w2,w51,w3,w4],[w0,w1,w7,w2,w51,w3,w4],[w10,w0,w1,w2,w51,w3,w4],[w0,w1,w2,w51,w3,w153,w4],[w106,w0,w1,w2,w51,w3,w4],[w0,w1,w2,w6,w100,w154,w4],[w25,w0,w1,w2,w6,w100,w4],[w0,w1,w2,w6,w239,w100,w4],[w220,w0,w1,w2,w6,w100,w4],[w66,w0,w1,w2,w6,w100,w4],[w0,w1,w2,w6,w100,w470,w4],[w106,w0,w1,w2,w6,w100,w4],[w47,w71,w2,w6,w3,w4],[w47,w203,w2,w6,w3,w4],[w47,w1,w42,w2,w6,w3,w4],[w30,w47,w208,w2,w6,w3,w4],[w30,w225,w47,w2,w6,w3,w4],[w30,w47,w1,w2,w5,w6,w3,w4],[w30,w47,w1,w2,w5,w3,w4],[w39,w30,w47,w1,w2,w3,w4],[w47,w208,w2,w6,w3,w4],[w225,w47,w2,w6,w3,w4],[w25,w47,w1,w2,w6,w3,w4],[w47,w1,w2,w5,w6,w3,w4],[w47,w1,w2,w5,w3,w4],[w39,w47,w1,w2,w3,w4],[w34,w47,w1,w2,w6,w3,w4],[w0,w1,w71,w42,w2,w6,w3,w4],[w30,w0,w1,w160,w2,w6,w3,w4],[w0,w71,w42,w2,w6,w3,w4],[w30,w0,w160,w71,w2,w6,w3,w4],[w30,w0,w71,w2,w5,w6,w3,w4],[w30,w0,w71,w2,w5,w3,w4],[w39,w30,w0,w71,w2,w3,w4],[w0,w71,w2,w5,w6,w3,w4],[w0,w71,w2,w5,w3,w4],[w39,w0,w71,w2,w3,w4],[w0,w203,w42,w2,w6,w3,w4],[w30,w0,w1,w42,w2,w5,w3,w4],[w379,w0,w1,w42,w2,w6,w3,w4],[w0,w1,w2,w6,w3,w324,w4],[w219,w0,w1,w2,w6,w3,w4],[w0,w1,w7,w42,w2,w6,w3,w4],[w25,w0,w1,w42,w2,w3,w4],[w0,w1,w42,w2,w5,w3,w4],[w34,w0,w1,w42,w2,w6,w3,w4],[w0,w17,w2,w6,w3,w117,w4],[w16,w0,w2,w6,w3,w117,w4],[w0,w1,w2,w6,w117,w154,w4],[w0,w1,w2,w5,w6,w3,w117,w4],[w0,w1,w2,w5,w3,w117,w4],[w39,w0,w1,w2,w3,w117,w4],[w34,w0,w1,w2,w6,w117,w4],[w25,w30,w0,w1,w2,w5,w3,w4],[w30,w0,w1,w5,w6,w15,w3,w4],[w10,w30,w0,w1,w2,w6,w3,w4],[w10,w30,w0,w1,w5,w6,w3,w4],[w10,w30,w0,w1,w6,w3,w4],[w30,w0,w1,w2,w5,w152,w3,w4],[w30,w0,w1,w7,w2,w5,w3,w4],[w30,w0,w1,w5,w15,w3,w4],[w10,w30,w0,w1,w2,w5,w3,w4],[w10,w30,w0,w1,w5,w3,w4],[w30,w0,w1,w2,w5,w3,w20,w4],[w23,w30,w0,w1,w2,w5,w3,w4],[w0,w1,w57,w2,w6,w3,w4],[w23,w0,w1,w2,w6,w20,w4],[w23,w0,w17,w2,w6,w3,w4],[w23,w16,w0,w2,w6,w3,w4],[w25,w0,w1,w7,w2,w5,w3,w4],[w25,w0,w1,w2,w5,w15,w3,w4],[w25,w10,w0,w1,w2,w5,w3,w4],[w25,w10,w0,w1,w2,w3,w4],[w25,w12,w0,w1,w2,w5,w3,w4],[w25,w0,w1,w2,w5,w20,w4],[w78,w1,w2,w5,w6,w3,w4],[w0,w1,w182,w2,w5,w6,w3,w4],[w196,w0,w1,w2,w5,w6,w3,w4],[w0,w1,w2,w210,w5,w6,w3,w4],[w0,w99,w1,w2,w5,w6,w3,w4],[w10,w0,w1,w7,w5,w6,w3,w4],[w12,w0,w1,w7,w2,w6,w3,w4],[w35,w0,w1,w7,w2,w5,w3,w4],[w0,w1,w2,w5,w6,w3,w48,w4],[w14,w0,w1,w7,w2,w5,w6,w3],[w0,w1,w7,w2,w6,w15,w3,w4],[w0,w1,w7,w5,w6,w15,w3,w4],[w0,w1,w7,w6,w15,w3,w4],[w0,w1,w7,w2,w6,w3,w20,w4],[w23,w0,w1,w7,w2,w6,w3,w4],[w10,w0,w1,w2,w6,w15,w3,w4],[w12,w0,w1,w5,w6,w15,w3,w4],[w0,w1,w2,w5,w112,w15,w3,w4],[w63,w0,w1,w2,w5,w6,w3,w4],[w10,w0,w1,w2,w5,w51,w3,w4],[w10,w0,w1,w2,w5,w6,w9,w4],[w0,w1,w2,w5,w6,w3,w9,w4],[w0,w1,w2,w5,w6,w9,w4],[w10,w0,w1,w2,w5,w6,w85,w4],[w10,w12,w0,w1,w2,w6,w3,w4],[w10,w12,w0,w1,w5,w6,w3,w4],[w10,w12,w0,w1,w6,w3,w4],[w10,w0,w1,w2,w6,w3,w20,w4],[w23,w10,w0,w1,w2,w6,w3,w4],[w10,w0,w1,w2,w6,w3,w9,w4],[w10,w0,w1,w2,w6,w9,w4],[w0,w1,w2,w6,w3,w9,w4],[w0,w1,w2,w6,w9,w4],[w10,w0,w1,w2,w6,w85,w4],[w34,w10,w0,w1,w2,w6,w3,w4],[w12,w45,w1,w2,w5,w6,w3,w4],[w45,w1,w2,w5,w6,w3,w4],[w12,w0,w49,w2,w5,w6,w3,w4],[w0,w49,w2,w5,w6,w3,w4],[w12,w0,w110,w2,w5,w6,w3,w4],[w12,w0,w1,w42,w2,w5,w3,w4],[w12,w0,w1,w2,w5,w6,w19,w4],[w0,w1,w2,w5,w6,w3,w19,w4],[w0,w1,w2,w5,w6,w19,w4],[w12,w0,w1,w2,w84,w5,w6,w4],[w12,w0,w1,w2,w22,w5,w6,w3],[w0,w1,w79,w2,w5,w6,w3,w4],[w58,w0,w1,w2,w5,w6,w3,w4],[w23,w0,w1,w2,w5,w6,w20,w4],[w34,w0,w1,w2,w5,w6,w20,w4],[w0,w1,w79,w2,w6,w3,w4],[w34,w0,w1,w2,w6,w20,w4],[w0,w1,w2,w61,w5,w6,w3,w4],[w0,w1,w57,w2,w5,w6,w3,w4],[w78,w1,w2,w5,w3,w4],[w0,w1,w7,w2,w5,w68,w3,w4],[w0,w1,w2,w5,w68,w15,w3,w4],[w10,w0,w1,w2,w5,w68,w3,w4],[w12,w0,w1,w2,w5,w68,w3,w4],[w0,w1,w182,w2,w5,w3,w4],[w196,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w210,w5,w3,w4],[w0,w99,w1,w2,w5,w3,w4],[w74,w0,w1,w7,w2,w5,w3,w4],[w74,w0,w1,w2,w5,w15,w3,w4],[w10,w74,w0,w1,w2,w5,w3,w4],[w12,w74,w0,w1,w2,w5,w3,w4],[w0,w1,w7,w2,w151,w5,w3,w4],[w157,w0,w1,w7,w2,w5,w3,w4],[w10,w0,w1,w7,w2,w5,w3,w4],[w10,w0,w1,w7,w5,w3,w4],[w12,w0,w1,w7,w2,w5,w3,w4],[w12,w0,w1,w7,w2,w3,w4],[w0,w1,w7,w2,w5,w3,w48,w4],[w0,w1,w2,w5,w3,w48,w4],[w54,w0,w1,w7,w2,w5,w3,w4],[w14,w0,w1,w7,w2,w5,w3,w4],[w14,w0,w1,w7,w2,w5,w3],[w0,w1,w7,w2,w5,w15,w3,w4],[w0,w1,w7,w2,w15,w3,w4],[w0,w1,w7,w5,w15,w3,w4],[w0,w1,w7,w15,w3,w4],[w0,w1,w7,w2,w5,w3,w20,w4],[w0,w1,w7,w2,w3,w20,w4],[w23,w0,w1,w7,w2,w5,w3,w4],[w23,w0,w1,w7,w2,w3,w4],[w34,w0,w1,w7,w2,w5,w3,w4],[w199,w0,w1,w2,w5,w15,w3,w4],[w10,w0,w1,w2,w5,w15,w3,w4],[w10,w0,w1,w2,w15,w3,w4],[w12,w0,w1,w5,w15,w3,w4],[w0,w1,w2,w5,w15,w3,w20,w4],[w23,w0,w1,w2,w5,w15,w3,w4],[w63,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w186,w15,w3,w4],[w34,w0,w1,w2,w5,w15,w3,w4],[w10,w0,w1,w204,w2,w5,w3,w4],[w244,w10,w0,w1,w2,w5,w3,w4],[w10,w0,w1,w2,w5,w3,w9,w4],[w10,w0,w1,w2,w5,w9,w4],[w0,w1,w2,w5,w3,w9,w4],[w0,w1,w2,w5,w9,w4],[w65,w10,w0,w1,w2,w5,w3,w4],[w10,w0,w1,w2,w5,w85,w4],[w10,w0,w1,w2,w5,w152,w3,w4],[w10,w12,w0,w1,w2,w5,w3,w4],[w10,w12,w0,w1,w2,w3,w4],[w10,w12,w0,w1,w5,w3,w4],[w10,w0,w1,w2,w5,w3,w20,w4],[w10,w0,w1,w2,w3,w20,w4],[w23,w10,w0,w1,w2,w5,w3,w4],[w23,w10,w0,w1,w2,w3,w4],[w34,w10,w0,w1,w2,w5,w3,w4],[w12,w45,w1,w2,w5,w3,w4],[w45,w1,w2,w5,w3,w4],[w12,w0,w1,w49,w2,w5,w3,w4],[w12,w0,w49,w2,w5,w3,w4],[w0,w49,w2,w5,w3,w4],[w12,w0,w110,w2,w5,w3,w4],[w12,w0,w1,w2,w5,w19,w4],[w0,w1,w2,w5,w3,w19,w4],[w0,w1,w2,w5,w19,w4],[w12,w0,w1,w2,w84,w5,w4],[w12,w0,w1,w2,w22,w5,w3,w4],[w12,w0,w1,w2,w22,w5,w3],[w12,w0,w1,w2,w5,w3,w20,w4],[w23,w12,w0,w1,w2,w5,w3,w4],[w34,w12,w0,w1,w2,w5,w3,w4],[w0,w1,w79,w2,w5,w3,w20,w4],[w0,w1,w79,w2,w5,w3,w4],[w0,w1,w2,w5,w3,w20,w41,w4],[w65,w0,w1,w2,w5,w3,w20,w4],[w58,w0,w1,w2,w5,w3,w20,w4],[w58,w0,w1,w2,w5,w3,w4],[w23,w0,w1,w2,w5,w20,w4],[w34,w0,w1,w2,w5,w20,w4],[w54,w23,w0,w1,w2,w5,w3,w4],[w23,w0,w1,w2,w61,w5,w3,w4],[w0,w1,w2,w61,w5,w3,w4],[w105,w23,w0,w1,w2,w5,w3,w4],[w23,w0,w1,w57,w2,w5,w3,w4],[w0,w1,w57,w2,w5,w3,w4],[w0,w1,w150,w2,w6,w3,w325,w4],[w0,w1,w2,w6,w3,w325,w4],[w358,w0,w1,w2,w6,w3,w4],[w0,w1,w425,w2,w6,w3,w4],[w0,w1,w181,w2,w113,w6,w3,w4],[w247,w0,w1,w2,w6,w3,w4],[w248,w0,w1,w2,w113,w6,w3,w4],[w0,w1,w181,w2,w113,w3,w4],[w0,w1,w2,w113,w311,w3,w4],[w247,w0,w1,w2,w113,w3,w4],[w248,w0,w1,w2,w113,w3,w4],[w0,w1,w291,w2,w6,w3,w4],[w0,w1,w291,w2,w3,w4],[w34,w273,w1,w2,w6,w3,w4],[w364,w0,w1,w2,w6,w3,w4],[w352,w0,w1,w2,w6,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := levelStep_fast (nl := 1178) (nx := stop_x_6) (decHints stop_P 19646 [1281024056418704406,9129102525541187874,1014846947166393873,1591469996179983894,1153503285665599745,10583778083672776960,4748516027648269086,16793475947831714590,7053402081971314225,100787717411170590,3593897109017977630,9079631859017789726,4049696392090322987,8302442712530384398,10968879217021689614,8540786609128421014,8875262498835587943,7600716136366387940,12879766310648425321,3110699525395398834,4747554930159201227,13709716702952192891,13236840695898799403,12876556262819674034,12771940073267704503,18143628838774553776,5756358866781326331,13106651579839032128,5389591276271678178,16281282515636848734,11596824045255866885,10084969176827164783,9779485252821226619,3223647675726934144,4479765203315789435,16155593847004352592,12684304979665779504,12746321320891691239,8897919838637279159,4766974973070680843,288261951439227648,4541033605687403534,4908836393311203506,2287741836283553714,10930271626087594819,2484588417672153412,5166191871995355140,15543271943290387453,10118501979630982133,4930829100642015599,1043436191401292843,8897717630803159876,8934010325434351538,8937313952808053627,8876524163867323136,13237483511146889250,4676917568071578695,4013556729130790729,8881154557690460864,12838844146652009714,6365142857601382327,14662403332077933957,6236568695311154975,2320869715553048496,5787193876963618640,4621257153247598517,8881885144935697926,12785688923134130944,12978842092408259044,289122404055007044,17316344913486606837,595609868072340452,4632076429612998784,7196823536432727220,17579946428116263138,129332322965093243,4728302691783073856,2614586182998220820,12392093749617103908,142983867852855951,3106929274958577728,5743246688647176254,18396943561520982804,12763130636021157652,18014514350387240895,14924851031603884002,5787194992351310838,15487981849857118108,6381490743643492252,2340499754962624544,13515073989718395204,12830264964849795847,12413094074599484604,5167795617759854815,17358003274257220276,5166825797343928085,4766973207824547762,3117248252800352948,5386556581735563492,10314439462759460654,13005026814609194940,6846602039696283895,3455651013634873585,1508786754464566271,2734043347025939647,12736973935786516111,18054821878137483330,2458007840326620677,1234575709718011920,288249617622110690,1004385665060465668,17497897436962618551,3296359295125036993,5422339251295448429,11285082958897021995,17717595619359817951,1291384225996870136,72372875217485334,4469742229098860896,18154257673771934385,16279370340341772447,1009163525638119748,16971831345408609976,13258855698041791112,17698889666463882126,16943134554851293414,6482969150479657864,400460736987361506,13159375651746161823,17394608258524561075,14631341015214139257,16990805009109863403,1210319821779969826,2084017762199007556,1953466087223912238,2097301326649564279,1279499239315414043,6996319006015715094,13934442911586411489,6980967417456261137,9332550758646030001,9302218119258312177,1015580892489388751,2384395759636082968,1661291089012248946,14633909402862718222,1737850768718938545,1594522530386678242,9941521479468284139,1004860305642106801,12686655679592734120,12759770429581631007,1158259610473938463,152543015554120448,14635767644576353825,12817749219646484913,2023824646126710300,16222266858476255729,12961783171597328736,3391523940630208190,6995796808835326306,1729664700427456278,16248988559762921486,2067692212439684704,63555194078638001,1258697900034214657,17312366704584568338,1728941439739273211,717980402557254047,3264249104593187199,9181979405843502543,1270610962620139218,14087045172193521988,2286844406365102009,2158243598170066958,13987611582701948738,2283326115435117329,1577401179830320369,16160006307797996606,9162561138782756887,2513427466828640531,17201183542803824865,5035339122390724881,16221101746324156702,13913010191034548480,13741639464099445009,16960202926511681822,1014522738029567669,6823262692708516096,1013803597168967349,14924561796234865643,5621670384403218713,16860807482601201195,1859860140358185439,5280774114731054321,1387391328729111625,16946692119035185166,14490350492998700562,1157737481798510593,16951012512720687456,2056770743253864789,9769184950804023315,10155937093433181424,12876406146634742545,63368242560021172,1017730584764547329,16119260429310496784,9165935618083068977,11957360604469985780,76562362622757675,6898659551289376529,2369450932039662874,1271687898540744625,12817318138777442175,9079585787778911458,12660777377138482676,2287741879423305714,1004659035912999136,16721294532823452904,4642204386016832396,17585072977425223119,14646232931505538333,18360923666603922424,17672121601941500247,17821270507458256821,3308442443034101021,12877113715882778413,3095103286533083860,18433080389816827949,1837466070899392407,13021228898952540191,9190813230954464258,6905458573185061593,652442637858465020,652458857858195453,18435625247281343997,2746621480991817555,1029994034224128479,4999522264038871263,13899346628753533966,16075822479547297802,790770822235944801,6893912677267694047,11285083989892319945,12657361666087647996,17383164469586123508,3119634531011465556,16283626538829746507,1324585459530137856,16097254987119064959,3158696665929555041,12745205779429804875,18330177527156380703,1428157788443500298,17436550234165551007,6850313628619343133,6929641639791210781,3110723671735101536,36464964562760376,7839407459751832428,3102531200447961899,13964478350852041472,12877958161536499721,14631680101191956402,6956191794022030539,11531494106437052512,12148379510227127176,9239169828647757833,9839388822191215360,9779228730330245243,253016338860813189,3945162176156119822,14389612926993119355,556113215985638298,34630822690062850,8907046952957161851,8887009501286243883,703067089996406907,14662462236418816448,2307638055189160651,8876598287506966530,11009185202471405740,8580256691290245274,9779215739490271361,12891659900974119052,9834602370621295383,13092729062465976523,13236091128458707637,13384708820497537159,13598540440565955271,13343665809463423164,10656479084887831010,2173949078075466654,10022954588242969063,1950077335058877329,3365011266434304019,687002421559394529,1153230377758822417,9302211426280937496,77064326419624331,4474345934757621761,72225819610636779,16249527871960350990,10058993776825407667,13041034807156481052,6827091866017668798,10448366628236039659,13069077851239189387,16999708366929490686,11004854314620515057,9304083569104196041,4925816406193121,12614988212697242763,1087823319103375382,1400884470979095319,6854112406074884353,2898190605312131358,2068244644095878959,1782967415399842049,15614745935789339019,1291390836604081331,16088861131825745936,7430360911987152241,17431179608018350559,12879366815654875319,1226139843622516920,16653740430929557423,17374801579307899775,17373619696386963229,14855983200517298205,3314978264715485051,8863219710451572859,17722933229328920800,129420292072571359,6675895783567630,555878079325806068,16174710990749707038,12876176348746331152,9582113956122177298,7808432237101170609,15572880721246456940,13020672632478097260,5657048074007872690,17928759313905438604,8861587742056738147,4542148032042966513,16138400725425157110,16344285286896629137,10439111972313636339,1509502689123414738,10511190699684101933,10511165263910575943,15100459706654591219,14995458299601716214,16129315319631018758,17306008779333431526,7810350129510398237,15644938383997982783,4111207087752281007,11504478232700255741,17964622485284716497,16089705577299520029,11289570560965473697,1030033616642933215,1028103856698200287,17396406947360473260,9199198146857503261,14610962378846248445,4588088266848994810,17686163042478266615,72370619333412893,1779687880387139761,1157444044790411771,1342599737780796176,10015020177427628511,17429469447220732383,14636163037899385373,4754411428831267627,12817200557452131056,2283633638469660944,8205339677752758779,16336855004228743446,13267089392688048996,9980226064968223330,4613237093015997227,4630177463973649914,36790444015869866,6558281056002187098,14196667500522198571,16088339675087696374,13164548768218535089,2160226647039716154,14066838642016460667,14459663173085212807,13447926790760304260,2443785503340699307,13522816405071591554,13258846282784984200,15817066446411943051,13668951676616883375,16317887400118508321,2572930786583325312,2823241067537775419,8336777201709617519,9415355735518460035,16317071996669861362,8656233102113767952,17444713053091316191,13970125370798365469,5416462292423024113,11483086086949784363,873120997857837092,1202983832889987602,61779487957119202,586064443926430175,13969903514682524080,18059464750943705895,412461561116859421,15786558281209710086,12257421047842365663,13669018313793085682,7640808279319943681,1991454366961240590,9568614418572492218,5515704539571233294,13970010635244110058,12832716572589498668,6960413914186243963,5515704596924786694,17014033976389262216,14178943217168004537,3151312525596538372,13478060308064403488,12734978036332478943,7608932281011517953,2157233891842254998,16107207755231194076,13284380302035956433,16955185412212233653,2227908039151648844,5556877567577939788,17424954427533801963,17705981266574138653,2478811340133580061,2171270811316919847,4623872228644700024,1655555608924594692,16139808131416571314,2158580877882159313,17479594673836253021,9379511622247178970,18351938154387422011,2573851236795727133,14780245022955849787,12325099307246149546,9991251901190697775,13441706262514141856,12141902574101798395,4286313981568537055,8939313069236669170,10974189251726109859,10850518166121330779,9644485106610409094,9643848438843461880,6594881032406959112,10109539174132436104,10109478094271942220,14199657162330819660,9635470890557831368,1017233970221617035,17898140874668368351,7132346309988986674,5628923260726413483,2161357348076563211,13178059784434280542,13347291861317721594,1734141357171694485,15818924318847471131,10123561949573733147,10240614359314581528,16117853075479137195,10223698705467161569,6781857959479483896,12275703305585394975,801392234146552795,3395148663005109003,2271160955268333953,16130784302240729109,12023116436127138801,12324956989546241457,6853903527607851947,2141147021153853919,2242227160005737659,17373668945035844571,21287415052054301,8006831675625482837,55350018208943034,11531116613057356804,14433053983645081827,801887169903331396,17782463713204968945,12950191930117095197,2889930116305719843,9533140506757018552,36452871824113792,7798892608054474860,2160054969256880236,5980134654134093951,13453292908358517275,12253814782895924154,2026239103360191323,12964188418029366202,12389929993088187307,12891668731459554186,9982364408925817447,12618514121845885819,12752683623454465835,11937563897679750858,10439248338630649178,16116848874210633178,13455531701182309553,12204099384339462827,5435459653983385018,2161114154630036394,12820059486831108079,206901897548467883,13448001077121497762,12026223600844056805,2062870784938482718,11746196022031524298,7657722324639697739,4972782834086264972,4936099828852962746,17908178774097808040,16897556340822466605,16109426422017723313,12221258392523155970,12799241181821163148,10135574784483565995,3312620430684827882,13456806212209339056,2268439757880045051,17306768231340134049,412461530781232058,8078185184772138502,13527302208363626928,1918878906593577905,17443249571638393378,3362981244131029293,17659422342848372667,8155451279668830509,12911463523686224298,10461290269394866555,13524641708051992251,12655256240700787899,16188893556288387246,9957041823551588992,17428828203094091944,9821377307364468871,15072969515640925114,1359994432423866043,13493116517775126014,885819541240396730,16469714346833567051,12684964090857130176,12750126080272293658,10114359550825749931,206886504382622828,1359894870400052732,17447753813845945850,2512933192775422253,206966709464797091,5777538514474060707,11532314429973201631,13523107575224101934,15784989552985968524,12751338779012299429,17508492094239084475,13497901579648556940,7074586227713298031,16117180759755137759,3313447221004580370,3310569775656263570,1359825060206070481,10063956696255049207,1025232651357496499,4193881196945338855,7523346375918947955,1761204565184735281,2512858522563354904,2821520702015702956,3650183040988907394,13627314851160993711,1968903010300125058,12842927074435018226,8986790907826630883,2512765225835376167,6567056584569184126,17452471737279849183,9333358602497506298,17449779503971861432,4296922022369295133,12065674954177442231,3312300197108642727,13202199172043825939,9132941824468365745,17158138030875272139,16091611277548824442,14676311795090039858,11637725725967240072,5993718977795071475,2429472810458915043,16942021947662672302,14487515662891671499,14487503567530732091,14487503518709005175,18355751440905985851,13741945774763619117,2161395627130142396,16087189898378738207,17118427895272798258,10439101141702729504,17596372051073502717,1300189937075446573,1359993470636048863,16080721353415667189,14064162072102303538,3665880816006394082,9300188436368666110,12835742871083414043,3395134549471116241,12804528884941263583,301163395329699249,860991416651625183,13777319646839415323,13479486848635052321,3312135919804329779,1005141606496335652,17409570202226204393,1360012027997907741,4818609995949092346,12842902880692280869,3310774351132078611,3657254881250552802,12862763325009173267,9260610866959295411,9709769696237526656,13170919739771510555,2574566104119034803,12269130017880914737,16649308963041069915,16659838917222014449,6954868766965771760,11531493719730612320,16116204794095548467,2549307337147070274,12948098771552768928,12764240529478848035,2482378338020175357,13836958372307590955,16069974122968526330,10183252217681410626,1136083530389598316,16442064709284211238,3511315621301587717,2808834603665776442,13168309170341884607,10214719054150527987,16082583871576734751,11588415913137484192,3168218715951083002,3313297887079936951,13817593097972693813,4259967519122170806,4096776062001985215,4097184454705014558,11592160791542789116,16658312674685411233,823354245229752833,2864380481476436703,5971551069706858272,3759933199231561205,18239330181845635807,17317149550870998993,18298652429320400832,16110833785748001325,7843846810958809682,10749515862082820865,2540839100453503711,4256940815801261627,2572155870361893751,2572172982507356895,18109782314406584891,16075249083965687085,13417032140423674402,2157261711237651891,4310839808045740412,12747544713009796296,13266347348261870355,459536880154100659,1881118162766405634,13520282077766713354,14126746145703836268,4265155372909855744,1959544589327798817,14795133350755843619,5971562022181199705,16104959484827448509,11294669215591521874,7595667144263973211,1066040646103190331,1953378936506151301,16999905291631889867,13094531387216314432,2751122909213463985,1075042348338768699,12951999256031338161,7124478007951883955,8238823095974991280,7124542553392356096,3904041858957192690,3311380337202514731,836433593373835366,15787846189370708498,43673026504101409,3311045623531791071,3977154452700996230,1181642240214311347,12803987844218585378,6589243139605601907,6565814751257027390,6565814751257027358,11869813284661748510,11196757528424867659,3603446182413973851,1004392811462524339,3313913613517713574,8102158308604960742,1049814688729740046,12807318945534109387,16980309953891578300,3313721010429288395,13330913343514397447,12951434133643519411,14678970544338940862,8277399644111846347,5286077141157327793,16138136838356271152,6582912671147750514,12877606487004672073,793392956386100400,1009000595618574564,796574942992521995,17326156896154772191,16962577049436759853,12818157525560658923,12818122341128452773,8782897075004488357,12819298035201493790,17902616777807753651,2196589639872255789,16408634292176084795,13579161148325536177,16077423935114128881,3312969469449207410,49733112913061656,12419254292937617680,12293432235231890251,9802941145041383620,11592155489874524593,13990908020784859846,836556462469292217,822485209597283112,13887617712210727647,11172211365029736633,6146089614920620811,10516513918766210827,13079261735599506143,5388228397478981114,17979178438396183263,3311050679807092781,9430281785458023352,17442216098508508700,8218824122463934509,3312242710336954227,18286911564241100553,3311151641217143121,7578983759104236617,17342143395790295775,12370000557042014509,16071951966694769375,10583189794323298962,16117196890631270842,433956742082182546,12689738237753821046,3582362203939069697,13516111482549900032,3147155220096577969,17364131729455655755,2315039997111844928,11736249984354541483,13887609844352429553,10583195997459624121,13455261109662920190,17226176396875385289,17361570898165955264,17226070598158863118,12734712718786886065,17342350811617613552,3313175580189161517,14608192553193811018,11736198307309599417,9430268905277500918,12730456836653578686,17955286096654568202,11212324768199973787,3310456954528142103,2454779220150061866,16730306929281075985,11591996108299608287,16936643063500639736,11736111298678485739,849541997303570619,2507320935377760523,2015411372416246391,2483502797558048571,13302396489291718555,10583240518822113565,11736358549014056436,9993623913424752174,1733446567357298562,1041373549224728347,9226640457470162715,13241282241783263403,324464217786724384,16081010863577759920,5345192490499727266,15046773424392429323,11736114594369904816,13975209095370255856,18066665695780260895,830530262116997933,13382458533900630712,16072085692031561904,16085501005864284850,3313983981005698226,8989461037791842155,17844069977128403679,8970275442894223885,18280129241874824625,15721486575787280941,12765368339838906635,16073552278784191997,13592671997609908578,145810659590509491,8159115403452948082,4878441406100669207,7818495498114958400,4295308398293820337,12804210800273242171,4268274512135569859,12889050599231535900,5637307420164469688,12951177913880392415,2034285342494684339,12804772520258625339,4259063727576441267,16263538056114713627,4475236398557934512,3310622643073168095,13190510556983598059,17416459698266140897,8197597211230178093,12808714352681972151,12257705493236134325,2176278499009095483,12808491449685092891,11584579749853376961,12818157525500475979,12818122341128452773,8782897075004488357,3432264436989570846,15549572688897842808,16131363845726615729,1024770178165473202,4336388935008398839,12804773572384651063,12805060967892367217,1382035669369598907,6410769509055853031,1962342084689116122,10063943309558242218,9436363633265080186,1977276167979131359,17694532487330609743,11253926244083530797,2133539839016099596,5447980323091188619,2368624148387400715,10019114630149034965,3312873282727779851,15865601704167923644,17347517080312454058,14461252676985289773,10048006521433829552,3310661065063456563,13524797661133835069,13449078956983298225,4336388004016304033,10062399323137352122,1977563410332889530,12804779860549138203,3312199548995833459,16121529837245897708,12808487709785308850,15195050925094187461,15195140942165368741,3692517193527668208,3340422864951377499,5407800997975907147,4254840671459560251,2182851961126861596,12974868719264873244,1962227050258062149,2169392569225329435,1953518918968216651,4277077533348600604,16084805844284328115,1022853046498666465,6578434195821474615,2043257909818383163,15194925111023913819,13308335570026684215,1005631728617462648,868714966154906570,10019114214025349963,10037129985871514699,813757676273748811,903829666686241803,885955182088391499,10019274616653533919,10019254675578788619,1030070639718605023,13423906285086711435,1991069229626664113,5411949387411376971,5443474379726629390,5417297819994917771,13406268013344951067,1274829974634466216,1612536380778969465,8438368280280920497,17375715294887415317,16135867444665463074,1238738100162730706,13740483644460159711,13075452825574011105,3313090662763708081,8455364070538835763,340490074089968351,2175574207744419334,16102514978214319985,17577019330744004562,3741697381495423789,18243516747675132639,17375714324759859381,13020663754196693282,16073699673499308224,16347853413789250274,11953361599522024947,1183934265341053713,12275212857625190656,12878654062175392177,11808896807912688548,12745592741234213089,7023101596083947281,13335773128060442395,1157440566386051988,16093581242428219185,16213241331317674466,17372766472548249904,2158126046293462896,8300382059438989310,8926943350590399199,8195625950120173427,12805905806363357623,8598266665856558012,16347919374971232102,12268291466372824493,3310558119801709403,17585147168400478702,6968813407833284482,18090728750925930267,8866316623032476383,1079713881336524282,12973550776952533009,16865405701102181696,12757302666720092383,3314562167484648976,6858402449295859519,17345318058667539370,810941609685253933,16074215800430341619,12583549037901515506,5526391805057940747,1016153815780272714,3310634708608213727,13191449800218382799,4690001372417978801,17856260086068639559,18298933526224662317,13002163768307807856,12601880117760973637,9164246842205991647,2085975589628998367,9309248740834469655,17500858963968148494,2180605572736448287,13556643260904916550,1918844719250585527,1577521327540128635,1721523034034085441,792701653693317444,1243550997074215903,5340728727728552724,1290919730275961467,4903886036485282427,1243349827677589825,9489613971789036052,8338545556552421734,8192614930467354654,9360592288462571640,17523808532430971724,11210576048122970173,12853341450602738560,11200520379099492825,18419968333299183633,1008701721377765901,279143987884526586,16071952065746768056,51853452366719235,13482371975579679522,16073662268368270562,11597087972319732995,15123086646679360223,12366952690710696443,2512747518693009448,1874587203305677054,4463368513537704132,1441367386104728384,1159702901549895963,16275763839411025943,16077010504320415877,6781855906474882529,3678901172527034843,17443531046882644959,17496479252127932241,17662992591703170897,17659703896476737312,4464508897666080544,1662918432857279585,17348674233378596609,17830065401720519981,1045347318798188861,15898056269446060066,15194894651411706079,16078127763279457788,4465161877938303473,2139790095596785585,12960147232401920991,4464088943068003837,10019878118891581905,16252104308479957169,16073641580584381936,18308222174484109331,16073664760828129597,72126936351052803,1216551419588059376,16107995643042128399,4463379366919672770,77972825157198225,1879090721169967888,1495066539476389896,17506018494132384139,4616396386757337405,12804027666480709644,2467393307237925421,4662378665063746315,72340240479073291,16249287292116484273,13884796816857382387,1950534727422709271,72357518239024961,1963031851269648641,1153169379536107291,16108180852032913842,1955193301497941794,9384928931953655282,2457301965226701623,16083359489115781851,8229116923346397731,4284912518708280103,13578943468342142907,3997721190585547579,16083393351379782619,12758147628351298851,1202478696469568944,1015756376960971147,2584797777463664907,3359702961735012783,1016143420454773153,16260836555396612352,12760686765339156896,1040630649923547416,10022480595703291761,7040164227173521265,16072814361401039750,2572085024101900339,4296783625089135327,2454710402964312603,4464441751048925723,12834460775207806897,2972113128908821503,10308206343804308766,15937660398293683701,16108845897109856991,4463968689047073331,16123517768814235971,4464813114851717427,2923748719325028979,4465068102222027740,17490892103389934099,17839653065134678845,15195045066585379645,17710423890719550974,3310903148080206653,1374440309820415868,18173114331970049009,3737752472569762621,4463870982360350206,3737720732187106291,10467455168251863230,12732100034179742043,12256576163419536880,3737947150300745435,11072763083089781183,11545576955921360544,12380885457617752832,11836549661130889998,13020665945409654266,288987798651663538,16158268061666688692,16113891402749905712,1431918054404387651,16097059091744021413,2139789416992716611,17941634126848045339,1883595201047114557,16112617493456712207,4890673091829670963,17418413590207919029,3160589346503042109,13489089258087989323,145579598436637552,4890868531300336290,17303396132221038076,9529044257462195261,4890729675052823263,12815863069225645514,16108300532986141457,13201140171345359074,6959668606959218864,12720210297824331782,17599487904965325344,17437974438350151451,6639781332331201853,14379724279119202463,15149542983338049013,6663345878500072540,3395133666305987551,6043686263936200183,17429739369756499747,3610492596623974189,847589266669042099,4463871124814486539,14463907933861253812,8006768241670224061,854570137577271301,15914615190018792209,14003166776473763313,17522929181578347053,3737868109989747467,2523189294385901757,15770695765478915506,16073351328755953141,279182542406797059,14363068875143462392,12406844951861558262,3327594673383143359,13002419559589933791,6043575973459112112,3311573852760176073,4466932374333807457,857159408261783493,4466922183469257695,16075104022622624640,18365029702013137507,5061466555179441453,12889503161154210571,797430751179770653,16623032412921496287,12745023178098653616,18172551209949019382,17343562705073297181,16112484855048795709,18428643714930882659,16115636457923637309,18186625393420737379,16349823612777125437,1007613204923878896,17500775044135051131,16097340571787408371,4464302943369034579,16132524976658911590,4463194635665014627,16084392705712398871,3311521076855306416,11945520793216211791,16088333347817743327,12878237608623076467,626246136532087476,8942661709802763268,6286446581454594225,15914554794387391455,8349523342179688412,13020663754196695480,12248229540739805376,17302619435286179995,857159462327094215,14284848130604392254,8349562708326746972,12732434809784246459,16432230631883190468,17992089078726656176,16133633281410140987,4467135285624175731,12802057036249477111,11172851429125012989,13110787060820460255,17943430578897894896,13021228898126334013,6043564711662863362,17708861678855174847,17303525696342910525,6633409785360291901,17712498571216531679,795999405772575773,2584943306924843999,13867673265393253872,12770024869233391861,16074702635319292184,16107995640978473475,16073750788178648770,13203975633442304099,12686719581178528735,4544553334303632888,5205591287274606768,4412853697041707280,838215647495129995,12745638853829776095,16072035288480624112,1202754717730339058,17447635310603014207,17992025505331365181,3105425530327619645,1157578011706076043,3292326010943442990,1228125969913332235,831936614981825071,1882376697043099403,2272993595972750219,17390352366851265722,16093314293302485334,12731970086587381587,283796106166419225,15855809260916391409,1890976038793527058,811082346221472526,1157443847665172660,797430867897355024,12732929449024942561,14461254875441806832,1243287078346731696,1202755611281527040,883164129363802655,17920257330567545216,1142681950132182317,9286719441308057874,16220588245704704017,1228959199758786992,16107969598998446096,10018272879992312530,994663302853909393,1157756894146466049,17920159027272089872,15857509360615898413,39277960079743519,1949515140901708066,1950870150744965376,72534649394540977,2085974857956166411,15892038294183195041,17428046747104505281,74505900193319841,2423183994105430273,194422950566994602,1054301500911719450,8181659612322270881,1278020892870774295,1274994899341795704,12764011830470318862,16103678066602745361,2166708273284232323,8782507944851225371,1977492629243370257,9502333667720110359,17234703902798851575,9732803138279195359,2611522403599376241,18285252062455550943,2307638055189173565,3466394083831045890,2159902492387570432,4615149253560360187,13992034991262659291,795997206677282581,4662363890369738639,797154795236101003,17573339388814310900,4463261554436978749,13092245652152312292,12275438425358841265,12257424010474809179,11399091906713610011,2194584027296739815,2388603274026138907,17832566615518027313,1953255310258521149,1950508455112585449,124044572012452693,12746791927493509435,4256952597701794200,16266310516984584977,10662126641920021027,15961847088711015403,13296144601551640219,12684618264837917873,4629715929960149217,13356299200046882749,16122072047792380817,13743823555833175939,20844478008595379,4467202029549992893,17407502291782163416,18411805381072398653,2379695632047225149,1689161022508112658,5277640093337459575,16134213773332681695,1818878872900513939,1305690622354756575,15816888300497123458,10655264930658980385,9740765460598177268,9288533567656694151,13228162237294213179,11173997883806314753,2405028147419004187,1274995370889021473,12806148126869778439,13292094000821505667,6583006031960207731,9346473434237954440,1160674745714784283,12761331467774695425,12747457690704008531,13196251562996800472,12876267541453730349,12839112795266136248,10020943588346117625,1953035974707765009,12806182018456690913,16262809492210585858,10052345606066543376,1737124708840706120,8664389197489508353,16222098314865217656,2411704475946389504,6600229056776213985,10055809599825340689,4464630220963548045,9286897536771601849,1157500561962076952,1281623707355242379,6600229055647053241,17387273365523324689,72363091806210573,18145413784088588513,2187375533109266749,2187347534998254055,13107528028320894027,9119389628207589,10655440854211561330,13528412918665264635,12862968801023509172,12876226445685546793,10022957477054695864,79288948886903568,15792348225898388225,13524761640671648690,13527453952391191480,10028192264136366257,1157508327841434411,1013327627262366139,1370184457366143259,278967625799368960,4463379195690490292,16078442473132440400,3043860713409725187,1375810422610043871,17830051795263866999,15796524155590892093,16149276569590080479,279111292875431696,12761144263906951444,16076075051377433021,16149290067127179939,13676218212134674192,4463375854438456776,13293643697124741482,1157711564470190729,9331739978213399425,13420149884160410011,16102545155734414303,11808327735929716131,13737069145520542653,2141938379411619856,11808176036981184945,12682595166137203487,13311428540805722347,9889332042208579099,16100566438675946427,2340660153144685122,17528818146478382850,9252092954420173357,233608528277940232,13097514569637044226,3314248963930109105,4463554802724314087,3115923270472251403,15861013643051654363,18279859365382698811,4263569635294538045,1962199352327029471,3581260769718833422,16078892670647525147,8808462198141756738,12961179803420007227,5416546388328168371,13097791386730638155,17776798287383099833,16103532997115903005,6339577198441003187,13525400239497672623,13669515358010192317,12961336903926461618,17995383416558978063,11176168123443121213,14535547978112503985,2421541438382729653,11212604342030676480,14114004430853196587,16094822997381725619,14114101178325282403,12638499974460227062,11114315174597377528,16121828874358006751,13380951823237692611,12974522942741148850,2193780496147263561,11212588351531036939,17623675624074818495,13524566690827819325,4268842597756968379,15267062265480330161,4465795790126832400,16112643881711165196,17415172004087969795,15788843976537929501,12767135477625863665,15842341042850616287,15824412267528379612,17359606160261563359,12815888408053001277,10583240518969399737,584894552464887284,14631627548089832415,13492205177334968543,845337523774266267,18056020779712372635,16102604991568480829,4464144610607624577,15267041374694006605,18060524797127864504,1227659403622218301,1733887059583729936,1791448648947696056,5225369740956407808,14449384365807797380,15267063862915025024,9820247487190408042,12483408684575098436,4463542359513879519,9868943737970411197,15267146927744486920,7129453625524358797,9716198247665694424,16130629983092678926,2161095937462288339,13822637679562322510,12376223789111852541,1953223161711681291,17440137046633030108,16073824331600973341,4463818327054991779,1093879873921068000,17646193693389897210,17323871022168038973,18018759438628515389,2007547832382700861,6598258592597425649,2387254265090105440,2169484042204941851,16275760829732751324,28720460730319284,12948327217085132834,12555455337588453811,4466198282254547471,5416476568587591502,12324947141763017547,16419999163114815712,11592000093488352025,17914382989273975494,17659704778184777277,1431888579779054141,1782319068122910342,10655261708498443026,17737253222866713,1157847413937869233,2428047203097490353,1950651529813548059,11227950783731276578,12804157628217669915,13402953387634438579,1311351350826480049,1957346060753953759,10028262012484684764,8736404800855414961,2356186413578391568,1170687523343503643,1016424702425500191,1274829932332194593,12758715411875961643,12758698711162355969,1157433976309252369,12326932791427994033,17992187360449403784,1998210106456643901,7740355203107470833,17428706552634370875,3967163190743005859,12894895809270510403,584914091979011766,222771218719746062,16116166485280350323,4193053563745596643,12712372223830569144,13164139431758355968,810434562072714758,16171087077830748827,16178173961134193568,7728589371445578371,4466063347822756971,2175485370187608415,1289047647488228004,3294438319923335475,11402536856688914715,16077819742370250754,4463299286754262739,17497292353536391390,15046776902720023309,3255308931414602224,18162884204188196979,1950862806834470834,12369989836568752680,13452302111478952114,12794513179497742528,17999211685308506298,12727366863950908989,16046570857457978864,13483510159095231186,16099536388000446912,4467311204640094963,12322582620645886927,4463269311890191327,8952942714663722927,4463870921642537184,11808157082995384303,17439308850008182265,16131806863933963021,1125686567023653622,5616838517918219772,15811307120883019584,5618717906710028050,11808421996489072432,5616563976149861369,17572814564117241680,13094745047759642384,79394786292863121,10055204127412132624,1228920947477582084,1878408007982776602,78172704346282782,117396106988974337,10020510139999650049,8142790806984726705,16259087161669941015,3963467051585245184,1040765889753518451,12782052100420803089,10455968622660415761,9403995069734041883,1958520549127860498,13094525777449193473,1232598173730541713,1950369917397217536,828681042654872033,4921487295322123,17370704680520980657,595821281641853005,9333715583829665800,4465466569240207212,13455072194968025138,1202716223717526666,9302338982894390776,17787103130098891776,1781111865307287629,17943712075440933044,351018037060096077,10034301577983901215,17372647706602833035,351026444447641677,5616292354620149242,1192118768016417264,1275048077049936656,707376419521433646,8610901196872040705,1950059738399113496,12804262751218283441,8777998910988449603,1276508479200636190,9802225636981801005,14990250638151745911,1953275267291565190,9299951941691382637,1276797369873184795,10034499473907596823,12949004584399932443,12804825672129677185,295983311813123345,1153222431900925969,16220591544249594139,6565744361283995057,2176844206333975466,16689832124914903643,8660321637584831217,16382770787797121822,4272573673484493745,5412892147121775435,11869813284661748510,4689618308695189323,8350600205434575786,3706712789590597406,15043061676365897591,4251765232318526535,12974372739949988910,13290367743993580611,1503985994112406451,12737221742863508401,12736430094493659331,5419158764724994787,1503933217504173555,1029689675668733426,14173026291849366283,1503933175673435200,4464950387869855925,822764604400340015,11847634411006072031,13450052284772412334,894994470918857908,12988633886839519756,6576861135308212453,4272559548404549044,4272573834939218763,2038806011951401787,10440954750816697156,890405528736058203,877704171687190107,5425495301949164603,4268036112064072460,8302187194504403803,16661976921876953614,12948100403670513570,4950782765549597621,2159111757820638283,825335155585315647,4284126875650820939,10047897957106886459,5422549779021014090,5407779769279005708,7730064184415374219,10035344104989412171,1503998540625757364,11172176182421352629,13165908760316570379,13166479208943275512,13423906293669082804,12892199671559398580,4950664814585940900,13021235517589834571,13009574019890169528,13423660024644447812,4879849988264735814,16665775633400559796,8594956521676452784,6605677703068672096,4329330448900795492,412823603440850143,1216816577476687366,5616242783619678583,16076632423768898050,12733989188404444948,5337414214498513079,805583463486714891,13380531278226531551,5616182541506579216,10277391233787300674,12767146712337697440,16433083891352379809,17547009509401445383,12804015264900023341,12727418960894560785,4746867537428463175,3624819220553154846,115698381814554379,5345218260763652382,1290979802104482427,4704754060030384667,1990905501060554772,5447834699334376961,8579606880233078944,10121615247486748865,2936387498804334074,12806667327278129203,12038704959057533587,61827351924642579,8214601342935325594,8824586985143306151,5637929691755521247,13491511468500391947,8627677629134289723,12991557564641125343,10916793321641668,7083582819290593970,18189088962723128543,4464072519149833715,11640296179268575138,13338414267139859377,12709185299991138581,13308385082308514017,13308419480641079473,13356299199987833011,1418651548813187985,3962300089480637,17372538200898384305,12332227571746513485,3004360882097647899,13009564014301619423,1157718734237895448,1275322616621714928,1950306788977807537,1274829972865982747,72367725313999284,261511204483162529,74046610869391376,1504126419747074571,16128038954692555447,7856570090329553955,9567920356379526858,1144562964198460413,5616885465681235852,17559593081329380594,5615991161437754189,863866829519511345,15186383719556496399,5617913830485996287,13452827484342922049,17714087660201246906,839587837879530061,49540355318931642,1005097520749030667,11172210266675686891,725982099131117579,863937198466602207,14138171037836369694,17741050381002125494,3423665897798071117,17492226561719430403,12894012505973408333,7925539357729223647,16110306014746820831,13310974598489242164,12835454386096157215,4463277941275708925,13489652022985755626,16130523854621724155,9897667028355775028,11320784003197853792,1045319154250293640,1419163519534718011,4259037127296294942,12805340890417910043,12760979486676487825,10023635336365125857,6600336420267330321,1418935027363437339,12817784460826841403,12798735300007170275,5619280412460043709,3809802558753595347,17855986233115681150,4681163892200657725,310171001283359967,14393698691389979058,16076358503035368903,16079062271952011588,18362265692809327428,13506702436542960205,4962873454131168479,2576304333438036757,1235342074340814843,13741014355600614608,5998214457332026878,4912193825437795551,16432556721194806059,17931237515569939123,7228175006338618413,3155664115900750619,30452109128413412,3236976320351644,3462041255830782828,17303393281119494152,13802843601494963277,9533540764421402097,16096695405361626127,11839383773928278340,16420031335624347611,2007352286362488318,17427737922776412635,8133452883286924861,17918491267847337995,7785512028183979085,16118177319679292328,12825642475546706336,6633228034917137183,5616082055071548639,807637447043505941,13633767927449329419,16118930214585757913,12961203258781464131,15844593666135178738,17373626587078138027,3168065737068467261,9389425619493457675,1095312454022312432,17375469584305803446,13194310186018489677,8452684850441167025,16085595964488272687,16105265128032294592,18001928807806531668,5417256762589515293,15403930518233488220,151751439624130041,6115672400156251359,15698797196148077499,454299877432970745,7268671693357409503,5617225547868920275,9489614239960004694,5971621708134932283,12889193958159022548,5617945725824268753,17415901112514437090,18003250419808859197,13168771176297502285,2412351460440922577,17893610243581582610,12732771594964790061,7268807070405943155,17604001443699619277,17739558320813264371,6115877633833361202,17561880065653731506,526353142132733517,5616680186801945615,17687007133934235447,2535261337159690061,16107496660404343217,2845250238148888436,16072817081101259185,12773580308897893124,17575362987305225712,351172503861206557,16738905476833565836,9749723440962570704,4259027813817621996,6944693253138256313,16075625513757448987,13097050534357220563,12826288803273885825,13275269811145337987,12948325789175230899,9347250844665626307,13897978110147672091,9347393905512536198,5617035727515547707,1989777313429854995,14419237439102259101,1739094827609459585,1046181057828576385,4679492635111425039,9436186568946356754,8421633781542477643,8421517400385998331,5429999038748117920,4962753807760710478,12735408847832014649,13449783938712125620,11584588973935031481,18335525724991998795,8421503175454619469,17547013590126093473,12805497406574289965,11838410684382292577,9574525866855413684,16114570918808837905,5616143660404300404,9574433240245395330,13208480965434421428,4962712037662973901,5616930252042817018,17992304334877719111,16076084533071407181,4309166173558871844,9821772132875456205,9574556385665146651,15586391533015801339,4818637629760881887,18412086418832486591,16112659497137670189,1823388967937898116,4129223154590516447,16130712013599700191,8421631749586273156,2285310662586396925,17572016937930907403,11246010748434081613,15474668177371023419,4962855994095099708,2378266818488832422,1218329666941326264,13266373083974538161,2369211279108414925,16246493424332636416,13055358442522284065,1261880985760837899,3313614544567914786,866941021561043835,4895945011700482788,5617559796943024868,5530349684689002345,3333425462406531870,12444604604217614173,1111451814260384479,9893830790915640819,3269881627500188895,16135582266637434884,14505526591654196884,15658444984096157052,14950066131476033009,12343874273873088460,16086862403373959936,16464029921347238292,12321860967183016962,16432278517872376241,10253177976586629298,306454321269981248,11889592742605519883,1187836514604943076,18157117652793791711,16077375478361490705,12989125553415911297,1895450933543044167,17663926545049940191,11880487004267166285,9358429384963125971,1559616580336484426,9286187470900470495,16089328080205481205,14954851238655492177,11880452874391455437,16116779971994684489,16072181357139245988,13244704835490412322,18036336862551138058,17997473844267365599,17743993355361004365,2512792323223448141,6579183688339303921,5617632182544823855,18067800367056129147,12889507649027095232,13033306318399277834,13033324198040232121,4590854348464672251,15824254540668620279,18108409729516942303,14186229141303579615,17493352165273550256,14186140109704477773,17583193948939898356,13968823806655639532,12757323040281320213,14186298536168894897,10110002322616618423,16130586812099125147,5618332755546733252,10154576978196619212,12665493935240489739,12750206077273953503,14111148918133279503,13451021370188975608,1107235653391724794,18060806200102877387,12286433272885361485,18067223781112602555,18031091255636614477,16104113547878835517,854080818116425940,13677679255246397658,16080416876966703280,15338991694812069284,17346089751373986475,12731871451071319613,9893843051444484793,12939368897809014749,5619881967715479728,2512729513517178861,18252519457712747254,4466198304726770911,15037722431523708885,18290209737260718512,12735576822450588237,15689927022823230960,5619877226349460733,16112575780762214206,18430101435079065524,4463271447877348685,9101195090300214245,16492071736545369355,16109989367676919576,4464144611648864212,16113402268916899797,18283740236838992612,15799223423367896653,14174199501089624543,16112642639712427445,15267162996027029460,18439108013995195824,5619842184097293629,2142229846248381342,18287082749788287243,17358244751441226829,12798752932872805197,17644834231579380509,14824131296494481588,5618228300650249677,10511266419100147599,15784076493058690550,7295265228911889905,13969903182379474907,2512753251429636888,2255723300125560307,16102934862301885136,11880385519255868132,940084975691165885,17346348160719522684,16136201743022149453,4463261536111558644,954212800854166447,733507162148113165,18050179487122170591,5618716325728489240,423080807327195133,1030756647789398801,4631025002507132764,798766271254540548,3485207793686807051,18109501112900126175,7948274882685151517,17995526350354226075,15556804320364793949,2387482892128268466,359473729745341937,15933657545105081823,6897630061219143430,18434495983879478770,4464686488689021021,13476423339839937612,16081262370227287488,18421093758345803269,16122690891526687309,17780457194626861812,2157768256526445581,17645097077917736901,17239214249827393019,15782266692651267295,14898213089863137753,14174036690436277710,4629801762544799438,17344734188514660831,3187971721522848093,5620478999583087708,6689602410758757475,14114101028695314609,17588209507808179652,17204313875977085504,17493211497729540207,6769689402289203533,3226251644960189537,13033358282768232236,6771186091244342769,1576038034419605393,14033221798456063435,6770536644718317042,1053042134583861185,16081277715889329631,11174096915167837973,10041985098196443116,13033167443391626557,1238144439511793074,504211702023982578,16078516946809828575,17586376622314746116,3421648026499812160,15339115243075663579,18362061748036525561,3311769867463246429,13125142570527416170,6769119855275494896,8241017452712598480,12618735379787222539,9393929079215827188,16071952809045075423,4465624553596255749,18162914346586726316,3452657809695421021,17464394368635002363,17432325275075584735,3557266664736771930,2728982697343716113,5616329443745422833,797520452861942603,3701380781959156060,3881913066836997599,3034848226090708214,795856606554480476,14498458498972005855,14396096917305253365,13033168161418049975,16071952458151321077,6579182977009697077,16078432709459702235,6772347174561643061,14151399889822670803,13916450730123742709,834113646758852549,13051677035952029711,7732100983094030512,12731885285170416395,6768987064218377721,17298102271854632724,822502817399784541,13022907848997592846,12731870488556777668,12737509831821537476,12731927594441945284,12737500004936364224,17349190335845415348,13380391468154973005,17992074852990761392,12746517037872796765,775757413118226633,7052501080692180447,2092847563943135478,774817325843292383,17992074814405152267,16072216544683988061,17432520324680645189,12852693759477924957,8885023240190860043,13380401960040390411,5166978955622424128,3101584915801254702,799601005194644267,13884897477435711387,18071482683051236858,2728915342514248717,6772517397122887868,16071952673738001379,16126276510068635461,13033289013503507781,6773209188854771897,9952382751285890309,15756319097763073547,12991558625588264156,11226526220755459284,11212307174923386944,11172041653212613390,12797993282176537567,11226518442861075229,14814078533259908575,14829679773311765326,14222098293558529435,17993469167350140412,14511125544244622685,17921194887334460620,8241012436162550605,13327240963258293003,6187802118165937344,3311153837239040436,12733177940339890968,10055142738990330832,16190740486690746545,7304258868169464240,7052389609400391135,16072796880676462074,6773148876019510821,17608505754642263204,1004497032510330335,1148682546658533133,13494437618090291391,16071952770658910384,795917823073367458,6771637787647401883,16193478344213323637,12252899971739835888,15267162191098627551,823382444972432151,6769105794374484959,15789541911580097413,7367319043370472927,16070040570557231371,15818398853509354069,16101316381302316817,6769970029919074515,6770234375324164005,13122913187468271557,1273212733470056927,16139775899527393547,15914836917172957189,18439109044000382859,6772397750631503197,17344230640057474064,12823258815551967053,16105820036592909821,4640361236011203027,1013838438795053899,1202668743666281227,2764631166121869323,7340663287072384479,2160709534249786869,12745380690880498650,7340757072190765497,18428643710877896182,1017846601627974461,18348192466863247583,16124643622046899789,10655254532384165989,12758715357210955034,3881855823434527000,15069350454959226361,6770815554456060164,12961160982144868230,16121580495939960267,14284843804887217140,12973546052486847985,17583193576358436340,5616235848990189085,5618716489276514095,1259894137915378512,6772774619584764683,16074857789163015142,16072145335516970853,4681322346250630323,16095669294322283969,5423026502337690211,289485877625615540,5421754173181271540,6674719412806791643,10110002820890254572,16072886057925367263,17710236071118108164,1950533731157806912,12804016319762078609,2428032952169465873,10787731960821285089,1274995367231882848,11248614766211182595,2739883718273162652,1025132421228737024,9635875486549065959,9295572739345638921,9567932601604828187,9346589570698320654,4667009445378726764,12770866155946524684,16076508629885981105,12948888730402403701,289272830274680525,4259027934661161908,1952885599467416859,4901072033946804507,16076473057639510448,15110139841812215413,12805658786625860027,12701281501535385025,8493537362959380913,16409357839389405623,10487652838823670192,3319171117414570906,11390134590537540402,16221465282096456075,13092439586307453039,13448231393886843825,1984811156527542705,9228167399442182583,4289700296005654562,2887090006908441825,1982007149061476786,11800]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 842 = stop_d_7.length := by decide +kernel
def stop_d_8 : List (List Nat) := [[w0,w1,w2,w6,w3,w187,w4],[w0,w1,w2,w6,w187,w4],[w0,w98,w2,w92,w6,w3,w4],[w0,w98,w1,w2,w6,w3,w8,w4],[w18,w0,w98,w1,w2,w6,w3,w4],[w109,w1,w2,w6,w3,w4],[w0,w1,w11,w2,w92,w6,w3,w4],[w0,w1,w13,w2,w92,w6,w3,w4],[w0,w1,w2,w163,w6,w3,w4],[w0,w1,w2,w134,w6,w3,w4],[w0,w1,w2,w92,w5,w6,w3,w4],[w0,w1,w2,w92,w5,w3,w4],[w39,w0,w1,w2,w92,w3,w4],[w0,w1,w2,w6,w3,w451,w4],[w171,w46,w0,w2,w6,w3,w4],[w0,w1,w127,w2,w6,w3,w4],[w0,w1,w89,w2,w6,w3,w4],[w21,w46,w0,w2,w6,w3,w4],[w46,w0,w1,w11,w2,w6,w3,w4],[w33,w46,w0,w1,w2,w6,w3,w4],[w46,w0,w1,w13,w2,w6,w3,w4],[w30,w46,w0,w1,w2,w6,w3,w4],[w46,w0,w1,w2,w5,w6,w3,w4],[w46,w0,w1,w2,w5,w3,w4],[w39,w46,w0,w1,w2,w3,w4],[w0,w1,w2,w440,w6,w3,w4],[w380,w0,w1,w2,w6,w3,w4],[w0,w1,w2,w6,w3,w319,w4],[w0,w119,w1,w2,w6,w3,w8,w4],[w18,w0,w119,w1,w2,w6,w3,w4],[w50,w0,w1,w13,w2,w6,w3,w4],[w30,w50,w0,w1,w2,w6,w3,w4],[w50,w0,w1,w2,w5,w3,w4],[w21,w0,w2,w6,w3,w32,w4],[w0,w1,w11,w2,w6,w3,w32,w4],[w33,w0,w1,w2,w6,w3,w32,w4],[w0,w1,w2,w6,w32,w8,w4],[w0,w1,w293,w2,w6,w3,w4],[w365,w0,w1,w2,w6,w3,w4],[w0,w1,w13,w2,w6,w3,w32,w4],[w30,w0,w1,w2,w6,w3,w32,w4],[w0,w1,w2,w305,w6,w3,w4],[w0,w1,w2,w5,w6,w3,w32,w4],[w0,w1,w2,w5,w3,w32,w4],[w39,w0,w1,w2,w3,w32,w4],[w0,w1,w2,w6,w3,w76,w4],[w1,w31,w2,w6,w3,w4],[w0,w1,w2,w441,w6,w3,w4],[w255,w0,w1,w2,w6,w3,w4],[w0,w1,w2,w6,w3,w320,w4],[w0,w27,w1,w2,w6,w3,w8,w4],[w18,w0,w27,w1,w2,w6,w3,w4],[w0,w27,w1,w2,w5,w3],[w228,w1,w2,w6,w3,w4],[w0,w1,w11,w2,w6,w3,w4,w240],[w33,w0,w1,w2,w6,w3,w4,w240],[w0,w1,w429,w2,w6,w3,w4],[w366,w0,w1,w2,w6,w3,w4],[w0,w1,w2,w164,w6,w3,w4],[w0,w1,w2,w164,w3,w4],[w0,w1,w2,w431,w6,w3,w4],[w0,w1,w183,w2,w6,w3,w4],[w0,w1,w2,w215,w3,w4],[w0,w1,w2,w6,w3,w312,w4],[w21,w0,w1,w2,w6,w3,w8,w4],[w21,w18,w0,w1,w2,w6,w3,w4],[w21,w0,w1,w2,w5,w3],[w224,w0,w1,w11,w2,w6,w3,w4],[w33,w224,w0,w1,w2,w6,w3,w4],[w0,w1,w11,w2,w301,w6,w3,w4],[w198,w0,w1,w11,w2,w6,w3,w4],[w33,w0,w1,w11,w2,w3,w4],[w0,w1,w11,w2,w6,w3,w56,w4],[w0,w1,w2,w6,w3,w56,w4],[w70,w0,w1,w11,w2,w6,w3,w4],[w70,w0,w1,w2,w6,w3,w4],[w0,w1,w7,w11,w2,w6,w3,w4],[w0,w1,w7,w2,w6,w3,w4],[w0,w1,w11,w2,w6,w3,w4,w190],[w155,w0,w1,w11,w2,w6,w3,w4],[w14,w0,w1,w11,w2,w6,w3,w4],[w14,w0,w1,w2,w6,w3,w4],[w0,w1,w11,w2,w6,w3,w8,w4],[w0,w1,w11,w6,w3,w8,w4],[w18,w0,w1,w11,w2,w6,w3,w4],[w18,w0,w1,w11,w6,w3,w4],[w0,w1,w11,w13,w2,w6,w3,w4],[w0,w1,w11,w2,w6,w3,w4,w191],[w101,w0,w1,w11,w2,w6,w3,w4],[w30,w0,w1,w11,w2,w6,w3,w4],[w25,w0,w1,w11,w2,w3,w4],[w0,w1,w11,w2,w5,w3,w4],[w0,w1,w11,w2,w6,w3,w4,w192],[w34,w0,w1,w11,w2,w6,w3,w4],[w33,w0,w1,w205,w2,w6,w3,w4],[w0,w1,w2,w6,w3,w86,w4],[w96,w0,w1,w2,w6,w3,w4],[w12,w0,w1,w2,w6,w3,w4],[w33,w0,w1,w2,w6,w3,w4,w330],[w33,w0,w1,w2,w22,w6,w3,w4],[w0,w1,w2,w22,w6,w3,w4],[w33,w0,w1,w6,w3,w8,w4],[w18,w33,w0,w1,w6,w3,w4],[w33,w0,w1,w13,w2,w6,w3,w4],[w101,w33,w0,w1,w2,w6,w3,w4],[w33,w0,w1,w2,w5,w3,w4],[w33,w0,w1,w2,w6,w3,w4,w192],[w34,w33,w0,w1,w2,w6,w3,w4],[w36,w1,w2,w6,w3,w8,w4],[w36,w1,w2,w6,w3,w4],[w0,w55,w1,w2,w6,w3,w8,w4],[w0,w55,w2,w6,w3,w8,w4],[w0,w55,w2,w6,w3,w4],[w43,w0,w2,w6,w3,w8,w4],[w43,w0,w2,w6,w3,w4],[w18,w0,w1,w2,w6,w8,w4],[w0,w1,w13,w2,w6,w3,w8,w4],[w0,w1,w13,w6,w3,w8,w4],[w101,w0,w1,w2,w6,w3,w8,w4],[w30,w0,w1,w6,w3,w8,w4],[w25,w0,w1,w2,w6,w8,w4],[w0,w1,w2,w72,w6,w3,w8,w4],[w0,w1,w2,w72,w6,w3,w4],[w0,w1,w2,w5,w6,w3,w8,w4],[w0,w1,w2,w5,w3,w8,w4],[w108,w0,w1,w2,w6,w3,w8,w4],[w39,w0,w1,w2,w3,w8,w4],[w34,w0,w1,w2,w6,w8,w4],[w0,w1,w2,w6,w3,w37,w8,w4],[w0,w1,w2,w6,w3,w37,w4],[w69,w0,w1,w2,w6,w3,w8,w4],[w136,w0,w1,w2,w6,w3,w4],[w339,w18,w0,w1,w2,w6,w3,w4],[w70,w18,w0,w1,w2,w6,w3,w4],[w0,w1,w2,w93,w6,w3,w4],[w66,w18,w0,w1,w2,w6,w3,w4],[w66,w0,w1,w2,w6,w3,w4],[w331,w18,w0,w1,w2,w6,w3,w4],[w0,w1,w2,w6,w3,w122,w4],[w18,w0,w1,w13,w2,w6,w3,w4],[w18,w0,w1,w13,w6,w3,w4],[w101,w18,w0,w1,w2,w6,w3,w4],[w18,w30,w0,w1,w6,w3,w4],[w18,w0,w1,w2,w5,w6,w3,w4],[w18,w0,w1,w2,w5,w3,w4],[w108,w18,w0,w1,w2,w6,w3,w4],[w18,w39,w0,w1,w2,w3,w4],[w0,w1,w13,w2,w302,w6,w3,w4],[w254,w0,w1,w13,w2,w6,w3,w4],[w0,w1,w7,w13,w2,w6,w3,w4],[w35,w0,w1,w13,w2,w6,w3,w4],[w35,w0,w1,w2,w6,w3,w4],[w0,w1,w13,w2,w6,w3,w73,w4],[w0,w1,w2,w6,w3,w73,w4],[w66,w0,w1,w13,w2,w6,w3,w4],[w30,w0,w1,w13,w2,w6,w3,w4],[w30,w0,w1,w13,w2,w6,w3],[w0,w1,w13,w2,w6,w3,w191],[w25,w0,w1,w13,w2,w6,w3,w4],[w0,w1,w13,w2,w5,w6,w3,w4],[w0,w1,w13,w2,w5,w3,w4],[w39,w0,w1,w13,w2,w3,w4],[w34,w0,w1,w13,w2,w6,w3,w4],[w25,w0,w1,w2,w6,w3,w4,w191],[w0,w1,w2,w112,w6,w3,w4],[w0,w1,w2,w112,w3,w4],[w346,w0,w1,w2,w6,w3,w4],[w0,w1,w2,w51,w6,w3,w4],[w0,w1,w2,w51,w3,w4],[w0,w1,w2,w6,w3,w100,w4],[w0,w1,w2,w6,w100,w4],[w101,w30,w0,w1,w2,w6,w3],[w101,w25,w0,w1,w2,w6,w3,w4],[w30,w47,w1,w2,w6,w3,w4],[w47,w1,w2,w6,w3,w4],[w30,w0,w1,w71,w2,w6,w3,w4],[w30,w0,w71,w2,w6,w3,w4],[w0,w71,w2,w6,w3,w4],[w30,w0,w203,w2,w6,w3,w4],[w0,w203,w2,w6,w3,w4],[w30,w0,w1,w42,w2,w6,w3,w4],[w0,w1,w42,w2,w6,w3,w4],[w0,w1,w2,w6,w3,w117,w4],[w25,w30,w0,w1,w2,w6,w3,w4],[w30,w0,w1,w2,w5,w6,w3,w4],[w30,w0,w1,w2,w5,w3,w4],[w39,w30,w0,w1,w2,w3,w4],[w34,w30,w0,w1,w2,w6,w3,w4],[w23,w0,w1,w2,w6,w3,w4],[w25,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w6,w68,w3,w4],[w74,w0,w1,w2,w5,w6,w3,w4],[w0,w1,w7,w2,w5,w6,w3,w4],[w0,w1,w2,w5,w6,w15,w3,w4],[w0,w1,w2,w6,w15,w3,w4],[w10,w0,w1,w2,w5,w6,w3,w4],[w10,w0,w1,w2,w6,w3,w4],[w12,w0,w1,w2,w5,w6,w3,w4],[w0,w1,w2,w5,w6,w3,w20,w4],[w0,w1,w2,w6,w3,w20,w4],[w23,w0,w1,w2,w5,w6,w3,w4],[w34,w0,w1,w2,w5,w6,w3,w4],[w0,w1,w2,w5,w68,w3,w4],[w74,w0,w1,w2,w5,w3,w4],[w0,w1,w7,w2,w5,w3,w4],[w0,w1,w2,w5,w15,w3,w4],[w10,w0,w1,w2,w5,w3,w4],[w12,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w5,w3,w20,w4],[w23,w0,w1,w2,w5,w3,w4],[w34,w0,w1,w2,w5,w3,w4],[w0,w1,w2,w432,w6,w3,w4],[w0,w1,w150,w2,w6,w3,w4],[w0,w1,w2,w6,w3,w314,w4],[w34,w39,w0,w1,w2,w3,w4],[w0,w1,w430,w2,w6,w3,w4],[w367,w0,w1,w2,w6,w3,w4],[w0,w1,w2,w113,w6,w3,w4],[w0,w1,w2,w113,w3,w4],[w66,w34,w0,w1,w2,w6,w3,w4],[w0,w1,w2,w433,w6,w3,w4],[w136,w34,w0,w1,w2,w6,w3,w4],[w0,w1,w292,w2,w6,w3,w4],[w23,w34,w0,w1,w2,w6,w3,w4],[w0,w1,w2,w304,w6,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := levelStep_fast (nl := 842) (nx := stop_x_7) (decHints stop_P 15218 [10844275518243741673,17789764874231933193,16806886137095775878,11074929762931170816,463342673678634640,11330897136607946014,7054306698947303102,16518644770127601694,7732540861150363137,2032734462254631759,7732520796728266339,1567072330273680927,17430784968424842086,16961419202548460468,3459070413925332459,16577350996534582137,6253291648751985,13039808714773365495,7732520796728266339,1967892697106507887,7365213583562400614,10618239864895246705,12818952141011072441,4580460847504100853,10851025925711489389,15243543334760989430,13245857464214218295,3139775655053793010,10780543502819439403,9689324392579150309,2824353276184386048,564540909491600719,12928487299827340729,3472803699321944022,16156232032389006048,3979691008057018160,12912577580918628407,2185005277104542386,6417164574526714342,2189644803859874302,8033118149928042031,6205493783014606779,1010495296882729973,10940850678043194237,136897432645360475,1011341781906622830,4840808737758500089,6944097925036751727,7485234304225648224,12877676682264621099,3122449382796502007,16181600245376746160,5727183813632820102,11238890630286849776,6319647469369780150,5624783761906039588,1010437240258346166,3133708254980343045,3133796617315625853,3133709100764724587,563759731579890557,13766264906439459902,12174388686544900282,4934574408702313595,12780668525056523259,360356495861227455,12745234284672836878,13164270985114202850,13249623276289241778,16148989834621857799,11385798919997564849,16180979801435303913,7609359398634298961,16792118087340953919,2188161309062078041,6221017006886224358,16518688384520629006,16541973859950861921,7306407485171392527,13236214578046532446,4910315464394100567,136830232843669599,13327377646243340384,9032951308953835901,3315184081309498715,3317190288677953545,6801637733291741001,2192056180725444704,17304501156522759664,7775805508247019720,10655585317130506393,5773141795359811038,10512863754966808048,5717237150119945621,15490050412173314849,6442317433753277739,5984817401280410969,3523460808932375734,3139543204088892363,244168905098353043,8895258332905589744,6004753764483450802,5041552068867488526,10417353938701899445,8236884380447969504,563335899954759439,676676278591133113,6869539607589957641,1011182293353959269,3524404650859638275,8531494805964390496,1009768928180372323,563477849736957892,16156434995072926589,13118431245840332466,7473319090153552743,12962843501149523835,8876034646306926423,5959028853718066672,467000004732191413,6813726575777839982,5838192049718838773,15552814853714216395,8871532742781163447,4790699655232929604,904946920655715323,3133708732312979408,16176133253185219453,314693619645548498,17482720799726198606,18157125976977289529,5827745929837282561,12817379804704690270,3133944651926174503,13105610490684551392,16183650200008605191,16374614355070877328,447842313941884417,16541164981777982814,9080961623496812469,1433559744545099273,692993476224207819,7054060875435469070,16695823585274907126,14632300608197091376,13356429345292378571,1217884169525379525,3473254981889837558,1036503143681931184,7040922961823424528,7040851704889610510,13186567589109760017,459613966780118967,14632476759248163430,1434056951639138763,1612770399096038942,7232858756971147790,8072758705745323397,15671841145368299279,13067262506488446983,9286570930273262442,10836880290972328704,6935712190403673485,9663347592320238560,10174546655636346544,288367944076416768,1032086473937882398,383947623520818475,5789061027796952462,3111435261794331392,18333971496933803232,12834699269325770601,6921998082314874815,16509633352321336832,2162262260670133857,3098755827352537061,2442363882870221717,2508267933619551013,9684910080159090274,17475952630005006715,11465692219834901129,12878460860769177177,12925936037037166738,31942420772322103,2675390096396694479,3972924680035464571,8929246489241080699,9761627019026004971,4674505935637905631,17422021505481444852,17338403097365503751,17899450334261412381,9720661314790433417,7215293687867210911,2388261807898893086,17358568826923410895,1238040296725538412,8882707549196999449,64745970862545787,8887767080071352294,1217667346603633429,17755295826307977230,1707165413794834105,7570047069040042363,12921760691985067616,3472290939410583150,7329528902797307489,4495123496499798302,16579915695314067939,4612085444825616449,2158728482283146758,4675130112326338210,2062393572939162726,6773770180351968014,4469267417988969593,8292078089293133143,7728462863892112230,16219698046353608193,6187968157647845168,13334643456559080805,3337698052556083890,3522112149303332432,7215293707712665521,1535815564160786702,16507194697405435918,5959028853718064737,10234002443897856693,6168233326086586882,6917946271138709359,8867049327179016143,6135345599113231206,5787371873315710225,4805587388840214784,12838375727778935851,301179404899586738,2086538955463722046,17376065613537953008,1288048465403781452,16163438034642131441,360356508756209686,12745234284672836878,17371474547051466210,4602698039548961116,2190011087796101216,1265952756438483345,8897964621464350688,4697501863318087403,5855049918365949969,434035505254829744,16509644180385827086,136548354774097681,3452306023557078789,4467908457278733824,16527654378588739045,5050194955313184257,1011478155896631775,9970707775384062441,16793370634752441857,2159020707797663791,2162031368187471539,17969100558958463973,1006943474886439296,3558156088720603476,3593698155711014385,16073364881584168555,1361782538722757681,6994343332158553782,1245229815199820779,10787731960824738806,459613538905845761,1153312105765923686,6990414566640259521,1578207182385780241,2211573507537419958,4471967788893802527,84208391034036267,2158596459180633454,17617824798756667156,440791028934316289,7926870167108922987,3127739909776223750,16149452929007845163,9186021814004437687,13067112300862047494,14656267174100541015,555138453847672936,1034211492540450736,6155518350118653112,14638865025960370043,384591234073803093,13837546025874982224,8902772244668971833,6304893510287012527,6375786119043962235,6168866833908353806,6182078559731351419,7750948642744043008,1152360643810786126,7840640884121748472,281067588250099806,1024203411328984638,6003548296252362249,16361021634618252531,7557073601245460145,136865025147943392,10440110494140204702,136844316637473579,1043488985965072638,2191141055792013139,6200988663772243168,7722383818719936005,359727109388335915,136889162085192159,4461112340355606046,16156628723102030687,6797022652259180124,16149439735993000801,5836629954150850713,7022510651244241246,9750820945703884256,11087895628176970207,17374412579004125408,11087895619587178391,2184474380338106592,17379638414069063526,1179908597977452916,14920763190198464796,9217479900363300351,1157458550518145385,15356707732968181811,6599384838151344358,461512370940877852,7980010091919574529,13108829942519875062,14264608614209678174,1157556015106883862,8291515162150663416,16938357132160268305,6917975110347287167,1640997694177959966,12746894375717527808,12618717915804298942,4469171298419867924,84208391034036267,17294493130233700142,17609601441518903324,18397731240009487901,12791944739928609098,8890246847358546402,13596963589154605062,361054516980438311,605957786712767317,6398688786574629056,13359500585377257059,13598153247076422322,13077079115918511468,6136080490514928439,14684846782525691179,7052491323308422572,4492258694661877337,9576240813575988608,7052404708964456651,6584790194635327418,6318802069213617707,8893618774749983055,8887042611106046431,7551240804497034838,14652685142122165320,5995745977684615647,7052459132658274334,4674545889549691743,8264997237993218744,4674502784403550763,6364245238820132952,18053368466407296600,10589976079583273834,3144271834173647374,8886319765593700655,16349740661902288821,8134244685975355232,5931842509090007074,3978126692901133859,15563454222639242741,18355749796191119050,10589056269723185042,13344053939399749858,17573832411859292917,14631833222614409772,3350500194058550966,8205408641244881490,16324126234203579004,8205531161907357171,18014822779404688895,8897796440305903645,9712057068409741861,8224391283930876091,13514097477902346274,16077326760460972258,10720177190291907713,6855166798428923912,2160514513210046510,11168566951963847528,16090508199351977848,10284228538738903681,3325775837462328290,13025171844975329759,16752079676062877826,17498769314822260739,8285128977801603101,7203165260960282616,2159628547071098760,14605331067041396777,9696777267334733700,5497916272928994505,8727400804367643848,9643551250616213324,9995927520542754432,9509498809102157964,12186167242279332732,17772345419981623775,18066378658536927091,12649927318691510386,16911139225458707963,17431944386600184049,13314286808535442445,289869448068557734,9348242604572375892,3364119557932728172,16099431584187648187,11698754600396825249,13237534528927992754,2159415185405347927,9829702077509501514,578830528506538018,612916648908145128,11664191628294188160,11724777249212169352,13425989953941266251,3822049041818721783,9415815869202905683,10134219176751899640,13523103169360256938,11857815686719422346,18204077097470180142,16869914930120940061,11114705053743701851,11989059254559305897,723489646916270278,71108317063019098,2160121563426762698,17927346529429273384,4587659465633566371,13420625716237217738,18061908679320183803,13313572592253861080,18063879456644581579,12817169064539110250,2159135249889615782,12299858055816526491,12666033975008951548,1368445434945387516,17523839425241477423,3398866088885301010,12915960987465670449,18094886588849017484,16314376684010873634,2531900581548203504,13969900102980936462,4331884370416754481,3613225965975654994,12928768836577795570,1364924851840810174,3390684056246103978,3421642738610934513,2927126644645605857,2160798977583213326,6981198223793449884,10511135612273286946,2160190832644791794,2472725424291242587,13969952926783710499,17571952817514425888,8897796440952400925,2172466017393315365,9568029865734734053,2199469762357513292,1758131084136424226,13969923220126444465,9438451844944200224,2748644199449397127,8656131647984706830,1008446724923517816,1005646193491233012,13106071466219097332,6277439959002049422,2160523562689519842,5514061864750080619,578760158264865992,5766859712362993752,16179208577640269912,1031860953512271744,2890499464686860984,7798013669757595875,12339051482805414712,15218426024693566557,8579607602232822277,3720223964662859457,10320744871612345399,5488542634002830163,361792136548995768,2159414510176742280,9826042899322602058,578830528506508066,612925445000868072,9784003786475751438,16103865336153775603,9015631079620921041,6139413411289312051,3975083308004806563,12011189124989843506,1216996687182094187,3977702365402165623,2473006906004171790,2464280857505063461,1005064808093917413,3151159733704272661,2400663979089285343,1517135492873661214,5931905593635462325,7430361463192860107,16121524317692322018,13969922687464356257,8273639311115673379,13569111832982376927,13569280748950409042,3153912529672270514,5705021877378006095,14191612425101058748,2157317362673540175,15122910043523994854,14218525514554007387,16091625965806470486,17086076907964399057,16107959085690913011,5832318896993858689,14564061116677349228,8000922566958883295,16275760692284481330,2157856242578365938,15123083279441452876,17499570635650752288,12641074145969262109,6736855019626226990,3128923242171755404,2749204054396657757,10240612468376235106,16329522244680187914,7791909199532270192,2792480612166590943,6378552049623835244,9358376334997714971,12621919457824479250,4975898018581926494,432845506049495263,3346701380321702438,1021668261828556386,17429717936869481975,3112747252890893853,8526251981879455973,16336011318902604643,12857310432664564561,6015573782836408951,16126241679184196366,8302383842862087905,18306982502242809314,8302138651757711133,13600508518845150690,2676860165233781950,2670112784048682278,4548057431894323679,3815076033368846562,4148346729448977209,2530495238795322160,13182562982347813426,3832541067159141566,16211254277551022622,13600507907479892447,16081828579807276222,17428749360020990961,3702915687918411324,17428775759782273792,1120741733586837053,14605105297303980240,16357348491515600511,11280861888625946561,1151829083491394445,7723887896700845216,2175580803300524864,12417846918053600256,16391791704906898475,17998571267471914944,6913552764341382941,10516155210594239868,1025347086493913587,3978718485402038428,12878359321114811406,3834031910373601972,18063941263047240462,12912514106939585906,14608184066731683322,3716025081983308282,11033638294596483359,10518472978830047519,778207064280175095,13132547025119937247,11285084409554760170,16117066992903564204,5777541575113129825,12914568063346552311,773124537409613306,207025042779454128,1024134547461123577,18087264981882682039,207018004270792749,2742167869804666429,5777540955205936422,1008450862099450859,4481330621606781557,1020803354758435039,2544020037232931811,2539517829751919141,6805187656490868526,8319026412499838242,8590068896205271923,9587597077769281395,5827479970089266123,16342414933903679976,482743010623303154,4039227218182746168,1006924913270862135,8887771724092484501,3077463051862770588,17553962019469537911,14173596257878745389,11284958286626640569,8773855528247476453,12901702641082634975,13852987754559494,8321541857139023772,1005062177880597404,16070298309227121845,1083975873482935777,702579073376923120,17992484209581953759,17343973432786366237,3310317314118753280,207077819262623504,5827467407309876060,16081145965967356603,13046350554999208784,16081145966085976619,6079666763330354000,6876810894586024671,3409556947972244818,3312699752061989047,206896343087767457,11250323861573335486,3247904302080068508,8198769234111373541,2157917081910534251,519947778905219647,12410778377915924528,2844964025776446507,2512898789559711534,2493914202063917648,3553091578167235383,8465495519722255027,8198537219168085811,532029655499563115,2814229952513191408,11250802406577865439,3310640236351921186,16708630190194105378,17422518271461174769,10208002421604424928,2512781830926663543,10168092416005582388,16389693591149317404,2512760591591026165,3311468316235527031,16117014035502915474,3311266072215632930,17450874281096438754,17525113293354523483,8480778699783494528,2043283051502046299,6565247450798038107,8319075669327698716,1005630036869590515,14173728386214393813,5827500443968599216,4134798577020705821,12835591416192289081,3905150078878179694,8135192104527074838,4518823537947115750,6007448642675172198,1004796603801155089,16208987106804047077,10625819256638807210,17591868499290022803,7976333875366072800,3594187406981672433,3342574954502210015,3310400133730086387,17658109704454223475,3665825755597607725,17564933486420571963,1011339810415301421,16502594218751840745,7385342522497069921,3595564659600478431,16097823358471507742,16426050554356985680,5827623786297374130,4161852993699832063,4481889988890453534,4818630544385500702,18024582120671489584,3342627791454221357,3750995200486752991,3692986771258078819,17430089880053462107,8371613253430934301,10677463257660154691,2193788086326375547,17802279757324247263,16653175630371168900,17321089771902035137,436270978610431501,6980381536335217635,3906366224429626928,2453368828342526783,3615893808735118899,4818620991067663858,2446051762135818031,17524103307334895631,3513712278508805921,9732053489723454175,17516542802165695239,17836337492243171613,1094869348806497819,3331611351834170162,3698263594802548273,8319647005528685235,2265575801225630431,1018360446080610546,7074576805483389425,8138410182594073119,13915171845926121713,3665772811591540507,1141976928599612958,13949105965415473394,1015027709261954155,16076534412807508195,3313896019098549330,18142739201568739813,13862887854688027693,7356646560239718459,7124431698659504913,1240229260869119473,7717113172925886822,3472294056758032051,1288895027080020752,3699194671585497315,71547424420716924,3474023734668845791,6980453056419923459,1007302955048573139,12962328892862853430,1260745718412914968,8515727346128642929,1267250889985302065,16072809492443966970,16077326216357362530,4478916837377188960,17461109024812376294,7233026668080842285,16301755084254011371,16132165944454668529,16132162562151216930,16135098264766559328,16964707071568602930,3326684438888308518,16103556010948292838,3270421639679931490,16077338721944490533,1134092850944769890,6200880255598709416,1972965323509579059,16085929023013600946,2513895031281168450,11702076844406600163,11606184018208785650,8277374101588144610,3311050821515489826,16990768637260247879,13643107459497550047,18146659157210192809,12915960209020376589,16960035900218805948,3630836311135087563,16083289812843508515,8277425772124058978,18016495136596766197,17717890107666761517,12810505755152682896,13334924477022138920,3665809347779409074,18096050536893616370,8865248537679505247,10511379452073472191,8277402336862088700,16079189734155542331,17450888763456760769,7124647528815055917,3310945268411015704,3310553507075847878,16083207687716978535,2171723340286128514,8277373012138844749,17428661337119469042,3261414400667570779,17763005450123772639,9430256729623394349,10446397439585811225,2371443321400658699,10445739860539013391,18024214472436951822,17946590592730346285,1367721761118925200,12728067481043866831,4818609906111938880,3310696710041534233,848979041720655784,16442066998674686687,12762729512906388194,16730293056327527920,3310339870986612210,16084938063999863577,3333472197305836690,17767509054045888845,115173811113916717,1986895623972531697,1216831813608075548,7570306715296240351,3531110601593118497,2351688216751440643,13020672550320674994,151065255603991730,2171038709710913793,5931489272127242975,1886429004225781281,575934086504918513,16126010443451141669,18061887932257318752,10019989517959853581,15184532255866412843,1780103689335076027,1019448639012608177,13596393362850766593,16293489376388984311,16092819364675661297,3310755280217775954,17627897332453532165,1110750809882188333,1756650012007259934,1256805286823403105,1309530305349526239,103602307240338143,9659647328218473183,1097602742318325526,17832109239242052142,7017042603325501408,3311859603522806369,14708182171087102292,7290748246445389602,2430645135710642911,17443102360669970215,119958890281384493,1112642611706473969,3704478472316449224,1591784965758989967,16084341309437768470,13550822427610445378,8206609874895987231,14568566550983303903,3313066987637648882,11736232392268111704,11736229405113593329,16112241129565920253,1085617180453837474,10318744454081243383,13599769780527102134,13154900942791874737,1087354547165272245,17300139195458064151,6980358153747437168,14280938816963817786,11736129715884462907,11736198526062243326,9430355516842520063,11037751571453062646,11736281732786347793,13914939499651776533,1733623902426087707,16290008246056595814,17372120088956821264,10030567715436049965,880650774670678193,4522140979984085009,17326155984364757779,17404211301255956269,13415644814496606509,12889120935606681649,3702915687918411315,3696098442285933312,1780525900909757239,8195894411368248031,10167458777730747159,17979177954199877089,7053035237140445485,12835573815414210830,2191431754316183070,6989611323470798849,2458427079964823137,2814223539472178309,8680821026605399848,9766142822795436664,12889152747875748999,18355749259653671719,2844434070965295917,13487713375766953310,13742138770124636903,2820702682613595836,16308140227225855806,16342206211841648466,9351725819746790900,17834731884737093964,1015686478203185965,1040737722249934968,18099394612892763336,113933286187505691,5890531844759316584,2030555812335655768,16075647445845993404,2005440716288263106,1735883330211105980,8196394609067038744,5472362538258762689,13579163925021267343,1278020735201972673,3310453326828212450,8651697529407672716,1693783467722938232,16075803116524359191,14042095800773671618,14712687529940842267,8174467706124736407,101162778710842289,8146573151533360903,8176022851437396321,16093573883412670231,15195069353691053762,16650213625664335888,7766581282649639872,3708846309183062272,5484404441001025656,9302210413961181064,9129605102763695906,4818696671204685415,16081560385220587836,29134339816522706,13602047315467067649,10115330510214465304,16090381549404818929,1498504357412654176,16249411323753599308,5561374713113718661,1760113588755092191,15194894229702604476,3313911412002991607,8144203989844615581,13578658958642627004,13631827430712861201,8661378733915894038,1239466779533709432,3536224524291895520,16365642852126375443,8590461770093625712,8519916452234868499,13718210262119970323,1006760918859702040,1995529017366114790,3314036756427760013,3106955783489393133,17879861956130327371,17902339443316952621,8422539941956759085,5932697020436820703,17497661019892165045,14645622420004601931,1059456593957274052,16109022647687405921,17829238498716743138,17481603818301094941,15194901962470588717,17473454139397451255,12745773957532257837,13308360370536313528,16072819394619617298,18150315307991693794,17162648348929281581,18425034839360200525,18095396093431972184,10066663075204348735,10028178864522967871,1963440911695786635,1301874208755659259,16140388628910116895,17500877235202666738,16079208447084909090,15195034167456690898,16306730318509853998,17874805024590139921,1015105745361915693,2759898839324824435,76609072000606818,1153254943841669346,17594984172953997707,13309595010717507874,12687406186471144370,5971524754102597564,3313435534068488992,8133442742311182861,17923122209998445744,14634641708762138381,5971507169590127793,1269221195226484256,9531877537074044859,16172195331302668395,8900767113422571138,17501136043632438776,9995896800546785392,606724276746653569,9732025850694121550,7494135224852672641,9346850688631276768,5512414800265670790,9259546814586467528,16076364951101932878,16722419234734443762,3312424991047989936,16107131732264614111,17234707019458971474,482097119897842399,17404164266188779656,18063941476997333053,3313180321833041568,13306756989114424495,3476200585845406394,17907723750699037983,11268074389400159533,1129119542975651740,11101192353367068570,14308004145078857900,12324863077818342410,16113947594878267791,5907882545717836547,13452440149411511798,12892134114955688650,14560028314923233770,18068981244702290426,14540375819931132445,17662869986984458938,15194895751065034539,13043514809531453941,14204105473568666346,1005271244934609353,3967100296359807799,1208847917595717855,3310453623875547419,10070473194916748255,13584956603785994172,1206045716404632520,4463370557361035056,3548267719618964257,13569695303854199775,16075796167259788032,1984740593912820592,13946301204229373323,6620565829158934715,12761813422896255371,1592868800459960593,8194050061473243568,7425241626483063745,16072990927399706881,1968555808112973331,4465340880407823327,18143817710488457617,14633284865945050157,484221087346858955,4465507600563245192,10037543664273311937,3476207284413536280,9762609380320066689,4465056764975570876,17383321386421051345,16141532116263070515,7715637108801776436,11560614927857280688,17573172290522201594,16071658436012548669,3462758207263372323,17331101371262186720,12011631848871970573,3494934179130433387,9980223547781447728,2194227061788509151,2177608529301498624,9980152559067799147,370384791760405471,105570916191577055,1947948036089736062,17366969895895627256,13452560171444391997,17757939466715151866,7306276941960275725,6536175491608665873,7007033401939028661,18064731813047614652,8920447043738805549,12358508435634591505,7712105067162284139,18173528993665093088,13067956347683679731,3387797272128255322,9233010296928867295,2584936597813345779,12370048000355937787,563759010066600671,18168610581591088910,9384932836805538365,7714118375930793473,16623543679465205984,13826168701363907351,12525141636415434224,4463647841083848107,1553690460568149809,4467556395019132674,3737727372484665330,5971567694550547954,17573073039966154238,1455752515746345533,13165906136361077424,13090572180947789498,12689660171030057194,16623550045373533706,18303028468249965232,16114229060223049993,1171566954635656723,17569351340456760031,2162893162769653037,7019924423286632811,16072805092866220849,7712044994712508195,4463675601534234654,1274868276181988865,1180751339297113958,13310020225128140289,1270322079586125496,72098498753966336,6221917579058553120,2169065347048607350,7018038775930286523,7724635493856444641,13164442186238310763,11760485452676587542,248563527347024783,3737912319376253262,16121585918252287509,3940896427303048755,215611393029891763,1288090177927852943,10483818714476590047,1288980974865395937,12538326017870389014,2166766570258358379,230021214606733280,16623032977978417470,7740306664280976274,6326073358543683073,3349633715428200060,12478895549466014175,14068677011184897537,1576367498205148127,13537840216289634241,16147294386893032966,17384984710320353327,2004910139205877533,86762403556954592,1361977657727675294,10478496506308553486,8194102838015549457,16252415669292626145,4463314887230865762,4463439833435337028,7714110567398527459,2157276861010719070,1359933421962649437,4467997706939457299,4170362133761244657,280241339663524831,3521932557928357936,6789704304524421918,1950093969321891697,1542010844917674975,8012993885974630827,13164327792005078801,13913927673895631032,8965855356421931287,2168414050366808799,4270502454119459635,16378252898420595742,3706712567324098032,10224365193020773343,912606875592417149,9015697134069006823,4023604217719000490,377723920009017182,8238174050513408991,17705254682887936798,5430016630802040125,6587476581152044891,13212185109464822556,15122906590650069445,12966212917999651639,7295258916893800246,9601099046210458591,3700625432314345143,17544676011154661444,7711358845262931261,8088641059584755380,8580670885452963952,17704181396936007169,5622868238957524029,3908090794132091107,16087986233970921015,12268337029128145008,3675007682369581279,3747067351618376671,16077411074979018590,449790419828342355,12913094525557567495,288302833784814405,16588925200511307360,7196504140112084465,7161813551825698289,2178690945268987392,3833986260861464729,216469886714799071,9055187569404312846,3474349198594283377,4111234084069905120,2184298458906748307,17525722895762863921,1005942351872366349,3730456011704578967,16402922769402290060,17974111382277419889,3749810493270497037,4179348088354300672,11917614742959437582,10114406424419295116,1007018212490571999,12666779530898004887,7808526905692356554,7367309163896790380,17869345422518204614,12161626409404252701,4465995291218161717,10826080076200655734,3720882573835766443,16085963826266300215,4466374331708748067,18205461427764840358,7196500538309965511,13310163841651251389,10906444450844367025,1274926826146335607,8205953251766624539,3922694731598074739,16652048893224358768,17326437758431786833,1023007467435530045,72470148160741745,7196595740795435975,306362477089338152,8627489766609351479,7445209635014041372,18137981792980129550,8337212632070530621,8795935854177738526,12705744352660897265,17305973733464554998,18173115307503183165,13455260828940197827,16093046289708679104,521839996382987619,12712256726274507487,4463919317346092518,4465164958908150615,7124426316725285767,12767144346744860152,92110486049002419,6043667059193940494,7722299432934176433,16151665218726785248,6902568470584553654,8349562801563005919,3620313703107129521,13164406999670501600,8349393325202268182,4466572335133880506,16112637215903910871,16074156526430854866,11736657714300714611,13818933441482914981,12320909657949339878,12877674780919054844,16625130243478601206,16068953280121844401,11705945851278787427,1009971657157550815,102293141174935659,18243514443489059294,7017506992958988033,2162127041405041777,1153380254594687767,7740411867439740784,7810331517856538736,482015319438909207,16146214390472040215,11003896658685565104,13789770276964584193,2455033809044970291,2899751572741391327,4290588539130606027,3220578515457455586,7124481505751064926,5630538672087436844,369871374249288269,17357655944779350242,2314856963661545245,2170770352087557414,12037546946866311861,3145498200902786859,12817991167798571231,6516954449342160658,5931905595071051211,4463787721117226261,9502445946299211608,9384922055825027624,2991479932417466129,3326755712768300558,3101436289267673941,12701626521625692080,17931237497355765687,13276037837474872605,13598106756178738043,364234990670447980,16335365434017282853,4465245929648883633,3121085233410334952,8863131357297173168,14780243161070800390,6254316120830041941,17658420972234781968,14199652035855067984,64474999655583988,13454724392685121659,16120368764777617914,4464188772278849411,17479559971776473881,16140052487371623981,16106723704821380243,12324364898200190851,16347968988205211563,17839848444646831813,13671444927951636797,1057057347807493626,3527359811160175375,5416476810221253391,17932242111379229483,1040156648878738881,5277651551676510331,4148905324842423263,16275834172704723935,9308366549320528048,8349553029062844412,8631592748905984725,13045683331774495547,6987815724873986128,18027171511918756831,5965367298522222432,17514372717339718912,16398557297790542640,3527359811158963634,63898726697071075,4097184454705014627,2584976240400097523,16660275401526881850,3895514788789182705,8444302305749569078,556106778996845342,3895500694177678303,10655329235880378477,16138998903270744077,5918191564289339555,16056685984881759488,15130073780880656334,15131284863023828952,16111977278329077240,2158530300567483043,3312335695076359214,16119014164875148433,16094244344189867891,4465255017401927331,5519177270910942312,605848535946344539,14232919069537567736,17844351786342956535,17918202209852426813,15386103528529083949,16057845625894209542,14394849956970908814,10292078461846867668,10169001650187435038,8971425306269158687,6668549977633592031,16097903530261556728,8970176765262022771,11808277064453094637,13737068805287178940,8933520912568484084,16068873423420437471,18066947004304521875,12961125960555178813,589397279149604339,12370116307489043423,68591998801604623,10208549852796665871,1004531402381495724,4463921817370812248,4464091834536031145,3310356625366310730,4268145576465588167,14626715489658321575,10043579261261752783,17734931839647790623,2261357536289665633,2868787611587169046,13228162734878295984,17448319205229870579,17920913075267092781,2171187185739554619,2742166073383760863,5549165082675662110,2171054232295199312,1513310302897877983,12950300973245800395,13369795475675161528,10020943869834212785,1216682131871964337,2157820254707870896,4464107979380482654,17526670741891914699,2327524151143809597,9502382066640429093,2314891086689938977,17328579242790007477,16071145842234297901,16333216579440226227,3426011130704667377,14635767565468707002,4290028284378329633,16078534694588031967,12961115716910447890,3102454087636213546,10965685976199861937,5557738968609791521,481920349354927442,5728023130843262571,17449163631255347065,4463630337492115757,135674112138670779,4805587380237107726,7728936397410841643,1208054377406968955,4890982726286447284,17501000194517369856,16085800081938127933,4934616662715352259,12776151374657668063,2284529741087121343,12989140786698060802,4464271952947391303,2381850890283023228,288318681237667764,4702519058823916302,16122328449157038379,16117325309394485857,16149837559130618819,1120321006351416081,17489118990719340789,17712874003390860368,1107130100174773584,17781852965709084117,14114009399661784144,11022776606919789645,16108281019689377676,16108491362696481219,16108309469519593793,17425517592448991171,17569631958622743869,15829640274098736445,12616543895483661810,12483408430524874236,17353460063653319647,12118621116824493373,12750499777825440479,13435327770154446333,17095098847002967549,14325300511987717087,17343561052306947574,1092979480922373680,11460265966792929475,15763688505835647697,11187473496294034178,3255354806204815567,15267076559015797215,3332096186733379065,1084046163251028959,16072110169354288624,16071989220524031779,12962450362278476659,6987817386663362041,16112499776950541070,52592818880821219,16420013386597707821,13749717058580561625,5468459885301534674,5832394476407877885,2721035359863628767,18366769850962731999,6691836609226079805,7856201329841140703,18232540438222290416,15259286240885725887,15406772334895054335,18434748261952498943,16081859423942736957,4464461270795285475,6638074938318085215,16099644241049891807,17794812142512110707,6674121312239058749,13471356498460020348,4463291479003034288,7722267017101446095,16091066661489995787,12682141909389459443,16077074358925671920,1174869620902916819,10583189951437997279,5786550280100116914,14700558081469056223,792897484518981882,1124775079735987979,18069460999729840368,4826395092324207677,2159979349878283180,805368017220250726,17650696827310498783,17995683580526419773,13384907153820299053,14535373155046652336,12794812276587213039,13123361091961446911,12853828272589070840,7057906652808962552,2240735179589782284,18095377519764015894,18086822386282344369,7052375044685541396,16420086024720604951,8092396732252372469,11551154972442813650,17407221526775399647,16131979618069499981,3347264213033549572,15336412601310827085,1503940681196981748,17489928302475531473,12687406169701944482,16347821791002295119,5858607060759956986,2816121276025967327,12762678870136540430,13416095346913420031,12872124163523584760,11743331341763815608,2383243266380996529,15266948070442605297,10321677379578969598,3311503074530030559,16073702478441500136,2653184564806168435,78444524662235438,16265082041821360478,12745224191920379088,12889338496311561734,11402534693061590534,10583198060336837599,2382771375906492949,16361021870207664641,18303041283674006418,18173115449779143437,16150876809492374307,13366930446852650773,16625156134004101350,13454519271366028049,17876158156647376938,9646747025785000269,18199854350052404139,12771647101574109485,2191861065696942778,12673148667684591074,3522111976775826976,16194418556854545905,1255112394600751199,1631111266725467616,2368928605045661185,2191861065545949310,1018837019962245602,7752962180485489376,12762756623599634702,13322174917343450806,14682326412128102435,14346084147072711819,16148724919696473211,1024815828122144311,1024342669584708146,2191878838918282754,16156485749269600113,16623032977978390291,16315176641310387090,13929054135574734514,18236446099021291999,16081838468986298701,2729284886658424866,12852828094548664414,16136764633835906742,5558045430632017956,8637944581773460045,1226773963523975985,1707213839501304347,1274766590957263031,1780858209166352667,13450203365603730190,12543370362162994712,17520373908584470755,225429717394866765,8926454432269542147,7743748579125590977,12837247954832158827,12793525974373101937,1878477000861494808,10033484193573473070,495711018609545617,1301007854607597793,1157426281426771730,1258888178996158753,13164270234759570143,1420729208472516792,12793334755930087858,1302070332900453912,1216564689459940897,2200868342113378594,495780930235445473,16074277350909477089,1020244395303180068,2318826180458914273,1579249184]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 225 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w0,w98,w1,w2,w6,w3,w4],[w0,w1,w2,w92,w6,w3,w4],[w171,w0,w1,w2,w6,w3,w4],[w46,w0,w1,w2,w6,w3,w4],[w0,w119,w1,w2,w6,w3,w4],[w50,w0,w1,w2,w6,w3,w4],[w0,w1,w2,w6,w3,w32,w4],[w340,w0,w1,w2,w6,w3,w4],[w0,w27,w1,w2,w6,w3,w4],[w0,w1,w2,w6,w3,w4,w240],[w21,w0,w1,w2,w6,w3,w4],[w224,w0,w1,w2,w6,w3,w4],[w0,w1,w11,w2,w6,w3,w4],[w33,w0,w1,w2,w6,w3,w4],[w0,w1,w2,w6,w3,w8,w4],[w18,w0,w1,w2,w6,w3,w4],[w0,w1,w13,w2,w6,w3,w4],[w0,w1,w2,w6,w3,w4,w191],[w101,w0,w1,w2,w6,w3,w4],[w30,w0,w1,w2,w6,w3,w4],[w25,w0,w1,w2,w6,w3,w4],[w0,w1,w2,w5,w6,w3,w4],[w0,w1,w2,w5,w3,w4],[w108,w0,w1,w2,w6,w3,w4],[w39,w0,w1,w2,w3,w4],[w0,w1,w2,w6,w3,w4,w192],[w34,w0,w1,w2,w6,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 225) (nx := stop_x_8) (decHints stop_P 2176 [16110221253317689567,16109906934975492864,15053629217316070144,16827416467326963354,10736826765307482353,12830186795639083022,4589746302825173145,208605990887604977,10623878531536257509,18234853861794747247,17565005253581172534,3961257791246129547,16413823213407500553,10416988430622102930,950037652849180430,1084870661290015792,16414863139396445121,17436371323922955264,10649580867512628485,1052557046342128910,792228976684601615,2163543535299501631,16085900323220423397,1049589168084340000,1025963043389258812,16411132693283136454,11322295312449135856,16110956006503948511,11322295275304164640,4365054444834112457,17959296019389299817,17430790885839158276,8045950550228795544,1368696265378844764,1050404768336220495,10380392583457050719,3414261843240064318,136518546779191551,4331998382708332830,1032385406023483621,11048803293055739196,10778685906519169340,6168059404983768726,7198322056249054617,1581579014509522718,1006998485708333541,10850782670658845154,16288943474362010006,10778683775695304969,6887063524011186537,15633792417575531458,18212326257250779366,7346432456454504517,10384735313996823637,17565727812847465733,10862281820214279403,10649206683757090318,690760477395816462,208605951247143145,17359683259388002789,1869250074262890960,16801224769757860073,2184783531618376032,17311364041861446134,10419425841229522265,678189060968528219,14525168508691323145,14107873320941897395,13876650145926959251,17678492408223435155,16413262447525357068,4324868516165852402,6141850328484790991,10821653353770036540,15356880687803703278,16837253566442053274,16790809880347580768,17734700818463955282,2157292742888161270,14105340661255562498,14105289683850480019,1025695793316372051,10788755058947010192,10649052729922116501,4366587919148341564,2192302309163178300,5971861410511413728,2275083206446817067,7962915361188188392,4342065947427831701,2722693042404664309,8501336931701189109,2879717009901183661,874225234199306082,1034373556636420047,17595454861601103789,5734759295085048537,16117643780847131349,16080770057057950001,3472520516914985777,14713787291100262623,12499172115948583987,140564074541086563,13067178109055467695,3099336315200802290,16080900005496414003,17487531088139169840,3887421886370743053,6295941886998541605,17538415171073322254,18074543285121774524,4896107629079352679,3524083648026837215,1222306126420214003,1123664672551139343,9293194957277090040,17431199624008974815,15632247361562359315,7840634980512370534,17316868182291944252,3619151979914655289,16596874100145613519,7444225536832812530,16101808989375881487,9194086701401978961,1223943217684274986,1108183548836442383,285167121184660977,17840729408155092143,7189594804204277250,2485765021555398460,17671862104625214757,16070926074151821072,3413780770621687649,2319075594893012832,16154237105738220274,17502719577672827633,8227407204220139081,6993920067871598159,13122917182067007967,6872791071878159863,8282953273177415165,7728730908554301686,4753846558186488304,10393299657812803790,12324539142062198367,9173282411435316976,17614105198310668283,8205390424483583773,18266437113427773431,14686145664731344871,7052520597058729467,16716657090104331210,16107962704515279804,53189003753557617,3705070540327780831,16182243211571834475,17296371279704010896,12611050320952513309,9358305164746767879,4043652095540519025,3316388799584460880,10439461623147299295,15356716310580093072,2163559469901939978,76387335989068255,215620718574988078,4248511946041051487,17363613933780034015,4026319198348082267,4360011410178000633,16109605636160271471,4338724821842918785,13843837521059476464,7149778811093996383,16716657473753385207,5111703529558311967,8028588786121126763,481892544977237684,6192656131329539843,5708101160891703408,16206200507031740279,16101936433932072944,8664921287046330001,3040175000387686144,2485750959116675417,16078102519651532558,11749317835466222225,3144372300991749974,17489204008670867679,6221259101208027917,2693046089196918318,16124889917703385698,6225542449693847937,7089319316677404190,17776586267796908802,3599255259309894449,12490371496997419371,12856424477549582005,751823096268398342,16109442701593217679,1582171588462366097,18135719723346746352,3034855842302160695,12491069878238835599,3269498921876642517,17735422074663471279,16098712758809217565,17486726189309897361,12489904556401342749,12907089965152731821,12907152919403634438,7724226085103809014,225016167541420831,16071273249629998879,6480764564867582369,2160216950429572864,9173227838350942138,17297888422675226106,18022841254996179229,50066263263587661,16182243322606152457,12136344387788272,1009846313032032173,13065759116308983302,1144032150705367846,2160410465192467152,16164228656755770102,6545149550740221266,15767755795462970064,17324172448470413818,1006199584368349965,12684021576707732179,148494608640126726,8205320132216353310,21143539924856847,7739068872651759723,16171028842892101227,8643017222397157534,6565670877291024630,17645211257183007456,779213857862220573,6627446103263362566,7189592832031469791,13791743867137003580,17707972252851183093,5931989605475803082,6921576196448581055,16099210941973803231,16078532242602114608,7710280650859703856,17429036524973875296,2157522619717563165,2284720996028373,50066575337873807,1704270482235168]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 27 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w6,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 27) (nx := stop_x_9) (decHints stop_P 43 [1440377304850040318,2589868354598263855,18045876399672196399,17370303476321366001,10305641462871572451,17370270490807999480,18397114072955522987,2538609921808]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 1152675148432388272
def wit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [5, 3]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [13, 9]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [15, 11]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 14]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 4) (p1 := 6) (p2 := 7) (p3 := 47) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127633__k13

theorem PEqualNP.Outside.V_meta_127633__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152675148432388272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152675148432388272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127633__k13.upper, PEqualNP.Outside.V_meta_127633__k13.lower⟩
