import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127620__k13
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
def w0 : Nat := 17361641481138401520
def w1 : Nat := 14757395258967641292
def w2 : Nat := 18446462603027742720
def w3 : Nat := 12297829382473034410
def w4 : Nat := 18446744069414584320
def w5 : Nat := 18374966859414961920
def w6 : Nat := 18422818335611355050
def w7 : Nat := 18085043209519168250
def w8 : Nat := 14738254668489084040
def w9 : Nat := 14757170082422194176
def w10 : Nat := 4042322160
def w11 : Nat := 18442521884633399280
def w12 : Nat := 18446744073456906480
def w13 : Nat := 18446744073451663520
def w14 : Nat := 17339123139398922400
def w15 : Nat := 57421771435671756
def w16 : Nat := 1083695196212432650
def w17 : Nat := 18446727516610621680
def w18 : Nat := 18446742978492890880
def w19 : Nat := 6124988953138320640
def w20 : Nat := 723401728380766730
def w21 : Nat := 225176545447116
def w22 : Nat := 17216961135462248174
def w23 : Nat := 868082074056920076
def w24 : Nat := 18446462602775101440
def w25 : Nat := 17197820544983690922
def w26 : Nat := 18062524867779689130
def w27 : Nat := 4289396650
def w28 : Nat := 3684788551609941930
def w29 : Nat := 18432388630850633676
def w30 : Nat := 12297829383820475130
def w31 : Nat := 14738029784001413120
def w32 : Nat := 18422537230001766400
def w33 : Nat := 18229723555195321596
def w34 : Nat := 3635023315295416946
def w35 : Nat := 18228597638108347640
def w36 : Nat := 1080880403494997760
def w37 : Nat := 18446744073692839680
def w38 : Nat := 3684563667122271010
def w39 : Nat := 14699973487531969536
def w40 : Nat := 5787213827046133840
def w41 : Nat := 14468034567615334600
def w42 : Nat := 67555025218437360
def w43 : Nat := 275951648832250
def w44 : Nat := 18446744073703980970
def w45 : Nat := 70369817935872250
def w46 : Nat := 18373277983784500986
def w47 : Nat := 6147507294877799760
def w48 : Nat := 18445336677350834170
def w49 : Nat := 3435973836
def w50 : Nat := 17555862178641408930
def w51 : Nat := 4210752250
def w52 : Nat := 187647121205930
def w53 : Nat := 4919131752989213764
def w54 : Nat := 14757382013288497344
def w55 : Nat := 13889313184910721216
def w56 : Nat := 18028747355170470450
def w57 : Nat := 18446744009285042160
def w58 : Nat := 4294639610
def w59 : Nat := 71777149870080240
def w60 : Nat := 12587190073825341102
def w61 : Nat := 18446744072277895850
def w62 : Nat := 281105609588650
def w63 : Nat := 17294086455919964160
def w64 : Nat := 17721934948970067440
def w65 : Nat := 18446744073441177600
def w66 : Nat := 281406257299440
def w67 : Nat := 22518341739479120
def w68 : Nat := 360293467831665920
def w69 : Nat := 3689345503322124336
def w70 : Nat := 18374966859430690800
def w71 : Nat := 12320347724212513530
def w72 : Nat := 18014673391583296000
def w73 : Nat := 18446650250148948650
def w74 : Nat := 18374950366740541440
def w75 : Nat := 3617008641903833650
def w76 : Nat := 14757395255733783564
def w77 : Nat := 18226345803934399728
def w78 : Nat := 18432372086636605632
def w79 : Nat := 4244176120
def w80 : Nat := 4293984240
def w81 : Nat := 281449206972410
def w82 : Nat := 18432388579311026112
def w83 : Nat := 224884487670920
def w84 : Nat := 225176747560140
def w85 : Nat := 280375465148160
def w86 : Nat := 289360691352306692
def w87 : Nat := 1012762419733073422
def w88 : Nat := 6148914691152302160
def w89 : Nat := 11574427654092267680
def w90 : Nat := 17361641481133158560
def w91 : Nat := 18446737480934750720
def w92 : Nat := 19365474966228172
def w93 : Nat := 71777214293606640
def w94 : Nat := 1107620934052741120
def w95 : Nat := 3674993371882992384
def w96 : Nat := 6124988953143563600
def w97 : Nat := 12658122850304700330
def w98 : Nat := 18422818331574275850
def w99 : Nat := 18422818335359037600
def w100 : Nat := 18446744069430313200
def w101 : Nat := 18446744073502127010
def w102 : Nat := 4278255360
def w103 : Nat := 16492674420480
def w104 : Nat := 2814792717434890
def w105 : Nat := 47851476196393130
def w106 : Nat := 2459565876494606882
def w107 : Nat := 3472328296227680304
def w108 : Nat := 18431262713763659720
def w109 : Nat := 890881894860718080
def w110 : Nat := 3673304496252531450
def w111 : Nat := 6148914691230946560
def w112 : Nat := 9838263505978427528
def w113 : Nat := 14757395258765525184
def w114 : Nat := 17216886076613765802
def w115 : Nat := 17361641477101322320
def w116 : Nat := 17361652519204354810
def w117 : Nat := 18082228416801733360
def w118 : Nat := 18085043209513925290
def w119 : Nat := 18389040823002136370
def w120 : Nat := 18389305796714557488
def w121 : Nat := 18389322289388977968
def w122 : Nat := 18446462602769858560
def w123 : Nat := 18446738554676574970
def w124 : Nat := 4037079200
def w125 : Nat := 382811809571145040
def w126 : Nat := 886096747448503372
def w127 : Nat := 11596945995831746800
def w128 : Nat := 12295014589755599520
def w129 : Nat := 14757395255531667456
def w130 : Nat := 18070969245931993800
def w131 : Nat := 18377781652132396810
def w132 : Nat := 18397485201154441040
def w133 : Nat := 18420003542893920160
def w134 : Nat := 18446737695683115570
def w135 : Nat := 18446744069616700428
def w136 : Nat := 18446744069666901770
def w137 : Nat := 18446744070762025040
def w138 : Nat := 18446744072648442048
def w139 : Nat := 18446744073625336570
def w140 : Nat := 15728880
def w141 : Nat := 1347440720
def w142 : Nat := 417990340512645120
def w143 : Nat := 745920070120245850
def w144 : Nat := 6148909172203540560
def w145 : Nat := 12249977906276641280
def w146 : Nat := 12297641735351828480
def w147 : Nat := 12297829382478277370
def w148 : Nat := 14756269341880667336
def w149 : Nat := 14757395257822316680
def w150 : Nat := 14761955521897431120
def w151 : Nat := 16927600444109941482
def w152 : Nat := 17197820545257373434
def w153 : Nat := 18228597633864171520
def w154 : Nat := 18446518896906219552
def w155 : Nat := 18446556061516125440
def w156 : Nat := 18446744069419827280
def w157 : Nat := 18446744070840669440
def w158 : Nat := 18446744073708568560
def w159 : Nat := 4244438268
def w160 : Nat := 4277862138
def w161 : Nat := 4294901760
def w162 : Nat := 1073741824250
def w163 : Nat := 225176751754444
def w164 : Nat := 278159262022908
def w165 : Nat := 281105861902250
def w166 : Nat := 281234458607560
def w167 : Nat := 281251638476748
def w168 : Nat := 281470681804960
def w169 : Nat := 19140590478557252
def w170 : Nat := 1030777093124656718
def w171 : Nat := 1084258154755919628
def w172 : Nat := 1085086035472220160
def w173 : Nat := 1148435428713435120
def w174 : Nat := 1175457438800810064
def w175 : Nat := 3490342969619263600
def w176 : Nat := 3689348814691381296
def w177 : Nat := 4551519824092217130
def w178 : Nat := 6124988955838445040
def w179 : Nat := 6148820867675914240
def w180 : Nat := 10127624197330734220
def w181 : Nat := 12297829383904362490
def w182 : Nat := 13473286821273844474
def w183 : Nat := 14699973488353017072
def w184 : Nat := 14703351238792891404
def w185 : Nat := 14739380585576057996
def w186 : Nat := 14754017507706719424
def w187 : Nat := 14757170374479970372
def w188 : Nat := 14757395258900269256
def w189 : Nat := 14757395258963184776
def w190 : Nat := 17216961134384295598
def w191 : Nat := 17362767398225375476
def w192 : Nat := 17411181832965255584
def w193 : Nat := 17506321826814554866
def w194 : Nat := 17577817561837401072
def w195 : Nat := 18085043208176970490
def w196 : Nat := 18229445395933298688
def w197 : Nat := 18373053099296830066
def w198 : Nat := 18374967589559402410
def w199 : Nat := 18377776154574256650
def w200 : Nat := 18422812838053214890
def w201 : Nat := 18445055228143861760
def w202 : Nat := 18446743708637331370
def w203 : Nat := 18446744070270235392
def w204 : Nat := 252317450
def w205 : Nat := 24206843707453680
def w206 : Nat := 71777214289019050
def w207 : Nat := 360293471873988080
def w208 : Nat := 384213343299502080
def w209 : Nat := 721149894206818818
def w210 : Nat := 1085102592570167040
def w211 : Nat := 1085102592570822410
def w212 : Nat := 3526372316402430192
def w213 : Nat := 3674993375119995888
def w214 : Nat := 3684788551811792810
def w215 : Nat := 3689573991235776672
def w216 : Nat := 3689573991236825328
def w217 : Nat := 3708489404357017600
def w218 : Nat := 3708489405169676400
def w219 : Nat := 3746770586126266608
def w220 : Nat := 4340410370284600380
def w221 : Nat := 4919131751911261188
def w222 : Nat := 6075448601311466576
def w223 : Nat := 6845575888801652480
def w224 : Nat := 12153149036796881064
def w225 : Nat := 12259548201515919906
def w226 : Nat := 12297818344407081120
def w227 : Nat := 12297829383618359022
def w228 : Nat := 12297829383899119530
def w229 : Nat := 12297922840961417130
def w230 : Nat := 12316969972951591662
def w231 : Nat := 12321755120402473200
def w232 : Nat := 14738254669301742840
def w233 : Nat := 14757170082215886848
def w234 : Nat := 14757170082422197324
def w235 : Nat := 14757395258761330816
def w236 : Nat := 15875430926332779600
def w237 : Nat := 15963252459116748168
def w238 : Nat := 16204198715729174752
def w239 : Nat := 17216961131689414158
def w240 : Nat := 17343626807746818224
def w241 : Nat := 17361641477111808240
def w242 : Nat := 17361641481122672640
def w243 : Nat := 17361641481390063600
def w244 : Nat := 17361657973812822000
def w245 : Nat := 17578661999647323042
def w246 : Nat := 17723342345328457200
def w247 : Nat := 17940362863843014904
def w248 : Nat := 18062249259728240640
def w249 : Nat := 18085042135777344000
def w250 : Nat := 18085043209345495200
def w251 : Nat := 18085043209502784000
def w252 : Nat := 18229723554993205488
def w253 : Nat := 18229723555127949560
def w254 : Nat := 18373277979506638848
def w255 : Nat := 18374966859163299840
def w256 : Nat := 18374966859431346170
def w257 : Nat := 18374967933156786170
def w258 : Nat := 18378344610675883788
def w259 : Nat := 18384537154654240546
def w260 : Nat := 18388477864458649392
def w261 : Nat := 18422593450871369760
def w262 : Nat := 18423944604885647360
def w263 : Nat := 18427322304606961664
def w264 : Nat := 18427378598490943536
def w265 : Nat := 18429010879589711808
def w266 : Nat := 18432107379212156928
def w267 : Nat := 18444773718807347192
def w268 : Nat := 18446462602943528960
def w269 : Nat := 18446462603022172160
def w270 : Nat := 18446468100585882880
def w271 : Nat := 18446500132451983906
def w272 : Nat := 18446519188969238640
def w273 : Nat := 18446649520004508160
def w274 : Nat := 18446649666033396258
def w275 : Nat := 18446687779573189836
def w276 : Nat := 18446744069666246400
def w277 : Nat := 18446744072837188608
def w278 : Nat := 18446744072846101640
def w279 : Nat := 18446744073418763946
def w280 : Nat := 13369548
def w281 : Nat := 202116108
def w282 : Nat := 273682512
def w283 : Nat := 1145324612
def w284 : Nat := 2700124400
def w285 : Nat := 3233857728
def w286 : Nat := 4008636142
def w287 : Nat := 4092654576
def w288 : Nat := 4126209520
def w289 : Nat := 4243651824
def w290 : Nat := 4244435184
def w291 : Nat := 4291624908
def w292 : Nat := 4294635760
def w293 : Nat := 16535624093450
def w294 : Nat := 193144679346090
def w295 : Nat := 262413911912106
def w296 : Nat := 264913582878960
def w297 : Nat := 270411141019120
def w298 : Nat := 281200098869184
def w299 : Nat := 281251890921420
def w300 : Nat := 3377751260921868
def w301 : Nat := 9581324715297322
def w302 : Nat := 14355429974016048
def w303 : Nat := 22782911724974320
def w304 : Nat := 54044020174749888
def w305 : Nat := 57421719896064192
def w306 : Nat := 66992066674950382
def w307 : Nat := 67555068168110330
def w308 : Nat := 71793642544500720
def w309 : Nat := 360293469179106640
def w310 : Nat := 361695345157406720
def w311 : Nat := 430663285767538170
def w312 : Nat := 723401728464654090
def w313 : Nat := 723407225938906890
def w314 : Nat := 768438411859724970
def w315 : Nat := 1035562240503185408
def w316 : Nat := 1080880403495784204
def w317 : Nat := 1080880446444670730
def w318 : Nat := 1081057055499923370
def w319 : Nat := 1081443362038484738
def w320 : Nat := 1084258103216312064
def w321 : Nat := 1085099281151364108
def w322 : Nat := 1085102528146640640
def w323 : Nat := 1085102571096313610
def w324 : Nat := 1085102592318504960
def w325 : Nat := 1085102592486935050
def w326 : Nat := 1085102592520621068
def w327 : Nat := 1106213537951911770
def w328 : Nat := 1151250221430870010
def w329 : Nat := 1229501460120622416
def w330 : Nat := 1248923528708755536
def w331 : Nat := 3472328299461538032
def w332 : Nat := 3472540227093983472
def w333 : Nat := 3562401663185596784
def w334 : Nat := 3617008642042772090
def w335 : Nat := 3688504378071742320
def w336 : Nat := 3689292520605548544
def w337 : Nat := 3689348801857008432
def w338 : Nat := 3689361995996544816
def w339 : Nat := 3708714289657344240
def w340 : Nat := 4629771061636907072
def w341 : Nat := 4899991162784339024
def w342 : Nat := 4957412933946328268
def w343 : Nat := 5497853135693827148
def w344 : Nat := 6126114870225294596
def w345 : Nat := 6143003626529903936
def w346 : Nat := 6148914326164296960
def w347 : Nat := 6148914689810104400
def w348 : Nat := 6148914691236189520
def w349 : Nat := 6150322087595234650
def w350 : Nat := 6192543978356758000
def w351 : Nat := 6293587310266503248
def w352 : Nat := 8102099357864587376
def w353 : Nat := 9857404096456984780
def w354 : Nat := 11719107999768421026
def w355 : Nat := 12317532931495078640
def w356 : Nat := 12320435685142756090
def w357 : Nat := 12321744061030441200
def w358 : Nat := 12321755120570903290
def w359 : Nat := 12610271374108307200
def w360 : Nat := 12680641192044179450
def w361 : Nat := 12731870419501494448
def w362 : Nat := 13474975696904305408
def w363 : Nat := 13892690936171643084
def w364 : Nat := 13902824189954408688
def w365 : Nat := 14178673876263027908
def w366 : Nat := 14612714913291487946
def w367 : Nat := 14699973487805652048
def w368 : Nat := 14699973488387227386
def w369 : Nat := 14757170958595522764
def w370 : Nat := 14757395207428033728
def w371 : Nat := 14757395258954271744
def w372 : Nat := 14757395259776105724
def w373 : Nat := 14757398505962917824
def w374 : Nat := 14757451334060670924
def w375 : Nat := 14770906264011328764
def w376 : Nat := 14771525306237779968
def w377 : Nat := 14771750701624246512
def w378 : Nat := 14973571339666640844
def w379 : Nat := 14974187289516638208
def w380 : Nat := 15914838024376868060
def w381 : Nat := 15982384201962673600
def w382 : Nat := 15982393049595305420
def w383 : Nat := 17197558131071778816
def w384 : Nat := 17198946462070664878
def w385 : Nat := 17207390840222969548
def w386 : Nat := 17216698429492559872
def w387 : Nat := 17216961135390681770
def w388 : Nat := 17316604797659443280
def w389 : Nat := 17348129651460993024
def w390 : Nat := 17348130476094714048
def w391 : Nat := 17361641477096079360
def w392 : Nat := 17361641477904543792
def w393 : Nat := 17361641479790960800
def w394 : Nat := 17361641480329937088
def w395 : Nat := 17361641480864719008
def w396 : Nat := 17361641481340517628
def w397 : Nat := 17361641481390718970
def w398 : Nat := 17361658016762494970
def w399 : Nat := 17364456273855836410
def w400 : Nat := 17365863670214226170
def w401 : Nat := 17433981653971169696
def w402 : Nat := 17506321823316451954
def w403 : Nat := 17506321826809311906
def w404 : Nat := 17578658688232845552
def w405 : Nat := 17654379923751630080
def w406 : Nat := 17699416607230588320
def w407 : Nat := 17723342323853948400
def w408 : Nat := 18059710075062254240
def w409 : Nat := 18067028536127584954
def w410 : Nat := 18084480250975681272
def w411 : Nat := 18084767257870336000
def w412 : Nat := 18085043205313658960
def w413 : Nat := 18085043205324800250
def w414 : Nat := 18085043205482089050
def w415 : Nat := 18085043208171727530
def w416 : Nat := 18085043209603055610
def w417 : Nat := 18134583561346022314
def w418 : Nat := 18229710309516177648
def w419 : Nat := 18229723555194535152
def w420 : Nat := 18374178999203934834
def w421 : Nat := 18374966855388368640
def w422 : Nat := 18374966859428331468
def w423 : Nat := 18413248040372076424
def w424 : Nat := 18422593451123684130
def w425 : Nat := 18422801799987261600
def w426 : Nat := 18430981479305052160
def w427 : Nat := 18432387754677305088
def w428 : Nat := 18432388626811457292
def w429 : Nat := 18432388630598185152
def w430 : Nat := 18441953411351902954
def w431 : Nat := 18442334280461866320
def w432 : Nat := 18442521927583072250
def w433 : Nat := 18445320141726740720
def w434 : Nat := 18446462598732840960
def w435 : Nat := 18446462602168762368
def w436 : Nat := 18446479095702163200
def w437 : Nat := 18446479138651836170
def w438 : Nat := 18446518677918462720
def w439 : Nat := 18446518896911462448
def w440 : Nat := 18446518897079890482
def w441 : Nat := 18446518897163121456
def w442 : Nat := 18446556405113509200
def w443 : Nat := 18446733014168761840
def w444 : Nat := 18446744069419040836
def w445 : Nat := 18446744069688266832
def w446 : Nat := 18446744070223048752
def w447 : Nat := 18446744072114708720
def w448 : Nat := 18446744072850558156
def w449 : Nat := 18446744073468440992
def w450 : Nat := 18446744073540793840

def s0_T : Nat := 434041037028460038
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8,16,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w7,w33],[w20,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w1,w0,w7],[w20,w1,w0],[w3,w0,w33],[w23,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 4 [4112]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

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
def s1_d_1 : List (List Nat) := [[w3,w361],[w151,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w3,w22,w0],[w53,w3,w0],[w3,w55,w0],[w107,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 2170205185142300190
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16]
def s2_QM : List Nat := [1,32,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3,4]]
def s2_d_1 : List (List Nat) := [[w22,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w3,w22,w0],[w1,w22,w0],[w22,w0],[w106,w1,w0],[w53,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [14]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 5 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 5) (nx := s2_x_2) (decHints s2_P 5 [274960]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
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
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w1,w238],[w380,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w1,w22,w0],[w106,w1,w0],[w89,w1,w0],[w40,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [12816]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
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
def s4_d_2 : List (List Nat) := [[w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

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
def s5_d_1 : List (List Nat) := [[w3,w365],[w354,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w89,w3,w1],[w20,w3,w1],[w3,w55,w1],[w23,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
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
def s6_d_2 : List (List Nat) := [[w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 13599952493558414524
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,16,32,128]
def s7_QM : List Nat := [1,2,64]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 7 5 3 8 4681 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1 : List (List Nat) := [[w352,w1],[w343,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w112,w1,w0],[w53,w1,w0],[w89,w1,w0],[w40,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 2 [16]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [12816]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 7318461065330714
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,16]
def s8_QM : List Nat := [1,4,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 8191 3 13 8192 67117057 549755813887 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_4 : List (List Nat) := [[w3,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [142]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 12385087956713516
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
def s9_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,5],[0,1,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,8,32]
def s9_QM : List Nat := [1,2,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 8191 3 13 8192 67117057 549755813887 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 : List (List Nat) := [[w3,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [142]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 169450521589580378
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false),(14757395258967641292,4,[0,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,0,2)]),(0,[(1,0,1)]),(1,[(2,0,2)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(0,[(3,1,2)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,64,512]
def s10_QM : List Nat := [1,4,32,128,256,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 10 10 2047 5 11 2048 17600780175361 36028797018963967 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,10,11,14,12,13,15,16,17,18,2,3,4,5,6],[7,8,9,19,20,21]]
def s10_d_2 : List (List Nat) := [[w127,w3,w39],[w39,w0,w26]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 2 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w3,w1,w0,w133],[w223,w3,w1,w0],[w3,w1,w0,w72],[w45,w3,w1,w0],[w20,w40,w1,w5],[w3,w1,w64,w5],[w127,w3,w1,w5],[w1,w0,w26,w5],[w314,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 2) (nx := s10_x_2) (decHints s10_P 2 [50]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 9 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w89,w3,w1,w0,w5],[w3,w1,w0,w7,w5],[w20,w3,w1,w0,w5],[w40,w3,w1,w0,w5],[w145,w3,w1,w0,w5],[w3,w1,w0,w5,w6],[w105,w3,w1,w0,w5],[w19,w3,w1,w0,w5],[w3,w1,w63,w0,w5],[w3,w1,w0,w5,w11],[w42,w3,w1,w0,w5],[w36,w3,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 9) (nx := s10_x_3) (decHints s10_P 42 [1170957963763921409,4289398454306741003,8893203058935923113,16]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 12 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w3,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 12) (nx := s10_x_4) (decHints s10_P 21 [72225219719332142,737049026910]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 200976200024851146
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s11_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s11_B s6_B s6_L (by decide +kernel)
def s11_Z : List SliceD := [(71777214294589695,3,[1,0,2],false),(12297829382473034410,3,[3,2,1],true)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,64,128,512]
def s11_QM : List Nat := [1,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3]]
def s11_d_3 : List (List Nat) := [[w20,w1,w0,w5],[w15,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 2 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w3,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 2) (nx := s11_x_3) (decHints s11_P 4 [12321]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 215613122155512574
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s12_B s4_B s4_L (by decide +kernel)
def s12_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,16,32,64,128,512]
def s12_QM : List Nat := [1,256,1024,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_3 : List (List Nat) := [[w3,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 264590515438879660
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (6148914691236517205,4,[3,1,2],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s13_B s6_B s6_L (by decide +kernel)
def s13_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false),(6148914691236517205,4,[3,1,2],false),(12297829382473034410,4,[1,2,3],false),(71777214294589695,3,[0,1,2],false)]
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
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(1,1,2)]),(2,[(1,0,1)]),(1,[(1,0,2)]),(1,[(1,1,2),(1,0,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,5,7,8,9],[0,1,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,32,128,256,512]
def s13_QM : List Nat := [1,2,16,64,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 8 8 1023 6 10 1024 1127000493261825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,5,4,8,9,2,3,10,6,7]]
def s13_d_3 : List (List Nat) := [[w3,w33,w5,w11],[w42,w3,w33,w5],[w3,w375,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 3 [554]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 3 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w3,w0,w33,w5],[w3,w1,w0,w5,w11],[w42,w3,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 3) (nx := s13_x_3) (decHints s13_P 21 [2419910756984299747,5276180]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 3 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w3,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 3) (nx := s13_x_4) (decHints s13_P 18 [288245864095473966,7886670]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 481329554681366190
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s14_B s6_B s6_L (by decide +kernel)
def s14_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,3,[3,2,0],true)]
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
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,5,7,9,10],[0,4,6,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,32,128,512,1024]
def s14_QM : List Nat := [1,16,64,256,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 4 4 511 7 9 512 18049651735527937 9223372036854775807 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s14_d_3 : List (List Nat) := [[w3,w1,w247,w5],[w3,w362,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 2 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w112,w3,w1,w0,w5],[w53,w3,w1,w0,w5],[w145,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 2) (nx := s14_x_3) (decHints s14_P 8 [856772868]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 3 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w3,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 3) (nx := s14_x_4) (decHints s14_P 16 [1432177761641845284,122910]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 2233256542012841726
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s15_B s5_B s5_L (by decide +kernel)
def s15_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096]
def s15_QM : List Nat := [1,256,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w3,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [94]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 3083886901221665484
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (12297829382473034410,4,[3,1,2],false) := mkSlice (w := 1) s16_B s5_B s5_L (by decide +kernel)
def s16_Z : List SliceD := [(12297829382473034410,4,[3,1,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,6,7,9,11,13],[0,1,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,64,128,512,2048,8192]
def s16_QM : List Nat := [1,2,16,32,256,1024,4096,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w3,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [110]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 3454313622836097008
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,12,13),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s17_B s7_B s7_L (by decide +kernel)
def s17_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[4,5,6,7,8,9,10,11,13],[0,1,2,3,12,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [16,32,64,128,256,512,1024,2048,8192]
def s17_QM : List Nat := [1,2,4,8,4096,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w3,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [190]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 9867537350239750384
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s18_B s6_B s6_L (by decide +kernel)
def s18_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [16,32,64,128,2048,32768]
def s18_QM : List Nat := [1,2,4,8,256,512,1024,4096,8192,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_3 : List (List Nat) := [[w3,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 9870352142957185274
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s19_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 : List (List Nat) := [[w3,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 12163282290579646668
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,8,64,128,2048,8192,32768]
def s20_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3 : List (List Nat) := [[w3,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 12298392341016521388
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s21_B s6_B s6_L (by decide +kernel)
def s21_Z : List SliceD := [(71777214294589695,3,[0,1,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,8,32,128,512,2048,8192,32768]
def s21_QM : List Nat := [1,2,16,64,256,1024,4096,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w3,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 12302896009364417212
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s22_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s22_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s22_B s6_B s6_L (by decide +kernel)
def s22_Z : List SliceD := [(71777214294589695,4,[0,1,2],false),(6148914691236517205,4,[1,2,3],false),(1085102592571150095,3,[0,1,3],false),(3689348814741910323,3,[0,2,3],false)]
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
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,4,5,7,9,11,13,15],[0,1,6,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,16,32,128,512,2048,8192,32768]
def s22_QM : List Nat := [1,2,64,256,1024,4096,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 4 4 127 9 7 128 72624976668147841 9223372036854775807 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[1,0,2,3,4]]
def s22_d_4 : List (List Nat) := [[w3,w1,w0,w33,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [2]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 1 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w3,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 1) (nx := s22_x_4) (decHints s22_P 9 [9763302943200]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 12320910682756000508
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s23_B s6_B s6_L (by decide +kernel)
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
def s23_d_3 : List (List Nat) := [[w3,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 12465028069888666876
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s24_B s4_B s4_L (by decide +kernel)
def s24_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192,32768]
def s24_QM : List Nat := [1,2,256,512,4096,16384]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_3 : List (List Nat) := [[w3,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 17220338886723170042
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def s25_QM : List Nat := [1,4,256,4096]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 15 12 4 16 18764998447377 281474976710655 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := []
def s25_d_3 : List (List Nat) := [[w3,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 569315095086538
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (281470681808895,6,[1,0,2,3],false) := mkSlice (w := 0) s26_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s26_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s26_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (3689348814741910323,5,[0,4,3,2],false) := mkSlice (w := 0) s26_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (6148914691236517205,5,[1,3,2,4],false) := mkSlice (w := 0) s26_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (12297829382473034410,4,[3,4,2,1],true) := mkSlice (w := 1) s26_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (56294136361779,4,[3,0,2],false) := mkSlice (w := 0) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (93823560602965,4,[1,3,2],false) := mkSlice (w := 0) s26_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_8 : SliceProp true s26_R s26_T (225176545447116,4,[0,2,3],false) := mkSlice (w := 2) s26_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_9 : SliceProp true s26_R s26_T (217020518514230019,4,[0,4,3],false) := mkSlice (w := 0) s26_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_10 : SliceProp true s26_R s26_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_11 : SliceProp true s26_R s26_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_12 : SliceProp true s26_R s26_T (1095216660735,3,[1,0,2],false) := mkSlice (w := 0) s26_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_13 : SliceProp true s26_R s26_T (47851476196393130,3,[4,2,1],true) := mkSlice (w := 1) s26_B s6_B s6_L (by decide +kernel)
def s26_Z : List SliceD := [(281470681808895,6,[1,0,2,3],false),(1085102592571150095,6,[0,1,3,4],false),(71777214294589695,5,[0,1,2,4],false),(3689348814741910323,5,[0,4,3,2],false),(6148914691236517205,5,[1,3,2,4],false),(12297829382473034410,4,[3,4,2,1],true),(56294136361779,4,[3,0,2],false),(93823560602965,4,[1,3,2],false),(225176545447116,4,[0,2,3],false),(217020518514230019,4,[0,4,3],false),(868082074056920076,4,[0,3,4],false),(4919131752989213764,4,[2,3,4],false),(1095216660735,3,[1,0,2],false),(47851476196393130,3,[4,2,1],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_13
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(0,[(1,1,2)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[(3,0,2)]),(1,[(1,0,3)]),(1,[(2,0,3)]),(0,[(1,2,3)]),(1,[(1,2,3)]),(1,[(0,0,2)]),(9,[(1,0,1)]),(1,[(0,0,3)]),(0,[(1,1,2),(0,0,4)]),(0,[(2,0,3),(1,1,2)]),(0,[(1,1,2),(1,2,3)]),(8,[(1,0,1)]),(1,[(2,2,3)]),(9,[(3,1,2)]),(2,[(2,0,2)]),(7,[(2,0,1)]),(0,[(2,1,2),(1,0,3)]),(8,[(2,0,1)]),(2,[(2,1,3)]),(7,[(1,0,1)]),(1,[(1,1,2),(1,2,3)]),(0,[(2,0,3),(1,2,3)]),(1,[(0,2,3)]),(1,[(3,2,3)]),(8,[(3,0,1)]),(9,[(3,0,1)]),(7,[(0,0,2)]),(7,[(3,0,2)]),(0,[(2,2,3)]),(1,[(2,0,2),(3,0,2)]),(0,[(2,0,3),(1,1,2),(1,2,3)]),(1,[(2,0,3),(2,0,1)]),(11,[(1,0,2)]),(11,[(1,1,2)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,6,7,8,10,17],[0,2,4,5,9,11,12,13,14,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,8,64,128,256,1024,131072]
def s26_QM : List Nat := [1,4,16,32,512,2048,4096,8192,16384,32768,65536,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 51 51 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[11,9,13,7,2,10,6,8,3,28,1,21,31,36,15,12],[34,20,4,14,0,5,32,30,17,43,51,29,56,54,58,60],[61,66,19,37,53,55,64,68,52,57,62,65,67,120,23,38],[40,59,63,72,76,77,101,102,106,108,110,113,118,126,132,139],[144,147,16,22,71,74,75,78,81,92,94,111,112,119,121,136],[141,142,143,146,148,150,27,44,69,70,79,83,85,86,87,89],[90,91,95,96,100,103,107,109,114,116,124,125,134,137,145,149],[151,152,47,82,88,93,98,99,105,115,117,123,127,129,131,133],[135,138,140,154,161,164,174,204,46,73,80,84,104,122,128,130],[153,157,160,162,163,165,166,168,170,172,177,178,181,186,187,188],[191,195,196,201,202,203,216,243,246,25,26,35,42,45,97,155],[156,158,159,167,171,173,175,180,183,184,185,189,190,192,193,198],[200,205,206,207,214,215,222,227,236,237,241,18,39,41,48,49],[50,169,176,179,182,194,197,199,208,211,212,217,218,219,220,221],[223,224,228,229,230,232,234,235,238,239,240,242,248,249,250,251],[253,254,255,256,257,260,261,262,263,264,266,267,269,270,24,33],[209,210,213,225,226,231,233,244,245,247,252]]
def s26_d_2 : List (List Nat) := [[w199,w82,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_2 : LevelN true s26_T 2 s26_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 1) rfl rfl (by decide +kernel)
def s26_x_2 := toC16 s26_d_2
theorem s26_n_2 : 1 = s26_d_2.length := rfl
def s26_d_3 : List (List Nat) := [[w52,w56,w11,w2],[w104,w56,w11,w2],[w3,w56,w11,w134],[w142,w3,w56,w11],[w166,w7,w5,w267],[w43,w119,w11,w2],[w209,w7,w5,w134],[w56,w7,w11,w134],[w142,w56,w7,w11],[w43,w56,w11,w2],[w366,w1,w5,w91],[w1,w7,w260,w91],[w81,w1,w7,w260],[w20,w5,w78,w18],[w20,w78,w17,w18],[w20,w82,w17,w18],[w20,w74,w82,w2],[w54,w5,w199,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 1) (nx := s26_x_2) (decHints s26_P 6 [1078568491001]) s26_cfg s26_l_2 s26_n_2 rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 18 = s26_d_3.length := rfl
def s26_d_4 : List (List Nat) := [[w43,w16,w1,w5,w2],[w45,w1,w0,w2,w155],[w52,w0,w56,w5,w2],[w52,w15,w7,w11,w2],[w166,w3,w0,w5,w108],[w3,w0,w130,w2,w18],[w3,w56,w11,w2],[w3,w0,w56,w5,w134],[w142,w3,w0,w56,w5],[w15,w128,w7,w11,w2],[w104,w15,w7,w11,w2],[w43,w15,w3,w11,w2],[w81,w20,w1,w0,w5],[w1,w7,w33,w5,w91],[w81,w1,w7,w33,w5],[w45,w68,w1,w33,w2],[w7,w5,w108,w267,w2],[w0,w7,w108,w2,w18],[w0,w7,w5,w426,w108],[w166,w0,w7,w5,w108],[w41,w7,w11,w2,w18],[w7,w119,w11,w2],[w319,w7,w5,w119,w2],[w43,w0,w5,w119,w2],[w43,w75,w5,w11,w2],[w75,w7,w11,w2,w18],[w7,w29,w11,w2,w18],[w130,w410,w7,w5,w2],[w0,w130,w7,w2,w18],[w209,w56,w7,w5,w2],[w56,w7,w11,w2],[w0,w56,w7,w5,w134],[w142,w0,w56,w7,w5],[w43,w0,w56,w5,w2],[w15,w7,w11,w2,w18],[w15,w117,w7,w11,w2],[w43,w15,w7,w11,w2],[w15,w7,w11,w2,w57],[w66,w15,w7,w11,w2],[w1,w7,w11,w2,w91],[w1,w7,w11,w91],[w162,w1,w7,w11,w2],[w45,w1,w117,w11,w2],[w43,w45,w1,w11,w2],[w1,w249,w7,w11,w2],[w66,w1,w7,w11,w18],[w107,w1,w7,w5,w91],[w1,w0,w7,w11,w91],[w81,w107,w1,w7,w5],[w45,w1,w0,w2,w270],[w20,w5,w29,w17,w18],[w20,w29,w17,w18],[w20,w5,w78,w2,w17],[w20,w5,w78,w2],[w20,w5,w120,w2,w17],[w15,w20,w5,w17,w18],[w20,w5,w82,w2,w17],[w20,w54,w5,w17,w18],[w20,w54,w74,w5,w2],[w103,w20,w54,w5,w2],[w20,w5,w121,w2,w17],[w20,w69,w5,w17,w18],[w20,w1,w74,w17,w18],[w59,w20,w1,w17,w18],[w1,w5,w199,w2,w17],[w103,w59,w20,w1,w2],[w16,w1,w116,w5,w2],[w62,w3,w0,w29,w18],[w15,w0,w5,w6,w274],[w15,w16,w3,w11,w2],[w16,w3,w54,w5,w2],[w3,w381,w0,w5,w2],[w15,w3,w116,w11,w2],[w3,w29,w11,w17,w18],[w3,w5,w78,w11,w2],[w66,w3,w0,w29,w18],[w3,w0,w5,w78,w18],[w3,w0,w78,w17,w18],[w0,w5,w78,w430,w2],[w301,w0,w5,w78,w2],[w3,w5,w120,w11,w2],[w15,w3,w11,w17,w18],[w81,w15,w3,w0,w11],[w104,w15,w47,w0,w2],[w3,w120,w11,w2,w17],[w66,w15,w3,w11,w17],[w3,w0,w5,w120,w18],[w349,w1,w0,w5,w2],[w3,w54,w11,w17,w18],[w3,w121,w11,w2,w17],[w69,w3,w11,w17,w18],[w3,w0,w82,w17,w18],[w3,w0,w74,w82,w2],[w59,w3,w0,w82,w2],[w54,w0,w5,w200,w2],[w338,w3,w0,w5,w2],[w3,w373,w0,w5,w2],[w298,w3,w0,w5,w82],[w3,w0,w74,w121,w2],[w59,w3,w0,w121,w2],[w69,w0,w5,w200,w2],[w308,w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 18) (nx := s26_x_3) (decHints s26_P 106 [14966266546360417275,14532005618602590921,2432437342533845274,2797792131364286466,5507084255257477852,3154736104433930572,10740259770415799083,13065195113640402779,12762458904853599938,12743992654025143733,1971549284804021]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 102 = s26_d_4.length := by decide +kernel
def s26_d_5_0 : List (List Nat) := [[w15,w3,w0,w5,w259,w2],[w15,w3,w0,w5,w271],[w1,w7,w5,w131,w2],[w20,w41,w7,w5,w2],[w15,w20,w7,w5,w2],[w1,w117,w7,w5,w2],[w1,w0,w7,w5,w273],[w16,w1,w7,w5,w2],[w43,w1,w0,w5,w6,w2],[w62,w1,w0,w7,w5,w2],[w1,w64,w7,w5,w2],[w1,w0,w7,w5,w2,w155],[w45,w19,w1,w0,w2],[w1,w0,w7,w5,w198,w2],[w52,w41,w0,w7,w5,w2],[w52,w15,w0,w7,w5,w2],[w52,w1,w7,w5,w11,w2],[w52,w1,w0,w5,w48,w2],[w52,w45,w1,w0,w5,w2],[w43,w3,w41,w0,w5,w2],[w3,w0,w5,w108,w2],[w43,w75,w3,w0,w5,w2],[w3,w0,w5,w119,w2],[w3,w0,w130,w5,w2],[w43,w3,w0,w5,w29,w2],[w3,w0,w7,w29,w2,w18],[w3,w0,w56,w5,w2],[w15,w3,w7,w11,w2],[w43,w15,w3,w0,w5,w2],[w128,w1,w7,w5,w11,w2],[w104,w1,w7,w5,w11,w2],[w43,w3,w1,w5,w11,w2],[w3,w1,w7,w11,w2,w18],[w81,w3,w1,w0,w5,w2],[w81,w3,w1,w0,w5],[w162,w3,w1,w0,w5,w2],[w45,w3,w1,w0,w2,w18],[w3,w1,w0,w5,w257,w2],[w1,w72,w7,w33,w5,w2],[w1,w7,w33,w5,w48,w2],[w45,w1,w7,w33,w5,w2],[w68,w1,w7,w33,w5,w2],[w0,w7,w5,w108,w2],[w41,w7,w5,w11,w2],[w43,w41,w0,w7,w5,w2],[w41,w0,w7,w5,w2,w18],[w0,w7,w5,w119,w2],[w75,w7,w5,w11,w2],[w75,w0,w5,w2,w123],[w43,w75,w0,w7,w5,w2],[w43,w75,w0,w5,w2],[w75,w0,w7,w5,w2,w18],[w7,w5,w29,w11,w2],[w0,w130,w7,w5,w2],[w43,w0,w7,w5,w29,w2],[w0,w7,w5,w29,w2,w18],[w0,w7,w29,w2,w18],[w85,w0,w7,w29,w2],[w0,w56,w7,w5,w2],[w15,w7,w5,w11,w2],[w15,w7,w11,w2],[w43,w15,w0,w7,w5,w2],[w15,w0,w7,w5,w2,w18],[w1,w72,w7,w11,w2],[w45,w1,w7,w11,w2],[w1,w117,w7,w5,w11,w2],[w43,w1,w7,w5,w11,w2],[w1,w7,w5,w11,w2,w18],[w1,w7,w11,w2,w18],[w85,w1,w7,w11,w2],[w1,w7,w5,w11,w2,w57],[w66,w1,w7,w5,w11,w2],[w1,w0,w7,w5,w2,w91],[w1,w0,w7,w5,w91],[w1,w0,w72,w7,w2,w18],[w43,w1,w0,w5,w48,w2],[w81,w1,w0,w7,w5,w2],[w81,w1,w0,w7,w5],[w162,w1,w0,w7,w5,w2],[w45,w68,w1,w0,w2],[w43,w45,w1,w0,w5,w2],[w45,w1,w0,w7,w2,w18],[w1,w0,w7,w5,w2,w270],[w1,w0,w7,w5,w257,w2],[w1,w0,w249,w7,w5,w2],[w1,w244,w7,w5,w2],[w15,w3,w0,w5,w131,w2],[w1,w0,w406,w5,w6,w2],[w15,w20,w0,w5,w6,w2],[w15,w20,w0,w5,w131,w2],[w20,w5,w29,w2,w17],[w20,w0,w5,w29,w2,w18],[w20,w0,w29,w2,w18],[w85,w20,w0,w29,w2],[w15,w20,w5,w2,w17],[w15,w20,w0,w5,w2,w18],[w20,w54,w5,w2,w17],[w20,w69,w5,w2,w17],[w20,w1,w5,w17,w18],[w20,w1,w74,w5,w2,w17],[w20,w1,w5,w2,w17,w57],[w103,w20,w1,w5,w2,w17],[w59,w20,w1,w5,w2,w17],[w21,w1,w0,w5,w6,w73],[w16,w1,w0,w5,w2,w73],[w1,w0,w116,w5,w6,w2],[w52,w15,w0,w5,w6,w2],[w52,w16,w1,w0,w5,w2],[w23,w16,w3,w1,w5,w2],[w16,w3,w0,w5,w29,w2],[w3,w0,w6,w29,w2,w18],[w62,w3,w0,w5,w29,w2],[w15,w225,w0,w5,w6,w2],[w15,w3,w0,w6,w11,w2],[w15,w16,w3,w0,w5,w2],[w62,w15,w3,w0,w5,w2],[w21,w62,w3,w1,w0,w5],[w16,w3,w1,w5,w11,w2],[w3,w1,w0,w5,w2,w437],[w293,w3,w1,w0,w5,w2],[w16,w3,w1,w5,w2,w17],[w3,w54,w0,w5,w6,w2],[w3,w1,w0,w5,w425,w2],[w62,w3,w1,w0,w5,w18],[w323,w3,w1,w0,w5,w2],[w3,w1,w0,w398,w5,w2],[w296,w62,w3,w1,w0,w5],[w105,w15,w3,w0,w11,w2],[w1,w0,w64,w5,w48,w2],[w3,w1,w64,w5,w2,w17],[w3,w1,w0,w5,w2,w443],[w297,w3,w1,w0,w5,w2],[w3,w1,w0,w5,w155,w17],[w3,w357,w1,w0,w5,w2],[w19,w3,w54,w0,w5,w2],[w3,w0,w29,w73,w18],[w15,w3,w0,w11,w2,w73],[w3,w1,w0,w11,w73,w18],[w15,w3,w0,w116,w5,w2],[w3,w1,w116,w5,w11,w2],[w3,w1,w0,w5,w432,w2],[w307,w3,w1,w0,w5,w2],[w15,w3,w0,w5,w198,w2],[w317,w3,w1,w0,w5,w2],[w52,w15,w3,w0,w11,w2],[w52,w15,w36,w3,w0,w2],[w3,w1,w0,w5,w431,w2],[w52,w66,w3,w1,w0,w5],[w318,w3,w1,w0,w5,w2],[w52,w97,w1,w0,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_0 : LevelN true s26_T 5 s26_d_5_0 := levelStep_fast (nl := 102) (nx := s26_x_4) (decHints s26_P 823 [1306046091586719968,2387154234845954849,12826833243517086478,158225289548144651,5630590379133894688,2454743401279781883,14537669911971619548,2746666568336474818,5773861162176285382,2453901054811704834,8197152420389854225,1291444147284205858,1225238741789785088,2468584092827238988,3532444664089784828,2815356500546040572,977298821854793758,1306444183164944641,18239346223583469853,17370399305736724961,15154622709568869008,724834427000017448,154617732419178768,16799157964926291744,1351628067274690080,12749947422677016577,207901783894913951,16195213984015396368,10570777297631052321,17981915822870285010,13342246090759612913,1305849388201056545,2319217400502931698,1165905646312251150,2093943029128834849,2828020606752317697,8355355521233920815,2387210138994585695,1019554398954270241,4549445903871775249,190260738415194666,15149844383132541170,3538028139817079546,1742807285554672163,12833553466909659681,1819205951974642208,13570181509090977237,7129959012499334015,3188281628542865890,15345702236087024926,17362381711747066159,11029378021335954,16162892465496175074,15184960446838549280,6131081547745505980,13313399956822539537,12760299607101192389,13093567353729691873,13528038185406673122,1287232423664139051,18356343456490528491,6611835916280528322,3536927829307772959,15401709137418052387,1239566250943779326,5836932419446718015,17380831528363955468,1098865055665893330,15141648469461103136,2382407295302766594,16285314229650665970,1305286335709385264,2820012108660413184,1216612306707948210,1297123558479168050,138178219792]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_1 : List (List Nat) := [[w167,w15,w3,w0,w5],[w3,w5,w29,w11,w2,w17],[w3,w0,w29,w11,w2,w18],[w3,w0,w5,w29,w2,w57],[w66,w3,w0,w5,w29,w2],[w3,w0,w5,w29,w17,w18],[w3,w0,w29,w17,w18],[w59,w3,w0,w5,w29,w2],[w3,w0,w5,w78,w2,w17],[w3,w0,w5,w78,w2],[w3,w0,w29,w2,w18,w202],[w3,w0,w29,w2,w18,w57],[w15,w3,w0,w5,w274],[w15,w3,w5,w11,w2,w17],[w15,w3,w0,w11,w2,w18],[w15,w3,w0,w5,w2,w57],[w66,w15,w3,w0,w5,w2],[w15,w128,w3,w0,w11,w2],[w15,w3,w0,w11,w48,w2],[w104,w15,w3,w0,w11,w2],[w15,w47,w3,w0,w11,w2],[w15,w3,w11,w2,w17],[w15,w3,w0,w11,w2,w57],[w66,w15,w3,w0,w11,w2],[w3,w0,w5,w120,w2,w17],[w3,w0,w5,w120,w2],[w15,w3,w0,w5,w17,w18],[w15,w59,w3,w0,w5,w2],[w21,w3,w229,w1,w0,w5],[w128,w1,w0,w5,w48,w2],[w81,w3,w1,w0,w5,w11],[w104,w47,w1,w0,w5,w2],[w3,w1,w0,w5,w2,w442],[w3,w54,w5,w11,w2,w17],[w69,w3,w5,w11,w2,w17],[w3,w1,w5,w11,w17,w18],[w3,w1,w11,w17,w18],[w3,w1,w74,w11,w2,w17],[w59,w3,w1,w11,w2,w17],[w66,w3,w1,w5,w11,w17],[w66,w3,w1,w0,w5,w18],[w66,w3,w1,w0,w11,w18],[w66,w3,w1,w0,w5,w57],[w3,w370,w0,w5,w2,w57],[w337,w3,w0,w5,w2,w57],[w59,w3,w1,w0,w2,w57],[w294,w3,w1,w0,w5,w2],[w3,w54,w0,w5,w2,w123],[w69,w3,w0,w5,w2,w123],[w144,w3,w54,w0,w5,w2],[w69,w144,w3,w0,w5,w2],[w3,w0,w5,w82,w2,w17],[w3,w54,w0,w5,w17,w18],[w3,w54,w0,w74,w5,w2],[w3,w54,w0,w5,w2,w57],[w103,w3,w54,w0,w5,w2],[w59,w3,w54,w0,w5,w2],[w3,w0,w5,w82,w2],[w3,w0,w5,w121,w2,w17],[w69,w3,w0,w5,w17,w18],[w69,w3,w0,w74,w5,w2],[w69,w3,w0,w5,w2,w57],[w103,w69,w3,w0,w5,w2],[w59,w69,w3,w0,w5,w2],[w3,w0,w5,w121,w2],[w3,w1,w0,w74,w17,w18],[w59,w3,w1,w0,w17,w18],[w1,w0,w5,w200,w2,w17],[w3,w1,w0,w74,w2,w57],[w103,w59,w3,w1,w0,w2],[w305,w59,w3,w0,w5,w2],[w302,w59,w3,w0,w5,w2],[w3,w1,w0,w407,w5,w2],[w313,w3,w1,w0,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_1 : LevelN true s26_T 5 s26_d_5_1 := levelStep_fast (nl := 102) (nx := s26_x_4) (decHints s26_P 299 [6128841641882029671,2377671548891820785,17477611417292972049,8227188950134075668,4690344390746748519,5328010161831473170,6291598249087145461,6993902266848579854,15262736452857897207,1086196700123444467,3253029126096884915,4549217537424117581,2612638442257862161,2252628934459871457,77492609220596724,3530208852850385904,7274526324065239057,17749239526797021503,1114397035540451314,4697589978015814132,9435640385565286689,13978804816798485680,6129242919772303206,3745920753269341904,1138146204658374123,2237835884226420694,1270565123316974073,6049529473347293687,405870458628534624,3978701638784275726,7203014151951875375,144161501061516847]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5 : List (List Nat) := (s26_d_5_0 ++ s26_d_5_1)
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := (LevelN_append s26_l_5_0 s26_l_5_1)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 224 = s26_d_5.length := by decide +kernel
def s26_d_6_0 : List (List Nat) := [[w3,w1,w247,w5,w2],[w3,w1,w0,w5,w423,w2],[w15,w3,w22,w0,w5,w2],[w306,w3,w1,w0,w5,w2],[w3,w1,w0,w5,w259,w2],[w3,w1,w0,w5,w271],[w15,w106,w3,w0,w5,w2],[w20,w1,w7,w5,w2],[w145,w1,w0,w7,w5,w2],[w1,w0,w7,w5,w6,w2],[w105,w1,w0,w7,w5,w2],[w19,w1,w0,w7,w5,w2],[w1,w0,w7,w5,w2,w73],[w52,w1,w0,w7,w5,w2],[w3,w41,w0,w7,w5,w2],[w3,w41,w0,w5,w2],[w75,w3,w0,w7,w5,w2],[w75,w3,w0,w5,w2],[w3,w0,w7,w5,w29,w2],[w15,w3,w0,w7,w5,w2],[w3,w1,w7,w5,w11,w2],[w3,w1,w0,w5,w48,w2],[w45,w3,w1,w0,w5,w2],[w3,w1,w0,w5,w2,w123],[w43,w3,w1,w0,w7,w5,w2],[w43,w3,w1,w0,w5,w2],[w3,w1,w0,w7,w5,w2,w18],[w1,w7,w33,w5,w2],[w41,w0,w7,w5,w2],[w75,w0,w7,w5,w2],[w0,w7,w5,w29,w2],[w15,w0,w7,w5,w2],[w1,w7,w5,w11,w2],[w1,w0,w72,w7,w5,w2],[w1,w0,w7,w5,w48,w2],[w45,w1,w0,w7,w5,w2],[w68,w1,w0,w7,w5,w2],[w1,w0,w7,w5,w2,w123],[w43,w1,w0,w7,w5,w2],[w1,w0,w7,w5,w2,w18],[w85,w1,w0,w7,w5,w2],[w3,w1,w0,w5,w131,w2],[w20,w1,w0,w5,w6,w2],[w20,w19,w1,w0,w5,w2],[w15,w20,w3,w0,w5,w2],[w20,w1,w0,w5,w131,w2],[w20,w1,w0,w405,w5,w2],[w20,w0,w5,w29,w2],[w15,w20,w0,w5,w2],[w20,w1,w5,w2,w17],[w20,w1,w0,w5,w2,w18],[w85,w20,w1,w0,w5,w2],[w3,w385,w0,w5,w2],[w342,w3,w0,w5,w2],[w3,w1,w0,w117,w5,w2],[w3,w1,w117,w5,w2],[w3,w1,w0,w5,w273],[w1,w0,w5,w6,w2,w73],[w52,w1,w0,w5,w6,w2],[w23,w3,w1,w0,w5,w6,w2],[w3,w0,w5,w6,w29,w2],[w15,w3,w1,w0,w5,w6,w2],[w15,w3,w0,w5,w6,w2],[w3,w8,w1,w0,w5,w6,w2],[w21,w3,w1,w0,w5,w6,w2],[w3,w1,w0,w5,w6,w11,w2],[w16,w3,w1,w0,w5,w6,w2],[w16,w3,w1,w0,w5,w2],[w3,w1,w0,w5,w6,w2,w17],[w3,w1,w0,w5,w6,w2,w18],[w3,w1,w0,w5,w2,w202],[w62,w3,w1,w0,w5,w6,w2],[w62,w3,w1,w0,w5,w2],[w3,w1,w0,w399,w5,w2],[w3,w1,w0,w5,w6,w2],[w105,w15,w3,w0,w5,w2],[w105,w3,w1,w0,w5,w11,w2],[w3,w382,w0,w5,w2],[w353,w3,w0,w5,w2],[w3,w1,w0,w64,w5,w2],[w3,w1,w0,w5,w2,w155],[w23,w19,w3,w1,w0,w5,w2],[w21,w19,w3,w1,w0,w5,w2],[w19,w3,w1,w0,w5,w2,w17],[w3,w0,w5,w29,w2,w73],[w15,w3,w0,w5,w2,w73],[w21,w3,w1,w0,w5,w73],[w3,w1,w0,w5,w11,w2,w73],[w3,w1,w0,w5,w73,w18],[w3,w1,w0,w116,w5,w2],[w3,w1,w0,w5,w198,w2],[w52,w15,w3,w0,w5,w2],[w52,w3,w1,w0,w5,w11,w2],[w52,w36,w3,w1,w0,w5,w2],[w3,w1,w25,w0,w5,w2],[w15,w3,w0,w5,w2],[w15,w3,w0,w5,w29,w2],[w15,w3,w0,w29,w2],[w167,w3,w1,w0,w5],[w3,w0,w5,w29,w11,w2],[w3,w0,w5,w29,w2,w17],[w3,w0,w5,w29,w2,w18],[w3,w0,w29,w2,w18],[w85,w3,w0,w29,w2],[w3,w0,w5,w266,w29],[w167,w3,w0,w5,w29],[w3,w230,w1,w0,w5,w2],[w15,w3,w230,w0,w5,w2],[w15,w225,w3,w0,w5,w2],[w3,w0,w5,w29,w2],[w15,w3,w0,w5,w11,w2],[w15,w3,w0,w11,w2],[w15,w36,w3,w0,w2],[w15,w3,w0,w5,w2,w17],[w15,w3,w0,w5,w2,w18],[w21,w85,w3,w1,w0,w5],[w128,w3,w1,w0,w5,w11,w2],[w3,w1,w0,w5,w11,w48,w2],[w104,w3,w1,w0,w5,w11,w2],[w47,w3,w1,w0,w5,w11,w2],[w47,w3,w1,w0,w5,w2],[w3,w1,w5,w11,w2,w17],[w3,w1,w0,w5,w11,w2,w18],[w3,w1,w0,w11,w2,w18],[w85,w3,w1,w0,w11,w2],[w3,w1,w0,w5,w11,w2,w57],[w3,w1,w0,w5,w2,w57],[w66,w3,w1,w0,w5,w11,w2],[w66,w3,w1,w0,w5,w2],[w3,w97,w1,w0,w5,w2],[w3,w378,w0,w5,w2],[w3,w363,w0,w5,w2],[w3,w1,w0,w5,w2,w436],[w36,w3,w1,w0,w2,w18],[w3,w1,w0,w5,w2,w17,w123],[w144,w3,w1,w0,w5,w2,w17],[w144,w3,w1,w0,w5,w2],[w3,w54,w0,w5,w2,w17],[w3,w54,w0,w5,w2],[w69,w3,w0,w5,w2,w17],[w69,w3,w0,w5,w2],[w3,w1,w0,w5,w17,w18],[w3,w1,w0,w74,w5,w2,w17],[w3,w1,w0,w5,w2,w17,w57],[w103,w3,w1,w0,w5,w2,w17],[w59,w3,w1,w0,w5,w2,w17],[w59,w3,w1,w0,w5,w2],[w3,w1,w0,w5,w2,w18,w202],[w346,w3,w1,w0,w5,w2],[w3,w1,w0,w5,w2,w18,w57]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6_0 : LevelN true s26_T 6 s26_d_6_0 := levelStep_fast (nl := 224) (nx := s26_x_5) (decHints s26_P 3712 [1360111139716863456,16146776923385847312,16357124492883788049,4616207622874337283,72653533909901344,360348937251803422,360419177181087502,2284135330175320910,16149398112183866112,3595330514117976147,1215996088931975518,7350116896811757584,16184811254816245249,12874422308128555717,1080882466184527418,14051418862492058056,16285051445542858766,2453899951275508529,1446821116293878305,16155751274813473298,13563713417175075,149150144447651842,1013914431497572869,16285072311290237410,2819255567858409473,1310866410083269938,3680024818430910691,14916213013776311090,14042237932599819267,16227544765959360518,16641330648182751489,16290082879965307090,1225278238870336097,16144861514002727184,5622223159023431952,144680341370438161,5737025780588617730,2400715501438602766,2310367364043133265,2594110769299906592,3102740647460667970,1011852642613370113,14048682040830378241,7215401141769666598,17302302970520728050,2437206001520149236,298398711478821134,12835310690280554500,144397904881921571,3544057969294565947,1225014356570333472,2814506925129081088,3397701086099963166,17951879320064700963,2314867878296494601,3675236513926554418,1015755445720981282,3428349891910304003,16387770255758930466,14395826517421554834,15519969474037097271,2518157820628828921,16145405961229435138,2206217785152848625,1249151993094607328,5629234625670683199,2895570962519355874,4032131107264663151,4562443313488396880,14119508182972835099,5840615854855412015,2672065172526668335,3260369894131496222,385600012859285729,14114651888654618709,17429596931226406426,2265064386958848758,1886815946359779087,1517802156642664401,2081493038633135909,16226257436877574386,2283873470380052256,9292104372494217723,2886545548547019265,3397982583575879964,12908146595931045421,2171778659331808808,2571804131635298593,2489136966825992764,2400453859348967759,2472233332759339537,8138691660800390703,1095766991616271346,2724029136255328547,12818049248648253230,14119508489040514605,2545097843782028066,2934062381836415523,17383651780179595265,15649895949228106276,14397795863913026555,10530297957488588983,10380712469462876921,802187255563354369,3526387824988359438,1022935188304645922,2237199266178146594,2964100328353501732,2509081290277069549,4468048983091774318,1419673883785560859,144680212501838610,1418948360378791503,1954591933196153659,3459287722726896608,16145686212167970846,1154623205548486675,12734774227835556012,1949506424775880987,4268038088602694064,144646253051581361,1274519911598764059,2175242132190769627,17659705203716130048,8211785171398381905,16213263087106854683,12715051645703097857,1014224014512536321,16010634344317591323,3536189181654277969,3764784515480117489,16237154783406464782,7058744816471083824,1011903646616647455,1959922429156606963,12745216701847679459,2463947494636916241,14641679254758841139,377742930701654796,2441835289623200254,10232545597215420979,16148924132176897505,2307107465000485107,4468664986459058756,4909733164571877404,1063940447228010034,16367279711187764270,9162660509498155809,153999949244138276,7345406498769491952,1518297121365675008,2378463691212334975,7052682435774936561,2310368462171702770,145257785492113759,11957374951249801698,17803310969374320128,17412308152005886340,4260998026531709125,5102833735152128,4268351571939991345,8643452767638237618,4294168760105170783,17485218402428907555,2356775932487803605,9156398653636751904,153159986313310763,2306438255072055297,4278285446005607438,3315216351611533439,2585086106204758034,154005445795717632,12763515812885692958,148056945888210947,2440987145050128897,1161948682741280804,1161893879730336258,1171571551066399968,1157711943860084993,4774481986402255361,15783039854674562482,14407545464637441056,18174732692145377499,1158623580534289459,3468417201278801904,1162334492930679344,17455247491125807091,16149944513071673878,2807748226061508643,6998987447746823138,1312501194979158962,8083967988394539794,6931048961982819846,153262245374985056,3617008577827382127,2481244938904416738,217067935477724770,1009240821338267680,10304245795249980799,3607991286073866177,6264821557290208193,1179999324348656113,2314912812180762848,8025942739380866566,13398304480513980150,14551210606275382301,1228927923252465440,7075682978082333184,1161384308671254786,2873613359589101825,7926723896460313636,6919323861793112801,1590053251022981231,6326997695617630222,16165917521888048926,169499965722232562,1555696963407712770,14192624738576789294,2314940321904289423,10309132490673903983,6746159485300543351,15064629059909963534,144717907630514685,14191255358106398530,1042097622261056689,2246085625225814032,5437659423145097415,8687292079399943839,7054718086219254646,16439315258614571239,2670401401543672928,7383477759519368999,16523152251980636647,440919684833928563,505501700621103110,7999850898776786190,1157460426345156616,1225650014951182816,135495988081254416,1157671455276818976,2376494332409634817,675260006735345152,16150262091830268166,16160084527350617361,4692699276677221907,4764265255671364175,7265617865017495329,1111844429167786863,12622166640085180188,1246765867581917939,12635680882518716692,2396229641959445718,5625689667555693604,17418535349672435221,3322407037159088179,1706630540188775958,9363000534612997217,14480384459272235956,2478213731828068118,9190428913509097584,14684864256184549488,2399500193087514419,17481551101111762767,12463343018111357226,2394501781646156722,72077542813266464,15790512887087300644,17982619801950040546,10309244204350526904,17499565845287335613,1239109214546389994,12815261340757586191,12695419798424597572,8553583857302708720,795985905385226519,1374455451383173297,11475489751474193457,8589244935423789889,17518777611946478443,809644539937247578,14767785847900086283,8024652621892485377,12620760798567265981,153240889517406966,13578107763044716545,789976328189296832,1019712988343225195,4260422845465682491,4468383287608410128,5846025594583907845,2746676671207129681,12732841821655523622,12988399004529328672,2527383747503526064,4837746368845398834,1228087491602090827,8950080446485639970,1307380056047419696,1225509072429777152,3612624853626195488,13118737988888437119,16284155419791399934,7331685791409303633,13538273447519188671,17717475873288611326,134920103008477213,657345360261158227,6202888023206462143,13824921381566393334,400267320531747102,12927431347019010446,10308302092623612720,1273381522439637239,12768561514306965259,4698113074026138384,13768977414499725841,18155649597258841078,13050516359329292751,822774587554995444,1355352313571983115,18356562084350735125,17303395809998458858,1224980326738161693,6727569784048120115,2878503150820195743,16150227170696797987,3611906765877207328,17447840109761331234,142130016795981561]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_1 : List (List Nat) := [[w322,w3,w1,w0,w5,w2],[w3,w229,w1,w0,w5,w2],[w3,w374,w0,w5,w2],[w3,w369,w0,w5,w2],[w3,w1,w0,w244,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6_1 : LevelN true s26_T 6 s26_d_6_1 := levelStep_fast (nl := 224) (nx := s26_x_5) (decHints s26_P 122 [1382898977598407200,5407431493059023425,2382405520933839371,3603444864329585119,18304104439510676000,2603614003490849025,1174896766548606484,883251719067271422,3221960770670690818,1635001420336556830,68]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6 : List (List Nat) := (s26_d_6_0 ++ s26_d_6_1)
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := (LevelN_append s26_l_6_0 s26_l_6_1)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 155 = s26_d_6.length := by decide +kernel
def s26_d_7 : List (List Nat) := [[w112,w3,w1,w0,w5,w2],[w3,w1,w22,w0,w5,w2],[w106,w3,w1,w0,w5,w2],[w53,w3,w1,w0,w5,w2],[w3,w1,w0,w7,w5,w2],[w1,w0,w7,w5,w2],[w20,w3,w1,w0,w5,w2],[w20,w1,w0,w5,w2],[w145,w3,w1,w0,w5,w2],[w3,w1,w0,w5,w6,w2],[w105,w3,w1,w0,w5,w2],[w19,w3,w1,w0,w5,w2],[w3,w1,w0,w5,w2,w73],[w52,w3,w1,w0,w5,w2],[w3,w1,w0,w33,w5,w2],[w23,w3,w1,w0,w5,w2],[w3,w39,w1,w0,w5,w2],[w3,w1,w0,w5,w29,w2],[w3,w0,w5,w29,w2],[w15,w3,w1,w0,w5,w2],[w15,w3,w0,w5,w2],[w95,w3,w1,w0,w5,w2],[w3,w1,w0,w5,w2,w275],[w21,w3,w1,w0,w5,w2],[w3,w1,w0,w5,w11,w2],[w36,w3,w1,w0,w5,w2],[w3,w1,w0,w5,w2,w17],[w3,w1,w0,w5,w2,w18],[w85,w3,w1,w0,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 155) (nx := s26_x_6) (decHints s26_P 1662 [2202173943197498248,9659803448798931114,12788951006624389902,16745201487741618407,9779487956458167824,554078064885136174,1736153577803182203,1009105935607300104,698304422060753173,8603587318429779726,13898127005731262086,11177373279893851658,8565934486682896539,5838686082893369824,16178302496392958289,16177176705641799808,1360227961857958016,1153208498633434718,345289326689765888,13549038490745613148,7786021168061975467,2098397927549468928,1805839125836795423,16497404151708361130,11362856805062980779,2021854047129613995,1103932717154824609,11618348404942847773,1364695834899910703,10034856971048514095,16188998699801980811,6980633162143555824,738324261373782496,6774273670778916622,12255316726571206447,17330678902336389603,1963289066383355959,3432202103911681087,11742538155429177881,16203340070149026528,2164875937143851537,5611558667376527798,5524559979310105312,3471782748684526576,17312115159954813165,12682649953901813505,4315279734998237210,1149528049028109236,3759715003422351153,229770605407218446,16142009376747499454,319198962427945008,17388190216694063152,288582491604661360,6863840214498935647,4914821593483513412,774354221430661171,3526559508245513280,2179818018036400192,3490293302674789363,229944372266259200,6120497860688674864,85607919557558774,3328734028074320176,4482224151489810225,1010864525042529055,16154416321639943681,6774379263105567685,5834350780323071519,1175405147053753827,8349956283949914336,1009103189200404705,1153226138155704321,1014451299658293262,18230870432544919062,77089033877991664,2190404188565995797,77370507241189632,9363231429351194641,85816199128942049,9083778109329903105,1010216981451637220,4470138606346051077,3314935289231117831,29070486160151829,15127837730850867635,16158917594839977231,5766091459810841842,5269072982868055029,324109111112627775,1153227577144399863,72917506856116366,2234084555370709148,16213206053314495489,6922384510170492928,1621038881986142225,1684225271661467519,14120807400594150934,7058301030906203969,5699691538439294742,531299438721713690,16172672621229245710,1288100136518672432,6773665027608351764,220120226527051269,7124712414772285774,1215989916245177955,2162869216180437271,1026540408580091905,1013334312175731791,9084637863249801232,1126204820451954275,1512698520163856297,6847335714723497972,16243201783750170621,1245350390272761683,4689392152948838661,9169576962096603438,8787485408321910010,17583239011731177311,294687000773059783,17596705150026248513,4692364974695179479,1244187645449489182,4689444670803318260,1391909490139636129,3611659933507103281,17310165675312820543,6049770336655994662,5111888017406403825,1544480617642610831,12962223055100306938,12246475931838523641,1016581474157526879,3511632687814370163,4157724120882295507,8559641604403448048,5359113541967639670,9169453500359468599,2952588839531295994,861864898588160923,16442136753076630705,306596842952409136,10322615723435772527,7166242148674768454,3761423999254802211,2182081186970891806,16480909933038430643,14694152090131248]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_x_7 := toC16 s26_d_7
theorem s26_n_7 : 29 = s26_d_7.length := rfl
def s26_d_8 : List (List Nat) := [[w3,w1,w0,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_8 : LevelN true s26_T 8 s26_d_8 := levelStep_fast (nl := 29) (nx := s26_x_7) (decHints s26_P 44 [14898412011998993659,13582183559401860515,18239521443597572763,13407186376904478689,11212743553193807785,2616327183]) s26_cfg s26_l_7 s26_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 9 := lowSearch s26_B s26_l_8 (by decide +kernel)

def s27_T : Nat := 783719862552778
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s27_B s11_B s11_L (by decide +kernel)
def s27_Z : List SliceD := [(71777214294589695,5,[0,1,2,4],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,6,7,11,14,15,17],[0,2,4,5,8,9,10,12,13,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,8,64,128,2048,16384,32768,131072]
def s27_QM : List Nat := [1,4,16,32,256,512,1024,4096,8192,65536,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_5 : List (List Nat) := [[w3,w1,w0,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 1 [142]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 8707023992450814
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s28_B s14_B s14_L (by decide +kernel)
def s28_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13,14,15,17,18,19,20],[0,8,12,16,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192,16384,32768,131072,262144,524288,1048576]
def s28_QM : List Nat := [1,256,4096,65536,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_6 : List (List Nat) := [[w3,w1,w0,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [7934]) s28_cfg (LevelN_nil true s28_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T : Nat := 12561559573012652
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (12297829382473034410,6,[2,1,3,4],false) := mkSlice (w := 1) s29_B s14_B s14_L (by decide +kernel)
def s29_Z : List SliceD := [(12297829382473034410,6,[2,1,3,4],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[2,3,5,7,13,15,18,19,21],[0,1,4,6,8,9,10,11,12,14,16,17,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [4,8,32,128,8192,32768,262144,524288,2097152]
def s29_QM : List Nat := [1,2,16,64,256,512,1024,2048,4096,16384,65536,131072,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_6 : List (List Nat) := [[w3,w1,w0,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 1 [8190]) s29_cfg (LevelN_nil true s29_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_l_6 (by decide +kernel)

def s30_T : Nat := 169600604926806746
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,4,12),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s30_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s30_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (71777214294589695,5,[1,4,0,2],false) := mkSlice (w := 0) s30_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (12297829382473034410,4,[4,2,3,1],true) := mkSlice (w := 1) s30_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (17361641481138401520,4,[4,3,0,1],true) := mkSlice (w := 4) s30_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (1095216660735,4,[1,0,2],false) := mkSlice (w := 0) s30_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (56294136361779,4,[0,3,2],false) := mkSlice (w := 0) s30_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (57421771435671756,4,[0,2,4],false) := mkSlice (w := 2) s30_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (3689292520605548544,4,[0,3,2],false) := mkSlice (w := 16) s30_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_9 : SliceProp true s30_R s30_T (264913582878960,3,[3,0,1],true) := mkSlice (w := 4) s30_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_10 : SliceProp true s30_R s30_T (12249977906276641280,3,[4,2,1],true) := mkSlice (w := 9) s30_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_11 : SliceProp true s30_R s30_T (13889313184910721216,3,[4,3,0],true) := mkSlice (w := 6) s30_B s6_B s6_L (by decide +kernel)
def s30_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(71777214294589695,5,[1,4,0,2],false),(12297829382473034410,4,[4,2,3,1],true),(17361641481138401520,4,[4,3,0,1],true),(1095216660735,4,[1,0,2],false),(56294136361779,4,[0,3,2],false),(57421771435671756,4,[0,2,4],false),(3689292520605548544,4,[0,3,2],false),(264913582878960,3,[3,0,1],true),(12249977906276641280,3,[4,2,1],true),(13889313184910721216,3,[4,3,0],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_11
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(0,[(0,0,1)]),(1,[(0,0,2)]),(1,[(2,0,2)]),(0,[(3,0,1)]),(0,[(0,0,3)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,4,6,7,9,11,15,17,19,20,22,25],[0,2,5,8,10,12,13,14,16,18,21,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,8,16,64,128,512,2048,32768,131072,524288,1048576,4194304,33554432]
def s30_QM : List Nat := [1,4,32,256,1024,4096,8192,16384,65536,262144,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 17 17 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[10,6,3,0,1,2,7,4,9,12,11,17,18,22,5,15],[19,20,21,23,24,25,8,13,14,16,26]]
def s30_d_4 : List (List Nat) := [[w3,w9,w1,w0,w133],[w21,w3,w1,w0,w133]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 2 = s30_d_4.length := rfl
def s30_d_5 : List (List Nat) := [[w112,w89,w3,w0,w5,w2],[w20,w112,w3,w0,w5,w2],[w89,w3,w1,w0,w133,w2],[w3,w1,w0,w133,w2],[w223,w89,w3,w1,w0,w2],[w89,w146,w3,w1,w0,w5],[w45,w3,w1,w0,w2],[w3,w1,w14,w0,w5,w2],[w3,w1,w388,w0,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 2) (nx := s30_x_4) (decHints s30_P 16 [4259844155982762592,689120]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 9 = s30_d_5.length := rfl
def s30_d_6 : List (List Nat) := [[w112,w3,w0,w5,w2],[w89,w3,w1,w0,w5,w2],[w3,w1,w0,w7,w5,w2],[w20,w3,w1,w0,w5,w2],[w40,w3,w1,w0,w5,w2],[w3,w1,w0,w5,w6,w2],[w105,w3,w1,w0,w5,w2],[w146,w3,w1,w0,w5],[w3,w1,w0,w5,w11,w2],[w42,w3,w1,w0,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 9) (nx := s30_x_5) (decHints s30_P 291 [1297707511288946974,3564421078675733278,1537891771474059795,11081998756501041476,2527383692497707520,1308489353254828675,369879223106814497,15818650123997823312,10525231407136112808,8278197903929967106,1176532421098294050,8226305233406599698,3530861974299739424,1009162636324007955,3305995139891126306,6778482598943076017,1616794475148345403,16163665724265664528,1166716115267617041,6941847888657973328,5263366]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_x_6 := toC16 s30_d_6
theorem s30_n_6 : 10 = s30_d_6.length := rfl
def s30_d_7 : List (List Nat) := [[w3,w1,w0,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := levelStep_fast (nl := 10) (nx := s30_x_6) (decHints s30_P 24 [13077163982041526451,12347712522591426738,6178299]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 8 := lowSearch s30_B s30_l_7 (by decide +kernel)

def s31_T : Nat := 201196102350457546
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,19,27),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s31_B s11_B s11_L (by decide +kernel)
def s31_Z : List SliceD := [(18374966859414961920,5,[0,1,2,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,6,7,9,11,14,15,17,19,22,23,25],[0,2,4,5,8,10,12,13,16,18,20,21,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,8,64,128,512,2048,16384,32768,131072,524288,4194304,8388608,33554432]
def s31_QM : List Nat := [1,4,16,32,256,1024,4096,8192,65536,262144,1048576,2097152,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_5 : List (List Nat) := [[w3,w1,w0,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 1 [158]) s31_cfg (LevelN_nil true s31_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)

def s32_T : Nat := 264494857927240876
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,19,27),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (71777214294589695,6,[0,4,1,2],false) := mkSlice (w := 0) s32_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s32_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (1085102592571150095,5,[0,3,1,4],false) := mkSlice (w := 0) s32_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (3689348814741910323,5,[0,4,3,2],false) := mkSlice (w := 0) s32_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (12297829382473034410,5,[2,1,4,3],false) := mkSlice (w := 1) s32_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (14757395258967641292,4,[4,3,2,0],true) := mkSlice (w := 2) s32_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s32_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_7 : SliceProp true s32_R s32_T (23925738098196565,4,[4,1,2],false) := mkSlice (w := 0) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_8 : SliceProp true s32_R s32_T (723401728380766730,4,[4,1,3],false) := mkSlice (w := 1) s32_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_9 : SliceProp true s32_R s32_T (2459565876494606882,4,[4,2,3],false) := mkSlice (w := 1) s32_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_10 : SliceProp true s32_R s32_T (3674993371882992384,4,[0,4,2],false) := mkSlice (w := 8) s32_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_11 : SliceProp true s32_R s32_T (6124988953138320640,4,[4,1,2],false) := mkSlice (w := 8) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_12 : SliceProp true s32_R s32_T (1095216660735,3,[0,1,2],false) := mkSlice (w := 0) s32_B s6_B s6_L (by decide +kernel)
def s32_Z : List SliceD := [(71777214294589695,6,[0,4,1,2],false),(18374966859414961920,6,[0,1,2,4],false),(1085102592571150095,5,[0,3,1,4],false),(3689348814741910323,5,[0,4,3,2],false),(12297829382473034410,5,[2,1,4,3],false),(14757395258967641292,4,[4,3,2,0],true),(4222189076152335,4,[0,1,4],false),(23925738098196565,4,[4,1,2],false),(723401728380766730,4,[4,1,3],false),(2459565876494606882,4,[4,2,3],false),(3674993371882992384,4,[0,4,2],false),(6124988953138320640,4,[4,1,2],false),(1095216660735,3,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(1,[(1,1,2)]),(0,[(1,1,2)]),(1,[(1,2,3)]),(7,[(1,1,2)]),(1,[(1,1,2),(0,0,4)]),(1,[(1,2,3),(1,1,2)]),(0,[(1,1,3),(0,0,4)]),(0,[(1,2,3),(0,0,4),(1,1,3)]),(0,[(1,2,3),(1,1,3),(0,0,5)]),(7,[(1,0,2),(1,1,2)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[2,3,5,7,10,11,13,15,16,17,19,21,23,24,25],[0,1,4,6,8,9,12,14,18,20,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [4,8,32,128,1024,2048,8192,32768,65536,131072,524288,2097152,8388608,16777216,33554432]
def s32_QM : List Nat := [1,2,16,64,256,512,4096,16384,262144,1048576,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 23 23 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[8,3,5,6,7,2,1,4,10,0,12,23,26,16,24,25],[18,9,13,15,27,28,29,11,14,17,19,20,21,22,30,31]]
def s32_d_3 : List (List Nat) := [[w351,w33,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 1 [44]) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
theorem s32_n_3 : 1 = s32_d_3.length := rfl
def s32_d_4 : List (List Nat) := [[w224,w33,w5,w2,w17],[w226,w33,w5,w2,w17],[w3,w196,w33,w5,w17],[w164,w3,w33,w5,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 1) (nx := s32_x_3) (decHints s32_P 6 [13719571467]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 4 = s32_d_4.length := rfl
def s32_d_5 : List (List Nat) := [[w3,w1,w33,w5,w2,w17],[w164,w3,w1,w0,w5,w2],[w224,w0,w33,w5,w2],[w3,w33,w5,w2,w17],[w3,w0,w196,w33,w5,w2],[w164,w3,w0,w33,w5,w2],[w321,w3,w1,w0,w5,w2],[w3,w1,w0,w404,w5,w2],[w226,w1,w0,w5,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 4) (nx := s32_x_4) (decHints s32_P 59 [3110595372408385808,3314859000446585632,16361888931680215099,181070877697979825,13041082017737978753,12]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_x_5 := toC16 s32_d_5
theorem s32_n_5 : 9 = s32_d_5.length := rfl
def s32_d_6 : List (List Nat) := [[w3,w1,w0,w33,w5,w2],[w3,w0,w33,w5,w2],[w23,w3,w0,w5,w2],[w3,w1,w0,w5,w2,w275],[w336,w3,w1,w0,w5,w2],[w3,w1,w0,w5,w2,w17],[w172,w3,w1,w0,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 9) (nx := s32_x_5) (decHints s32_P 194 [32216189519270433,1234304199052841697,2572299095750485259,11385703146519025027,12908214696061829345,3316816339325328167,7747003919611846913,12691180179324682312,149008436332629435,12759865563728056896,4954769423658455686,16150226023064056544,12917242135729905824,302656660769595496,43456137838]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_x_6 := toC16 s32_d_6
theorem s32_n_6 : 7 = s32_d_6.length := rfl
def s32_d_7 : List (List Nat) := [[w3,w1,w0,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := levelStep_fast (nl := 7) (nx := s32_x_6) (decHints s32_P 46 [8378459561168999537,1448264943931535732,5455454903466570011,431257]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 8 := lowSearch s32_B s32_l_7 (by decide +kernel)

def s33_T : Nat := 12153244848927342540
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,17,21),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s33_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (1085102592571150095,4,[1,0,3,4],false) := mkSlice (w := 0) s33_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s33_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s33_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s33_B s23_B s23_L (by decide +kernel)
def s33_Z : List SliceD := [(71777214294589695,4,[0,1,2,4],false),(1085102592571150095,4,[1,0,3,4],false),(3689348814741910323,4,[0,2,3,4],false),(12297829382473034410,4,[1,2,3,4],false),(17361641481138401520,4,[0,1,3,4],false)]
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
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[2,3,6,7,8,9,10,11,12,13,14,15,19,21,23,27,29,31],[0,1,4,5,16,17,18,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [4,8,64,128,256,512,1024,2048,4096,8192,16384,32768,524288,2097152,8388608,134217728,536870912,2147483648]
def s33_QM : List Nat := [1,2,16,32,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 5 5 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[1,2,3,0,4,5,6]]
def s33_d_4 : List (List Nat) := [[w146,w1,w0,w5,w2],[w3,w1,w0,w2,w18]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
def s33_x_4 := toC16 s33_d_4
theorem s33_n_4 : 2 = s33_d_4.length := rfl
def s33_d_5 : List (List Nat) := [[w3,w1,w0,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 2) (nx := s33_x_4) (decHints s33_P 12 [59648791094560]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 6 := lowSearch s33_B s33_l_5 (by decide +kernel)

def s34_T : Nat := 12153997876953590956
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (71777214294589695,6,[0,4,1,2],false) := mkSlice (w := 0) s34_B s22_B s22_L (by decide +kernel)
def s34_Z : List SliceD := [(71777214294589695,6,[0,4,1,2],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[2,3,5,7,10,11,13,15,16,17,19,21,23,27,29,31],[0,1,4,6,8,9,12,14,18,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [4,8,32,128,1024,2048,8192,32768,65536,131072,524288,2097152,8388608,134217728,536870912,2147483648]
def s34_QM : List Nat := [1,2,16,64,256,512,4096,16384,262144,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_6 : List (List Nat) := [[w3,w1,w0,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 1 [8702]) s34_cfg (LevelN_nil true s34_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 7 := lowSearch s34_B s34_l_6 (by decide +kernel)

def s35_T : Nat := 12298486143102287868
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,20,21),(1,0,2),(2,0,4),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s35_B s24_B s24_L (by decide +kernel)
def s35_Z : List SliceD := [(71777214294589695,4,[0,1,2,4],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,18,19,21,23,25,27,29,31],[0,1,16,17,20,22,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,262144,524288,2097152,8388608,33554432,134217728,536870912,2147483648]
def s35_QM : List Nat := [1,2,65536,131072,1048576,4194304,16777216,67108864,268435456,1073741824]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_4 : List (List Nat) := [[w3,w1,w0,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 1 [14]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 5 := lowSearch s35_B s35_l_4 (by decide +kernel)

def stop_T : Nat := 72283578261097944
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,7,23),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (18446462603027742720,9,[3,1,0,2,5],false) := mkSlice (w := 16) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (4294967295,8,[1,3,0,4,2],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (6148914691236517205,8,[3,1,2,5,4],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (281470681808895,7,[1,3,0,5,2],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (14757395258967641292,7,[0,3,2,5,4],false) := mkSlice (w := 2) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (1085102592571150095,6,[3,1,0,4,5],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (18374966859414961920,6,[4,2,5,0,1],true) := mkSlice (w := 8) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (65535,6,[1,3,2,0],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (4294901760,6,[1,3,0,2],false) := mkSlice (w := 16) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (57421771435671756,6,[0,2,5,4],false) := mkSlice (w := 2) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (4919131752989213764,6,[3,2,5,4],false) := mkSlice (w := 2) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (6148820867675914240,6,[3,1,2,5],false) := mkSlice (w := 16) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (17361641481138401520,5,[4,5,3,0,1],true) := mkSlice (w := 4) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (16711935,5,[1,2,4,0],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (1431655765,5,[1,4,2,3],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (3435973836,5,[3,0,2,4],false) := mkSlice (w := 2) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (71776119077928960,5,[1,2,0,5],false) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (1085086035472220160,5,[3,1,0,5],false) := mkSlice (w := 16) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (1085102592318504960,5,[3,1,0,4],false) := mkSlice (w := 32) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (3689292520605548544,5,[3,5,2,0],false) := mkSlice (w := 16) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (4278255360,4,[2,4,0,1],true) := mkSlice (w := 8) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (264913582878960,4,[5,0,3,1],true) := mkSlice (w := 4) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (67555025218437360,4,[4,5,0,1],true) := mkSlice (w := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (1080880403494997760,4,[4,5,0,1],true) := mkSlice (w := 8) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (13889313184910721216,4,[4,5,0,3],true) := mkSlice (w := 6) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (18374686483949813760,4,[2,5,0,1],true) := mkSlice (w := 24) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (13107,4,[2,3,0],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (21845,4,[1,2,3],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (13369548,4,[0,2,4],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (16711680,4,[1,2,0],false) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (858980352,4,[2,3,0],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (1145324612,4,[2,3,4],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (3435921408,4,[3,0,2],false) := mkSlice (w := 18) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (18764712120593,4,[3,5,2],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (57420895262343168,4,[0,2,5],false) := mkSlice (w := 18) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (1229764173535182848,4,[3,5,2],false) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (4919056694140731392,4,[2,3,5],false) := mkSlice (w := 18) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (3855,3,[1,3,0],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (252641280,3,[1,3,0],false) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (1030792151280,3,[5,0,1],true) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (16557098926080,3,[1,3,0],false) := mkSlice (w := 32) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (88304527626320,3,[5,3,1],true) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (54044020174749888,3,[4,5,0],true) := mkSlice (w := 6) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (1080863910820577280,3,[5,0,1],true) := mkSlice (w := 24) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (1080880403243335680,3,[4,0,1],true) := mkSlice (w := 40) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (4629771061636907072,3,[4,5,3],true) := mkSlice (w := 6) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (6124988951712235520,3,[4,2,1],true) := mkSlice (w := 40) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (71777214294589695,7,[1,2,0,5,4],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (18446744069414584320,6,[3,1,0,2,4],false) := mkSlice (w := 32) stop_B s27_B s27_L (by decide +kernel)
def stop_Z : List SliceD := [(18446462603027742720,9,[3,1,0,2,5],false),(4294967295,8,[1,3,0,4,2],false),(6148914691236517205,8,[3,1,2,5,4],false),(281470681808895,7,[1,3,0,5,2],false),(14757395258967641292,7,[0,3,2,5,4],false),(1085102592571150095,6,[3,1,0,4,5],false),(18374966859414961920,6,[4,2,5,0,1],true),(65535,6,[1,3,2,0],false),(4294901760,6,[1,3,0,2],false),(57421771435671756,6,[0,2,5,4],false),(4919131752989213764,6,[3,2,5,4],false),(6148820867675914240,6,[3,1,2,5],false),(17361641481138401520,5,[4,5,3,0,1],true),(16711935,5,[1,2,4,0],false),(1431655765,5,[1,4,2,3],false),(3435973836,5,[3,0,2,4],false),(71776119077928960,5,[1,2,0,5],false),(1085086035472220160,5,[3,1,0,5],false),(1085102592318504960,5,[3,1,0,4],false),(3689292520605548544,5,[3,5,2,0],false),(4278255360,4,[2,4,0,1],true),(264913582878960,4,[5,0,3,1],true),(67555025218437360,4,[4,5,0,1],true),(1080880403494997760,4,[4,5,0,1],true),(13889313184910721216,4,[4,5,0,3],true),(18374686483949813760,4,[2,5,0,1],true),(13107,4,[2,3,0],false),(21845,4,[1,2,3],false),(13369548,4,[0,2,4],false),(16711680,4,[1,2,0],false),(858980352,4,[2,3,0],false),(1145324612,4,[2,3,4],false),(3435921408,4,[3,0,2],false),(18764712120593,4,[3,5,2],false),(57420895262343168,4,[0,2,5],false),(1229764173535182848,4,[3,5,2],false),(4919056694140731392,4,[2,3,5],false),(3855,3,[1,3,0],false),(252641280,3,[1,3,0],false),(1030792151280,3,[5,0,1],true),(16557098926080,3,[1,3,0],false),(88304527626320,3,[5,3,1],true),(54044020174749888,3,[4,5,0],true),(1080863910820577280,3,[5,0,1],true),(1080880403243335680,3,[4,0,1],true),(4629771061636907072,3,[4,5,3],true),(6124988951712235520,3,[4,2,1],true),(71777214294589695,7,[1,2,0,5,4],false),(18446744069414584320,6,[3,1,0,2,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_44
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_45
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_46
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_47
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_48
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(0,[(1,2,3)]),(1,[(1,2,4)]),(0,[(3,2,3)]),(1,[(3,2,4)]),(0,[(1,0,2)]),(1,[(1,1,2)]),(0,[(2,0,2)]),(1,[(2,1,2)]),(0,[(1,2,4)]),(0,[(2,1,3)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(2,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(2,1,4)]),(2,[(0,0,2)]),(0,[(0,0,3)]),(0,[(3,0,3)]),(2,[(1,0,2)]),(0,[(1,0,3)]),(1,[(1,1,4)]),(2,[(3,0,2)]),(1,[(3,1,4)]),(2,[(2,0,2)]),(0,[(2,0,3)]),(2,[(1,2,3)]),(0,[(1,3,4)]),(2,[(2,2,3)]),(0,[(2,3,4)]),(2,[(1,0,3)]),(0,[(1,0,4)]),(2,[(2,0,3)]),(0,[(1,1,2),(1,0,2)]),(0,[(1,2,3),(1,0,2)]),(1,[(1,2,4),(1,1,2)]),(0,[(2,1,3),(1,2,3)]),(0,[(1,2,3),(1,3,4)]),(0,[(2,3,4),(1,2,3)]),(8,[(1,2,3)]),(0,[(1,2,3),(3,4,5)]),(0,[(1,2,3),(1,0,4)]),(47,[(2,1,2)]),(0,[(2,1,3),(3,2,3)]),(0,[(3,2,3),(1,3,4)]),(0,[(2,0,2),(1,0,2)]),(0,[(2,1,3),(1,0,2)]),(0,[(1,0,2),(0,1,5)]),(1,[(1,1,2),(0,0,5)]),(0,[(1,0,2),(3,1,5)]),(6,[(0,0,4)]),(0,[(0,0,3),(1,0,2)]),(0,[(1,0,2),(1,0,3)]),(0,[(3,0,3),(1,0,2)]),(0,[(2,0,3),(1,0,2)]),(9,[(0,0,1)]),(10,[(0,0,1)]),(0,[(1,0,2),(3,3,5)]),(0,[(1,0,2),(1,3,4)]),(0,[(1,0,2),(1,0,4)]),(0,[(2,0,4),(1,0,2)]),(9,[(0,0,3)]),(2,[(0,0,4)]),(10,[(0,0,3)]),(0,[(1,0,2),(3,4,5)]),(0,[(1,0,2),(0,3,5)]),(1,[(1,1,2),(0,4,5)]),(0,[(1,0,2),(1,3,5)]),(10,[(3,0,1)]),(0,[(1,0,2),(2,3,5)]),(1,[(1,1,2),(3,4,5)]),(0,[(2,3,4),(1,0,2)]),(0,[(1,0,2),(1,4,5)]),(5,[(2,0,2)]),(0,[(2,1,3),(2,0,2)]),(0,[(2,0,2),(1,3,4)]),(0,[(2,3,4),(2,0,2)]),(0,[(2,1,3),(1,2,4)]),(0,[(1,0,3),(1,2,4)]),(0,[(1,2,4),(1,3,4)]),(0,[(1,1,3),(1,3,4)]),(0,[(2,3,4),(1,1,3)]),(9,[(3,0,1)]),(0,[(2,1,3),(1,0,5)]),(0,[(2,1,3),(1,0,3)]),(0,[(2,1,3),(1,3,4)]),(0,[(2,1,3),(1,0,4)]),(0,[(2,1,4),(2,3,4)]),(11,[(1,0,2)]),(0,[(1,0,3),(3,4,5)]),(0,[(1,3,4),(3,2,5)]),(0,[(1,3,4),(1,0,4)]),(0,[(1,3,4),(3,0,5)]),(7,[(1,1,2)]),(6,[(1,3,4)]),(0,[(1,1,2),(1,0,2),(0,3,6)]),(0,[(1,1,2),(1,0,2),(3,3,6)]),(0,[(1,1,2),(1,3,4),(1,0,2)]),(0,[(2,3,4),(1,1,2),(1,0,2)]),(0,[(1,1,2),(1,0,2),(1,4,6)]),(0,[(1,1,2),(1,0,2),(3,4,6)]),(0,[(2,1,3),(1,2,3),(1,0,2)]),(0,[(1,2,3),(0,0,5),(1,0,2)]),(0,[(1,2,3),(2,0,5),(1,0,2)]),(0,[(1,2,3),(1,0,2),(0,1,6)]),(1,[(1,2,4),(1,1,2),(0,0,6)]),(0,[(1,2,3),(1,0,2),(3,1,6)]),(0,[(1,2,3),(1,0,2),(0,3,6)]),(1,[(1,2,4),(1,1,2),(0,4,6)]),(0,[(1,2,3),(1,0,2),(3,3,6)]),(1,[(1,2,4),(1,1,2),(3,4,6)]),(0,[(1,2,3),(1,0,2),(1,3,4)]),(0,[(2,3,4),(1,2,3),(1,0,2)]),(0,[(1,2,3),(1,0,2),(0,5,6)]),(0,[(1,2,3),(3,4,5),(1,0,2)]),(0,[(1,2,3),(1,0,2),(3,4,6)]),(0,[(2,1,3),(1,2,3),(3,4,6)]),(0,[(2,1,3),(1,2,3),(1,0,4)]),(1,[(1,2,4),(0,0,5)]),(48,[(2,1,4)]),(0,[(2,0,2),(1,0,2),(0,1,6)]),(1,[(1,1,2),(0,0,5),(0,3,6)]),(2,[(0,0,1),(0,0,2)]),(2,[(2,0,2),(0,0,1)]),(0,[(2,0,4),(1,0,2),(0,1,6)]),(2,[(0,0,4),(0,0,2)]),(33,[(1,0,1)]),(0,[(2,1,3),(1,0,2),(3,4,6)]),(0,[(1,0,2),(0,1,5),(1,3,4)]),(0,[(1,0,2),(3,4,5),(0,1,5)]),(1,[(1,1,2),(0,0,5),(1,2,6)]),(0,[(1,0,2),(0,1,5),(1,3,6)]),(0,[(1,0,2),(3,4,5),(3,1,5)]),(26,[(1,1,2)]),(2,[(0,0,2),(1,3,5)]),(10,[(0,0,1),(1,2,4)]),(2,[(0,0,2),(2,3,5)]),(0,[(1,0,2),(0,3,5),(1,3,4)]),(10,[(2,1,2),(0,0,3)]),(33,[(3,1,2)]),(0,[(2,3,4),(2,1,3),(2,0,2)]),(0,[(2,3,4),(2,0,2),(2,1,5)]),(18,[(2,1,3)]),(26,[(1,0,2),(1,1,2)]),(4,[(1,0,1),(0,4,5),(1,2,3)]),(29,[(0,0,2)]),(9,[(2,0,2),(2,0,3)]),(9,[(0,0,1),(1,2,4)]),(8,[(1,1,2),(0,0,4)]),(35,[(3,1,2)]),(9,[(1,0,2),(2,0,3)]),(32,[(1,0,1)]),(33,[(3,0,1)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,4,6,7,8,10,11,14,15,19,20,22,24,26,27,35,39,40,42,43,46,47,56],[0,1,2,5,9,12,13,16,17,18,21,23,25,28,29,30,31,32,33,34,36,37,38,41,44,45,48,49,50,51,52,53,54,55,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,16,64,128,256,1024,2048,16384,32768,524288,1048576,4194304,16777216,67108864,134217728,34359738368,549755813888,1099511627776,4398046511104,8796093022208,70368744177664,140737488355328,72057594037927936]
def stop_QM : List Nat := [1,2,4,32,512,4096,8192,65536,131072,262144,2097152,8388608,33554432,268435456,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,68719476736,137438953472,274877906944,2199023255552,17592186044416,35184372088832,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 200 200 2199023255551 23 41 2199023255552 (ofL [2199023255553,4194304,17592186044424,33554432,140737488355392,268435456,1125899906843136,2147483648,9007199254745088,17179869184,72057594037960704,137438953472,576460752303685632,1099511627776,2097152,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,8796093022207]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[33,9,18,46,31,10,45,22,6,23,28,43,26,17,11,27],[36,44,2,42,7,1,97,15,39,63,182,103,16,75,73,108],[21,141,4,69,66,20,35,34,40,3,41,52,71,129,181,0],[82,8,32,48,59,29,77,110,51,81,102,200,206,208,67,173],[94,202,211,215,216,224,68,186,205,214,218,219,267,13,203,223],[237,247,253,257,356,47,109,155,204,207,212,217,226,236,248,251],[252,352,56,79,160,201,209,210,221,222,227,238,246,249,250,258],[272,295,298,364,5,24,53,111,198,213,228,232,240,244,261,268],[350,355,357,359,54,58,95,115,152,220,225,229,230,233,234,235],[239,242,254,259,260,279,283,311,312,316,328,329,330,347,365,369],[373,381,37,180,231,245,256,264,265,269,275,276,277,280,281,282],[284,290,291,294,296,297,299,300,309,318,319,327,337,351,354,361],[366,384,49,96,105,169,194,241,243,255,262,270,286,289,292,306],[320,321,322,326,333,335,345,348,349,353,358,360,377,421,432,19],[86,263,266,271,273,274,285,287,293,302,304,305,307,308,310,317],[324,331,332,334,338,341,344,362,363,367,370,371,375,376,378,379],[382,387,392,395,402,407,418,419,424,615,664]]
def stop_d_3 : List (List Nat) := [[w16,w34,w28,w4],[w34,w9,w6,w13],[w28,w8,w7,w13],[w34,w31,w6,w13],[w1,w150,w7,w44],[w214,w1,w7,w13],[w79,w0,w197,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 1 [3391]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 7 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w1,w46,w6,w2,w13],[w163,w22,w0,w6,w13],[w110,w1,w6,w2,w13],[w28,w1,w7,w5,w13],[w21,w50,w7,w6,w101],[w21,w109,w50,w7,w6],[w41,w9,w7,w6,w13],[w34,w0,w420,w6,w4],[w34,w28,w0,w6,w4],[w34,w9,w14,w6,w4],[w16,w34,w9,w6,w4],[w34,w9,w6,w4,w12],[w10,w34,w9,w6,w4],[w34,w1,w6,w2,w13],[w31,w1,w7,w6,w13],[w28,w8,w14,w7,w4],[w16,w28,w8,w7,w4],[w28,w8,w7,w4,w12],[w10,w28,w8,w7,w4],[w8,w9,w7,w6,w13],[w8,w7,w424,w4,w12],[w8,w7,w6,w439,w4],[w34,w0,w153,w6,w2],[w34,w0,w254,w6,w2],[w8,w46,w6,w2,w13],[w34,w0,w197,w6,w4],[w34,w31,w14,w6,w4],[w16,w34,w31,w6,w4],[w34,w31,w6,w4,w12],[w10,w34,w31,w6,w4],[w34,w217,w6,w2,w12],[w34,w8,w6,w2,w13],[w31,w8,w7,w6,w13],[w8,w7,w6,w272,w4],[w28,w1,w7,w6,w13],[w1,w150,w7,w6,w4],[w28,w1,w7,w12,w44],[w10,w27,w28,w1,w7],[w233,w1,w7,w6,w13],[w215,w1,w7,w6,w13],[w1,w7,w6,w154,w4],[w1,w7,w6,w154,w13],[w334,w1,w6,w2,w13],[w1,w250,w7,w6,w122],[w187,w1,w7,w6,w13],[w163,w1,w7,w6,w13],[w234,w1,w7,w6,w13],[w1,w7,w6,w264,w4],[w1,w118,w7,w6,w24],[w1,w7,w261,w6,w4],[w19,w8,w35,w2,w13],[w19,w31,w8,w0,w13],[w28,w3,w8,w0,w13],[w28,w30,w8,w0,w4],[w0,w35,w197,w6,w4],[w79,w83,w0,w46,w6],[w3,w35,w6,w272,w4],[w3,w1,w150,w0,w44],[w214,w3,w1,w0,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 7) (nx := stop_x_3) (decHints stop_P 36 [11740885303085299120,3598482729915708943,2261074327611834383,18239527901494047923,1082569303854497747,3676569064166385]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 59 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w8,w22,w0,w6,w2,w13],[w1,w0,w192,w6,w2,w449],[w315,w1,w0,w192,w6,w2],[w87,w1,w0,w6,w2,w13],[w1,w0,w401,w6,w2,w4],[w1,w14,w46,w6,w2,w4],[w10,w1,w46,w6,w2,w4],[w1,w25,w0,w6,w2,w13],[w1,w152,w0,w6,w2,w4],[w170,w1,w0,w6,w2,w13],[w170,w94,w1,w0,w6,w2],[w1,w22,w0,w32,w6,w13],[w62,w1,w22,w0,w6,w13],[w1,w22,w0,w6,w122,w13],[w168,w1,w22,w0,w6,w13],[w205,w1,w22,w0,w6,w4],[w110,w1,w14,w6,w2,w4],[w10,w110,w1,w6,w2,w4],[w39,w1,w7,w6,w2,w13],[w28,w8,w0,w7,w5,w4],[w34,w31,w0,w5,w6,w4],[w28,w1,w14,w7,w5,w4],[w9,w1,w7,w5,w6,w13],[w68,w1,w7,w6,w2,w13],[w1,w7,w6,w24,w37],[w207,w1,w7,w6,w2,w4],[w23,w1,w7,w6,w2,w13],[w21,w50,w7,w6,w4],[w1,w50,w7,w6,w2,w101],[w1,w7,w6,w2,w101],[w109,w1,w50,w7,w6,w2],[w21,w23,w26,w7,w6,w4],[w51,w21,w23,w7,w6,w4],[w1,w245,w7,w6,w2,w4],[w27,w21,w23,w7,w6,w4],[w28,w41,w0,w7,w6,w4],[w41,w9,w14,w7,w6,w4],[w10,w41,w9,w7,w6,w4],[w41,w9,w0,w26,w6,w4],[w41,w1,w7,w6,w2,w13],[w86,w1,w7,w6,w2,w13],[w34,w9,w0,w7,w6,w4],[w34,w9,w0,w6,w4],[w34,w1,w14,w6,w2,w4],[w16,w34,w1,w6,w2,w4],[w34,w1,w6,w2,w4,w12],[w10,w34,w1,w6,w2,w4],[w31,w1,w14,w7,w6,w4],[w28,w8,w0,w7,w6,w4],[w28,w8,w0,w7,w4],[w8,w9,w14,w7,w6,w4],[w16,w8,w9,w7,w6,w4],[w8,w9,w7,w6,w4,w12],[w10,w8,w9,w7,w6,w4],[w8,w1,w7,w6,w2,w13],[w21,w8,w7,w6,w4,w12],[w34,w0,w35,w6,w2,w4],[w34,w0,w46,w6,w2,w4],[w8,w14,w46,w6,w2,w4],[w16,w8,w46,w6,w2,w4],[w8,w46,w6,w2,w4,w12],[w10,w8,w46,w6,w2,w4],[w8,w0,w254,w46,w6,w2],[w160,w8,w0,w46,w6,w2],[w34,w31,w0,w7,w6,w4],[w34,w31,w0,w6,w4],[w34,w217,w0,w6,w2,w4],[w34,w8,w14,w6,w2,w4],[w16,w34,w8,w6,w2,w4],[w34,w8,w6,w2,w4,w12],[w10,w34,w8,w6,w2,w4],[w31,w8,w14,w7,w6,w4],[w16,w31,w8,w7,w6,w4],[w31,w8,w7,w6,w4,w12],[w10,w31,w8,w7,w6,w4],[w31,w8,w0,w26,w6,w4],[w8,w7,w6,w2,w13],[w16,w8,w26,w7,w2,w4],[w83,w8,w7,w6,w4,w12],[w38,w7,w6,w2,w13],[w38,w7,w6,w24,w4],[w28,w1,w14,w7,w6,w4],[w16,w28,w1,w7,w6,w4],[w28,w1,w7,w6,w4,w12],[w10,w28,w1,w7,w6,w4],[w28,w1,w0,w7,w4,w44],[w27,w28,w1,w0,w7,w4],[w9,w1,w0,w7,w6,w13],[w143,w9,w1,w14,w6,w4],[w9,w1,w14,w7,w6,w13],[w9,w1,w7,w6,w4,w13],[w9,w1,w7,w6,w13],[w124,w9,w1,w7,w6,w4],[w94,w9,w1,w14,w7,w6],[w9,w1,w7,w6,w4,w136],[w9,w1,w7,w6,w12,w44],[w9,w1,w7,w99,w6,w4],[w9,w1,w7,w98,w6,w4],[w10,w27,w9,w1,w7,w6],[w9,w1,w90,w7,w6,w4],[w126,w1,w7,w6,w2,w13],[w143,w94,w1,w7,w6,w2],[w21,w1,w7,w6,w4,w13],[w9,w1,w7,w6,w2,w13],[w21,w1,w7,w6,w13],[w235,w1,w7,w6,w2,w13],[w1,w411,w7,w6,w2,w13],[w310,w1,w7,w6,w2,w13],[w1,w250,w7,w6,w2,w13],[w1,w7,w32,w6,w13],[w62,w1,w7,w6,w13],[w1,w7,w6,w122,w2,w13],[w1,w7,w6,w122,w13],[w168,w1,w7,w6,w13],[w1,w414,w7,w6,w2,w4],[w62,w16,w1,w26,w7,w4],[w10,w1,w7,w6,w24],[w1,w26,w7,w6,w24,w4],[w51,w1,w7,w6,w24],[w92,w1,w7,w6,w4,w12],[w1,w118,w7,w6,w2,w12],[w1,w7,w6,w24,w44],[w21,w1,w7,w99,w6,w4],[w165,w1,w7,w6,w4],[w1,w26,w7,w98,w2,w4],[w333,w8,w0,w6,w2,w4],[w31,w8,w0,w64,w6,w4],[w19,w8,w14,w35,w2,w4],[w19,w31,w8,w14,w0,w4],[w27,w19,w31,w8,w0,w4],[w19,w8,w0,w2,w13],[w19,w8,w1,w0,w2,w13],[w19,w9,w1,w0,w6,w13],[w21,w3,w0,w50,w5,w101],[w21,w109,w3,w0,w50,w5],[w3,w1,w77,w6,w2,w13],[w3,w1,w35,w5,w2,w13],[w3,w8,w9,w0,w5,w13],[w1,w25,w0,w5,w2,w13],[w8,w22,w0,w5,w2,w13],[w8,w25,w0,w5,w2,w13],[w3,w8,w35,w5,w2,w13],[w3,w31,w8,w0,w6,w65],[w3,w31,w8,w0,w5,w13],[w79,w83,w3,w0,w35,w5],[w28,w3,w1,w0,w5,w13],[w3,w1,w77,w5,w2,w13],[w111,w1,w0,w6,w24],[w60,w1,w0,w6,w2,w13],[w21,w3,w0,w50,w6,w101]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 348 [18424243101057159163,6985099931240319744,4002375377102249932,15127591908010572334,18157163299510107407,6570959732399273187,1360335512922046735,8141434671990771201,8141434882597265183,17442407255033114848,4468667854334005120,17302690109710200879,18383412407708487618,18424435051030646768,17357700702839704321,12745456274788454209,18387936634420987077,10876526326731268083,17320578090957799215,3427503538840276928,14701437002603037439,794027696219361115,18089622363609297379,3474073039985852339,4559324041507770126,5908458639109063421,1131845876515278143,6192518988762647307,12839497533889687823,17347782553929579332,13587094045419309844,10307336528870895792,17343611802244342013,807071430727633700,805649070536277811,3702490005916348595,3702861261552628582,3688274311369864038,4561639750389265587,1023639848086274226,12917150784143690944,12746043752665315647,10307333252604213503,12983820599221534651,15128492813558428145,2959]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w21,w109,w3,w0,w50,w6],[w3,w1,w35,w6,w2,w13],[w3,w31,w1,w0,w6,w13],[w28,w3,w8,w14,w0,w4],[w16,w28,w3,w8,w0,w4],[w27,w28,w3,w8,w0,w4],[w28,w3,w8,w0,w4,w12],[w10,w28,w3,w8,w0,w4],[w3,w8,w9,w0,w6,w13],[w30,w8,w9,w0,w6,w4],[w8,w25,w0,w6,w2,w13],[w8,w152,w0,w6,w2,w4],[w83,w0,w35,w46,w6,w4],[w8,w0,w153,w46,w6,w2],[w79,w8,w0,w46,w6,w2],[w3,w8,w35,w6,w2,w13],[w83,w3,w35,w6,w4,w12],[w83,w3,w0,w153,w35,w6],[w79,w83,w3,w0,w35,w6],[w3,w31,w8,w0,w6,w13],[w339,w3,w8,w0,w6,w4],[w30,w31,w8,w0,w6,w4],[w9,w1,w114,w0,w6,w13],[w28,w3,w1,w0,w6,w13],[w3,w1,w150,w0,w6,w4],[w28,w3,w1,w0,w12,w44],[w28,w30,w1,w0,w6,w4],[w10,w27,w28,w3,w1,w0],[w9,w1,w0,w26,w6,w13],[w3,w233,w1,w0,w6,w13],[w215,w3,w1,w0,w6,w13],[w30,w9,w1,w14,w6,w4],[w16,w30,w9,w1,w6,w4],[w27,w30,w9,w1,w0,w6],[w3,w1,w0,w6,w154,w4],[w1,w114,w0,w6,w2,w13],[w3,w1,w0,w6,w154,w13],[w1,w387,w0,w6,w2,w13],[w3,w187,w1,w0,w6,w13],[w163,w3,w1,w0,w6,w13],[w3,w234,w1,w0,w6,w13],[w58,w1,w193,w6,w2],[w30,w1,w0,w6,w24],[w3,w1,w0,w6,w264,w4],[w3,w1,w0,w261,w6,w4],[w30,w187,w1,w0,w6,w4],[w1,w0,w403,w6,w2,w4],[w1,w90,w193,w6,w2,w4],[w1,w237,w90,w0,w2,w4],[w1,w0,w402,w6,w2,w4],[w1,w115,w193,w6,w2,w4],[w1,w237,w115,w0,w2,w4],[w10,w84,w3,w33,w5],[w3,w147,w1,w252,w5,w2],[w96,w3,w1,w252,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 59) (nx := stop_x_4) (decHints stop_P 96 [17351490788702244111,3427517220257083264,3438762335474315760,33213746872283637,4584944311935893135,17316315266656170163,5977225908089859906,17806989900722074719,17680925361224547153,8044258308808019732,7149011286820590586,7350771947810004534,14306579638518330907,2762]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 205 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w8,w22,w14,w0,w6,w2,w4],[w16,w8,w22,w0,w6,w2,w4],[w8,w22,w0,w6,w2,w4,w12],[w10,w8,w22,w0,w6,w2,w4],[w27,w8,w22,w0,w6,w2,w4],[w1,w0,w192,w6,w2,w4],[w87,w1,w14,w0,w6,w2,w4],[w67,w87,w1,w0,w6,w2,w4],[w10,w87,w1,w0,w6,w2,w4],[w87,w1,w0,w6,w2,w4,w44],[w27,w87,w1,w0,w6,w2,w4],[w1,w0,w46,w6,w2,w4],[w1,w25,w14,w0,w6,w2,w4],[w16,w1,w25,w0,w6,w2,w4],[w1,w25,w0,w6,w2,w4,w12],[w10,w1,w25,w0,w6,w2,w4],[w27,w1,w25,w0,w6,w2,w4],[w170,w1,w14,w0,w6,w2,w4],[w1,w22,w14,w0,w6,w2,w13],[w1,w22,w0,w6,w2,w4,w13],[w1,w22,w0,w6,w2,w13],[w124,w1,w22,w0,w6,w2,w4],[w94,w1,w22,w14,w0,w6,w2],[w1,w22,w14,w6,w2,w4,w12],[w10,w1,w22,w14,w6,w2,w4],[w1,w22,w14,w0,w32,w6,w4],[w58,w1,w22,w0,w6,w2,w4],[w58,w1,w22,w0,w6,w2],[w1,w22,w0,w6,w2,w4,w156],[w1,w22,w0,w6,w2,w4,w136],[w10,w16,w1,w22,w6,w2,w4],[w16,w1,w22,w0,w32,w6,w4],[w1,w22,w0,w32,w6,w4,w12],[w1,w22,w0,w6,w2,w12,w44],[w1,w22,w0,w99,w6,w2,w4],[w10,w1,w239,w0,w6,w2,w4],[w1,w22,w0,w98,w6,w2,w4],[w10,w1,w22,w0,w32,w6,w4],[w10,w27,w1,w22,w0,w6,w2],[w27,w1,w22,w0,w32,w6,w4],[w1,w22,w90,w0,w6,w2,w4],[w1,w22,w115,w0,w6,w2,w4],[w53,w96,w1,w0,w5,w2,w4],[w1,w50,w7,w5,w6,w2,w4],[w23,w1,w7,w6,w2,w4,w37],[w110,w1,w0,w6,w2,w4],[w39,w1,w14,w7,w6,w2,w4],[w10,w39,w1,w7,w6,w2,w4],[w8,w9,w0,w7,w5,w6,w4],[w8,w0,w46,w5,w6,w2,w4],[w34,w8,w0,w5,w6,w2,w4],[w31,w8,w0,w7,w5,w6,w4],[w8,w0,w72,w7,w6,w2,w4],[w68,w8,w0,w7,w6,w2,w4],[w8,w0,w26,w7,w5,w2,w4],[w28,w1,w0,w7,w5,w6,w4],[w9,w1,w14,w7,w5,w6,w4],[w10,w9,w1,w7,w5,w6,w4],[w9,w1,w0,w7,w6,w4,w37],[w1,w0,w7,w6,w2,w65],[w1,w7,w5,w6,w2,w13],[w68,w1,w14,w7,w6,w2,w4],[w1,w7,w6,w2,w12,w37],[w1,w7,w5,w6,w24,w4],[w10,w1,w72,w7,w6,w2,w4],[w10,w68,w1,w7,w6,w2,w4],[w148,w0,w7,w6,w2,w4],[w1,w0,w26,w48,w2,w4],[w1,w0,w7,w6,w201,w4],[w58,w1,w0,w7,w6,w2],[w1,w0,w251,w7,w6,w2,w4],[w177,w1,w7,w6,w2,w4],[w1,w7,w6,w2,w4,w138],[w55,w1,w26,w7,w6,w2,w4],[w1,w0,w50,w7,w6,w2,w4],[w23,w1,w14,w7,w6,w2,w4],[w67,w23,w1,w7,w6,w2,w4],[w10,w23,w1,w7,w6,w2,w4],[w1,w50,w7,w6,w2,w4],[w1,w7,w6,w2,w4,w135],[w23,w1,w26,w7,w6,w2,w4],[w51,w23,w1,w7,w6,w2,w4],[w23,w1,w7,w6,w2,w4,w44],[w27,w23,w1,w7,w6,w2,w4],[w41,w9,w0,w7,w6,w4],[w41,w1,w14,w7,w6,w2,w4],[w10,w41,w1,w7,w6,w2,w4],[w41,w1,w0,w26,w6,w2,w4],[w1,w0,w7,w417,w6,w2,w4],[w86,w1,w14,w7,w6,w2,w4],[w10,w86,w1,w7,w6,w2,w4],[w86,w1,w0,w26,w6,w2,w4],[w34,w1,w0,w7,w6,w2,w4],[w34,w1,w0,w6,w2,w4],[w31,w1,w0,w7,w6,w4],[w8,w9,w0,w7,w6,w4],[w8,w1,w14,w7,w6,w2,w4],[w16,w8,w1,w7,w6,w2,w4],[w8,w1,w7,w6,w2,w4,w12],[w10,w8,w1,w7,w6,w2,w4],[w8,w0,w7,w35,w6,w2,w4],[w8,w0,w7,w46,w6,w2,w4],[w8,w0,w46,w6,w2,w4],[w34,w8,w0,w7,w6,w2,w4],[w34,w8,w0,w6,w2,w4],[w31,w8,w0,w7,w6,w4],[w8,w14,w7,w6,w2,w4],[w16,w8,w7,w6,w2,w4],[w8,w7,w6,w2,w4,w12],[w10,w8,w7,w6,w2,w4],[w8,w0,w26,w7,w6,w2,w4],[w8,w0,w26,w6,w2,w4],[w8,w0,w7,w32,w6,w4],[w1,w191,w7,w6,w2,w4],[w1,w240,w7,w6,w2,w4],[w1,w0,w409,w7,w6,w2,w4],[w1,w0,w7,w6,w263,w4],[w38,w14,w7,w6,w2,w4],[w16,w38,w7,w6,w2,w4],[w38,w7,w6,w2,w4,w12],[w10,w38,w7,w6,w2,w4],[w38,w0,w26,w7,w6,w2,w4],[w38,w0,w7,w32,w6,w4],[w28,w1,w0,w7,w6,w4],[w9,w1,w14,w0,w7,w6,w4],[w9,w1,w14,w7,w6,w4],[w67,w9,w1,w0,w7,w6,w4],[w16,w9,w1,w7,w6,w4],[w9,w1,w7,w6,w4,w12],[w10,w9,w1,w0,w7,w6,w4],[w10,w9,w1,w7,w6,w4],[w9,w1,w0,w26,w7,w6,w4],[w51,w9,w1,w0,w7,w6,w4],[w9,w1,w0,w7,w6,w4,w44],[w27,w9,w1,w0,w7,w6,w4],[w49,w10,w1,w7,w6,w2],[w1,w0,w7,w6,w2,w13],[w16,w1,w14,w7,w2,w4],[w126,w1,w14,w7,w6,w2,w4],[w143,w1,w14,w7,w6,w2,w4],[w143,w1,w14,w6,w2,w4],[w1,w14,w7,w6,w2,w13],[w1,w7,w6,w2,w4,w13],[w1,w7,w6,w2,w13],[w124,w1,w7,w6,w2,w4],[w94,w1,w14,w7,w6,w2],[w1,w14,w7,w32,w6,w4],[w185,w0,w7,w6,w2,w4],[w1,w0,w7,w6,w262,w4],[w67,w16,w1,w7,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 205) (nx := stop_x_5) (decHints stop_P 1428 [6558485774408289281,6994091053994296321,2246658523345907718,15127666328971840579,2163423341317566480,1035846678839586063,1174911535031569344,1098914548676848742,338614105725399361,2247843700787852091,1145039240786145214,7786244571655295006,3343574404546102708,292853188615267948,12699377943134133083,7615832185421173715,3583792936222183444,17296268845320769803,18235000125228320656,140403438969098128,5540817461348324577,15199683218497934156,10023505215483792588,10922127091248994198,3745644625160901431,3684579957944663599,3766169481256153867,13005893308112746675,3963223610247221040,4183578194818310755,4819044355361753870,4497132932141847008,29587884445197869,3523664176357599539,4901605766656857747,650312775591211488,3693849188866327566,792849065554489824,3389819312580507209,12917461933518752833,16144311752787234304,6863273755283288817,4890980529295417136,17582593140485997316,12852995436280299670,3315598428429026304,7074873840049872916,6855306429289419254,17393266864564735493,1512170496811664387,14479864466220526916,52935991094153517,15051142036185997357,89974067331848434,15009612648829739196,15802087981711486988,3408666393389364960,17667413475699205107,13123446420570902897,2163802647695507456,17729337982602388726,1026825381805509542,12771945712177444143,15343965274462437556,13641133895252162291,1010703313575903734,37704723826346015,12680161553202608479,14337243498779032582,17297131068546091039,17357109290213630134,720135037373194106,17501027679339416512,6050778517347332038,4895418083929946543,689948737695432991,689578571165332368,816266868175532848,4964929827436925311,3675171437705820591,1022320430641331535,717003846147326976,3509680513339797316,3367747770744585,10511565222644364185,7574498280634684217,473406348698071808,43098696749482800,867946507717876019,4206143250864737387,7593966213567373545,4846774679146633534,3760549613538643504,3595053258676318692,6601381389989590046,10511627389741370203,6558841996054205241,16551958985630744606,4030727920572116737,13473869333808936063,12733449314243756447,874525175475990528,17756654301325869887,6618870468612357929,17349622810738212928,4825154551078237831,6968745055414956262,5089072333220767232,7225540270616735750,4662468608901005792,2181184002679836235,4557770317561218847,842001624059612176,11487111994443826267,4836377023125495651,13339152902965703747,849765944224453375,12914366122678237491,11054479554980290198,2158190352388321456,3715663352105767890,12871022325373047609,11055088834739868464,4332439710970612587,13978081650608705459,16357126671280764643,9184528152108160496,8646667054021063472,18100824520392641291,13766109098244256573,12959091143549856753,12915584610156624880,3720850646662061552,12912017628012032768,13668312628923547030,43077828830420880,17514094344415524383,11033260732871054295,10511563023479026432,10851817584602591241,1641]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w16,w1,w0,w26,w2,w4],[w1,w7,w6,w2,w4,w136],[w204,w1,w7,w6,w2,w4],[w16,w1,w26,w7,w6,w2,w4],[w16,w1,w26,w7,w2,w4],[w16,w1,w7,w32,w6,w4],[w10,w1,w7,w6,w2,w12],[w1,w0,w7,w6,w24,w4],[w1,w26,w7,w6,w2,w4,w12],[w1,w26,w6,w2,w4,w12],[w51,w1,w7,w6,w2,w12],[w1,w7,w32,w6,w4,w12],[w1,w7,w6,w2,w12,w44],[w1,w7,w99,w6,w2,w4],[w1,w7,w6,w24,w4,w12],[w1,w7,w6,w24,w4],[w10,w76,w1,w7,w6,w2,w4],[w1,w7,w98,w6,w2,w4],[w10,w1,w26,w7,w6,w2,w4],[w10,w1,w26,w6,w2,w4],[w10,w1,w7,w32,w6,w4],[w10,w27,w1,w7,w6,w2],[w1,w0,w26,w7,w32,w6,w4],[w1,w0,w26,w32,w6,w4],[w188,w0,w7,w6,w2,w4],[w1,w0,w7,w6,w268,w4],[w92,w1,w0,w7,w6,w4],[w189,w0,w7,w6,w2,w4],[w1,w90,w7,w6,w2,w4],[w211,w1,w7,w6,w2,w4],[w1,w0,w118,w7,w6,w2,w4],[w1,w0,w118,w6,w2,w4],[w1,w0,w7,w6,w269,w4],[w1,w0,w412,w7,w6,w2,w4],[w10,w60,w1,w7,w5,w2,w4],[w10,w3,w41,w9,w7,w5,w4],[w51,w3,w41,w9,w0,w5,w4],[w10,w1,w25,w7,w5,w2,w4],[w51,w1,w25,w0,w5,w2,w4],[w10,w3,w1,w46,w5,w2,w4],[w10,w110,w3,w1,w5,w2,w4],[w3,w368,w1,w0,w5,w2,w4],[w58,w3,w9,w1,w0,w5],[w3,w1,w0,w7,w6,w2,w65],[w328,w3,w1,w0,w2,w4],[w10,w3,w1,w7,w5,w24],[w88,w1,w7,w5,w24,w4],[w51,w3,w1,w7,w5,w24],[w3,w1,w7,w5,w24,w37],[w207,w3,w1,w7,w5,w2,w4],[w311,w3,w1,w0,w2,w4],[w3,w1,w0,w72,w256,w2,w4],[w58,w19,w3,w1,w0,w2],[w58,w21,w3,w1,w0,w5],[w3,w1,w0,w5,w440,w4],[w1,w25,w0,w5,w2,w4,w137],[w3,w367,w1,w0,w5,w2,w4],[w141,w1,w25,w0,w5,w2,w4],[w10,w3,w1,w236,w5,w2,w4],[w40,w1,w25,w5,w2,w4,w12],[w10,w40,w1,w25,w5,w2,w4],[w8,w0,w64,w6,w2,w4],[w1,w14,w64,w6,w2,w4],[w16,w1,w64,w6,w2,w4],[w1,w0,w64,w32,w6,w4],[w62,w1,w0,w64,w6,w4],[w19,w8,w0,w35,w6,w2,w4],[w19,w31,w8,w0,w6,w4],[w19,w8,w14,w0,w2,w4],[w27,w19,w8,w0,w2,w4],[w19,w1,w0,w6,w2,w13],[w19,w1,w0,w6,w24,w4],[w178,w1,w0,w6,w2,w4],[w42,w60,w1,w0,w6,w2,w4],[w60,w1,w0,w6,w2,w4,w37],[w21,w3,w0,w50,w5,w4],[w3,w1,w0,w50,w5,w2,w101],[w109,w3,w1,w0,w50,w5,w2],[w3,w1,w14,w77,w6,w2,w4],[w10,w3,w1,w77,w6,w2,w4],[w182,w1,w0,w6,w2,w4],[w3,w39,w1,w0,w6,w2,w13],[w219,w3,w1,w0,w6,w2,w4],[w30,w39,w1,w0,w6,w2,w4],[w3,w183,w1,w0,w6,w2,w4],[w3,w1,w14,w35,w5,w2,w4],[w28,w3,w8,w0,w5,w4],[w3,w8,w9,w14,w0,w5,w4],[w16,w3,w8,w9,w0,w5,w4],[w27,w3,w8,w9,w0,w5,w4],[w3,w8,w1,w0,w5,w2,w13],[w27,w21,w3,w8,w0,w5,w4],[w21,w3,w0,w35,w5,w4],[w8,w25,w14,w0,w5,w2,w4],[w16,w8,w25,w0,w5,w2,w4],[w27,w8,w25,w0,w5,w2,w4],[w3,w8,w14,w35,w5,w2,w4],[w16,w3,w8,w35,w5,w2,w4],[w3,w31,w8,w63,w0,w6,w4],[w36,w3,w31,w8,w0,w6,w4],[w3,w31,w8,w14,w0,w5,w4],[w16,w3,w31,w8,w0,w5,w4],[w102,w3,w31,w8,w0,w6,w4],[w27,w3,w31,w8,w0,w5,w4],[w3,w8,w0,w6,w2,w65],[w3,w8,w0,w5,w2,w13],[w27,w83,w3,w8,w0,w5,w4],[w83,w3,w0,w35,w5,w4],[w79,w3,w8,w0,w35,w5,w2],[w79,w3,w8,w0,w5,w2],[w38,w3,w0,w5,w2,w13],[w38,w3,w0,w5,w24,w4],[w28,w3,w1,w14,w0,w5,w4],[w16,w28,w3,w1,w0,w5,w4],[w27,w28,w3,w1,w0,w5,w4],[w47,w9,w1,w0,w6,w4],[w80,w3,w9,w1,w0,w6,w4],[w71,w9,w1,w0,w6,w4],[w3,w9,w1,w0,w6,w4,w100],[w3,w9,w1,w0,w5,w6,w13],[w3,w9,w1,w0,w5,w13],[w10,w16,w3,w9,w1,w5,w4],[w3,w9,w1,w0,w6,w12,w37],[w30,w9,w1,w0,w5,w6,w4],[w3,w9,w1,w0,w5,w98,w4],[w20,w1,w0,w6,w2,w65],[w179,w3,w1,w0,w6,w2,w65],[w3,w1,w0,w32,w6,w65],[w62,w3,w1,w0,w6,w65],[w21,w47,w1,w0,w6,w4],[w80,w21,w3,w1,w0,w6,w4],[w21,w71,w1,w0,w6,w4],[w21,w3,w1,w0,w6,w4,w100],[w1,w22,w0,w5,w6,w2,w13],[w95,w3,w1,w0,w6,w2,w13],[w38,w3,w1,w0,w5,w2,w13],[w3,w1,w0,w5,w32,w13],[w3,w1,w22,w0,w5,w2,w13],[w53,w3,w1,w0,w5,w2,w13],[w3,w1,w7,w5,w2,w13],[w3,w1,w0,w6,w2,w13],[w19,w3,w1,w0,w2,w13],[w3,w39,w1,w0,w5,w2,w13],[w95,w3,w1,w0,w5,w2,w13],[w111,w1,w0,w6,w2,w12],[w3,w1,w0,w6,w24,w37],[w165,w3,w1,w0,w5,w4],[w1,w0,w246,w6,w2,w4],[w3,w1,w0,w118,w6,w2,w4],[w3,w1,w0,w195,w6,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 205) (nx := stop_x_5) (decHints stop_P 1256 [13294401346790101350,810142432520375792,3459661934855663619,7356614117885535774,7739035628739624377,11365274279076271072,3523559963533527307,16169295075672787790,7154895316756674225,12733558572335949299,3694161132371489840,16433129565098030762,3797065832971789104,9172701103579676287,3696048145532191551,7202157699566415883,4930937599808507659,3459665923897160459,2178650673969600499,7149013485155975936,6788616801391870726,16152150034378449739,3696130511512751095,17523563453315313279,811508038250476393,3872889021414977539,16376396385939030030,262022017805661249,16112487424394808112,796632128312097200,4954224448999665843,10512258547842302131,11027992067813645744,7124853738421065984,64857111437685216,3675050210094145643,793676835308234347,862422495322485728,10605987644594905102,13555566288202369289,12891892392072221494,1038417266697175216,8630689899413737,10583471914348548921,17512539153777660384,13142069909900026961,7071608502923703136,3683490664771948067,7071550956783067904,3683490665308818979,8697773744238572322,13142403243822084658,1015013817167427168,13303370877253140484,18248075722900082960,1024024878484175115,16398504259541459814,807001729218424832,797386731297125811,9939972392480870543,13789946247663247436,651052491114740667,3512631308852476307,10597251619690574739,868614663550746851,17540380600931924387,7133735004344890134,1228972761103217408,3971665703823479571,2161922299942484510,11093364211374384657,1128711423719850563,544945510663848209,11141888933396810096,5899446140351418363,6582905882294988832,13970391148674424576,1998696346395851708,17996279361083863293,14060328056681346333,7124870580024619709,5899434867520397792,4233114307833282724,7286257677862383793,17363053098708803807,1184179295994213661,4120994121795900305,17397192300949741043,4120995221322021291,193900172650012419,13528605133068180318,1953262491448446449,6918624120816058291,950202407810106928,1004385983630982047,16984775405954579228,12758698937095207776,16355028448712569008,13816957412654827455,12159100805076467634,12818215481292966781,814041271508349112,13885495663358315315,821356125679925564,16192142020261961998,16190739732154595504,12736102505431506419,12888223786426694463,12901647579757920177,15218278535573517104,4436960092209787699,18101087640576046051,3110388511841137659,16361193941145465595,10030403620389663808,5418717614184658739,16162066527203406863,1022570222416965811,13056]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w1,w0,w195,w6,w2,w4],[w27,w92,w3,w1,w0,w5,w4],[w60,w1,w14,w0,w6,w2,w4],[w67,w60,w1,w0,w6,w2,w4],[w10,w60,w1,w0,w6,w2,w4],[w60,w1,w0,w6,w2,w4,w44],[w27,w60,w1,w0,w6,w2,w4],[w21,w3,w0,w50,w6,w4],[w3,w1,w0,w50,w6,w2,w101],[w3,w1,w0,w6,w2,w101],[w109,w3,w1,w0,w50,w6,w2],[w23,w3,w1,w0,w6,w2,w13],[w23,w30,w1,w0,w6,w2,w4],[w3,w1,w0,w245,w6,w2,w4],[w21,w3,w0,w35,w6,w4],[w3,w1,w14,w35,w6,w2,w4],[w10,w3,w1,w35,w6,w2,w4],[w79,w3,w1,w0,w6,w2],[w3,w31,w1,w14,w0,w6,w4],[w28,w3,w8,w0,w6,w4],[w28,w3,w8,w0,w4],[w3,w8,w9,w14,w0,w6,w4],[w16,w3,w8,w9,w0,w6,w4],[w3,w8,w9,w0,w6,w4,w12],[w10,w3,w8,w9,w0,w6,w4],[w27,w3,w8,w9,w0,w6,w4],[w3,w8,w1,w0,w6,w2,w13],[w218,w3,w1,w0,w6,w2,w4],[w30,w8,w1,w0,w6,w2,w4],[w3,w232,w1,w0,w6,w2,w4],[w8,w25,w14,w0,w6,w2,w4],[w16,w8,w25,w0,w6,w2,w4],[w8,w25,w0,w6,w2,w4,w12],[w10,w8,w25,w0,w6,w2,w4],[w27,w8,w25,w0,w6,w2,w4],[w8,w0,w35,w46,w6,w2,w4],[w3,w8,w14,w35,w6,w2,w4],[w16,w3,w8,w35,w6,w2,w4],[w3,w8,w35,w6,w2,w4,w12],[w10,w3,w8,w35,w6,w2,w4],[w3,w8,w0,w153,w35,w6,w2],[w79,w3,w8,w0,w35,w6,w2],[w79,w3,w8,w0,w6,w2],[w182,w8,w0,w6,w2,w4],[w3,w31,w8,w14,w0,w6,w4],[w16,w3,w31,w8,w0,w6,w4],[w3,w31,w8,w0,w6,w4,w12],[w10,w3,w31,w8,w0,w6,w4],[w27,w3,w31,w8,w0,w6,w4],[w3,w8,w0,w6,w2,w13],[w218,w3,w8,w0,w6,w2,w4],[w30,w8,w0,w6,w2,w4],[w3,w8,w232,w0,w6,w2,w4],[w38,w3,w0,w6,w2,w13],[w38,w3,w0,w6,w24,w4],[w38,w30,w0,w6,w2,w4],[w9,w1,w114,w14,w0,w6,w4],[w67,w9,w1,w114,w0,w6,w4],[w28,w3,w1,w14,w0,w6,w4],[w16,w28,w3,w1,w0,w6,w4],[w28,w3,w1,w0,w6,w4,w12],[w10,w28,w3,w1,w0,w6,w4],[w28,w3,w1,w0,w4,w44],[w27,w28,w3,w1,w0,w6,w4],[w27,w28,w3,w1,w0,w4],[w9,w1,w14,w0,w26,w6,w4],[w3,w9,w1,w14,w0,w6,w13],[w3,w9,w1,w0,w6,w4,w13],[w3,w9,w1,w0,w6,w13],[w124,w3,w9,w1,w0,w6,w4],[w94,w3,w9,w1,w14,w0,w6],[w3,w9,w1,w14,w6,w4,w12],[w10,w3,w9,w1,w14,w6,w4],[w58,w3,w9,w1,w0,w6,w4],[w58,w3,w9,w1,w0,w6],[w3,w9,w1,w0,w6,w4,w156],[w3,w9,w1,w0,w6,w4,w136],[w10,w16,w3,w9,w1,w6,w4],[w3,w9,w1,w0,w6,w12,w44],[w3,w9,w1,w0,w99,w6,w4],[w10,w30,w9,w1,w0,w6,w4],[w30,w9,w1,w0,w6,w4],[w3,w9,w1,w0,w98,w6,w4],[w10,w27,w3,w9,w1,w0,w6],[w3,w9,w1,w90,w0,w6,w4],[w3,w9,w1,w115,w0,w6,w4],[w49,w30,w1,w0,w6,w2],[w126,w1,w0,w26,w6,w2,w4],[w1,w0,w26,w6,w2,w13],[w94,w1,w0,w26,w6,w2],[w126,w3,w1,w0,w6,w2,w13],[w21,w3,w1,w0,w6,w4,w13],[w3,w9,w1,w0,w6,w2,w13],[w21,w3,w1,w0,w6,w13],[w3,w235,w1,w0,w6,w2,w13],[w3,w1,w0,w32,w6,w13],[w62,w3,w1,w0,w6,w13],[w3,w1,w0,w6,w122,w2,w13],[w3,w1,w0,w6,w122,w13],[w168,w3,w1,w0,w6,w13],[w327,w3,w1,w0,w2,w4],[w30,w1,w14,w6,w2,w4],[w58,w21,w3,w1,w0,w6,w4],[w58,w106,w1,w0,w6,w2],[w58,w20,w1,w0,w6,w2],[w58,w21,w3,w1,w0,w6],[w21,w3,w1,w0,w6,w4,w156],[w16,w30,w1,w6,w2,w4],[w30,w1,w0,w6,w2,w12],[w10,w3,w1,w0,w6,w24],[w92,w3,w1,w0,w6,w4,w12],[w205,w3,w1,w0,w6,w4],[w3,w1,w0,w6,w24,w44],[w21,w3,w1,w0,w99,w6,w4],[w165,w3,w1,w0,w6,w4],[w30,w76,w1,w0,w6,w2,w4],[w221,w30,w1,w0,w6,w2,w4],[w21,w30,w1,w0,w6,w4],[w30,w1,w0,w32,w6,w4],[w62,w30,w1,w0,w6,w4],[w27,w30,w1,w0,w6,w2],[w161,w30,w1,w0,w6,w2],[w10,w1,w190,w0,w6,w2,w4],[w27,w92,w3,w1,w0,w6,w4],[w292,w3,w1,w0,w32,w6],[w356,w1,w0,w32,w6,w4],[w106,w1,w90,w0,w6,w2,w4],[w3,w1,w90,w7,w6,w2,w4],[w106,w1,w115,w0,w6,w2,w4],[w19,w3,w1,w0,w24,w37],[w19,w3,w1,w0,w24,w157],[w10,w19,w3,w1,w0,w24],[w1,w25,w0,w5,w2,w61,w12],[w21,w3,w0,w253,w5,w4],[w21,w3,w149,w0,w5,w11,w4],[w335,w3,w1,w0,w5,w2,w4],[w10,w3,w1,w33,w5,w24],[w84,w3,w0,w33,w5,w4],[w84,w3,w33,w5,w4,w12],[w30,w60,w1,w0,w5,w2,w4],[w88,w1,w25,w0,w5,w2,w4],[w30,w1,w25,w0,w5,w2,w4],[w3,w1,w152,w0,w5,w2,w4],[w10,w1,w25,w46,w5,w2,w4],[w160,w1,w25,w0,w5,w2,w4],[w160,w1,w25,w0,w5,w2],[w1,w25,w0,w5,w2,w4,w445],[w282,w1,w25,w0,w5,w2,w4],[w174,w1,w25,w5,w2,w4,w12],[w10,w174,w1,w25,w5,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 205) (nx := stop_x_5) (decHints stop_P 1194 [1239467363557677329,409899363432845465,50349227368907780,6994284822215470859,13327263957251649542,6875646410543284467,11823625656753413680,797968132727604980,3508761669510640692,3096638682850528,17347038270748059147,16385048944479105832,13127819123505378914,411429418620181252,16858575173488489200,13136924826349321147,6775636720833207819,17820622746742030911,5737561735263355270,10517364985954578192,5739643600892130736,18126836711743021558,53937621128378664,3750173651942453259,5083305574368500,12613531354710192907,10805380728583390960,13183236016880286656,17888258119244451007,13285358552453517123,807534139880633136,13897975357282507764,16123151037853351747,3895110873386267840,16145719132564814863,17796265757707403408,9724520546202258160,2277409310211568832,17820650198515302153,16359318169069178630,812605044622825201,1153846138062889875,4115794519160320833,3678034282111240990,6887124506145717243,9178444918008340026,4688496815727906306,2176380123815883843,289835968573233972,13073925475297706075,6609939500863589300,14924077179791110623,1005623983950102274,1004554218372795228,17634887454235249500,5425462043413819456,12948094553335848891,17632924805729923083,4556250788311014413,16479127656467395773,14919479776636574449,2158825556918534067,1079588462838872903,5545460986912226191,11527809852927406559,13494595700754001843,6983875807865106378,11979475844998887099,1132005048230130127,12973481843558665030,7417679845971471604,1200208690259715535,9154158841816358390,1449653583351431099,49766856012350257,4412842311849475067,1051714616936315187,11044139761476963179,10304443202069794458,13772534539201014518,18097748022988354016,16194857058224245518,17948830167559531762,2179038064977840972,16071955297529280047,17434756917522117761,17346844957796464947,17640421883120399331,16071993240073230365,17344274824896394881,6803134284784964381,3716527357107834425,9358307822771314233,2176983965400194615,1012014740327752550,7175935566266020582,3331978586966782179,4675596657381925643,4021466217313252067,7053734286979184142,9194131556413104950,5634200500257689551,2806837036931298319,17315831163516832563,338647385412446237,1009666148613974798,3509223315150352563,77737719440127041,6967263117026476304,3509627028424559428,12746043674280735923,3500241439056170224,1084867362139725598,862190783995962220,13020808252030513891,1022514756721909296,689578717711895371,17422208113927260430,9358251595724216349,13106346956959112991,7197729347025991860,1027911863832044515,12746913309215040102,7485089096120376561,1974418992834602635,16574942192079693339,10043033793515120822,17522971578633598491,4327749300714668064,2022076014876396390,1074005424]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w1,w25,w0,w5,w2,w279,w12],[w1,w25,w395,w0,w5,w2,w4],[w330,w1,w25,w0,w5,w2,w4],[w1,w25,w152,w0,w5,w2,w4],[w10,w222,w3,w1,w5,w2,w4],[w341,w3,w1,w0,w5,w2,w4],[w299,w3,w1,w0,w5,w4],[w3,w1,w0,w5,w438,w4],[w84,w95,w3,w0,w5,w4],[w3,w181,w9,w1,w0,w5,w4],[w3,w147,w9,w1,w0,w5,w4],[w96,w3,w9,w1,w0,w5,w4],[w47,w1,w0,w26,w2,w4],[w125,w3,w1,w0,w26,w2,w4],[w125,w3,w1,w0,w2,w4],[w1,w0,w408,w26,w11,w2,w4],[w125,w1,w0,w26,w11,w2,w4],[w125,w1,w0,w26,w2,w4],[w3,w360,w1,w0,w2,w4],[w125,w173,w3,w1,w0,w2,w4],[w47,w71,w1,w0,w2,w4],[w329,w3,w1,w0,w5,w2,w4],[w331,w47,w3,w1,w5,w2,w4],[w309,w3,w1,w0,w5,w2,w4],[w47,w1,w0,w415,w5,w2,w4],[w3,w1,w0,w5,w441,w4],[w21,w3,w181,w1,w0,w5,w4],[w71,w97,w1,w0,w2,w4],[w3,w147,w129,w1,w0,w5,w2],[w10,w36,w3,w1,w5,w24],[w84,w176,w3,w0,w5,w4],[w3,w30,w1,w0,w5,w24],[w3,w1,w0,w5,w70,w24],[w10,w84,w3,w1,w0,w5],[w111,w3,w1,w0,w5,w24],[w84,w3,w1,w0,w5,w37],[w30,w1,w190,w0,w5,w2,w4],[w21,w96,w3,w1,w0,w5,w4],[w96,w3,w129,w1,w0,w5,w2],[w324,w96,w3,w1,w0,w5,w2],[w96,w3,w1,w0,w5,w434,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 205) (nx := stop_x_5) (decHints stop_P 210 [148354929341240320,7376334216305182555,12803986630000009335,12761994198503538177,7121570311269343515,7353939375193679377,16573280033251706471,3684827824891230914,627097778487763558,9003593828084629088,2536201854415680051,2171595013382894051,13310588926227800611,7040931406802957921,3634179649243588235,10023758344180790451,10034288317379441679,1953170854020586267,3259578987580177]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 491 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w8,w22,w0,w6,w2,w4],[w87,w1,w0,w6,w2,w4],[w1,w25,w0,w6,w2,w4],[w1,w22,w14,w0,w6,w2,w4],[w1,w22,w0,w6,w48,w2,w4],[w67,w1,w22,w0,w6,w2,w4],[w16,w1,w22,w0,w6,w2,w4],[w1,w22,w0,w6,w2,w4,w12],[w10,w1,w22,w0,w6,w2,w4],[w1,w22,w0,w32,w6,w4],[w1,w22,w0,w6,w2,w4,w44],[w27,w1,w22,w0,w6,w2,w4],[w10,w87,w3,w1,w0,w5,w2,w4],[w10,w3,w1,w239,w0,w5,w2,w4],[w3,w1,w0,w191,w5,w2,w4],[w53,w47,w1,w0,w5,w2,w4],[w80,w53,w3,w1,w0,w5,w2,w4],[w53,w3,w1,w0,w5,w2,w4,w100],[w140,w53,w3,w1,w0,w5,w2,w4],[w53,w3,w1,w0,w5,w2,w12,w37],[w93,w53,w3,w1,w0,w5,w2,w4],[w53,w3,w1,w0,w5,w70,w2,w4],[w1,w0,w7,w5,w132,w2,w4],[w23,w40,w1,w7,w5,w2,w4],[w40,w9,w1,w0,w7,w5,w4],[w55,w1,w7,w5,w6,w2,w4],[w23,w1,w7,w5,w6,w2,w4],[w39,w1,w0,w7,w6,w2,w4],[w15,w1,w0,w7,w6,w2,w4],[w8,w1,w0,w7,w5,w6,w2,w4],[w8,w0,w7,w5,w6,w2,w4],[w38,w0,w7,w5,w6,w2,w4],[w9,w1,w0,w7,w5,w6,w4],[w1,w63,w0,w7,w6,w2,w4],[w1,w0,w7,w6,w11,w2,w4],[w42,w1,w0,w7,w6,w2,w4],[w36,w1,w0,w7,w6,w2,w4],[w1,w14,w7,w5,w6,w2,w4],[w16,w1,w7,w5,w6,w2,w4],[w1,w7,w5,w6,w2,w4,w12],[w10,w1,w7,w5,w6,w2,w4],[w1,w0,w72,w7,w6,w2,w4],[w1,w0,w7,w6,w48,w2,w4],[w45,w1,w0,w7,w6,w2,w4],[w68,w1,w0,w7,w6,w2,w4],[w1,w0,w26,w7,w5,w6,w2,w4],[w1,w0,w26,w7,w5,w2,w4],[w1,w0,w7,w6,w2,w4,w37],[w102,w1,w0,w7,w6,w2,w4],[w1,w0,w7,w5,w32,w6,w4],[w55,w1,w0,w7,w6,w2,w4],[w55,w1,w7,w6,w2,w4],[w23,w1,w0,w7,w6,w2,w4],[w23,w1,w7,w6,w2,w4],[w41,w1,w0,w7,w6,w2,w4],[w86,w1,w0,w7,w6,w2,w4],[w8,w1,w0,w7,w6,w2,w4],[w8,w0,w7,w6,w2,w4],[w169,w1,w0,w7,w6,w2,w4],[w38,w0,w7,w6,w2,w4],[w9,w1,w0,w7,w6,w4],[w49,w1,w0,w7,w6,w2,w4],[w1,w14,w0,w7,w6,w2,w4],[w1,w14,w7,w6,w2,w4],[w67,w1,w0,w7,w6,w2,w4],[w16,w1,w0,w7,w6,w2,w4],[w16,w1,w7,w6,w2,w4],[w1,w0,w7,w6,w2,w4,w12],[w1,w7,w6,w2,w4,w12],[w10,w1,w0,w7,w6,w2,w4],[w10,w1,w7,w6,w2,w4],[w1,w0,w26,w7,w6,w2,w4],[w1,w0,w26,w6,w2,w4],[w1,w0,w7,w6,w2,w4,w139],[w51,w1,w0,w7,w6,w2,w4],[w1,w0,w7,w32,w6,w4],[w1,w0,w7,w6,w2,w4,w44],[w27,w1,w0,w7,w6,w2,w4],[w3,w1,w7,w5,w2,w4,w138],[w60,w1,w0,w7,w5,w2,w4],[w10,w23,w3,w1,w7,w5,w2,w4],[w3,w1,w7,w5,w2,w4,w135],[w51,w23,w3,w1,w7,w5,w2,w4],[w23,w3,w1,w7,w5,w2,w4,w37],[w3,w41,w9,w0,w7,w5,w4],[w10,w3,w41,w1,w7,w5,w2,w4],[w51,w3,w41,w1,w0,w5,w2,w4],[w3,w41,w9,w0,w5,w4],[w10,w86,w3,w1,w7,w5,w2,w4],[w51,w86,w3,w1,w0,w5,w2,w4],[w1,w25,w0,w7,w5,w2,w4],[w3,w1,w0,w46,w5,w2,w4],[w110,w3,w1,w0,w5,w2,w4],[w10,w3,w39,w1,w7,w5,w2,w4],[w51,w3,w39,w1,w0,w5,w2,w4],[w3,w9,w1,w7,w5,w4,w12],[w10,w3,w9,w1,w0,w7,w5,w4],[w10,w3,w9,w1,w7,w5,w4],[w3,w9,w1,w0,w5,w48,w4],[w45,w3,w9,w1,w0,w5,w4],[w3,w9,w1,w0,w5,w4,w139],[w51,w3,w9,w1,w0,w7,w5,w4],[w51,w3,w9,w1,w0,w5,w4],[w3,w9,w1,w0,w7,w5,w4,w37],[w49,w10,w3,w1,w7,w5,w2],[w3,w1,w0,w7,w5,w2,w65],[w3,w1,w63,w0,w48,w2,w4],[w47,w1,w0,w7,w5,w2,w4],[w97,w1,w0,w7,w5,w2,w4],[w10,w36,w3,w1,w7,w5,w2,w4],[w45,w36,w3,w1,w0,w2,w4],[w88,w1,w0,w7,w5,w2,w4],[w10,w3,w1,w7,w5,w2,w12],[w3,w1,w0,w7,w5,w24,w4],[w88,w1,w7,w5,w2,w4,w12],[w51,w3,w1,w7,w5,w2,w12],[w3,w1,w7,w5,w2,w12,w37],[w3,w1,w7,w5,w24,w4,w12],[w3,w1,w7,w5,w24,w4],[w3,w1,w0,w7,w5,w70,w2,w4],[w10,w3,w76,w1,w7,w5,w2,w4],[w10,w3,w1,w72,w7,w5,w2,w4],[w10,w68,w3,w1,w7,w5,w2,w4],[w3,w1,w0,w72,w48,w2,w4],[w51,w3,w1,w0,w72,w5,w2,w4],[w3,w148,w0,w7,w5,w2,w4],[w3,w1,w0,w7,w5,w201,w4],[w58,w3,w1,w0,w7,w5,w2],[w3,w148,w0,w5,w2,w4],[w21,w3,w1,w0,w5,w48,w4],[w58,w3,w1,w0,w5,w2],[w45,w68,w3,w1,w0,w2,w4],[w21,w45,w3,w1,w0,w5,w4],[w51,w68,w3,w1,w0,w5,w2,w4],[w3,w188,w0,w7,w5,w2,w4],[w3,w1,w0,w7,w5,w268,w4],[w21,w3,w1,w0,w5,w4,w139],[w3,w188,w0,w5,w2,w4],[w3,w1,w0,w7,w5,w256,w2,w4],[w3,w1,w0,w251,w7,w5,w2,w4],[w228,w1,w0,w7,w5,w2,w4],[w3,w1,w0,w416,w5,w2,w4],[w3,w1,w0,w413,w5,w2,w4],[w21,w180,w3,w0,w5,w4],[w3,w9,w1,w0,w5,w132,w4],[w21,w3,w1,w0,w5,w132,w4],[w3,w185,w0,w5,w2,w4],[w67,w3,w9,w1,w0,w5,w4],[w3,w39,w1,w0,w5,w2,w4,w137],[w3,w9,w1,w0,w5,w4,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 491) (nx := stop_x_6) (decHints stop_P 4701 [135528006039765249,11742791606615281681,13555276541059875296,16171882966998281280,1134362083704492274,297509437717749617,2163068105130032158,16172690208583115009,4570147508375784976,13970245277139082766,16999714223400862731,1207247140406890512,932791644771582704,17583094940400643086,4963808121461940208,18397099973191059142,6989874721313974285,1589788674957473377,7405824942365130982,3415492547508397568,1010707240803693297,463508747529019756,7850886858086955884,7845816882912740148,1156981341438160236,1058598804788348673,7651446742859384379,6874396176443995918,5048287034119001841,16492450601130528782,17358109116709536000,7365061209421307652,1181134301624819820,3405847518592974849,5045073576667301581,5192441529154871086,17662911460226502446,16147953280603134221,345616414486609935,5713826538891202398,14173356046324290032,7783034259703027190,208410998620819472,7011896120965075052,16077365528574215788,4281862232753308304,7409248292784113348,1028720925526477967,17430215870627335455,3334568323440795395,1297076430893555954,1403014083268239378,7026039014748455253,2316298153905129334,5769588586209157638,7382040113133716485,2315419167659057778,16163461947377864718,2163200253520380593,661471753003204694,7595514307853488176,1216130532820377634,1225031933441737041,3347459710998883845,1012113953070005762,751942838420244231,5787425551487282693,78284609541108192,10020534530809585852,1225049927722534145,648820918357975120,1225044911776083312,4539647164186710096,50717234335593458,2276874379075804816,833412329335288087,5842671413708428976,4085584450924992814,5877506137562421427,4294541481291258037,18282556592295030789,3409312969338323176,13506061536246562899,1624499342406105266,10035132675862370481,8698906713083151620,17777748919693315102,1835102049949480837,8531230594885446033,1301860763725932839,11036360205818857237,16646799862297279344,5292859546674859697,8753158791997493625,1657737002559803703,8522943578598110487,10914881145297332497,907778721565450514,33529139755184025,2464869356186197817,1051231434678274969,8748087247492305120,10923365880847633305,10055186957086232215,4634458150628747008,6721481221957972852,8100558463029883367,17602160830600970355,17536185176809550945,4837484629016503238,801135178491311284,16768360538992310451,8032129797728531824,1474563871158439548,8100119162800438705,16686091046145251247,1290019581346681297,266758513114978681,382892208777813319,8361337712624431191,10914676804203018569,14371079910625343383,5146277864834535033,17358859124788893302,8579776682823218996,16130617021511204281,1659420373029353104,8181758680733217177,2814229865847503025,8579910831705549598,1319433617616087825,5787243568536222097,8751612225429498180,2205259237227958649,536966914904899733,13362307295306739797,13216732360708133240,15780731203609507700,10378985960857702476,15784727136942227486,16157667076211586249,5787372446246737072,2163139620609852933,7214210896856371217,10012311568157512009,3314930881794405856,13133024731738373637,5621736518461808710,769843962562302213,94875015287171886,17867732474040098309,13839915145551021831,2158033552531340811,5836686972650119265,17501068476253491936,4863733794899228455,16162116450390884832,3316344778317160534,17295245359127528454,17726286532699021399,5788548339690417945,4641854419038570753,8072466975912121056,16173236310024648319,15777128743853031568,7710227493516410960,1158850418664595520,1010564437049888789,17978088582426366175,846696211770441895,16932727415795402736,860203332964326896,958992598764150528,792664255937247502,17779507172182036489,795731348191731515,11339797021498004720,12724561666521489163,10600900679906102022,16073372430308866304,6849416141489576753,16163665426255997710,5858718026407348625,10830024393607931157,1006157150872528886,1630098142009451673,13134197911302641302,11065589525330725702,376899853223226260,411428847479357536,5405236405335341183,5770615187191431232,361701187675685201,17765001046279962382,13781418410575356936,17602248105196647958,18260976344809369,23327514651000900,30235471642644497,7712049399877364548,909567749582554219,10127485676736715020,368722020027052151,1799603219510711449,10914873467002917049,17351155025001365534,13766546703962278953,17343561459533680116,17349755533582444813,15100456044551157021,18068278496447213713,17779014610609726749,840218144145009593,2264021718560464651,12181657247236878524,7740466262050576057,16976643085014765579,17336953367552270009,10579747721019045065,11357963332054911481,16646799621245973259,8737116358557200384,17946405700787140452,8753160915026278168,8099548530197483415,10921368397456674416,17759779529333209456,647883375849357223,13175577538435346614,15815972938240139110,17345450676886401207,7752588081738332516,12746440804096458169,13202138773809270374,16470212999671933814,11055047634896975536,13203154931508934507,4809690420059858835,16793347922744803139,11475299420435550431,15311595843685418239,17632723343566893941,3764605629890425672,7131306795159796927,8590326288801346371,5805688317899832752,10912384281755182085,6704460139218606068,8379950658366293099,4627079953929179635,17357924041406568692,4364536715407983595,15563172869087445407,16072011641463108660,2158536988025966480,12733007478849302279,17344483618347762864,15294452154065221901,180032887059247925,11474029973116482821,16936327270823324662,10588965383919693488,538620449210890543,1295194372555422523,13444072479466131833,17933776769746183862,17983132341225906629,7750898418105424145,833993732934047823,6264712052202876683,13167002184729161913,2159195535989569190,8605102029652952423,16623037413495344707,4283961673417529200,4612902942387013483,8575895685744388878,16103736157162143595,8408474166255538592,7730275290117769971,15783147309701520158,3238097473713786956,482019286867336960,11897939571405676619,18156623597230420201,6265758184182427755,4272626780060048281,17984766032422023182,483522030677345351,5408423229092338425,10923266426613317433,10909681780948309199,482079655911660183,5807026377681624313,7752435981608784645,10392965454786322295,17924163150416311993,4123409459135654413,5301878515617411279,3315212413225087010,135673155553477122,4469046405558829570,12789981352228776183,2513044741301666338,17545782453784814624,16161745547133270541,95948160520708192,7235233509892027998,2158378640038068703,17591148196264992536,10025855020607416349,4907546198281578678,89511302929532559,2310366477396345169,16147499701780743504,17800203767176361793,2159262746402938992,5117127604760441176,1225303596581660452,4765967297306230800,7502424537543176304,9358295436405720783,4936471936992407878,288763596219114532,2181536648472708278,5238812542595525120,4891019262567822436,12988785404251161700,16435919776922684226,434041058912127651,2189137550902670939,12774407413575214731,72356685774066360,831964498934130192,434039135882470923,1459519226896561739,9358334838675114774,21193087766521410,16456677209441058833,4578828643592324274,2598056763161514420,16476968177109967886,17841042844256707379,2501944694233266053,3130759815939695223,6982663482818043431,2770380601044180598,8531901691332733042,2388920039571414046,16674033870774297105,8832742568459073425,8506866562117410295,4784637509888012902,3325699581050036850,8218616605290602358,3323689685622108711,4468133918281256816,16306164267851346434,2428128356503555312,8218614407340631870,2174255515506778738,2841964286986109478,16079172452106527810,1019924094711115137,3325664744884974659,17826341236625263396,9358240392813901699,63629245276022396,16306252389569470978,7705905313733446896,8080282373854200687,15572869325981343774,338665532312460807,6409207710473162786,16117379496292917476,7453773452851257217,2193413406541111527,299244292003669011,8321491555232188174,8102222516072865822,2162263522711719792,8031622547708000027,16656317921070884734,137103593953785282,2164112051443824926,16096058996196861451,16579456740731282032,16079836346445097137,8206154869491516016,2172360147598274792,10511132595794507911,656953217455088227,49652254896492903,1347333899533617931,4663675764590313744,12845300116462734091,464397908962189942,16149470796100984864,14947462695155249777,2193851290912563201,12638309115814375904,4940975894023243269,1459519226896598542,2873329693109783318,2980857253049393246,716657781327912823,384444314222530087,1308053974090323748,2821048873641108081,2395394948716394258,1303995162489760801,135675023313015010,13126592127398120702,2189905122729616482,1157525185665655137,3120368121510105190,7016923103634664294,5056152669271363598,9079786942306586102,13106070910584882658,16153052159865981106,7362025295589544624,3111348711666662852,17375241703939597867,12709231489368319094,7011475716449566980,412593]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w21,w3,w1,w0,w5,w4,w137],[w141,w3,w39,w1,w0,w5,w2,w4],[w141,w3,w9,w1,w0,w5,w4],[w3,w1,w236,w0,w5,w2,w4],[w40,w1,w25,w0,w5,w2,w4],[w40,w3,w39,w1,w5,w2,w4,w12],[w10,w40,w3,w39,w1,w5,w2,w4],[w40,w3,w9,w1,w5,w4,w12],[w10,w40,w3,w9,w1,w5,w4],[w40,w3,w1,w5,w24,w4],[w1,w0,w64,w6,w2,w4],[w19,w8,w0,w6,w2,w4],[w19,w1,w14,w0,w6,w2,w4],[w16,w19,w1,w0,w6,w2,w4],[w19,w1,w0,w6,w2,w4,w12],[w10,w19,w1,w0,w6,w2,w4],[w19,w1,w0,w32,w6,w4],[w27,w19,w1,w0,w6,w2,w4],[w1,w151,w0,w5,w6,w2,w4],[w177,w3,w1,w0,w5,w2,w4],[w60,w1,w0,w5,w6,w2,w4],[w3,w1,w0,w50,w5,w6,w2,w4],[w3,w1,w0,w50,w5,w2,w4],[w42,w23,w3,w1,w0,w6,w2,w4],[w23,w3,w1,w0,w6,w2,w4,w37],[w3,w1,w0,w77,w6,w2,w4],[w212,w3,w1,w0,w6,w2,w4],[w3,w1,w0,w6,w2,w4,w277],[w3,w39,w1,w14,w0,w6,w2,w4],[w16,w3,w39,w1,w0,w6,w2,w4],[w3,w39,w1,w0,w6,w2,w4,w12],[w10,w3,w39,w1,w0,w6,w2,w4],[w27,w3,w39,w1,w0,w6,w2,w4],[w3,w1,w0,w35,w5,w6,w2,w4],[w3,w31,w1,w0,w5,w6,w4],[w3,w8,w9,w0,w5,w6,w4],[w3,w8,w1,w14,w0,w5,w2,w4],[w16,w3,w8,w1,w0,w5,w2,w4],[w27,w3,w8,w1,w0,w5,w2,w4],[w3,w1,w0,w35,w5,w2,w4],[w3,w8,w9,w0,w5,w4],[w8,w25,w0,w5,w6,w2,w4],[w3,w8,w0,w35,w5,w6,w2,w4],[w3,w31,w8,w0,w5,w6,w4],[w3,w8,w63,w0,w6,w2,w4],[w36,w3,w8,w0,w6,w2,w4],[w3,w8,w14,w0,w5,w2,w4],[w16,w3,w8,w0,w5,w2,w4],[w102,w3,w8,w0,w6,w2,w4],[w3,w8,w0,w5,w32,w4],[w27,w3,w8,w0,w5,w2,w4],[w8,w25,w0,w5,w2,w4],[w3,w8,w0,w35,w5,w2,w4],[w175,w3,w8,w0,w5,w2,w4],[w3,w31,w8,w0,w5,w4],[w3,w8,w0,w5,w2,w4,w12],[w10,w3,w8,w0,w5,w2,w4],[w38,w3,w14,w0,w5,w2,w4],[w16,w38,w3,w0,w5,w2,w4],[w38,w3,w0,w5,w32,w4],[w27,w38,w3,w0,w5,w2,w4],[w38,w3,w0,w5,w2,w4,w12],[w10,w38,w3,w0,w5,w2,w4],[w28,w3,w1,w0,w5,w6,w4],[w28,w3,w1,w0,w5,w4],[w3,w9,w1,w0,w6,w11,w4],[w42,w3,w9,w1,w0,w6,w4],[w3,w9,w1,w14,w0,w5,w6,w4],[w3,w9,w1,w14,w0,w5,w4],[w16,w3,w9,w1,w0,w5,w6,w4],[w16,w3,w9,w1,w0,w5,w4],[w3,w9,w1,w0,w5,w6,w4,w12],[w10,w3,w9,w1,w0,w5,w6,w4],[w3,w9,w1,w0,w6,w4,w37],[w3,w9,w1,w0,w5,w4,w44],[w27,w3,w9,w1,w0,w5,w6,w4],[w27,w3,w9,w1,w0,w5,w4],[w49,w3,w1,w0,w6,w2,w37],[w3,w1,w0,w6,w2,w4,w65],[w3,w1,w0,w6,w2,w65],[w16,w3,w1,w63,w0,w2,w4],[w3,w1,w63,w6,w2,w4,w12],[w10,w3,w1,w63,w6,w2,w4],[w3,w1,w63,w0,w32,w6,w4],[w47,w1,w0,w6,w2,w4],[w80,w3,w1,w0,w6,w2,w4],[w71,w1,w0,w6,w2,w4],[w3,w1,w0,w6,w2,w4,w100],[w42,w16,w3,w1,w0,w2,w4],[w3,w1,w0,w6,w2,w4,w276],[w36,w3,w1,w6,w2,w4,w12],[w10,w36,w3,w1,w6,w2,w4],[w36,w3,w1,w0,w32,w6,w4],[w3,w1,w0,w5,w6,w2,w13],[w3,w1,w14,w0,w5,w32,w4],[w3,w1,w0,w5,w2,w13],[w16,w3,w1,w0,w5,w32,w4],[w16,w3,w129,w1,w0,w5,w2,w4],[w16,w3,w1,w5,w2,w4,w12],[w10,w16,w3,w1,w5,w2,w4],[w3,w1,w0,w6,w2,w12,w37],[w3,w1,w0,w5,w99,w2,w4],[w3,w1,w0,w5,w6,w24,w4],[w30,w1,w0,w5,w6,w2,w4],[w3,w1,w0,w5,w98,w2,w4],[w111,w1,w0,w6,w2,w4],[w3,w1,w242,w0,w6,w2,w4],[w210,w3,w1,w0,w6,w2,w4],[w3,w1,w0,w243,w6,w2,w4],[w3,w1,w241,w0,w6,w2,w4],[w102,w3,w1,w0,w32,w6,w4],[w92,w3,w1,w0,w5,w6,w4],[w27,w3,w1,w0,w5,w32,w4],[w92,w3,w1,w0,w5,w4],[w21,w3,w1,w0,w5,w4,w44],[w3,w189,w0,w5,w2,w4],[w1,w151,w0,w6,w2,w4],[w177,w3,w1,w0,w6,w2,w4],[w3,w1,w0,w6,w2,w4,w138],[w60,w1,w0,w6,w2,w4],[w3,w1,w0,w50,w6,w2,w4],[w3,w1,w0,w6,w2,w4,w135],[w23,w3,w1,w14,w0,w6,w2,w4],[w67,w23,w3,w1,w0,w6,w2,w4],[w10,w23,w3,w1,w0,w6,w2,w4],[w23,w3,w1,w0,w6,w2,w4,w44],[w27,w23,w3,w1,w0,w6,w2,w4],[w3,w1,w0,w35,w6,w2,w4],[w175,w3,w1,w0,w6,w2,w4],[w3,w31,w1,w0,w6,w4],[w3,w1,w0,w6,w2,w4,w278],[w3,w8,w9,w0,w6,w4],[w3,w8,w1,w14,w0,w6,w2,w4],[w16,w3,w8,w1,w0,w6,w2,w4],[w3,w8,w1,w0,w6,w2,w4,w12],[w10,w3,w8,w1,w0,w6,w2,w4],[w27,w3,w8,w1,w0,w6,w2,w4],[w8,w25,w0,w6,w2,w4],[w3,w8,w0,w35,w6,w2,w4],[w175,w3,w8,w0,w6,w2,w4],[w3,w31,w8,w0,w6,w4],[w3,w8,w0,w6,w2,w4,w278],[w3,w8,w14,w0,w6,w2,w4],[w16,w3,w8,w0,w6,w2,w4],[w3,w8,w0,w6,w2,w4,w12],[w10,w3,w8,w0,w6,w2,w4],[w3,w8,w0,w32,w6,w4],[w27,w3,w8,w0,w6,w2,w4],[w3,w1,w0,w191,w6,w2,w4],[w3,w1,w240,w0,w6,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 491) (nx := stop_x_6) (decHints stop_P 4977 [4620203593023841323,810718731437106240,1326624487840093716,12185905276833537,12746419685815500817,72462301898519618,2387209197558242823,10511225626176905234,76807969602147592,6421557053410274320,11033245006543473359,4776509267881136607,7253361609346768640,22032307838012260,5063413775240397867,4806575417642205408,4805873398385486667,13690960330579264692,12889898076932539106,11448635266133204516,10925048659971969503,828011916440319895,17344462904735774519,1860296930159229213,17320299007130591022,117620260165650973,10074422636948622832,137371005219811358,1207186814516654568,4163892286571746709,15603793550548994283,17551663796902723775,9814320536947477021,9288393924974956823,10511135956469548944,8650975872769592957,1663926449024026755,8392230311171404871,516496723018658020,3936672959824115515,4252392231162413331,3683463531384305411,261740149393469674,14884923679422137539,12690635639112086721,9261652960109922573,4115868468384563976,1290363769636751027,4252604724400947461,14954821882527123459,9560487861826529420,16145410163105337672,16150587113699614992,6989622985292691779,4746814760823492625,135501811654984738,386747722076589569,4891040482305467088,18235313466997136847,13548006424332405761,2378622845221658736,1302272695699771585,12258222170478346598,16068968010452168930,9238094288988354465,8133625240759717792,2158034586831816463,398671516841019082,11664049306964550686,3755445222354525710,689298141174239555,3314948852763629232,6076274016217478881,1436682087339998724,11664055426783072593,7595160513803259983,12616293631346925816,12816980773172523075,11358605347012014386,510952075290563860,8149405859632319328,986816891484090386,6582941101031480110,14827199897645926368,13020383593468644805,16213257944471507380,4467852503165246978,2157712108667658171,13479298637938539355,1220427649289794625,13675219515369067261,17297018977997881602,13186558409513929501,822784299515021688,13016434265292804392,11177362193530497748,16172708896626835713,1689161511155211761,4766818618018132448,2152736084058833889,16144859380947411201,1154295076784184849,12965514166861854,17782124143531443905,7788624815639874333,12817082502124847584,16072045943550263213,1765719475448839857,301492735875662000,13033500891504659502,2158566462683028987,3178962726978042636,9947871050859527099,2160515866003890107,1208637782916930396,13969900032365795600,17514781572981067952,9814355915926760477,1736155339001043217,16077315830656995353,16098977249718481345,11137147898029923249,17366174624128141326,9273687746441505565,4125456344680368152,3715724896470811103,10439486357378171152,13596894229736503553,2160215853225348600,2200302245775837691,7714689320469575731,3940957606204490129,7749464464736252385,10511435072633062536,77370565284862771,1445101434817413392,3941735020649001136,6637730270312104840,9818857332505362911,13691190261917421076,11664356122781683729,16145426518495599387,12817416191955996819,846883567006388657,13969949173474243611,10383190838184247627,16182242990337428416,14680526157806342581,1953207847424025012,3682540426140261187,3472417704609989449,3580365209320829360,1959913677360993344,4675596348401234659,14452262382425191571,1801880758444409008,6941596821986797836,10649920150822259457,76579203325159492,7151831662896447880,243449906892015204,16144992739389365083,3801982892418318513,5512555516352547916,4109828237770633952,216709368230971059,4726073715187532043,9484097043195576405,4629786459115505738,6953981424639034467,4711991580971352543,3508331053192593428,13092824236634596448,6570195184286105781,14678832465468886814,16121485546102699452,13527630267766125745,18166953255660281804,16121562080032279296,12707751165925044433,6578367094900916453,12707757039382383374,12703252329422063029,409927623175592709,9042466969524882507,1656281288576551755,2098103895313159777,16265694560703459595,7759808123684436834,16124286001812201316,1178635843321705425,15122876479986622526,1264257028974201780,124806368311619851,12817222678076185455,13494422615820865733,12736508505197914894,12707753740048842978,6980626781731619074,4806104764877908801,4788088700910436,16139808106060755633,12682436422804072113,1589214411679137893,7544063786251218372,13092101674514239967,1591051728203835969,15123012122490231995,16081152688279761161,12268288971339070161,17371593072144670507,12775491960962094147,13404032228336054500,5096784264291110427,4949759731645303732,337852754515245598,1205562022800175179,3334400277055542288,17352896355203285435,4790277079595805,1348373646783040331,5417342944796741124,3693284066087707828,1027124641121186020,16433135922445161379,3675783795622457617,7227772195835189473,2158172112253760420,3522267709275922328,16081810989483160331,833369973043631809,16072007666801287993,8103965447229947601,10585445258518394727,3765914681417376570,9551635926170888867,2176487198052725892,16377678940147954500,8042479914295018401,14485177847840835845,4150226020611293364,12914499326788358623,1756792044042413696,3342624615477022952,2157424457684075496,10851022978505426685,229695897561105974,3724556624700113168,16107236781035071616,9685135773654708945,527175225582005278,10896238533638910343,12732751330892745079,9839014627082378736,13251968869103929223,3472331518584599357,1157475810430541704,596799416409602440,8681394028493159171,10455518196383248663,7380858430916067603,11542789905510007940,4928700940227667729,16361123788024595592,4121750455676247649,16361193594880758858,6597778697339573154,14498049861652908160,9910183403251668164,10806725122735999795,4585191307019678947,13969946905733373427,16126297296800183095,12914392066327360977,3705932463019854640,14504969475384879915,1006570582594001156,16149486866406944970,7934765957107091600,9455601609638353811,2489960575612613387,4242917734333669855,17717771380792892915,2157995949273894429,2534175006449871725,137366080767955070,6670730106049169678,4110395066669652873,1006963672608672643,8378793344515733079,8313206097303790663,2968510092230013843,1004504828924348231,8322528361464247127,2158126159842188855,10248297254851906445,3535576388049521476,72956037323519793,10674699236854953713,12911823305753767955,17802170985042150323,17554476105651708010,13197559248197835805,1026787588195999798,2535543211467857995,1216837236802925326,3693868351581458721,3644319426770751967,4842549045950190386,81384626809151715,8246716589980643585,2595114636570329857,11669353546226158146,4842559520452909114,5378611341123144265,4952001986565915812,2198951281629732339,3395134308297685572,1157576899393775353,665134458361473672,13411307594984776084,4676989381429911670,9360562780207747204,1586964101018619496,5225361282372299582,78450930021841760,8720944640308802015,10642085652022771223,14365751743121472,9440454154657137499,9821307914318728206,792698662194526283,13321659839714210528,13024608790461330624,229713676334051760,3521965075343619504,16089969696924973832,50399977901626865,16263026814053258750,792827095776182453,4903094044511493899,13126656668945416368,9079786942244250722,423934359909565922,2163308942178975760,4746909908518112769,16160808000550732950,9804355497330021908,625825389594557953,16181545612987099406,3315896185050709856,7508682571343347969,1009089019930623496,16167606075389903105,2163556437663358455,17585362339038879588,12318717493255315229,14996935087164363231,873136529077176591,16169638006685037024,16086279385139765059,11958940339802492657,5048555936719843552,17717305533615051796,1222428353268248349,409852907739012875,3311377937189040607,12790048001525411840,206892918011534832,4233483709593569265,11592184026335485424,4528954699444238,16168029319418220039,27869179497426417,12709686019268554230,13854482986388702723,1801738980956244251,2162766379000868353,10439502884545512244,9204804624446429440,14820789723908025864,5475457660422582752,288248049949147230,7163330628779115566,16157567325405525040,1013556636089847314,16100419231963553248,18139295346149165058,5477186044614189101,1147276563862911924,17366179064930478320,1157437611950288941,351331282854272780,11742823698632020225,17729542082067603679,17537286196052074541,17320918491086632563,11592177677236498477,17293843319616504079,2254068110736953645,4662555199535808307,267102968214392387,11804485001654894609,1007965049546620747,12654554069340315915,13984485525212433934,1949480158921356998,121842729695318751,1359924475942976542,1359821059326346950,16143748730909223671,12118756501262480,1359806236030669535,847204600849182202,3311189114353479868,17334843169869525969,398587123728445741,40537014841424905,10858189215822121225,1881927263398387856,9081511807275629280,16121684909137977549,3310747019559956770,16121631083713322802,72110399319421986,7724683482491969600,52976532909788720,14265619046252810975,12175926480786624656,907496074175888632,10425984354755948024,10038322586999273792,4953302441867534,4842496294043287573,11142151399586075359,10461290918714118591,3683532225878292585,13793174638789308648,5096406678118612530,814940017748225524,3522998615383662339,4306297776260003886,16072787655475016451,219272890384660514,2179038064944537395,17344244932257977055,219302218015237044,6775909767166386014,16725814863992164840,4941411070410494721,3941600948949889200,16087471346044161923,9820243670847991984,1662075184967257604,16176947526185783520,4842528519332509825,16109394421783519360,580402505919105585,4072436321082218526,2051]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w3,w1,w0,w6,w263,w4],[w3,w1,w0,w6,w2,w4,w444],[w38,w3,w14,w0,w6,w2,w4],[w16,w38,w3,w0,w6,w2,w4],[w38,w3,w0,w6,w2,w4,w12],[w10,w38,w3,w0,w6,w2,w4],[w38,w3,w0,w32,w6,w4],[w27,w38,w3,w0,w6,w2,w4],[w9,w1,w114,w0,w6,w4],[w28,w3,w1,w0,w6,w4],[w3,w9,w1,w14,w0,w6,w4],[w3,w9,w1,w0,w6,w48,w4],[w67,w3,w9,w1,w0,w6,w4],[w16,w3,w9,w1,w0,w6,w4],[w3,w9,w1,w0,w6,w4,w12],[w10,w3,w9,w1,w0,w6,w4],[w3,w9,w1,w0,w6,w4,w44],[w27,w3,w9,w1,w0,w6,w4],[w227,w1,w0,w6,w2,w4],[w49,w10,w3,w1,w0,w6,w2],[w49,w3,w1,w0,w6,w2,w44],[w1,w14,w0,w26,w6,w2,w4],[w126,w3,w1,w14,w0,w6,w2,w4],[w16,w3,w1,w14,w0,w2,w4],[w3,w1,w14,w0,w6,w2,w13],[w3,w1,w0,w6,w2,w4,w13],[w3,w1,w0,w6,w2,w13],[w124,w3,w1,w0,w6,w2,w4],[w94,w3,w1,w14,w0,w6,w2],[w3,w1,w14,w0,w48,w2,w4],[w3,w1,w14,w6,w2,w4,w12],[w10,w3,w1,w14,w6,w2,w4],[w3,w1,w14,w0,w32,w6,w4],[w3,w148,w0,w6,w2,w4],[w3,w1,w0,w6,w201,w4],[w58,w3,w1,w0,w6,w2,w4],[w58,w3,w1,w0,w6,w2],[w3,w185,w0,w6,w2,w4],[w3,w1,w0,w6,w262,w4],[w3,w1,w0,w6,w2,w4,w156],[w67,w16,w3,w1,w0,w2,w4],[w68,w16,w1,w0,w6,w2,w4],[w3,w1,w0,w6,w2,w4,w136],[w204,w3,w1,w0,w6,w2,w4],[w16,w3,w1,w6,w2,w4,w12],[w10,w16,w3,w1,w6,w2,w4],[w16,w3,w1,w0,w32,w6,w4],[w10,w3,w1,w0,w6,w2,w12],[w3,w1,w0,w32,w6,w4,w12],[w3,w1,w0,w6,w2,w12,w44],[w3,w1,w0,w99,w6,w2,w4],[w3,w1,w0,w6,w24,w4,w12],[w3,w1,w0,w6,w24,w4],[w10,w30,w1,w0,w6,w2,w4],[w30,w1,w0,w6,w2,w4],[w10,w3,w76,w1,w0,w6,w2,w4],[w3,w1,w0,w98,w6,w2,w4],[w10,w3,w1,w0,w32,w6,w4],[w10,w27,w3,w1,w0,w6,w2],[w92,w3,w1,w0,w6,w4],[w3,w1,w0,w32,w6,w433,w4],[w303,w3,w1,w0,w32,w6,w4],[w27,w3,w1,w0,w32,w6,w4],[w3,w189,w0,w6,w2,w4],[w3,w1,w90,w0,w6,w2,w4],[w211,w3,w1,w0,w6,w2,w4],[w3,w1,w0,w6,w269,w4],[w3,w1,w0,w397,w6,w2,w4],[w3,w1,w115,w0,w6,w2,w4],[w42,w3,w1,w0,w64,w2,w4],[w3,w355,w1,w0,w11,w2,w4],[w19,w3,w1,w0,w2,w4,w158],[w80,w19,w3,w1,w0,w2,w4],[w42,w350,w3,w1,w0,w2,w4],[w19,w3,w1,w0,w2,w4,w100],[w140,w19,w3,w1,w0,w2,w4],[w3,w231,w1,w0,w5,w2,w4],[w19,w3,w1,w0,w2,w12,w37],[w93,w19,w3,w1,w0,w2,w4],[w19,w3,w1,w0,w5,w24,w4],[w178,w3,w1,w0,w5,w2,w4],[w19,w3,w1,w0,w70,w2,w4],[w127,w3,w1,w0,w64,w2,w4],[w19,w3,w1,w0,w2,w4,w450],[w288,w19,w3,w1,w0,w2,w4],[w19,w3,w1,w0,w2,w4,w447],[w284,w19,w3,w1,w0,w2,w4],[w19,w3,w1,w0,w2,w157,w12],[w19,w3,w1,w0,w2,w4,w138],[w19,w3,w1,w0,w2,w4,w135],[w10,w23,w19,w3,w1,w0,w2,w4],[w19,w3,w9,w1,w0,w4,w12],[w10,w19,w3,w9,w1,w0,w4],[w49,w10,w19,w3,w1,w0,w2],[w19,w3,w231,w1,w0,w2,w4],[w10,w19,w3,w1,w0,w2,w12],[w19,w3,w1,w0,w24,w4,w12],[w19,w3,w1,w0,w24,w4],[w19,w178,w3,w1,w0,w2,w4],[w10,w19,w3,w76,w1,w0,w2,w4],[w1,w25,w0,w5,w2,w4,w61],[w3,w1,w0,w77,w5,w2,w4,w61],[w3,w39,w1,w0,w5,w2,w61,w12],[w3,w9,w1,w0,w5,w11,w4,w61],[w3,w9,w1,w0,w5,w61,w12],[w3,w1,w0,w253,w5,w2,w4],[w21,w3,w149,w0,w5,w4],[w3,w149,w1,w0,w5,w11,w2,w4],[w36,w3,w1,w5,w2,w61,w12],[w206,w3,w1,w0,w5,w2,w12],[w3,w1,w0,w5,w24,w61],[w3,w1,w0,w400,w5,w2,w4],[w345,w3,w1,w0,w5,w2,w4],[w220,w3,w0,w5,w2,w4],[w3,w113,w0,w33,w5,w2,w4],[w10,w3,w1,w33,w5,w2,w12],[w3,w1,w0,w33,w5,w24,w4],[w3,w113,w33,w5,w2,w4,w12],[w3,w1,w33,w5,w24,w4,w12],[w159,w172,w3,w1,w0,w5,w2],[w42,w3,w60,w1,w0,w5,w2,w4],[w10,w3,w60,w1,w0,w5,w2,w4],[w3,w60,w1,w0,w5,w2,w4,w37],[w344,w3,w1,w0,w5,w2,w4],[w23,w220,w3,w0,w5,w2,w4],[w23,w3,w30,w1,w0,w5,w2,w4],[w23,w3,w1,w0,w5,w70,w2,w4],[w3,w1,w25,w0,w5,w2,w4,w12],[w10,w3,w1,w25,w0,w5,w2,w4],[w1,w25,w0,w46,w5,w2,w4],[w174,w1,w25,w0,w5,w2,w4],[w1,w383,w25,w0,w5,w4],[w295,w1,w25,w0,w5,w4],[w1,w25,w0,w5,w2,w4,w279],[w1,w25,w0,w5,w2,w4,w12],[w10,w1,w25,w0,w5,w2,w4],[w222,w3,w1,w0,w5,w2,w4],[w3,w1,w77,w5,w2,w4,w12],[w10,w3,w1,w0,w77,w5,w2,w4],[w10,w3,w1,w77,w5,w2,w4],[w289,w3,w1,w0,w77,w5,w2,w4],[w3,w182,w1,w0,w5,w2,w4],[w88,w3,w39,w1,w0,w5,w2,w4],[w219,w3,w1,w0,w5,w2,w4],[w3,w30,w39,w1,w0,w5,w2,w4],[w10,w3,w183,w1,w0,w5,w2,w4],[w3,w183,w1,w0,w5,w2,w4],[w171,w3,w1,w5,w2,w4,w12],[w10,w171,w3,w1,w5,w2,w4],[w3,w1,w0,w5,w429,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 491) (nx := stop_x_6) (decHints stop_P 4567 [16181117363912308192,9358597894910779015,1216112665666002560,7149803127068180496,1207180067312257152,7713552909535543564,5474420108796956684,10667069323017194649,3702214274929798643,9800138543686771080,16610091552005853318,9814203983821465587,17867543424629224164,4847055450006630628,2512780458496942862,3464465706478776378,4072173599613660660,11498503710153126064,4846775087436860997,6615102085301750787,6561195794816109321,15022316005805014227,793481293525541020,3496403456289269769,7134000946729615536,16465692951867049107,1004558013593568945,6615229611073658683,6574698476028826592,13992105561968087520,4921109823948513276,12707750903932013387,6578367082016014565,12683737830453365518,5407910444813000181,8083380813424166064,6558848199949812447,2512933532723967152,13020243931117253823,3311046084996758452,17366127330503641923,17707885522904503085,12685245956909454365,1216585383976852229,5074355773124042512,17884602756027003615,13527516175581287213,4499039071639907830,13527512222583973515,434240415310307424,5074345009707311361,13496781070178055780,12746800685956070479,14677244039929728523,2512810401660356192,3298034189683508477,485093735765052347,6922314538989721104,16644255306619292686,16139881510947129586,16099156897053933346,11593661778177077570,16090036987842543684,17601675151987310642,5094466116613615661,3759929700150994020,3311346590121507686,76566367773410388,7218702561429348164,1027224265635941190,5422671359929696442,18172832698891165508,5437021162790196269,12973650387526086884,5405643515939762404,64382297348703408,16087494344802570427,13483297572046727234,16069142557831987472,13023078150688893234,12991553022466133572,3311327560241901796,19346213155325136,75999472140550401,4746911875839428078,4692189940728061982,16087776250067566897,1027722602624207426,3522998271117795179,4689165365558830110,3523004804400329793,16075936712264954897,13056744118125599554,10428459843008007824,16116584552552175883,18272990355369205058,13766170212049080553,8536696119494752521,7454952241943287942,1123253966711757047,4437105759624180703,18426921913176527833,3678142569644680237,10608588157824839913,17776605064055200051,3310395328240510237,16083224043154759539,5208530838274244976,50438381683033315,5709735517788766979,368718835621903678,16086070452165235167,18426792558295987361,3828868787155369757,3310236846300987315,3314562820255452035,833369973047636773,17344265061362217785,5971585286753436973,3522149663420494646,3473313473188925664,17574096849920521171,10859262180961522477,17976977681267162671,11499854647830828077,10702510504524249499,833362645055909369,7455277152235054057,10976081023647223430,17776609462422247529,16119278013866435460,3330047190235310256,9548813825746396040,8039833596123473972,17346795798943505972,801135590817077005,11286265911522096371,2159979657662367087,17943942408368527781,9874488537360588845,813827253294986137,8860234685288615561,16149494710457631456,11385636454530429841,16752837482297295951,2197899418894147073,9530571192172491488,3941514957391376456,5971723825312818051,14116642130745309898,10620521694972916538,17578383027821294056,14208280572722591021,9360446161636937606,5971504198844415038,17717229681848346733,2199973366214090790,2197899419028001248,16181117363910474208,9358562710538690183,9454942328027356800,3314423786411929651,16736301151683612901,16096120408373741633,9689064165498914898,538530246206885480,1681242878629580406,7608716772804454241,10606081638734554894,3720870700662010511,72997736352334559,3509487382745859633,3463549661492785200,7147216129230046006,1036359490441770803,9531363069060674787,16395405254631580744,2177634727830172563,16363253326966704697,3329691602776239602,13330738788884845323,10607305951978489861,10212358898767087983,12912075875692317692,4842569374426411904,3694110825040262676,16082549858997514470,3787363678512427362,7124496062688014398,5408323095251583794,17513094887391835315,14697835097032439341,4818626497455453155,5108089417369710770,3692175664231690420,1157482124064011103,16083530691769336291,3459296223057708386,16375989652253029299,7134550510391472995,6981532930984534838,99887552885208803,16152991157838106478,7149103633918717983,438588536299762144,3774824847933366046,5678832629229421747,445279328667381300,16083273681247966020,16377678755546575938,14088998998480466097,12901459494557713490,3311271823401038660,13484585714349956865,4942188152926514676,10749521982948066397,3750250243072850227,11974491647987704543,16083301239670829235,17642339112873905250,5012311096845930732,17003678093313524494,1157481261201109043,16399931988284464947,3675468648686007040,10593410864247366367,13804435691124306096,3678116644147633727,9431394348443034443,17501907566050800099,3676046373598487488,8371614688120868089,18005456185674818315,15411543591113383980,12732347807219523084,792646686377817268,795234981963107072,12914973226088587275,794654381142488240,3715636681298014352,10439502304578843545,14355982152433808,16357983182298219355,7124495797381715441,16149398860038640447,9790859539520690933,4648242869664876595,17304850607632155699,8277493590007557917,74457887943151507,12785964582660077697,15245820787702399798,12732213340570601779,9453074312341094512,17802276548328884292,613021051769022284,9081770367491886942,9358562710538715960,8504493151365373488,7724533620089620071,5045076136741266278,16125412891505754979,356311672050091122,10448643086135388425,12701052767957167609,1385300235901943955,3954498169434399534,3474263300159582238,3464166634484379696,3473313531187761155,1382852726759680606,63915787259089713,293881251755631363,3463549807499623171,12047989516607372042,1027682805253088035,2454522274672423187,4908418122948754081,3311072675476287722,14358733623714647,3531789759934566417,3615831580082234131,16148557024680206375,16156508870389444401,3624005947872972337,1239073816097919011,2175557548104487474,16403133551076614623,3468390884389303152,1446838764982767664,1025152966416598835,3472414065398002401,3724529875475763302,76564698680603451,3524803588233642260,3472326101518137971,12695719097909907626,12728018140163743283,3331101528321568819,3976936050058670404,3545290778723697678,130044819718288145,3459806017688441665,4702937794165805840,11865772115882171905,5422404450190234790,4925641326153714532,119932659362435088,7223792495263154244,12991560308534977700,3595019379508915780,3761705329293997108,3328213122189311555,1168403937824407824,4891773291711865139,3995501236886638180,3990242108269146334,8587787467842336526,3683385339619060464,5410228348518822623,2175766898629620555,14357301137154527,1169581584790335505,4617217880715637043,1159641980341273374,3311272729852043284,6774568415575622791,297911057114210886,13115613393372169792,7638180147228882500,171141204758382148,2387222400842203393,3540394467216191968,1018116996840153107,18054378345148907009,217831591645259565,4914455434201101023,2765458721783046626,1027459403558960675,2471104770008550978,16285717744782025184,12889898069103115778,73219657906269732,81647702532957249,1234004990421504151,297872955990479106,12708613155801260163,2440966481683292258,16149386963674325278,156251606568931361,2828863385624642018,2606224149603017742,16078328041136080654,2315415623766781042,2316823656517459982,512855325279444782,2604284816705876156,2315101053837315682,7072382215496262210,3346423074820922126,16292741906096586978,1257760221292867056,2767288738365248118,16103216339096728103,10312669815826943858,16362941939917860,16145651027763531793,1671926740047635009,2166761514283900417,2612158493848703200,8364339212937342450,9083647327409939122,8288925624880886495,12715616818290170690,9430292071895457541,12110083869182472226,16151081559734623731,1112512755238637588,16147499475063496199,5201085249232158833,8133516400997532383,126307503866384608,16161029683879474206,685355869293371510,6781044777956419582,13464304597904572384,11601710253011485105,3313145391205338625,6774568427574917048,1200805524212292796,12473649421548910352,16701649728809108191,8102100461782189888,3310146896397103536,12689632213625659352,17431778581263352241,15110844458865735725,512183814897536938,4746813940209549584,7385484334949495842,1473930796390819431,12080625006774010132,6349503110089187335,2207373883659420383,2314976051448226276,4522351700074352,2467411716523242257,8088608825065041713,1306347636337411951,12050211145333611376,17373512921726711674,3310192391206676525,1198716026333556776,122072256827429377,2442107303959859745,3536983857206018882,16433126043234344500,288762771241452066,1388256662359442148,1169593618465566736,290]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w3,w1,w0,w5,w29,w24,w4],[w3,w1,w0,w5,w428,w2,w4],[w10,w3,w1,w0,w194,w5,w2,w4],[w287,w3,w1,w0,w194,w5,w2,w4],[w172,w3,w1,w0,w5,w2,w203],[w3,w1,w377,w0,w5,w2,w4],[w95,w3,w1,w0,w5,w24,w4],[w10,w213,w3,w1,w0,w5,w2,w4],[w213,w3,w1,w0,w5,w2,w4],[w290,w3,w9,w1,w0,w5],[w3,w9,w1,w389,w0,w5,w4],[w320,w3,w9,w1,w0,w5,w4],[w49,w10,w3,w9,w1,w0,w5],[w47,w3,w9,w1,w0,w5,w4],[w42,w3,w9,w1,w0,w11,w4],[w10,w3,w9,w1,w0,w5,w11,w4],[w3,w9,w1,w0,w5,w4,w158],[w80,w3,w9,w1,w0,w5,w11,w4],[w80,w3,w9,w1,w0,w5,w4],[w3,w71,w9,w1,w0,w5,w4],[w3,w9,w1,w0,w5,w4,w100],[w140,w3,w9,w1,w0,w5,w4],[w88,w3,w9,w1,w0,w5,w4],[w216,w3,w1,w0,w5,w4,w12],[w216,w3,w1,w0,w5,w4],[w10,w3,w9,w1,w0,w5,w12],[w3,w9,w1,w0,w5,w12,w37],[w93,w3,w9,w1,w0,w5,w4],[w10,w3,w30,w9,w1,w0,w5,w4],[w3,w30,w9,w1,w0,w5,w4],[w10,w3,w9,w1,w0,w5,w70,w4],[w3,w9,w1,w0,w5,w70,w4],[w316,w3,w1,w0,w5,w2,w4],[w49,w3,w30,w1,w0,w5,w2],[w49,w3,w1,w0,w5,w70,w2],[w179,w1,w0,w26,w5,w2,w4],[w3,w1,w0,w26,w11,w2,w4],[w3,w1,w26,w5,w2,w4,w12],[w10,w3,w1,w26,w5,w2,w4],[w3,w1,w0,w248,w26,w5,w2,w4],[w208,w3,w1,w0,w26,w5,w2,w4],[w1,w0,w26,w11,w2,w4],[w1,w26,w5,w2,w4,w12],[w10,w1,w26,w5,w2,w4],[w1,w0,w248,w26,w5,w2,w4],[w208,w1,w0,w26,w5,w2,w4],[w20,w3,w1,w0,w5,w2,w65],[w146,w3,w1,w0,w5,w2,w65],[w179,w3,w1,w0,w5,w2,w65],[w47,w3,w1,w63,w0,w2,w4],[w173,w3,w1,w0,w11,w2,w4],[w173,w3,w1,w0,w2,w4],[w42,w47,w3,w1,w0,w2,w4],[w67,w47,w3,w1,w0,w2,w4],[w21,w47,w3,w1,w0,w5,w4],[w47,w3,w129,w1,w0,w5,w2,w4],[w47,w3,w1,w391,w0,w5,w2,w4],[w80,w3,w186,w1,w0,w5,w2,w4],[w3,w71,w1,w0,w11,w2,w4],[w3,w1,w0,w5,w11,w24,w4],[w3,w76,w1,w0,w5,w11,w2,w4],[w348,w3,w1,w0,w5,w2,w4],[w21,w3,w1,w0,w5,w4,w158],[w3,w181,w1,w0,w5,w2,w4],[w3,w71,w1,w0,w48,w2,w4],[w21,w3,w71,w1,w0,w5,w4],[w3,w71,w129,w1,w0,w5,w2,w4],[w36,w3,w71,w1,w0,w2,w4],[w42,w3,w1,w384,w0,w5,w2,w4],[w21,w3,w184,w0,w5,w4],[w347,w3,w1,w0,w5,w2,w4],[w21,w3,w1,w0,w5,w4,w100],[w3,w147,w1,w0,w5,w2,w4],[w42,w3,w97,w1,w0,w2,w4],[w3,w97,w1,w5,w2,w4,w12],[w10,w3,w97,w1,w5,w2,w4],[w10,w36,w3,w1,w5,w2,w12],[w93,w36,w3,w1,w0,w2,w4],[w36,w3,w1,w0,w5,w24,w4],[w93,w36,w3,w1,w2,w4,w12],[w36,w3,w1,w5,w24,w4,w12],[w36,w3,w30,w1,w0,w5,w2,w4],[w88,w3,w1,w0,w5,w24,w4],[w10,w3,w113,w1,w0,w5,w2],[w3,w113,w1,w0,w5,w2,w37],[w176,w3,w1,w0,w5,w24,w4],[w3,w30,w1,w0,w5,w2,w12],[w3,w1,w0,w5,w70,w2,w12],[w10,w3,w1,w0,w5,w24],[w111,w3,w1,w0,w5,w2,w12],[w3,w1,w0,w5,w24,w37],[w3,w1,w0,w255,w5,w24,w4],[w93,w3,w1,w0,w5,w24,w4],[w3,w358,w1,w0,w5,w2,w4],[w84,w3,w1,w0,w5,w4,w12],[w84,w3,w1,w0,w5,w4],[w3,w30,w76,w1,w0,w5,w2,w4],[w221,w3,w30,w1,w0,w5,w2,w4],[w21,w3,w30,w1,w0,w5,w4],[w161,w3,w30,w1,w0,w5,w2],[w3,w76,w1,w0,w5,w70,w2,w4],[w10,w3,w1,w190,w0,w5,w2,w4],[w21,w3,w76,w0,w5,w4],[w96,w3,w1,w0,w5,w2,w4],[w21,w3,w1,w0,w5,w70,w4],[w161,w3,w1,w0,w5,w70,w2],[w3,w1,w0,w246,w5,w2,w4],[w3,w1,w0,w419,w5,w2,w4],[w3,w1,w0,w118,w5,w2,w4],[w312,w3,w1,w0,w5,w2,w4],[w3,w1,w0,w195,w5,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 491) (nx := stop_x_6) (decHints stop_P 2941 [15325207819467488,2463479089079640115,4904437647600000579,2454526874278236690,1257760230924887105,7383131786918957686,1157511142097298034,8072440790345060836,5147938872084378551,8133544297663169655,13190523728659295728,8255906524362047921,76565867701367070,4268006317707498020,4934440939721729808,1971269435133376219,9046354404006651419,13093905971954486236,7357574863098960741,7039660971532163931,12875891418319074843,12754478586265973429,4683764171148427957,7350646117173046236,4683768214323204352,10044635070337533660,16456966793350879190,16477057069732704688,6946426684754837937,7354765292604555355,2160517148471345451,3127237649974978077,6944750762399015137,1038660326501232736,15868765272554105450,1446007397127248640,12521812555959001514,5701042189155345866,13092117546908121276,13309932470104297477,17753949170911887640,13217792986278677789,12748019357658230946,17306113005014225938,1225026768489629997,12262083226530658976,21216479746845403,306275243432083473,440061620686368326,11208085502662589926,13140196834037950091,16551210653425821185,6582976646271578545,1954106723902272950,7545371477489181110,7357645506721986075,7362011418971573060,5090866682372954923,841551412830521524,10023776486128937402,12799690538467060292,52788657778697288,1877519527525243739,11991573681690812774,16448322259522860046,4818742878285808304,288529463525776965,4912024491967361344,13423694551882024011,12727935139314380971,3107097818829576965,12262081927128894026,82191861501925985,2370058964185878544,3755478782429766468,2612987326460740319,16332885820134461994,8272006248441963056,11028774195700150567,12745958502554582705,1419394459888431805,7381715857532117534,1233461513753629407,4598007625079460130,4183343016065509946,4908406974467388203,2525996204382630826,16377041953308779454,1055040652354696096,17378004145572913970,3099016592200768658,16225062205256807088,10583281144652767311,13343596779689549689,6784439135267593771,17543176682212651498,3327512180453700484,5756342366205582890,4187831041537552033,11790953918642140271,15786455740688510499,1021150663153971755,11726723694702861745,2079271231287392802,2842558691887799083,11685200403192949547,12810822480437324763,3540826638015062717,3324416473041155027,1023083145174659619,1383681718534425617,15795015726808640305,3224891461513372459,14112630466619314807,1037924398204660529,10583227189126221613,1617587020772111974,2822475716974048830,14977052598616421918,16221445975396704639,13695976617777962529,4508911587407509986,1384403294743639566,3904117361784053555,8054548153942565734,76562363615546870,5089313199832326422,17511093750950048486,733513533531158829,10604338799156846386,16077342568135852306,2536201764220051090,1035880859199090739,3520460528821612770,2462132269477667250,3463517776438755600,2537834612808097835,794328984407029346,1156968121429011958,2369775669368220176,3098814170506792974,5345196144894812931,16083322815247344300,3330242819015523986,5710049254277055152,76714073531478204,10034328592011300865,8118976563837837535,16670687507170607363,8219401524796272113,197510135903553382,16144859382021218782,11651298349295894033,1382919683652592097,17829507053264055088,12694242941324714509,10018936929303535090,1054124899009957360,2502489983798034731,2170753721271071518,16077323121833614897,2499746738855916690,14496513768242208615,3923512785433256310,16457070456919505454,3622199099002861152,2554167920435611177,1036727187101912611,7430420015689674978,154924616332481137,534521952249184374,2370625557624943330,2482180682401608227,16587446212368736483,8134189094444150304,3612773533314396594,1807236076265156018,2463998987353600660,2534998974997397987,3594493396840645087,10038002619440588326,7073380824382595890,3702634054578248475,2495735445497901707,2598888265349798673,8350243669091199502,2170742059067377459,17415672794395846195,1018673478613764653,3612746870379700019,2500099372321227299,10027016296302486239,13106092713170864939,3000205622439501602,2477933407357820830,17523896335849105615,8277372140373899053,17417279151101382188,2172884424665250349,3613086683922315063,2371747959220859698,3615443680148709938,3522633073871139723,5419364029585825267,3971660999428022707,13664729526915767155,3324133950191894049,10047583760208113699,1955457380112654987,3603847285822251635,16292654574616846770,1020268392174793266,1167420640394162723,3963470184635973889,7040031359266529808,6802359698743230902,7040936507087937632,13304441878486582811,7389029897955554920,17419888973932010379,12889347410909779757,16076550710728812721,16266336508248288162,18312156326538736,2602696713910239748,3099233294119101151,12982543692775732267,18033098337168880,4912090479397112596,3594506793527599686,12910468978779237875,3116537396802560692,3310182151368863970,16145424454798025958,12268961088886483879,3607719825634296628,3917904223205535762,16139262747389932419,1958488836713427122,11593033085502021427,49716317349675696,12820076950901990111,11725863499897021602,12818268058877535770,3112588904810554045,72956933869612579,3463517776459802209,81381606725394475,2162065449056346144,16332885561752693510,3110766227361832433,1459568841889681442,148938341356843696,3652440248699465745,2157754625059659296,10020527275513870143,3130022842433872171,7712]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 561 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w1,w22,w0,w6,w2,w4],[w3,w1,w238,w0,w5,w2,w4],[w87,w3,w1,w0,w5,w2,w4],[w3,w1,w386,w0,w5,w4],[w286,w3,w1,w0,w5,w2,w4],[w3,w1,w22,w0,w5,w2,w4,w12],[w10,w3,w1,w22,w0,w5,w2,w4],[w340,w3,w1,w0,w5,w2,w4],[w86,w3,w1,w0,w5,w2,w4],[w169,w3,w1,w0,w5,w2,w4],[w283,w3,w1,w0,w5,w2,w4],[w53,w3,w1,w0,w5,w11,w2,w4],[w42,w53,w3,w1,w0,w5,w2,w4],[w53,w3,w1,w0,w5,w2,w4,w12],[w10,w53,w3,w1,w0,w5,w2,w4],[w53,w3,w1,w0,w5,w2,w4,w37],[w40,w1,w0,w7,w5,w2,w4],[w1,w0,w7,w5,w6,w2,w4],[w1,w0,w7,w6,w2,w4],[w3,w55,w1,w0,w7,w5,w2,w4],[w3,w55,w1,w7,w5,w2,w4],[w23,w3,w1,w0,w7,w5,w2,w4],[w23,w3,w1,w7,w5,w2,w4],[w3,w41,w1,w0,w7,w5,w2,w4],[w3,w41,w1,w0,w5,w2,w4],[w86,w3,w1,w0,w7,w5,w2,w4],[w3,w39,w1,w0,w7,w5,w2,w4],[w15,w3,w1,w0,w7,w5,w2,w4],[w3,w9,w1,w0,w7,w5,w4],[w49,w3,w1,w0,w7,w5,w2,w4],[w3,w1,w63,w0,w7,w5,w2,w4],[w3,w1,w0,w7,w5,w11,w2,w4],[w42,w3,w1,w0,w7,w5,w2,w4],[w36,w3,w1,w0,w7,w5,w2,w4],[w3,w1,w0,w7,w5,w2,w4,w12],[w3,w1,w7,w5,w2,w4,w12],[w10,w3,w1,w0,w7,w5,w2,w4],[w10,w3,w1,w7,w5,w2,w4],[w3,w1,w0,w72,w7,w5,w2,w4],[w3,w1,w0,w7,w5,w48,w2,w4],[w3,w1,w0,w5,w48,w2,w4],[w45,w3,w1,w0,w7,w5,w2,w4],[w45,w3,w1,w0,w5,w2,w4],[w68,w3,w1,w0,w7,w5,w2,w4],[w3,w1,w0,w7,w5,w2,w4,w139],[w3,w1,w0,w5,w2,w4,w139],[w51,w3,w1,w0,w7,w5,w2,w4],[w51,w3,w1,w0,w5,w2,w4],[w3,w1,w0,w7,w5,w2,w4,w37],[w102,w3,w1,w0,w7,w5,w2,w4],[w40,w180,w3,w1,w0,w5,w2,w4],[w180,w3,w1,w0,w5,w2,w4],[w40,w3,w1,w0,w5,w132,w2,w4],[w3,w1,w0,w5,w132,w2,w4],[w67,w3,w1,w0,w5,w2,w4],[w40,w3,w359,w1,w0,w5,w2,w4],[w3,w1,w0,w5,w2,w4,w137],[w141,w3,w1,w0,w5,w2,w4],[w40,w3,w55,w1,w5,w2,w4],[w23,w40,w3,w1,w0,w5,w2,w4],[w23,w40,w3,w1,w5,w2,w4],[w40,w3,w39,w1,w0,w5,w2,w4],[w15,w40,w3,w1,w0,w5,w2,w4],[w40,w3,w9,w1,w0,w5,w4],[w40,w3,w1,w0,w5,w11,w2,w4],[w36,w40,w3,w1,w0,w5,w2,w4],[w40,w3,w1,w5,w2,w4,w12],[w10,w40,w3,w1,w5,w2,w4],[w19,w1,w0,w6,w2,w4],[w3,w55,w1,w0,w5,w6,w2,w4],[w23,w3,w1,w0,w5,w6,w2,w4],[w3,w39,w1,w0,w6,w2,w4],[w15,w3,w1,w0,w6,w2,w4],[w3,w8,w1,w0,w5,w6,w2,w4],[w3,w8,w1,w0,w5,w2,w4],[w3,w8,w0,w5,w6,w2,w4],[w3,w8,w0,w5,w2,w4],[w38,w3,w0,w5,w6,w2,w4],[w38,w3,w0,w5,w2,w4],[w3,w9,w1,w0,w5,w6,w4],[w49,w3,w1,w0,w5,w6,w2,w4],[w3,w1,w63,w0,w6,w2,w4],[w3,w1,w0,w6,w11,w2,w4],[w42,w3,w1,w0,w6,w2,w4],[w36,w3,w1,w0,w6,w2,w4],[w3,w1,w14,w0,w5,w6,w2,w4],[w3,w1,w14,w0,w5,w2,w4],[w16,w3,w1,w0,w5,w6,w2,w4],[w16,w3,w1,w0,w5,w2,w4],[w3,w1,w0,w5,w6,w2,w4,w12],[w10,w3,w1,w0,w5,w6,w2,w4],[w3,w1,w0,w6,w2,w4,w37],[w102,w3,w1,w0,w6,w2,w4],[w3,w1,w0,w5,w32,w6,w4],[w3,w1,w0,w5,w32,w4],[w3,w1,w0,w5,w2,w4,w44],[w27,w3,w1,w0,w5,w6,w2,w4],[w27,w3,w1,w0,w5,w2,w4],[w3,w55,w1,w0,w6,w2,w4],[w23,w3,w1,w0,w6,w2,w4],[w3,w8,w1,w0,w6,w2,w4],[w3,w8,w0,w6,w2,w4],[w169,w3,w1,w0,w6,w2,w4],[w38,w3,w0,w6,w2,w4],[w3,w9,w1,w0,w6,w4],[w49,w3,w1,w0,w6,w2,w4],[w3,w1,w14,w0,w6,w2,w4],[w3,w1,w0,w6,w48,w2,w4],[w67,w3,w1,w0,w6,w2,w4],[w16,w3,w1,w0,w6,w2,w4],[w3,w1,w0,w6,w2,w4,w12],[w10,w3,w1,w0,w6,w2,w4],[w3,w1,w0,w32,w6,w4],[w3,w1,w0,w6,w2,w4,w44],[w27,w3,w1,w0,w6,w2,w4],[w3,w1,w0,w64,w5,w2,w4],[w127,w3,w1,w0,w5,w2,w4],[w3,w1,w0,w5,w2,w4,w157],[w19,w3,w1,w0,w11,w2,w4],[w42,w19,w3,w1,w0,w2,w4],[w19,w3,w1,w0,w5,w2,w4,w12],[w10,w19,w3,w1,w0,w5,w2,w4],[w19,w3,w1,w0,w2,w4,w37],[w19,w3,w1,w0,w64,w2,w4],[w19,w127,w3,w1,w0,w2,w4],[w19,w3,w1,w0,w2,w4,w157],[w19,w3,w55,w1,w0,w2,w4],[w23,w19,w3,w1,w0,w2,w4],[w19,w3,w9,w1,w0,w4],[w49,w19,w3,w1,w0,w2,w4],[w19,w3,w1,w0,w2,w4,w12],[w10,w19,w3,w1,w0,w2,w4],[w23,w3,w1,w0,w5,w2,w4,w61],[w3,w39,w1,w0,w5,w2,w4,w61],[w15,w3,w1,w0,w5,w2,w4,w61],[w3,w9,w1,w0,w5,w4,w61],[w49,w3,w1,w0,w5,w2,w61],[w3,w149,w1,w0,w5,w2,w4],[w3,w1,w0,w5,w11,w2,w4,w61],[w36,w3,w1,w0,w5,w2,w4,w61],[w3,w1,w0,w5,w2,w61,w12],[w3,w1,w393,w0,w5,w2,w4],[w325,w3,w1,w0,w5,w2,w4],[w206,w3,w1,w0,w5,w2,w4],[w3,w1,w151,w0,w5,w2,w4],[w23,w3,w55,w0,w5,w2,w4],[w3,w55,w1,w0,w5,w265,w2,w4],[w3,w1,w0,w5,w265,w2,w4],[w304,w3,w1,w0,w5,w2,w4],[w3,w1,w0,w5,w2,w4,w138]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 561) (nx := stop_x_7) (decHints stop_P 10495 [1270841995862013409,18235024258386236943,11677800822715166736,18014487429183681264,5900061873866739650,1014736387937723771,1018852425793934821,2172390189687725600,1008841369825728437,12691179668976676923,16258822935289339418,16126015877956066897,16221409375182519296,18307665808883539537,13901488219625537536,16535900484143881758,63716792821749682,1014736113012637922,16320508359184619493,11593321941547725761,12953826272003477023,62785185401340908,13599950356362702012,3078692836510316985,12763765535338859186,11595847923737012764,4252436691331162571,5963546164701936191,4544449906122817808,4268006902001872910,14635307679863251952,12852934318120111660,14676309944306888940,14639843167992257483,13450759142141307851,5932689303179863036,16285264814719242782,2164509684312433152,576744310428423650,8063038732997886222,2169360674872508273,15060566147900486112,16146831890581488137,12691179898978304946,6796179576010915354,423652941765832673,16321633160843830558,2422906916503085584,4549088697028567198,9248230208556934138,14565386849210881616,11266253218018758169,12947956549394989302,6156986713902598915,7197131298836608338,13767225870206581505,8570879125396963612,1015783966158826283,1953378936425669004,7039726214657077682,1948565685233891867,4380625120106926672,14644672194331688139,14635478400036969419,16497073678659415222,2745853697156907440,14034623931162645536,1140239513264656466,13599940370056327199,1955154992152912305,1993725378381455796,2002917789757287627,1275007640984594974,2169360708624585137,2451406261362303659,16259477982128747941,12745660901174739445,1241590177174637340,12551021034937328978,3123623844885307173,2442399214487689743,12948612498510195566,16297184801882776243,8167477017300651925,6869665058837952277,5787085487606142448,6877530355135802683,17479085280642424690,4268266275659224913,10337754530773966551,1235384709042009884,13749897130490985071,17109427282425770931,17825802980064566843,17094321836400171314,17563708413436466649,8499825169606651699,4564433092934012693,6833004715481522004,17775699972070896989,13753667462262189925,17604309216118363059,7346848233186959334,16056374728639970415,4320921086959000309,6708094599819029819,5931845325683506157,176311355229680633,5859558057504268802,10813672678551085598,5696581418602339841,2314887476082459391,5909392442307641856,16170375173383476501,153195110220571201,1518809433103529221,15141911670694416613,6138253620009901653,16507123167691866638,4746827496506318592,2507130609203619831,6129932368422692299,17574468529071980881,5813679959955268929,3338100667668829521,8205686611826835943,13070966627749886815,506093718870521336,5765140786414232110,6917780838713066832,17733800971158993839,45006382022597401,76007044119679317,5788534981982814862,7544062655725236286,16263026149320165003,504753149344820737,17822809769394712071,2159194951416735208,1957367208908809986,3419768645573144661,9182857309823763807,2462911902933585943,16502685819262209620,1954000899436146690,146126202981812215,16164853586239516942,6863368826749534754,9311385764656927022,13713943244691333144,6846862202548607503,25896110262021721,626241174901884886,5862753607252000843,7235233511875105038,4567084786653853247,18194368445703256247,17446368930161480221,2309818990666339467,2820428418752755502,6003134829618417696,2170773387961520462,12332014671093243823,16308186532470408162,371391248754336368,8134111753372481317,2359620260966068876,8152202393379048718,16317305795521235447,8464293361264783969,5771106144029730165,8600765273080292944,6374582839318876531,2820000121788372823,2834214568559590146,2823395287707755790,6879460509647766075,8226822075637507956,1258623540852322530,8268441042264700715,1762900969551889751,2481548519306254103,8536330064581784164,8600875224325822230,8485129078797598079,17826059254996576043,14263574180051187473,5931353733309605746,2489684043947471474,8587082123411598687,8441168629276224178,10600895210356943538,8134097283839048482,4356043264074136636,7188802993808761798,14661084986033185733,17754304393410759527,459970125217350925,8486853868954017826,8842733334563567828,6664684970610678453,2469980822987235111,17708192114459739588,2675918651303019789,12858612505992110165,16643382474610450467,12807306819067454153,9161205797817653244,11686101122412587821,3106957844318108313,405082083906733346,2317984573111345380,3182990376558644575,3110651310325231951,2440893048981431340,5368092033287179072,18082560346007068459,12877122267493591540,12877122517397619890,6128820925094831154,6291879967849348788,543659885064847026,5931957088704574725,538311452478255591,8305164891151861563,7447818705896845591,13796345788322242791,383964815035950945,8320220117262034293,8485079083501493751,8613679775899895644,8110744510233852731,11270758794233606886,8604626938159864936,6949475748162274934,8039222161991647617,8612981040601279584,9766187284919982109,9816573609849096071,9810999066459847483,6317525763397981938,8585358447427594101,1041301437859432305,8698574552146873465,1041307721844975799,4011719596694042488,1735865076932178311,8074539716241200903,13197842325557196859,1046971986691722042,8614011941423954119,1006760674534655883,8614041087158763409,9761967229934237560,13792181722571835271,12715781030010705154,17827324196903088243,13972248618287396644,14321181218949429109,16317147942155148405,7434421703701886816,2676586836532455031,8486853308669896487,514108214307097895,2189351617258760690,7189500333657977314,14378699683176571452,16312127870081615861,16290101365304783362,2891607971419353980,16301662527410610222,2678553284629900368,4262421473361404501,12319230372218003970,17589358646553357356,2942909803743015977,13772767551650312770,5429922433985016629,14002295708629234146,1017849941640678946,1018110556278498597,4747390221220373051,2505175957971938348,17632776199545695278,2941491919296591082,16324743097823723774,7059881759315208402,12761994023247436761,183949454953537297,4480623280174408997,17429523315421812865,1019962459229926685,3397159131289914660,16286514153055919608,16100951523893318161,16317071424150251089,8150233806938800880,12787709626311817393,6135958962605333617,2316580993938826529,16071384326434266656,3337746018683717968,5917768050183001378,383176633975123537,12322379086273841153,16071065595891711973,16285581824102389585,7062242466578767361,7067878851013389871,443136542360461922,2172461607213753605,3414324873252811696,9662082152197692526,2531702240388433430,13934244313749160550,7073684666682096639,7067926921029494306,4278569326392697442,12442146021708948408,2387208942194404130,4259886476282683138,14090696581514912315,6782951796968537640,1144510425991393768,2743018051411779200,7286303192288465166,279791969719689829,2477228346470172219,4340453833371951590,3325103219809215158,15705378146980323900,1018130373346128566,3324548414871764513,3325944669382258911,2381879473340100128,1018110556279545889,4747390221220373051,2500671258832940076,3118231654959845214,3098755966433174571,1228960697119072798,2472511251252699666,16518676140684880869,2514457053181779495,16293470744816976466,144698346426143314,5828314486279394018,144786311797073186,135827073224561122,2748925382150668789,17333882368571613216,4765967313064535309,209963157359624736,9319360505251696898,5886925760432824344,7084195574178877189,16501722581877937440,99398089355620352,6134010788724154638,1217398333379846880,6392045564751380872,405593978175377470,1517964864686620000,7092936024419119845,1974317352035425089,432437630704089317,16519285921000653488,11469389477117125307,16312339607453549679,7089261070461853968,362018972308235234,6926015222231475813,5788926092360163387,2823229628935448069,2747492804330399249,16312616616072724006,3052926741019484768,13131437012689282766,5701035013821316194,5827424165552677734,3653180923844944491,9579726925690958562,495962080141269474,11397025353074655970,4806515270921405156,18010656410004742699,12817846032255857332,12636557267532915170,13816503314152762896,17560586427586836620,5827556142191658253,9983443393675221244,6141719180564139711,17652229351754112496,581032591144325461,10385345271476314369,279505837338002543,1158856832145841680,2427487517310982416,4472107826559340978,16179214650452281360,1442046902313880817,1165892517721470801,17734419826461442142,16073364752854098262,3390455013691364977,6985453424781433607,17506991353662361937,1283312682582020325,63332837487726350,16213769277258002657,2158383127427824894,14953089590096195527,1179403440083820677,1165892572481982478,6151371793619619854,207550759301963583,2163015632186936801,6044206600267360264,2157242011618463839,4473505243855950071,289075054720225024,1517995739391779073,76985463451222046,9358225493298517263,9331741008061069442,9358341144870683104,1518045495788429700,6349495070161757454,1009617005849944288,12322413927092904091,2157243299235160321,1013325399767245160,16167379373356236304,6889751934259818577,10311502985197886801,9002754156947377684,16069372684878217616,17414297159027657089,9358348973639247901,10418249863679389324,364537033158667411,616572994185809680,5833479963143167752,612649936529504256,15352227497962220547,361868061235584345,4115710191320390101,17295108856058584449,1081294995096010832,10511218040449814773,12689745274488754614,8022492145065852433,16239510633062665817,2158043001057804672,1482599868081764745,16249235399208132945,15125507702527037056,12186161047046490359,1233511926835917960,15553338672503131669,5517437004670077175,1034918981061658081,1521672299914548193,1562849131541685582,13382040573226081038,16129956490683353045,1737821976099753617,16077729585157276127,18139319635243241633,4945479937163246451,17357243586984145583,15923516295239268893,5787605638888137183,9295677296961658458,144827680235065360,16235781681457520708,3594159342035539282,1157448276768862739,224621709098082113,16964515418027016301,2737829107517707249,16941447694140435435,16260279417986531002,1156883804692746637,4747315304552587038,14549474503682918669,4249702730001091473,2742113589889200314,2168103553162721448,9610929449221877990,11268764791281702534,1736279911630596550,17950784894437232744,3579257110641315313,7595617744432038529,9405862956771076457,17908080159891153038,9824791925046524701,16215304047911100300,9260901565643755649,16743008960201680955,14070926155311878976,1809946512771309976,17609320290335593839,1468419292619934237,17980254134707761580,14404953157932781837,16236287121799430970,1156883804706247047,7367348091184340750,2117191063643709999,3007868879240849078,11002821008475906694,2056651751375352287,7718229041245151455,11435019135736528858,13600746323001840927,2157444689950675086,12463990732662634536,9608449151686779359,4628357921167710549,4506147511956791097,13261843695122124425,14636119039348861824,2228017543475047304,3364788302888702178,2174090642080721710,15604922002756998370,2456117791011173055,2309822901501682261,9287173596414861102,1537801324392004578,6161230538608759063,4628357924128920920,7597642329573864505,7531372590568775047,2159590978302740175,16751530139493126025,7748082568481245490,1004505639912692872,7021504861921785990,15499006658871386226,13332658902441227601,16593837360262232947,2123479690456276338,7455178560141812182,16072050341601638535,16102175645179537504,10923347519726976673,8582767945348675479,11580380500907817080,9509129019578513203,7814272312507970423,17537498917828238179,7714684410778335517,2932370256338492915,16470948899548768035,2158231621377242720,1592136899371504428,13173788859879340088,13969941379884656961,13969937910508757635,16084986035032490932,1266707837046330817,2920911055465519241,10392965465296050472,17957140999435793315,17950021306678547254,16125452897163176221,2203297715198146209,13970052971189875167,4127843266712607041,13013480064524426132,15294753487594858794,12991548887806534139,16108206338522750532,1736279936235313089,11965484430041937080,1227261280507727169,17529339108976496904,16756801264750767133,6364686085357575666,6980354079464116456,954221852059240522,17357343683592147169,63396801412185117,3405617982712190993,1289238139169019576,7748561623190724398,16090027985588722795,4054518812716600513,17295159901663999048,9225624502908633009,626554631007210271,15564589848194712323,9286664452777086732,2159560134107300319,3351155171302322329,14636127081747624415,9225264545123922664,2157479632526392078,9561195041078175948,17501138699657734171,2283871320191135921,342357141821795851,70964610922990600,11212560956536238107,12950584521031004592,16436733122755173123,2644821670206381601,13032560466645101102,17438749253199273456,5756183137454529821,207742974721924736,1517189372874467762,6345916257136611409,266750627320976773,4521477172173159048,17890582455826314040,2160199360464816413,7721464135103037338,3524146714938935449,18176397168786846184,1301788844251171011,2456399145298092626,2309822901501682261,3402484379570791438,11664900476678458184,4594785056332231816,2899799914778190412,16235004768060302638,1013843466846674513,17357014663683180261,4674821204335410461,1217402434097272081,7214210896846999893,2162972004641267817,1514587562800644325,16171614757353218062,16509656652375203320,7949100862735864561,16505944512943955472,15122829254163750656,2158985503474573160,2158364762409141933,17302356842207371197,1517729657650405728,16505148263162307997,16072799315173442822,16212147153992031953,6056779518971872178,16505979955093460240,1517432583294672641,9812813576465092693,16090831452954157535,2159546737723721185,11337778934908323950,6093122481992736080,640037855394877520,49009562817782239,16119773665602569487,1103646745482005729,18438264563229740805,364599121176031412,17316605008138963791,2157471187772498256,3314896986946199599,2157470851919962171,4895664712320082015,16214389221493706981,137382968930930257,16149486609099207710,1860238524814545169,6367841732793815381,17908266909947715854,17620603702921363229,2159633569077497629,13771436225987983535,6697379678259206984,16216997573004747038,16070444750317760080,5408244669148938193,5859497704200410432,16140652570335974677,16077901195979386882,4972782405312332546,361666071347134693,292179882116252686,6003032573143474526,1517802485145723150,3942090104265576677,319806090480846515,64317229549796382,13083219370613402398,16960192531330367166,16963651940047884693,675236255305218539,16072381220527141132,9857849563369412817,17428656839506124556,8133232676492587198,12695076765312661169,5260401972909639965,207113003802484587,15276541948807274398,12695076765317652352,17951680127365255353,829808980521595181,8133367578690089183,7622010275485890224,11279437368712912654,3906481704900697592,9332886553934856678,17345331519174312320,1237918578473576205,16747032590816498664,593132778213793548,3312136800453055624,16108399548890384513,16071237678913324209,12950241597235693842,3310401505075404419,14466636194890442929,4074782998265826456,15123022647966352268,12682944996898498713,4234633653907222704,10428520424834763459,807178417655593227,1283857903855686102,16109630979942254166,6959106216160049922,7250534675923525524,18261846961618817270,823524374222067322,16275760983898284502,18194293964295511539,16098223379120718559,1047934497618355568,2512843018559296223,9377302614106103696,18196434116426129163,16590256208461130603,3730735742844007360,7188980608258293564,5072115679032075204,7164912406397580390,11022032519787246047,1586980135404595599,12691952317823639403,7143517373617040230,17982649161493464164,17513728546151023512,3784133291633173037,7503805610642656067,14068006033579509307,3211680007381462514,4653716792472642271,3312694671937761601,795380311923460592,4337579912823290171,8010826508497194820,3959441618620385790,15122881467122467524,5282689237401859146,17344541038848111071,5116897610019661581,13335771959325175289,4671413886426286992,10840409544054726411,3678672208855797972,801371555191222495,16190998246195180016,5405639348968206833,16069121775493778640,16126554701703417634,17308141529177328369,2512876930620986157,13023604039708701874,3665794533289558243,9204588793232835714,4950664666176666944,2158516980352276510,811776990896882877,9236306970083291359,9331600828405874820,2512784616251268741,16081936673419613333,17523739583791924530,1046579898925479693,951746119140391808,16082543471575127059,17378814213110546178,4299815104107700075,17613846702253716403,7747022692815946882,17601391479207461619,17639788251085358210,17428728805893041693,5494325524499920059,13167469141122640686,16090040005391748420,2198962524651487794,11270148623642669892,12617328147501123366,16228218352693550608,8198622877204738319,13898551750633288570,3635584072656598789,2936596147732354162,2571804212178326798,1020278766370168846,2171494968431053841,2729566348767150049,4675225769404915998,1886486157007828043,9084479597996805886,9430884163984960034,8547297948588910305,7621951379288381031,2052991068436575900,9489581085117855655,10102382359495017520,14364263115826803620,13275328059803143304,3665804970851336307,16254386005593887871,1289028093784913724,11761840346563599294,16657142055230203703,1664841409195620144,8318222039296119335,8391146545644846963,11666477463517177654,1454085948063278919,12911247842069509239,4818693427002048881,17523807911203287155,1176342275646702637,9463239261010740225,8575895684228526815,4803708174526061363,3693853441134375348,11749509023857329007,4873920053998400419,1446023685802796083,16450317606961533982,5406287791225821266,11831311222501481500,12318239951969712142,13405029714572948388,4818708736440544787,8775098815723991318,11270757622060771782,14401113021275662790,4259344703489800817,9524536467271402247,13913381624648776263,14362979862876999192,12915039746016119864,4818633085689278579,4091739667506795642,2053003580699886476,18310458620470835111,5464200338556916736,15227976885637264459,2025576425814897995,17514116575322387531,3721286814237160493,3320201873342899373,2010045888076381717,4674952114938584592,8133329532231942625,2166255495635132520,1518065883777202400,1004458916742234878,9098079887054528919,5900030375393038816,337870052039831902,4635013206353665556,1009947613918549473,13713548694519897604,3310678018642479329,3992226132104446997,4818630836603221927,1690026299446588539,4352514029062008311,6213918810555770038,5424150852382585799,7235719857313891039,9058791733459355236,16461909337715283188,5971567694523876144,13434483136616938357,5971545727420017715,14063674290637823798,4644669104907629890,17511318833505043214,3767872652769506605,4486487078480815018,4950664640494578732,4964143216479756062,5436090685437697867,12487146216003769588,10733262283401874349,2185572989724610372,3323694873154954530,16289047423517335584,14343384332543271504,145260964589212965,10257039269156757538,383379169815626836,4616772496926188078,16074777603497854292,16177353665524550226,2513102190723219027,16506838463171059778,3694131819895080258,18326468381823735828,5405639326321431557,5422338350474986672,3312979052136317952,17574388447069265077,1503344746203116743,928394793369789764,5900311795605836002,2454710829101240958,1521693504653282849,2490018169643929829,1162492569413758501,1521690376812945536,5971500311131608354,3039739391852291422,2451121763524681760,360904669030208304,17487756014310993397,6783304007342486829,2603958133331099937,2500102261266982974,12686115706079177554,1301788859547386803,2371754394030355497,16286755619337277978,4765567230960734739,14070304344276476446,6783866532154067779,16090028080208219684,207814779504249938,7869122127875405538,16077971759384440355,1018345877608997474,5631720608436725028,6783590799438323745,63678276606765089,2966626065237299938,2309823302059566126,2315175724597518625,8134136590319363086,16461861007583899876,9647356316439608867,2342295670130377857,13260899854330290050,2442103415631777411,2612723455747850820,12862986714869547496,16735975873796262692,2586549092897791522,16070846715768493358,1217398950096425681,2442378517001086290,135809481770008833,4746827130575660580,26481738899391522,1513228037777399297,2455061997627134032,1157449164945182240,361713075235316242,16285581530700594706,2440989348466860305,63473784172175646,2462910868921583749,16285687427414031891,16622966643171601,63643177722176072,2309820092577304802,1157739710074724366,6782508867111739406,6998015623311533537,4818623234082799842,1958543714618056204,12682611815651091490,16289768419184738817,3323686418543338012,12827063736961471003,15546476867113]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w285,w3,w1,w0,w5,w2,w4],[w3,w55,w0,w33,w5,w2,w4],[w3,w55,w9,w1,w0,w5,w4],[w3,w55,w1,w0,w5,w11,w2,w4],[w3,w1,w0,w33,w5,w2,w4,w12],[w3,w1,w33,w5,w2,w4,w12],[w10,w3,w1,w0,w33,w5,w2,w4],[w10,w3,w1,w33,w5,w2,w4],[w3,w1,w0,w196,w5,w4],[w159,w3,w1,w0,w5,w2,w4],[w159,w3,w1,w0,w5,w2],[w3,w60,w1,w0,w5,w2,w4],[w23,w3,w1,w0,w5,w258,w2,w4],[w3,w1,w0,w5,w258,w2,w4],[w300,w3,w1,w0,w5,w2,w4],[w3,w1,w0,w5,w2,w4,w135],[w281,w3,w1,w0,w5,w2,w4],[w23,w107,w3,w0,w5,w2,w4],[w23,w3,w9,w1,w0,w5,w4],[w23,w3,w1,w0,w5,w11,w2,w4],[w42,w23,w3,w1,w0,w5,w2,w4],[w23,w3,w1,w0,w5,w2,w4,w12],[w10,w23,w3,w1,w0,w5,w2,w4],[w23,w3,w1,w0,w5,w2,w4,w37],[w3,w1,w379,w0,w5,w4],[w3,w1,w0,w5,w2,w4,w446],[w107,w3,w1,w5,w2,w4,w12],[w10,w107,w3,w1,w5,w2,w4],[w3,w1,w25,w0,w5,w2,w4],[w1,w25,w0,w5,w2,w4],[w3,w1,w0,w77,w5,w2,w4],[w212,w3,w1,w0,w5,w2,w4],[w3,w1,w0,w5,w2,w4,w277],[w3,w39,w1,w0,w5,w2,w4,w12],[w10,w3,w39,w1,w0,w5,w2,w4],[w3,w1,w390,w0,w5,w2,w4],[w171,w3,w1,w0,w5,w2,w4],[w3,w1,w0,w5,w29,w2,w4,w12],[w10,w3,w1,w0,w5,w29,w2,w4],[w3,w1,w0,w5,w266,w4],[w291,w3,w1,w0,w5,w2,w4],[w280,w3,w1,w0,w5,w2,w4],[w15,w3,w1,w0,w5,w2,w4,w12],[w10,w15,w3,w1,w0,w5,w2,w4],[w3,w1,w0,w194,w5,w2,w4],[w3,w364,w1,w0,w5,w2,w4],[w3,w1,w376,w0,w5,w4],[w3,w1,w0,w5,w2,w4,w203],[w3,w1,w0,w5,w2,w203],[w95,w3,w1,w0,w5,w2,w4,w12],[w10,w95,w3,w1,w0,w5,w2,w4],[w3,w9,w1,w114,w0,w5,w4],[w3,w9,w1,w0,w418,w5,w4],[w332,w3,w9,w1,w0,w5,w4],[w3,w9,w1,w0,w5,w427,w4],[w49,w3,w9,w1,w0,w5,w4],[w3,w9,w1,w0,w5,w11,w4],[w42,w3,w9,w1,w0,w5,w4],[w3,w9,w1,w0,w5,w4,w12],[w10,w3,w9,w1,w0,w5,w4],[w3,w9,w1,w0,w5,w4,w37],[w3,w1,w394,w0,w5,w2,w4],[w326,w3,w1,w0,w5,w2,w4],[w3,w1,w0,w5,w435,w4],[w3,w227,w1,w0,w5,w2,w4],[w3,w1,w0,w396,w5,w2,w4],[w3,w1,w392,w0,w5,w2,w4],[w3,w1,w0,w5,w422,w2,w4],[w49,w3,w1,w0,w5,w11,w2,w4],[w49,w10,w3,w1,w0,w5,w2],[w49,w3,w1,w0,w5,w2,w37],[w3,w1,w0,w26,w5,w2,w4],[w1,w0,w26,w5,w2,w4],[w3,w1,w0,w5,w2,w4,w65],[w3,w1,w0,w5,w2,w65],[w3,w1,w63,w0,w11,w2,w4],[w3,w1,w63,w5,w2,w4,w12],[w10,w3,w1,w63,w5,w2,w4],[w47,w3,w1,w0,w5,w11,w2,w4],[w47,w3,w1,w0,w5,w2,w4],[w3,w186,w1,w0,w5,w11,w2,w4],[w3,w186,w1,w0,w5,w2,w4],[w42,w3,w1,w0,w11,w2,w4],[w3,w1,w0,w5,w11,w2,w4,w12],[w10,w3,w1,w0,w5,w11,w2,w4],[w3,w1,w0,w5,w2,w4,w158],[w80,w3,w1,w0,w5,w11,w2,w4],[w80,w3,w1,w0,w5,w2,w4],[w42,w3,w71,w1,w0,w5,w2,w4],[w3,w71,w1,w0,w5,w2,w4],[w42,w3,w184,w1,w0,w5,w2,w4],[w3,w184,w1,w0,w5,w2,w4],[w3,w1,w0,w5,w2,w4,w100],[w140,w3,w1,w0,w5,w2,w4],[w42,w36,w3,w1,w0,w2,w4],[w3,w97,w1,w0,w5,w2,w4],[w3,w1,w0,w5,w2,w4,w276],[w36,w3,w1,w0,w5,w2,w4,w12],[w36,w3,w1,w5,w2,w4,w12],[w10,w36,w3,w1,w0,w5,w2,w4],[w10,w36,w3,w1,w5,w2,w4],[w88,w3,w1,w0,w5,w2,w4,w12],[w88,w3,w1,w0,w5,w2,w4],[w3,w113,w1,w0,w5,w2,w4,w12],[w3,w113,w1,w0,w5,w2,w4],[w176,w3,w1,w0,w5,w2,w4,w12],[w10,w3,w1,w0,w5,w2,w12],[w3,w1,w0,w5,w2,w12,w37],[w3,w1,w0,w255,w5,w2,w4,w12],[w93,w3,w1,w0,w5,w2,w4,w12],[w93,w3,w1,w0,w5,w2,w4],[w3,w1,w0,w5,w24,w4,w12],[w3,w1,w0,w5,w24,w4],[w10,w3,w30,w1,w0,w5,w2,w4],[w3,w30,w1,w0,w5,w2,w4],[w10,w3,w1,w372,w0,w5,w2,w4],[w10,w3,w76,w1,w0,w5,w2,w4],[w3,w76,w1,w0,w5,w2,w4],[w10,w3,w1,w0,w5,w70,w2,w4],[w3,w1,w0,w5,w70,w2,w4],[w10,w3,w1,w0,w421,w5,w2,w4],[w111,w3,w1,w0,w5,w2,w4],[w3,w371,w1,w0,w5,w2,w4],[w3,w1,w242,w0,w5,w2,w4],[w210,w3,w1,w0,w5,w2,w4],[w3,w228,w1,w0,w5,w2,w4],[w3,w1,w0,w243,w5,w2,w4],[w3,w1,w241,w0,w5,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 561) (nx := stop_x_7) (decHints stop_P 7717 [2386380184310907106,1017829046624521768,279924669107282400,2153316616819835106,2441265603937178942,5630258342750727665,2170858034130247969,16235780006420486629,12745360737382178384,16149367166860529153,2167387440171458065,9084434883197412962,16223902239799009890,4486223143713333281,12746363578093806914,1303337852640628210,17429619343749169682,4943574996794532588,12332032440561593643,509491840367337761,4766411678974094834,1018976860329083902,4909562371669219300,12558866179497012720,12052760885294457890,2469980803365487031,4791086882478748084,12974342834510638799,2612336282816293393,3110595648056075236,16292654227570967076,5310223636746136816,2468784770428089012,3036582011557913636,359811671766739754,580386798619730978,2498282051397099748,2370056969603100900,1014736387840231378,11212563263315120613,1946084220765216272,6779340366389829952,16213207426837386722,2675671502280531492,4800302711427700014,16221440159467586274,1518035584022750241,16079453761928553742,6512027285319457634,1521342962242404158,16176947612968363301,14992453748119887888,3311907008124477282,301149835147216086,229122696938774894,17338313229168861211,1450795560848533517,9822366283831734302,16226525399200168016,1672964764954886351,5188211704194261249,3316058556868339752,4620738160491368469,1576275331749118433,16167385239744677118,9015629214186467877,16308345819361369904,1946685340773392818,1018130373242002176,16285494544661868065,16285827702925091346,16285619945125847986,16301625346655158801,1017851028044946177,9079505347536627680,2171213179604963298,1289531623628811761,13033738246367076430,1014736112224137970,2729566348767011301,1011586987310048542,1433585118596882459,16173254198946750801,1973964289481907731,1735889245767671316,1614437281374058462,17489132148648732021,195627436989298701,1314511399038304804,2557027400267465330,8009403596752516321,4675054357480083989,1977558417711178870,1018131283415560930,2604807187903705377,2378468504750460514,146105404217565473,16079047910954769186,8277354569066160498,15433259924969955618,16265369196370732059,15122844003364156017,3106950626897309178,7124485819761041947,12332859207200162238,13112830321517265634,12961687529431965170,2369243202799013361,2185337750855752481,16236080349037274450,1450724096385687567,16235777795585860126,16236288449829805648,3323673984058138863,2607060962977787424,2171911686356609582,1993435601267730404,2363873790890492642,16482658063886460078,12185366357417926187,1034105327972527657,1086790362247091839,17358281322331979286,16257151405371262253,1013888291470180511,4264356552446448917,17590499261510853344,2163382880122648365,8277335120648150513,63438458339909381,16068992101828227807,12690048644420405618,6778405016222248433,8432435056950837680,2085479382149039999,16220568734441275617,3312145738245341503,6780159540944101335,2828735570879166208,12689742840165597919,18308555397236985377,16239452551445012993,2440966471981014561,16230445489576730910,1274256040684232229,16220609220127612942,2314867667527147759,8277405976234958894,17812708250965172083,5889110582559367012,8277465634259001175,2828743369507874685,8151834671151007502,1953233413586038263,9328940852315623440,6276641780287959169,9430274996035683039,1232615973151699381,122072284210135312,5436653008440915063,8039485738751568923,8277588824644793254,2468502235095609791,5148927320274448868,2172183137904302875,2171268344015031845,16285264995839729633,6796462206434295317,4653264306458075105,5842265058981343892,5158750845811970273,6779193070139747831,5124609591036262068,17614213945496703038,9314362182919813165,2614008305507480705,1307189692623447106,6584456626724364308,1765767300265559396,13271532168524415554,2537184902388920496,3766777865271059492,12746360310199950148,1233513375632335914,13380199982253280789,4619292307961263113,16239458955999465698,1288678274245070373,8061815939094602065,1517185644519063072,63614315702641170,2440966460204262625,2172390189661413662,4909547735033004852,1301593352941810099,8377631351596323360,4734181513689675588,12695700682333949507,1234288801626763057,9805532730538283011,2428358515556031233,4734157544558377619,1016463604412462114,16509654291774128355,13925096368052982043,6779263438847155317,2829394416353636444,6637256784651059935,2675734191892925988,16221440175502594318,1576823791186485279,2166761789463857406,1144229113055221221,1441626999061781248,1233464997480870942,2676596290558955029,18307185133255267630,16231784506336625154,2462994974876259620,3351486408799092245,16461261249750360350,11176602135918048288,1307191896770142788,4991499457601172498,16461861088619939646,506986972071859312,4725084223831131932,379517415553405663,8078362624499400721,12979625674497205732,2614816446436521025,5377830363062813710,16502848214473051719,2185569518785264836,5840694888825364048,12686740266085834910,14718010195208900101,13021107965556215036,7279424829045268548,337870624707162203,43629329887375387,11171654258168388507,1585372647722254768,12745292912508540416,1780626763193682792,11189670124771128758,5060126206846417334,3124192265641892635,12780090509827461211,6569569177272770578,1989231607738904924,12707850840662896132,12150710256469429,12725775826184854427,3098577701302895033,6641431769555600816,1989231607736392747,12690600454210165531,13093372459545090821,11173906330345125125,12695102121070074625,5273140877397662465,13382923161119436379,11187417432380735761,16145428717522656030,5900030353917141056,16145426538627928350,16460111753051643409,6660760343836962289,1017692428059959777,17760277141547906646,14296045008114332973,6583143744837262869,16284154715982646474,16284155432026371746,16120966895378588833,13660226409249139858,3124243610263561970,10036869696119147355,15801716218324226783,13310585175761734860,15914772071618310418,2166997474130078490,11592825078876585162,16436812302966729611,16080934202664959842,5971567446450651650,16097356553149592652,13158218174257279138,4733763290041268665,11212562961832456219,4928141039223546591,1442862747397239835,3312877579969017514,12228579907661456442,6498123278246403937,7651041012816518043,12689829159002153695,4701787705199212985,16107737533053665713,16112501749368142242,9164334535700755362,7646537096700930041,12818376134433637087,12876277016830325425,12804219401049584057,4734439087602408265,3313141247533926836,4873703604733225881,2166711474706859163,8799454357112364532,1920026370368225505,1851289172941320603,13403192544299033614,3313031462594937273,3313146490681707082,16306993365141007097,16235776695869788752,12745776275401088592,16248461757429845537,143572188482842149,5918259317188911618,1288625776107786466,2166761789497411326,5918544708964001106,6778447414989705185,16511694036422246944,2184776257768710048,72655745579307345,6129982200663313924,189769462757795154,153195110220292610,4901112810639254062,2386380166381052384,18311706470879854880,1018954950826533126,2340185297433730592,2676279617221698606,2399892898532573246,18085042670412064,12745768460443050500,10438817412146007587,1445972423707320842,4765617939720458254,11736171877446512609,2585384021777320746,423620093591683297,2441265600734110754,3538186792197048350,1310004599429747537,4769412267389297166,3077051532564370658,2395400030335966190,2442162851559722529,3778570610152766194,16303630659845444319,1965419774326555056,3580892367945105631,1300999204043350586,16073661714585018910,11736973569900288929,3324748881880755425,2516363287926547937,16999749479414281185,2173740685212720683,16943208867264717226,12838391317418340629,1300183439029170722,12689786896232082190,2639156858001208242,359753756350433822,16229616195785069554,17459098898419297056,3310393476760361773,1883251980884454251,16073661675930266206,16330805632062856353,18311935021639946914,2317715716699054338,10028936648972122926,11181858302648512786,18309985351568927531,3052897260487750148,4264330410285326754,3311980396662366689,503859871400244923,12546380811180306706,11791371776007779810,2172057591946075938,15794884374050234167,12048097545250054882,3967155299619955262,12718132924493521463,16078593542526094890,12624467327713222834,16304123751173432115,11396990157743338400,1254395306618010170,6368409315881128230,16750873153691104860,6982864656515630689,9480016729241153768,1595969809877966467,12889036606203438614,449229919813899823,1084920860544017987,17914341206626399848,7621951397437123357,18187938075569447779,877629635283096287,16110798593108749814,18189976133363600306,5827534524315872758,7458206397298344841,7334641433925746990,16215278727224010283,16105348134829416834,16213240480871252930,1159078830121491969,16213487799044202734,423727274716430399,1301854910523843102,17503273100624912974,1302351918231120685,2390051442869868568,2836742097185399073,5055117023745700982,3058631213206005319,3130485698240583534,2381877679317758583,3108148045248479873,3310447414030250226,12838401557296915052,4734025667605312034,3594630009137061699,12817863234287446578,12911242785492952610,3310957521683636406,7679445901361930876,16290085973595971339,9431134142931853840,2572183406636041186,9304738835355542302,3711570558784406034,3313110267934696328,12116967966541668281,9404046582898000610,16307783411122168412,1216554713064018448,2309822901501616770,2159530870488408846,3297669826228467771,10583420265777998607,16334822654003359148,1092173661800489638,9287111217005428267,8207913843136185055,3537329572026609939,16321293726236157751,14443650326194260784,3653418171977817992,1299028007078470540,16765826056355731287,521067043014937712,13224946161811579459,13529621607086632445,14042085697260367352,8206247308668303140,2820012226119891064,176223393221316112,2414271617944220130,12961691929185842913,1154344294145987250,16144859379907304976,135809541146214946,2801797717445972500,4192888661728960544,17835857472873439279,1005115097933407021,8206135962022072932,3310914186732484488,3323953535412742685,2916206245018963498,2318834980578469934,5828270543159311150,12745893802620883170,16352838128624471587,2500389768557178497,12878880060159944798,9791536846756246178,3310463614408909342,2657420844831023835,11390287438994674014,3305956735900672482,16240497215580594590,7401135343403930064,1013980440113339930,10643760260657008925,16070248734941942880,10723879310850593746,1903733627689489119,3522231752109187614,18309997972251398940,16330616289990009358,5136183911662150146,8278209244571772772,12332845968299006642,2842442231824394098,8246339892172427494,2387314494791348706,10173053612350894721,5561372084925508386,12080640083011991207,13434943881106072135,12063087174172437178,11754503737997815750,3056438548135109158,11757252895309964898,11685325003933516455,18026455488422666076,3157831664779029805,12838391618736886054,16299006720727400994,10537718539227926960,12745804742389836330,3036109142883445538,9451413098392629498,12020915695516328834,11863794487267614627,4195723873845420258,4238779203259670003,11749506765877912354,5053789551498306099,7041156406782845540,17466406510529766955,4477811554517164829,2536901401760556580,17508907715944139570,2333217826747357197,1622287707520936802,16308667005319995467,4772773677657638209,16304354786340455363,5423251506141217345,10956687800358970079,2172465815543358020,2469136169415078731,7070759605766604356,13146965116487622882,1315581497401829809,2620574236219203364,2450530708546604582,364179000681755163,188590493588653326,2308863024076562434,698304305333014544,9290744688818990,2314333301101716191,15194901167669782054,1964393169080672301,3757167838408999456,16328674854665143412,4766288641018561089,2171053063329162276,15194900750822297126,1021738644977070639,2442666107831450082,8516920368905246194,14933411580214465247,7179546133694713390,16099856101606304555,2500309469922993874,2450507554445517535,17812512640649277023,3312083732142429229,16112598772146119230,3310896146545353890,2387879207652483821,3310879249271759118,4846560523222311502,11832207959829718839,3058192942597480718,9402023378580617054,16081711132630479330,4860547402060408290,8319061289786831939,3635292284408474407,1020665711412326947,15798107938718821879,13262522607312186866,599234379075049506,5236467592654755864,9227457512961089922,2842586049888656929,2583712357191381736,6498128777911431730,16729221882448834746,2172748400081893408,2458519143672849128,17827255992066122943,3004712508775089453,11974493258578341408,16076559506833043682,18243504718072670434,2554521627147498210,3310957570196413230,3310394469847851630,2371137721426108462,17330464845322979407,3310759276470809645,146475698506281510,43629252197384927,14041979212089909983,3004466766837636901,2427611289211514354,2428038999653540575,16334043417037513790,16347822741039231536,4117098419743559200,2171511490807607843,3310781115445457635,16297152812822637418,17492898100763827777,4810737523886087197,1446784961796682795,3613370331886772959,4265949741859747889,8277407569180704843,11736181906235121441,17449430182935866183,3110811823438608941,5444044968856527538,3310753568178582195,298382296483112158,16438731425686135074,3102488533800207394,4848721089392419883,12332055014943601076,3090277632556835810,17162641908055544864,5756408748832830114,8443681003580792603,16265369774580711650,12817720500321168162,360880736513696178,2494433502800250126,1201089051747167776,2378430666104692864,68362745376017922,2317707576644476448,2315417703602462240,2548525991079846691,3594680790440653331,16087774529396622130,3738606589883627682,2500027975548493354,17503279499613238179,2246724815506920493,18024287776922350259,17402051347695675181,17500754684567078925,2498550972527213218,9376928422620045960,2441759285833806465,613019713657811186,18021187038161907944,1311166121254003376,3106959349527929505,11718616108430926514,2530506447248073780,4657252683180816958,3072847886206120257,4265085998557370930,2442169334535291818,9546538264287257789,11827611662612214947,11685227681353598114,3310749025898735652,1027423559479861822,72146518387905066,3314896720457900513,26790632174522402,16222159240268472610,11538791659707834402,11809091810384470558,5630030300509380088,11695470593492197409,2571803949376083426,16321856566768574478,1019271649367206060,1018163302773034538,2387240035643564324,8690854333817953890,12283716822083439466,2916215872016247462,17601507670427623774,12991551084434428546,12392430792612110916,1517942739788836339,6054161381464998702,5413821553774510562,16293482639282541026,1928067380174564340,1296493406639474190,2309822901506676706,16072821370889167198,2000124974679271666,16290643629890743054,9089356267344765872,1975777]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 278 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w3,w1,w22,w0,w5,w2,w4],[w53,w3,w1,w0,w5,w2,w4],[w3,w1,w0,w7,w5,w2,w4],[w40,w3,w1,w0,w5,w2,w4],[w3,w1,w0,w5,w6,w2,w4],[w3,w1,w0,w6,w2,w4],[w19,w3,w1,w0,w5,w2,w4],[w19,w3,w1,w0,w2,w4],[w3,w1,w0,w5,w2,w4,w61],[w3,w55,w1,w0,w5,w2,w4],[w3,w1,w0,w33,w5,w2,w4],[w23,w3,w1,w0,w5,w2,w4],[w107,w3,w1,w0,w5,w2,w4],[w3,w39,w1,w0,w5,w2,w4],[w3,w1,w0,w5,w29,w2,w4],[w15,w3,w1,w0,w5,w2,w4],[w95,w3,w1,w0,w5,w2,w4],[w3,w9,w1,w0,w5,w4],[w3,w1,w0,w5,w2,w4,w448],[w49,w3,w1,w0,w5,w2,w4],[w3,w1,w63,w0,w5,w2,w4],[w3,w1,w0,w5,w11,w2,w4],[w42,w3,w1,w0,w5,w2,w4],[w36,w3,w1,w0,w5,w2,w4],[w3,w1,w0,w5,w2,w4,w12],[w10,w3,w1,w0,w5,w2,w4],[w3,w1,w0,w5,w2,w4,w37],[w102,w3,w1,w0,w5,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 278) (nx := stop_x_8) (decHints stop_P 2164 [5655250626888351355,3387268206752891121,16699644820631644106,15125272415419923472,15127846006074885332,18208118418079579260,12698967179369975760,386780706748032963,5844316679979749903,1034333563326354924,14389255654415359023,8959847121386727351,14230345427676649413,12698808453841751831,17366226585506538481,17863444016473944448,211923964501130128,3413252437499690767,5727551847686071037,17722496945471430911,17693897601195130785,358439785379378437,11669868671423083103,2243624254148499999,14479441507507239125,15256541468078700127,18066429734592762804,18066425334164254500,4553975788935527329,17848814391506630866,8959847558016891792,3393813125630456639,4548230410546409973,18357433852480437961,12862836062794460051,17960336053457184698,10327685615763977539,17688155497006862175,10663520698970219277,8715507304861269359,1295136165134071695,2525947160570853618,13226856021255839522,16694895695342581683,8024986927817314071,6048709829777727326,14197597205383720789,6998014925853110151,9174067587113967581,17417100121916043602,8500567352482180951,15941401126417333423,15064113101109632781,17873975310644655037,15986368900727697783,15984633789651597439,9979862383160111325,1115620829749304747,12992654559845476272,16125127161269188071,18293377454652218657,17657476201793697274,12951751641655263049,18289360388337229267,3593606274215525333,4313669838693408249,2158034691789664635,12745484345736749491,12745551918389792275,1520219635844769722,1518083701397082389,17374745656376038677,17698902423570693043,12966110970955046761,13492666770921222369,3321321503671956467,12966209766762430943,11519780776494505457,17560086881537920792,4302047081194123699,5722933213047504699,8063611274631295993,17689001525247457968,17561129211958916505,5899622443046499085,14047313384806866768,12948470281384227349,1057014532611422643,2157930050646879218,16077476402961292133,18302874155712912896,3521721706398577949,4317865397648470967,8888908329369107259,6795652515864371698,9939821784552522738,8285390769161045253,2062405017265894113,12335007789648768033,2950168584136088050,1004327108088019440,3107816478584406419,121914953816990210,1015474984776178466,17372042986297315707,3404187297711579432,5708590368762572311,11523724208333885942,1926047371875786271,2208162263242133278,17328534215692584885,15851754993149337529,265777312552813552,1970588955749036268,6871982664519325099,644396822876493304,1990311439301412101,17367883405112295198,8003179116863090802,17415546165012855796,1159447182159503116,1707175427813610863,16254350816926436885,1617319946412676025,2184775419043106574,2215557805447714065,2508261086129684734,1016883520978624943,1015475383183545295,17371315397802975645,1970781479244980618,16241933958657209313,16239119209509819315,1946049544512740016,1947209921749545439,12817615151773389232,9358211736632897047,2216630776808549905,14619189376022138827,1014668577008524798,16126002029606789547,1015475729704287280,1747130696536562479,16261106357286071358,10331028107522743792,13785606767689068831,5401134269804387160,6778402881620734384,1707111996263694768,5627475393880645438,16269286633887583547,12330326372942093809,1014736112962326955,13964871754015708645,2161589144358424049,15208077378227129097,6129784768450917835,1583853505283579711,17009618172260605791,5268632366712015311,17393739308682101228,1554268647887800093,10511290594757254641,12801796339312172536,6796179576010907161,2945824601603446705,16265064450655105645,1923646985865862642,5553979448557957612,3390807956549606065,16079344952096619356,12758875724120526737,13839975199863873020,1247745500572039950,1516572327122329429,13043864822315241583,1554268549877402298,1923566640451227120,2498125760234073039,11664077849348877519,12632063348585507604,2384569669934767890,16937496685057061215,2243392880148159516,4268868467111427602,15922372987246788833,3321864179760673249,16080843399202808258,11248903498519096225,2049028527726464785,5730753347398944760,11302379185724423041,17999128063320376079,11664092225211375536,1085794086649732606,1086228638009466355,12646558682022924059,12817157617462750739,17384140349998046705,10287083022742290746,9996601306375196475,9633726591640252895,17776234924150558635,14551829189191957277,1016038764618576353,12842907055577578232,17486102906287342259,17506038315348048669,14951696457723448324,16078567637427335864,1445078107864245824,4674473908553587407,14636119599596048918,2414352841678400289,16072804676403257217,16226742005220122033,16941962226356327347,17425094486913626337,2025525878737277398,17425361402016055519,1004807521327636769,16078405102194138244,2157718860212338609,1004797631858351916,17502100638941322372,3022979329929010997,14328678781264577471,12370020735558269363,4331890763277433660,2364219326634181087,16104017740634649295,16099644678600245121,6637737068941916736,8943574430112989663,2157816987036802849,12333585236301570043,12370027747846517419,11249414263102336411,12817000087640783538,3079549411892523299,13970126590513363634,11821372563664288558,2159390861215576653,2860568749353852924,3251019630556083535,15122826602253373919,15123011811028049396,17049285838849884694,17492279112214781426,13915879603624407776,13168360326986426354,2245803260771480249,7562017820395926777,12723196266728948191,13565087454147976697,2157976068188453561,2157718860591128506,13969931515721855532,12365524668171135784,15761544122983164706,17875557897501471003,13382119573354911863,12854384372110504490,16237430659857981943,16433061995690719666,2445817565115234993,1015423036328301023,11249413705142444328,4259827579188587298,9331930247026384370,4674492659506719505,2449608806779959998,1707112461141008699,2148743748938489742,2169240916175436606,1014329237125932018,16261128999988370587,13249904743131390031,179448506]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 28 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w3,w1,w0,w5,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 28) (nx := stop_x_9) (decHints stop_P 56 [13118840179423973243,1115715118277800439,1115570524680610289,2265587894363797426,17643150061893313535,12322410498222869762,2183473954324414031,12330378230731771819,33318946140463]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18374460495448453671
def wit : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [11, 4]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [13, 8]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 12]⟩, ⟨.and, [17, 14]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 4) (p2 := 5) (p3 := 7) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127620__k13

theorem PEqualNP.Outside.V_meta_127620__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374460495448453671 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374460495448453671 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127620__k13.upper, PEqualNP.Outside.V_meta_127620__k13.lower⟩
