import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127629__k13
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
def w0 : Nat := 18374966859414961920
def w1 : Nat := 12297829382473034410
def w2 : Nat := 18446462603027742720
def w3 : Nat := 17361641481138401520
def w4 : Nat := 14757395258967641292
def w5 : Nat := 18446744069414584320
def w6 : Nat := 17361641477096079360
def w7 : Nat := 18229723555195321596
def w8 : Nat := 868082078099242236
def w9 : Nat := 3674993371882992384
def w10 : Nat := 14699973487531969536
def w11 : Nat := 6076574518398440532
def w12 : Nat := 17361376567555522560
def w13 : Nat := 18442521884633399280
def w14 : Nat := 3472328296227680304
def w15 : Nat := 4042322160
def w16 : Nat := 18422818335611355050
def w17 : Nat := 18085043208171727530
def w18 : Nat := 1080880407521591040
def w19 : Nat := 289360692699747412
def w20 : Nat := 1080880403494997760
def w21 : Nat := 14973571339666640844
def w22 : Nat := 18442521884617670400
def w23 : Nat := 67555025218437360
def w24 : Nat := 5787213827046133840
def w25 : Nat := 13889313184910721216
def w26 : Nat := 18085043209519168250
def w27 : Nat := 868082074056920076
def w28 : Nat := 1085086035472220160
def w29 : Nat := 18229445395933298688
def w30 : Nat := 18422537230001766400
def w31 : Nat := 6124988953138320640
def w32 : Nat := 14757395255531667456
def w33 : Nat := 18432388630850633676
def w34 : Nat := 3689348813882916864
def w35 : Nat := 11574427654092267680
def w36 : Nat := 18158790778715962368
def w37 : Nat := 3688504376926679856
def w38 : Nat := 17577817561837401072
def w39 : Nat := 17578661995559780352
def w40 : Nat := 18084767257870336000
def w41 : Nat := 18442240478376099840
def w42 : Nat := 225176545447116
def w43 : Nat := 13889313181676863488
def w44 : Nat := 17294086455919964160
def w45 : Nat := 18446518897164091392
def w46 : Nat := 278159262022908
def w47 : Nat := 868082077290777804
def w48 : Nat := 71776119077928960
def w49 : Nat := 4340410373518458108
def w50 : Nat := 18229723550950883328
def w51 : Nat := 12297641735351828480
def w52 : Nat := 12320347724212513530
def w53 : Nat := 18446687779573189836
def w54 : Nat := 264913582878960
def w55 : Nat := 57421771435671756
def w56 : Nat := 18226345803934399728
def w57 : Nat := 6147507294877799760
def w58 : Nat := 14757395259776105724
def w59 : Nat := 18420003542893920160
def w60 : Nat := 723401728380766730
def w61 : Nat := 13527612320434006698
def w62 : Nat := 17339123139398922400
def w63 : Nat := 18226291996584102912
def w64 : Nat := 18374686483949813760
def w65 : Nat := 18422724877122972330
def w66 : Nat := 281470681743360
def w67 : Nat := 47851476196393130
def w68 : Nat := 70369817935872250
def w69 : Nat := 70932776479359228
def w70 : Nat := 723401731075648170
def w71 : Nat := 1083695196212432650
def w72 : Nat := 3526372316402430192
def w73 : Nat := 4340410370284600380
def w74 : Nat := 4919131752989213764
def w75 : Nat := 6148820867675914240
def w76 : Nat := 14754017507706719424
def w77 : Nat := 18226067696211984384
def w78 : Nat := 18442240478360371200
def w79 : Nat := 4244438268
def w80 : Nat := 3472328295419215872
def w81 : Nat := 18216212550151634124
def w82 : Nat := 18442520853841248000
def w83 : Nat := 281406257299440
def w84 : Nat := 1085102592318504960
def w85 : Nat := 3688504376923534080
def w86 : Nat := 9838263505978427528
def w87 : Nat := 14738254668489084040
def w88 : Nat := 14770906264011328764
def w89 : Nat := 14973571340471959500
def w90 : Nat := 17216961135462248174
def w91 : Nat := 17294087486712115440
def w92 : Nat := 17365863605790044400
def w93 : Nat := 1080880407537319920
def w94 : Nat := 1084258154755919628
def w95 : Nat := 12321754755499010730
def w96 : Nat := 12659524727630441130
def w97 : Nat := 14703351238792891404
def w98 : Nat := 14757170082422194176
def w99 : Nat := 18084954904991541930
def w100 : Nat := 18374702976624234240
def w101 : Nat := 18374742559042843392
def w102 : Nat := 18397485201154441040
def w103 : Nat := 18429010879589711808
def w104 : Nat := 18446515585744306176
def w105 : Nat := 275951648832250
def w106 : Nat := 280375465148160
def w107 : Nat := 281105609588650
def w108 : Nat := 281251638476748
def w109 : Nat := 868294004923223244
def w110 : Nat := 3684563667122271010
def w111 : Nat := 3689292520605548544
def w112 : Nat := 3722844848079385514
def w113 : Nat := 5497853135693827148
def w114 : Nat := 12658122850304700330
def w115 : Nat := 13889313185719185648
def w116 : Nat := 14699974363705298124
def w117 : Nat := 14757183328101338124
def w118 : Nat := 17361429550272098352
def w119 : Nat := 17577817558600397568
def w120 : Nat := 18062524867779689130
def w121 : Nat := 18229498378649874480
def w122 : Nat := 18374689782484697856
def w123 : Nat := 18374967735588290508
def w124 : Nat := 18374967890207113200
def w125 : Nat := 18388477864458649392
def w126 : Nat := 18442521880591077120
def w127 : Nat := 18446727516610621680
def w128 : Nat := 18446742978492890880
def w129 : Nat := 187647121205930
def w130 : Nat := 264913582817280
def w131 : Nat := 71777214277877760
def w132 : Nat := 578721385399494824
def w133 : Nat := 1084258158795096012
def w134 : Nat := 1446803457839486036
def w135 : Nat := 2459565876494606882
def w136 : Nat := 3742548397101429744
def w137 : Nat := 5787125522518507520
def w138 : Nat := 5787390436101386480
def w139 : Nat := 6872211557990727680
def w140 : Nat := 11596945995831746800
def w141 : Nat := 12659337080509235200
def w142 : Nat := 12731870419501494448
def w143 : Nat := 13522827173100698538
def w144 : Nat := 14699973488387620608
def w145 : Nat := 17307597460963651632
def w146 : Nat := 17348130476094714048
def w147 : Nat := 17510262536618963712
def w148 : Nat := 17577817558603543344
def w149 : Nat := 17721934948970067440
def w150 : Nat := 18014673391583296000
def w151 : Nat := 18158738002157816832
def w152 : Nat := 18229498378649862144
def w153 : Nat := 18229670572478745804
def w154 : Nat := 18229670572478758140
def w155 : Nat := 18229723554386857164
def w156 : Nat := 18374966855136706560
def w157 : Nat := 18374967941746720764
def w158 : Nat := 18378908608601456640
def w159 : Nat := 18446650250148948650
def w160 : Nat := 18446727512315658240
def w161 : Nat := 18446727516610560000
def w162 : Nat := 211930866303168
def w163 : Nat := 225176545459452
def w164 : Nat := 277953103592652
def w165 : Nat := 281406257299200
def w166 : Nat := 3377751276650748
def w167 : Nat := 13511005043687472
def w168 : Nat := 48038393173158570
def w169 : Nat := 67555029245030640
def w170 : Nat := 67818908009165040
def w171 : Nat := 361695345157406720
def w172 : Nat := 864704326822591488
def w173 : Nat := 922126094231669964
def w174 : Nat := 1081145317077876720
def w175 : Nat := 1148435428713435120
def w176 : Nat := 3472328299461538032
def w177 : Nat := 3684000708578784032
def w178 : Nat := 3689345503322124336
def w179 : Nat := 3689348595698578176
def w180 : Nat := 3732415143318664140
def w181 : Nat := 4539697694678990592
def w182 : Nat := 6072070850050544708
def w183 : Nat := 6126114870230537556
def w184 : Nat := 6147694899049332720
def w185 : Nat := 6148914689804861440
def w186 : Nat := 6845575888801652480
def w187 : Nat := 8102099357864587376
def w188 : Nat := 11719107999768421026
def w189 : Nat := 12249977906276641280
def w190 : Nat := 12252792698994076170
def w191 : Nat := 12295014589755599520
def w192 : Nat := 12320160764286075120
def w193 : Nat := 13455272147612773034
def w194 : Nat := 13892690936171643084
def w195 : Nat := 13902824189954408688
def w196 : Nat := 14105489262375863040
def w197 : Nat := 14178673874376610900
def w198 : Nat := 14757170083281174528
def w199 : Nat := 14757382013288497344
def w200 : Nat := 14757394382794312704
def w201 : Nat := 14757395259237129436
def w202 : Nat := 14757448241684217084
def w203 : Nat := 14767528512750406896
def w204 : Nat := 14771750482783227084
def w205 : Nat := 14916149568230969088
def w206 : Nat := 16927600443031988906
def w207 : Nat := 17294086455935693040
def w208 : Nat := 17316604797659443280
def w209 : Nat := 17361376567555584240
def w210 : Nat := 17361588498421825728
def w211 : Nat := 17361654726817545468
def w212 : Nat := 17365019232399323388
def w213 : Nat := 17365863666171248640
def w214 : Nat := 17510051430386381568
def w215 : Nat := 17510262532592370432
def w216 : Nat := 17577605424812667648
def w217 : Nat := 17578605701473959936
def w218 : Nat := 17940362863843014904
def w219 : Nat := 18062249259728240640
def w220 : Nat := 18157383380992961194
def w221 : Nat := 18229723554993205488
def w222 : Nat := 18377781652132396810
def w223 : Nat := 18378344610675883788
def w224 : Nat := 18378344610691612668
def w225 : Nat := 18389322302270537472
def w226 : Nat := 18419722480234004480
def w227 : Nat := 18422817605466914560
def w228 : Nat := 18442505391958978800
def w229 : Nat := 18442521880339415040
def w230 : Nat := 18445336677350834170
def w231 : Nat := 18446744069616700428
def w232 : Nat := 3435973836
def w233 : Nat := 92719754007636
def w234 : Nat := 225176545451228
def w235 : Nat := 228475080331212
def w236 : Nat := 275608051448490
def w237 : Nat := 4222124651642880
def w238 : Nat := 16888756317192444
def w239 : Nat := 22518341739479120
def w240 : Nat := 22606302669721680
def w241 : Nat := 22782911724974320
def w242 : Nat := 23925373025976320
def w243 : Nat := 57421774858276044
def w244 : Nat := 67553994426286080
def w245 : Nat := 67555025202708480
def w246 : Nat := 70644695842880250
def w247 : Nat := 216176084926922496
def w248 : Nat := 217020518463700992
def w249 : Nat := 360293469173863680
def w250 : Nat := 360568345738673920
def w251 : Nat := 361419386266080596
def w252 : Nat := 578721385433180842
def w253 : Nat := 790956753599204090
def w254 : Nat := 864704326872923904
def w255 : Nat := 868082073854803968
def w256 : Nat := 868294004923173900
def w257 : Nat := 868294008965496060
def w258 : Nat := 935637099275357436
def w259 : Nat := 1081092385900908492
def w260 : Nat := 1081144286285725440
def w261 : Nat := 1083959766197927850
def w262 : Nat := 1084258157989777356
def w263 : Nat := 1084258158798241788
def w264 : Nat := 1085099281151364108
def w265 : Nat := 1085102528146640640
def w266 : Nat := 1152640029898506240
def w267 : Nat := 1152657617521213440
def w268 : Nat := 2459707163738808994
def w269 : Nat := 3038287259199220266
def w270 : Nat := 3529750067663352060
def w271 : Nat := 3617008641903833650
def w272 : Nat := 3674993375305596672
def w273 : Nat := 3675205508907725808
def w274 : Nat := 3688504380361867248
def w275 : Nat := 3746770585305219072
def w276 : Nat := 3761688988118963284
def w277 : Nat := 4323521617201265664
def w278 : Nat := 4539697697900265216
def w279 : Nat := 4543075445939912460
def w280 : Nat := 4553208699722678064
def w281 : Nat := 4554053136729247488
def w282 : Nat := 4557430887737720832
def w283 : Nat := 4991190446555546948
def w284 : Nat := 5788621201930014800
def w285 : Nat := 5832250510525092080
def w286 : Nat := 5836471947981967440
def w287 : Nat := 6076574516983627776
def w288 : Nat := 6126396328022201600
def w289 : Nat := 6130618538577384788
def w290 : Nat := 6147501797319659600
def w291 : Nat := 6147506951280416000
def w292 : Nat := 6510615555426900570
def w293 : Nat := 6868094230541131600
def w294 : Nat := 8309197389526217472
def w295 : Nat := 9838301035402668714
def w296 : Nat := 9838826464521914506
def w297 : Nat := 9982380893111093896
def w298 : Nat := 11574438692158220970
def w299 : Nat := 12153149036796881064
def w300 : Nat := 12297829379609722880
def w301 : Nat := 12297917687000640170
def w302 : Nat := 12317532931495078640
def w303 : Nat := 12320347724207270570
def w304 : Nat := 12320435685142756090
def w305 : Nat := 12321567108377804800
def w306 : Nat := 12370169555294268074
def w307 : Nat := 12587190075172781822
def w308 : Nat := 12610271374108307200
def w309 : Nat := 12655308057587265440
def w310 : Nat := 12657946198299774720
def w311 : Nat := 12943542831852598176
def w312 : Nat := 12948046500200494000
def w313 : Nat := 12948869965690413216
def w314 : Nat := 13474975696904305408
def w315 : Nat := 13527405908887011328
def w316 : Nat := 13889313185112837324
def w317 : Nat := 14051445242213696256
def w318 : Nat := 14178673876263027908
def w319 : Nat := 14468034566537382024
def w320 : Nat := 14699973487545339084
def w321 : Nat := 14719114078010526788
def w322 : Nat := 14754017508565516272
def w323 : Nat := 14757170082422246604
def w324 : Nat := 14757320200119158920
def w325 : Nat := 14757451553103989964
def w326 : Nat := 14770906264816647420
def w327 : Nat := 14771737443262513392
def w328 : Nat := 14771750698387243008
def w329 : Nat := 14771750701823216844
def w330 : Nat := 14916149569036287744
def w331 : Nat := 14970193588405718976
def w332 : Nat := 14973359357260730112
def w333 : Nat := 14973571336431996672
def w334 : Nat := 14974415773995368448
def w335 : Nat := 14974415777431342284
def w336 : Nat := 15875412990549347328
def w337 : Nat := 15914838024376868060
def w338 : Nat := 15986934255957377024
def w339 : Nat := 16204198715729174752
def w340 : Nat := 16927600444109941482
def w341 : Nat := 16981644463210933162
def w342 : Nat := 17294086451893370880
def w343 : Nat := 17341937932116357290
def w344 : Nat := 17361640450346250240
def w345 : Nat := 17361641477904543792
def w346 : Nat := 17361641541520588800
def w347 : Nat := 17361644788515864576
def w348 : Nat := 17361654722775220224
def w349 : Nat := 17361658038237327600
def w350 : Nat := 17362485914911113216
def w351 : Nat := 17364456273855836410
def w352 : Nat := 17365019228356214784
def w353 : Nat := 17365598692207165440
def w354 : Nat := 17365810674613076172
def w355 : Nat := 17365863670213570800
def w356 : Nat := 17564306556793713600
def w357 : Nat := 17577817557744746496
def w358 : Nat := 17578661999602102512
def w359 : Nat := 17651002169795826772
def w360 : Nat := 17651002172490708212
def w361 : Nat := 17721757996317431040
def w362 : Nat := 17940089119807373312
def w363 : Nat := 18014674465325120250
def w364 : Nat := 18017488184300730890
def w365 : Nat := 18062513142518968320
def w366 : Nat := 18062524866437491370
def w367 : Nat := 18062525211377072890
def w368 : Nat := 18081952508102574080
def w369 : Nat := 18082228416801733360
def w370 : Nat := 18085032171453214960
def w371 : Nat := 18134583560003824554
def w372 : Nat := 18158790778732477692
def w373 : Nat := 18162168529976884236
def w374 : Nat := 18172301783759649840
def w375 : Nat := 18215934597048041472
def w376 : Nat := 18216212550154779900
def w377 : Nat := 18226345799690747904
def w378 : Nat := 18229445395933363452
def w379 : Nat := 18229723349036891340
def w380 : Nat := 18229723551152999436
def w381 : Nat := 18374702976624295680
def w382 : Nat := 18374967890207112960
def w383 : Nat := 18379188984066604800
def w384 : Nat := 18379189044211875840
def w385 : Nat := 18388477864455503616
def w386 : Nat := 18389322297992282112
def w387 : Nat := 18391855615732154364
def w388 : Nat := 18397292786619535440
def w389 : Nat := 18423944604885647360
def w390 : Nat := 18429010879577128704
def w391 : Nat := 18432107379212156928
def w392 : Nat := 18432388626559008768
def w393 : Nat := 18432388629994982604
def w394 : Nat := 18432388630837264128
def w395 : Nat := 18442296759627546624
def w396 : Nat := 18442521884381737200
def w397 : Nat := 18443084903290503168
def w398 : Nat := 18443353128293105664
def w399 : Nat := 18443366322432704256
def w400 : Nat := 18445055228143861760
def w401 : Nat := 18445320141726740720
def w402 : Nat := 18445331179792694010
def w403 : Nat := 18445335603609009920
def w404 : Nat := 18445336677345591210
def w405 : Nat := 18445899635877805824
def w406 : Nat := 18446479155831767040
def w407 : Nat := 18446518892869189632
def w408 : Nat := 18446639212082995360
def w409 : Nat := 18446687775278235648
def w410 : Nat := 18446742974197923840
def w411 : Nat := 18446744072277895850
def w412 : Nat := 18446744073709486080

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
def s0_d_1 : List (List Nat) := [[w26,w7],[w60,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w4,w3,w26],[w60,w4,w3],[w1,w3,w7],[w27,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 4 [4112]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w1,w4,w3]]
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
def s1_d_1 : List (List Nat) := [[w1,w142],[w340,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w1,w90,w3],[w74,w1,w3],[w1,w25,w3],[w14,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w1,w4,w3]]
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
def s2_d_1 : List (List Nat) := [[w90,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w1,w90,w3],[w4,w90,w3],[w90,w3],[w135,w4,w3],[w74,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [14]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 5 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w1,w4,w3]]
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
def s3_d_1 : List (List Nat) := [[w4,w339],[w337,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w4,w90,w3],[w135,w4,w3],[w35,w4,w3],[w24,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w1,w4,w3]]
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
def s4_d_2 : List (List Nat) := [[w1,w4,w3]]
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
def s5_d_1 : List (List Nat) := [[w1,w318],[w188,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w35,w1,w4],[w60,w1,w4],[w1,w25,w4],[w27,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w1,w4,w3]]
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
def s6_d_1 : List (List Nat) := [[w271,w1],[w11,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w1,w4,w26],[w24,w1,w4],[w1,w4,w7],[w14,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [16]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w1,w4,w3]]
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
def s7_d_2 : List (List Nat) := [[w1,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 13599952493558414524
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,16,32,128]
def s8_QM : List Nat := [1,2,64]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 7 5 3 8 4681 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w187,w4],[w113,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w86,w4,w3],[w74,w4,w3],[w35,w4,w3],[w24,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [16]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w1,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [12816]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 7318461065330714
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,16]
def s9_QM : List Nat := [1,4,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 8191 3 13 8192 67117057 549755813887 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 : List (List Nat) := [[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [142]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 119910169762726314
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,32,128,256]
def s10_QM : List Nat := [1,4,16,64,512,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [190]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 182961526633267850
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,128,512]
def s11_QM : List Nat := [1,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 4095 4 12 4096 68736258049 281474976710655 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := [[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 198724365850903234
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (71777214294589695,4,[1,2,0],false) := mkSlice (w := 0) s12_B s6_B s6_L (by decide +kernel)
def s12_Z : List SliceD := [(71777214294589695,4,[1,2,0],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,6,7,9],[0,2,3,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,64,128,512]
def s12_QM : List Nat := [1,4,8,16,32,256,1024,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 4095 4 12 4096 68736258049 281474976710655 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [110]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 215613122155512574
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
def s13_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,16,32,64,128,512]
def s13_QM : List Nat := [1,256,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 241509215155913562
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (3689348814741910323,4,[3,0,2],false) := mkSlice (w := 0) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
def s14_Z : List SliceD := [(3689348814741910323,4,[3,0,2],false),(6148914691236517205,4,[2,1,3],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,3,[0,3,1],false)]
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
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(1,0,2)]),(0,[(1,0,1)]),(2,[(1,1,2)]),(2,[(1,0,2),(1,1,2)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,16,64,256,512]
def s14_QM : List Nat := [1,4,32,128,1024,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 8 8 1023 6 10 1024 1127000493261825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,5,4,8,9,2,3,10,6,7]]
def s14_d_3 : List (List Nat) := [[w4,w3,w16,w13],[w20,w4,w3,w16],[w114,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 3 [554]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 3 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w4,w3,w0,w16],[w1,w4,w3,w0,w13],[w20,w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 3) (nx := s14_x_3) (decHints s14_P 21 [666837597922665251,5439875]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 3 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 3) (nx := s14_x_4) (decHints s14_P 16 [7340972949509497134,34647]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 264027556895392682
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s15_B s4_B s4_L (by decide +kernel)
def s15_Z : List SliceD := [(1085102592571150095,3,[0,3,1],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,32,128,256,512]
def s15_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := [[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 481329554681366190
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s16_B s7_B s7_L (by decide +kernel)
def s16_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,3,[3,2,0],true)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,0,2)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,5,7,9,10],[0,4,6,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,32,128,512,1024]
def s16_QM : List Nat := [1,16,64,256,2048,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 4 4 511 7 9 512 18049651735527937 9223372036854775807 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s16_d_3 : List (List Nat) := [[w1,w4,w218,w0],[w1,w314,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 2 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w86,w1,w4,w3,w0],[w74,w1,w4,w3,w0],[w189,w1,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 2) (nx := s16_x_3) (decHints s16_P 8 [856772868]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 3 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 3) (nx := s16_x_4) (decHints s16_P 16 [1432177761641845284,122910]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 552262331160725418
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (1085102592571150095,4,[3,0,1],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
def s17_Z : List SliceD := [(1085102592571150095,4,[3,0,1],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,32,128,256,512,1024]
def s17_QM : List Nat := [1,4,16,64,2048,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [110]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 2233256542012841726
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s18_B s5_B s5_L (by decide +kernel)
def s18_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096]
def s18_QM : List Nat := [1,256,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [94]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 3082760984134691528
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (12297829382473034410,4,[3,1,2],false) := mkSlice (w := 1) s19_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s19_B s4_B s4_L (by decide +kernel)
def s19_Z : List SliceD := [(12297829382473034410,4,[3,1,2],false),(17361641481138401520,4,[0,1,3],false),(14757395258967641292,3,[0,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,1,2)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,6,7,9,11,13],[0,1,2,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,64,128,512,2048,8192]
def s19_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,1,2,5,3,4,6]]
def s19_d_3 : List (List Nat) := [[w269,w25,w4,w0],[w55,w1,w25,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 2 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w1,w25,w4,w0],[w1,w10,w4,w3,w0],[w55,w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 2) (nx := s19_x_3) (decHints s19_P 9 [13724886100]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 3 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 3) (nx := s19_x_4) (decHints s19_P 11 [8464462254264750]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 3093457196460944110
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,8,32,64,128,512,2048,8192]
def s20_QM : List Nat := [1,16,256,1024,4096,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3 : List (List Nat) := [[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 9272490169774014638
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s21_B s4_B s4_L (by decide +kernel)
def s21_Z : List SliceD := [(14757395258967641292,3,[3,2,0],true)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,5,7,15],[0,4,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,32,128,32768]
def s21_QM : List Nat := [1,16,64,256,512,1024,2048,4096,8192,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [14]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 9475718203972813696
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s22_B s6_B s6_L (by decide +kernel)
def s22_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[7,8,9,15],[0,1,2,3,4,5,6,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [128,256,512,32768]
def s22_QM : List Nat := [1,2,4,8,16,32,64,1024,2048,4096,8192,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 4095 4 12 4096 68736258049 281474976710655 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [110]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 11005276566626932922
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (17361641481138401520,4,[3,1,0],true) := mkSlice (w := 4) s23_B s3_B s3_L (by decide +kernel)
def s23_Z : List SliceD := [(17361641481138401520,4,[3,1,0],true)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,4,5,7,11,12,15],[0,2,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,16,32,128,2048,4096,32768]
def s23_QM : List Nat := [1,4,64,256,512,1024,8192,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [110]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 12172289627275438316
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s24_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := []
def s24_d_3 : List (List Nat) := [[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 12306273760625339080
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,64,128,512,2048,8192,32768]
def s25_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := []
def s25_d_3 : List (List Nat) := [[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 12316407014408104684
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := fun _ h => by cases h
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s26_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := []
def s26_d_3 : List (List Nat) := [[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 12465028069888666876
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s27_B s4_B s4_L (by decide +kernel)
def s27_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192,32768]
def s27_QM : List Nat := [1,2,256,512,4096,16384]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_3 : List (List Nat) := [[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 1 [0]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 12605767705760411376
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s28_B s3_B s3_L (by decide +kernel)
def s28_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[4,5,6,7,9,10,11,13,15],[0,1,2,3,8,12,14])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [16,32,64,128,512,1024,2048,8192,32768]
def s28_QM : List Nat := [1,2,4,8,256,4096,16384]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [110]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 12609708415564820222
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
def s29_Z : List SliceD := []
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := fun _ h => by cases h
def s29_C : List (Nat × List (Nat × Nat × Nat)) := []
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192,32768]
def s29_QM : List Nat := [1,256,4096,16384]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 0 0 15 12 4 16 18764998447377 281474976710655 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := []
def s29_d_3 : List (List Nat) := [[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T : Nat := 13617967166949997820
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s30_B s5_B s5_L (by decide +kernel)
def s30_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[2,3,4,5,6,7,10,11,12,13,15],[0,1,8,9,14])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [4,8,16,32,64,128,1024,2048,4096,8192,32768]
def s30_QM : List Nat := [1,2,256,512,16384]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_4 : List (List Nat) := [[w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 1 [190]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 919629807699046
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (71777214294589695,6,[0,2,1,4],false) := mkSlice (w := 0) s31_B s14_B s14_L (by decide +kernel)
def s31_Z : List SliceD := [(71777214294589695,6,[0,2,1,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,2,5,6,10,14,16,17],[0,3,4,7,8,9,11,12,13,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,4,32,64,1024,16384,65536,131072]
def s31_QM : List Nat := [1,8,16,128,256,512,2048,4096,8192,32768,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_6 : List (List Nat) := [[w1,w4,w3,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 1 [8702]) s31_cfg (LevelN_nil true s31_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 7 := lowSearch s31_B s31_l_6 (by decide +kernel)

def s32_T : Nat := 2157971958639274
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,16,20),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s32_B s17_B s17_L (by decide +kernel)
def s32_Z : List SliceD := [(71777214294589695,5,[0,1,2,4],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,3,5,7,9,11,13,15,16,17,18],[0,2,4,6,8,10,12,14,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,8,32,128,512,2048,8192,32768,65536,131072,262144]
def s32_QM : List Nat := [1,4,16,64,256,1024,4096,16384,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_5 : List (List Nat) := [[w1,w4,w3,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 1 [254]) s32_cfg (LevelN_nil true s32_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 6 := lowSearch s32_B s32_l_5 (by decide +kernel)

def s33_T : Nat := 7582481295011898
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (3689348814741910323,6,[2,0,3,4],false) := mkSlice (w := 0) s33_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (281470681808895,5,[2,3,0,1],false) := mkSlice (w := 0) s33_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (71777214294589695,5,[0,4,1,2],false) := mkSlice (w := 0) s33_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (12297829382473034410,5,[4,1,3,2],true) := mkSlice (w := 1) s33_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s33_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_5 : SliceProp true s33_R s33_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s33_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_6 : SliceProp true s33_R s33_T (6148914691236517205,4,[2,3,1,4],false) := mkSlice (w := 0) s33_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_7 : SliceProp true s33_R s33_T (187647121205930,4,[1,3,2],true) := mkSlice (w := 1) s33_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_8 : SliceProp true s33_R s33_T (225176545447116,4,[2,3,0],false) := mkSlice (w := 2) s33_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_9 : SliceProp true s33_R s33_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s33_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_10 : SliceProp true s33_R s33_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s33_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_11 : SliceProp true s33_R s33_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s33_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_12 : SliceProp true s33_R s33_T (9838263505978427528,4,[4,2,3],true) := mkSlice (w := 3) s33_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_13 : SliceProp true s33_R s33_T (5787213827046133840,3,[4,1,3],true) := mkSlice (w := 4) s33_B s7_B s7_L (by decide +kernel)
def s33_Z : List SliceD := [(3689348814741910323,6,[2,0,3,4],false),(281470681808895,5,[2,3,0,1],false),(71777214294589695,5,[0,4,1,2],false),(12297829382473034410,5,[4,1,3,2],true),(14757395258967641292,5,[0,2,3,4],false),(18446462603027742720,5,[0,1,2,3],false),(6148914691236517205,4,[2,3,1,4],false),(187647121205930,4,[1,3,2],true),(225176545447116,4,[2,3,0],false),(14355442858917939,4,[0,2,4],false),(71776119077928960,4,[0,1,2],false),(3689292520605548544,4,[0,2,3],false),(9838263505978427528,4,[4,2,3],true),(5787213827046133840,3,[4,1,3],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_13
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,0,3)]),(10,[(3,1,2)])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,3,4,5,12,13,14,15,17,19,20],[0,2,6,7,8,9,10,11,16,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,8,16,32,4096,8192,16384,32768,131072,524288,1048576]
def s33_QM : List Nat := [1,4,64,128,256,512,1024,2048,65536,262144,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 18 18 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[12,13,2,3,6,0,8,10,1,5,9,7,17,20,4,18],[19,11,21,22,24,25,27,16,23,26,14,15,28]]
def s33_d_3 : List (List Nat) := [[w1,w145,w59,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
def s33_x_3 := toC16 s33_d_3
theorem s33_n_3 : 1 = s33_d_3.length := rfl
def s33_d_4 : List (List Nat) := [[w55,w1,w3,w59,w2],[w167,w67,w23,w3,w2],[w23,w1,w3,w125,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 1) (nx := s33_x_3) (decHints s33_P 4 [28424779]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_x_4 := toC16 s33_d_4
theorem s33_n_4 : 3 = s33_d_4.length := rfl
def s33_d_5 : List (List Nat) := [[w1,w4,w3,w0,w59,w2],[w1,w4,w3,w0,w222,w2],[w67,w14,w3,w0,w2],[w67,w23,w4,w3,w2],[w67,w4,w12,w3,w0],[w1,w3,w0,w125,w2],[w23,w14,w1,w3,w0,w2],[w54,w14,w1,w3,w0],[w167,w23,w1,w3,w0,w2],[w23,w1,w4,w12,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 3) (nx := s33_x_4) (decHints s33_P 78 [725326174235413249,8592325323822989793,11574497393359917425,5772223152913798443,1592891177247551787,12805337628802093489,29030]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_x_5 := toC16 s33_d_5
theorem s33_n_5 : 10 = s33_d_5.length := rfl
def s33_d_6 : List (List Nat) := [[w35,w1,w4,w3,w0,w2],[w60,w1,w4,w3,w0,w2],[w4,w3,w0,w16,w2],[w67,w1,w4,w3,w0,w2],[w67,w4,w3,w0,w2],[w14,w1,w3,w0,w2],[w1,w3,w0,w33,w2],[w1,w4,w3,w0,w13,w2],[w23,w1,w4,w3,w0,w2],[w1,w4,w12,w3,w0],[w54,w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 10) (nx := s33_x_5) (decHints s33_P 360 [9386823456864318772,1295630504070166681,12984815902179149108,16376276285847257669,6776229760785790017,801132630954337026,3764501186102736670,3784312533999178757,86751665875858484,16362726040819077664,2315606744040687424,803806642897465358,12683612103367946635,7357106779390201357,7927001676783922017,145929271096508898,2454747687692403170,16216935738137445653,18464174062511984,10962080695235663268,2381887133831996041,16249411185770658738,2068874646325866674,12786256558875688545,2202515504483963163,13166116792328827233,16651884694218694934,16]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_x_6 := toC16 s33_d_6
theorem s33_n_6 : 11 = s33_d_6.length := rfl
def s33_d_7 : List (List Nat) := [[w1,w4,w3,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := levelStep_fast (nl := 11) (nx := s33_x_6) (decHints s33_P 37 [10050674488056695598,16544912055939076995,9807883119140514596,2201]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 8 := lowSearch s33_B s33_l_7 (by decide +kernel)

def s34_T : Nat := 13089333744402606
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s34_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (71777214294589695,4,[0,1,4,2],false) := mkSlice (w := 0) s34_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (225176545447116,3,[3,2,0],true) := mkSlice (w := 2) s34_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (71776119077928960,3,[0,1,2],false) := mkSlice (w := 16) s34_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (9838263505978427528,3,[4,3,2],true) := mkSlice (w := 3) s34_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_5 : SliceProp true s34_R s34_T (11574427654092267680,3,[4,3,1],true) := mkSlice (w := 5) s34_B s7_B s7_L (by decide +kernel)
def s34_Z : List SliceD := [(281470681808895,5,[0,1,2,3],false),(71777214294589695,4,[0,1,4,2],false),(225176545447116,3,[3,2,0],true),(71776119077928960,3,[0,1,2],false),(9838263505978427528,3,[4,3,2],true),(11574427654092267680,3,[4,3,1],true)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_5
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,2,3,5,7,15,17,18,19,21],[0,4,6,8,9,10,11,12,13,14,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [2,4,8,32,128,32768,131072,262144,524288,2097152]
def s34_QM : List Nat := [1,16,64,256,512,1024,2048,4096,8192,16384,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 6 6 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[4,0,5,3,7,1,6,8,2,9,11,10,12,13,14]]
def s34_d_3 : List (List Nat) := [[w54,w1,w4,w103],[w1,w25,w117,w0],[w162,w1,w4,w103],[w268,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
def s34_x_3 := toC16 s34_d_3
theorem s34_n_3 : 4 = s34_d_3.length := rfl
def s34_d_4 : List (List Nat) := [[w1,w4,w3,w103,w2],[w54,w1,w25,w4,w0],[w1,w25,w4,w103,w2],[w181,w1,w25,w4,w2],[w162,w1,w25,w4,w0],[w55,w1,w25,w0,w2],[w1,w117,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 4) (nx := s34_x_3) (decHints s34_P 8 [1232369222]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 7 = s34_d_4.length := rfl
def s34_d_5 : List (List Nat) := [[w67,w1,w4,w3,w0,w2],[w129,w1,w4,w3,w0],[w1,w25,w4,w3,w0,w2],[w1,w25,w4,w0,w2],[w27,w1,w4,w0,w2],[w55,w1,w4,w3,w0,w2],[w42,w1,w4,w3,w0],[w23,w1,w4,w3,w0,w2],[w54,w1,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 7) (nx := s34_x_4) (decHints s34_P 60 [1540234431260786963,11532462385509976099,1153946112575545568,4688725646536214576,802]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_x_5 := toC16 s34_d_5
theorem s34_n_5 : 9 = s34_d_5.length := rfl
def s34_d_6 : List (List Nat) := [[w1,w4,w3,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 9) (nx := s34_x_5) (decHints s34_P 41 [4684043093289214432,1157717595813710192,3320192930810056731]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 7 := lowSearch s34_B s34_l_6 (by decide +kernel)

def s35_T : Nat := 241712212490238970
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s35_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s35_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (3689348814741910323,5,[3,0,2,4],false) := mkSlice (w := 0) s35_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_3 : SliceProp true s35_R s35_T (6148914691236517205,5,[2,4,1,3],false) := mkSlice (w := 0) s35_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_4 : SliceProp true s35_R s35_T (1085102592571150095,4,[0,3,4,1],false) := mkSlice (w := 0) s35_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_5 : SliceProp true s35_R s35_T (17361641481138401520,4,[4,3,1,0],true) := mkSlice (w := 4) s35_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_6 : SliceProp true s35_R s35_T (18374966859414961920,4,[4,1,2,0],true) := mkSlice (w := 8) s35_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_7 : SliceProp true s35_R s35_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s35_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_8 : SliceProp true s35_R s35_T (57421771435671756,4,[0,2,4],false) := mkSlice (w := 2) s35_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_9 : SliceProp true s35_R s35_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s35_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_10 : SliceProp true s35_R s35_T (3689292520605548544,4,[3,0,2],false) := mkSlice (w := 16) s35_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_11 : SliceProp true s35_R s35_T (6148820867675914240,4,[2,1,3],false) := mkSlice (w := 16) s35_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_12 : SliceProp true s35_R s35_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s35_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_13 : SliceProp true s35_R s35_T (93823560602965,3,[2,3,1],false) := mkSlice (w := 0) s35_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_14 : SliceProp true s35_R s35_T (1085086035472220160,3,[0,3,1],false) := mkSlice (w := 16) s35_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_15 : SliceProp true s35_R s35_T (13889313184910721216,3,[4,3,0],true) := mkSlice (w := 6) s35_B s7_B s7_L (by decide +kernel)
def s35_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(3689348814741910323,5,[3,0,2,4],false),(6148914691236517205,5,[2,4,1,3],false),(1085102592571150095,4,[0,3,4,1],false),(17361641481138401520,4,[4,3,1,0],true),(18374966859414961920,4,[4,1,2,0],true),(14355442858917939,4,[0,2,4],false),(57421771435671756,4,[0,2,4],false),(1229782938247303441,4,[2,3,4],false),(3689292520605548544,4,[3,0,2],false),(6148820867675914240,4,[2,1,3],false),(14757170082422194176,4,[0,2,3],false),(93823560602965,3,[2,3,1],false),(1085086035472220160,3,[0,3,1],false),(13889313184910721216,3,[4,3,0],true)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_15
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(0,[(3,0,1)]),(1,[(1,0,3)]),(1,[(1,2,3)]),(1,[(3,2,3)]),(0,[(0,0,1)]),(11,[(3,1,2)]),(9,[(0,0,2)]),(1,[(0,1,3),(1,0,3)]),(1,[(3,1,3),(1,0,3)]),(1,[(1,0,3),(0,1,4)]),(1,[(1,0,3),(3,1,4)]),(1,[(1,0,3),(1,2,3)]),(1,[(3,2,3),(1,0,3)]),(7,[(0,0,2)]),(9,[(0,1,2)]),(0,[(1,0,2),(0,3,4)]),(7,[(2,0,2)]),(9,[(2,1,2)]),(1,[(3,0,3),(0,1,3)]),(7,[(0,1,2)]),(0,[(0,0,3)]),(11,[(0,1,2)]),(7,[(2,1,2)]),(8,[(0,0,2)]),(8,[(0,1,2)])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[1,3,4,5,6,7,8,9,11,12,13,15,17,19,20,22,24,25],[0,2,10,14,16,18,21,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [2,8,16,32,64,128,256,512,2048,4096,8192,32768,131072,524288,1048576,4194304,16777216,33554432]
def s35_QM : List Nat := [1,4,1024,16384,65536,262144,2097152,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 41 41 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[9,7,11,6,15,3,10,13,4,2,0,12,14,8,35,29],[22,1,18,23,16,52,57,17,51,55,56,60,66,67,86,21],[30,54,59,61,63,64,80,151,43,53,58,65,75,199,45,47],[50,62,94,95,215,241,19,31,32,42,44,48,49,68,69,70],[71,102,103,104,123,133,134,168,171,174,180,181,183,192,200,20],[24,26,33,39,41,46,76,77,78,82,83,88,90,91,92,96],[97,98,99,101,114,116,117,118,119,127,128,132,135,140,141,142],[144,145,146,148,152,154,155,157,158,161,163,164,165,166,167,176],[185,186,187,188,194,195,202,203,204,205,207,210,211,216,27,38],[72,73,74,79,81,87,93,100,105,107,108,109,110,111,112,113],[115,120,121,122,124,125,126,129,130,131,136,137,138,139,143,147],[149,150,153,159,160,162,169,170,172,173,177,184,189,190,191,193],[196,201,206,208,209,214,217,218,222,223,224,225,226,227,228,229],[230,231,236,240,5,28,34,37,40,84,85,89,106,156,175,178],[179,182,197,198,212,213,219,220,221,232,233,234,235,237,238,242],[243,244,245,246,247,250,253,255,261,262,263,25,36,239,248,249],[251,252,254,256,257,258,259,260,264,265]]
def s35_d_4 : List (List Nat) := [[w9,w143,w3,w59,w2],[w177,w143,w3,w59,w2],[w140,w1,w4,w40,w0],[w1,w26,w63,w0,w2],[w68,w9,w1,w12,w2],[w1,w336,w3,w0,w2],[w294,w1,w3,w0,w2],[w24,w1,w63,w0,w2],[w112,w143,w3,w16,w2],[w112,w1,w62,w3,w2],[w71,w1,w10,w3,w30],[w10,w3,w99,w16,w2],[w1,w3,w63,w16,w2],[w96,w10,w3,w16,w2],[w10,w3,w30,w65,w16],[w31,w1,w3,w63,w2],[w184,w1,w4,w12,w0],[w1,w192,w4,w12,w0],[w51,w52,w4,w12,w0],[w72,w1,w77,w56,w0],[w1,w3,w77,w63,w0],[w1,w77,w63,w56,w0],[w136,w1,w12,w0,w2],[w28,w136,w1,w0,w2],[w1,w63,w0,w13,w2],[w1,w203,w12,w0,w2],[w23,w1,w63,w0,w2],[w1,w12,w151,w13,w2],[w174,w1,w4,w0,w41],[w1,w3,w151,w82,w2],[w1,w3,w214,w82,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 12 [1253045830987548160]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
def s35_x_4 := toC16 s35_d_4
theorem s35_n_4 : 31 = s35_d_4.length := rfl
def s35_d_5_0 : List (List Nat) := [[w1,w4,w3,w362,w0],[w9,w1,w3,w59,w2],[w20,w1,w4,w3,w59,w2],[w1,w4,w3,w0,w226],[w177,w1,w3,w59,w2],[w1,w4,w3,w226,w59],[w292,w4,w3,w0,w2],[w1,w311,w3,w0,w2],[w293,w1,w4,w3,w0,w2],[w1,w309,w4,w3,w0,w2],[w24,w1,w4,w3,w40,w0],[w24,w10,w3,w26,w0,w2],[w1,w4,w62,w26,w0,w2],[w1,w4,w3,w40,w0,w16],[w1,w4,w3,w26,w0,w30],[w140,w1,w4,w26,w0,w2],[w1,w52,w4,w3,w0,w2],[w68,w31,w1,w4,w3,w2],[w31,w1,w4,w3,w40,w0],[w1,w10,w12,w26,w0,w2],[w28,w1,w10,w26,w0,w2],[w1,w10,w3,w40,w26,w0],[w1,w10,w3,w40,w0,w2],[w1,w10,w3,w40,w0],[w105,w1,w10,w3,w26,w0],[w171,w1,w10,w3,w0,w2],[w9,w1,w12,w26,w0,w2],[w68,w9,w1,w3,w2],[w9,w1,w3,w40,w0,w2],[w9,w1,w3,w40,w0],[w253,w1,w4,w3,w0,w2],[w1,w4,w44,w3,w40,w0],[w1,w4,w3,w364,w0,w2],[w23,w1,w4,w3,w40,w0],[w1,w4,w12,w0,w230,w2],[w68,w1,w4,w12,w0,w2],[w68,w28,w1,w4,w0,w2],[w1,w4,w3,w150,w40,w0],[w105,w1,w4,w3,w150,w0],[w57,w1,w4,w3,w0,w2],[w1,w4,w3,w0,w400],[w68,w1,w4,w3,w40,w0],[w105,w68,w1,w4,w3,w0],[w1,w4,w3,w40,w0,w403],[w250,w1,w4,w3,w40,w0],[w1,w4,w3,w40,w0],[w4,w3,w26,w0,w65,w2],[w246,w1,w4,w3,w0,w2],[w1,w4,w3,w363,w0,w2],[w31,w1,w4,w3,w102,w2],[w1,w4,w12,w0,w102,w2],[w28,w1,w4,w0,w102,w2],[w1,w4,w3,w0,w389],[w137,w1,w10,w3,w0,w2],[w9,w137,w1,w3,w0,w2],[w1,w141,w10,w3,w0,w2],[w9,w1,w141,w3,w0,w2],[w71,w24,w1,w4,w0,w2],[w24,w1,w4,w3,w0,w30],[w24,w1,w4,w149,w0,w2],[w24,w1,w10,w12,w0,w2],[w28,w24,w1,w10,w0,w2],[w9,w24,w1,w12,w0,w2],[w28,w9,w24,w1,w0,w2],[w24,w1,w4,w3,w0,w41],[w1,w4,w3,w0,w388,w2],[w24,w4,w3,w0,w65,w2],[w286,w1,w4,w3,w0,w2],[w1,w4,w3,w368,w0],[w112,w1,w3,w0,w2],[w1,w10,w62,w3,w0,w2],[w71,w1,w10,w3,w0,w2],[w1,w10,w3,w0,w30,w2],[w1,w10,w3,w0,w30],[w112,w1,w3,w16,w2],[w1,w10,w62,w3,w16,w2],[w71,w1,w10,w3,w16,w2],[w1,w10,w12,w3,w16,w2],[w28,w1,w10,w3,w16,w2],[w1,w10,w3,w30,w16,w2],[w1,w10,w3,w30,w16],[w107,w1,w10,w3,w16],[w9,w1,w62,w3,w0,w2],[w9,w1,w3,w0,w30,w2],[w9,w1,w3,w0,w30],[w1,w87,w62,w3,w0,w2],[w71,w1,w87,w3,w0,w2],[w1,w87,w3,w0,w30,w2],[w1,w87,w3,w0,w30],[w110,w1,w62,w3,w0,w2],[w110,w1,w3,w0,w30,w2],[w110,w1,w3,w0,w30],[w1,w4,w12,w16,w13,w2],[w28,w1,w4,w16,w13,w2],[w1,w4,w3,w16,w41],[w1,w4,w343,w3,w16,w2],[w20,w1,w4,w3,w30,w16],[w107,w20,w1,w4,w3,w16],[w1,w4,w62,w3,w0,w30],[w71,w1,w4,w3,w0,w30],[w107,w71,w1,w4,w3,w0],[w4,w3,w99,w0,w16,w2],[w261,w1,w4,w3,w0,w2],[w96,w4,w3,w0,w16,w2],[w1,w4,w3,w16,w228,w2],[w1,w4,w3,w92,w16,w2],[w4,w3,w0,w30,w65,w16],[w4,w3,w0,w30,w65],[w1,w4,w3,w0,w30,w401],[w241,w1,w4,w3,w0,w30],[w1,w4,w3,w0,w30],[w9,w1,w208,w3,w0,w2],[w1,w4,w12,w149,w0,w2],[w31,w1,w10,w12,w3,w2],[w28,w31,w1,w10,w3,w2],[w1,w302,w4,w3,w13,w2],[w31,w1,w4,w12,w13,w2],[w28,w31,w1,w4,w13,w2],[w31,w1,w4,w3,w41,w13],[w31,w1,w4,w3,w41],[w83,w31,w1,w4,w3,w13],[w1,w4,w3,w361,w0,w2],[w31,w1,w4,w3,w82,w2],[w31,w1,w4,w3,w92,w2],[w9,w138,w1,w3,w0,w2],[w138,w1,w4,w3,w64,w0],[w20,w1,w4,w3,w227,w2],[w9,w51,w1,w12,w3,w0],[w1,w4,w3,w365,w0,w2],[w184,w1,w4,w3,w0,w2],[w51,w1,w4,w12,w0,w13],[w1,w192,w4,w3,w0,w2],[w51,w52,w4,w3,w0,w2],[w23,w51,w1,w4,w12,w0],[w1,w310,w4,w3,w0,w2],[w170,w51,w1,w4,w3,w0],[w75,w52,w4,w3,w0,w2],[w1,w4,w3,w77,w0],[w1,w4,w77,w56,w0],[w72,w1,w3,w56,w0,w2],[w72,w1,w56,w0,w2],[w1,w10,w3,w77,w56,w0],[w1,w10,w3,w77,w0],[w1,w10,w77,w56,w0],[w57,w1,w10,w3,w0,w2],[w136,w1,w3,w0,w2],[w1,w10,w12,w0,w13,w2],[w28,w1,w10,w0,w13,w2],[w1,w10,w3,w0,w41,w2],[w1,w10,w3,w0,w41]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_5_0 : LevelN true s35_T 5 s35_d_5_0 := levelStep_fast (nl := 31) (nx := s35_x_4) (decHints s35_P 377 [3521975384491320354,3678894241304703523,289390636370693671,13248873614512358462,6584385619018124737,15052215491732653086,3523008040659525187,5022151693283121987,5551283795130785825,1457774441160249089,626285134874416608,12912071613628068683,6702694480045099828,1064451139106623715,13741807034925322348,12937675366882620600,220238720528102120,3481833036810244593,2238371539206845889,7059426731671993558,2464444500206072671,8224706630918490923,5425474290980697793,4263548818684061474,2828461795397811615,2868731182887975867,7225572665407580191,4928129155809559476,28729336952800838,7054244894927621137,13140161464088422598,12949648007919751653,15211692522431648515,3751000663184882112]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_d_5_1 : List (List Nat) := [[w1,w52,w10,w3,w0,w2],[w1,w203,w3,w0,w2],[w1,w10,w3,w0,w158,w2],[w23,w1,w10,w12,w0,w2],[w23,w28,w1,w10,w0,w2],[w1,w10,w3,w99,w0,w2],[w1,w12,w3,w63,w0,w2],[w1,w3,w63,w0,w2],[w28,w1,w10,w12,w3,w0],[w1,w96,w10,w3,w0,w2],[w1,w95,w10,w3,w0,w2],[w1,w10,w3,w92,w0,w2],[w1,w10,w91,w3,w0,w2],[w9,w57,w1,w3,w0,w2],[w9,w1,w12,w0,w13,w2],[w9,w1,w3,w0,w41,w2],[w9,w1,w3,w0,w41],[w9,w1,w52,w3,w0,w2],[w9,w1,w3,w0,w158,w2],[w23,w9,w1,w12,w0,w2],[w23,w28,w9,w1,w0,w2],[w1,w12,w3,w216,w0,w2],[w1,w3,w216,w0,w2],[w9,w1,w3,w99,w0,w2],[w9,w1,w96,w3,w0,w2],[w9,w1,w95,w3,w0,w2],[w9,w1,w91,w3,w0,w2],[w1,w4,w3,w120,w13,w2],[w1,w4,w3,w219,w120,w0],[w1,w4,w3,w219,w0],[w236,w1,w4,w3,w120,w0],[w175,w1,w4,w3,w2],[w37,w191,w1,w3,w0,w2],[w57,w1,w76,w3,w0,w2],[w37,w57,w1,w3,w0,w2],[w57,w1,w4,w3,w0,w41],[w83,w57,w1,w4,w3,w0],[w57,w1,w4,w12,w0,w2],[w28,w57,w1,w4,w0,w2],[w1,w76,w12,w0,w13,w2],[w1,w76,w3,w0,w41,w2],[w1,w76,w3,w0,w41],[w37,w1,w12,w0,w13,w2],[w37,w1,w3,w0,w41,w2],[w37,w1,w3,w0,w41],[w1,w52,w4,w3,w13,w2],[w1,w12,w153,w0,w13,w2],[w109,w1,w12,w0,w13,w2],[w174,w1,w4,w0,w13,w2],[w1,w4,w12,w0,w41,w13],[w1,w4,w3,w0,w41],[w1,w52,w88,w3,w0,w2],[w1,w52,w97,w3,w0,w2],[w20,w1,w52,w4,w3,w2],[w1,w52,w4,w12,w0,w2],[w28,w1,w52,w4,w0,w2],[w190,w1,w88,w3,w0,w2],[w114,w4,w3,w0,w2,w159],[w129,w114,w4,w3,w0,w2],[w1,w3,w153,w0,w82,w2],[w1,w12,w3,w151,w0,w2],[w1,w12,w3,w214,w0,w2],[w109,w1,w3,w0,w82,w2],[w291,w1,w4,w3,w0,w2],[w168,w4,w12,w3,w0],[w288,w1,w4,w3,w0,w2],[w4,w3,w0,w65,w402,w2],[w240,w4,w3,w0,w65,w2],[w290,w1,w4,w3,w0,w2],[w1,w304,w4,w3,w0,w2],[w1,w204,w91,w3,w0,w2],[w1,w116,w3,w92,w0,w2],[w1,w116,w91,w3,w0,w2],[w284,w1,w4,w3,w0,w2],[w1,w4,w3,w367,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_5_1 : LevelN true s35_T 5 s35_d_5_1 := levelStep_fast (nl := 31) (nx := s35_x_4) (decHints s35_P 144 [1280179053421007619,17005873463476007980,13913416679085726715,5051933787421031272,14101080234459345678,5425561172788838426,4842569937089671223,7233360671179596555,2865194476646969588,1082624658438099985,364533249289096980,4261033324035581707,10510018363]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_d_5 : List (List Nat) := (s35_d_5_0 ++ s35_d_5_1)
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := (LevelN_append s35_l_5_0 s35_l_5_1)
def s35_x_5 := toC16 s35_d_5
theorem s35_n_5 : 225 = s35_d_5.length := by decide +kernel
def s35_d_6_0 : List (List Nat) := [[w1,w4,w3,w218,w0,w2],[w187,w1,w4,w3,w0,w2],[w1,w4,w3,w360,w0,w2],[w1,w142,w4,w3,w0,w2],[w1,w315,w4,w3,w0],[w113,w1,w3,w0,w2],[w24,w1,w4,w3,w0,w2],[w1,w4,w3,w0,w59,w2],[w1,w4,w3,w59,w2],[w186,w1,w4,w3,w2],[w35,w4,w3,w26,w0,w2],[w9,w35,w1,w3,w0,w2],[w35,w1,w4,w3,w0,w13,w2],[w20,w35,w1,w4,w3,w0,w2],[w24,w1,w4,w3,w26,w0,w2],[w24,w4,w3,w26,w0,w2],[w1,w4,w3,w26,w0,w16,w2],[w31,w1,w4,w3,w26,w0,w2],[w1,w10,w3,w26,w0,w2],[w9,w1,w3,w26,w0,w2],[w1,w4,w44,w3,w26,w0,w2],[w23,w1,w4,w3,w26,w0,w2],[w1,w4,w12,w3,w26,w0,w2],[w1,w4,w12,w26,w0,w2],[w28,w1,w4,w26,w0,w2],[w1,w4,w3,w150,w26,w0,w2],[w1,w4,w3,w0,w230,w2],[w68,w1,w4,w3,w26,w0,w2],[w68,w1,w4,w3,w0,w2],[w1,w4,w3,w40,w26,w0,w2],[w1,w4,w3,w40,w26,w0],[w1,w4,w3,w40,w0,w2],[w1,w4,w3,w40,w0],[w105,w1,w4,w3,w26,w0],[w171,w1,w4,w3,w0,w2],[w1,w4,w3,w26,w64,w0,w2],[w48,w1,w4,w3,w26,w0,w2],[w1,w4,w3,w26,w0,w2],[w1,w4,w3,w0,w222,w2],[w60,w24,w4,w3,w0,w2],[w60,w9,w1,w3,w0,w2],[w60,w1,w4,w44,w3,w0,w2],[w23,w60,w1,w4,w3,w0,w2],[w24,w1,w4,w3,w0,w102,w2],[w1,w4,w3,w0,w102,w2],[w239,w1,w4,w3,w0,w2],[w24,w1,w308,w4,w3,w0,w2],[w137,w1,w4,w3,w0,w2],[w1,w141,w4,w3,w0,w2],[w24,w1,w4,w3,w0,w16,w2],[w24,w31,w1,w4,w3,w0,w2],[w24,w1,w10,w3,w0,w2],[w9,w24,w1,w3,w0,w2],[w24,w1,w4,w3,w0,w13,w2],[w20,w24,w1,w4,w3,w0,w2],[w24,w1,w4,w12,w0,w2],[w28,w24,w1,w4,w0,w2],[w24,w1,w4,w3,w64,w0,w2],[w48,w24,w1,w4,w3,w0,w2],[w1,w4,w3,w369,w0,w2],[w285,w1,w4,w3,w0,w2],[w1,w10,w3,w0,w16,w2],[w1,w10,w3,w16,w2],[w9,w1,w3,w0,w16,w2],[w1,w87,w3,w0,w16,w2],[w1,w87,w3,w0,w2],[w110,w1,w3,w0,w16,w2],[w1,w4,w3,w16,w13,w2],[w20,w1,w4,w3,w16,w2],[w1,w4,w62,w3,w0,w16,w2],[w1,w4,w62,w3,w0,w2],[w71,w1,w4,w3,w0,w16,w2],[w71,w1,w4,w3,w0,w2],[w1,w4,w12,w3,w0,w16,w2],[w28,w1,w4,w3,w0,w16,w2],[w1,w4,w3,w64,w16,w2],[w48,w1,w4,w3,w16,w2],[w1,w4,w3,w0,w30,w16,w2],[w1,w4,w3,w0,w30,w16],[w1,w4,w3,w0,w30,w2],[w1,w4,w3,w0,w30],[w107,w1,w4,w3,w0,w16],[w242,w1,w4,w3,w0,w2],[w1,w321,w3,w0,w2],[w1,w4,w3,w351,w0,w2],[w1,w4,w208,w3,w0,w2],[w1,w4,w3,w0,w16,w2],[w67,w9,w1,w3,w0,w2],[w1,w4,w3,w149,w0,w2],[w140,w1,w4,w3,w0,w2],[w1,w305,w4,w3,w0,w2],[w31,w1,w10,w3,w2],[w31,w1,w4,w3,w13,w2],[w31,w1,w4,w12,w3,w0,w2],[w28,w31,w1,w4,w3,w0,w2],[w48,w31,w1,w4,w3,w2],[w1,w4,w3,w370,w0,w2],[w138,w1,w4,w3,w0,w2],[w1,w4,w3,w0,w227,w2],[w9,w51,w1,w3,w0,w2],[w51,w1,w4,w44,w3,w0,w2],[w51,w1,w4,w3,w0,w13,w2],[w23,w51,w1,w4,w3,w0,w2],[w20,w51,w1,w4,w3,w0,w2],[w51,w1,w4,w12,w3,w0],[w51,w1,w4,w3,w64,w0],[w75,w1,w10,w3,w0,w2],[w9,w75,w1,w3,w0,w2],[w75,w1,w4,w44,w3,w0,w2],[w75,w1,w4,w3,w0,w13,w2],[w23,w75,w1,w4,w3,w0,w2],[w20,w75,w1,w4,w3,w0,w2],[w1,w4,w3,w56,w0,w2],[w1,w4,w56,w0,w2],[w72,w1,w4,w3,w0,w2],[w72,w1,w4,w0,w2],[w1,w10,w3,w56,w0,w2],[w1,w10,w56,w0,w2],[w72,w1,w10,w3,w0,w2],[w72,w1,w10,w0,w2],[w1,w10,w3,w0,w13,w2],[w23,w1,w10,w3,w0,w2],[w1,w10,w12,w3,w0,w2],[w28,w1,w10,w3,w0,w2],[w48,w1,w10,w3,w0,w2],[w1,w10,w3,w0,w2],[w9,w1,w3,w0,w13,w2],[w23,w9,w1,w3,w0,w2],[w9,w1,w12,w3,w0,w2],[w28,w9,w1,w3,w0,w2],[w48,w9,w1,w3,w0,w2],[w1,w98,w4,w12,w3,w0],[w1,w4,w3,w120,w0,w2],[w23,w1,w4,w3,w0,w2],[w266,w1,w4,w3,w0,w2],[w1,w4,w44,w3,w13,w2],[w191,w1,w4,w3,w0,w13,w2],[w57,w1,w4,w3,w0,w13,w2],[w57,w1,w4,w3,w0,w2],[w1,w76,w3,w0,w13,w2],[w1,w76,w3,w0,w2],[w37,w1,w3,w0,w13,w2],[w23,w1,w4,w3,w13,w2],[w1,w4,w12,w3,w0,w13,w2],[w1,w4,w12,w0,w13,w2],[w28,w1,w4,w0,w13,w2],[w1,w4,w3,w0,w41,w13,w2],[w1,w4,w3,w0,w41,w13],[w1,w4,w3,w0,w41,w2],[w1,w4,w3,w0,w41]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_6_0 : LevelN true s35_T 6 s35_d_6_0 := levelStep_fast (nl := 225) (nx := s35_x_5) (decHints s35_P 2821 [17456481167095110880,16149382566162653841,7197033794944241170,2477508995293513250,16574088858406094854,16148465902447238673,3552781683237461533,16150641698203099672,1791451381385719099,16153901493251080216,3327535843043954815,16167377398447090207,16162645285084733487,67626494067212352,15204323032662212865,1441222576020983822,13926768818891329299,336413186970223645,9516973442482627712,842527152710297281,770303612939992080,14326288071048299630,4702114374713436873,1459940355238543584,4904192344062899265,295924711538559844,176801779444741727,4675425535469430816,162172597053813202,13975875550862901792,13584542160957738532,4743497963513578548,4684942235452535875,4828012392631639822,3972795275072766794,2283875050613654524,5599139974003060780,16281869398257724718,3529067304528773636,1382959295884313127,15790787641016985380,13002424821072687730,2626741274722196293,11492798621640054258,15196310685803089455,4621906113365746240,17590000370257568260,4829027650913792165,4818922248669170420,207794658451988992,18367636538524542,289371686482478050,309629075797052929,12687625609332257854,4625253699923554105,3671048392298505024,237075647920482099,16408292606718392368,9557905220641601664,10195320696720138752,3531420260438515744,2821630867157231635,3414564812105138451,632176386374353191,4825158198976897195,12781488625830202032,1382886852638186265,1112657406064551565,1229251111941427992,9287128520000144008,2842044247900561536,12911578410912720680,2414403393119384097,16184674778260497911,500534943786532893,1360120218331775714,2164174239154840078,17524191228270670593,4120590194383585334,17933486548739700323,14049875361335992406,10031609183116168075,2237743746694330479,3530896088923066869,3315506271484876531,17382258569416339713,18387971947627492278,2162018083674665926,16154713893550055905,17488429487720632340,4604635068059890902,17510841842842776368,3459612455032020789,13705386923200056,17379705436059431395,3105970445281751542,8049896464143384456,1157454962593317133,1385155020370217196,108992878937116168,4549747518974440184,4683765878716633347,4896332222731077410,4040585849954548912,6049028649104914419,12750936494081000208,16289802431000375732,2387232253985624065,8354180813502291495,16289012031925789187,16645074867158036496,3617036237046691585,3708418920533505151,17511107838809142091,1170415988520419079,8018363141045952535,2482755010521465865,12852185039624998935,17808554756276415268,5462105268177121923,8411835316091173167,3996521735125676875,17519862565374277346,3509208141072364401,3612800814811706123,3614213673969140482,2162020282694511810,4613003241429279201,10662518537810350627,3315250972851384576,9311812217024291073,1165918566110725172,432637205459894639,14264079816280899916,8643780979260637248,9224422088216940804,9223619977012056481,123868243580401442,1227306215290233346,6779289698711322128,4591977958149746656,72356672728208155,17836503299536261808,9763665075473629079,8952908942429662066,15274871947546149297,1015285669858172946,3751747254181822754,2392282078409638465,16150558221502832670,9461845336607875107,1305131507239617588,49734072204856066,6920626364803384334,828381632518688512,1083973874980303473,49794614910976637,3816554478133186418,1018954962520378913,13218574464236810811,3319101199858450677,1018673526198128398,2616438228039441959,2062398808130773090,1202754867784712499,3552289580180835851,2605076341575442451,49812236703789232,1172026804658008353,7214226074465537540,193795385135998127,6554459365517033774,16234922700410275428,16221405898172932705,7052933896209440354,18293654748502351902,1216078616694104048,6998425248266839582,6917810510944526382,2166765821905211616,136829896523575776,16586213031944327006,16149452932794756609,6120444752263503901,8426482503754134241,3686461892342257743,1234532962201961318,17371296440247345939,3390222082331266964,17847589838325269240,3679975305967067274,12885052061385712337,1612400817257705571,4599008716138926387,1036630899316508267,17560928075913586928,1238792461112710084,1289751405410684896,1284915882977522574,5726594319294336531,9867497770675036991,3810494930838819075,795783729457860913,16190734344616865969,3210233718693213792,4905318733490222863,4686905010720996943,810985569974341652,6981729462210814692,4291706351515534867,8534920609628501217,4663024717151035943,9804682988922561639,3495040705279144417,14625363859160025328,11614787540802001650,3666337066625597457,2463487689865934865,3549149382144720408,232992235914628929,18414953001487165680,1154117993004900105,5706980409880031233,17307354576325694709,6480927464795333112,244940313991262996,1469406997928545278,17527604215427240990,17357805002090025993,4007975728861789963,3695222406139470094,4584931003039004180,12880092336632754652,12635409846782671858,9819022547630666687,4702921823239486267,15274819583204270356,4774971253076216308,3623320824317962738,3765465806872195963,16375579951026074435,536552538477201904,8359815119486772999,1374859331430926260,4932484234175034227,16688074894704082271,9173624850407431745,3983350806601221044,891]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_1 : List (List Nat) := [[w83,w1,w4,w3,w0,w13],[w237,w1,w4,w3,w0,w2],[w23,w1,w52,w4,w3,w0,w2],[w1,w52,w4,w3,w0,w2],[w23,w190,w1,w4,w3,w0,w2],[w23,w1,w88,w3,w0,w2],[w23,w1,w97,w3,w0,w2],[w1,w97,w3,w0,w2],[w1,w4,w3,w0,w13,w2],[w244,w1,w4,w3,w0,w2],[w1,w4,w3,w0,w158,w2],[w23,w20,w1,w4,w3,w2],[w23,w1,w4,w12,w0,w2],[w23,w28,w1,w4,w0,w2],[w1,w114,w4,w3,w0,w2],[w1,w4,w3,w353,w0,w2],[w20,w1,w4,w12,w3,w0,w2],[w1,w4,w3,w99,w0,w2],[w1,w12,w3,w153,w0,w2],[w109,w1,w12,w3,w0,w2],[w109,w1,w3,w0,w2],[w1,w4,w12,w3,w0,w82,w2],[w1,w4,w3,w0,w82,w2],[w260,w1,w4,w12,w3,w0,w2],[w28,w1,w4,w12,w3,w0],[w1,w4,w12,w3,w64,w0],[w1,w96,w4,w3,w0,w2],[w1,w4,w3,w0,w383,w2],[w1,w4,w3,w0,w65,w2],[w4,w3,w0,w65,w2],[w168,w4,w3,w0,w2],[w1,w4,w3,w0,w228,w2],[w170,w1,w4,w3,w0,w2],[w1,w95,w4,w3,w0,w2],[w48,w1,w204,w3,w0,w2],[w48,w1,w116,w3,w0,w2],[w1,w116,w3,w0,w2],[w48,w1,w4,w3,w92,w0,w2],[w1,w4,w3,w92,w0,w2],[w48,w1,w4,w91,w3,w0,w2],[w1,w4,w91,w3,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_6_1 : LevelN true s35_T 6 s35_d_6_1 := levelStep_fast (nl := 225) (nx := s35_x_5) (decHints s35_P 838 [17452262141736761268,4662143939341665321,4198199513877528803,2177273640187604995,3713274491673988080,3463269231229402751,17843130828330247939,702333648958373739,1022616258206714867,1981939107461444363,3904956339964828656,720014880500015387,86097388504161793,1887290822683114499,3651701528360706353,3459672998191498018,10308300223943216696,3568857656410020084,16233343593628577329,8899430764522225457,9812079913066267176,13265494656374143311,4903887332108776369,1583665664796334882,1226332859201241569,78569387229987584,16213251614082955015,8897808929884677154,4624673722278745124,1382888771027308352,8079006824900082727,5072322838320085695,17773280793728169423,13767757079281428076,465856927301529979,17429245438650614190,8249329215873990571,3473257108688073511,8134365221430181936,8876795187950350563,2469136396394345026,4765984283852227104,7054831603673428520,3707653090240082870,17457093602096478023,3679478280097948243,10155670611426410529,2387263645918703667,3053196323455448883,1157755726022450783,2363306789732632336,8623542055845486880,561580528723957538,3224333108975307774,2003824763221434654,4747150748004913182,1225133919383595735,4472554158265941520,9531591809514549879,8297308982809264672,3536238023839584627,17555365835350150679,1377559487207699435,2189278412861472257,15920295615192318433,16378271607233509183,13824908609762497649,290498458259764047,2454780737892631796,117137961777]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6 : List (List Nat) := (s35_d_6_0 ++ s35_d_6_1)
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := (LevelN_append s35_l_6_0 s35_l_6_1)
def s35_x_6 := toC16 s35_d_6
theorem s35_n_6 : 191 = s35_d_6.length := by decide +kernel
def s35_d_7 : List (List Nat) := [[w86,w1,w4,w3,w0,w2],[w74,w1,w4,w3,w0,w2],[w35,w1,w4,w3,w0,w2],[w1,w4,w3,w26,w0,w2],[w60,w1,w4,w3,w0,w2],[w24,w1,w4,w3,w0,w2],[w189,w1,w4,w3,w0,w2],[w1,w4,w3,w0,w16,w2],[w67,w1,w4,w3,w0,w2],[w31,w1,w4,w3,w0,w2],[w51,w1,w4,w3,w0,w2],[w75,w1,w4,w3,w0,w2],[w1,w25,w4,w3,w0,w2],[w27,w1,w4,w3,w0,w2],[w1,w10,w4,w3,w0,w2],[w1,w10,w3,w0,w2],[w55,w1,w4,w3,w0,w2],[w9,w1,w3,w0,w2],[w1,w98,w4,w3,w0,w2],[w1,w4,w44,w3,w0,w2],[w1,w4,w3,w0,w13,w2],[w23,w1,w4,w3,w0,w2],[w20,w1,w4,w3,w0,w2],[w1,w4,w12,w3,w0,w2],[w28,w1,w4,w3,w0,w2],[w1,w4,w3,w64,w0,w2],[w48,w1,w4,w3,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_7 : LevelN true s35_T 7 s35_d_7 := levelStep_fast (nl := 191) (nx := s35_x_6) (decHints s35_P 1481 [11443903466169805102,6983230407522029838,12027230390714558889,11139968215501640169,1049636267721612350,16806697039574015633,6219775724481436066,7053097615833541014,2187242371221152030,1081129877716181497,5912757980353338961,9358668514776701758,5787216653977045228,6896381844530748853,290938483262866875,14124550714957666809,11260921616287400448,2374175534106288812,6869666252486427407,12822263171861390886,6417154862741200674,16505944997747872245,16167460626407417120,2662178106015520246,12153448535458311006,4363882391073252752,788606994037086815,17707122375387317509,579187700677145874,11169502531083154223,3394344415187011544,1031392858841703157,1538031011472805465,424772012723216613,5770621997148930414,16236907469985264912,193702074978710098,10412587321169764592,6891273833154280799,8004011387106893998,3959723091980916464,17369914748624368751,8057779965115179682,1096259851948029686,1033980261871668825,16565072152476146287,6131621218285053216,3679969704666992210,10384765339472846369,1217615604341993697,6900927526922690081,1163376852230033967,72356665561776144,4549393122221682913,5768636401527500305,9155344698633649934,136563626878242386,9170440719205285742,16317652929046795251,1017865330439888900,16510918548152967709,2473924411777156353,50805136738157141,14303247638479781643,18304051675253609468,148056997408672261,2166759284604405262,11736471752297812454,6980615569152151776,1011621147376119776,364234125493559777,12966391797012958718,16168169094062801583,16186251525400617120,135422869543903392,508731867679194158,4594780236614206449,1586967607850336013,1175271225684393535,3102419734012972822,6980615569137643744,1289751405410693088,2664470828961344046,17417101320555045281,9507293092988792704,17343568319609779441,796853516131938759,11529511918737862880,9178865034556610272,1161505462451331629,1960176213890665601,71512296669937435,5698090428524273167,1459976737478159892,11597120193540474092,17703451055989460863,12975631485128899395,17361397793773469458,1448587853202866207,644825163876290324,2297103424882951503,10311264367012942609,9376290680482542146,74959465225341168,12612241810004479787,1959620185341234712,15569703336812851842,1953216372479160822,1909265348825362892,2247598241176358670,17417702091645472529,63583593518150100,16223057866393837825,17372868962947266800,1819381395335733510,1494437852536046078,9234788747761988126,3396892257232363567,443237490680860457,9322176283818916363,17345064157304982378,1733365148172154551,7717638356240890287,18180896795217390493,6875762339235672820,15328267070621528610,1445128171316863009,11343179543189688091,5976753950515413611,7234014525089011442,4735009907613777999,1020582862731195983,12822344171904217707,129181324543091442,4548883713603263217,16213206061017379367,2735571606531332348,16222272290307140386,12686685295770300449,3021943875589245426,11466713625207452147,17443051714891639285,17794051084410614465,1013678332835467746,12837142620837911823,554836246]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_x_7 := toC16 s35_d_7
theorem s35_n_7 : 27 = s35_d_7.length := rfl
def s35_d_8 : List (List Nat) := [[w1,w4,w3,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_8 : LevelN true s35_T 8 s35_d_8 := levelStep_fast (nl := 27) (nx := s35_x_7) (decHints s35_P 42 [11669917203198290207,7740521577328938829,12374479915688062123,11271819428342955260,3200769728405269420]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 9 := lowSearch s35_B s35_l_8 (by decide +kernel)

def s36_T : Nat := 9475819754179583964
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (18374966859414961920,6,[4,2,0,1],true) := mkSlice (w := 8) s36_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_1 : SliceProp true s36_R s36_T (71777214294589695,5,[1,2,0,4],false) := mkSlice (w := 0) s36_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_2 : SliceProp true s36_R s36_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s36_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_3 : SliceProp true s36_R s36_T (281470681808895,4,[1,3,2,0],false) := mkSlice (w := 0) s36_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_4 : SliceProp true s36_R s36_T (3689348814741910323,4,[3,0,4,2],false) := mkSlice (w := 0) s36_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_5 : SliceProp true s36_R s36_T (12249977906276641280,4,[4,2,1],true) := mkSlice (w := 9) s36_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_6 : SliceProp true s36_R s36_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s36_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_7 : SliceProp true s36_R s36_T (18374686483949813760,4,[1,2,0],true) := mkSlice (w := 24) s36_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_8 : SliceProp true s36_R s36_T (56294136361779,3,[3,2,0],false) := mkSlice (w := 0) s36_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_9 : SliceProp true s36_R s36_T (67555025218437360,3,[4,0,1],true) := mkSlice (w := 4) s36_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_10 : SliceProp true s36_R s36_T (361700864190383365,3,[3,1,4],false) := mkSlice (w := 0) s36_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_11 : SliceProp true s36_R s36_T (1229782938247303441,3,[3,2,4],false) := mkSlice (w := 0) s36_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_12 : SliceProp true s36_R s36_T (17294086455919964160,3,[4,0,1],true) := mkSlice (w := 12) s36_B s4_B s4_L (by decide +kernel)
def s36_Z : List SliceD := [(18374966859414961920,6,[4,2,0,1],true),(71777214294589695,5,[1,2,0,4],false),(12297829382473034410,5,[1,2,3,4],false),(281470681808895,4,[1,3,2,0],false),(3689348814741910323,4,[3,0,4,2],false),(12249977906276641280,4,[4,2,1],true),(12297641735351828480,4,[1,2,3],false),(18374686483949813760,4,[1,2,0],true),(56294136361779,3,[3,2,0],false),(67555025218437360,3,[4,0,1],true),(361700864190383365,3,[3,1,4],false),(1229782938247303441,3,[3,2,4],false),(17294086455919964160,3,[4,0,1],true)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_12
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(0,[(0,1,2)]),(0,[(2,1,3)])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[2,3,4,6,7,8,9,10,11,12,14,15,23,24,25,31],[0,1,5,13,16,17,18,19,20,21,22,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [4,8,16,64,128,256,512,1024,2048,4096,16384,32768,8388608,16777216,33554432,2147483648]
def s36_QM : List Nat := [1,2,32,8192,65536,131072,262144,524288,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 15 15 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[10,9,6,2,11,0,4,5,8,1,13,7,21,3,16,17],[18,20,15,19,22,23,24,25,26,27,28,29,30,31,33,35],[12,14,32,34,36,37]]
def s36_d_4 : List (List Nat) := [[w313,w4,w3,w0,w2],[w35,w4,w21,w3,w2],[w24,w4,w21,w3,w2],[w14,w1,w4,w38,w2],[w1,w4,w332,w3,w2],[w1,w98,w21,w3,w2],[w111,w1,w21,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 2 [225]) s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide +kernel)
def s36_x_4 := toC16 s36_d_4
theorem s36_n_4 : 7 = s36_d_4.length := rfl
def s36_d_5 : List (List Nat) := [[w1,w4,w338,w3,w0],[w139,w1,w4,w3,w0],[w186,w35,w4,w3,w2],[w35,w4,w3,w0,w408],[w139,w35,w4,w3,w0,w2],[w139,w35,w4,w3,w0],[w35,w4,w7,w0,w2],[w14,w35,w4,w0,w2],[w9,w35,w4,w3,w2],[w111,w35,w4,w3,w0,w2],[w20,w35,w4,w3,w2],[w9,w24,w4,w3,w2],[w20,w24,w4,w3,w2],[w299,w4,w3,w0,w2],[w1,w4,w3,w29,w0],[w188,w4,w3,w0,w2],[w14,w9,w1,w4,w3,w2],[w1,w4,w3,w38,w2],[w20,w1,w98,w4,w3,w2],[w295,w4,w3,w0,w2],[w20,w111,w1,w4,w3,w2],[w1,w4,w21,w3,w2],[w298,w4,w3,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_5 : LevelN true s36_T 5 s36_d_5 := levelStep_fast (nl := 7) (nx := s36_x_4) (decHints s36_P 174 [4901057696272237568,3315775311015313664,301182632253997122,16230977735357489220,1243293545146682882,1241709338360366100,5147921212723172064,16145426517206999057,2162151002135855425,6570211287807038465,12683332848074821969,1975705935794933873,5369880593]) s36_cfg s36_l_4 s36_n_4 rfl (by decide +kernel)
def s36_x_5 := toC16 s36_d_5
theorem s36_n_5 : 23 = s36_d_5.length := rfl
def s36_d_6 : List (List Nat) := [[w86,w1,w4,w3,w0,w2],[w135,w1,w4,w3,w0,w2],[w35,w1,w4,w3,w0,w2],[w35,w4,w3,w0,w2],[w60,w1,w4,w3,w0,w2],[w24,w4,w3,w0,w2],[w1,w25,w4,w3,w0,w2],[w1,w4,w3,w7,w0,w2],[w27,w1,w4,w3,w0,w2],[w14,w1,w4,w3,w0,w2],[w9,w1,w4,w3,w2],[w1,w98,w4,w3,w0,w2],[w111,w1,w4,w3,w0,w2],[w20,w1,w4,w3,w2],[w1,w4,w12,w3,w0,w2],[w28,w1,w4,w3,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_6 : LevelN true s36_T 6 s36_d_6 := levelStep_fast (nl := 23) (nx := s36_x_5) (decHints s36_P 527 [10475624959615307318,1035866604269938214,2449981642980079104,8071298259521876480,382809498856918532,3472340321363298576,4901095278010970848,5409006784608223456,12700627066587994912,11604564735409039177,720701426709351184,2162292974494287364,734142828059300865,16649826527021838387,2372007706289691408,1154418902355160608,4746906217667559945,446190888197099953,16236006083890253313,16361597379461427600,1805403788203376656,1015005432093092626,146666077900772064,200058760077180971,10483272785849686030,13191513101828692241,1767247427618162509,1157709750021062923,13118464968688537174,2489373551090631616,7530787299157672208,14490615024172708066,506383486438971673,13839850856778883275,7515945932014268595,10448444722871435392,13839899277458989072,9305018472840173594,537923096]) s36_cfg s36_l_5 s36_n_5 rfl (by decide +kernel)
def s36_x_6 := toC16 s36_d_6
theorem s36_n_6 : 16 = s36_d_6.length := rfl
def s36_d_7 : List (List Nat) := [[w1,w4,w3,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_7 : LevelN true s36_T 7 s36_d_7 := levelStep_fast (nl := 16) (nx := s36_x_6) (decHints s36_P 38 [7726122365439161211,13523072847218619701,18099508071813133029,8138793484]) s36_cfg s36_l_6 s36_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 8 := lowSearch s36_B s36_l_7 (by decide +kernel)

def s37_T : Nat := 12316500472896487404
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s37_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_1 : SliceProp true s37_R s37_T (3689348814741910323,4,[0,3,2,4],false) := mkSlice (w := 0) s37_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_2 : SliceProp true s37_R s37_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s37_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_3 : SliceProp true s37_R s37_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s37_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_4 : SliceProp true s37_R s37_T (361700864190383365,3,[1,3,4],false) := mkSlice (w := 0) s37_B s4_B s4_L (by decide +kernel)
def s37_Z : List SliceD := [(1085102592571150095,4,[0,1,3,4],false),(3689348814741910323,4,[0,3,2,4],false),(17361641481138401520,4,[0,1,3,4],false),(18446462603027742720,4,[0,1,2,3],false),(361700864190383365,3,[1,3,4],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_4
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[2,3,5,6,7,8,9,10,11,12,13,14,15,18,19,21,22,23,25,27,29,31],[0,1,4,16,17,20,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [4,8,32,64,128,256,512,1024,2048,4096,8192,16384,32768,262144,524288,2097152,4194304,8388608,33554432,134217728,536870912,2147483648]
def s37_QM : List Nat := [1,2,16,65536,131072,1048576,16777216,67108864,268435456,1073741824]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 5 5 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0,2,5,3,1,4,6]]
def s37_d_3 : List (List Nat) := [[w1,w3,w64,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_3 : LevelN true s37_T 3 s37_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 0 []) s37_cfg (LevelN_nil true s37_T 2) rfl rfl (by decide +kernel)
def s37_x_3 := toC16 s37_d_3
theorem s37_n_3 : 1 = s37_d_3.length := rfl
def s37_d_4 : List (List Nat) := [[w1,w3,w0,w33,w2],[w1,w4,w3,w64,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 1) (nx := s37_x_3) (decHints s37_P 2 [34]) s37_cfg s37_l_3 s37_n_3 rfl (by decide +kernel)
def s37_x_4 := toC16 s37_d_4
theorem s37_n_4 : 2 = s37_d_4.length := rfl
def s37_d_5 : List (List Nat) := [[w1,w4,w3,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_5 : LevelN true s37_T 5 s37_d_5 := levelStep_fast (nl := 2) (nx := s37_x_4) (decHints s37_P 12 [59379030250256]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 6 := lowSearch s37_B s37_l_5 (by decide +kernel)

def s38_T : Nat := 12605277254854832352
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s38_B s19_B s19_L (by decide +kernel)
def s38_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[5,6,7,12,13,14,15,17,18,19,21,22,23,25,26,27,29,31],[0,1,2,3,4,8,9,10,11,16,20,24,28,30])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [32,64,128,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912,2147483648]
def s38_QM : List Nat := [1,2,4,8,16,256,512,1024,2048,65536,1048576,16777216,268435456,1073741824]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_6 : List (List Nat) := [[w1,w4,w3,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_6 : LevelN true s38_T 6 s38_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 1 [7678]) s38_cfg (LevelN_nil true s38_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 7 := lowSearch s38_B s38_l_6 (by decide +kernel)

def stop_T : Nat := 217518326704002900
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8),(4,10,26),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,9,[1,5,3,2,4],false) := mkSlice (w := 0) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (281470681808895,8,[5,1,2,3,0],false) := mkSlice (w := 0) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (18446744069414584320,8,[3,0,1,2,4],false) := mkSlice (w := 32) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (71777214294589695,7,[1,2,5,0,4],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18374966859414961920,7,[4,0,2,5,1],true) := mkSlice (w := 8) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18446462603027742720,7,[1,3,5,0,2],false) := mkSlice (w := 16) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (3689348814741910323,6,[3,4,5,0,2],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (17361641481138401520,6,[4,0,3,5,1],true) := mkSlice (w := 4) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (280375465148160,6,[0,2,5,1],true) := mkSlice (w := 8) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (6148820867675914240,6,[1,5,3,2],false) := mkSlice (w := 16) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (6148914689804861440,6,[1,3,2,4],false) := mkSlice (w := 32) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (252645135,5,[3,4,0,1],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (858993459,5,[3,4,0,2],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (1431655765,5,[1,2,3,4],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (1095216660735,5,[1,2,5,0],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (187647121205930,5,[5,2,1,3],false) := mkSlice (w := 1) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (1085102592318504960,5,[3,4,0,1],false) := mkSlice (w := 32) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (1229782938247303441,5,[3,4,5,2],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (3689292520605548544,5,[3,0,5,2],false) := mkSlice (w := 16) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (12249977906276641280,5,[4,1,2,5],true) := mkSlice (w := 9) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (12297829379609722880,5,[3,1,2,4],false) := mkSlice (w := 33) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (18374966855136706560,5,[4,0,2,1],true) := mkSlice (w := 40) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (18446462598732840960,5,[3,0,1,2],false) := mkSlice (w := 48) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (65535,4,[3,2,1,0],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (56294136361779,4,[3,0,5,2],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (93823560602965,4,[1,3,2,5],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (23925738098196565,4,[1,2,4,5],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (5787213827046133840,4,[4,5,3,1],true) := mkSlice (w := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (6124988953138320640,4,[4,2,5,1],true) := mkSlice (w := 8) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (13889313184910721216,4,[4,0,3,5],true) := mkSlice (w := 6) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (14757395255531667456,4,[4,0,3,2],true) := mkSlice (w := 34) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (17294086455919964160,4,[4,0,5,1],true) := mkSlice (w := 12) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (84215045,4,[1,3,4],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (252641280,4,[3,0,1],false) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (286331153,4,[2,3,4],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (858980352,4,[3,0,2],false) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (1431633920,4,[1,2,3],false) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (186916976765440,4,[1,2,5],true) := mkSlice (w := 9) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (187647121162240,4,[1,2,3],false) := mkSlice (w := 33) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (280375465082880,4,[0,2,1],true) := mkSlice (w := 40) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (361700864106168320,4,[1,3,4],false) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (1085086035219578880,4,[3,0,1],false) := mkSlice (w := 48) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (1229764173535182848,4,[3,5,2],false) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (12249977903424471040,4,[4,1,2],true) := mkSlice (w := 41) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (13107,3,[3,2,0],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (1030792151280,3,[0,5,1],true) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (263882790727680,3,[0,5,1],true) := mkSlice (w := 12) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (54044020174749888,3,[4,0,5],true) := mkSlice (w := 6) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (57421771422302208,3,[4,0,2],true) := mkSlice (w := 34) stop_B s7_B s7_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,9,[1,5,3,2,4],false),(281470681808895,8,[5,1,2,3,0],false),(18446744069414584320,8,[3,0,1,2,4],false),(71777214294589695,7,[1,2,5,0,4],false),(18374966859414961920,7,[4,0,2,5,1],true),(18446462603027742720,7,[1,3,5,0,2],false),(3689348814741910323,6,[3,4,5,0,2],false),(17361641481138401520,6,[4,0,3,5,1],true),(280375465148160,6,[0,2,5,1],true),(6148820867675914240,6,[1,5,3,2],false),(6148914689804861440,6,[1,3,2,4],false),(252645135,5,[3,4,0,1],false),(858993459,5,[3,4,0,2],false),(1431655765,5,[1,2,3,4],false),(1095216660735,5,[1,2,5,0],false),(187647121205930,5,[5,2,1,3],false),(1085102592318504960,5,[3,4,0,1],false),(1229782938247303441,5,[3,4,5,2],false),(3689292520605548544,5,[3,0,5,2],false),(12249977906276641280,5,[4,1,2,5],true),(12297829379609722880,5,[3,1,2,4],false),(18374966855136706560,5,[4,0,2,1],true),(18446462598732840960,5,[3,0,1,2],false),(65535,4,[3,2,1,0],false),(56294136361779,4,[3,0,5,2],false),(93823560602965,4,[1,3,2,5],false),(23925738098196565,4,[1,2,4,5],false),(5787213827046133840,4,[4,5,3,1],true),(6124988953138320640,4,[4,2,5,1],true),(13889313184910721216,4,[4,0,3,5],true),(14757395255531667456,4,[4,0,3,2],true),(17294086455919964160,4,[4,0,5,1],true),(84215045,4,[1,3,4],false),(252641280,4,[3,0,1],false),(286331153,4,[2,3,4],false),(858980352,4,[3,0,2],false),(1431633920,4,[1,2,3],false),(186916976765440,4,[1,2,5],true),(187647121162240,4,[1,2,3],false),(280375465082880,4,[0,2,1],true),(361700864106168320,4,[1,3,4],false),(1085086035219578880,4,[3,0,1],false),(1229764173535182848,4,[3,5,2],false),(12249977903424471040,4,[4,1,2],true),(13107,3,[3,2,0],false),(1030792151280,3,[0,5,1],true),(263882790727680,3,[0,5,1],true),(54044020174749888,3,[4,0,5],true),(57421771422302208,3,[4,0,2],true)]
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
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(0,[(0,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(1,[(0,1,2)]),(0,[(1,0,3)]),(1,[(1,1,2)]),(2,[(1,2,3)]),(1,[(2,1,2)]),(2,[(2,2,3)]),(1,[(3,1,2)]),(0,[(0,0,2)]),(2,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(2,[(2,0,2)]),(1,[(3,1,3)]),(0,[(0,0,1)]),(1,[(0,0,1)]),(0,[(3,0,1)]),(1,[(2,0,1)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(2,[(1,0,3)]),(0,[(3,2,3)]),(0,[(2,2,3)]),(2,[(2,0,3)]),(1,[(3,2,3)]),(0,[(0,1,3)]),(1,[(0,0,2)]),(0,[(3,1,3)]),(1,[(3,0,2)]),(0,[(2,1,3)]),(1,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(0,1,3),(3,0,3)]),(4,[(0,2,3)]),(3,[(0,1,2)]),(3,[(2,1,2)]),(0,[(1,0,3),(1,0,2)]),(0,[(1,0,3),(3,0,2)]),(0,[(1,0,4),(1,0,3)]),(0,[(2,0,4),(1,0,3)]),(0,[(1,0,3),(0,1,3)]),(1,[(0,0,2),(1,1,2)]),(0,[(3,1,3),(1,0,3)]),(0,[(1,0,3),(0,2,5)]),(0,[(1,0,3),(3,2,5)]),(0,[(1,0,3),(0,4,5)]),(0,[(1,0,3),(3,4,5)]),(0,[(1,0,3),(0,1,5)]),(1,[(1,1,2),(0,0,5)]),(0,[(1,0,3),(3,1,5)]),(0,[(3,0,3),(1,0,2)]),(1,[(3,1,2),(1,1,3)]),(0,[(3,0,3),(3,0,2)]),(1,[(3,1,2),(3,1,3)]),(1,[(3,1,2),(0,0,2)]),(0,[(1,0,2),(0,1,3)]),(1,[(0,0,2),(1,1,3)]),(0,[(0,1,3),(3,0,2)]),(1,[(3,1,3),(0,0,2)]),(0,[(3,1,3),(3,0,2)]),(1,[(3,0,2),(3,1,3)]),(8,[(2,1,3)]),(2,[(3,1,2)]),(0,[(3,0,1),(1,2,5)]),(0,[(3,0,1),(2,2,5)]),(2,[(2,2,4)]),(0,[(3,0,1),(2,4,5)]),(0,[(1,2,3),(0,1,3)]),(1,[(0,0,2),(1,2,3)]),(0,[(0,1,3),(2,2,3)]),(1,[(3,2,3),(0,0,2)]),(0,[(3,1,3),(2,2,3)]),(1,[(3,0,2),(3,2,3)]),(8,[(0,1,2)]),(2,[(1,1,3)]),(0,[(0,1,3),(1,2,5)]),(0,[(0,1,3),(2,2,5)]),(1,[(0,0,2),(1,4,5)]),(1,[(0,0,2),(2,3,5)]),(0,[(1,0,3),(0,3,4)]),(5,[(1,0,4),(3,3,5)]),(35,[(3,1,2)]),(0,[(0,1,3),(1,0,4),(1,0,3)]),(7,[(1,1,3)]),(3,[(0,1,2),(1,3,5)]),(7,[(0,3,4)]),(0,[(1,0,3),(0,1,3),(2,5,6)]),(0,[(1,0,3),(0,2,5),(0,1,3)]),(0,[(1,0,3),(3,2,5),(0,1,3)]),(0,[(1,0,3),(0,4,5),(0,1,3)]),(4,[(2,2,4),(0,2,3)]),(3,[(2,2,4)]),(3,[(2,1,4)]),(3,[(2,0,4)]),(3,[(2,0,3)]),(0,[(0,1,3),(1,2,5),(0,4,6)]),(0,[(0,1,3),(2,2,5),(1,2,5)]),(36,[(1,0,1)]),(2,[(2,2,3),(3,1,5)]),(33,[(3,1,2)]),(7,[(0,3,4),(1,1,3)]),(34,[(0,0,2)]),(2,[(2,0,3),(2,2,3)]),(2,[(2,2,3),(2,0,3),(3,1,5)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,4,6,8,9,10,12,14,18,20,22,24,25,34,38,39,40,41,42,46,47,50,56,57],[0,1,3,5,7,11,13,15,16,17,19,21,23,26,27,28,29,30,31,32,33,35,36,37,43,44,45,48,49,51,52,53,54,55,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,16,64,256,512,1024,4096,16384,262144,1048576,4194304,16777216,33554432,17179869184,274877906944,549755813888,1099511627776,2199023255552,4398046511104,70368744177664,140737488355328,1125899906842624,72057594037927936,144115188075855872]
def stop_QM : List Nat := [1,2,8,32,128,2048,8192,32768,65536,131072,524288,2097152,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648,4294967296,8589934592,34359738368,68719476736,137438953472,8796093022208,17592186044416,35184372088832,281474976710656,562949953421312,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 157 157 1099511627775 24 40 1099511627776 (ofL [1099511627777,1048576,1099511627777,1048576,1099511627777,1048576,1099511627777,1048576,1099511627777,1048576,1099511627777,1048576,1099511627777,1048576,1099511627777,1048576]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[11,33,12,17,32,7,29,8,47,3,18,45,21,34,35,2],[4,31,43,30,19,86,5,9,16,53,15,38,87,27,136,55],[14,77,134,78,1,48,22,42,80,54,64,0,75,46,39,51],[88,126,61,114,138,93,63,36,158,44,74,161,20,157,10,68],[71,94,153,160,174,41,57,58,165,167,175,49,128,129,166,60],[163,164,168,169,176,181,50,100,150,159,162,170,171,172,180,182],[184,187,194,203,204,213,217,177,178,179,183,195,197,210,226,227],[242,255,52,56,72,79,85,107,127,130,131,139,173,186,188,192],[196,198,209,212,222,223,224,225,286,66,101,185,189,190,191,200],[205,207,211,214,216,219,220,228,229,237,257,263,276,299,300,67],[69,81,193,199,201,202,208,230,232,234,240,243,244,245,247,248],[254,256,260,261,271,277,283,285,298,302,304,372,59,65,70,76],[98,122,206,215,218,221,231,233,236,239,241,246,249,253,258,262],[265,266,268,269,270,275,278,281,282,284,290,292,293,294,297,301],[307,323,339,82,91,110,112,133,151,235,238,250,259,264,267,272],[273,279,280,287,288,289,291,306,309,310,311,317,318,319,324,325],[329,338,345,346,351,352,353,360,374,375,376]]
def stop_d_3 : List (List Nat) := [[w19,w18,w196,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 1 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w19,w197,w7,w0,w2],[w19,w43,w36,w0,w2],[w8,w58,w359,w0,w2],[w19,w217,w7,w0,w2],[w19,w8,w7,w0,w45],[w134,w49,w6,w29,w0],[w49,w289,w6,w0,w2],[w49,w341,w6,w0,w2],[w8,w197,w7,w0,w2],[w19,w8,w7,w0,w104],[w8,w276,w7,w0,w2],[w19,w8,w18,w4,w29],[w19,w8,w18,w89,w2],[w8,w18,w183,w4,w2],[w251,w8,w18,w4,w2],[w8,w18,w1,w196,w2],[w234,w19,w8,w7,w0],[w163,w19,w8,w7,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 1) (nx := stop_x_3) (decHints stop_P 10 [17442296362808362948,860113]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 18 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[w11,w6,w7,w0,w45],[w19,w11,w43,w7,w0,w2],[w19,w201,w6,w7,w0,w2],[w19,w43,w7,w0,w2],[w19,w4,w6,w36,w0,w2],[w49,w11,w6,w0,w2],[w11,w43,w6,w36,w0,w2],[w11,w6,w7,w0,w104],[w8,w11,w58,w6,w0,w2],[w8,w18,w11,w4,w2],[w19,w8,w14,w4,w0,w2],[w19,w8,w7,w0,w2,w53],[w8,w1,w217,w7,w0,w2],[w8,w257,w1,w7,w0,w2],[w42,w19,w8,w7,w0,w2],[w19,w8,w32,w7,w0,w2],[w8,w1,w7,w0,w45],[w1,w6,w152,w7,w0],[w19,w8,w34,w7,w0,w2],[w19,w8,w4,w44,w0,w2],[w19,w8,w4,w3,w22,w2],[w19,w8,w18,w4,w3,w2],[w49,w17,w7,w0,w2],[w43,w17,w36,w7,w0,w2],[w69,w43,w17,w7,w0,w2],[w43,w17,w29,w7,w0],[w8,w58,w17,w7,w0,w2],[w8,w4,w17,w36,w0,w2],[w134,w49,w6,w7,w0,w2],[w49,w1,w6,w36,w0,w2],[w69,w49,w1,w6,w0,w2],[w49,w1,w6,w29,w0],[w134,w49,w6,w0,w2],[w277,w49,w1,w6,w0,w2],[w49,w1,w6,w0,w387,w2],[w238,w49,w1,w6,w0,w2],[w49,w1,w317,w6,w0,w2],[w19,w8,w43,w7,w0,w2],[w8,w1,w43,w36,w0,w2],[w8,w1,w7,w0,w104],[w19,w8,w80,w7,w0,w2],[w19,w58,w6,w7,w0,w2],[w19,w8,w4,w7,w22,w2],[w19,w8,w18,w4,w7,w2],[w19,w8,w4,w6,w29,w0],[w70,w8,w58,w7,w0,w2],[w8,w1,w58,w7,w22,w2],[w8,w1,w58,w6,w29,w0],[w8,w18,w1,w4,w29],[w70,w8,w4,w36,w0,w2],[w19,w172,w4,w6,w0,w2],[w19,w4,w6,w215,w0,w2],[w19,w8,w18,w4,w0,w2],[w19,w8,w18,w4,w2],[w8,w183,w4,w6,w0,w2],[w8,w18,w1,w4,w224,w2],[w166,w8,w18,w1,w4,w2],[w8,w4,w6,w371,w0,w2],[w8,w18,w263,w1,w4,w2],[w8,w18,w1,w89,w2],[w19,w8,w201,w7,w0,w2],[w19,w8,w319,w7,w0,w2],[w19,w8,w58,w7,w0,w2],[w19,w8,w4,w36,w0,w2],[w132,w8,w58,w7,w0,w2],[w163,w8,w1,w7,w0],[w132,w8,w4,w36,w0,w2],[w85,w1,w6,w7,w78],[w4,w3,w148,w17,w0,w2],[w47,w37,w3,w17,w0,w2],[w47,w21,w3,w17,w0,w2],[w1,w4,w21,w6,w3,w78]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 18) (nx := stop_x_4) (decHints stop_P 247 [17852519673426633444,18290380620052948000,16491405914554175344,9785793417482617954,1093014661055677483,17358135389008986360,16240373941965946880,1026837692853390833,1112655069800580879,1661566500650212631,1099230157481144561,4476331541295734599,15056767201267807460,16208848958999449044,8938655761121112308,17806964836852167140,1210658029503913936,4687826679491005944,2255336802142445326,212798319502017208,9308738681344930080,9275200966163034800,15640788481104679297,17372104632920166653,12948155170077347793,12886684964390090419,184989363]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 72 = stop_d_5.length := by decide +kernel
def stop_d_6 : List (List Nat) := [[w15,w73,w1,w4,w0,w2],[w73,w11,w4,w0,w2,w5],[w73,w1,w4,w29,w0,w5],[w79,w73,w1,w4,w0,w2],[w14,w11,w4,w6,w0,w2],[w11,w6,w7,w0,w2,w53],[w11,w4,w3,w121,w0,w2,w5],[w42,w11,w6,w7,w0,w2],[w11,w32,w6,w7,w0,w2],[w11,w3,w7,w0,w45,w5],[w34,w11,w6,w7,w0,w2],[w19,w11,w4,w6,w7,w0,w2],[w19,w4,w6,w7,w0,w2],[w11,w43,w6,w7,w0,w2],[w80,w11,w6,w7,w0,w2],[w8,w11,w4,w6,w0,w2],[w11,w4,w6,w7,w22,w2],[w18,w11,w4,w6,w7,w2],[w11,w4,w6,w36,w0,w2],[w11,w4,w3,w122,w2,w5],[w46,w11,w4,w3,w157,w5],[w46,w11,w4,w3,w122,w5],[w11,w4,w3,w101,w2,w5],[w11,w4,w3,w0,w45,w5],[w11,w4,w44,w6,w0,w2],[w11,w4,w3,w100,w2,w5],[w18,w11,w4,w3,w2,w5],[w19,w4,w6,w3,w0,w2],[w11,w4,w6,w3,w22,w2],[w18,w11,w4,w6,w3,w2],[w8,w14,w1,w4,w0,w2],[w8,w1,w7,w0,w2,w53],[w1,w6,w121,w7,w0,w2],[w42,w8,w1,w7,w0,w2],[w8,w1,w32,w7,w0,w2],[w1,w32,w6,w29,w7,w0],[w1,w4,w3,w152,w0,w5],[w1,w6,w7,w0,w45],[w1,w3,w152,w7,w0,w5],[w8,w34,w1,w7,w0,w2],[w34,w1,w6,w29,w7,w0],[w8,w1,w4,w44,w0,w2],[w4,w3,w17,w36,w0,w2,w5],[w8,w4,w3,w17,w0,w2],[w19,w8,w4,w6,w3,w0,w2],[w70,w8,w4,w3,w0,w2],[w8,w1,w4,w3,w22,w2],[w8,w18,w1,w4,w3,w2],[w132,w8,w4,w3,w0,w2],[w8,w1,w307,w4,w3,w0,w2],[w19,w8,w1,w4,w3,w0,w2],[w19,w8,w4,w3,w0,w2],[w19,w8,w4,w7,w0,w2,w5],[w43,w17,w7,w0,w2],[w8,w4,w17,w7,w0,w2],[w4,w6,w17,w36,w7,w0,w2],[w69,w4,w6,w17,w7,w0,w2],[w4,w6,w17,w29,w7,w0],[w49,w1,w6,w7,w0,w2],[w49,w1,w6,w0,w2],[w8,w1,w43,w7,w0,w2],[w1,w43,w6,w36,w7,w0,w2],[w69,w1,w43,w6,w7,w0,w2],[w1,w43,w6,w29,w7,w0],[w1,w6,w7,w0,w104],[w8,w80,w1,w7,w0,w2],[w80,w1,w6,w29,w7,w0],[w19,w8,w4,w6,w7,w0,w2],[w8,w1,w58,w6,w7,w0,w2],[w8,w1,w4,w7,w22,w2],[w8,w18,w1,w4,w7,w2],[w8,w1,w4,w6,w36,w0,w2],[w69,w8,w1,w4,w6,w0,w2],[w8,w1,w4,w6,w29,w0],[w19,w8,w4,w6,w0,w2],[w172,w8,w1,w4,w6,w0,w2],[w8,w1,w4,w6,w0,w224,w2],[w166,w8,w1,w4,w6,w0,w2],[w8,w1,w4,w6,w215,w0,w2],[w8,w18,w1,w4,w0,w2],[w8,w18,w1,w4,w2],[w19,w8,w4,w7,w0,w2],[w8,w1,w58,w7,w0,w2],[w8,w1,w4,w36,w0,w2],[w85,w1,w6,w7,w0,w2],[w18,w1,w4,w7,w22,w2],[w85,w1,w6,w7,w22,w2],[w1,w4,w6,w29,w7,w22],[w1,w4,w6,w7,w78,w22],[w1,w89,w6,w7,w0,w2],[w18,w1,w89,w6,w7,w2],[w18,w1,w4,w6,w29,w7],[w1,w4,w3,w39,w0,w391],[w1,w4,w3,w39,w0,w397],[w4,w3,w39,w0,w65,w2],[w1,w4,w3,w0,w398,w2],[w14,w1,w4,w38,w16,w2,w5],[w48,w14,w1,w4,w38,w2,w5],[w18,w14,w1,w4,w22,w2],[w14,w1,w4,w6,w78,w22],[w15,w180,w1,w4,w3,w2],[w133,w4,w3,w17,w0,w2],[w1,w142,w4,w38,w0,w2,w5],[w1,w312,w4,w3,w0,w2,w5],[w1,w4,w118,w38,w0,w2,w5],[w1,w4,w345,w38,w0,w2,w5],[w1,w4,w3,w148,w0,w2,w5],[w1,w95,w4,w3,w38,w2,w5],[w15,w1,w4,w3,w119,w0,w2],[w4,w3,w119,w17,w0,w2],[w1,w4,w3,w0,w395,w5],[w164,w182,w1,w4,w3,w0,w5],[w37,w113,w1,w3,w0,w2,w5],[w70,w37,w4,w3,w0,w2,w5],[w47,w37,w1,w3,w0,w2,w5],[w1,w4,w6,w3,w148,w0,w2],[w37,w4,w6,w3,w17,w0,w2],[w70,w37,w4,w6,w3,w0,w2],[w47,w37,w1,w6,w3,w0,w2],[w47,w4,w3,w17,w0,w13,w2],[w93,w4,w3,w17,w0,w2],[w47,w93,w1,w4,w3,w0,w2],[w70,w93,w4,w3,w0,w2],[w113,w1,w21,w3,w0,w2,w5],[w24,w1,w4,w21,w6,w0,w2],[w1,w4,w21,w6,w3,w16,w2],[w15,w1,w4,w21,w3,w16,w2],[w1,w324,w21,w3,w0,w2,w5],[w4,w21,w3,w17,w0,w2,w5],[w70,w4,w21,w3,w0,w2,w5],[w47,w1,w21,w3,w0,w2,w5],[w4,w21,w6,w3,w17,w0,w2],[w70,w4,w21,w6,w3,w0,w2],[w47,w1,w21,w6,w3,w0,w2],[w262,w1,w4,w6,w3,w0,w2],[w1,w4,w21,w6,w3,w22,w2],[w48,w1,w4,w21,w6,w3,w2],[w15,w48,w1,w4,w21,w3,w2],[w1,w95,w4,w21,w3,w2,w5],[w70,w4,w3,w0,w126,w2],[w47,w1,w4,w3,w0,w126,w2],[w47,w20,w4,w3,w17,w0,w2],[w1,w6,w154,w0,w2],[w18,w4,w3,w17,w22,w2],[w4,w6,w3,w17,w78,w22],[w85,w1,w4,w6,w3,w78]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 72) (nx := stop_x_5) (decHints stop_P 1619 [9287642076460098016,8962928277040038884,3125696184086463190,16336351018917999685,12732433378163339440,4939194584682127538,4927188743467320459,4836380294401769999,5066059265115403806,5629461338066642564,16441376650832390956,13241342339558062016,1102768261197201650,15296410503499034184,7125957526798070857,4928315001669739643,8893781624583032424,12875878381501568324,17882434585833530946,13242468240026446641,9504480566025040562,829757630431374094,71073391682123819,13287385288176743467,12397176694818703024,841188732003289992,6981752895135696872,16466431584565022948,14043397002875324338,12876964800051524672,4936199953082486343,1013098951198671944,2237751490283831822,795762814863443560,72255373172539569,16216072488105402635,1202655761597133489,4674844368312540683,1015764828198318219,1779356235251944331,16221475540803248254,1087204278194728961,3321702767485410841,5697162246878399926,1877896547545792513,17590521479929316910,2513096626118197393,1450161283671016448,2180503368453850113,1171573348821564463,3170833213656534532,78452354216674036,9806226105968566274,9800536485758292724,72356670358963200,4912035498310253633,16429729833413685327,16490759834904615664,16209515522776282048,4364542815008001524,288278690007034692,1093883090681520880,11670813670834773576,16209284494739314447,1154083757187941040,4340435347800009537,4296979468095008571,16279899072594920177,12948908530388353968,707065550610875331,11330564142173262094,7131962721672433439,6853989217927798173,8017800826610376769,9079785843859660311,3316479962993934817,15695113974923987412,2234896262597127961,15065718455582941946,16227870033883240921,5052808175990741456,9693963378346811678,89861562203442966,1613414931326961198,2166449184617524542,17610468913846509926,14514897057359150962,15056843069142224711,8010524054147502304,7722285139478217464,13165060640594113024,16728636244563769475,1153800575771654209,69870768848046977,606578847423737608,7579442700804392968,7355420190212165900,6882542259412999889,17316106392550700101,17752955793964739546,5701041990992573622,4735682752557360119,2012291135573391199,6162336638576294447,9845704755727781675,9300463762785960162,16335833685145684753,12745390415006671856,2981139171701207312,2355686199721531406,3141536920097202657,12878059813752954654,1366595358263068610,3317569254712396639,1038243478550610406,7524109818533378639,2383004400215623264,4287961355589432930,1261571430017959976,2454780784199905768,2573849733712538411,16409796783875231339,7726785059664344753,7740299662178597677,15123418696785804091,3272775202633802674,1228087879373884219,1591497030703474210,2486744249092154913,1737835861198825512,9287463568586318104,12760210138437091608,12948145844361520051,850561985296408080,3959238708555212,17874208582480759569,12948164346053212945,16150490970787487443,4263548880640156737,153127885342244923,12876548976081371680,17297287183110902707,5701614235524545587,19140444962373420,293266161171431441,14141156602257215806,8863158786257353475,16430269485747825435,178824645464736785,1289168786181596223,2729476140049358878,4612284294755532802,1419673175505901492,14806447420190063374,8867884582668278545,5722683399906070075,13173505770460001211,3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 146 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w4,w206,w3,w0,w2,w5],[w11,w25,w4,w3,w0,w2,w5],[w73,w1,w4,w3,w0,w2,w5],[w15,w1,w25,w4,w7,w0,w2],[w11,w25,w4,w7,w0,w2,w5],[w73,w1,w4,w7,w0,w2,w5],[w73,w1,w4,w0,w2,w5],[w1,w25,w4,w29,w7,w0,w5],[w79,w1,w25,w4,w7,w0,w2],[w73,w1,w3,w0,w2,w5],[w1,w25,w6,w7,w0,w2],[w279,w1,w4,w3,w0,w2,w5],[w1,w4,w3,w356,w0,w2,w5],[w280,w1,w4,w3,w0,w2,w5],[w1,w4,w331,w3,w0,w2,w5],[w15,w20,w1,w25,w4,w0,w2],[w233,w11,w4,w3,w7,w0,w2,w5],[w287,w11,w4,w3,w7,w0,w2,w5],[w14,w11,w4,w3,w0,w2,w5],[w11,w3,w7,w0,w2,w53,w5],[w42,w11,w4,w3,w7,w0,w2,w5],[w42,w11,w3,w7,w0,w2,w5],[w11,w32,w3,w7,w0,w2,w5],[w34,w11,w3,w7,w0,w2,w5],[w11,w4,w6,w7,w0,w2,w5],[w11,w4,w6,w7,w0,w2],[w11,w4,w3,w36,w0,w2,w5],[w11,w4,w3,w29,w0,w5],[w46,w11,w4,w3,w0,w2,w5],[w46,w11,w4,w3,w0,w5],[w11,w4,w3,w50,w0,w2,w5],[w11,w4,w3,w50,w0,w2],[w79,w11,w4,w3,w0,w2],[w66,w11,w4,w3,w7,w0,w2,w5],[w11,w10,w4,w3,w0,w2,w5],[w9,w11,w4,w3,w0,w2,w5],[w11,w4,w3,w0,w2,w53,w5],[w42,w11,w4,w3,w0,w2,w5],[w11,w32,w4,w3,w0,w2,w5],[w34,w11,w4,w3,w0,w2,w5],[w11,w4,w44,w3,w0,w2,w5],[w54,w11,w4,w3,w0,w2,w5],[w11,w4,w6,w3,w0,w2,w5],[w11,w4,w6,w3,w0,w2],[w15,w11,w4,w3,w0,w2],[w1,w4,w39,w7,w0,w2],[w14,w1,w4,w6,w7,w0,w2],[w14,w1,w6,w7,w0,w2],[w270,w1,w4,w3,w0,w2,w5],[w1,w4,w146,w7,w0,w2,w5],[w1,w4,w6,w7,w0,w33,w2],[w46,w1,w4,w3,w0,w33,w5],[w1,w4,w3,w50,w0,w33,w2],[w108,w1,w4,w3,w7,w0,w5],[w1,w4,w3,w374,w0,w2,w5],[w1,w195,w4,w7,w0,w2,w5],[w9,w1,w4,w6,w7,w0,w2],[w46,w9,w1,w4,w3,w0,w5],[w9,w1,w4,w3,w50,w0,w2],[w1,w4,w210,w7,w0,w2,w5],[w1,w6,w7,w0,w2,w53],[w1,w4,w3,w121,w7,w0,w2,w5],[w1,w4,w3,w7,w123,w2,w5],[w1,w4,w3,w7,w101,w2,w5],[w1,w3,w121,w7,w0,w2,w5],[w42,w1,w6,w7,w0,w2],[w1,w32,w6,w7,w0,w2],[w1,w32,w3,w29,w7,w0,w5],[w61,w4,w3,w7,w0,w2,w5],[w1,w115,w4,w7,w0,w2,w5],[w1,w4,w3,w7,w0,w45,w5],[w1,w3,w7,w0,w45,w5],[w34,w1,w6,w7,w0,w2],[w34,w1,w3,w29,w7,w0,w5],[w258,w1,w4,w3,w0,w2,w5],[w1,w4,w44,w6,w7,w0,w2],[w1,w4,w3,w373,w0,w2,w5],[w23,w1,w4,w6,w7,w0,w2],[w1,w4,w3,w7,w124,w2,w5],[w1,w4,w3,w7,w100,w2,w5],[w4,w3,w17,w7,w0,w2,w5],[w1,w4,w3,w7,w22,w2,w5],[w18,w1,w4,w3,w7,w2,w5],[w4,w6,w3,w17,w7,w0,w2],[w8,w1,w4,w6,w3,w0,w2],[w8,w1,w4,w3,w0,w2],[w1,w4,w6,w3,w7,w22,w2],[w18,w1,w4,w6,w3,w7,w2],[w46,w1,w4,w6,w3,w0],[w8,w1,w4,w7,w0,w2,w5],[w1,w4,w6,w29,w7,w0,w5],[w4,w6,w17,w7,w0,w2],[w1,w43,w6,w7,w0,w2],[w80,w1,w6,w7,w0,w2],[w8,w1,w4,w6,w7,w0,w2],[w8,w1,w4,w6,w0,w2],[w8,w1,w4,w7,w0,w2],[w1,w4,w6,w7,w0,w22,w2],[w1,w4,w6,w7,w22,w2],[w18,w1,w4,w6,w7,w0,w2],[w18,w1,w4,w6,w7,w2],[w1,w4,w6,w36,w7,w0,w2],[w69,w1,w4,w6,w7,w0,w2],[w1,w4,w6,w29,w7,w0],[w46,w1,w4,w6,w7,w0],[w1,w4,w3,w380,w0,w2],[w15,w46,w1,w4,w3,w0],[w46,w1,w4,w3,w36,w0,w5],[w1,w4,w3,w36,w50,w0,w2],[w79,w1,w4,w3,w36,w0,w2],[w46,w69,w1,w4,w3,w0,w5],[w69,w1,w4,w3,w50,w0,w2],[w1,w4,w3,w29,w50,w0,w5],[w1,w4,w3,w29,w50,w0],[w79,w1,w4,w3,w29,w0],[w1,w4,w3,w7,w157,w2,w5],[w1,w4,w3,w7,w122,w2,w5],[w46,w1,w4,w3,w7,w157,w5],[w46,w1,w4,w3,w7,w122,w5],[w46,w1,w4,w3,w50,w0],[w79,w46,w1,w4,w3,w0],[w1,w4,w3,w50,w0,w405,w2],[w247,w1,w4,w3,w50,w0,w2],[w306,w4,w3,w0,w2,w5],[w1,w4,w3,w372,w0,w2,w5],[w1,w4,w3,w378,w7,w0,w2,w5],[w1,w4,w3,w39,w0,w223,w2],[w1,w4,w3,w147,w0,w2,w231],[w1,w4,w3,w147,w39,w0,w2],[w1,w4,w3,w39,w0,w2],[w4,w3,w220,w0,w2,w5],[w4,w3,w39,w220,w0,w2],[w252,w4,w3,w39,w0,w2],[w1,w4,w3,w39,w0,w16,w2],[w31,w1,w4,w3,w39,w0,w2],[w14,w1,w4,w39,w0,w2],[w1,w4,w3,w39,w0,w33,w2],[w9,w1,w4,w3,w39,w0,w2],[w1,w4,w3,w39,w0,w399,w2],[w254,w1,w4,w3,w39,w0,w2],[w1,w4,w3,w39,w64,w0,w2],[w48,w1,w4,w3,w39,w0,w2],[w15,w27,w14,w1,w4,w0,w2],[w14,w73,w1,w4,w0,w2,w5],[w27,w1,w3,w0,w45,w5],[w15,w27,w1,w4,w44,w0,w2],[w14,w1,w4,w6,w0,w125,w2],[w14,w1,w4,w205,w6,w0,w2],[w193,w4,w3,w0,w2,w5],[w94,w14,w1,w4,w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 146) (nx := stop_x_6) (decHints stop_P 5065 [3882135940967039459,6773942708919722270,3906369329095259747,3523299310323381302,1835094665732808734,220116936987631646,373237886665035267,16150173109150875909,9223951823622448163,3834320118565056853,15948903510883624324,11624320578512847328,17504778935476261,1649164227712550534,229737538183704625,16547915049086263578,7090165415990654305,36298238123466976,1758763270065557080,1143947377476231198,1289223906919456272,16164228388558856222,229716797758185047,153246730982262096,1022370296682128355,2337675176564641872,1576318501055080962,4827877758598242334,16149371566035242563,24212611928031509,10324517491950637124,14758216593666967221,9005839452627400631,9548813550968588212,6234447756149869764,7369649200253174004,12818945924326694795,9706698950407415375,17600281459958134323,807063963294305226,820203448656149679,3678186937414056766,3523094238771558580,4904010616258229315,18207850667342017675,16610487153128170545,13308899146903872576,4806106841030603448,3121766464532213007,13283282115969701163,7362025344444607368,3135058531056429867,8947539232897389237,17659447755030866699,17491733977969886464,3104377314678363745,17362796219789447416,12942196892255356901,13886961890607650950,16569018735481906570,7420604573946481537,18122695730562983419,801183030696720635,7545371506249887670,12734122250895854565,7136851608691313551,12734403694419989812,13885876431614451584,13276144187330313410,850278779615644544,829195643544931116,13308344488331099183,9707148487220948160,13152342583076948860,13000635075310029672,7224727391220021438,5208611011389445163,13309342561787229323,5240136208801475392,16504421788043097784,7112885204531983937,13261773467877592037,13153742975669046144,13238427534816414567,8891929803804576648,13238243936071025125,16528428384748314192,12973838146251262853,2177981572887400370,4840015770085110837,7616728826536756099,819855463504176795,13151464629198940340,5087936596868491440,4990241483969292027,12918775930937575013,11212612061481900862,4590349666253731891,12731925783816961019,10030275825611488463,12917257094452953995,10030435771045591096,11188121214694732611,14719035185787331739,7502507970072429359,4915172788079051587,6133410884552287557,3509160927144396116,3423942639995929414,6110271967286150484,4158119790909884462,7225255270869873733,3423942678650635307,8881632026020858959,5056206164401355589,12890785578658638862,4663392479964003202,822021285279515318,9513282141827719862,6798781018955072079,8891367112229748920,13007657162105141428,13238364451964128071,9692279710557080455,828865046746259638,3329618284061589987,2167044157480108817,5836948799748055555,16158986523681034558,6052877765341905026,1596000363921884500,17389952321067110430,7926685000110629315,6332149045084963813,3675781919336911134,2175276033772639488,3315504428202754274,7071126816335294470,1019517907864158902,1036393072501614118,6985283388754519301,14312828162858529121,1289901740116379317,5200277365072487701,5787233695842839366,2256034461253509152,14658285601235755286,1630550872267594598,2168051666890331662,217070191072320278,2337675314033331747,10376594671822464002,153164470146171238,13142102607573181776,2477584674128454274,7838139537775362534,13936584373778343627,172371212702377612,3101591881518284885,27272335909070376,1585373584259681795,7383666925125066782,16249747050348380383,7523280842871878903,11389622565709373681,2021923968748048883,16226779204885389553,8552637032430635824,1274918290100500151,9286757912330625816,10914774013419138579,1202656521929758488,12817550143082528779,16249184135175602432,3156479488838131973,12875991579634633515,11390270934916927666,16240247306105986571,2166764481821310465,242963487772227040,16232364539147693182,16252102969767553205,2360320778463809952,76807694196630756,7387732984829313806,2596237644621815729,7385945033430589540,3414823786854616577,2167962193266483203,17394738495112618720,4819058335745761654,161568703018901294,284123048159162254,18303157793929953761,9081278940324776971,5692582991199531748,18221867494877462021,1612588584938377120,235367385577812246,16145754316894196574,2741037770273064004,72344588819436256,16159833647640241397,3315178548217381139,73470664082064388,6341156309785989121,11592441404331385877,792698408302285067,801080951005973367,11530393189489312176,16179760012525732064,207571893066138544,297274823524681758,1009123250792169744,13289912060868444162,2162539239575898553,11199130935189418203,148057034737975808,13166122533961728363,12689751432667993878,615173492236714006,76807621963645924,207548315986821646,16150436174838302750,6862364390399673376,13851948770155040772,1005762027576164611,16277118719262161816,6115964363366932034,16249464334397219296,6125079044093314049,76807631339135456,74643095767968542,8715977386640082177,5971967677117691487,12758900515845185573,1478424501732656672,2747304556253675697,1176852808715067686,4485660055792850960,1635420201585500011,144141611510205953,12804216086933713003,587744708913862326,4485660055813228672,1009108545374790904,2251544795977650936,7748409329148693502,16242346465806915691,6125491465896653498,2382406587309708034,1034356007542863344,13308744426838118914,4290676156949805856,7228023074930235930,6141567747491829387,14461591920222866193,16295131897985022032,2167042920546181120,2450556838188593378,17488650717762698000,9579914057553720449,4256330404581748540,16151016871586107662,3315178320763498049,12894615067682011279,6852748412221716448,17396847585089576475,16221474578730836136,5698890296630505473,3149408888779660826,13267046786854438943,6855237343411668662,3122449556970611383,10732093490658943733,17879910605257773280,6728197931593347651,16335773769425941429,2163050194091161840,13740454960550048338,3116524065433825555,144363678426284724,10313807067329991394,3115102512627115517,7966694206874902607,12734046055858090738,13166342034239304627,2693984955439713154,8022641508407977510,7722303418856406623,2440998563525378740,2314967998476020606,7733497163325527032,13165060833849620149,135683287135903984,4706027701091434978,16150471398677197867,4543606324859973154,16623103137650307619,1332799661577597873,716778537180443569,797559382303998434,1288625464209082402,16726461341222107169,2557800806728380692,2170929715154861854,5264474078382661152,2441270819049966353,9154428332324175630,13026677282306240788,10372060181410699334,7710365311761015433,1033724271246729088,5095894332898062616,1202713440230056034,9970782486457364353,6378985852688164440,18338903128145279790,6985280652838907013,17561904856449747756,13118810592865662645,822021677404020979,17778061162210113039,12734019984451713815,1252300523966686592,9312048840336072971,16506224459634850619,9430884382898088835,4287773445178742406,3117020929563959781,1017815852259546244,2306406104678932704,1738691693283135568,16229678086117789873,16242346534579694465,1767300807339282610,4722219159227819544,16510231856432710763,9849567103123229441,7710644939948120776,5793320592073845576,12732099506091451680,1536150890249481088,7747350615336649045,6127349603747627044,10022913933127979275,6997012592410169739,1228228230544613691,4280173472460445719,10020705774353454417,6967443661888651659,5866052948519165775,13308507782544183633,14463337353947691024,5821102682788776112,7746394428364098622,867820685473532043,6967602465272761132,12734031672107208204,836274301086452608,1886463685201367451,1662022564415869873,10140077865261140846,9286845848994417864,9876740526966104334,9303242240314579096,13596574773878144536,1016144194885697712,16190743786740912314,1015612412709772817,14738253585696953800,16251254751902618360,2166768056444786816,13142542063448996888,9693401741692263955,14464375290950569494,1418931106735743922,12781509383780087480,7366688880886230544,1536157067240624443,16158391976575723624,17650041320007368840,1011091109782110945,2382413196576440801,16311476966769418270,3882135933128023569,1546792969196143668,14123710665486032926,16366292224126754816,154535263616566024,3476279809389310466,1261910735991407166,3328756275390505482,2309874163781611568,136137280436318978,16379032193832444798,3593905558050053649,16154939758113600050,16213836076884574239,2522945987526344193,217015016092803875,136055844684824894,16154415359781438254,4747080971224948276,5773129716538245603,4038340230669942864,12761005637501276206,233626310477886272,16149364981492736926,16366610314715799089,2314887936809788265,16384401184299329587,1252898043931722593,47325601251713834,9862921817742787395,3666224703167398272,16216908233202348868,3535334701183016961,7140601811065239756,1165887014677047395,2168533867115253240,4788812082039864,2169223882882486289,1081459872431607320,217020518598053378,144645693863168008,1289241163833676258,5717003196716539934,9245908753935851014,2765214449001333472,578712843660953125,5936382026125936654,16289801456358286848,2172388815029935617,6773943589456970209,8598895268258177125,37992584731]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w14,w1,w4,w6,w0,w33,w2],[w14,w1,w4,w38,w0,w2,w5],[w14,w9,w1,w4,w6,w0,w2],[w14,w1,w4,w6,w0,w13,w2],[w20,w14,w1,w4,w6,w0,w2],[w14,w4,w6,w17,w0,w2],[w14,w1,w6,w155,w0,w2],[w47,w14,w1,w6,w0,w2],[w14,w1,w4,w6,w0,w22,w2],[w14,w1,w4,w6,w22,w2],[w18,w14,w1,w4,w6,w0,w2],[w18,w14,w1,w4,w6,w2],[w1,w4,w6,w56,w0,w2],[w1,w4,w3,w377,w0,w2],[w72,w1,w4,w6,w0,w2],[w180,w1,w4,w3,w2,w5],[w15,w1,w10,w4,w3,w33,w2],[w94,w1,w32,w4,w3,w0,w2,w5],[w1,w4,w3,w0,w33,w45,w5],[w15,w1,w4,w146,w0,w2],[w1,w4,w3,w350,w0,w2],[w94,w31,w1,w4,w3,w2,w5],[w15,w94,w1,w4,w0,w2],[w133,w1,w4,w3,w0,w2,w5],[w4,w6,w3,w17,w0,w33,w2],[w18,w1,w4,w6,w3,w33,w2],[w133,w1,w4,w6,w3,w0,w2],[w108,w1,w4,w6,w3,w0],[w15,w108,w1,w4,w3,w0],[w1,w4,w6,w212,w0,w2],[w1,w4,w3,w352,w0,w2],[w1,w4,w145,w6,w0,w2],[w15,w55,w9,w1,w4,w3,w2],[w74,w1,w4,w3,w38,w0,w2,w5],[w1,w4,w3,w38,w16,w2,w5],[w1,w4,w3,w38,w0,w2,w159,w5],[w1,w4,w3,w38,w0,w2,w5,w411],[w185,w1,w4,w3,w38,w0,w2,w5],[w42,w1,w4,w3,w38,w0,w2,w5],[w1,w32,w4,w3,w38,w0,w2,w5],[w232,w1,w4,w3,w38,w0,w2,w5],[w1,w4,w3,w357,w0,w2],[w48,w1,w4,w3,w38,w2,w5],[w1,w4,w3,w38,w0,w2,w5,w412],[w66,w1,w4,w3,w38,w0,w2,w5],[w9,w1,w4,w118,w3,w0,w2,w5],[w15,w42,w9,w1,w4,w3,w0,w2],[w9,w61,w4,w3,w0,w2,w5],[w9,w1,w4,w3,w0,w45,w5],[w1,w4,w327,w3,w0,w2,w5],[w9,w1,w4,w3,w0,w2,w160],[w273,w1,w4,w3,w0,w2,w5],[w1,w4,w3,w119,w0,w2,w5],[w9,w4,w3,w17,w0,w2,w5],[w1,w4,w6,w3,w119,w0,w2],[w9,w4,w6,w3,w17,w0,w2],[w9,w1,w4,w6,w3,w22,w2],[w1,w4,w3,w354,w0,w2,w5],[w1,w4,w3,w347,w0,w2],[w1,w4,w6,w211,w0,w2],[w1,w4,w3,w348,w0,w2],[w1,w4,w118,w6,w0,w2],[w1,w4,w6,w3,w123,w2],[w15,w1,w4,w3,w123,w2],[w1,w4,w6,w3,w101,w2],[w15,w1,w4,w3,w101,w2],[w259,w1,w4,w3,w0,w2,w5],[w42,w1,w4,w21,w3,w0,w2,w5],[w1,w4,w6,w221,w0,w2],[w176,w1,w4,w6,w0,w2],[w61,w32,w4,w3,w0,w2],[w274,w1,w4,w3,w0,w2,w5],[w1,w4,w333,w3,w0,w2,w5],[w32,w4,w3,w17,w0,w2],[w61,w144,w4,w3,w0,w2,w5],[w61,w4,w3,w0,w45,w5],[w61,w198,w4,w3,w0,w5],[w20,w61,w4,w3,w0,w2,w5],[w61,w4,w6,w3,w0,w2],[w20,w1,w115,w4,w0,w2,w5],[w1,w115,w4,w6,w0,w2],[w1,w4,w3,w0,w225,w45,w5],[w1,w144,w4,w3,w0,w45,w5],[w1,w4,w3,w0,w13,w45,w5],[w20,w1,w4,w3,w0,w45,w5],[w1,w4,w6,w3,w0,w45],[w1,w322,w4,w3,w0,w2,w5],[w281,w1,w4,w3,w0,w2,w5],[w74,w1,w4,w3,w81,w0,w2,w5],[w182,w1,w4,w3,w81,w0,w2,w5],[w1,w4,w6,w3,w81,w0,w2],[w15,w1,w4,w3,w81,w0,w2],[w1,w4,w3,w375,w81,w0,w5],[w164,w1,w4,w3,w81,w0,w5],[w15,w173,w1,w4,w3,w0,w2],[w175,w1,w4,w3,w2,w5],[w15,w1,w76,w4,w3,w0,w2],[w37,w296,w1,w4,w3,w0,w2,w5],[w37,w86,w1,w4,w3,w0,w2,w5],[w37,w35,w1,w4,w3,w0,w2,w5],[w37,w31,w1,w4,w3,w2,w5],[w37,w1,w4,w6,w3,w0,w2,w5],[w37,w1,w4,w6,w3,w0,w2],[w15,w37,w1,w4,w3,w0,w2],[w47,w1,w4,w3,w0,w13,w2,w5],[w4,w6,w3,w17,w0,w13,w2],[w47,w1,w4,w6,w3,w0,w13,w2],[w18,w1,w4,w6,w3,w13,w2],[w93,w1,w4,w6,w3,w0,w2],[w93,w1,w4,w3,w0,w2],[w83,w1,w4,w6,w3,w0],[w1,w4,w3,w0,w126,w2],[w15,w83,w1,w4,w3,w0],[w1,w4,w88,w6,w3,w0,w2],[w15,w1,w4,w88,w3,w0,w2],[w15,w1,w97,w4,w3,w0,w2],[w86,w1,w4,w21,w3,w0,w2,w5],[w74,w1,w4,w21,w3,w0,w2,w5],[w297,w1,w4,w21,w3,w0,w2,w5],[w283,w1,w4,w21,w3,w0,w2,w5],[w35,w1,w4,w21,w3,w0,w2,w5],[w24,w1,w4,w21,w3,w0,w2,w5],[w1,w4,w21,w3,w16,w2,w5],[w1,w4,w21,w3,w0,w2,w159,w5],[w129,w1,w4,w21,w3,w0,w2,w5],[w300,w1,w4,w21,w3,w0,w2,w5],[w185,w1,w4,w21,w3,w0,w2,w5],[w235,w1,w4,w21,w3,w0,w2,w5],[w54,w1,w4,w21,w3,w0,w2,w5],[w1,w4,w21,w6,w3,w0,w2,w5],[w1,w4,w21,w6,w3,w0,w2],[w15,w1,w4,w21,w3,w0,w2],[w48,w1,w4,w21,w3,w2,w5],[w66,w1,w4,w21,w3,w0,w2,w5],[w15,w1,w194,w4,w3,w0,w2],[w20,w4,w3,w17,w0,w2,w5],[w47,w20,w1,w4,w3,w0,w2,w5],[w1,w4,w6,w3,w0,w126,w2],[w20,w4,w6,w3,w17,w0,w2],[w47,w20,w1,w4,w6,w3,w0,w2],[w20,w1,w4,w6,w3,w22,w2],[w15,w1,w199,w4,w3,w0,w2],[w15,w178,w1,w4,w3,w0,w2],[w15,w1,w4,w202,w3,w0,w2],[w15,w1,w117,w4,w3,w0,w2],[w1,w4,w6,w3,w124,w2],[w15,w1,w4,w3,w124,w2],[w1,w4,w6,w3,w100,w2],[w15,w1,w4,w3,w100,w2],[w4,w3,w17,w22,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 146) (nx := stop_x_6) (decHints stop_P 3427 [5200287991790439974,2314888014429563718,6995810129071552526,5766015458939917909,5071302103939776384,12760423986725537323,9359149501600817763,5828784163483832379,1225068023297212485,7081141877660729109,9224779694686995749,2162290844609298656,16239452499373591871,16221474239018975233,135422732112035333,6846040847988285472,18303157880114650665,2314313509859615748,17878734038934374880,17874208445008281699,16338498963506316273,2171825865076522497,17369821914002883041,584942265244442983,2306375576602140942,2162256687907995678,16149363335213490660,16149367167096709155,3135039145523551763,2336841208526059563,2357647083227194750,16311476966769680414,2585099242055933457,135422740669542112,16365544347255562782,792125431707362949,16297205641936511463,6390658870673366881,5200280480881056512,2739884184085867334,2333170364800729638,1289188386804334082,1576292951674445854,8463922365587998,1193418846030155266,8685042929644987166,13050120765958560647,1953297463659684577,7384740452164022456,8897718113871706235,12959217698724145163,153178130421058432,509311593725691216,13178125331590024742,2861441744312671009,2314885539593433723,3115373495328153467,8879756108231783467,2894472130707996475,2500768975659524738,830922935966902286,2324616846006296383,12686112393400428034,12876393450994446608,12838269066290089506,16229678085832577971,9286769044493114247,16229678086335895174,16242346534574431105,12733957751347445281,9089810100668904114,5035057509275764197,16149364977734639902,1289293939888492655,16149364977466212382,16325372043956457583,12932072380409652865,7722597524036069817,13164921002760041119,1265808300932378806,13060914156276316949,612297891522826321,6344465152280540949,11480150476531454091,9079786929354900740,1288678213880254948,16191213746196045854,835830425438423712,8146433039384908043,12720048537583977745,2524407252472368625,2757939410426246104,8873784174896678496,9665624433719181346,7070763575431836731,3109172741931403793,11184191072058614376,8072474814848201073,172371211490171744,9417064247468367957,8086688891590992482,1257525607634653191,12253063943728859911,3114944551507725067,5777590694011069107,1257384868004360784,4288054919839219751,4806101680619792818,2484623257283672866,12838402970805187072,12980053564861768626,17429495714988043074,360915913750504025,4254513012495221285,2782988728212290363,2606224364252433922,12745885333509444530,12948608357209615143,12682734829757475651,3108111638031632054,840805029181055531,1268667302836920543,76576655817470835,2181958964475920865,135422607525675489,3136723185020503294,18307662454470875179,16149364986324574733,2441240161034509861,144188722718957598,4544290216756765326,1953202683861147164,10367600943748866347,16222725285449964208,16220595532871098801,12878181749739098554,3450071916107784578,16249750345328265250,4159552547697731621,2166282067037402451,1746857625691947280,9734685673450016991,2585099248307405282,16214082367489188064,4468100799217683969,135422603230581220,16437577764921532798,1288877208353381905,3842472369949368350,16430540674717062624,2180660385106234880,12690605952916075824,328202022156109064,5323287838893932862,4468452857254109470,2171825873938678241,1288730989918306784,1576292978947907614,16221404987102716446,2162258189500882433,1216081189964926466,6944625521174011934,2181958964474876384,16288959161450758625,7351596496868875793,3316635062012764384,1289223571146408214,2170858029516382238,16285049520876552673,2162256686524269059,2585099256823947748,2747200050484551170,1585285889482165766,16432439191996863423,13862112710879241761,77089375326051851,6773942834713075232,16149364976661245698,16156209853778235455,2163141853269029221,6774370634868721158,18104477365471412705,2179812621140313658,2773655616703455456,3321617365297291488,1254267915157259744,17501282916949648352,7497954696106512653,1618904295160242401,11486091175511595190,2168068180195941911,16236147625121031648,16178733190525493249,2166759316300766737,2747301462716323296,9047884983059998,6213196732534493478,9153700066189805467,4943694042580496487,9923813206915577651,11170645672783704094,7472627949850552735,64458183673840980,17708007915062173698,7358418481872314653,121785779950932408,5788610391308966758,1980282774856140293,31302203151508824,8002245730316031987,292177344388531137,8865249967577463566,3323162946033419236,12245851914300969477,1011073545010076575,12684432470572269585,4819401294957631489,16239423001557623326,306363454447354881,9226382168447564278,13237224243802935325,15564533773573205063,12998526592325910961,1467474924024124679,6994290910101307569,12760342682728924416,16229678085832579760,7497953786055039879,12971862792101093736,1243473001391342001,7040845202676076555,22523497037566219,2053887837111124229,6908815471191722769,9345453141089739697,5621024627813155297,16150016978256793094,5035133098116928800,7300930935973863454,2676229049925108193,10439203272441994774,7533813224260929747,9860543837593724467,17688787763256387507,7740449217810281417,6681087432717733261,1806188742308760924,637415456819959905,1946415982541896454,10191769151037606103,399684386582135160,5240093204934427062,11514004041327672134,6946910065588065677,12691722119056198591,12648456357562507536,12998611974754437985,5793459693394900983,3096331468119867422,13373581003051180511,433101044429844656,7053307744505859340,6994655782638718500,16431297739606876709,12889437406484107265,1153224988101212935,13896763468177152816,362577011739919370,443077142301246436,73466927428344606,13773100085515519233,136242374249227209,18542425411690000,13772311400715125761,972560859785090347,12689778915340838060,12988451702151446961,12682611546142739974,2513291171316424470,6234368653726278,1244747505443341537,16153866512162488592,7502434997255544389,293371855199147624,1734167460768166462,12961392789769028068,135454382416924163,4629665361861608446,1954001354712277022,1274903531687185163,16149364986861446174,135454411891540915,14844394190543985726,16221475338671546461,2170014698842889729,135492963384825312,16149364984780816926,16175555480058007617,57360]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w18,w4,w3,w17,w0,w2,w5],[w18,w4,w3,w17,w2,w5],[w66,w4,w3,w17,w0,w2],[w18,w1,w4,w3,w22,w2,w5],[w1,w4,w6,w3,w78,w22,w5],[w169,w1,w4,w6,w0,w2],[w1,w4,w207,w6,w0,w2],[w1,w4,w209,w6,w0,w2],[w43,w4,w3,w17,w0,w2],[w47,w4,w3,w17,w0,w2],[w4,w6,w3,w17,w0,w22,w2],[w4,w6,w3,w17,w22,w2],[w18,w4,w6,w3,w17,w0,w2],[w18,w4,w6,w3,w17,w2],[w4,w3,w17,w0,w2,w161],[w130,w4,w3,w17,w0,w2],[w4,w6,w3,w17,w0,w404,w2],[w249,w4,w6,w3,w17,w0,w2],[w4,w206,w6,w3,w0,w2],[w1,w4,w6,w3,w390,w2],[w278,w1,w4,w6,w3,w2],[w193,w4,w6,w3,w0,w2],[w1,w4,w6,w3,w385,w2],[w1,w4,w330,w6,w3,w2],[w1,w4,w6,w3,w0,w104],[w4,w6,w3,w366,w0,w2],[w85,w1,w4,w6,w3,w0,w2],[w18,w1,w4,w6,w3,w22,w2],[w18,w1,w4,w3,w22,w2],[w165,w1,w4,w6,w3,w0],[w85,w1,w4,w6,w3,w22,w2],[w1,w4,w3,w22,w2,w161],[w130,w1,w4,w3,w22,w2],[w1,w4,w6,w3,w78,w22],[w165,w1,w4,w6,w3,w22],[w303,w4,w6,w3,w0,w2],[w1,w4,w89,w6,w3,w0,w2],[w18,w1,w4,w89,w6,w3,w2],[w301,w4,w6,w3,w0,w2],[w1,w4,w6,w3,w382,w2],[w1,w4,w6,w3,w381,w2],[w15,w1,w200,w4,w3,w0,w2],[w15,w179,w1,w4,w3,w0,w2],[w1,w4,w3,w379,w0,w2,w5],[w1,w4,w3,w346,w0,w2],[w1,w4,w326,w3,w0,w2,w5],[w1,w4,w3,w376,w0,w2,w5],[w1,w4,w3,w154,w0,w2,w5],[w1,w3,w154,w0,w2,w5],[w256,w1,w3,w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 146) (nx := stop_x_6) (decHints stop_P 1611 [12690598400284819938,136302067070414343,2310593840172506644,986290384781041694,2080700274306048590,16151562001720664094,135492963384156232,4747351546316055710,121599256858583582,2314924983380215560,6634277358218125342,1233432762968310497,1481929570363996944,1419672997105581435,15123398826795315515,2166712875259467539,161567852561767195,16149364985787704046,2171264426682949153,2657158972592506848,2171263915516879134,7998956175408121824,1193418846030159362,1576333399956775180,16239454552903918304,1018623160370896385,2167043147619889184,3324833140417896450,15559961933690970593,12876094985664204816,4674839905313206547,5107108023042028000,3323162946047115358,16239453453340910048,14844146082744905217,12817840563637064164,153155441430638087,15471984096707042,7998923031963774465,16150436158481116675,301180291465142304,2378247018638794768,2513326604935119403,4504703450808801,1445871037295104001,16159724866245628974,16149369374438981653,4747326107573886537,4805951180384774955,4629716088234408782,899328251778071326,2500256984788049471,12746448103550350459,4806101849859997975,16149385204142967870,16464599354097852451,135703993914498577,2368932849481016446,2169240801236869406,135704026667688420,135404866590859646,16149364986861445774,135422590345863201,2181958964506330110,2166761445536956897,16149417753219973088,16216901773550558743,9079787423300419073,16188452906047771108,135393853285932577,16131926944576832062,2316616209998618176,1252599793377955842,17939541731360777739,2180789102371299554,4859106929074373090,144713452329962992,12330293933621903842,2918975202729784305,5197349552107063296,797497447898170370,1333771805397434240,12324962468283023489,1289067775482637073,1419726226403851134,3119553335881579278,483767533164409899,12876040009954704162,16292631609682365986,13726755795473277360,4887532664441742259,2572136013942350285,4504703532605755,1644624672496553985,135688560221085726,2368928606321763358,4259867386020225310,16126628268374478203,7888966340049966224,12788845371698408909,7489832698122408883,1993717201285901627,1645732628199800747,12784341375930547565,16264483932465732374,1980315076459671647,1962177540435049243,135704038793624347,2368932849481016446,4747231619553812766,17730150736968428358,145610533022917129,2743080902159502880,9287128490627007014,1020080857819659138,13260989849409828856,16149389466354709488,16288959367588421191,135703993914498577,2368932849481016446,2169240801236869406,2585099248307405282,16148850541636493536,1315809952053337629,2427969485607538945,1469216013383899153,16250709369822384385,6187965026884924465,135703936493512054,16221444552342496350,7220453491415121409,7302654970105553019,2368981781005080342,16149916743144522496,7277852192369874464,2328467523312752215,2585201856413446724,7451205754748278310,4818939978294629654,17302794713134533678,135402754683363366,16149404550490544926,2176611016721374769,2166444648761930465,1504]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 350 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w27,w1,w25,w3,w0,w2,w5],[w14,w1,w25,w4,w0,w2,w5],[w1,w25,w4,w3,w0,w103,w2,w5],[w181,w1,w25,w4,w3,w0,w2,w5],[w1,w43,w4,w3,w0,w2,w5],[w282,w1,w4,w3,w0,w2,w5],[w1,w25,w4,w3,w7,w0,w2,w5],[w1,w25,w4,w7,w0,w2,w5],[w1,w25,w3,w7,w0,w2,w5],[w1,w25,w4,w3,w0,w33,w2,w5],[w9,w1,w25,w4,w3,w0,w2,w5],[w1,w25,w4,w3,w0,w13,w2,w5],[w20,w1,w25,w4,w3,w0,w2,w5],[w1,w25,w4,w6,w3,w0,w2],[w15,w1,w25,w4,w3,w0,w2],[w11,w4,w3,w7,w0,w2,w5],[w11,w4,w3,w0,w2,w5],[w27,w1,w4,w7,w0,w2,w5],[w14,w1,w4,w3,w7,w0,w2,w5],[w14,w1,w3,w7,w0,w2,w5],[w1,w10,w4,w3,w7,w0,w2,w5],[w1,w4,w3,w7,w0,w33,w2,w5],[w55,w1,w4,w3,w7,w0,w2,w5],[w9,w1,w4,w3,w7,w0,w2,w5],[w1,w4,w3,w7,w0,w2,w53,w5],[w1,w3,w7,w0,w2,w53,w5],[w42,w1,w4,w3,w7,w0,w2,w5],[w42,w1,w3,w7,w0,w2,w5],[w1,w32,w4,w3,w7,w0,w2,w5],[w1,w32,w3,w7,w0,w2,w5],[w34,w1,w4,w3,w7,w0,w2,w5],[w34,w1,w3,w7,w0,w2,w5],[w1,w4,w44,w3,w7,w0,w2,w5],[w23,w1,w4,w3,w7,w0,w2,w5],[w54,w1,w4,w3,w7,w0,w2,w5],[w1,w4,w6,w3,w7,w0,w2,w5],[w1,w4,w6,w3,w7,w0,w2],[w1,w4,w6,w7,w0,w2,w5],[w1,w4,w6,w7,w0,w2],[w15,w1,w4,w3,w7,w0,w2],[w84,w1,w4,w7,w0,w2,w5],[w1,w4,w3,w36,w7,w0,w2,w5],[w69,w1,w4,w3,w7,w0,w2,w5],[w1,w4,w3,w29,w7,w0,w5],[w46,w1,w4,w3,w7,w0,w2,w5],[w46,w1,w4,w3,w7,w0,w5],[w46,w1,w4,w3,w0,w5],[w1,w4,w3,w50,w7,w0,w2,w5],[w1,w4,w3,w50,w7,w0,w2],[w1,w4,w3,w50,w0,w2,w5],[w1,w4,w3,w50,w0,w2],[w79,w1,w4,w3,w7,w0,w2],[w248,w1,w4,w3,w0,w2,w5],[w1,w4,w3,w7,w0,w2,w128,w5],[w106,w1,w4,w3,w7,w0,w2,w5],[w1,w4,w3,w7,w156,w0,w2,w5],[w131,w1,w4,w3,w7,w0,w2,w5],[w66,w1,w4,w3,w7,w0,w2,w5],[w27,w1,w4,w3,w0,w223,w2,w5],[w27,w1,w4,w3,w147,w0,w2,w5],[w255,w1,w4,w3,w0,w2,w5],[w27,w1,w4,w3,w0,w2,w231],[w27,w1,w4,w3,w39,w0,w2],[w1,w4,w3,w39,w0,w2,w5],[w1,w4,w3,w39,w0,w2],[w27,w14,w1,w4,w3,w0,w2,w5],[w27,w14,w1,w4,w0,w2,w5],[w27,w14,w1,w3,w0,w2,w5],[w27,w1,w4,w3,w0,w33,w2,w5],[w27,w9,w1,w4,w3,w0,w2,w5],[w27,w1,w3,w0,w2,w53,w5],[w42,w27,w1,w3,w0,w2,w5],[w27,w1,w32,w3,w0,w2,w5],[w27,w34,w1,w3,w0,w2,w5],[w27,w1,w4,w44,w3,w0,w2,w5],[w23,w27,w1,w4,w3,w0,w2,w5],[w27,w1,w4,w6,w3,w0,w2],[w15,w27,w1,w4,w3,w0,w2],[w14,w1,w4,w3,w0,w125,w2,w5],[w14,w1,w4,w205,w3,w0,w2,w5],[w80,w1,w4,w3,w0,w2,w5],[w1,w4,w334,w3,w0,w2,w5],[w14,w1,w10,w4,w3,w0,w2,w5],[w14,w1,w4,w3,w0,w33,w2,w5],[w55,w14,w1,w4,w3,w0,w2,w5],[w14,w9,w1,w4,w3,w0,w2,w5],[w14,w1,w4,w3,w0,w13,w2,w5],[w20,w14,w1,w4,w3,w0,w2,w5],[w14,w1,w4,w6,w3,w0,w2],[w14,w1,w4,w6,w0,w2,w5],[w14,w1,w4,w6,w0,w2],[w15,w14,w1,w4,w3,w0,w2],[w84,w14,w1,w4,w0,w2,w5],[w1,w4,w3,w56,w0,w2,w5],[w72,w1,w4,w3,w0,w2,w5],[w275,w1,w4,w3,w0,w2,w5],[w1,w10,w4,w3,w33,w2,w5],[w1,w10,w4,w6,w3,w0,w2],[w15,w1,w10,w4,w3,w0,w2],[w1,w32,w4,w3,w0,w33,w2,w5],[w34,w1,w4,w3,w0,w33,w2,w5],[w1,w4,w146,w3,w0,w2,w5],[w94,w1,w4,w3,w0,w2,w5],[w1,w4,w6,w3,w0,w33,w2,w5],[w1,w4,w6,w3,w0,w33,w2],[w15,w1,w4,w3,w0,w33,w2],[w84,w1,w4,w3,w0,w33,w2,w5],[w108,w1,w4,w3,w0,w5],[w1,w4,w3,w0,w392,w2,w5],[w1,w4,w3,w212,w0,w2,w5],[w1,w4,w145,w3,w0,w2,w5],[w1,w4,w3,w0,w386,w2,w5],[w55,w9,w1,w4,w3,w2,w5],[w55,w1,w4,w6,w3,w0,w2],[w15,w55,w1,w4,w3,w0,w2],[w1,w4,w3,w38,w0,w2,w5],[w1,w195,w4,w3,w0,w2,w5],[w1,w4,w328,w3,w0,w2,w5],[w9,w1,w4,w3,w0,w2,w53,w5],[w42,w9,w1,w4,w3,w0,w2,w5],[w9,w1,w32,w4,w3,w0,w2,w5],[w9,w34,w1,w4,w3,w0,w2,w5],[w9,w1,w4,w3,w0,w2,w127,w5],[w54,w9,w1,w4,w3,w0,w2,w5],[w9,w1,w4,w6,w3,w0,w2,w5],[w9,w1,w4,w6,w3,w0,w2],[w15,w9,w1,w4,w3,w0,w2],[w84,w9,w1,w4,w3,w0,w2,w5],[w66,w9,w1,w4,w3,w0,w2,w5],[w20,w1,w4,w3,w0,w2,w53,w5],[w1,w4,w210,w3,w0,w2,w5],[w264,w1,w4,w3,w0,w2,w5],[w1,w4,w6,w3,w0,w2,w53],[w15,w1,w4,w3,w0,w2,w53],[w1,w4,w3,w0,w2,w409,w5],[w1,w4,w3,w211,w0,w2,w5],[w1,w4,w118,w3,w0,w2,w5],[w1,w4,w3,w123,w2,w5],[w1,w4,w3,w101,w2,w5],[w1,w4,w3,w0,w2,w407,w5],[w42,w20,w1,w4,w3,w0,w2,w5],[w42,w1,w4,w6,w3,w0,w2],[w15,w42,w1,w4,w3,w0,w2],[w1,w4,w3,w221,w0,w2,w5],[w176,w1,w4,w3,w0,w2,w5],[w1,w32,w4,w3,w0,w394,w2,w5],[w272,w1,w32,w4,w3,w0,w2,w5],[w34,w1,w32,w4,w3,w0,w2],[w1,w32,w4,w3,w0,w13,w2,w5],[w20,w1,w32,w4,w3,w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 350) (nx := stop_x_7) (decHints stop_P 9557 [3460421490879693283,11556202193369315552,712657270531219486,137955749232771902,6946204498095256430,280083008378571273,16154032805234387582,2207854662718463537,16168732109832401632,2162625985535582369,1058398830459019434,3315494155238514224,724527112194051587,3460421675465443086,16154658466980343520,652467302533301424,2162258945501956622,3665969541988696899,11659259912864281138,3473121812155916314,6981130337930564926,3665983087459737696,361698841348159030,9619830576104081930,15782053467062008405,3485276004999508736,217022841805267715,424198191890760451,2208487463041631024,9572253961233696,3842508575487615146,16154963191170479156,5972020465411612691,12254384608886018334,2261813587563732481,3904117516195543607,8357109307759985926,7502775007506989802,16357672112522024195,7143592413512299368,4901113395022094563,3409383732393558867,7157079647963250944,17388399337566916832,3520413160155257459,1010272391050318676,5783798457778051745,504694559146837056,77176087039051038,2181958964475069486,12745384826955104737,16145651027207261706,135422594653417508,289372760174560254,8463920755000352,76004638383095301,16240651156094648590,13741011457086008833,12882805526054169454,3211333446386060166,9651482166344101003,7867721449268622982,18078912313631321995,11172972382066585505,5694223271122153957,1221008989625458258,13297863852697145695,18152861271366086838,11239748801320578027,6187120153450196731,18425439505222074127,1220773483843628918,7274997135795549519,13084910815513904885,1124628851302726079,6260862179436640689,6621231412923256377,2208349197850354659,3476812592962249701,16437576832544932608,220129990299436337,17294722932191692421,11937933296603234434,16182979433283575889,16149364985793536019,16176458036053336147,3888997048092856401,4194598787278393395,11761212240285413898,8689547218977501747,7143869166081482407,17538009506101540477,2189737941652444429,7279357370725468973,10914044432775246437,12067000822349126038,12805536180120285094,18044495357093098273,3473686961308698147,16357954158732735992,4215619405161405315,8613547233434022691,1005184192400749034,9579262945698133669,11976046097672269833,11184334957635636938,1036781784938792182,3397459493631984483,7671716451809059434,18166226260297483770,18101879381116455810,11649187418801927926,1878539917956916897,4256282425327329331,8603879317709486097,13553053214714757354,14708211136947858049,17991749805205252527,1054653383315167386,17501281313562993377,1920763347586965938,17429336323474243953,16258805725317960096,3531916165314093472,4206198447012417328,3422225754031349635,806939362161029884,1270352726922041907,2208873530168557842,3578815498790313495,3536355885726240814,3544667240151456273,15203115361621528799,3548485975347507923,1823727066061803057,8150010638528023342,11880965222864843233,286180761977004257,13668428227784224771,3473085243148241677,16157290628349898976,13308613789499916339,5406766929071599528,3761699961474135776,89524138871357754,10064469889085473630,14042243063019047852,14192106871364537092,4543574631785607936,9259483717621325315,7358898013219322368,220119270329566770,224619098944966146,6264901284508336176,5755682813424769562,5251414805700719808,4468099825420682852,17395268107720691202,135389790987215302,89883242781488238,17667059560215535670,16163510184937803960,2168331039032792817,433194390878756359,16145422603278159363,16163429736789595218,17356896113844420880,512873201386717414,724519905782334750,12613175748133257998,6054278263940808718,1011621347164767572,12682451035174739482,512873200312430595,4494315357642360094,17673625032528498352,16164509993419423878,796947881176989970,1157681256100198064,360305632442601696,10094063978126771392,2163047600248193761,8016449539085961435,5020671243368574287,5094773999937672901,17303076204991680840,2369054965683475936,17939337875952838182,107945687772058613,16640895004772815105,2041559654082867285,5828093926226702565,2314323203504547825,3119339962880442398,5486723689461400244,16225944853771464736,6846036456498012193,1157462496757019181,1240728183970121040,5785758562555921723,2327275523626701115,2500256594929172768,6544489665347973810,3147219737356991189,860436129901259579,3397507599396239407,1005350891511823146,4564383009514512319,11473803727194193702,17561074220703792979,289935973085672839,12489819100530656772,1157566168217638085,17673538157952235108,5094863057758381360,3316145215341531464,360540178739849320,2184721793410990341,1753315263444540636,240104009258827953,73470486627288403,4806535223727432961,1360683031895675208,6129749081181913630,9570909820169808,16094194770530480145,6409454626054426720,9998193922465293070,6365057397532471376,1031480101907301719,3166229917951433048,3848883082016828501,6437899310270199480,13911039649561776309,16539950785246924277,12406951519403271552,17344865699465875903,5886685575895602491,17072032512367093292,6895826149693781259,17922271290986300719,1075340732503553368,7732552365762154326,6304819554078357131,13886861595213425726,17430462063206908094,9608850969997189001,117429151999637643,5472068260956688432,13099565110800414737,1202760925184836956,1505629045988331749,16567640565568197947,16216074149361438996,14043808146351919282,12247559054599853918,6680469022219608545,7740423661779214126,7660972998770002712,9796374709420822890,1289502774134567909,10022016050446356847,1536186663911010584,14673257257364077489,14684850718256732875,4258258637595694353,5795874506745663770,4995710259597921217,3611329508956726005,16150717650572481248,339182973377073201,6540823150095007883,13858989274111188757,2765774289533345284,16555783381963507024,1245323036764520946,2513046104406237195,5767653515482703398,6108376775472979536,6169739079392473163,16544535421398785806,135683108653592337,1009335311546909774,16221438105132860420,1010789826951253505,135404861490531849,2306125781350239246,13975800216651047979,2307339178000826868,266014232384172546,361700864111083595,1293923979672619935,5507256714938662735,5501944418226455750,15802017895787577845,1093906733562473483,9322258879323770707,17657255833781169003,17729379155532047824,1949590932254232224,12104481615329149413,558237309338695765,10439471342692512542,2237733838215909856,6773942834612411948,16149362974167798242,12736105738493017269,11750786542229729593,8723818898741305569,1539123533126372247,1274812393353186837,14713278678092680728,1536256360846566193,10137621457607819605,1878372739555494091,8723818953669745166,9286910719726917783,2368950611757383905,2585102332840845792,8615632493867979488,21119548243669385,2319426240571834632,909563426434834480,699944583937659099,9009458425421856,5484824563477616505,16154482236552250544,11465607567723520160,17574171716780490957,1228930803635915813,14251489013364990176,13856173909271779102,4482574972465728542,2536003999239477304,2538394246280264575,11606033744738144341,4039226953002320416,9161234920213461534,360907694829563452,765649363293909733,16173517183631885070,15344010293534580880,1009718936467276259,16383534560316360163,1026432648399086426,648022806490648122,2443975008779386421,8021809101488122398,17357919634049409850,3675469051054842823,3473120142168367872,5768602315871432928,2314938514343462144,310187501507186704,1388026781382150335,2585103432876613651,2368914376911683632,1216131193028730928,12749936964822634720,135952482787438832,11470857313694515253,4210673014544252735,3094846999965469424,5787130675210527507,9375914372174467152,2234867270523228176,1374586909992427070,1009654053653557296,3675468488916404232,16146270406642250208,8002335788254646354,1009337732623708930,3461843352774772195,2162010430120350512,1874395051009968611,3598464067762790561,23454040407212515,1374516269239361029,3913124362924855264,12840734108660676919,3895110574629921585,7684044921849918374,17739716361269117946,3707486771947561841,5779840374812131266,7125541374595314437,1289061256832627555,3576105705031312154,1406192020320490401,76699814054794003,63335035388829665,16357886406691090915,1793298942316970773,16410580755040727011,424186286084993025,139051938610864176,135955085252428542,5404882584723464962,4846873774748884960,6187978942341714707,10769520444509783124,361205928634417633,1176248816321430368,10327008980187144208,73480375070032907,10769519582646705665,1225070224345465313,292261945535386336,1034368747641656590,2572995839026849195,9541790969332899870,2329801376709783828,2315418793987354144,1261290491710865666,6935614155499042059,9253495497328560911,16159167323929120784,2167733151334088272,9541790969369079237,7062329234278101268,382909867982983778,16177000505322602753,4847032088618696837,17717270143920767043,16149362910578143773,2164030230707060802,6008662009894011137,17717194004793526272,86095350511763703,2163826651934143262,1010796298276823193,2873329624452825570,135615972286521630,16446586205153387102,6774260729873702417,1010985557169148386,135651152095153673,8722971607510934366,238794348596733847,9287410906023793507,3703707783753949747,8095027437200533353,1004973086046919008,3906370615991744630,7836092948897916472,17763901139870702322,3520513503819206592,3546074760857474552,10914770806096540170,1020116134489389735,12923449049685725224,8761206027534623593,3933346662522234794,3675048634874159206,6980403971680694550,7509249035192372729,4629882995864951794,72391092081844304,3481287138514120193,17001334974207362613,207659200497652192,3837914538621732126,15782022535304263011,1193578009974555360,2163135539690201104,292175621458497471,1216002746025238608,18092327040061664,10588106720781668836,17004994187846098976,3319399288470761696,5405161798915597280,16149364985787703808,2166761386256908352,12745220054826623200,4629946776577694477,337852438336960559,12830773995463908848,4662338883239019074,17441103325431810879,2715424985281893149,16119260408909475263,4544149740502060081,16191549242471608604,16148569080067055688,16149416842200221136,7494674973288635969,260647895890518376,4747565886926962574,16149364976660898078,3698358260309433873,809022001111184213,3842473401632567987,3617017472474493011,5967024201992082702,6130937439810640190,12818656441009068977,1011633858297222324,4468430670154370564,6773710712235167237,1374604570899907043,7926670940991141344,1360109206344044553,16150154764276523038,16145651576971255856,4123381772483354640,1410632934127173937,10511434639652020243,2159214329786798304,6806596653335896868,2499747100781900258,9417792267892792868,207730603174079243,2157261957847392770,2572138200904245780,12819635040310926494,4751773386366520192,17438417280278080283,9287057891445932609,12979569511403887387,12864568684498850034,12948051355255683202,599638466461638834,13884915460982425048,15572077205076322349,830926778635135013,12939813196122697912,1954061626407272385,12843404236162216371,11608613459188163377,2869675437404127776,146809160982734350,2652517004971476850,3630661489573181298,3901812733665224242,2743080674129222531,292173104668631552,16149364997867445763,2193499828588130452,76003801525256673,450887444976238862,5984826186711040481,5788065871243925843,6103702751660822798,16544929997188362270,3179110611282721202,17719355503007177499,17417923836197844540,9017221452272661852,1953193020342055346,12889894915053597234,536493545740530209,2482225170395279874,4255375746755088464,1952525606436581915,5413806905283975953,3108158989508747266,7111964524780667359,14271335591925483446,13574095203612714027,7090343866459665330,12810114628213417391,9415649273987868202,16116978626551628255,6946387375454629185,17874266007583154277,14465820052132976141,10119097839229579624,13306762626948541979,4475177369369018801,16264885734337111675,1088540818397690752,13266314741244094385,9672996227666811745,456662491996382854,1983322588420447062,15914628286709487643,3582318963056122646,2347064121886978603,2822118376747333408,2751174589135567538,13122223649071629574,1661865671956466416,2168326502290495255,1290031415025253562,12762763335671290651,17374396838862852513,8205591650149463069,4612214884329906206,16213011576290944224,16213082287823134721,3810063839347634177,8330343424246232366,3698354908046783347,3978709476499084085,2658656383631766071,1033310377310441951,16507132926334423383,8225668719474685105,8304078078867530535,3738040831812244339,1010915184953734960,9081365716610911749,136055775917115087,1369147341922333470,216751134662320147,506934247420932400,1009155991295365127,1144798441435778561,2171270613878367088,16319622153206018019,2318826171968398005,14916525736547275296,16301659702052958758,16336837453257671351,16752864720350600737,9232863139475456945,12862764470701787163,4764275699650924065,2602828953252139256,9345561981681476992,8901412116491960609,9402156180199027128,9375222255333782146,1982068186889924226,1032219679283701292,796738362967432019,8439168186209161695,6066875563188018988,9004396730989612624,6421665454568672502,5859560605522745806,6103698995406565406,16071973356234026640,13582132331986513,5621021331347752548,1011355006999399943,16793369198020595201,16149371567168560657,2203351140565786149,2585119116754944481,10439480138784694558,16149379261501804768,8590329526592004241,1247058261303301729,4069672294082834711,1041302878551448378,3688018876841224870,12462415521984420770,16366964450159458099,1217998392866575217,8300331901086953754,8254948295402025699,17307810225773752871,3468345733897292684,2554565267343226542,12155834560568570763,3111990171137409066,266018261397677622,7052402970811583270,8584532007982019106,8584483342100109602,3617013040855852595,6126993841208395298,1265822221529610144,11783394487779319718,16692444934219213235,16080845634597189216,837828065479009633,4182500012699574751,11651509977686162083,8619983177287203650,824171767049686554,8120191864811715194,2457631356960057591,16152487125826280448,13835685950428153168,17450093967585987375,3110618118527722444,2457643928286016050,18169247622422405751,4261120695548456898,4805840714883949067,14309657790164679350,14271379889048281121,12837056141487116472,7362024947707158002,800658572087888559,17738042184097803067,14278146613333861083,2434243297958109423,9658920162883056187,10017964960865848092,18166390719057501180,13266495080160544283,8882799529856565681,6945027496795944571,854668115169011045,12644813332080013665,6737872878278522475,7338648993614756619,9708905424270063643,13266299957647816326,147974611866684913,8242205394788366738,7233544183463715474,153134556619232514,51833306644097067,3114681154603958786,2842373701321761586,176813750167742834,3440874459480050127,8224337779014771275,1018067678922784994,6116296651732661031,13934636553967231313,16244793579246394907,10480686677274071408,11991398126563301137,135422740670726368,3317287251759007566,539871073155508842,125538999271819534,3553587708142149998,5828029419625701681,2167551801103037665,14664249966568283632,16242911614787786955,9420642556538396975,17382590664656634593,4268869383132144050,63341632235310305,35995447370826977,9358826810916274401,16247630744876760332,9087634997931050627,1275329435357154832,16149364985250832910,16221445652454846528,575900130272742913,72460054066758113,1382942721089339678,1374463768048767797,86502097657344787,1216837296965509987,1517173618451275726,17734594919759274241,1009338059521831649,3536244087512236804,238135539769073729,8637925060523560240,2008623988349112544,2021855511114019808,8319014700058009630,3547252321399567123,1663817494708696887,8153518571594571566,14640695382575116567,3545093163525051155,3618414947424353119,17373674680780134673,10480183167755040541,1388026906319990297,16155502786159591729,216751130350334516,135485056985465662,16145610278938674958,6277443665727447058,1226971524063630099,3463550797207793936,6779946922090429435,1569256099718895383,5256109652220255767,16213276503529666273,135642480067543298,1257031697049874911,1288607920058997790,1323515899983833982,18307746089557432655,12673411792813263881,3319185640474417072,6709820775112318480,12817564165359931535,2585589751495176386,15897176457512546877,4827911941636633057,217613156808253763,17073163642613413424,1215990455005631968,2166236587086704864,3593962525976185056,16145651576968831051,3593905694227947536,3459712310025524276,18149747291854517131,16357978607744901372,74620563022163972,1945574478128029185,122128382952556273,230492950736412215,80503719706231011,3665949123399589377,3449810122497946079,3459293508599291440,16239419372730331104,1945630030029669377,16164859463936209888,3593890166350934449,16148502760942777115,16153871380695220497,12397850415600435633,13308996738543459824,5407345537976376120,4468045823200215776,16168450496839352439,287179185]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w1,w32,w4,w6,w3,w0,w2],[w34,w61,w4,w3,w0,w2,w5],[w61,w4,w3,w0,w2,w5],[w1,w4,w3,w358,w0,w2,w5],[w1,w115,w4,w3,w0,w2,w5],[w34,w1,w4,w3,w0,w225,w2,w5],[w34,w1,w144,w4,w3,w0,w2,w5],[w34,w1,w4,w3,w0,w45,w5],[w1,w4,w3,w0,w45,w5],[w34,w1,w198,w4,w3,w0,w5],[w34,w1,w4,w3,w0,w13,w2,w5],[w20,w34,w1,w4,w3,w0,w2,w5],[w34,w1,w4,w6,w3,w0,w2],[w1,w4,w3,w81,w0,w2,w5],[w173,w1,w4,w3,w0,w2,w5],[w267,w1,w4,w3,w0,w2,w5],[w1,w4,w44,w3,w13,w2,w5],[w1,w4,w44,w6,w3,w0,w2],[w15,w1,w4,w44,w3,w0,w2],[w1,w76,w4,w3,w0,w2,w5],[w37,w1,w4,w3,w0,w2,w5],[w1,w4,w6,w3,w0,w13,w2,w5],[w1,w4,w6,w3,w0,w13,w2],[w15,w1,w4,w3,w0,w13,w2],[w83,w1,w4,w3,w0,w5],[w1,w4,w3,w0,w229,w2,w5],[w1,w4,w3,w0,w229,w2],[w1,w4,w88,w3,w0,w2,w5],[w1,w97,w4,w3,w0,w2,w5],[w1,w4,w3,w0,w384,w2,w5],[w23,w20,w1,w4,w3,w2,w5],[w23,w1,w4,w6,w3,w0,w2],[w15,w23,w1,w4,w3,w0,w2],[w1,w4,w21,w3,w0,w2,w5],[w1,w194,w4,w3,w0,w2,w5],[w1,w4,w3,w213,w0,w2,w5],[w1,w4,w3,w213,w0,w2],[w54,w20,w1,w4,w3,w0,w2,w5],[w20,w1,w4,w6,w3,w0,w2,w5],[w20,w1,w4,w6,w3,w0,w2],[w15,w20,w1,w4,w3,w0,w2],[w66,w20,w1,w4,w3,w0,w2,w5],[w1,w199,w4,w3,w0,w2,w5],[w178,w1,w4,w3,w0,w2,w5],[w1,w4,w6,w3,w0,w2,w127],[w15,w1,w4,w3,w0,w2,w127],[w1,w4,w3,w0,w2,w160,w5],[w1,w4,w3,w0,w2,w160],[w1,w4,w202,w3,w0,w2,w5],[w1,w117,w4,w3,w0,w2,w5],[w1,w4,w3,w124,w2,w5],[w1,w4,w3,w100,w2,w5],[w1,w4,w3,w0,w2,w406,w5],[w54,w1,w4,w6,w3,w0,w2],[w15,w54,w1,w4,w3,w0,w2],[w4,w6,w3,w17,w0,w2,w5],[w4,w3,w17,w0,w2,w5],[w1,w4,w3,w155,w0,w2,w5],[w47,w1,w4,w3,w0,w2,w5],[w1,w4,w6,w3,w0,w22,w2,w5],[w1,w4,w6,w3,w22,w2,w5],[w1,w4,w3,w22,w2,w5],[w18,w1,w4,w6,w3,w0,w2,w5],[w18,w1,w4,w6,w3,w2,w5],[w18,w1,w4,w3,w2,w5],[w84,w1,w4,w6,w3,w0,w2],[w1,w4,w6,w3,w156,w0,w2],[w131,w1,w4,w6,w3,w0,w2],[w66,w1,w4,w6,w3,w0,w2],[w4,w6,w3,w17,w0,w2],[w1,w43,w4,w6,w3,w0,w2],[w1,w4,w6,w3,w155,w0,w2],[w47,w1,w4,w6,w3,w0,w2],[w80,w1,w4,w6,w3,w0,w2],[w1,w4,w342,w6,w3,w0,w2],[w1,w4,w6,w3,w0,w22,w2],[w1,w4,w6,w3,w22,w2],[w245,w1,w4,w6,w3,w0,w2],[w18,w1,w4,w6,w3,w0,w2],[w18,w1,w4,w6,w3,w2],[w1,w4,w6,w3,w0,w2,w161],[w130,w1,w4,w6,w3,w0,w2],[w1,w4,w6,w3,w0,w2,w128],[w106,w1,w4,w6,w3,w0,w2],[w15,w1,w4,w3,w0,w2,w128],[w15,w106,w1,w4,w3,w0,w2],[w1,w4,w335,w3,w0,w2,w5],[w1,w316,w4,w3,w0,w2,w5],[w1,w200,w4,w3,w0,w2,w5],[w179,w1,w4,w3,w0,w2,w5],[w1,w4,w344,w3,w0,w2,w5],[w265,w1,w4,w3,w0,w2,w5],[w1,w4,w3,w0,w2,w410,w5],[w1,w4,w3,w0,w393,w2,w5],[w243,w1,w4,w3,w0,w2,w5],[w1,w4,w3,w0,w396,w2,w5],[w169,w1,w4,w3,w0,w2,w5],[w1,w4,w329,w3,w0,w2,w5],[w1,w320,w4,w3,w0,w2,w5],[w1,w4,w3,w355,w0,w2,w5],[w1,w4,w207,w3,w0,w2,w5],[w1,w4,w325,w3,w0,w2,w5],[w1,w323,w4,w3,w0,w2,w5],[w1,w4,w3,w349,w0,w2,w5],[w1,w4,w209,w3,w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 350) (nx := stop_x_7) (decHints stop_P 7177 [17311839037790634208,2306372004328032029,17501248701333631712,1216002746024517884,742814997603684576,2166301652574921246,1011542864071406592,16205954705544540639,2986413279405006609,16320484166024159262,16149377062780542481,11189672679527688997,2318314770749042964,16069882586895086235,17337451426950031729,6788316339898397,13380364994445799647,3482654867321851911,6043922921973474304,404763084039782448,75999403437852110,135389786692996878,16437578327595877518,224622205607091729,75999403504961342,2748005236355386206,9358266779238931990,135440056396500482,145365192137094270,20299119257454718,2531904800036159601,2158418299219476992,146226624297435351,13907212534943713358,16230413552529453061,2158506260660633089,16108815119584190695,508912813244023937,16149364985250832910,16270944900359462439,14645780764708462081,4895417471014620340,2157871773808274527,7502416446197142070,9808259515269258736,13887713370891673344,17806656980116310987,52653444789387744,2166478106742197762,135422457268797922,157065109292835102,4469265243268822254,17734618231850205303,8142622604092545053,27974875476083712,1585285889482169862,2163047655464113519,7219516838395371270,12709191206272460339,1140536640493862404,8071156277214252550,1155034624490573831,1288135072817627143,7800762423768792577,9358425107257491968,17374326340356607491,9079787414978856989,17303357752447209956,287669492583096533,4640409118478582241,2205000758556269411,3316444691935117588,16202649663786304489,72349003330618721,1049593928456438239,16246726988323459991,1972584795901337072,1155613732261338075,16357130278957081345,3460789681960051568,1360935017595798322,10584303768529219633,651067027984948755,1265539111662518529,3521887339217429001,10439476840532812000,16149381460525060320,2166761789128253073,1216132291153104864,2185618284737872096,6260036544260604385,9080767582822371807,136284488241111377,1289170805791654926,17717197046662881310,409266682528325846,1576448770848981262,4629946837478924318,9358213951933793248,16721442370764267278,1215990455039172113,76529437044120320,16389447252311073619,3675187035455558416,6293595037833309749,6782956859912299810,6001360936795609910,8318199571966920206,1973053482972836110,11212671929169080459,10511171155574297055,2186105209862430327,6293595081459596918,17416995487928672087,17314564034522360093,17726242918727827536,617520180633843997,2112356452515316150,122125300508135440,5826260279653044494,5405815236016871617,2158358601360544224,1963662898287736009,16081884058214171819,977808197711644784,16511718408668057168,367894464839622130,10511224035919047451,770116640097558367,8133361151884930640,1015782465927754009,13115612435700637461,7600175218105089,7210280776497437528,8900268567448324022,382818137171748165,2158039204942407784,3337169179409189801,1953173819248087056,4187768558213454933,1689660687568171349,8166462961903329655,1290023256198328606,1232330370327845403,2162257886423785951,16149362918936150503,3468018133130821696,864130386349908224,508345874054055687,16145651035805053040,8094378390745780243,8216061541855019038,12704742995375825010,4543692288353939460,5311542830688179977,16647099294061861731,16645416639306690834,7305366478751473172,536457489008521219,1157548734331886432,1658910016910532080,3677720164428116081,3833654217521835568,2167136379888087043,3459663777751040115,1009703531408647027,7646531633742415623,2170753712661139824,16213011713729917408,1153768188721389057,135389946725785630,16093296681538543728,6797022677258207889,5072194494965616720,4602711898475860448,16161763133164150848,16433881403363090464,16641891467817942529,12322409339487682784,4674807949650956768,7646532588720222432,136252443269812960,16221545707412251678,11664074622036033025,13130704170042390119,6602804388368872297,1053175869604503029,16095014175048327004,6982016612848677041,10046914379718943205,10884796099529697462,8508058217768927379,6438183857670545547,16089987032807241052,17503616748711794097,2159679112106048285,216422727751295883,248563367693837171,6789561495819707171,12817003893994707289,13586530398497113,2801309615606600169,2315096628222099504,76008765852274656,2092218903123853582,162888249878241424,414634762196746325,4256228379451326549,1157513408840467632,653462854586867088,8583298697343811701,16092580079129892608,207536465639003057,105575588909079301,4865276407524869,1947003418462995781,381404151162146309,1139492833535991301,842700208776168453,689058932967825413,76593345875280129,16501488160644903131,6565668699203004656,3034859564803891429,7245255928768757989,472681912247281910,9541151463346015824,66179561937769500,6994290910359912677,2053917536259428816,1157613122148634640,5896820557612126664,12394422962235679199,74309509821091869,2157476288401182289,1009058770916009323,6127066362370187605,1244638694860593984,822021285048676363,9295712961384416785,6637757679221281117,4397206501489500172,2179743359693190112,2166478202548723186,20007202673329600,16172550595001392647,3536138329015595025,1022338234575622961,3465291275295067703,16225960603969131314,1257614052521357617,11608609414358049050,1417708824884548129,11130218313775206430,1276394466650939766,12163038974983169696,7643141907220732433,1519139854340725354,11608610513869683502,2166296731159987121,16231783965847982336,9692029320483114194,1225278419983543830,72354195369427216,16189083939416113168,72356734232956945,1169640990909202689,8876054103802164225,873120952712954128,72075255415173857,16288958770042469904,3477025332083826177,135422603232821984,647957604773069326,13888025967211708897,3314932097818373643,5527266119854998194,2797304159777372945,360325396822319583,1995177099555569925,7367907685242244017,12972162060867298122,460458169753225292,6919246525380339360,8824409845581356554,33419767831571094,72345692089786806,12727482621070606395,16357971727509160077,3698367902415786770,3594210675002499840,16357130050605297671,12685248182272335378,11546136461334085888,4616471239238686783,4643513474213782731,12713964006573535236,13969885673051062433,536235601983041540,306425967521366135,12506214982407516649,15782789102056185488,7790646882208870410,1049463056905658112,1289188386770325648,1288730994799412270,12614775933679755294,1159360865068129816,12745258277464445408,342800975645511171,136251509936430110,16157576275795502206,135454406718238896,1224418216920549374,1009582430241426948,414857949060776415,136251514231414046,3245720959752201246,13913835993737268027,16150436167322443293,5621057544096144928,2164192787075828916,16145651693965132255,1289156303603621904,1009335182701944862,6849413187856347355,3228845303438975022,954519884621953809,75067915303403584,11189672718163274753,2283444052202991892,131713800114735537,12840330161017307615,193958816847635234,2167043057950711842,3602969990713704962,2327235245152165984,2337964219905746702,266020242107580912,5995100749121519650,4111284043988873267,217072401676181011,3536138260270955855,16357919246500498992,16068896307951115794,144397812793019281,1225016525285535984,424465497612551168,153225879401660484,74620610434505598,12745220003286728193,13914730925643258625,12689818845681036824,17312083387603820036,2180833012227279901,144728732812050913,2368926466152727070,76009015992442912,13969902201039880462,1360327939314425373,3346249299635863568,2819305795404171025,74035616027185447,8149105831439310593,2442200142296770311,12745220016177158942,2157296653097782029,19142377216083100,1967512424175116322,2125137178476200415,15783105745968438800,2157257352418496992,986534738147700940,13969889027334209755,1009335447947510794,1009402260459750404,1009191154225119713,16789437084092706305,16791971998367652129,13912749822385531136,4256218507181573125,2089707542045262368,2368964735918936320,1012663267776012512,9079786885862187227,2170981671239553508,16149382564115513825,2585099248299163722,16149364976159564768,16207362135229325429,1009616716747900089,3315227677685976580,1010125798161501705,16221481935738834433,16149364976392486401,292173094087360663,517353266381456398,13898296526696996814,13555254611155226625,16150999266530051552,1792563759896665632,2436974072556164576,164380763631721970,12978796067157455327,18248308274185510386,2158299402262201555,17367799770271051853,289357981662870813,4684040145044541919,14776674117634085343,2157295556151549503,288263499052761277,8463921828712927,15122994219336023554,76013438754364940,2162184128362053902,16293478368402084322,2499746301072237057,144872839704166948,10600893118366736418,16306443680685629664,2675139282500329984,73753063058440365,2166831483038928417,1018570951439254450,5957508179488280068,2432193023084638240,17450076494997102098,4806471375774690589,1009371602991780907,16225952901145690338,72655874577866785,76193815275364097,17086080971061662641,9358266729017131488,2026074276438416899,16149378235224875487,2166764125590555665,2440964124006425312,2171263902631977246,486459326570971360,16149944410699850910,16086296985398730789,16145651100517666497,3108013561640837136,4612001869548437540,4692657648160162820,12759843412711748020,2157265450696712711,7052543706873406131,4476009247803552299,48132337434865938,12348340190910209963,1945580123462871836,5886221969609392299,7902425368626572032,1015782446868836833,4806091886657663403,4899936135542600706,2310893152320662336,14059657658777464834,17310448455719529138,2157821591834673043,1865016949950320734,17784997570383121072,2164749149689458205,2369012434197159412,12322125786061480160,16149381657828131103,16288959367588421191,1792450289897315857,2469129840899146782,66061002723958264,801097335181772160,2253437945352848012,9530214581910388738,7491738126171313180,9379944552122601218,18063940106040971804,770122003958681117,2053657449763700993,5710295076304326672,17446080868912316959,2157243969264635421,4806171969068211433,4899953728265516034,17401627631247364416,15118648893850452725,1163102024519188737,76578860964901325,924048550936792276,4261445454542209041,1157710646027149601,72073058304521937,4504699408494096,16189083939365781521,1010710799785779012,2161958577886072322,17428679998137556907,10168547691372613633,16150999266530051552,16275847691427192352,4259869516323978761,3319348302104224030,796595847399550484,1419444372495866651,1156880356621553854,16270746905353497358,3319172777041256768,4255358218809511952,9086201001427417992,1224437800133255483,4256184089215754667,3319682554452999035,3319682554457173524,7931949309582569951,1275610625792282128,16247592166976524334,16213307264181788992,1421030478162170114,13915707102211455006,3108378887537688093,1245318637918626354,3323694261353979947,9660438046310929,513939371072844002,72344588282695200,9574208355807234,3536138260279341073,217075159897342768,518443043714724067,16357976764934468144,1175528426602246419,2452792329623314448,1360952616224297216,3464171019425755441,104460284236543758,2177265102376481571,2513414797516681697,2411415328596811537,2167265746235043346,2168328526327276896,1902383890550096183,1232608708902416742,8149933617419546982,8160273971073442161,16149418849930277143,5621021330844430400,2166767149266563551,1215990455005640672,2168226897247369184,1014169824681727456,1174894235406908949,11957583684813131280,1290173617994078822,16653750542438110590,2172951843081035281,8145602164925792737,4469574170720469473,4900446625490403585,1450777122102135104,661501525673247409,10417072374743634446,9024860730708480,653465225903611931,3522378348687925282,3698350321819521248,3594210675002499840,229716772556779527,16357971061791331043,10417072447759127442,653461866586050576,16437578181567905826,2729214428305493505,16149362918952929577,135389808738426966,5417275158501917038,8006820558217955040,1216131192544309472,163290691095498976,1813021969500726302,16207362096576782366,12840574312373034514,509239292581782306,1233466374964305954,3602917437982515202,2307850584879850098,144397792747324174,76563532024844224,3675800610939275747,1024303039625114592,16155294773146424119,3459627760223454000,17294386622980623875,2310628229965246529,16221526066111316548,2819256687247121921,16163436518837329431,16181679824225493072,163299330022704306,16149364998672679950,2819292812527214068,1216060824404106775,9081260179195957472,512849474218869215,2531781872146317582,2351183038357980162,9536262455307778,2814222010738139170,3522378348687993102,864726381821452512,11398629349143482784,1022373272427365168,3967161112095547440,3684789414545013006,3459642005217554656,144397778942758403,9581836095848640,217665928637194529,2306693541618851392,16166761693410367014,16172672624970752080,163297130999448754,301197897071002638,11465584723828662336,15149304169461837872,1216131193148284435,4467955679652483296,8476964839018975,1368283]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 255 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w1,w25,w4,w3,w0,w2,w5],[w1,w4,w3,w7,w0,w2,w5],[w27,w1,w4,w3,w0,w2,w5],[w14,w1,w4,w3,w0,w2,w5],[w1,w10,w4,w3,w0,w2,w5],[w1,w4,w3,w0,w33,w2,w5],[w55,w1,w4,w3,w0,w2,w5],[w9,w1,w4,w3,w0,w2,w5],[w1,w4,w3,w0,w2,w53,w5],[w42,w1,w4,w3,w0,w2,w5],[w1,w32,w4,w3,w0,w2,w5],[w34,w1,w4,w3,w0,w2,w5],[w1,w4,w44,w3,w0,w2,w5],[w1,w4,w3,w0,w13,w2,w5],[w23,w1,w4,w3,w0,w2,w5],[w20,w1,w4,w3,w0,w2,w5],[w1,w4,w3,w0,w2,w127,w5],[w54,w1,w4,w3,w0,w2,w5],[w1,w4,w6,w3,w0,w2,w5],[w1,w4,w6,w3,w0,w2],[w15,w1,w4,w3,w0,w2],[w84,w1,w4,w3,w0,w2,w5],[w1,w4,w3,w0,w2,w128,w5],[w106,w1,w4,w3,w0,w2,w5],[w1,w4,w3,w156,w0,w2,w5],[w131,w1,w4,w3,w0,w2,w5],[w66,w1,w4,w3,w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 255) (nx := stop_x_8) (decHints stop_P 2460 [17513707436435177695,140458156599993089,140458156600001011,5610652939098194419,14094031918274060179,12682404404896447401,1108436500861700916,16209354407291260733,9363108900962018211,4539961576461963424,15825664198940293799,15055165074842250928,18009526913348845232,18379067989769461585,15203078746020974481,3405559283259211311,5497809859932607231,1583314000994956847,17604381137491535349,17678023564348305270,10762344124403568403,17973790632170512364,6195035110965754790,5455817124300060559,17038791121590089035,17027244475816396879,12948398349293926495,10658772325076438846,12232789647699589263,11021067997504320443,10355458204752890699,2250426777588805178,4260188777837705787,13040823172256977423,6860178102575940851,6597710722658333612,17710672004476001647,17475086579652259760,16046510463578214320,10520144757849392340,413961248808227051,1995300354205257563,18082034987412353180,15014522890845429325,10734646306725168340,18415208974534376015,990141835816734547,2877817823196874736,17410639627948650655,1225220832491409856,3330762338355899184,10320624413880299919,13806125202208296753,13372047781517039920,16111967113544767803,10565337588861713648,8208130431835639443,7202416072224352170,16553365799153327762,6623403464931900816,17797187594902007421,17430952103294609913,13356369859950877543,9159883758048590325,6559198871503472631,13356433727628736782,12880138690781364453,6582937805366358245,3869686153898308071,6572615920915157995,3988882160537026395,6572077548247472987,16086348654125227867,1961100165059919408,17430535814632370979,2187380679994727305,2990138482958170791,1052664639879863899,17359489736750554091,5408426291516139867,13662055111002550505,16208995845716930793,10997560033607414575,18433174448563530231,14553237020575132089,3359297984684608927,14676245472471847567,8986788684511255243,13528455645920737194,18033250871710305052,13521948662840140099,15345858614936435322,17418704801485650599,8838067561794630043,8919121465343453627,5452661894307101130,4302005539232785585,1995951093199631339,6571507614809141679,4304238868174584763,16393698517647143355,8339439228206267570,17533356877461369756,14608453647067460037,12233811747203654521,14344649885556505530,8915570063574809257,5710199173478562460,5710088446174768702,5693477140466448958,17525458886831328062,6572368686358393010,8843727965261865439,6859632069413959664,5450379915786973965,86095125545267982,337776221258124479,11530539615173387375,17596091303794225313,13744617606332923712,526655895168286948,17703750753895124927,18138865283422065437,11275942401340912413,17303972439881676784,4679542258528423744,8008331848747103408,266014442846024204,130323803323809663,1544458351219245313,17582352032628496113,11437235336040215608,8149015655529811721,17943499735890247088,16792672959974675485,10788813656289644913,1050659129752402750,8075005356600869343,8144171708031450352,1034584432497807600,8435011599413760249,10412134811381862174,3340373628464749403,12804070049949630943,3356788905242856689,16076537644592263655,13094597967046466113,14343502554323442581,17430543824403424697,13020440598721578013,4674470722749707700,16437559084509619641,4493201130399927899,1034503064447411639,4674535481206133215,12690714233261802505,13094512162585447869,13094656665503000469,7849897779283484565,10788755080955277056,16937650968198606939,6133323152226119913,2204246604522281881,5899545216165694283,1053800118329995223,17678914555205378007,14697280768580905239,10471395999720873245,15387946497267064663,15678313633026481649,14676195305823080081,12284895629738842827,2070458162928860087,8556689353179515851,12374409279231207338,14364073896170115551,14920879600136075897,6591481737643157274,12801384890572979313,13524674316769148155,13478354212496319668,13475722123308755899,6610009922883427834,2159963909668561375,13476090302401591910,13596557201613659632,11275530946423016204,17832576901303811248,48889216430098299,8775188726907264887,8774992714912550128,3107618398086921143,2160146583500271652,306363585113535670,5434726276670441156,3198082539193810974,8283332537784033759,1237538989605428994,12694785462554521659,13790549713423500468,16075350335979724277,12734797674883027569,595001837024642843,16478753822060120015,8205286671529316096,1491126942571816117,16631739815924920395,13194977850254892540,10305352428517355999,11094757697751295996,16481148784592080287,17806668266732985840,14015728810028204511,4393477498574740984,14960105603575117263,14303959461058365644,4553409585939604664,3529202737587630330,18032185284374886975,5697891627888688944,10949551845697119989,5547804102181636991,18287800732150809055,8655353119164719020,463831089237492191,9358246031809951343,5425441729008848649,12785892745778289552,17468419556429118219,7418667684433241190,4562151596626473236,1362886473901797457,73470467742827441,10012826540817026817,5425430499479301905,6598279002262850464,14640740505032227163,13094526133378792625,3340465987440994197,10787732004220469727,16081892303160324583,8655339133551451777,6599384437737748881,16555093551543644393,10884803438298117296,10884803438320719630,13599306172722666286,12762763640038011308,2193790793363889340,13483339580383733691,10486664653634133783,2606224856745678654,11437231062676735040,9579161581517870910,1809876442825156866,1049421498790540265,1674938366158868959,4508185691831529584,16810598854925806011,16664741324473715569,16072912289993227952,16072914489016481169,4621866537946347409,21193094805813508,13019940029773916719,12686023332459936004,16666583584969685252,1061648505182599939,10511308830009064123,16072133935600024329,5425616797233122193,12739499218176811239,5407899200761149308,9184986610055032846,2159317735858219644,8091562173147424709,11666376334329477020,4945739]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 27 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w1,w4,w3,w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 27) (nx := stop_x_9) (decHints stop_P 43 [17874753926323962878,15058284666911923968,17807034240915325727,1511452657396494209,17632921987900360975,17997281187802722242,17997714263137536929,242]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 217518326704002900
def wit : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 6]⟩, ⟨.not, [4]⟩, ⟨.and, [11, 1]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [13, 10]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 14]⟩, ⟨.and, [17, 7]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 2) (p1 := 3) (p2 := 39) (p3 := 55) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127629__k13

theorem PEqualNP.Outside.V_meta_127629__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217518326704002900 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217518326704002900 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127629__k13.upper, PEqualNP.Outside.V_meta_127629__k13.lower⟩
