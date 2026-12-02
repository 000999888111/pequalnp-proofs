import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127684__k13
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
def w2 : Nat := 18374966859414961920
def w3 : Nat := 18446462603027742720
def w4 : Nat := 17361641481138401520
def w5 : Nat := 18446744069414584320
def w6 : Nat := 14757170082422194176
def w7 : Nat := 13889313184910721216
def w8 : Nat := 18374686483949813760
def w9 : Nat := 1085086035472220160
def w10 : Nat := 14699973487531969536
def w11 : Nat := 12249977906276641280
def w12 : Nat := 3689292520605548544
def w13 : Nat := 3435973836
def w14 : Nat := 9838263505978427528
def w15 : Nat := 17361376567555522560
def w16 : Nat := 280375465148160
def w17 : Nat := 17294086455919964160
def w18 : Nat := 18446744072850558156
def w19 : Nat := 4957412933946328268
def w20 : Nat := 2459565876494606882
def w21 : Nat := 12659524727630441130
def w22 : Nat := 18229723555195321596
def w23 : Nat := 71776119077928960
def w24 : Nat := 3674993371882992384
def w25 : Nat := 14757395255531667456
def w26 : Nat := 18374966855992357632
def w27 : Nat := 18422724877122972330
def w28 : Nat := 18374950366740541440
def w29 : Nat := 18446727516610621680
def w30 : Nat := 18062524867779689130
def w31 : Nat := 18446687779573189836
def w32 : Nat := 2863311530
def w33 : Nat := 4278255360
def w34 : Nat := 18446650250148948650
def w35 : Nat := 57421774858276044
def w36 : Nat := 868082074056920076
def w37 : Nat := 18229445395933298688
def w38 : Nat := 48038393173158570
def w39 : Nat := 18432332555757604044
def w40 : Nat := 18446744072266754560
def w41 : Nat := 14699973488387620608
def w42 : Nat := 15046755950319947984
def w43 : Nat := 12249977907430878924
def w44 : Nat := 17207390840222969548
def w45 : Nat := 18446462602168762368
def w46 : Nat := 47851476196393130
def w47 : Nat := 6148820867675914240
def w48 : Nat := 6196766167144350924
def w49 : Nat := 17216961135462248174
def w50 : Nat := 264913582878960
def w51 : Nat := 18374966858559310848
def w52 : Nat := 18229670572478745804
def w53 : Nat := 3689348813882916864
def w54 : Nat := 5787213827046133840
def w55 : Nat := 14700029562624999168
def w56 : Nat := 14771525306237779968
def w57 : Nat := 18085043209519168250
def w58 : Nat := 18446742978492890880
def w59 : Nat := 1080880403494997760
def w60 : Nat := 3674937296789962752
def w61 : Nat := 11574427654092267680
def w62 : Nat := 14757451334060670924
def w63 : Nat := 17361641480329937088
def w64 : Nat := 18446744072837188608
def w65 : Nat := 3422604288
def w66 : Nat := 225176545447116
def w67 : Nat := 14699749187159851008
def w68 : Nat := 14757170082994891434
def w69 : Nat := 18446744071705233544
def w70 : Nat := 57421771435671756
def w71 : Nat := 922126094231669964
def w72 : Nat := 1152640029898506240
def w73 : Nat := 14757170083281174528
def w74 : Nat := 14757395256676992068
def w75 : Nat := 18374966855136706560
def w76 : Nat := 18446744070270235392
def w77 : Nat := 67555025218437360
def w78 : Nat := 2459715994191571626
def w79 : Nat := 6124988953138320640
def w80 : Nat := 9799982325021313024
def w81 : Nat := 18389041707765399552
def w82 : Nat := 18446462600164474880
def w83 : Nat := 18446744072648442048
def w84 : Nat := 3472328296227680304
def w85 : Nat := 3472540227093983472
def w86 : Nat := 4919131752989213764
def w87 : Nat := 12297828652328593920
def w88 : Nat := 13902824189954408688
def w89 : Nat := 15986934255957377024
def w90 : Nat := 17361377598347673840
def w91 : Nat := 18398611856975790080
def w92 : Nat := 18422818335611355050
def w93 : Nat := 18446462598732840960
def w94 : Nat := 18446744069987246626
def w95 : Nat := 1085097073538173450
def w96 : Nat := 8608349214746279936
def w97 : Nat := 11574438692158220970
def w98 : Nat := 12297829381900372104
def w99 : Nat := 14757170078986272768
def w100 : Nat := 18229710309516177648
def w101 : Nat := 18374910784321932288
def w102 : Nat := 187647121205930
def w103 : Nat := 47862471312673450
def w104 : Nat := 71777149870080240
def w105 : Nat := 1085350949055099120
def w106 : Nat := 2497847057451721386
def w107 : Nat := 6196766165990113280
def w108 : Nat := 13489331139474663936
def w109 : Nat := 14699973488102403584
def w110 : Nat := 14757170958595522764
def w111 : Nat := 14757320200119158920
def w112 : Nat := 17294102948594384640
def w113 : Nat := 18158777584576425984
def w114 : Nat := 18216212550151634124
def w115 : Nat := 18374966856562791680
def w116 : Nat := 18446726485818470400
def w117 : Nat := 67818908009165040
def w118 : Nat := 3472275313511104512
def w119 : Nat := 3689345503322124336
def w120 : Nat := 4557430887737720832
def w121 : Nat := 4919131755279862988
def w122 : Nat := 9838263506551089834
def w123 : Nat := 10127619782104352904
def w124 : Nat := 12297641735351828480
def w125 : Nat := 12297829379609722880
def w126 : Nat := 15924971278159633664
def w127 : Nat := 17339123139398922400
def w128 : Nat := 17361640450346250240
def w129 : Nat := 17361657973812822000
def w130 : Nat := 18374966857133225728
def w131 : Nat := 18384294162584445474
def w132 : Nat := 18442505391958978800
def w133 : Nat := 18446744070568821964
def w134 : Nat := 2290649224
def w135 : Nat := 2852170240
def w136 : Nat := 3435921408
def w137 : Nat := 4006407884
def w138 : Nat := 72056494543077120
def w139 : Nat := 723401728380766730
def w140 : Nat := 3684544975424594466
def w141 : Nat := 3689348817318890700
def w142 : Nat := 3689573993864285388
def w143 : Nat := 3746770585305219072
def w144 : Nat := 6196671613727866880
def w145 : Nat := 8574984534393648896
def w146 : Nat := 9847833801217706154
def w147 : Nat := 10127624197330734220
def w148 : Nat := 11574515958619894000
def w149 : Nat := 14757395259540303598
def w150 : Nat := 14767002937602273006
def w151 : Nat := 14974412466062085324
def w152 : Nat := 17207128280282169344
def w153 : Nat := 18378908608601456640
def w154 : Nat := 18408462381651328768
def w155 : Nat := 18446463333172183210
def w156 : Nat := 855651072
def w157 : Nat := 1154237644
def w158 : Nat := 4294901760
def w159 : Nat := 768438411859724970
def w160 : Nat := 1085102528146640640
def w161 : Nat := 3675217672255110912
def w162 : Nat := 3689573990428311552
def w163 : Nat := 3746713415867891712
def w164 : Nat := 4539697694678990592
def w165 : Nat := 12297829380182385186
def w166 : Nat := 14699749187730319872
def w167 : Nat := 14738254668489084040
def w168 : Nat := 14757170080131579904
def w169 : Nat := 14757382013288497344
def w170 : Nat := 17361553176610775200
def w171 : Nat := 17524614461899665408
def w172 : Nat := 17723336826295808240
def w173 : Nat := 17940089119807373312
def w174 : Nat := 17940362863843014904
def w175 : Nat := 18014673391583296000
def w176 : Nat := 18374966858357981184
def w177 : Nat := 18374967589559402410
def w178 : Nat := 18379172491392184320
def w179 : Nat := 18442240478376099840
def w180 : Nat := 18446462601966649344
def w181 : Nat := 18446462602155393024
def w182 : Nat := 18446744072850505728
def w183 : Nat := 67253750442421998
def w184 : Nat := 506373483220369408
def w185 : Nat := 922112900092133580
def w186 : Nat := 2459715996482185898
def w187 : Nat := 2497996591033133738
def w188 : Nat := 3674993375305596672
def w189 : Nat := 9799982325591747072
def w190 : Nat := 9799982326175550668
def w191 : Nat := 9838113388281462784
def w192 : Nat := 12250071364765024000
def w193 : Nat := 12731870419501494448
def w194 : Nat := 13889313185719185648
def w195 : Nat := 14699973484109365248
def w196 : Nat := 14757183328101338124
def w197 : Nat := 14757394382794312704
def w198 : Nat := 14757395255545037004
def w199 : Nat := 14757395257813403648
def w200 : Nat := 15914683491453522000
def w201 : Nat := 17307597460963651632
def w202 : Nat := 17361588498421825728
def w203 : Nat := 17365598692207165440
def w204 : Nat := 17506321826814554866
def w205 : Nat := 18216198479838769152
def w206 : Nat := 18374702976624234240
def w207 : Nat := 18374723867345166848
def w208 : Nat := 18379188984066604800
def w209 : Nat := 18384537150946419234
def w210 : Nat := 18389322083230547712
def w211 : Nat := 18424132252006853290
def w212 : Nat := 18432388630850633676
def w213 : Nat := 18442521884633399280
def w214 : Nat := 18446649520004508160
def w215 : Nat := 56075093029632
def w216 : Nat := 225178836061388
def w217 : Nat := 225179981368524
def w218 : Nat := 262563947146956
def w219 : Nat := 275951648832250
def w220 : Nat := 281105609588650
def w221 : Nat := 9607678634631714
def w222 : Nat := 14355223815585792
def w223 : Nat := 19140591619425348
def w224 : Nat := 38281183238850696
def w225 : Nat := 47851479048563370
def w226 : Nat := 47888859591746218
def w227 : Nat := 57702146900819916
def w228 : Nat := 71776849222369450
def w229 : Nat := 216228857257145088
def w230 : Nat := 1081144286285725440
def w231 : Nat := 2459565878785256106
def w232 : Nat := 3472275519669534768
def w233 : Nat := 3526372316402430192
def w234 : Nat := 3689348595698578176
def w235 : Nat := 3689348814453350912
def w236 : Nat := 3689557434188427504
def w237 : Nat := 4957412932792090624
def w238 : Nat := 6124988955990490880
def w239 : Nat := 9259542123981220522
def w240 : Nat := 9847871184613059242
def w241 : Nat := 11719107999768421026
def w242 : Nat := 12259548055487031808
def w243 : Nat := 12259548199234183714
def w244 : Nat := 12297829379620864170
def w245 : Nat := 12297922840961417130
def w246 : Nat := 12316969974092459758
def w247 : Nat := 12610271374108307200
def w248 : Nat := 12659337080509235200
def w249 : Nat := 13474975694622569216
def w250 : Nat := 13489331136622493696
def w251 : Nat := 13522808481403021994
def w252 : Nat := 13835269164735971328
def w253 : Nat := 13835269165792952064
def w254 : Nat := 14178673876263027908
def w255 : Nat := 14699749188015554304
def w256 : Nat := 14754017507706719424
def w257 : Nat := 14757170082994847744
def w258 : Nat := 14757434996005073136
def w259 : Nat := 14766965554206919918
def w260 : Nat := 14771750482783227084
def w261 : Nat := 14771750698387243008
def w262 : Nat := 14902075604643794638
def w263 : Nat := 15914838024376868060
def w264 : Nat := 15987178193492639744
def w265 : Nat := 15996748492165663948
def w266 : Nat := 16204198715729174752
def w267 : Nat := 16927600444109941482
def w268 : Nat := 17207390839068731904
def w269 : Nat := 17294087486712115440
def w270 : Nat := 17339046216534633130
def w271 : Nat := 17361656943020670720
def w272 : Nat := 17651002172490708212
def w273 : Nat := 18084954904991541930
def w274 : Nat := 18158738002157816832
def w275 : Nat := 18226345803934399728
def w276 : Nat := 18229446478265057532
def w277 : Nat := 18229670778637176060
def w278 : Nat := 18374873400926579200
def w279 : Nat := 18374966855707140608
def w280 : Nat := 18374966857418442752
def w281 : Nat := 18398892232440938240
def w282 : Nat := 18422537230001766400
def w283 : Nat := 18422812838053214890
def w284 : Nat := 18427509951728167594
def w285 : Nat := 18432107379212156928
def w286 : Nat := 18437117630362799308
def w287 : Nat := 18441940234392235758
def w288 : Nat := 18446462600737128448
def w289 : Nat := 18446463479201071308
def w290 : Nat := 18446463633819894000
def w291 : Nat := 18446500132451983906
def w292 : Nat := 18446550907555369040
def w293 : Nat := 18446744069985018368
def w294 : Nat := 18446744071696320512
def w295 : Nat := 572662306
def w296 : Nat := 572697258
def w297 : Nat := 1056980736
def w298 : Nat := 1996519168
def w299 : Nat := 3707821312
def w300 : Nat := 16492674420480
def w301 : Nat := 75644118254796
def w302 : Nat := 88304527626320
def w303 : Nat := 93458488382720
def w304 : Nat := 187647693859498
def w305 : Nat := 263882790727680
def w306 : Nat := 281251638476748
def w307 : Nat := 281406257299440
def w308 : Nat := 281470681795788
def w309 : Nat := 47851478478129322
def w310 : Nat := 48131851661541290
def w311 : Nat := 49258851080274090
def w312 : Nat := 57420895264571562
def w313 : Nat := 61924838488146000
def w314 : Nat := 70644695842880250
def w315 : Nat := 70931694147600384
def w316 : Nat := 71776995251257548
def w317 : Nat := 144865785184168618
def w318 : Nat := 192153581282568874
def w319 : Nat := 216453157629263616
def w320 : Nat := 230528005979701248
def w321 : Nat := 360293467831665920
def w322 : Nat := 361695345157406720
def w323 : Nat := 432064089351454720
def w324 : Nat := 723666641963645690
def w325 : Nat := 768427416743444650
def w326 : Nat := 922112023918804992
def w327 : Nat := 1080863910820577280
def w328 : Nat := 1083689698654292490
def w329 : Nat := 1083695196212432650
def w330 : Nat := 1085102592520621068
def w331 : Nat := 1107604033614315520
def w332 : Nat := 1139129231013249024
def w333 : Nat := 1139130107186577612
def w334 : Nat := 1148435428713435120
def w335 : Nat := 1152641060690657520
def w336 : Nat := 1152651755159227050
def w337 : Nat := 1229764173535182848
def w338 : Nat := 1239334322745573376
def w339 : Nat := 2449995581255328256
def w340 : Nat := 2450145114836740608
def w341 : Nat := 2450145844981181098
def w342 : Nat := 2459528347070365696
def w343 : Nat := 2531904945526088226
def w344 : Nat := 3038287259199220266
def w345 : Nat := 3472540229519327424
def w346 : Nat := 3472540230327791856
def w347 : Nat := 3526319539844284656
def w348 : Nat := 3617008641903833650
def w349 : Nat := 3674993374164728576
def w350 : Nat := 3674993374175869866
def w351 : Nat := 3679722371395158016
def w352 : Nat := 3688448095675219968
def w353 : Nat := 3689292666634436642
def w354 : Nat := 3689329904000901632
def w355 : Nat := 3689330050029789730
def w356 : Nat := 3692670220326862848
def w357 : Nat := 3708432819026329600
def w358 : Nat := 3727573847591551146
def w359 : Nat := 3746767223218188528
def w360 : Nat := 3746770588727823360
def w361 : Nat := 4557361348983324672
def w362 : Nat := 4899991162795873536
def w363 : Nat := 4899991164792392704
def w364 : Nat := 4919131755270949956
def w365 : Nat := 4957337290982293504
def w366 : Nat := 5497853135693827148
def w367 : Nat := 5764695485306654720
def w368 : Nat := 5787125522518507520
def w369 : Nat := 6076574518398440532
def w370 : Nat := 6124895494649937920
def w371 : Nat := 6148895926524396612
def w372 : Nat := 6148909172203540560
def w373 : Nat := 6148914689804861440
def w374 : Nat := 6196747256691901644
def w375 : Nat := 6872299862518354000
def w376 : Nat := 8102099357864587376
def w377 : Nat := 8318992938620354560
def w378 : Nat := 8608480565726806016
def w379 : Nat := 8646761747829245132
def w380 : Nat := 9259542123273814144
def w381 : Nat := 9800113166905048832
def w382 : Nat := 9838113388854160042
def w383 : Nat := 9838263506548861576
def w384 : Nat := 9838301035402668714
def w385 : Nat := 9838338564826909900
def w386 : Nat := 9857404096456984780
def w387 : Nat := 9982943851654580874
def w388 : Nat := 10344636989198796936
def w389 : Nat := 11592442328557609184
def w390 : Nat := 12152963597288865792
def w391 : Nat := 12153149036796881064
def w392 : Nat := 12249977903994905088
def w393 : Nat := 12249977905706207232
def w394 : Nat := 12249977907417509376
def w395 : Nat := 12278688790853609062
def w396 : Nat := 12297265702375041536
def w397 : Nat := 12297642465496268970
def w398 : Nat := 12297829380182420138
def w399 : Nat := 12297917343403276970
def w400 : Nat := 12297917687000660730
def w401 : Nat := 12587190073825341102
def w402 : Nat := 12610265876550167040
def w403 : Nat := 12610359335038549760
def w404 : Nat := 12658117352746560170
def w405 : Nat := 12658122850304700330
def w406 : Nat := 13455272147882261178
def w407 : Nat := 13489125312045449216
def w408 : Nat := 13489312229022214656
def w409 : Nat := 13489331137776731340
def w410 : Nat := 13489331138904229888
def w411 : Nat := 13522827170807821056
def w412 : Nat := 13527593556008217258
def w413 : Nat := 13816949832134142634
def w414 : Nat := 13889313185967701952
def w415 : Nat := 14468034567615334600
def w416 : Nat := 14699973484965016320
def w417 : Nat := 14699973485250233344
def w418 : Nat := 14699973488113544874
def w419 : Nat := 14700027294882266352
def w420 : Nat := 14714384786440584960
def w421 : Nat := 14719114075728790596
def w422 : Nat := 14738179901698377864
def w423 : Nat := 14738217431122619050
def w424 : Nat := 14754073788958179312
def w425 : Nat := 14757170082992663040
def w426 : Nat := 14757170083277832192
def w427 : Nat := 14757245141270676548
def w428 : Nat := 14757395256685905100
def w429 : Nat := 14757395259823292364
def w430 : Nat := 14757432788391882478
def w431 : Nat := 14757448241684217084
def w432 : Nat := 14757450457887342336
def w433 : Nat := 14771525306808249002
def w434 : Nat := 14920144093975609344
def w435 : Nat := 14920368394347727872
def w436 : Nat := 15852758652965376000
def w437 : Nat := 15924821744578221312
def w438 : Nat := 15925008661554986752
def w439 : Nat := 15986934253666762752
def w440 : Nat := 15987159432502824140
def w441 : Nat := 15996504405167767552
def w442 : Nat := 15996729581713214668
def w443 : Nat := 17072280789786094828
def w444 : Nat := 17149969068216863744
def w445 : Nat := 17149969068787297792
def w446 : Nat := 17159315063654457890
def w447 : Nat := 17197820544402115584
def w448 : Nat := 17207315197258934784
def w449 : Nat := 17216698428919906304
def w450 : Nat := 17216698429492559872
def w451 : Nat := 17216735955480879650
def w452 : Nat := 17216923606038006988
def w453 : Nat := 17216960113260031488
def w454 : Nat := 17216960989433360076
def w455 : Nat := 17216961134889585868
def w456 : Nat := 17293822573129236480
def w457 : Nat := 17339035178468679840
def w458 : Nat := 17339134177464875690
def w459 : Nat := 17339139675023015850
def w460 : Nat := 17361429550272098352
def w461 : Nat := 17361641480333082864
def w462 : Nat := 17361652519204354810
def w463 : Nat := 17361654726817545468
def w464 : Nat := 17365019232399323388
def w465 : Nat := 17365863605790044400
def w466 : Nat := 17524350579108937728
def w467 : Nat := 17578393774649966592
def w468 : Nat := 17678299799219466240
def w469 : Nat := 18062436906849446570
def w470 : Nat := 18084767257870336000
def w471 : Nat := 18158513701785698304
def w472 : Nat := 18226067696211984384
def w473 : Nat := 18226291996584102912
def w474 : Nat := 18229446117487804584
def w475 : Nat := 18229538115687306324
def w476 : Nat := 18229630113886808064
def w477 : Nat := 18229719139968940280
def w478 : Nat := 18229722472863562752
def w479 : Nat := 18374774444880056320
def w480 : Nat := 18374779942438196480
def w481 : Nat := 18374951397532692720
def w482 : Nat := 18374961361856821760
def w483 : Nat := 18374966858283006856
def w484 : Nat := 18384537008625352448
def w485 : Nat := 18389305796714557488
def w486 : Nat := 18397292786619535440
def w487 : Nat := 18398836449405684804
def w488 : Nat := 18413248038375557256
def w489 : Nat := 18422799643913678506
def w490 : Nat := 18428729678433878016
def w491 : Nat := 18429010878532731072
def w492 : Nat := 18432107378356518912
def w493 : Nat := 18432388629994982604
def w494 : Nat := 18441865175543753386
def w495 : Nat := 18442241509168251120
def w496 : Nat := 18445898553562562304
def w497 : Nat := 18446462599887060992
def w498 : Nat := 18446462600175616000
def w499 : Nat := 18446462601970778112
def w500 : Nat := 18446462602172104704
def w501 : Nat := 18446462602455089152
def w502 : Nat := 18446462603027786410
def w503 : Nat := 18446475848706886668
def w504 : Nat := 18446479095702163200
def w505 : Nat := 18446518678120772352
def w506 : Nat := 18446538242851095756
def w507 : Nat := 18446674533894045888
def w508 : Nat := 18446686903399861248
def w509 : Nat := 18446738554676574970
def w510 : Nat := 18446744069985053184
def w511 : Nat := 18446744069987281578
def w512 : Nat := 18446744069996159658
def w513 : Nat := 18446744070559908932
def w514 : Nat := 18446744071707461802
def w515 : Nat := 18446744072277895850
def w516 : Nat := 18446744073420992204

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
def s0_d_2 : List (List Nat) := [[w14,w49,w4],[w0,w1,w204],[w0,w1,w42],[w0,w1,w272],[w0,w193,w1],[w0,w443,w4],[w366,w0,w4],[w0,w415,w4],[w348,w0,w4],[w139,w54,w1],[w1,w267,w4],[w344,w1,w4],[w391,w1,w4],[w369,w1,w4],[w36,w84,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 15 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w14,w0,w1,w4],[w0,w1,w49,w4],[w20,w0,w1,w4],[w86,w0,w1,w4],[w61,w0,w1,w4],[w0,w1,w4,w57],[w139,w0,w1,w4],[w54,w0,w1,w4],[w0,w7,w1,w4],[w0,w1,w4,w22],[w36,w0,w1,w4],[w84,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 15) (nx := s0_x_2) (decHints s0_P 17 [12734510242861429262,28423090]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 12 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w0,w1,w4]]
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
def s1_d_1 : List (List Nat) := [[w0,w193],[w267,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w0,w49,w4],[w86,w0,w4],[w0,w7,w4],[w84,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,w1,w4]]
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
def s2_d_1 : List (List Nat) := [[w1,w266],[w263,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w1,w49,w4],[w20,w1,w4],[w61,w1,w4],[w54,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w1,w4]]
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
def s3_d_2 : List (List Nat) := [[w0,w1,w4]]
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
def s4_d_1 : List (List Nat) := [[w1,w204],[w262,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w1,w49,w4],[w20,w1,w4],[w1,w4,w57],[w139,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w1,w4]]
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
def s5_d_1 : List (List Nat) := [[w0,w254],[w241,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w61,w0,w1],[w139,w0,w1],[w0,w7,w1],[w36,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w0,w1,w4]]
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
def s6_d_2 : List (List Nat) := [[w14,w49,w4],[w0,w1,w204],[w0,w1,w42],[w0,w1,w272],[w0,w193,w1],[w61,w1,w57],[w0,w262,w4],[w0,w254,w4],[w0,w263,w4],[w147,w0,w4],[w0,w7,w22],[w401,w1,w4],[w241,w1,w4],[w406,w1,w4],[w387,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 15 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w14,w0,w1,w4],[w0,w1,w49,w4],[w20,w0,w1,w4],[w86,w0,w1,w4],[w61,w0,w1,w4],[w0,w1,w4,w57],[w139,w0,w1,w4],[w54,w0,w1,w4],[w0,w7,w1,w4],[w0,w1,w4,w22],[w36,w0,w1,w4],[w84,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 15) (nx := s6_x_2) (decHints s6_P 17 [802390081202897678,3877659]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 12 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w0,w1,w4]]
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
def s7_d_2 : List (List Nat) := [[w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 283168147373949934
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s8_B s4_B s4_L (by decide +kernel)
def s8_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32,64,128,256,512]
def s8_QM : List Nat := [1,16,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_4 : List (List Nat) := [[w0,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [110]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 549447538443290528
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(14757395258967641292,5,[0,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[5,7,8,9,10],[0,1,2,3,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [32,128,256,512,1024]
def s9_QM : List Nat := [1,2,4,8,16,64,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_5 : List (List Nat) := [[w0,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [3582]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 646839366466537722
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,32,64,128,2048]
def s10_QM : List Nat := [1,4,256,512,1024,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 : List (List Nat) := [[w0,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 858511778817641450
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,5,6,7,8,9,11],[0,2,4,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,32,64,128,256,512,2048]
def s11_QM : List Nat := [1,4,16,1024,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_5 : List (List Nat) := [[w0,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [2558]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 1080317444951510782
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s12_QM : List Nat := [1,256,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_3 : List (List Nat) := [[w0,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 1799215504984381688
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,4,5,6,7,11,12],[0,1,2,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,16,32,64,128,2048,4096]
def s13_QM : List Nat := [1,2,4,256,512,1024,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_5 : List (List Nat) := [[w0,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [2558]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 1943895850660535034
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s14_B s5_B s5_L (by decide +kernel)
def s14_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,16,32,64,128,512,2048,4096]
def s14_QM : List Nat := [1,4,256,1024,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w0,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [110]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 2015954544226868218
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) s15_B s6_B s6_L (by decide +kernel)
def s15_Z : List SliceD := [(3689348814741910323,5,[0,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,4,5,6,7,8,9,11,12],[0,2,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,16,32,64,128,256,512,2048,4096]
def s15_QM : List Nat := [1,4,1024,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_5 : List (List Nat) := [[w0,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [3070]) s15_cfg (LevelN_nil true s15_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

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
def s16_d_3 : List (List Nat) := [[w0,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 4538571777592016636
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s17_B s6_B s6_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,4,5,6,7,9,10,11,12,13],[0,1,8,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,4096,8192]
def s17_QM : List Nat := [1,2,256,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_5 : List (List Nat) := [[w0,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [3582]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 4539134736135503614
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s18_B s5_B s5_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def s18_QM : List Nat := [1,256,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 15 12 4 16 18764998447377 281474976710655 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w0,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [110]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 7993448358971600622
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s19_B s5_B s5_L (by decide +kernel)
def s19_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14],[0,4,8,12,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192,16384]
def s19_QM : List Nat := [1,16,256,4096,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w0,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [190]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 9150891124380827390
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s20_B s6_B s6_L (by decide +kernel)
def s20_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14],[0,8,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192,16384]
def s20_QM : List Nat := [1,256,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 7 13 3 8 78536544841 549755813887 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_5 : List (List Nat) := [[w0,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [3582]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 9845019008500271264
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [32,128,2048,32768]
def s21_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 4095 4 12 4096 68736258049 281474976710655 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := []
def s21_d_3 : List (List Nat) := [[w0,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 10014469530089851642
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,16,32,64,128,512,2048,32768]
def s22_QM : List Nat := [1,4,256,1024,4096,8192,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_3 : List (List Nat) := [[w0,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 12306273760625339080
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,64,128,512,2048,8192,32768]
def s23_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := []
def s23_d_3 : List (List Nat) := [[w0,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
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
def s24_d_3 : List (List Nat) := [[w0,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 16918030148870662856
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s25_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := []
def s25_d_3 : List (List Nat) := [[w0,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 243175610927541998
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,17,21),(3,18,26),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (71777214294589695,5,[1,4,0,2],false) := mkSlice (w := 0) s26_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (1085102592571150095,5,[0,4,1,3],false) := mkSlice (w := 0) s26_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (3689348814741910323,5,[0,3,4,2],false) := mkSlice (w := 0) s26_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (6148914691236517205,5,[1,2,4,3],false) := mkSlice (w := 0) s26_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (17361641481138401520,5,[1,0,3,4],false) := mkSlice (w := 4) s26_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s26_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (18446462603027742720,4,[3,2,0,1],true) := mkSlice (w := 16) s26_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (14355442858917939,4,[4,0,2],false) := mkSlice (w := 0) s26_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_8 : SliceProp true s26_R s26_T (67555025218437360,4,[1,0,4],false) := mkSlice (w := 4) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_9 : SliceProp true s26_R s26_T (361700864190383365,4,[4,1,3],false) := mkSlice (w := 0) s26_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_10 : SliceProp true s26_R s26_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_11 : SliceProp true s26_R s26_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s26_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_12 : SliceProp true s26_R s26_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s26_B s1_B s1_L (by decide +kernel)
def s26_Z : List SliceD := [(71777214294589695,5,[1,4,0,2],false),(1085102592571150095,5,[0,4,1,3],false),(3689348814741910323,5,[0,3,4,2],false),(6148914691236517205,5,[1,2,4,3],false),(17361641481138401520,5,[1,0,3,4],false),(18374966859414961920,5,[0,1,2,4],false),(18446462603027742720,4,[3,2,0,1],true),(14355442858917939,4,[4,0,2],false),(67555025218437360,4,[1,0,4],false),(361700864190383365,4,[4,1,3],false),(1080880403494997760,4,[0,1,4],false),(3472328296227680304,4,[0,3,4],false),(6124988953138320640,4,[1,2,4],false)]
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
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(9,[(0,0,2)]),(7,[(0,0,2)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14,15,16,17,18,19,20,22,24,25],[0,4,8,12,21,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192,16384,32768,65536,131072,262144,524288,1048576,4194304,16777216,33554432]
def s26_QM : List Nat := [1,16,256,4096,2097152,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 15 15 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[6,0,1,2,3,4,5,10,7,9,11,8,12,18,15,16],[21,22,13,14,17,19,20,23,25,26,27,28,24]]
def s26_d_5 : List (List Nat) := [[w47,w1,w49,w4,w2,w3],[w12,w0,w49,w4,w2,w3],[w0,w1,w450,w4,w2,w3],[w337,w0,w1,w4,w2,w3],[w355,w0,w1,w4,w2,w3],[w0,w1,w440,w4,w2,w3],[w9,w47,w0,w1,w2,w3],[w47,w0,w1,w4,w8,w3],[w371,w0,w1,w4,w2,w3],[w0,w412,w1,w4,w2,w3],[w12,w0,w1,w15,w2,w3],[w23,w12,w0,w1,w4,w3],[w0,w1,w15,w8,w3],[w23,w9,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 27 [12685245468431311104,792887551794546551,1803]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 14 = s26_d_5.length := rfl
def s26_d_6 : List (List Nat) := [[w0,w1,w49,w4,w2,w3],[w0,w1,w4,w2,w3,w34],[w47,w0,w1,w4,w2,w3],[w0,w1,w4,w2,w3,w31],[w12,w0,w1,w4,w2,w3],[w0,w1,w15,w2,w3],[w9,w0,w1,w2,w3],[w0,w1,w4,w8,w3],[w23,w0,w1,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 14) (nx := s26_x_5) (decHints s26_P 268 [10679077365240181811,11175226338288810035,2180227386546137856,5909287862958829632,4630932282293682256,4906215656987474867,295948241596335163,2368946241627466932,432363225217302560,1320997267978338310,10005594309437632870,16325551849474222571,13210151562244499363,11140375931784753167,13402763780212460439,795855000616042672,2166768442002849303,795730839108419592,16681809898825901585,16933683614979195313,13041783]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 9 = s26_d_6.length := rfl
def s26_d_7 : List (List Nat) := [[w0,w1,w4,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 9) (nx := s26_x_6) (decHints s26_P 44 [5422692676774609843,12910466865628002740,7716272710227141914,833046]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T : Nat := 256699311894559402
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,21,23),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (6148914691236517205,6,[3,1,2,4],false) := mkSlice (w := 0) s27_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s27_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (4919131752989213764,5,[2,3,4],false) := mkSlice (w := 2) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (71777214294589695,4,[0,1,4,2],false) := mkSlice (w := 0) s27_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s27_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (1229782938247303441,4,[3,4,2],false) := mkSlice (w := 0) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (6124988953138320640,4,[2,1,4],false) := mkSlice (w := 8) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SliceProp true s27_R s27_T (14355442858917939,3,[0,4,2],false) := mkSlice (w := 0) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_9 : SliceProp true s27_R s27_T (868082074056920076,3,[0,4,3],false) := mkSlice (w := 2) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_10 : SliceProp true s27_R s27_T (1080880403494997760,3,[0,4,1],false) := mkSlice (w := 8) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_11 : SliceProp true s27_R s27_T (12297641735351828480,3,[3,2,1],true) := mkSlice (w := 17) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_12 : SliceProp true s27_R s27_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s27_B s3_B s3_L (by decide +kernel)
def s27_Z : List SliceD := [(6148914691236517205,6,[3,1,2,4],false),(14757395258967641292,6,[0,2,3,4],false),(4919131752989213764,5,[2,3,4],false),(71777214294589695,4,[0,1,4,2],false),(17361641481138401520,4,[0,1,3,4],false),(1229782938247303441,4,[3,4,2],false),(3674993371882992384,4,[0,2,4],false),(6124988953138320640,4,[2,1,4],false),(14355442858917939,3,[0,4,2],false),(868082074056920076,3,[0,4,3],false),(1080880403494997760,3,[0,4,1],false),(12297641735351828480,3,[3,2,1],true),(13889313184910721216,3,[0,3,4],false)]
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
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(0,[(0,2,3)]),(2,[(0,0,2)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(2,[(3,0,2)]),(1,[(0,2,3)]),(1,[(2,2,3)]),(2,[(0,0,1)]),(2,[(3,0,1)]),(7,[(0,1,2)]),(2,[(0,1,2)]),(2,[(2,1,2)]),(1,[(3,2,3)]),(1,[(1,2,3)]),(0,[(2,2,3),(3,2,3)]),(2,[(3,1,2)]),(5,[(0,0,2)]),(7,[(3,1,2)]),(2,[(1,0,2),(0,1,3)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,5,7,9,11,12,13,14,15,16,17,18,19,23,24,25],[0,2,4,6,8,10,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,8,32,128,512,2048,4096,8192,16384,32768,65536,131072,262144,524288,8388608,16777216,33554432]
def s27_QM : List Nat := [1,4,16,64,256,1024,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 33 33 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[6,11,2,10,7,4,9,3,12,0,8,5,17,19,24,33],[13,40,56,202,20,203,15,16,26,52,37,42,44,54,57,139],[201,1,35,36,45,46,47,50,53,58,60,66,67,70,71,132],[38,39,43,49,55,62,63,69,76,116,131,166,215,21,34,41],[48,51,61,64,72,73,80,127,129,130,133,140,153,154,155,168],[171,192,194,200,204,210,216,218,247,248,251,258,59,65,68,74],[75,77,83,88,91,98,99,102,105,108,111,112,114,115,121,122],[123,126,128,135,136,138,141,144,145,146,147,148,149,151,152,157],[161,163,165,167,172,173,174,175,176,177,178,179,180,184,187,188],[189,190,196,207,208,209,219,224,229,230,232,233,235,236,245,246],[250,259,260,274,23,25,27,78,79,81,82,86,87,89,90,95],[97,100,101,103,104,106,107,113,117,118,124,125,134,137,142,143],[150,156,158,159,160,162,164,169,170,181,182,183,185,186,191,193],[195,197,198,199,205,206,211,212,213,214,217,225,227,231,234,237],[238,239,240,241,242,243,244,249,262,264,265,272,273,275,276,277],[280,292,32,84,85,92,93,94,96,109,110,119,120,220,221,222],[223,226,228,252,253,254,255,256,257,261,263]]
def s27_d_3 : List (List Nat) := [[w9,w1,w30,w81]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 1 = s27_d_3.length := rfl
def s27_d_4 : List (List Nat) := [[w0,w436,w200,w4,w3],[w313,w0,w200,w4,w3],[w95,w1,w127,w2,w3],[w163,w1,w4,w30,w3],[w9,w10,w1,w30,w3],[w21,w1,w201,w2,w3],[w1,w4,w30,w81,w3],[w9,w0,w1,w17,w81],[w21,w1,w4,w2,w81],[w70,w9,w1,w30,w3],[w0,w1,w15,w113,w3],[w85,w21,w1,w2,w3],[w85,w0,w4,w113,w3],[w0,w6,w15,w113,w3],[w21,w6,w100,w2,w3],[w9,w0,w6,w113,w3],[w85,w21,w6,w2,w3],[w0,w15,w205,w2,w3],[w9,w0,w205,w2,w3],[w21,w6,w15,w4,w2],[w105,w0,w6,w4,w2],[w9,w0,w171,w2,w3],[w0,w4,w171,w8,w3],[w23,w0,w4,w171,w3],[w9,w12,w0,w17,w8],[w12,w4,w2,w153,w211],[w103,w12,w4,w28,w3],[w12,w21,w4,w8,w2],[w423,w4,w8,w2,w3],[w9,w30,w114,w2,w3],[w71,w9,w30,w2,w3],[w9,w1,w458,w2,w3],[w0,w114,w2,w178,w3],[w71,w21,w4,w2,w3],[w103,w1,w15,w28,w3],[w103,w119,w4,w28,w3],[w103,w9,w1,w28,w3],[w105,w97,w1,w2,w3],[w185,w21,w4,w2,w3],[w123,w21,w477,w2,w3],[w376,w123,w21,w2,w3],[w1,w270,w4,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 1) (nx := s27_x_3) (decHints s27_P 7 [7245359106986]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 42 = s27_d_4.length := rfl
def s27_d_5_0 : List (List Nat) := [[w1,w4,w30,w2,w3],[w324,w0,w1,w15,w2,w3],[w0,w1,w15,w175,w2,w3],[w9,w0,w1,w175,w2,w3],[w219,w9,w0,w1,w2],[w323,w0,w1,w4,w2,w3],[w0,w1,w4,w482,w3],[w21,w1,w4,w2,w3],[w314,w0,w1,w4,w2,w3],[w377,w0,w4,w2,w3],[w147,w4,w2,w3,w34],[w9,w147,w0,w4,w2,w3],[w9,w0,w247,w1,w2,w3],[w0,w403,w1,w4,w3],[w0,w1,w4,w8,w2,w292],[w0,w1,w4,w479,w3],[w0,w248,w1,w4,w8,w2],[w0,w200,w4,w2,w3],[w9,w375,w0,w1,w2,w3],[w0,w1,w4,w2,w486,w3],[w167,w4,w2,w3,w34],[w1,w127,w4,w2,w3,w34],[w95,w1,w4,w2,w92,w3],[w1,w4,w2,w27,w3],[w357,w0,w4,w2,w3],[w9,w0,w167,w4,w2,w3],[w331,w0,w1,w4,w2,w3],[w9,w0,w1,w127,w2,w3],[w0,w1,w127,w4,w8,w3],[w0,w1,w459,w4,w2,w3],[w9,w0,w1,w4,w2,w282],[w220,w9,w0,w1,w4,w2],[w310,w0,w1,w4,w8,w3],[w148,w1,w4,w2,w3,w34],[w0,w6,w15,w4,w2,w34],[w0,w6,w170,w4,w2,w3],[w95,w0,w6,w4,w2,w3],[w0,w111,w170,w4,w2,w3],[w95,w0,w111,w4,w2,w3],[w0,w111,w15,w4,w2,w3],[w9,w0,w111,w4,w2,w3],[w336,w0,w1,w4,w2,w3],[w95,w0,w1,w17,w2,w3],[w0,w6,w4,w172,w2,w3],[w0,w1,w15,w172,w2,w3],[w148,w0,w6,w4,w2,w3],[w9,w148,w0,w1,w2,w3],[w47,w0,w6,w15,w4,w2],[w0,w1,w4,w468,w2,w3],[w413,w1,w4,w2,w3],[w50,w0,w1,w275,w2,w3],[w0,w1,w4,w472,w2,w3],[w0,w1,w434,w4,w2,w3],[w233,w0,w1,w2,w3,w29],[w163,w0,w1,w17,w4,w3],[w16,w163,w0,w1,w4,w3],[w10,w1,w4,w30,w3],[w0,w10,w1,w4,w3,w116],[w9,w0,w10,w1,w17,w3],[w0,w1,w4,w473,w2,w3],[w359,w0,w1,w4,w2,w3],[w0,w419,w1,w4,w2,w3],[w21,w10,w1,w4,w2,w3],[w0,w1,w435,w4,w2,w3],[w332,w0,w1,w4,w2,w3],[w9,w0,w1,w201,w2,w3],[w9,w0,w1,w4,w2,w289],[w1,w4,w2,w81,w284,w3],[w1,w4,w2,w284,w3],[w0,w1,w17,w4,w81,w3],[w0,w1,w4,w2,w81,w29],[w9,w0,w1,w4,w2,w81],[w16,w0,w1,w4,w81,w3],[w70,w1,w4,w30,w3],[w70,w0,w1,w4,w3,w116],[w70,w9,w0,w1,w17,w3],[w0,w1,w4,w2,w485,w3],[w333,w0,w1,w4,w2,w3],[w70,w21,w1,w4,w2,w3],[w0,w1,w15,w100,w2,w3],[w0,w1,w4,w113,w3],[w9,w85,w0,w1,w2,w3],[w21,w6,w1,w4,w2,w3],[w85,w0,w4,w100,w2,w3],[w0,w6,w15,w100,w2,w3],[w9,w0,w6,w100,w2,w3],[w0,w6,w4,w113,w100,w3],[w0,w6,w4,w113,w3],[w85,w0,w6,w15,w2,w3],[w9,w85,w0,w6,w2,w3],[w6,w4,w30,w2,w3],[w0,w4,w205,w2,w3],[w72,w0,w6,w4,w2,w3],[w0,w6,w17,w15,w2,w3],[w9,w0,w6,w17,w2,w3],[w0,w6,w4,w203,w2,w3],[w59,w0,w6,w15,w2,w3],[w59,w9,w0,w6,w2,w3],[w9,w0,w6,w15,w4,w2],[w9,w0,w6,w4,w2,w3],[w0,w6,w15,w4,w2,w29],[w236,w0,w6,w4,w2,w3],[w236,w0,w4,w2,w3],[w0,w6,w4,w28,w3],[w0,w6,w258,w4,w2,w3],[w0,w258,w4,w2,w3],[w0,w6,w15,w4,w2,w3],[w50,w9,w0,w6,w4,w2],[w9,w21,w6,w4,w2,w3],[w21,w6,w4,w2,w3],[w9,w97,w6,w4,w2,w3],[w6,w4,w2,w27,w3],[w0,w6,w4,w2,w132,w3],[w117,w0,w6,w4,w2,w3],[w0,w432,w4,w2,w3],[w0,w6,w4,w129,w2,w3],[w0,w6,w90,w4,w2,w3],[w0,w4,w171,w2,w3],[w12,w4,w30,w2,w3],[w72,w12,w0,w4,w2,w3],[w9,w12,w0,w17,w2,w3],[w12,w0,w17,w4,w8,w3],[w23,w12,w0,w17,w4,w3],[w0,w424,w4,w2,w3],[w12,w0,w4,w2,w179,w3],[w12,w0,w4,w2,w290],[w12,w0,w4,w2,w153,w3],[w12,w0,w4,w2,w153],[w77,w12,w0,w4,w8,w3],[w12,w0,w4,w203,w2,w3],[w59,w12,w0,w15,w2,w3],[w230,w12,w0,w4,w2,w3],[w12,w0,w4,w8,w2,w29],[w12,w0,w4,w28,w2,w3],[w12,w0,w4,w28,w3],[w104,w12,w0,w4,w3],[w12,w0,w4,w206,w2,w3],[w12,w21,w4,w2,w3],[w12,w0,w112,w4,w2,w3],[w9,w12,w0,w4,w8,w2],[w16,w9,w12,w0,w4,w2],[w12,w4,w8,w2,w27,w3],[w12,w4,w2,w27,w3],[w12,w0,w128,w2,w3],[w160,w12,w0,w2,w3],[w71,w0,w4,w30,w2,w3],[w4,w30,w114,w2,w3],[w71,w4,w30,w2,w3],[w72,w1,w4,w30,w2,w3],[w9,w1,w17,w30,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5_0 : LevelN true s27_T 5 s27_d_5_0 := levelStep_fast (nl := 42) (nx := s27_x_4) (decHints s27_P 404 [17388645898771489079,434053268481622285,1661843734281724176,14186658651778101278,58843594763409351,6777937290835591185,1216004962604097570,13900134910272143458,1223575002543465272,15123408653641384464,30118101412919302,7712427790678020979,9258627814340432140,5892253128585597047,11263767361194035228,9226358356305829632,3321029297884343296,1297214953791409152,15861975513279041740,9800009679702462688,10213057756552499456,1011645262564813592,1709626259409135105,1861043465793442278,6993533928688038849,17005698184707637344,1290301153439846623,1225120995909636849,1135472238177815320,1202764237998453052,9259683409979054603,3906707984831361504,15506199883426095978,3034]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_1 : List (List Nat) := [[w1,w15,w30,w2,w3],[w9,w1,w4,w30,w2,w3],[w9,w1,w30,w2,w3],[w1,w4,w30,w8,w3],[w23,w1,w4,w30,w3],[w159,w1,w4,w2,w3,w116],[w159,w72,w1,w4,w2,w3],[w159,w9,w1,w17,w2,w3],[w0,w4,w114,w2,w3,w116],[w72,w0,w4,w114,w2,w3],[w9,w0,w17,w114,w2,w3],[w71,w0,w4,w2,w3,w116],[w71,w72,w0,w4,w2,w3],[w71,w9,w0,w17,w2,w3],[w0,w4,w466,w2,w3],[w71,w0,w4,w2,w3,w29],[w71,w9,w0,w4,w2,w3],[w1,w4,w469,w2,w3],[w72,w0,w1,w4,w2,w3],[w9,w0,w1,w17,w2,w3],[w0,w1,w4,w28,w3],[w399,w1,w4,w2,w3],[w326,w72,w0,w4,w2,w3],[w320,w72,w0,w4,w2,w3],[w0,w256,w17,w4,w3],[w334,w0,w1,w4,w3],[w0,w1,w17,w4,w179,w3],[w0,w1,w17,w15,w8,w3],[w335,w0,w1,w4,w2,w3],[w21,w1,w17,w4,w2,w3],[w0,w1,w4,w2,w178,w3],[w9,w21,w1,w17,w2,w3],[w9,w97,w1,w17,w2,w3],[w9,w0,w1,w2,w178,w3],[w0,w1,w17,w2,w178,w3],[w9,w0,w1,w17,w8,w3],[w23,w9,w0,w1,w17,w3],[w356,w0,w4,w2,w3],[w352,w0,w4,w2,w179,w3],[w1,w4,w2,w153,w211,w3],[w1,w4,w2,w211,w3],[w77,w0,w1,w4,w28,w3],[w77,w21,w1,w4,w2,w3],[w0,w1,w4,w8,w495,w3],[w77,w1,w4,w8,w27,w3],[w404,w1,w4,w2,w3],[w21,w1,w15,w4,w2,w3],[w0,w169,w15,w4,w2,w3],[w105,w0,w1,w4,w2,w3],[w0,w1,w15,w4,w28,w3],[w105,w0,w1,w4,w2],[w105,w0,w1,w15,w2,w3],[w105,w0,w1,w2,w3],[w0,w1,w15,w28,w2,w3],[w0,w1,w15,w28,w3],[w1,w15,w4,w2,w27,w3],[w0,w1,w15,w2,w132,w3],[w0,w110,w15,w4,w2,w3],[w0,w1,w4,w271,w2,w3],[w0,w169,w4,w28,w3],[w119,w0,w4,w28,w2,w3],[w119,w0,w4,w28,w3],[w104,w119,w0,w4,w2,w3],[w104,w119,w0,w4,w3],[w9,w0,w1,w28,w2,w3],[w9,w0,w1,w28,w3],[w0,w1,w4,w481,w2,w3],[w23,w0,w1,w4,w28,w3],[w104,w0,w1,w4,w28,w3],[w1,w4,w2,w283,w3],[w46,w0,w1,w4,w28,w3],[w103,w1,w4,w28,w3,w29],[w61,w0,w1,w4,w28,w3],[w1,w4,w28,w283,w3],[w103,w0,w1,w4,w28,w3],[w103,w1,w4,w28,w3],[w9,w0,w196,w4,w2,w3],[w9,w0,w1,w206,w2,w3],[w9,w105,w0,w1,w2,w3],[w50,w9,w97,w1,w2,w3],[w9,w123,w0,w4,w2,w3],[w21,w1,w4,w2,w208,w3],[w21,w1,w112,w4,w2,w3],[w9,w123,w21,w4,w2,w3],[w123,w21,w1,w4,w2,w3],[w123,w21,w4,w2,w3],[w343,w21,w4,w2,w3],[w402,w21,w1,w4,w2,w3],[w311,w21,w1,w4,w2,w3],[w21,w1,w4,w8,w2,w3],[w23,w21,w1,w4,w2,w3],[w97,w1,w112,w4,w2,w3],[w185,w9,w0,w4,w2,w3],[w23,w0,w1,w112,w4,w3],[w9,w1,w4,w2,w27,w3],[w117,w9,w0,w1,w2,w3],[w9,w0,w197,w4,w2,w3],[w9,w0,w1,w128,w2,w3],[w9,w0,w110,w4,w2,w3],[w9,w0,w1,w269,w2,w3],[w140,w4,w8,w2,w27,w3],[w1,w4,w2,w27,w132,w3],[w117,w1,w4,w2,w27,w3],[w422,w4,w2,w27,w3],[w140,w4,w2,w27,w3],[w1,w457,w4,w2,w27,w3],[w328,w1,w4,w2,w27,w3],[w38,w1,w4,w2,w132,w3],[w38,w117,w1,w4,w2,w3],[w0,w1,w90,w4,w8,w3],[w0,w1,w128,w4,w8,w3],[w0,w1,w128,w8,w3],[w138,w0,w1,w4,w8,w3],[w138,w0,w1,w4,w3],[w0,w110,w4,w129,w2,w3],[w0,w110,w90,w4,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5_1 : LevelN true s27_T 5 s27_d_5_1 := levelStep_fast (nl := 42) (nx := s27_x_4) (decHints s27_P 264 [1405388289884754230,3546353922725711099,2350899514805772602,505353595104764423,8504485359163004514,2168220575024745824,576476394677330230,144414345533785392,17372652128825082289,16176938694133137698,7912457176401129154,16258277319777263125,6129680641697046818,13810536365829508369,13809128770271399127,797931879274435031,17946589985461976449,3441891513632678304,1446803572669011467,12948659331594428939,4750171328012707,4161]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5 : List (List Nat) := (s27_d_5_0 ++ s27_d_5_1)
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := (LevelN_append s27_l_5_0 s27_l_5_1)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 266 = s27_d_5.length := by decide +kernel
def s27_d_6_0 : List (List Nat) := [[w54,w1,w4,w57,w2,w3],[w1,w4,w57,w2,w92,w3],[w0,w6,w4,w57,w2,w3],[w0,w1,w17,w4,w57,w2,w3],[w0,w1,w15,w4,w57,w2,w3],[w0,w1,w15,w57,w2,w3],[w9,w0,w1,w57,w2,w3],[w0,w1,w4,w175,w57,w2,w3],[w0,w1,w4,w175,w2,w3],[w321,w0,w1,w4,w2,w3],[w0,w1,w4,w470,w2,w3],[w0,w1,w4,w2,w3,w509],[w219,w0,w1,w4,w2,w3],[w322,w0,w1,w4,w2,w3],[w0,w1,w4,w57,w8,w2,w3],[w54,w147,w0,w4,w2,w3],[w147,w0,w4,w2,w3],[w367,w0,w1,w4,w2,w3],[w0,w247,w1,w4,w2,w3],[w368,w0,w1,w4,w2,w3],[w0,w1,w4,w2,w3,w292],[w302,w0,w1,w4,w2,w3],[w0,w248,w1,w4,w2,w3],[w54,w1,w4,w2,w3,w34],[w54,w0,w6,w4,w2,w3],[w54,w0,w1,w15,w2,w3],[w9,w54,w0,w1,w4,w2,w3],[w9,w54,w0,w1,w2,w3],[w54,w0,w1,w4,w8,w2,w3],[w1,w4,w2,w92,w3,w34],[w0,w167,w4,w2,w3],[w0,w1,w127,w4,w2,w3],[w329,w0,w1,w4,w2,w3],[w9,w0,w1,w4,w2,w92,w3],[w0,w1,w4,w8,w92,w3],[w0,w1,w4,w2,w282,w3],[w220,w0,w1,w4,w2,w3],[w370,w0,w1,w4,w2,w3],[w303,w0,w1,w4,w2,w3],[w79,w0,w6,w4,w2,w3],[w79,w0,w1,w15,w4,w2,w3],[w9,w79,w0,w1,w4,w2,w3],[w79,w0,w1,w4,w8,w3],[w47,w1,w4,w2,w3,w34],[w0,w6,w4,w2,w3,w34],[w0,w111,w4,w2,w3,w34],[w0,w111,w4,w2,w3],[w0,w1,w17,w4,w2,w3,w34],[w59,w0,w1,w4,w2,w3,w34],[w0,w1,w15,w4,w2,w3,w34],[w9,w0,w1,w4,w2,w3,w34],[w0,w1,w170,w4,w2,w3,w34],[w0,w1,w170,w4,w2,w3],[w95,w0,w1,w4,w2,w3,w34],[w95,w0,w1,w4,w2,w3],[w0,w1,w4,w8,w2,w3,w34],[w0,w1,w4,w278,w2,w3,w34],[w0,w1,w4,w278,w2,w3],[w47,w0,w1,w4,w172,w2,w3],[w0,w1,w4,w172,w2,w3],[w47,w148,w0,w1,w4,w2,w3],[w148,w0,w1,w4,w2,w3],[w47,w192,w0,w1,w4,w2,w3],[w192,w0,w1,w4,w2,w3],[w47,w0,w6,w4,w2,w3],[w47,w0,w1,w17,w4,w2,w3],[w59,w47,w0,w1,w4,w2,w3],[w47,w0,w1,w15,w4,w2,w3],[w9,w47,w0,w1,w4,w2,w3],[w47,w0,w1,w4,w8,w2,w3],[w0,w1,w4,w2,w3,w507],[w361,w0,w1,w4,w2,w3],[w0,w1,w4,w2,w3,w503],[w0,w1,w4,w467,w2,w3],[w0,w1,w4,w275,w2,w3],[w233,w0,w1,w4,w2,w3],[w0,w1,w4,w2,w3,w508],[w163,w0,w1,w4,w2,w3],[w0,w10,w1,w17,w4,w3],[w0,w10,w1,w15,w4,w2,w3],[w0,w10,w1,w4,w2,w3,w29],[w50,w0,w10,w1,w4,w2,w3],[w9,w0,w10,w1,w4,w2,w3],[w16,w0,w10,w1,w4,w3],[w0,w1,w4,w464,w2,w3],[w0,w1,w201,w4,w2,w3],[w0,w1,w4,w2,w3,w289],[w0,w1,w4,w2,w81,w3],[w70,w0,w1,w17,w4,w3],[w70,w0,w1,w4,w2,w3,w29],[w70,w9,w0,w1,w4,w2,w3],[w16,w70,w0,w1,w4,w3],[w0,w1,w4,w100,w2,w3],[w85,w0,w1,w4,w2,w3],[w0,w6,w1,w15,w4,w2,w3],[w0,w6,w1,w4,w2,w3,w29],[w50,w0,w6,w1,w4,w2,w3],[w9,w0,w6,w1,w4,w2,w3],[w0,w6,w4,w100,w2,w3],[w85,w0,w6,w4,w2,w3],[w0,w6,w17,w4,w2,w3],[w59,w0,w6,w4,w2,w3],[w0,w6,w15,w4,w2,w3],[w0,w6,w4,w2,w3,w29],[w50,w0,w6,w4,w2,w3],[w9,w0,w6,w4,w2,w3],[w0,w6,w4,w8,w2,w3],[w16,w0,w6,w4,w2,w3],[w0,w6,w4,w2,w3],[w0,w1,w4,w463,w2,w3],[w0,w1,w460,w4,w2,w3],[w66,w0,w1,w15,w4,w2,w3],[w66,w9,w0,w1,w4,w2,w3],[w12,w0,w17,w4,w2,w3],[w12,w0,w4,w2,w213,w3],[w77,w12,w0,w4,w2,w3],[w59,w12,w0,w4,w2,w3],[w12,w0,w15,w4,w2,w3],[w12,w0,w4,w2,w3,w29],[w50,w12,w0,w4,w2,w3],[w9,w12,w0,w4,w2,w3],[w12,w0,w4,w8,w2,w3],[w12,w0,w4,w2,w3,w58],[w16,w12,w0,w4,w2,w3],[w23,w12,w0,w4,w2,w3],[w0,w1,w17,w4,w30,w2,w3],[w0,w1,w4,w30,w2,w3],[w1,w17,w4,w30,w2,w3],[w1,w4,w30,w2,w3],[w159,w1,w17,w4,w2,w3],[w0,w17,w4,w114,w2,w3],[w71,w0,w17,w4,w2,w3],[w71,w0,w4,w2,w3],[w59,w0,w1,w17,w4,w3],[w59,w0,w1,w4,w2,w3],[w0,w1,w456,w4,w2,w3],[w0,w1,w17,w4,w2,w3,w116],[w0,w1,w4,w2,w3,w116],[w305,w0,w1,w4,w2,w3],[w72,w0,w1,w17,w4,w2,w3],[w72,w0,w1,w4,w2,w3],[w0,w1,w17,w4,w213,w3],[w0,w1,w17,w15,w2,w3],[w0,w1,w17,w4,w2,w3,w29],[w9,w0,w1,w17,w4,w2,w3],[w9,w0,w1,w17,w2,w3],[w0,w1,w17,w4,w8,w3],[w23,w0,w1,w17,w4,w3],[w0,w256,w4,w2,w3],[w0,w1,w4,w2,w179,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_6_0 : LevelN true s27_T 6 s27_d_6_0 := levelStep_fast (nl := 266) (nx := s27_x_5) (decHints s27_P 3047 [16226718024961548850,1373108664359198240,4693332746691481153,12686652292730065122,802271922234662432,17370985256062405396,2172162247013519664,16252383963439768145,4777039515914215346,2314886467775635518,1474314350847884372,16232132028538036740,1310848766355513633,16265613518248637714,15091932964348625153,16289556213677490438,1657345626105511952,1295652674312674481,2513413218005819499,1018110523264266609,1306361728675688449,9042701140348510482,1233425276707143906,16231326000559034443,153137858108855409,6993520885123588098,4752158479729475,1323524765597569329,1014190762949086738,364535502815236626,1153218514511790337,16223849399557750803,1154932588719185924,4767009705909097262,1521673592921044705,2449977765346156834,801959669938626561,16226787367202136587,1995430063835914529,16292635962896358530,16938085744260669745,3296949531672576369,4688856139985719826,63856191332660961,1239017921578131998,4832716765859537132,2368999919724806849,8142441056394351362,1513809671276859680,14989423575146959153,2600846090836700186,508646036483417121,4472772693432599087,15082857587036659936,16289556213895660043,16145653154578501120,1215998352379740432,4473221311071651761,16231308755983196688,10876507569046767424,2306441289050265329,1301896594543874066,2387436809939587073,16290660123603439620,2386381214046097938,778297221096222241,2387222404868923905,1144478398791363886,17372933659147001344,17371333788630638752,9237187542314578754,1013792124783628883,7120492352389453234,3670998849060675861,1014212762089304342,2672518394930254130,1527324386683585056,1014808519588420945,4296751873210202898,91216869690777872,2310706507022049794,2314870077275627778,1235394176954210525,1225577375007313234,8055546725702709251,2450539980957086572,11849271886352700720,17428106895208958575,17429513441401373126,3533955798112604592,1090212160847573013,144710501984707099,1009103189521445399,9393951512590422530,2315556095512409841,2306749341940712017,1302105501433987361,432663487605510709,6134223079324655648,220114673582048480,1010214244931731982,1264370262387028725,3602915848911720741,9151420958823268113,2315096571551814192,1300979549975155489,159124630663200801,12685233535093758734,589723067997699597,176203847192486132,216743572514145538,774347760130846726,13542341705871065603,3388679451359315744,8071019924386250551,155093684837611823,698201921898471527,9232415382857467035,3468336876330287872,2368948397850830097,17371230527924920368,16145987481034227799,1419461957150367760,9156452323753517137,2513056163436853238,5984209867102104352,15199684066736111443,14046730759118712834,6918408787876020020,1191186583508451072,17676905545809849328,11538274126783000482,16155257261726412335,2356931383216820978,16163984271823733025,16197178832790347904,7926936785909846306,3460503954151645458,7062210481150361919,4566687440078643334,582078166336675874,17081820097457294859,936326337992360160,15136917279563848944,1067365254114201102,4584985749512783406,454317653230692901,7204085949495615648,1876380373351443471,16212130786583802865,17438512866671858194,16130205707246190551,1368269588525966324,16280785602705561618,1225261712846492880,93478550840090898,4548919232705978784,1162494009857511195,4604914215698432161,1161682267492382852,13033434993836423698,1360105413621399458,17367272093054538016,16149385858577727764,15065879821946986017,16178302129638809092,1013893010097570065,13911624893404832992,2706494216113280644,2747846001216775718,7349983783114268673,2317111367538176287,16168204274785781760,145804107812233344,10304368924409856513,6120499509914409208,1262802307517679648,9677960747084057231,16222287752266408550,1253776856168988770,6998921746385594390,9579438919442858209,1334180454959353872,2188997672038392097,2129947683213893857,5658321165664457256,17964601724515586381,194411259555949476,1013937927613640992,5716460044254853947,13182318756280505591,13298642244908784,76085139504164961,12781639196492038430,11885246806992031746,577024810588049409,1012659949549587974,5701822402911023601,1446796859691766831,2314869183887712302,3892785060768646161,1216853589238362463,7149456656911558897,7673927228507363894,4846175723495445498,1664628027411788596,3762181418293603860,5090301279127937867,3678954220811138100,2531127659189270111,243743285034823171,157686916274844464,806339355941484046,1010388750509813763,12928128156324814643,17518441665086369968,478194481318458233,3536736647226926384,3639457233920459648,14043184749550444562,13922323128760164117,17545762541902802997,1014190762949087671,770521124828090384,153431483529355521,1396418332055375393,6196547391278112830,11466466402321954335,361712946564243465,4861410625236972400,17307340025324572163,3503572955736245141,16357358647567934257,1414685206459396368,17327805859500783803,11493663845216023753,18013025292450215256,7345828358765348101,13906605007628618225,17805930838317420831,8071048254288500521,11670365225239255735,17516484681781873695,17514780640300700469,136266888105812149,6004175749517594542,2580349299500065248,1031697109413217520,1504]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_1 : List (List Nat) := [[w307,w0,w1,w4,w2,w3],[w0,w1,w17,w4,w2,w3],[w0,w1,w4,w2,w3,w290],[w0,w1,w4,w2,w153,w3],[w77,w59,w0,w1,w4,w3],[w77,w0,w1,w4,w2,w3,w29],[w77,w9,w0,w1,w4,w2,w3],[w77,w0,w1,w4,w8,w3],[w0,w405,w1,w4,w2,w3],[w327,w0,w1,w4,w2,w3],[w0,w1,w4,w2,w3,w504],[w300,w0,w1,w4,w2,w3],[w0,w1,w4,w203,w2,w3],[w59,w0,w1,w15,w2,w3],[w59,w9,w0,w1,w2,w3],[w0,w1,w15,w4,w273,w2,w3],[w0,w1,w4,w273,w2,w3],[w50,w0,w1,w15,w2,w3],[w50,w0,w1,w4,w2,w3],[w230,w0,w1,w4,w2,w3],[w9,w0,w1,w15,w4,w2,w3],[w9,w0,w1,w15,w4,w2],[w9,w0,w1,w4,w2,w3],[w0,w1,w15,w4,w2,w3,w29],[w0,w1,w15,w4,w2,w29],[w0,w1,w15,w2,w3,w29],[w0,w1,w15,w4,w8,w2,w3],[w16,w0,w1,w15,w4,w2,w3],[w372,w0,w1,w4,w2,w3],[w0,w169,w4,w2,w3,w29],[w0,w169,w4,w2,w3],[w119,w0,w4,w2,w3,w29],[w50,w0,w1,w4,w2,w29],[w9,w0,w1,w2,w3,w29],[w0,w1,w4,w8,w2,w3,w29],[w23,w0,w1,w4,w2,w3,w29],[w0,w1,w4,w28,w2,w3,w29],[w0,w1,w4,w28,w2,w3],[w0,w1,w4,w28,w3,w29],[w0,w1,w4,w28,w3],[w104,w0,w1,w4,w2,w3,w29],[w104,w0,w1,w4,w3,w29],[w104,w0,w1,w4,w3],[w0,w400,w1,w4,w2,w3],[w50,w0,w431,w4,w2,w3],[w50,w0,w196,w4,w2,w3],[w0,w196,w4,w2,w3],[w0,w1,w15,w4,w2,w3],[w0,w1,w4,w206,w2,w3],[w0,w1,w4,w2,w3,w29],[w50,w9,w0,w1,w4,w2,w3],[w50,w9,w0,w1,w4,w2],[w50,w9,w0,w1,w2,w3],[w50,w0,w1,w4,w8,w2,w3],[w9,w0,w21,w1,w4,w2,w3],[w9,w21,w1,w4,w2,w3],[w0,w21,w1,w4,w2,w3],[w21,w1,w4,w2,w3],[w9,w97,w1,w4,w2,w3],[w9,w0,w1,w4,w2,w208,w3],[w9,w0,w1,w112,w4,w2,w3],[w0,w1,w112,w4,w2,w3],[w9,w0,w1,w4,w8,w2,w3],[w9,w0,w1,w4,w2,w3,w58],[w16,w9,w0,w1,w4,w2,w3],[w23,w9,w0,w1,w4,w2,w3],[w0,w1,w4,w8,w2,w27,w3],[w0,w1,w4,w2,w27,w3],[w1,w4,w8,w2,w27,w3],[w1,w4,w2,w27,w3],[w38,w1,w4,w8,w2,w3],[w0,w1,w4,w8,w2,w132,w3],[w0,w1,w4,w2,w132,w3],[w117,w0,w1,w4,w8,w2,w3],[w117,w0,w1,w4,w2,w3],[w16,w0,w1,w4,w8,w3],[w16,w0,w1,w4,w2,w3],[w0,w1,w4,w8,w3,w58],[w0,w197,w4,w2,w3],[w0,w1,w128,w4,w2,w3],[w0,w1,w128,w2,w3],[w160,w0,w1,w4,w2,w3],[w160,w0,w1,w2,w3],[w0,w245,w1,w4,w2,w3],[w16,w0,w62,w4,w2,w3],[w16,w0,w110,w4,w2,w3],[w0,w110,w4,w2,w3],[w16,w0,w1,w4,w129,w2,w3],[w0,w1,w4,w129,w2,w3],[w16,w0,w1,w90,w4,w2,w3],[w0,w1,w90,w4,w2,w3],[w0,w1,w4,w8,w2,w3],[w16,w23,w0,w1,w4,w3],[w0,w1,w4,w465,w2,w3],[w0,w1,w269,w4,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_6_1 : LevelN true s27_T 6 s27_d_6_1 := levelStep_fast (nl := 266) (nx := s27_x_5) (decHints s27_P 1742 [222103410932982034,2644477198765920574,3472282244816568611,2382536913893481489,3608474536500920609,17376259629680759089,10326195673432969036,3954216904725403896,981609025043106143,378495383354000886,16159389358639575041,2167129588626707696,16213013634654278144,5774180030578890022,63368314044495630,72393155840967169,1162230043079021313,2585536164265988322,1169404781400293665,2175541214206504496,1175530763903110929,5764859521978290448,3556455164498808627,2387771057111118305,16226754497519620103,1153218514514944305,2315151557300256787,3978701594076119298,18236690482752370938,2513944620885685526,365075381831691029,1374539859868332912,17723092453266779919,16227968121647994195,12615267650545316179,17799633332933172756,2168676163237573482,2383090302988714528,1879423903416836433,1202988939120544175,17428977699989348373,2386934264303522277,1277599160808300881,1225281662253732719,15128682969043377683,3652547922184233457,12371675629338013447,17803558294620601007,2314878585704444556,6870048061121002119,1657623806571867996,11164849956520548081,16280883056757118993,5889847951749029663,9430822383826825585,5728887962178451541,5842488087531615608,2249249451083398687,1157493388609712399,16144864864366948736,3755841572898418735,3468054369456428305,1374460366800580897,3541586408803361043,798014549488906241,1377541482401046017,144362720494380785,1216907789995173058,14481922873810358833,76580396210520835,5827994445701776865,9416764041865113969,8021776664848176751,8065086371789086256,16230321107170700817,1951689283596124850,6364179258553463058,18257416621195743512,6190752614525214749,12777023408016777553,1297635995304401681,2160322504853292821,17388709447653622208,6161735661607051293,1409384760525473784,15417240950144864129,7717852267496076561,6175990847627428389,18279862746021662491,9727686515679581418,81387056277718352,1514651666598003314,13779879430857962832,10732558121314551104,16107955418866720245,1806470680724604689,1287841501646484494,16232299015436508154,4702111234470849280,3535908452960624961,12081592168692598033,18163544492872503775,4910121037954797853,8378731206136632337,12615109476037500410,16101573478983998527,17371983629998166049,13205083252106270539,2458392807117845575,16088879077480669663,8319681987449060369,17461020925906460960,12346432213587810515,15068463901254373392,153158750523564511,7944127645899292979,16171285936814813411,2310379662927202066,1009109644621451744,369821835797205057,16070851037460046303,16221404287373154337,8150935965020630529,472316390429237728,17707891165758559038,16221404287373169181,6625097546631990785,9079838635928460784,3594016401562743061,16154716831877252369,1013838665134120469,18385140640178500,1216075342183202833,16212977395060643352,1883031418253021699,16145599326234678240,1259584990897774097,1266107396737536479,1730774247239917843,16097272670746383729,63368320057956897,3674991266844860930,8894929685546480896,8445712420047950402,16249583322405199888,16145987474322108672,1386549390528938114,16168732053143163473,45350400770707763]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6 : List (List Nat) := (s27_d_6_0 ++ s27_d_6_1)
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := (LevelN_append s27_l_6_0 s27_l_6_1)
def s27_x_6 := toC16 s27_d_6
theorem s27_n_6 : 245 = s27_d_6.length := by decide +kernel
def s27_d_7 : List (List Nat) := [[w0,w1,w4,w57,w2,w3],[w54,w0,w1,w4,w2,w3],[w0,w1,w4,w2,w92,w3],[w79,w0,w1,w4,w2,w3],[w0,w1,w4,w2,w3,w34],[w47,w0,w1,w4,w2,w3],[w0,w7,w1,w4,w2,w3],[w36,w0,w1,w4,w2,w3],[w0,w10,w1,w4,w2,w3],[w70,w0,w1,w4,w2,w3],[w0,w6,w1,w4,w2,w3],[w0,w6,w4,w2,w3],[w66,w0,w1,w4,w2,w3],[w12,w0,w4,w2,w3],[w0,w1,w17,w4,w2,w3],[w0,w1,w4,w2,w213,w3],[w77,w0,w1,w4,w2,w3],[w59,w0,w1,w4,w2,w3],[w0,w1,w15,w4,w2,w3],[w0,w1,w4,w2,w3,w29],[w50,w0,w1,w4,w2,w3],[w9,w0,w1,w4,w2,w3],[w0,w1,w4,w8,w2,w3],[w0,w1,w4,w2,w3,w58],[w16,w0,w1,w4,w2,w3],[w23,w0,w1,w4,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 245) (nx := s27_x_6) (decHints s27_P 1365 [5661886307607595918,6395367786591297506,4681129889000979284,11245986885463772741,17789945001452227269,17518523992575103568,16833631606011769184,4363461276138902708,13920364679395553762,7967728927195295999,15320719170372979092,16465427299238440491,4743432322673746674,2974984676353191726,4677344506571179102,5662307398955623469,1877752837959645410,10533516988296479473,15680925776702176046,15491379130966961709,1294501696762869218,17492293324597098287,9162560335841951495,16329438623717725251,13545351773634423573,11366883088747273407,2701999389087170814,17372213019207675678,16325797767006662519,3473458594209464351,2314332883956301568,4049263959976321038,292173096115379720,18314590532983008772,2162257794876448769,16151047349775390294,1009055780862736368,2620567422617128639,4539704234590740494,17077720310104442864,17358236293412449828,14919933873566573287,16286109451134762529,6049253435952545601,16149921449920426468,4629947136784468208,16285264745991365120,18162768815644205568,147248662550744947,7129920529174898626,1018341612344858610,10345885718885175055,2336840449350476786,328496706269088575,4548075843388170846,4539907845848822044,1508793784530345515,17446683218159138191,10314373858105659185,3066709818645383415,12750886831798373571,10304278068805542644,68381034926011643,16205066393881674559,18198837133390647088,13038102311922168792,17569945463318065376,98805415009013732,16429709793125590046,144693540026289666,598765493755526958,716319700633539411,2315096640274309344,17356901499114222048,16149417744633290793,3773788021025932540,4175720990877091167,17522945752161206469,2257604368022003456,18934965828165431,3315499296271265604,1008823020992627087,534227640781046623,8787153996422208263,6583694476997671071,13794344930492399299,3919014610056996853,14120618800279924799,234736234242726134,5708769451994297091,10806492489479818812,11669853548843860467,13482564874053098419,6164195414942753761,1819300284610430968,1305375156679626625,17673802607642669696,12823174143796600745,18167259187193551349,2238311895116468149,1106777955552484599,17727049032042222129,17570213940751966746,12623642760235081601,12768093947204538130,1437605074773986108,3697280551444608563,17559261104550977326,6554055932004953878,2489067528555001519,6872407222352422917,13524216155138094623,2381833014077264378,12741175657251656987,6374829566637851377,11816899537237327749,17723070049167135736,18095279820352648533,2253756321997500166,8139337410748146173,2633760392173367076,5977404599413713359,12106382206862068,12694323735166976555,14969115029544575474,6845477993661848828,17813691938859802486,13360643302649602,1009371345752024126,1067087043291382786,5112451021599280642,17359954761783237360,2595884684867993850,16113881957034630641,16072223227502537473,135072933115534593,17307176958361542431,4612833994534412422,17297992583077696532,533951090423431415,16141736495514525552,2368929551517494257,16162276533618270240,3333473094766462706,2247824073864575712,3020403121980]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_x_7 := toC16 s27_d_7
theorem s27_n_7 : 26 = s27_d_7.length := rfl
def s27_d_8 : List (List Nat) := [[w0,w1,w4,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_8 : LevelN true s27_T 8 s27_d_8 := levelStep_fast (nl := 26) (nx := s27_x_7) (decHints s27_P 42 [10937327017318848201,7812457195582241164,14321948015186068495,1138440184779163337,1063913537909149366]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 9 := lowSearch s27_B s27_l_8 (by decide +kernel)

def s28_T : Nat := 279204261926006476
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,17,21),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (1085102592571150095,6,[0,4,1,3],false) := mkSlice (w := 0) s28_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (3689348814741910323,6,[0,3,4,2],false) := mkSlice (w := 0) s28_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s28_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (17361641481138401520,6,[1,0,3,4],false) := mkSlice (w := 4) s28_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (6148914691236517205,5,[1,2,4,3],false) := mkSlice (w := 0) s28_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s28_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6 : SliceProp true s28_R s28_T (723401728380766730,5,[1,3,4],false) := mkSlice (w := 1) s28_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_7 : SliceProp true s28_R s28_T (3472328296227680304,5,[0,3,4],false) := mkSlice (w := 4) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_8 : SliceProp true s28_R s28_T (361700864190383365,4,[4,1,3],false) := mkSlice (w := 0) s28_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_9 : SliceProp true s28_R s28_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_10 : SliceProp true s28_R s28_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s28_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_11 : SliceProp true s28_R s28_T (2459565876494606882,3,[3,4,2],false) := mkSlice (w := 1) s28_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_12 : SliceProp true s28_R s28_T (3674993371882992384,3,[0,4,2],false) := mkSlice (w := 8) s28_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_13 : SliceProp true s28_R s28_T (5787213827046133840,3,[1,4,3],false) := mkSlice (w := 4) s28_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_14 : SliceProp true s28_R s28_T (12297641735351828480,3,[3,2,1],true) := mkSlice (w := 17) s28_B s7_B s7_L (by decide +kernel)
def s28_Z : List SliceD := [(1085102592571150095,6,[0,4,1,3],false),(3689348814741910323,6,[0,3,4,2],false),(12297829382473034410,6,[1,2,3,4],false),(17361641481138401520,6,[1,0,3,4],false),(6148914691236517205,5,[1,2,4,3],false),(18374966859414961920,5,[0,1,2,4],false),(723401728380766730,5,[1,3,4],false),(3472328296227680304,5,[0,3,4],false),(361700864190383365,4,[4,1,3],false),(1080880403494997760,4,[0,1,4],false),(6124988953138320640,4,[1,2,4],false),(2459565876494606882,3,[3,4,2],false),(3674993371882992384,3,[0,4,2],false),(5787213827046133840,3,[1,4,3],false),(12297641735351828480,3,[3,2,1],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_14
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(1,[(0,0,1)]),(1,[(0,0,2)]),(1,[(2,0,2)]),(2,[(3,0,2)]),(2,[(3,0,3)]),(2,[(0,2,3)]),(3,[(0,2,3)]),(1,[(0,1,2)]),(1,[(2,1,2)]),(3,[(2,2,3)]),(6,[(0,1,2)]),(7,[(0,1,2)]),(2,[(3,2,3)]),(6,[(3,1,2)]),(7,[(3,1,2)]),(7,[(3,0,2)]),(7,[(1,0,2)]),(9,[(2,0,1)]),(7,[(2,1,2)]),(2,[(1,0,2)]),(7,[(0,0,1)]),(10,[(1,0,1)]),(10,[(3,1,2)]),(7,[(2,0,1)]),(7,[(0,0,2)]),(7,[(2,0,2)]),(0,[(2,1,2)]),(6,[(0,0,2)]),(3,[(1,2,3)]),(7,[(1,1,2)]),(1,[(0,1,2),(2,0,4)]),(8,[(0,0,2)]),(2,[(1,0,2),(1,0,1)]),(2,[(3,0,3),(1,2,4)]),(6,[(2,0,1)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[2,3,6,7,9,10,11,13,14,15,16,17,18,19,20,22,23,24,25],[0,1,4,5,8,12,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [4,8,64,128,512,1024,2048,8192,16384,32768,65536,131072,262144,524288,1048576,4194304,8388608,16777216,33554432]
def s28_QM : List Nat := [1,2,16,32,256,4096,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 50 50 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[10,6,7,14,1,9,8,2,22,4,12,23,11,26,13,33],[20,25,29,45,19,35,42,24,44,21,38,61,43,58,99,144],[41,51,76,79,80,84,15,50,53,56,57,62,66,68,74,90],[96,127,145,0,3,18,32,37,55,60,63,64,65,67,72,73],[75,81,82,83,85,86,87,89,91,92,94,97,119,134,135,136],[36,52,54,59,77,78,98,106,125,137,180,40,71,88,93,100],[101,103,110,111,112,120,126,128,131,139,143,146,147,16,17,27],[30,69,70,95,102,104,105,107,109,113,114,115,116,117,118,121],[124,129,130,132,133,138,140,141,142,148,149,150,151,154,155,157],[163,167,174,176,177,179,204,208,31,48,108,122,123,152,153,156],[158,159,160,161,164,166,168,169,173,175,178,181,182,183,184,185],[188,189,190,191,192,193,194,195,196,197,198,199,202,203,209,210],[212,214,216,5,28,34,39,46,47,49,162,165,170,171,172,186],[187,200,201,205,206,207,211,213,215,217]]
def s28_d_3 : List (List Nat) := [[w52,w2,w131,w3],[w150,w151,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 2 = s28_d_3.length := rfl
def s28_d_4 : List (List Nat) := [[w183,w9,w1,w2,w3],[w232,w62,w49,w2,w3],[w9,w20,w1,w207,w3],[w20,w274,w52,w2,w3],[w229,w20,w52,w2,w3],[w20,w52,w8,w2,w3],[w16,w20,w52,w2,w3],[w1,w15,w2,w131,w3],[w16,w1,w4,w131,w3],[w9,w1,w2,w131,w3],[w0,w44,w37,w2,w3],[w0,w44,w22,w8,w3],[w12,w0,w44,w4,w8],[w0,w1,w37,w2,w214],[w0,w1,w476,w2,w3],[w144,w0,w1,w37,w2],[w0,w1,w474,w2,w3],[w0,w1,w151,w2,w155],[w0,w22,w2,w286,w3],[w0,w1,w151,w2,w91],[w318,w1,w37,w2,w3],[w396,w1,w37,w2,w3],[w38,w1,w37,w2,w3],[w0,w37,w2,w39,w3],[w87,w1,w37,w2,w3],[w22,w2,w27,w39,w3],[w38,w22,w2,w39,w3],[w22,w2,w39,w287,w3],[w221,w22,w2,w39,w3],[w87,w1,w22,w8,w3],[w138,w0,w1,w22,w3],[w227,w1,w4,w27,w3],[w251,w55,w1,w4,w3],[w140,w4,w8,w2,w31],[w12,w0,w52,w8,w2],[w16,w12,w0,w52,w2],[w0,w420,w1,w4,w3],[w12,w242,w1,w4,w8],[w0,w55,w1,w127,w3],[w55,w1,w4,w27,w3],[w12,w87,w1,w4,w8],[w0,w52,w2,w39,w3],[w0,w62,w52,w2,w3],[w1,w270,w8,w2,w3],[w9,w1,w150,w2,w3],[w38,w1,w151,w2,w3],[w87,w1,w151,w2,w3],[w140,w4,w2,w39,w3],[w150,w4,w2,w39,w3],[w0,w62,w277,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 2) (nx := s28_x_3) (decHints s28_P 12 [7810141621563694735,108]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 50 = s28_d_4.length := by decide +kernel
def s28_d_5_0 : List (List Nat) := [[w183,w1,w4,w8,w2,w3],[w183,w1,w4,w2,w3],[w1,w453,w4,w2,w3],[w62,w49,w4,w2,w3],[w0,w1,w4,w207,w3],[w20,w1,w4,w207,w3],[w20,w52,w2,w3],[w20,w1,w15,w8,w2,w3],[w16,w20,w1,w15,w2,w3],[w1,w4,w8,w2,w131,w3],[w1,w4,w2,w131,w3],[w16,w20,w1,w4,w8,w3],[w16,w20,w1,w90,w2,w3],[w0,w44,w22,w2,w3],[w12,w0,w44,w4,w2,w3],[w0,w1,w152,w4,w2,w3],[w338,w0,w1,w4,w2,w3],[w0,w1,w44,w4,w8,w3],[w0,w1,w22,w2,w3,w214],[w354,w0,w1,w4,w2,w3],[w0,w1,w442,w4,w2,w3],[w144,w0,w1,w22,w2,w3],[w9,w144,w0,w1,w2,w3],[w11,w0,w1,w37,w2,w3],[w11,w0,w1,w22,w8,w3],[w374,w0,w1,w4,w2,w3],[w11,w0,w1,w4,w8,w31],[w11,w0,w1,w4,w101,w3],[w0,w408,w1,w4,w2,w3],[w12,w11,w0,w1,w4,w8],[w9,w11,w0,w1,w8,w3],[w351,w0,w1,w4,w2,w3],[w0,w1,w259,w4,w8,w3],[w0,w1,w22,w2,w3,w155],[w12,w0,w1,w4,w2,w155],[w353,w0,w1,w4,w2,w3],[w9,w0,w1,w2,w155],[w0,w1,w22,w2,w91,w3],[w0,w1,w4,w2,w286,w3],[w0,w1,w4,w2,w91,w31],[w12,w0,w1,w4,w2,w91],[w9,w0,w1,w2,w91,w3],[w9,w0,w1,w2,w91],[w46,w0,w1,w37,w2,w3],[w46,w0,w1,w22,w8,w3],[w0,w1,w4,w2,w487,w3],[w46,w0,w1,w4,w8,w31],[w46,w0,w1,w4,w101,w3],[w358,w0,w1,w4,w2,w3],[w46,w12,w0,w1,w4,w8],[w46,w9,w0,w1,w8,w3],[w124,w0,w1,w37,w2,w3],[w0,w1,w475,w2,w3],[w102,w0,w1,w37,w2,w3],[w390,w0,w1,w37,w2,w3],[w317,w0,w1,w37,w2,w3],[w0,w1,w471,w37,w2,w3],[w0,w1,w37,w2,w496,w3],[w315,w0,w1,w37,w2,w3],[w319,w0,w1,w37,w2,w3],[w0,w1,w37,w8,w2,w3],[w0,w1,w37,w2,w3,w58],[w16,w0,w1,w37,w2,w3],[w23,w0,w1,w37,w2,w3],[w1,w22,w8,w2,w27,w3],[w38,w1,w22,w8,w2,w3],[w38,w1,w22,w2,w3],[w0,w22,w8,w2,w39,w3],[w0,w22,w2,w39,w3],[w16,w0,w1,w22,w8,w3],[w0,w1,w22,w8,w3,w58],[w87,w1,w22,w2,w3],[w0,w1,w478,w2,w3],[w16,w0,w1,w276,w2,w3],[w0,w1,w276,w2,w3],[w16,w23,w0,w1,w22,w3],[w38,w84,w1,w8,w2,w3],[w16,w84,w0,w1,w8,w3],[w1,w4,w8,w27,w212,w3],[w227,w0,w1,w4,w8,w3],[w1,w4,w2,w285,w494,w3],[w24,w0,w4,w2,w39,w3],[w60,w251,w1,w4,w2,w3],[w60,w240,w1,w4,w2,w3],[w60,w0,w4,w2,w39,w3],[w60,w0,w55,w1,w4,w3],[w60,w0,w1,w15,w2,w3],[w24,w0,w62,w4,w2,w3],[w0,w1,w56,w15,w2,w3],[w24,w0,w1,w15,w8,w3],[w24,w1,w4,w8,w27,w3],[w38,w24,w1,w4,w8,w3],[w24,w0,w4,w8,w39,w3],[w118,w12,w0,w2,w3,w31],[w12,w0,w4,w8,w2,w31],[w0,w1,w15,w8,w2,w31],[w0,w1,w15,w101,w2,w3],[w0,w1,w202,w8,w2,w31],[w0,w1,w202,w101,w2,w3],[w38,w1,w4,w2,w3,w31],[w1,w4,w8,w2,w27,w31],[w38,w1,w4,w8,w2,w31],[w226,w1,w4,w2,w3,w31],[w1,w4,w101,w2,w489,w3],[w226,w1,w4,w101,w2,w3],[w12,w0,w1,w4,w484,w3],[w12,w0,w1,w438,w4,w3],[w12,w0,w52,w2,w3],[w118,w60,w0,w1,w2,w3],[w118,w0,w55,w1,w2,w3],[w118,w12,w0,w1,w8,w2],[w16,w118,w12,w0,w1,w2],[w12,w240,w1,w4,w2,w3],[w12,w0,w4,w2,w39,w3],[w60,w0,w1,w4,w210,w3],[w12,w242,w1,w4,w2,w3],[w12,w0,w1,w4,w8,w210],[w12,w0,w260,w4,w2,w3],[w222,w0,w55,w1,w4,w3],[w12,w0,w55,w1,w4,w8],[w0,w55,w1,w4,w92,w3],[w79,w0,w55,w1,w4,w3],[w347,w0,w55,w1,w2,w3],[w0,w55,w1,w15,w2,w3],[w0,w55,w1,w4,w8,w3],[w23,w0,w55,w1,w4,w3],[w12,w0,w1,w15,w8,w2],[w16,w12,w0,w1,w15,w2],[w38,w12,w1,w4,w2,w3],[w12,w0,w1,w4,w8,w58],[w16,w12,w0,w1,w4,w8],[w12,w1,w4,w8,w2,w27],[w38,w12,w1,w4,w8,w2],[w12,w0,w4,w8,w2,w39],[w12,w87,w1,w4,w2,w3],[w16,w12,w0,w1,w90,w2],[w0,w1,w274,w52,w2,w3],[w229,w0,w1,w52,w2,w3],[w0,w1,w52,w8,w2,w3],[w16,w0,w1,w52,w2,w3],[w38,w1,w15,w8,w2,w3],[w0,w1,w15,w2,w39,w3],[w0,w1,w62,w15,w2,w3],[w0,w1,w271,w2,w3],[w9,w1,w8,w2,w27,w3],[w38,w9,w1,w8,w2,w3],[w38,w9,w1,w2,w3],[w9,w87,w1,w2,w3],[w1,w4,w2,w27,w39,w3],[w60,w1,w4,w2,w27,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5_0 : LevelN true s28_T 5 s28_d_5_0 := levelStep_fast (nl := 50) (nx := s28_x_4) (decHints s28_P 408 [920618786899931137,3330065238439377568,3682591759587619584,14479883898008481840,18148342965458572831,8055777325663511153,1946031884226842077,13835541977772202769,10333126398917618690,5904434335845691677,18253318812802562816,18243749003432894479,482181070508310799,1108784993420825520,266325232102626226,4567695019376065325,1159231968633754550,15416420855959982881,1366757530104739135,12957490490583493563,10050932774962054331,2865713484789769867,10093327691704039711,6396153624201095836,13020210763999089066,1010512075427529252,10030085987791542031,13150778876565197026,1613333457405341955,14823062778639426897,16568790563261766442,17657224016705575439,13982567512022331296,4276361380966600954,15956804687657551059,3292941645215764321,13695232128119803884,3679964105203888925,9507352735886959407,3702861847714817595,2458572441122063]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5_1 : List (List Nat) := [[w140,w1,w4,w8,w2,w3],[w1,w150,w4,w8,w2,w3],[w38,w1,w4,w2,w39,w3],[w38,w60,w1,w4,w2,w3],[w16,w38,w1,w4,w8,w3],[w1,w150,w4,w2,w3],[w1,w4,w2,w39,w287,w3],[w221,w1,w4,w2,w39,w3],[w0,w1,w62,w4,w8,w3],[w87,w1,w4,w8,w3],[w234,w0,w1,w4,w8,w3],[w138,w0,w1,w4,w8,w3],[w138,w0,w1,w4,w3],[w1,w454,w4,w2,w3],[w0,w1,w62,w90,w2,w3],[w232,w0,w1,w62,w2,w3],[w23,w0,w1,w62,w4,w3],[w16,w0,w1,w277,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5_1 : LevelN true s28_T 5 s28_d_5_1 := levelStep_fast (nl := 50) (nx := s28_x_4) (decHints s28_P 73 [629131211619442432,12745217164876838321,17294377959661371496,3858462283103596977,13849413486072836941,2576906587545285465,21150977749689281]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5 : List (List Nat) := (s28_d_5_0 ++ s28_d_5_1)
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := (LevelN_append s28_l_5_0 s28_l_5_1)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 168 = s28_d_5.length := by decide +kernel
def s28_d_6 : List (List Nat) := [[w1,w49,w4,w8,w2,w3],[w1,w49,w4,w2,w3,w58],[w16,w1,w49,w4,w2,w3],[w23,w1,w49,w4,w2,w3],[w0,w1,w4,w2,w3,w291],[w0,w1,w89,w4,w2,w3],[w20,w1,w4,w2,w3,w291],[w20,w1,w89,w4,w2,w3],[w20,w1,w15,w2,w3],[w20,w1,w4,w8,w2,w3],[w16,w20,w1,w4,w2,w3],[w0,w1,w44,w4,w2,w3],[w0,w1,w4,w2,w3,w214],[w144,w0,w1,w4,w2,w3],[w11,w0,w1,w22,w2,w3],[w11,w0,w1,w4,w2,w3,w31],[w12,w11,w0,w1,w4,w2,w3],[w9,w11,w0,w1,w2,w3],[w11,w0,w1,w4,w8,w3],[w0,w1,w259,w4,w2,w3],[w0,w1,w4,w2,w3,w155],[w0,w1,w4,w2,w91,w3],[w46,w0,w1,w22,w2,w3],[w46,w0,w1,w4,w2,w3,w31],[w46,w12,w0,w1,w4,w2,w3],[w46,w9,w0,w1,w2,w3],[w46,w0,w1,w4,w8,w3],[w0,w1,w452,w4,w2,w3],[w124,w0,w1,w22,w2,w3],[w12,w124,w0,w1,w4,w2,w3],[w9,w124,w0,w1,w2,w3],[w0,w1,w430,w4,w2,w3],[w102,w0,w1,w22,w2,w3],[w102,w12,w0,w1,w4,w2,w3],[w102,w9,w0,w1,w2,w3],[w0,w1,w37,w2,w3],[w0,w1,w22,w8,w2,w3],[w0,w1,w22,w2,w3,w58],[w16,w0,w1,w22,w2,w3],[w23,w0,w1,w22,w2,w3],[w84,w0,w1,w8,w2,w3],[w16,w84,w0,w1,w2,w3],[w0,w1,w4,w8,w212,w3],[w0,w1,w4,w2,w285,w3],[w306,w0,w1,w4,w2,w3],[w60,w24,w0,w1,w4,w2,w3],[w60,w0,w1,w4,w2,w3],[w0,w1,w4,w2,w3,w505],[w215,w24,w0,w1,w4,w2,w3],[w215,w0,w1,w4,w2,w3],[w0,w1,w56,w4,w2,w3],[w24,w0,w1,w15,w2,w3],[w24,w0,w1,w4,w8,w2,w3],[w24,w0,w1,w4,w8,w3],[w16,w24,w0,w1,w4,w2,w3],[w23,w24,w0,w1,w4,w3],[w12,w0,w4,w2,w3,w31],[w0,w1,w15,w2,w3,w31],[w0,w1,w202,w2,w3,w31],[w0,w1,w4,w8,w2,w3,w31],[w0,w1,w4,w8,w2,w31],[w16,w0,w1,w4,w2,w31],[w23,w0,w1,w4,w2,w3,w31],[w0,w1,w4,w101,w2,w3,w31],[w0,w1,w4,w101,w2,w3],[w316,w0,w1,w4,w2,w3,w31],[w342,w12,w0,w1,w4,w2,w3],[w12,w384,w0,w1,w4,w2,w3],[w118,w12,w0,w1,w2,w3],[w60,w12,w0,w1,w4,w2,w3],[w12,w0,w1,w4,w2,w210,w3],[w222,w12,w0,w1,w4,w2,w3],[w12,w0,w55,w1,w4,w2,w3],[w0,w55,w1,w4,w2,w3],[w12,w0,w1,w15,w2,w3],[w12,w0,w1,w4,w8,w2,w3],[w12,w0,w1,w4,w8,w2],[w12,w0,w1,w4,w2,w3,w58],[w16,w12,w0,w1,w4,w2,w3],[w16,w12,w0,w1,w4,w2],[w23,w12,w0,w1,w4,w2,w3],[w0,w1,w52,w2,w3],[w0,w1,w15,w8,w2,w3],[w16,w0,w1,w15,w2,w3],[w9,w0,w1,w8,w2,w3],[w9,w0,w1,w2,w3,w58],[w16,w9,w0,w1,w2,w3],[w23,w9,w0,w1,w2,w3],[w1,w4,w8,w2,w27,w3],[w38,w1,w4,w8,w2,w3],[w38,w1,w4,w2,w3],[w0,w1,w4,w8,w2,w39,w3],[w0,w1,w4,w2,w39,w3],[w60,w0,w1,w4,w8,w2,w3],[w16,w0,w1,w4,w8,w2,w3],[w16,w0,w1,w4,w8,w3],[w16,w0,w1,w4,w2,w3],[w0,w1,w4,w8,w3,w58],[w87,w1,w4,w2,w3],[w234,w0,w1,w4,w2,w3],[w16,w0,w1,w62,w4,w2,w3],[w0,w1,w62,w4,w2,w3],[w16,w0,w1,w129,w2,w3],[w16,w0,w1,w90,w2,w3],[w0,w1,w4,w8,w2,w3],[w16,w23,w0,w1,w4,w3],[w0,w1,w260,w4,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 168) (nx := s28_x_5) (decHints s28_P 2415 [1563130801024174080,12831342158441925723,5377544464963416758,1382887661734214144,3747872313169805328,16298862485248924683,806338611321704752,4895430664703181027,4584851339802054688,216228917465943812,1448806344415904558,2247334839255642900,1967511946393243143,16146004027263685632,122406546511839075,1275035422398098971,1972028881089180178,1951206529244725680,5626473007662899486,1576855936971118054,17296087368907866686,16719693092900367745,877639813824647696,15051675454082335456,13970359571538034960,2000408283067761842,15473243145333924320,16146003902184031855,3468047373156159729,3774811700984677120,3468652564448502772,1449442149006389472,7002831356988096802,7421294899011530998,1366329432036484676,12369996289508513377,5832214645986472975,15717281851473834256,12333323088039055361,7688230679513620834,7012410365907788050,97671958384925121,1010407549153837838,16184929411989716315,11592455853959209120,6985991347524210693,3855350524751708085,1877778065228313772,13033472160594792979,12749696810912263685,2399786339508825925,1539683583700034849,6345379596562941348,17724779870536735503,17307545519489284914,2233787570707300739,4394123543185854219,6129722328354021298,18114006553749332211,379135927720665595,1562755325025612016,3410286865510587136,16155221186312343044,4692189107629466608,12837024908099072788,6980973108070929763,12754476788916351201,1373945026914948147,1015105286395274802,440791579532832787,17380235813211642638,7210616909016916482,1019612743071785007,6980951011562353590,2428484937835766038,212253083620675676,4252231538664756003,11814034797605511393,12911744544470155195,2455072808355189499,15276033756417195553,10250072871564144866,15065930877197611368,9526505535132004595,18354190683988504196,12272625244248017681,11841182869300203350,5910681062056588572,1253420296282526290,8002382776870046534,795823772225830065,18210639120580676437,6078247687480628497,2185688011325668130,2415567607726597114,12895519534240412961,6255755348284893974,1590141076291022126,5814680851311539297,14046868960635128651,5704750661993070816,16147461910642765318,3121577355547002241,1247745797987715552,5815080261529907936,12253119142331211827,9376213588905133296,2242382087281644065,4224711805865964212,11687423856115466314,16282780053157396707,16298820827502753874,2175485670355833136,2455000574862561450,1633253763351576641,17524666281252431201,3784680590386848420,5207533691253480100,9855278203606874691,3459536573090288884,4656901806945859652,3421422490339106944,2613015922599912495,9020185737942872370,16290385297323262963,3739380857629192754,16956817671642362405,15546811867908473658,3652770368667797637,5192144815129823907,9439578018540618752,9421054499213048664,6845813317437547268,16719622962991460610,306301034504000016,3887471809026098227,7615608642451125359,16304704503153017403,8022413912688693600,607835257264090662,8010591995393183643,716266503300002297,9682599228663291035,3599702590225319861,1157643841321053039,1166625997682838283,181022568871944779,17635374085026220832,16289838942791823221,17708966097641021201,6440013266091565637,18406101132928616491,17436353547853939285,12029692957141956684,14465983150302195456,860733883606313091,11957721782350295493,17634230530291280395,4103329563069819633,9232412268707940083,2585601581623289439,11476849577813729772,7490990260186903892,1619033168389588661,6061608150016456043,12746630748207308335,9161184987189236530,17492230901146661433,16335489210790131047,7111946128361333025,17996903065418053617,3687932572885281602,14074256473879425253,1377678396485173041,5900648874245239315,1023077029532340533,3696063538695310923,3627564154906284597,13237583115137526611,7778828520678317271,13041350336420216603,12784330104968224603,12889358998745494966,97672340639516085,10343388425757852912,13131196336986410754,13110788537458849779,16579147075741675744,16210417409323638272,1801298143023672929,2881546343902670939,11457608187516060418,10173366040384995594,3136741824968753695,12060393902371242760,217627994865856655,17513428988829916990,4468484658577874869,16154714289793544370,3521830510933356592,17535379777122263088,17346161385029562533,5716701855620137816,2162712105803845204,11952616018376209237,2162047375585107984,987751769881322290,14264746422618293391,3512175159635430195,1386579880454590480,2882315932815909451,16391128330035261952,12746078861236849441,3827554677978510516,5991252824450871571,2176504389461659875,9392325198424705077,16155173967224537218,1024444671904985138,16185993535814840544,1306437491331324502,529759642080]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_x_6 := toC16 s28_d_6
theorem s28_n_6 : 107 = s28_d_6.length := by decide +kernel
def s28_d_7 : List (List Nat) := [[w1,w49,w4,w2,w3],[w20,w0,w1,w4,w2,w3],[w20,w1,w4,w2,w3],[w11,w0,w1,w4,w2,w3],[w46,w0,w1,w4,w2,w3],[w124,w0,w1,w4,w2,w3],[w102,w0,w1,w4,w2,w3],[w0,w1,w22,w2,w3],[w84,w0,w1,w2,w3],[w0,w1,w4,w2,w212,w3],[w24,w0,w1,w4,w2,w3],[w0,w1,w4,w2,w3,w31],[w12,w0,w1,w4,w2,w3],[w0,w1,w15,w2,w3],[w9,w0,w1,w2,w3],[w0,w1,w4,w8,w2,w3],[w0,w1,w4,w2,w3,w58],[w16,w0,w1,w4,w2,w3],[w23,w0,w1,w4,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := levelStep_fast (nl := 107) (nx := s28_x_6) (decHints s28_P 855 [14754476386760410948,16815900538051518966,16821490966738864368,16651793846523284944,16686091228954027792,8367127829638576016,5749386504960053780,9363583008409452990,4677283520338923216,18234671168207353313,8723042974800777703,18141027125028655390,202698227942538256,1445257730252576542,3390813866539673438,1259159037844987505,4441692320417321743,10923232439850563297,65687109810855828,10801764854116319465,2590097611887153527,10923232448550636595,1304089046407319444,8616765978161768766,8138306787523255921,16249254856980562145,1302121814039595718,1661575508289064975,1089353305045722142,16232065700786581754,17675887771018977574,1193472141446497744,3315181507636511200,64209439523147265,1085101442058817039,16290153445802711582,2234342169704981522,16149943715554632651,10383817419066066,17321681166304358178,3535077372018815139,16015134737727108111,16340170928760835103,15272236373531123474,4603797226558535471,1508956565149593663,5485173398577027504,17712972983977456882,7944753293249802402,17994354085447455202,3323908046788533120,3417584492462613839,18221894075069457660,3188307945618203090,2708059227305153871,17369857237922488609,6782891740414144800,14245134059984515615,6557329409319640844,1565933131549222129,13068044997348033232,5747987875793445118,4543585602673767565,18239445655363281657,5766066237053015474,9028628730828522741,2163932072428568639,1215990474856194156,3720501119446635792,5899984824573116525,144412060527304494,3521819263165001730,4337352395310760241,17663999714320798731,17518442209665093942,3473084760228548705,3325978837449909,7276743016280275519,14132237578114781189,72354476658132948,1009370383411081006,6191901656005684737,10590975329437637647,4471545763828102394,863]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_x_7 := toC16 s28_d_7
theorem s28_n_7 : 19 = s28_d_7.length := rfl
def s28_d_8 : List (List Nat) := [[w0,w1,w4,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_8 : LevelN true s28_T 8 s28_d_8 := levelStep_fast (nl := 19) (nx := s28_x_7) (decHints s28_P 46 [8779641330896522356,11333287012530780124,14190077300015944956,18270432494871186752,1089045308133707165,722]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 9 := lowSearch s28_B s28_l_8 (by decide +kernel)

def s29_T : Nat := 544935185671520170
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,21,23),(2,16,20),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (1085102592571150095,6,[0,3,4,1],false) := mkSlice (w := 0) s29_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s29_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (868082074056920076,5,[0,3,4],false) := mkSlice (w := 2) s29_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (3689348814741910323,4,[0,3,4,2],false) := mkSlice (w := 0) s29_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s29_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (14355442858917939,3,[0,4,2],false) := mkSlice (w := 0) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (1229782938247303441,3,[3,4,2],false) := mkSlice (w := 0) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_7 : SliceProp true s29_R s29_T (4919131752989213764,3,[3,4,2],false) := mkSlice (w := 2) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_8 : SliceProp true s29_R s29_T (12297641735351828480,3,[3,2,1],true) := mkSlice (w := 17) s29_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_9 : SliceProp true s29_R s29_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_10 : SliceProp true s29_R s29_T (14757170082422194176,3,[3,2,0],true) := mkSlice (w := 18) s29_B s7_B s7_L (by decide +kernel)
def s29_Z : List SliceD := [(1085102592571150095,6,[0,3,4,1],false),(14757395258967641292,6,[0,2,3,4],false),(868082074056920076,5,[0,3,4],false),(3689348814741910323,4,[0,3,4,2],false),(17361641481138401520,4,[0,1,3,4],false),(14355442858917939,3,[0,4,2],false),(1229782938247303441,3,[3,4,2],false),(4919131752989213764,3,[3,4,2],false),(12297641735351828480,3,[3,2,1],true),(13889313184910721216,3,[0,3,4],false),(14757170082422194176,3,[3,2,0],true)]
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
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(1,[(0,2,3)]),(0,[(0,1,2)]),(0,[(3,1,2)]),(1,[(3,2,3)]),(0,[(0,0,3),(2,2,4)]),(1,[(3,0,3)]),(0,[(2,0,1),(0,0,3)]),(0,[(1,0,2),(0,0,3)]),(0,[(3,1,2),(0,2,3)]),(1,[(3,1,3),(0,2,3)]),(1,[(3,0,3),(1,2,4)]),(1,[(3,0,3),(2,2,4)]),(2,[(3,0,2),(2,1,3)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,23,24,25,26],[0,2,4,6,20,21,22,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,8,32,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,8388608,16777216,33554432,67108864]
def s29_QM : List Nat := [1,4,16,64,1048576,2097152,4194304,134217728,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 27 27 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[8,5,2,1,6,4,0,27,28,30,36,29,35,38,41,3],[31,32,33,34,37,39,7,10,16,40,42,13,14,17,18,19],[26,43,44,57,58,62,63,9,11,12,15,20,21,22,23,24],[25,45,46,47,48,49,50,51,52,53,54,55,56,59,60,61],[64,65,66,67,68,69]]
def s29_d_2 : List (List Nat) := [[w0,w173,w154]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_2 : LevelN true s29_T 2 s29_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 1) rfl rfl (by decide +kernel)
def s29_x_2 := toC16 s29_d_2
theorem s29_n_2 : 1 = s29_d_2.length := rfl
def s29_d_3 : List (List Nat) := [[w0,w174,w154,w3],[w96,w0,w173,w2],[w14,w173,w2,w34],[w184,w0,w154,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 1) (nx := s29_x_2) (decHints s29_P 4 [482423]) s29_cfg s29_l_2 s29_n_2 rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 4 = s29_d_3.length := rfl
def s29_d_4 : List (List Nat) := [[w96,w0,w174,w2,w3],[w14,w174,w2,w3,w34],[w14,w0,w173,w2,w3],[w184,w14,w0,w2,w3],[w14,w0,w4,w154,w3],[w184,w96,w0,w2,w3],[w96,w0,w4,w154,w3],[w96,w381,w0,w4,w3],[w46,w96,w4,w2,w3],[w46,w9,w14,w2,w3],[w228,w14,w4,w2,w3],[w14,w4,w2,w177,w3],[w14,w4,w177,w3],[w14,w388,w0,w2,w3],[w9,w14,w97,w2,w3],[w0,w1,w15,w2,w91],[w325,w9,w1,w2,w3],[w185,w9,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 4) (nx := s29_x_3) (decHints s29_P 21 [10725828867945183346,37247097265245]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 18 = s29_d_4.length := rfl
def s29_d_5 : List (List Nat) := [[w14,w0,w174,w2,w3],[w191,w0,w4,w2,w3],[w96,w14,w0,w4,w2,w3],[w96,w0,w4,w2,w3],[w14,w4,w2,w92,w3],[w46,w14,w4,w2,w3],[w14,w4,w2,w3,w34],[w102,w14,w4,w2,w3],[w9,w14,w0,w2,w3],[w23,w14,w0,w4,w2,w3],[w144,w0,w1,w4,w2,w3],[w9,w11,w0,w1,w2,w3],[w0,w167,w4,w2,w3],[w0,w1,w4,w2,w91,w3],[w46,w47,w1,w4,w2,w3],[w46,w9,w0,w1,w2,w3],[w386,w0,w4,w2,w3],[w0,w111,w4,w2,w3],[w95,w0,w1,w2,w3],[w228,w0,w1,w4,w2,w3],[w0,w427,w4,w2,w3],[w0,w1,w462,w2,w3],[w0,w1,w4,w2,w177,w3],[w0,w1,w4,w177,w3],[w0,w1,w4,w480,w3],[w385,w0,w4,w2,w3],[w0,w1,w4,w2,w281,w3],[w0,w1,w4,w281,w3],[w192,w0,w1,w4,w3],[w78,w0,w4,w2,w3],[w9,w0,w6,w2,w3],[w23,w0,w6,w4,w2,w3],[w9,w97,w0,w1,w2,w3],[w9,w0,w1,w2,w208,w3],[w9,w0,w1,w112,w2,w3],[w9,w0,w1,w8,w2,w3],[w23,w9,w0,w1,w2,w3],[w0,w197,w4,w2,w3],[w160,w0,w1,w2,w3],[w245,w1,w4,w2,w3],[w397,w1,w4,w2,w3],[w0,w110,w4,w2,w3],[w0,w1,w129,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 18) (nx := s29_x_4) (decHints s29_P 160 [1804615315437461793,1565319926468578832,13165079461391242183,3319174778618648759,12889616598471545568,4468907844409794769,16189080762117578907,2571729869742277697,13525963625128386592,16184738598162665743,1215991544750015161,161571309889788128,4430458740494107150,30031289824]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 43 = s29_d_5.length := rfl
def s29_d_6 : List (List Nat) := [[w14,w0,w4,w2,w3],[w11,w0,w1,w4,w2,w3],[w0,w1,w4,w2,w92,w3],[w46,w0,w1,w4,w2,w3],[w79,w0,w1,w4,w2,w3],[w124,w0,w1,w4,w2,w3],[w0,w1,w4,w2,w3,w34],[w102,w0,w1,w4,w2,w3],[w47,w0,w1,w4,w2,w3],[w0,w6,w4,w2,w3],[w9,w0,w1,w2,w3],[w0,w1,w4,w8,w2,w3],[w0,w1,w4,w2,w3,w58],[w16,w0,w1,w4,w2,w3],[w23,w0,w1,w4,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 43) (nx := s29_x_5) (decHints s29_P 430 [12775327517912473827,5021533249306144900,1976553067963744619,16222337575149477889,13676220273435193600,1157684593368826114,217038832225484814,3678900898987573280,7716050447898920225,14678422235867515924,362189026620215216,36431222056812802,16160006453690638387,216309127965031606,14988380903110090755,11335569955836083719,923520213238948352,995577214857163790,4239784999387653,2310614924404996910,2166814242999636000,111499284295323875,3527759014744054208,193692174651638005,12403476925801226491,3319399491152493568,2139492040941130012,1081146260835926272,17316342774854852613,16172694408960803168,40797379502309616,77651978489995509,2689231861510832446,14822131150147424512,4123]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_x_6 := toC16 s29_d_6
theorem s29_n_6 : 15 = s29_d_6.length := rfl
def s29_d_7 : List (List Nat) := [[w0,w1,w4,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := levelStep_fast (nl := 15) (nx := s29_x_6) (decHints s29_P 26 [7735935905397072755,7953888722827316091,257356934043]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 8 := lowSearch s29_B s29_l_7 (by decide +kernel)

def s30_T : Nat := 549720217327042464
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,25,27),(2,1,5),(3,0,8),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s30_B s13_B s13_L (by decide +kernel)
def s30_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[5,7,8,9,10,11,12,13,14,15,21,23,24,25,26],[0,1,2,3,4,6,16,17,18,19,20,22,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [32,128,256,512,1024,2048,4096,8192,16384,32768,2097152,8388608,16777216,33554432,67108864]
def s30_QM : List Nat := [1,2,4,8,16,64,65536,131072,262144,524288,1048576,4194304,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_6 : List (List Nat) := [[w0,w1,w4,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 1 [8702]) s30_cfg (LevelN_nil true s30_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 7 := lowSearch s30_B s30_l_6 (by decide +kernel)

def s31_T : Nat := 1944142141265214202
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,28,30),(2,0,4),(3,21,29),(4,13,29)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s31_B s19_B s19_L (by decide +kernel)
def s31_Z : List SliceD := [(3689348814741910323,5,[0,2,3,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,4,5,6,7,9,11,12,13,14,15,17,19,20,21,22,23,25,27,28],[0,2,8,10,16,18,24,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,8,16,32,64,128,512,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,33554432,134217728,268435456]
def s31_QM : List Nat := [1,4,256,1024,65536,262144,16777216,67108864,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_5 : List (List Nat) := [[w0,w1,w4,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 1 [254]) s31_cfg (LevelN_nil true s31_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)

def s32_T : Nat := 4538782883824598780
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,14,30)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s32_B s20_B s20_L (by decide +kernel)
def s32_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[2,3,4,5,6,7,9,10,11,12,13,14,15,18,19,20,21,22,23,25,26,27,28,29],[0,1,8,16,17,24,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,262144,524288,1048576,2097152,4194304,8388608,33554432,67108864,134217728,268435456,536870912]
def s32_QM : List Nat := [1,2,256,65536,131072,16777216,1073741824,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 255 24 8 256 (ofL [72340172838076673,4521260802379792,72340172838076673,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_6 : List (List Nat) := [[w0,w1,w4,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 1 [9214]) s32_cfg (LevelN_nil true s32_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 7 := lowSearch s32_B s32_l_6 (by decide +kernel)

def s33_T : Nat := 12304054911800232128
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s33_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s33_B s23_B s23_L (by decide +kernel)
def s33_Z : List SliceD := [(14757395258967641292,4,[0,2,3,4],false),(18374966859414961920,4,[0,1,2,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_1
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[6,7,11,14,15,22,23,25,27,29,31],[0,1,2,3,4,5,8,9,10,12,13,16,17,18,19,20,21,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [64,128,2048,16384,32768,4194304,8388608,33554432,134217728,536870912,2147483648]
def s33_QM : List Nat := [1,2,4,8,16,32,256,512,1024,4096,8192,65536,131072,262144,524288,1048576,2097152,16777216,67108864,268435456,1073741824]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 2 2 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[1,0]]
def s33_d_5 : List (List Nat) := [[w0,w1,w4,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 6 [4352]) s33_cfg (LevelN_nil true s33_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 6 := lowSearch s33_B s33_l_5 (by decide +kernel)

def stop_T : Nat := 3746853599209877068
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,1,9),(4,14,30),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (17361641481138401520,9,[5,4,0,3,1],false) := mkSlice (w := 4) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18446462603027742720,9,[0,5,2,3,1],false) := mkSlice (w := 16) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (12297829382473034410,8,[5,4,2,3,1],false) := mkSlice (w := 1) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18374966859414961920,8,[0,5,2,4,1],false) := mkSlice (w := 8) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (4294967295,7,[3,4,0,1,2],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (1085102592571150095,7,[0,1,5,3,4],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (6148914691236517205,6,[5,2,1,4,3],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (14757395258967641292,6,[3,2,0,4,5],true) := mkSlice (w := 2) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (4042322160,6,[3,4,0,1],false) := mkSlice (w := 4) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (4294901760,6,[0,3,1,2],false) := mkSlice (w := 16) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (723401728380766730,6,[5,3,1,4],false) := mkSlice (w := 1) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (4278255360,5,[0,4,1,2],false) := mkSlice (w := 8) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (361700864190383365,5,[1,5,3,4],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (6124988953138320640,5,[5,2,1,4],false) := mkSlice (w := 8) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (6148820867675914240,5,[5,2,1,3],false) := mkSlice (w := 16) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (4042260480,5,[3,0,1],false) := mkSlice (w := 20) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (723390690314813440,5,[1,3,5],false) := mkSlice (w := 17) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (1095216660735,4,[5,1,0,2],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (47851476196393130,4,[5,4,1,2],false) := mkSlice (w := 1) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (67555025218437360,4,[5,4,1,0],false) := mkSlice (w := 4) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (5787213827046133840,4,[5,1,3,4],false) := mkSlice (w := 4) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (11574427654092267680,4,[5,4,3,1],false) := mkSlice (w := 5) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (14699973487531969536,4,[4,2,0,5],true) := mkSlice (w := 10) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (17361641477096079360,4,[1,3,0,4],true) := mkSlice (w := 36) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (61680,4,[3,1,0],false) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (65280,4,[0,1,2],false) := mkSlice (w := 8) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (4026593280,4,[0,4,1],false) := mkSlice (w := 12) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (263882790727680,4,[5,0,1],false) := mkSlice (w := 12) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (360293467831665920,4,[5,1,4],false) := mkSlice (w := 8) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (361695345157406720,4,[5,1,3],false) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (1080863910820577280,4,[0,1,5],false) := mkSlice (w := 24) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (6124895494649937920,4,[5,2,1],false) := mkSlice (w := 24) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (43690,3,[3,1,2],false) := mkSlice (w := 1) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (2863267840,3,[3,1,2],false) := mkSlice (w := 17) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (4278190080,3,[0,1,2],false) := mkSlice (w := 24) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (730144440490,3,[5,1,2],false) := mkSlice (w := 1) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (1030792151280,3,[5,1,0],false) := mkSlice (w := 4) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (9838113388281462784,3,[3,2,5],true) := mkSlice (w := 19) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (9838263503687778304,3,[3,2,4],true) := mkSlice (w := 35) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (13889313181676863488,3,[3,0,4],true) := mkSlice (w := 38) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (1085086035472220160,6,[0,5,1,3],false) := mkSlice (w := 16) stop_B s17_B s17_L (by decide +kernel)
def stop_Z : List SliceD := [(17361641481138401520,9,[5,4,0,3,1],false),(18446462603027742720,9,[0,5,2,3,1],false),(12297829382473034410,8,[5,4,2,3,1],false),(18374966859414961920,8,[0,5,2,4,1],false),(4294967295,7,[3,4,0,1,2],false),(1085102592571150095,7,[0,1,5,3,4],false),(6148914691236517205,6,[5,2,1,4,3],false),(14757395258967641292,6,[3,2,0,4,5],true),(4042322160,6,[3,4,0,1],false),(4294901760,6,[0,3,1,2],false),(723401728380766730,6,[5,3,1,4],false),(4278255360,5,[0,4,1,2],false),(361700864190383365,5,[1,5,3,4],false),(6124988953138320640,5,[5,2,1,4],false),(6148820867675914240,5,[5,2,1,3],false),(4042260480,5,[3,0,1],false),(723390690314813440,5,[1,3,5],false),(1095216660735,4,[5,1,0,2],false),(47851476196393130,4,[5,4,1,2],false),(67555025218437360,4,[5,4,1,0],false),(5787213827046133840,4,[5,1,3,4],false),(11574427654092267680,4,[5,4,3,1],false),(14699973487531969536,4,[4,2,0,5],true),(17361641477096079360,4,[1,3,0,4],true),(61680,4,[3,1,0],false),(65280,4,[0,1,2],false),(4026593280,4,[0,4,1],false),(263882790727680,4,[5,0,1],false),(360293467831665920,4,[5,1,4],false),(361695345157406720,4,[5,1,3],false),(1080863910820577280,4,[0,1,5],false),(6124895494649937920,4,[5,2,1],false),(43690,3,[3,1,2],false),(2863267840,3,[3,1,2],false),(4278190080,3,[0,1,2],false),(730144440490,3,[5,1,2],false),(1030792151280,3,[5,1,0],false),(9838113388281462784,3,[3,2,5],true),(9838263503687778304,3,[3,2,4],true),(13889313181676863488,3,[3,0,4],true),(1085086035472220160,6,[0,5,1,3],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(1,[(0,0,4)]),(0,[(0,2,4)]),(0,[(2,2,4)]),(1,[(2,0,4)]),(1,[(0,0,3)]),(0,[(0,2,3)]),(1,[(2,0,1)]),(0,[(3,0,2)]),(3,[(0,2,4)]),(1,[(0,2,4)]),(2,[(0,3,4)]),(0,[(0,3,4)]),(1,[(0,3,4)]),(2,[(2,3,4)]),(0,[(2,3,4)]),(1,[(2,3,4)]),(2,[(0,1,4)]),(0,[(0,1,4)]),(3,[(0,3,4)]),(2,[(0,0,4)]),(0,[(3,0,4)]),(2,[(1,0,4)]),(0,[(1,0,4)]),(3,[(1,1,4)]),(1,[(1,1,4)]),(2,[(3,0,4)]),(3,[(3,1,4)]),(1,[(3,1,4)]),(2,[(2,0,4)]),(2,[(0,0,3)]),(2,[(3,0,3)]),(1,[(3,1,3)]),(0,[(3,0,3)]),(2,[(3,3,4)]),(4,[(0,2,3)]),(0,[(0,2,4),(0,2,3)]),(0,[(3,0,2),(0,2,4)]),(0,[(0,2,4),(0,3,4)]),(2,[(1,3,4)]),(0,[(0,2,4),(0,1,4)]),(0,[(0,0,4),(0,2,4)]),(0,[(1,0,4),(0,2,4)]),(1,[(0,0,4),(3,1,4)]),(0,[(3,0,4),(0,2,4)]),(0,[(2,0,4),(0,2,4)]),(0,[(0,2,4),(0,0,3)]),(0,[(2,2,4),(2,1,5)]),(0,[(2,2,4),(1,0,5)]),(1,[(2,0,4),(1,1,5)]),(4,[(2,2,3)]),(0,[(1,2,4)]),(0,[(2,2,4),(0,1,4)]),(1,[(2,0,4),(3,1,4)]),(0,[(2,2,4),(0,0,3)]),(0,[(0,2,3),(1,4,5)]),(3,[(1,0,4)]),(0,[(0,2,3),(2,4,5)]),(3,[(3,0,4)]),(2,[(1,0,3)]),(0,[(0,2,3),(1,0,5)]),(3,[(1,0,1)]),(2,[(2,0,3)]),(0,[(0,2,3),(0,3,4)]),(1,[(0,0,3),(0,3,4)]),(0,[(0,2,3),(0,1,4)]),(1,[(0,0,3),(0,1,4)]),(0,[(1,0,4),(0,2,3)]),(1,[(0,0,3),(1,1,4)]),(0,[(3,0,4),(0,2,3)]),(1,[(3,1,4),(0,0,3)]),(1,[(2,1,4),(0,0,3)]),(1,[(2,0,1),(1,4,5)]),(1,[(2,0,1),(2,4,5)]),(2,[(0,0,1)]),(0,[(3,0,2),(2,1,5)]),(0,[(3,0,2),(0,3,4)]),(0,[(3,0,2),(0,1,4)]),(2,[(0,2,4),(0,3,4)]),(1,[(0,2,4),(0,3,4)]),(0,[(1,3,4)]),(1,[(0,2,4),(2,3,4)]),(3,[(0,2,4),(0,3,4)]),(5,[(0,1,2)]),(5,[(1,1,2)]),(1,[(0,2,4),(1,1,4)]),(3,[(0,2,4),(3,1,4)]),(1,[(0,2,4),(3,1,4)]),(5,[(2,1,2)]),(5,[(3,1,2)]),(2,[(0,2,4),(0,0,3)]),(1,[(0,2,4),(3,1,3)]),(0,[(2,3,4),(0,3,4)]),(1,[(2,3,4),(0,3,4)]),(1,[(0,3,4),(0,1,5)]),(0,[(0,3,4),(1,0,5)]),(1,[(0,3,4),(1,1,5)]),(1,[(0,3,4),(3,1,5)]),(0,[(0,3,4),(0,1,4)]),(1,[(0,3,4),(0,1,4)]),(0,[(0,3,4),(1,0,4)]),(1,[(0,3,4),(1,1,4)]),(0,[(3,0,4),(0,3,4)]),(1,[(3,1,4),(0,3,4)]),(0,[(3,0,3),(0,3,4)]),(1,[(3,1,3),(0,3,4)]),(0,[(2,3,4),(2,2,5)]),(1,[(2,3,4),(2,2,5)]),(2,[(2,3,4),(2,1,5)]),(0,[(2,3,4),(2,1,5)]),(0,[(2,3,4),(1,0,5)]),(1,[(2,3,4),(1,1,5)]),(1,[(1,3,4)]),(0,[(2,3,4),(0,1,4)]),(1,[(3,1,4),(2,3,4)]),(0,[(0,1,4),(2,2,5)]),(1,[(3,3,4)]),(2,[(0,1,4),(0,0,5)]),(2,[(0,1,4),(2,0,5)]),(0,[(0,1,4),(1,0,4)]),(0,[(3,0,4),(0,1,4)]),(0,[(3,0,3),(0,1,4)]),(0,[(1,0,4),(0,2,5)]),(1,[(1,1,4),(3,1,4)]),(0,[(3,0,4),(1,0,4)]),(1,[(1,1,4),(0,2,5)]),(0,[(1,0,4),(0,3,5)]),(1,[(1,1,4),(0,3,5)]),(0,[(1,0,4),(0,1,5)]),(2,[(1,0,4),(0,1,5)]),(1,[(3,1,4),(0,0,5)]),(1,[(3,1,4),(2,0,5)]),(0,[(3,0,4),(2,2,5)]),(0,[(3,0,4),(2,3,5)]),(1,[(3,1,4),(2,3,5)]),(2,[(0,1,4),(3,3,4)]),(0,[(0,2,4),(0,2,3),(0,3,4)]),(0,[(0,2,4),(0,2,3),(0,1,4)]),(0,[(0,1,4),(1,0,4),(0,2,4)]),(0,[(3,0,4),(0,1,4),(0,2,4)]),(40,[(1,1,2)]),(8,[(0,2,3)]),(8,[(2,2,3)]),(40,[(3,1,2)]),(1,[(0,3,4),(1,0,4)]),(1,[(3,1,4),(1,0,4)]),(3,[(3,1,4),(1,0,1)]),(15,[(0,0,1)]),(1,[(0,0,3),(0,2,4),(0,3,4)]),(1,[(0,0,3),(0,3,4),(1,1,4)]),(1,[(3,1,4),(0,0,3),(0,3,4)]),(1,[(0,0,3),(1,1,4),(0,3,6)]),(2,[(3,2,4),(0,0,3)]),(15,[(2,0,1)]),(28,[(0,1,2)]),(1,[(0,2,4),(1,1,5)]),(25,[(0,1,2)]),(1,[(0,2,4),(0,3,4),(1,1,4)]),(1,[(3,1,4),(0,2,4),(0,3,4)]),(1,[(3,1,4),(2,3,4),(0,2,4)]),(5,[(0,1,2),(1,1,2)]),(40,[(2,1,2)]),(1,[(3,1,4),(0,3,4),(2,3,5)]),(1,[(0,3,4),(1,3,4)]),(1,[(2,3,4),(3,3,4)]),(8,[(3,2,3)]),(0,[(0,3,4),(3,1,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,6,9,10,11,13,14,18,19,22,25,26,27,29,32,33,34,35,36,37,38,40,41,42,43,44,45,46,48,49,50,51,52,53,54,55,56,57,60,61],[0,1,4,5,7,8,12,15,16,17,20,21,23,24,28,30,31,39,47,58,59,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,64,512,1024,2048,8192,16384,262144,524288,4194304,33554432,67108864,134217728,536870912,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,144115188075855872,1152921504606846976,2305843009213693952]
def stop_QM : List Nat := [1,2,16,32,128,256,4096,32768,65536,131072,1048576,2097152,8388608,16777216,268435456,1073741824,2147483648,549755813888,140737488355328,288230376151711744,576460752303423488,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 206 206 8388607 41 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,1125900041060368,576460821022908416,35184376283136,18014400656965888,1099511758848,562950020530184,288230410511454208,17592188141568,9007200328482944,549755879424,281475010265092,144115205255727104,1048576]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,8796093022207]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[38,25,12,13,7,16,8,14,39,28,37,17,4,27,9,2],[15,3,31,22,26,66,40,29,50,0,32,57,18,51,24,52],[19,48,5,55,56,96,63,43,61,65,30,58,35,73,125,11],[1,54,6,44,126,211,41,64,67,60,74,121,172,173,206,212],[214,118,210,213,216,59,215,217,10,23,42,62,195,207,209,219],[238,241,293,46,89,100,123,135,150,193,218,220,243,277,339,36],[68,69,71,97,117,148,166,167,179,182,208,221,222,233,236,239],[250,274,275,298,304,338,356,45,70,102,127,224,235,240,248,251],[252,253,260,261,273,276,278,279,281,282,285,355,361,362,363,364],[20,49,79,99,106,136,142,223,225,227,237,242,244,249,254,256],[258,265,283,284,286,289,292,297,303,305,314,317,322,323,336,342],[344,348,349,353,360,388,53,78,88,107,111,124,130,134,159,162],[165,168,181,226,229,230,245,246,255,257,259,262,263,264,266,269],[280,287,288,290,291,294,296,300,301,306,311,315,316,318,325,327],[330,331,332,335,337,343,345,347,350,351,354,357,358,359,365,366],[368,370,372,378,382,543,72,86,91,108,137,140,147,164,174,186],[228,231,232,234,247,267,268,270,271,272,299]]
def stop_d_5 : List (List Nat) := [[w14,w43,w10,w4,w3,w5],[w14,w43,w6,w4,w2,w5],[w35,w0,w6,w42,w2,w5],[w218,w0,w1,w4,w8,w5],[w0,w409,w1,w4,w2,w3],[w19,w0,w7,w41,w3,w5],[w19,w0,w7,w73,w2,w5],[w217,w0,w1,w4,w8,w40],[w43,w0,w7,w10,w3,w5],[w48,w0,w7,w6,w2,w5],[w43,w0,w7,w6,w2,w5],[w48,w0,w7,w25,w2,w3],[w61,w166,w68,w1,w4,w5],[w142,w0,w7,w6,w2],[w13,w142,w0,w7,w6,w2],[w345,w142,w0,w6,w1,w2],[w395,w1,w4,w2,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 7 [986737219377]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 17 = stop_d_5.length := rfl
def stop_d_6_0 : List (List Nat) := [[w379,w0,w1,w4,w2,w3,w5],[w0,w410,w1,w4,w2,w3,w5],[w36,w0,w1,w130,w3,w5],[w0,w6,w1,w4,w130,w5],[w14,w11,w10,w6,w1,w4,w5],[w14,w11,w10,w4,w3,w5,w18],[w13,w14,w11,w10,w4,w3,w5],[w14,w11,w67,w6,w1,w4,w5],[w14,w11,w6,w4,w2,w5,w18],[w13,w14,w11,w6,w4,w2,w5],[w14,w11,w1,w4,w51,w3,w5],[w14,w11,w1,w4,w2,w45,w5],[w14,w43,w1,w4,w2,w3,w5],[w14,w108,w1,w4,w2,w3,w5],[w14,w11,w41,w1,w4,w3,w5],[w14,w11,w73,w1,w4,w2,w5],[w14,w68,w1,w4,w2,w5],[w13,w78,w14,w6,w4,w2,w5],[w35,w14,w0,w6,w4,w2,w5],[w189,w14,w41,w1,w4,w3,w5],[w13,w0,w10,w42,w2,w3,w5],[w0,w67,w6,w1,w42,w2,w5],[w0,w99,w6,w1,w42,w2,w5],[w13,w0,w6,w42,w2,w5],[w0,w6,w1,w42,w75,w2,w5],[w0,w1,w42,w26,w2,w3,w5],[w35,w0,w1,w42,w2,w3,w5],[w0,w6,w1,w446,w4,w2,w5],[w0,w6,w1,w451,w4,w2,w5],[w0,w6,w1,w4,w2,w209,w5],[w35,w20,w0,w6,w4,w2,w5],[w86,w1,w4,w2,w209,w3,w5],[w19,w0,w10,w44,w4,w3,w5],[w19,w0,w1,w152,w4,w2,w5],[w190,w0,w44,w4,w2,w3,w5],[w43,w0,w1,w4,w2,w3,w5],[w137,w107,w0,w1,w4,w2,w3],[w48,w0,w1,w4,w2,w3,w5],[w137,w0,w1,w4,w8,w3,w5],[w137,w23,w0,w1,w4,w3,w5],[w0,w1,w44,w4,w8,w93,w5],[w218,w0,w1,w4,w2,w3,w5],[w107,w0,w1,w4,w2,w3,w133],[w19,w0,w10,w4,w3,w5,w40],[w19,w0,w199,w4,w2,w3,w5],[w235,w19,w0,w4,w2,w3,w5],[w19,w0,w265,w4,w2,w3,w5],[w19,w190,w0,w4,w2,w3,w5],[w237,w0,w1,w4,w2,w3,w133],[w19,w0,w1,w4,w2,w497,w5],[w0,w1,w4,w2,w93,w3,w133],[w157,w0,w250,w1,w4,w2,w3],[w19,w0,w7,w6,w1,w2,w5],[w19,w0,w7,w6,w2,w5],[w19,w0,w7,w25,w2,w3,w5],[w53,w19,w0,w7,w2,w3,w5],[w36,w19,w0,w6,w1,w2,w5],[w66,w36,w19,w0,w1,w2,w5],[w19,w0,w1,w4,w2,w45,w5],[w19,w0,w41,w1,w4,w3,w5],[w19,w0,w73,w1,w4,w2,w5],[w0,w1,w4,w2,w3,w506,w5],[w301,w0,w1,w4,w2,w3,w5],[w13,w0,w1,w4,w8,w3,w40],[w0,w1,w4,w8,w93,w40],[w217,w0,w1,w4,w2,w3,w40],[w0,w425,w1,w4,w2,w5],[w11,w0,w7,w10,w6,w1,w5],[w11,w0,w7,w10,w3,w5,w18],[w13,w11,w0,w7,w10,w3,w5],[w11,w0,w7,w67,w6,w1,w5],[w11,w0,w7,w6,w2,w5,w18],[w13,w11,w0,w7,w6,w2,w5],[w11,w0,w7,w25,w2,w3,w18],[w48,w0,w7,w1,w2,w3,w5],[w11,w0,w7,w1,w51,w3,w5],[w11,w0,w7,w1,w2,w45,w5],[w43,w0,w7,w1,w2,w3,w5],[w0,w108,w7,w1,w2,w3,w5],[w11,w0,w7,w41,w1,w3,w5],[w11,w0,w7,w73,w1,w2,w5],[w43,w0,w10,w1,w4,w3,w5],[w0,w108,w10,w1,w4,w3,w5],[w0,w6,w1,w4,w2,w510],[w48,w0,w6,w1,w4,w2,w5],[w43,w0,w6,w1,w4,w2,w5],[w48,w0,w25,w1,w4,w2,w3],[w141,w11,w0,w1,w4,w2,w3],[w48,w0,w1,w63,w2,w3,w5],[w330,w48,w0,w1,w2,w3,w5],[w48,w0,w1,w4,w2,w45,w5],[w308,w48,w0,w1,w4,w2,w5],[w13,w48,w0,w1,w4,w2,w3],[w36,w48,w0,w1,w2,w3,w5],[w66,w48,w0,w1,w4,w2,w5],[w48,w0,w1,w4,w2,w93,w3],[w158,w48,w0,w1,w4,w2,w3],[w11,w98,w1,w4,w51,w3,w5],[w11,w98,w1,w4,w2,w45,w5],[w11,w0,w1,w63,w51,w3,w5],[w11,w0,w1,w63,w2,w45,w5],[w86,w43,w1,w4,w2,w3,w5],[w61,w43,w1,w4,w2,w3,w5],[w54,w43,w1,w4,w2,w3,w5],[w36,w43,w0,w1,w2,w3,w5],[w70,w43,w0,w1,w4,w3,w5],[w66,w43,w0,w1,w4,w2,w5],[w43,w0,w1,w4,w8,w3,w5],[w23,w43,w0,w1,w4,w3,w5],[w13,w0,w108,w1,w4,w2,w3],[w86,w108,w1,w4,w2,w3,w5],[w121,w0,w7,w6,w2,w5],[w0,w109,w1,w4,w82,w5],[w0,w109,w1,w4,w502,w5],[w61,w109,w1,w4,w3,w5],[w54,w109,w1,w4,w3,w5],[w0,w7,w168,w1,w2,w5],[w36,w0,w10,w74,w2,w3,w5],[w216,w36,w0,w1,w2,w5],[w0,w7,w68,w1,w2,w5],[w0,w10,w68,w1,w4,w2,w5],[w0,w1,w433,w4,w2,w5],[w0,w166,w6,w1,w4,w5],[w61,w68,w1,w4,w2,w5],[w0,w166,w68,w1,w4,w2,w5],[w0,w166,w68,w1,w4,w5],[w312,w0,w68,w1,w4,w5],[w36,w0,w68,w1,w2,w5],[w0,w7,w1,w2,w499,w5],[w164,w0,w7,w67,w6,w1,w5],[w13,w0,w7,w10,w2,w3,w83],[w0,w7,w10,w1,w2,w180,w5],[w0,w7,w99,w6,w1,w2,w83],[w13,w0,w7,w6,w2,w83],[w0,w7,w6,w1,w176,w2,w5],[w0,w7,w1,w176,w2,w180,w5],[w239,w7,w6,w1,w2,w5],[w0,w253,w7,w10,w1,w3,w5],[w13,w120,w0,w7,w10,w2,w3],[w13,w120,w0,w7,w6,w2],[w0,w7,w1,w2,w93,w3,w64],[w0,w7,w1,w2,w181,w5],[w0,w7,w10,w1,w26,w3,w5],[w13,w0,w7,w10,w6,w2,w5],[w13,w0,w7,w10,w26,w3,w5],[w13,w0,w7,w56,w2,w5],[w0,w7,w1,w8,w3,w5,w76],[w13,w78,w0,w7,w6,w2,w5],[w187,w7,w6,w1,w2,w5],[w186,w7,w6,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 17) (nx := stop_x_5) (decHints stop_P 379 [220480698971201760,17514250470326516225,13187452349233422369,17339386718996068103,17692971700008726514,17367605959147590642,6163300289520599345,4682297428520280544,3544862439696183568,3322152457914653643,1010777195167840295,1085308137926615066,18090890366722019579,17342550764334149824,1157549212967309120,13905161963103526401,3460369664709107205,590499428490412800,3315544365000595600,3099235069944924203,16177176704157790411,16869950039183461024,8836372643145466608,9779715845772849160,1941608486481760480,12748030974468684449,576647866991259303,13673174050749064462,16178539813005045596,9823758733412073632,588570260660152416,3123279361335156864,13596616521584265998,1607153990611637]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w0,w7,w99,w6,w2,w18],[w13,w0,w7,w6,w2,w182],[w136,w0,w7,w6,w2,w18],[w0,w7,w255,w6,w1,w5],[w13,w162,w0,w7,w6,w2],[w0,w7,w6,w1,w26,w2,w5],[w13,w0,w7,w6,w26,w2,w5],[w35,w0,w7,w6,w1,w2,w5],[w35,w0,w7,w6,w2,w5],[w0,w252,w7,w1,w26,w3,w5],[w66,w0,w7,w1,w26,w2,w5],[w0,w7,w1,w8,w26,w3,w5],[w0,w252,w7,w41,w1,w3,w5],[w380,w0,w7,w41,w1,w3,w5],[w189,w0,w7,w41,w1,w3,w5],[w0,w7,w1,w2,w490,w5],[w360,w0,w1,w4,w2,w3],[w66,w0,w10,w1,w4,w26,w5],[w0,w88,w1,w8,w3,w5,w76],[w142,w0,w6,w1,w4,w2],[w13,w142,w0,w6,w1,w4,w2],[w141,w0,w416,w1,w4,w2,w3],[w0,w1,w63,w26,w2,w3,w5],[w0,w1,w4,w483,w2,w3,w5],[w141,w0,w1,w4,w26,w2,w3],[w35,w0,w1,w4,w130,w3,w5],[w224,w246,w1,w4,w2,w3,w5],[w35,w389,w0,w1,w2,w3,w5],[w35,w394,w0,w1,w4,w3,w5],[w35,w0,w1,w4,w2,w3,w513],[w223,w243,w1,w4,w2,w3,w5],[w35,w0,w1,w266,w2,w3,w5],[w35,w0,w1,w445,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 17) (nx := stop_x_5) (decHints stop_P 101 [12685052047048836538,757414040833367973,16873762606899593376,12249940803396498865,698068601819990107,3107078894181420534,17373204047431699336,13407675281372633859,17383613288548024821,19]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 183 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w14,w1,w4,w2,w3,w5,w94],[w0,w1,w4,w2,w3,w5,w294],[w36,w80,w0,w1,w2,w3,w5],[w80,w0,w6,w1,w4,w2,w5],[w80,w0,w25,w1,w4,w2,w3,w5],[w80,w0,w1,w4,w2,w3,w5,w18],[w13,w80,w0,w1,w4,w2,w3,w5],[w53,w80,w0,w1,w4,w2,w3,w5],[w298,w0,w1,w4,w2,w3,w5],[w36,w145,w0,w1,w2,w3,w5],[w145,w0,w10,w1,w4,w3,w5],[w145,w0,w6,w1,w4,w2,w5],[w145,w0,w1,w4,w75,w3,w5],[w0,w7,w1,w2,w3,w5,w69],[w36,w0,w1,w2,w3,w5,w69],[w0,w10,w1,w4,w2,w3,w5,w69],[w0,w6,w1,w4,w2,w5,w69],[w66,w0,w1,w4,w2,w5,w69],[w0,w25,w1,w4,w2,w3,w69],[w13,w0,w1,w4,w2,w3,w69],[w0,w1,w4,w280,w2,w3,w5,w69],[w0,w1,w4,w280,w2,w3,w5],[w0,w1,w4,w2,w93,w3,w69],[w158,w0,w1,w4,w2,w3,w69],[w0,w1,w4,w130,w3,w5],[w0,w1,w4,w2,w288,w5],[w134,w36,w0,w1,w2,w3,w5],[w134,w0,w6,w1,w4,w2,w5],[w14,w1,w4,w2,w3,w5,w40],[w14,w11,w10,w1,w4,w3,w5],[w14,w11,w6,w1,w4,w2,w5],[w14,w11,w25,w1,w4,w2,w3,w5],[w14,w11,w1,w4,w2,w3,w5,w18],[w13,w14,w11,w1,w4,w2,w3,w5],[w53,w14,w11,w1,w4,w2,w3,w5],[w32,w14,w6,w1,w4,w2,w5],[w14,w0,w7,w6,w1,w2,w5],[w14,w0,w10,w6,w1,w4,w2,w5],[w14,w0,w10,w4,w2,w3,w5,w18],[w13,w14,w0,w10,w4,w2,w3,w5],[w14,w0,w1,w56,w4,w2,w5],[w78,w14,w6,w1,w4,w2,w5],[w14,w0,w67,w6,w1,w4,w2,w5],[w14,w0,w99,w6,w1,w4,w2,w5],[w14,w0,w6,w4,w2,w5,w18],[w13,w14,w0,w6,w4,w2,w5],[w14,w0,w6,w1,w4,w75,w2,w5],[w14,w0,w1,w4,w51,w2,w3,w5],[w14,w0,w1,w4,w2,w45,w5],[w14,w0,w1,w4,w26,w2,w3,w5],[w14,w0,w41,w1,w4,w2,w3,w5],[w14,w0,w41,w1,w4,w3,w5],[w14,w0,w73,w1,w4,w2,w5],[w0,w1,w4,w2,w488,w3,w5],[w35,w14,w0,w1,w4,w2,w3,w5],[w0,w1,w42,w89,w2,w5],[w0,w1,w42,w2,w3,w5,w94],[w0,w1,w42,w264,w2,w3,w5],[w0,w10,w1,w42,w2,w3,w5],[w0,w6,w1,w42,w2,w5],[w0,w25,w1,w42,w2,w3,w5],[w13,w0,w1,w42,w2,w3,w5],[w0,w1,w42,w75,w2,w3,w5],[w33,w0,w1,w42,w2,w3,w5],[w0,w1,w441,w4,w2,w5],[w0,w1,w4,w2,w3,w5,w293],[w0,w1,w4,w2,w3,w293],[w36,w0,w1,w126,w2,w3,w5],[w0,w6,w1,w126,w4,w2,w5],[w0,w25,w1,w126,w4,w2,w3,w5],[w13,w0,w1,w126,w4,w2,w3,w5],[w299,w0,w1,w4,w2,w3,w5],[w33,w0,w1,w126,w4,w3,w5],[w0,w1,w89,w4,w2,w5,w94],[w0,w7,w1,w89,w2,w5],[w0,w10,w1,w89,w4,w2,w5],[w13,w0,w1,w89,w4,w2,w5],[w0,w7,w1,w2,w3,w5,w94],[w0,w10,w1,w4,w2,w3,w5,w94],[w0,w6,w1,w4,w2,w5,w94],[w0,w1,w4,w279,w2,w3,w5,w94],[w0,w1,w4,w279,w2,w3,w5],[w0,w1,w4,w2,w501,w5],[w13,w20,w0,w10,w4,w2,w3,w5],[w20,w0,w67,w6,w1,w4,w2,w5],[w20,w0,w99,w6,w1,w4,w2,w5],[w13,w20,w0,w6,w4,w2,w5],[w20,w0,w6,w1,w4,w75,w2,w5],[w20,w0,w1,w4,w26,w2,w3,w5],[w0,w1,w4,w2,w209,w3,w5],[w35,w20,w0,w1,w4,w2,w3,w5],[w19,w0,w1,w44,w4,w2,w3,w5],[w107,w0,w1,w44,w4,w2,w3,w5],[w11,w0,w10,w1,w44,w4,w3,w5],[w11,w0,w10,w44,w4,w3,w5],[w11,w0,w6,w1,w44,w4,w2,w5],[w11,w0,w1,w152,w44,w4,w2,w5],[w11,w0,w1,w152,w4,w2,w5],[w11,w0,w1,w4,w2,w3,w5,w516],[w137,w11,w0,w1,w4,w2,w3,w5],[w0,w1,w152,w4,w2,w5],[w137,w0,w1,w4,w2,w3,w5],[w0,w1,w44,w4,w8,w3,w5],[w0,w1,w44,w4,w2,w93,w3,w5],[w11,w0,w1,w4,w2,w3,w5,w133],[w157,w11,w0,w1,w4,w2,w3,w5],[w19,w0,w1,w4,w2,w3,w5,w40],[w19,w107,w0,w1,w4,w2,w3,w5],[w19,w11,w0,w10,w1,w4,w3,w5],[w19,w11,w0,w10,w4,w3,w5],[w19,w11,w0,w6,w1,w4,w2,w5],[w365,w19,w0,w1,w4,w2,w3,w5],[w19,w0,w407,w1,w4,w2,w3,w5],[w237,w19,w0,w1,w4,w2,w3,w5],[w19,w0,w1,w4,w2,w3,w5,w133],[w0,w1,w4,w2,w3,w5,w133],[w157,w19,w0,w1,w4,w2,w3,w5],[w157,w0,w1,w4,w2,w3,w5],[w19,w0,w250,w1,w4,w2,w3,w5],[w19,w0,w7,w1,w2,w3,w5],[w19,w0,w6,w1,w4,w2,w3,w5],[w19,w0,w6,w1,w4,w2,w5],[w66,w19,w0,w1,w4,w2,w5],[w12,w19,w0,w1,w4,w2,w3,w5],[w19,w0,w25,w1,w4,w2,w3,w5],[w19,w0,w1,w4,w2,w3,w5,w18],[w13,w19,w0,w1,w4,w2,w3,w5],[w53,w19,w0,w1,w4,w2,w3,w5],[w19,w0,w1,w4,w2,w93,w3,w5],[w158,w19,w0,w1,w4,w2,w3,w5],[w11,w0,w10,w1,w4,w3,w5,w40],[w11,w0,w6,w1,w4,w2,w5,w40],[w11,w0,w25,w1,w4,w2,w3,w40],[w13,w11,w0,w1,w4,w2,w3,w40],[w11,w0,w199,w1,w4,w2,w3,w5],[w235,w11,w0,w1,w4,w2,w3,w5],[w0,w7,w1,w2,w3,w5,w40],[w0,w10,w1,w4,w3,w5,w40],[w0,w6,w1,w4,w2,w5,w40],[w66,w0,w1,w4,w2,w5,w40],[w0,w25,w1,w4,w2,w3,w40],[w13,w0,w1,w4,w2,w3,w40],[w0,w199,w1,w4,w2,w3,w5],[w0,w1,w4,w8,w3,w5,w40],[w0,w1,w4,w2,w93,w3,w40],[w158,w0,w1,w4,w2,w3,w40],[w0,w428,w1,w4,w2,w3,w5],[w0,w1,w4,w2,w498,w5],[w135,w36,w0,w1,w2,w3,w5],[w135,w0,w10,w1,w4,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 183) (nx := stop_x_6) (decHints stop_P 2649 [153175027317867008,22519127981884192,2675150015090665042,6131506531018998315,8142525741965496177,2526255576921603255,15790166759447137116,2334799796578231746,10439397493951189040,9081795631831486469,12731732831589556378,8093112429238259200,16150838453552051168,2316222608102907958,5767433886550065664,417674230906388704,72069690008668816,265713520597666318,8101976829344089438,8899119177302824711,152571386148028672,14991177558716842334,1536009370469075714,3359688013385830401,8072556632810180887,6774009805704331351,144680345676164613,17799073516048359982,16366088614368997425,2314887456304345090,194220082742698016,496009516833374465,6940064622527570208,6125162644494848992,6146852881630440192,4785420363632896,16150718015644835595,90949432941688621,3459964716043998896,1006971760760860736,1013381362263461882,505537278757576272,796570575111673118,3399666929122129679,4111599484041613317,12750832938457717775,17654940831081308124,5620843770121609219,5621950308856946811,626223609278694661,5787372684158043454,12467951075163402464,8865247982325395505,16175658267744186496,556036245781745686,8887143653627199504,1707153437947390587,16172452341188620299,11922702017686340000,1126990738575569120,377740853433224709,18185322001623628606,5694553269274271920,3395161129681428512,7927373352137328653,2368928742461410319,211704435762659840,338015223292145888,2080898266965934342,794327541980464048,3089529680143245328,9816783712171520,2314887454507663874,4630265715702636576,31000593714660356,144167979398405682,8286679398046892286,225215174347195648,2175273955219539715,544789687001164178,4075491856690202800,5787213838051987465,8897958315896947424,4629775202148965626,17654161462990487776,8714606170540277928,2341889262329851952,17429180079693164592,2315941581102710920,8910636282153596512,64030426779390610,554030921801982000,2314888554741988190,2324140063281127456,16221441253572624898,4504836626321410,3972177207836933634,5765012173646671875,153157718820004064,4829020031620874754,496009504757121840,6660831751669248800,144753302463406633,6136999209515353122,15542045958648234089,1157619396023422577,1153203326273193024,50396128847397120,224618152452032110,1504259313280877374,103600246728175617,144132793954206288,2462908253865127426,4629775202014752292,2954530681069146848,4506456399360032,103021009992475665,7927036836902471681,10378992705605869570,626002044951789611,7318851377168651,1153123473296809477,2317438197082173664,12732532670452240608,221051383985874471,152562736768422658,2315463744580354562,16297968568551670020,17514500119123271686,17489642150344482696,2368766924575280101,11928998433590670769,9286575323680362976,6562322974433610127,17992794209824737935,17515078440996311148,72472079890551797,13513230473736527,13244912510677636371,2674872234853744403,17294144659240463788,17293944714209665633,8866282081516372817,3827831273543480777,818691106131882169,5817726379119019899,5814658891115861291,1458885289103272907,2121476968233273118,1203231536305996471,17316645317266976526,8074973785762046049,4629983072493768816,30983000989647876,2334799816180106209,7928620133713489936,8795936494066397551,16895952254809634746,8725436573029558192,14916298351040040755,2544266123480289545,441160420705775360,5716178911172235534,5716459036707204884,2032057960205496582,1377032013209449929,1194351872194054963,1519812092772643077,10308799956688195335,8002897319524294781,6048616119474913540,5787143252488546544,144997952284581904,444542632807386656,10361470997739135584,1320144370317180095,8580853794210623829,17430918480600782981,795953002963782486,16645323907619296629,13218346471772227664,12956621689226729980,12403510910851874844,2509365979039953567,17403302726278787756,13991862085644701612,227132783729029162,17298328445600669953,1516325675988947027,9570316177395458,915919920394108418,1225311186019745835,9430550293634547723,10232459897317889248,8074955231656935505,9227840933263857415,593913301721382917,584906207954735390,17933474462770987184,794324849751285577,2069399050378022928,1707230381936415502,14946915786040844055,1340790483132558876,15920524547652059666,2168217243439639153,2162009395167304911,7928305814502117384,72904228426809361,216210431886229776,3315214483344982638,8142807262439350306,1225029753496281824,382816199039779072,11291896602593243824,16145687254147547360,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w135,w0,w6,w1,w4,w2,w5],[w11,w0,w1,w265,w4,w2,w3,w5],[w190,w11,w0,w1,w4,w2,w3,w5],[w107,w11,w0,w10,w1,w4,w3,w5],[w13,w107,w11,w0,w1,w4,w2,w3],[w11,w0,w7,w10,w1,w3,w5],[w11,w0,w7,w6,w1,w2,w5],[w11,w0,w7,w25,w1,w2,w3,w5],[w11,w0,w7,w1,w2,w3,w5,w18],[w13,w11,w0,w7,w1,w2,w3,w5],[w53,w11,w0,w7,w1,w2,w3,w5],[w106,w11,w10,w1,w4,w3,w5],[w11,w0,w10,w1,w4,w3,w5,w64],[w143,w11,w0,w10,w1,w4,w3,w5],[w11,w0,w10,w6,w1,w4,w5],[w11,w0,w10,w25,w1,w4,w3,w5],[w11,w0,w10,w1,w4,w3,w5,w18],[w13,w11,w0,w10,w1,w4,w3,w5],[w53,w11,w0,w10,w1,w4,w3,w5],[w0,w6,w1,w448,w4,w2,w5],[w340,w0,w6,w1,w4,w2,w5],[w11,w0,w67,w6,w1,w4,w5],[w11,w0,w6,w1,w4,w2,w5,w18],[w13,w11,w0,w6,w1,w4,w2,w5],[w11,w0,w1,w268,w4,w2,w3,w5],[w0,w1,w268,w4,w2,w3,w5],[w11,w0,w25,w1,w4,w2,w3,w18],[w393,w0,w1,w4,w2,w3,w5,w18],[w48,w11,w0,w1,w4,w2,w3,w5],[w48,w0,w1,w4,w2,w3,w5,w18],[w48,w0,w1,w4,w2,w3,w5],[w11,w98,w1,w4,w2,w3,w5,w18],[w13,w11,w0,w1,w4,w2,w3,w18],[w11,w0,w1,w63,w2,w3,w5,w18],[w11,w0,w1,w4,w51,w3,w5,w18],[w11,w0,w1,w4,w51,w3,w5],[w11,w0,w1,w4,w2,w45,w5,w18],[w11,w0,w1,w4,w2,w45,w5],[w13,w43,w0,w1,w4,w2,w3,w5],[w11,w43,w0,w1,w4,w2,w3,w5],[w43,w0,w1,w4,w2,w3,w5],[w13,w392,w0,w1,w4,w2,w3,w5],[w13,w53,w11,w0,w1,w4,w2,w3],[w11,w0,w108,w1,w4,w2,w3,w5],[w0,w108,w1,w4,w2,w3,w5],[w11,w0,w41,w1,w4,w3,w5],[w11,w0,w73,w1,w4,w2,w5],[w0,w1,w444,w4,w2,w3,w5],[w0,w1,w449,w4,w2,w5],[w363,w0,w1,w4,w2,w3,w5],[w121,w0,w249,w1,w4,w2,w3,w5],[w0,w249,w1,w4,w2,w3,w5],[w121,w0,w7,w1,w2,w3,w5],[w121,w0,w10,w1,w4,w2,w3,w5],[w121,w0,w6,w1,w4,w2,w5],[w238,w0,w10,w1,w4,w3,w5],[w125,w0,w7,w6,w1,w2,w5],[w0,w1,w447,w4,w2,w3,w5],[w0,w411,w1,w4,w2,w3,w5],[w0,w1,w149,w4,w2,w82,w5],[w32,w0,w109,w1,w4,w3,w5],[w32,w0,w257,w1,w4,w2,w5],[w61,w1,w149,w4,w2,w3,w5],[w13,w0,w149,w4,w2,w3,w5],[w0,w109,w1,w4,w2,w3,w5],[w0,w109,w1,w4,w3,w5],[w0,w257,w1,w4,w2,w5],[w0,w74,w1,w4,w2,w82,w5],[w32,w0,w168,w1,w4,w2,w5],[w0,w417,w1,w4,w2,w3,w5],[w349,w0,w1,w4,w2,w3,w5],[w0,w168,w74,w1,w4,w2,w5],[w0,w168,w1,w4,w2,w5],[w0,w7,w74,w1,w2,w3,w5],[w36,w0,w74,w1,w2,w3,w5],[w0,w10,w74,w1,w4,w2,w3,w5],[w0,w6,w74,w1,w4,w2,w5],[w0,w74,w4,w2,w3,w5,w18],[w13,w0,w74,w4,w2,w3,w5],[w36,w0,w1,w115,w2,w3,w5],[w24,w0,w1,w4,w115,w3,w5],[w0,w6,w1,w4,w115,w2,w5],[w0,w1,w4,w115,w2,w3,w5,w18],[w13,w0,w1,w4,w115,w2,w3,w5],[w33,w0,w1,w4,w115,w3,w5],[w0,w7,w1,w2,w82,w5],[w0,w10,w1,w4,w2,w82,w5],[w24,w0,w1,w4,w2,w82,w5],[w216,w0,w1,w4,w2,w5],[w0,w1,w4,w2,w82,w5,w18],[w13,w0,w1,w4,w2,w82,w5],[w32,w0,w7,w6,w1,w2,w5],[w0,w418,w1,w4,w2,w3,w5],[w32,w0,w10,w6,w1,w4,w2,w5],[w350,w0,w1,w4,w2,w3,w5],[w32,w0,w1,w56,w4,w2,w5],[w32,w0,w68,w1,w4,w2,w5],[w0,w6,w68,w1,w4,w2,w5],[w0,w68,w1,w4,w2,w5],[w296,w0,w6,w1,w4,w2,w5],[w32,w78,w6,w1,w4,w2,w5],[w32,w0,w1,w4,w51,w2,w3,w5],[w32,w0,w1,w4,w2,w45,w5],[w32,w0,w1,w4,w26,w2,w3,w5],[w297,w0,w7,w1,w2,w3,w5],[w164,w0,w7,w10,w1,w3,w5],[w164,w0,w7,w6,w1,w2,w5],[w0,w7,w10,w1,w2,w3,w5,w83],[w0,w7,w6,w1,w2,w5,w83],[w0,w7,w25,w1,w2,w3,w83],[w13,w0,w7,w1,w2,w3,w83],[w0,w7,w1,w176,w2,w3,w5,w83],[w0,w7,w1,w176,w2,w3,w5],[w0,w7,w1,w2,w180,w5,w83],[w0,w7,w1,w2,w180,w5],[w239,w7,w1,w2,w3,w5],[w0,w253,w7,w1,w2,w3,w5],[w120,w0,w7,w10,w1,w2,w3,w5],[w120,w0,w7,w6,w1,w2,w5],[w13,w120,w0,w7,w1,w2,w3],[w0,w7,w195,w10,w1,w2,w3,w5],[w0,w7,w1,w2,w3,w5,w64],[w65,w0,w7,w10,w1,w2,w3,w5],[w65,w0,w7,w1,w2,w3,w5],[w0,w7,w10,w6,w1,w2,w5],[w0,w7,w10,w25,w1,w2,w3,w5],[w0,w7,w10,w2,w3,w5,w18],[w13,w0,w7,w10,w1,w2,w3,w5],[w13,w0,w7,w10,w2,w3,w5],[w33,w0,w7,w10,w1,w3,w5],[w0,w7,w1,w56,w2,w5],[w0,w7,w1,w2,w3,w5,w76],[w13,w24,w0,w7,w2,w3,w5],[w191,w0,w7,w6,w1,w2,w5],[w78,w0,w7,w6,w1,w2,w5],[w0,w7,w67,w6,w1,w2,w5],[w161,w0,w7,w6,w1,w2,w5],[w0,w7,w99,w6,w1,w2,w5],[w0,w7,w6,w1,w2,w5,w182],[w136,w0,w7,w6,w1,w2,w5],[w162,w0,w7,w6,w1,w2,w5],[w0,w7,w6,w25,w1,w2,w5],[w0,w7,w6,w2,w5,w18],[w13,w0,w7,w6,w1,w2,w5],[w13,w0,w7,w6,w2,w5],[w0,w7,w6,w1,w75,w2,w5],[w33,w0,w7,w6,w1,w2,w5],[w188,w0,w7,w1,w2,w3,w5],[w0,w7,w25,w2,w3,w18],[w0,w7,w1,w51,w2,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 183) (nx := stop_x_6) (decHints stop_P 3477 [589409769711669728,17501006848073793797,1203220116036125268,454622700701164113,4652223109985739515,11038200197180620944,5745201124296595804,16540441557916651001,14628831494198174386,6150510106962883951,11886497729002931659,3120751481239957519,17294602080019744256,18180788661742424665,17726739256705350100,10804788652191469427,12903803526206321913,10056732254582041360,1779774733204617995,16143997349553783889,2108513481534779568,5621670551722439137,14540731173167805357,4557906720352350389,14682820242109566455,12686669455133735829,361781220552532386,16235770572964957098,9606183601759584512,12037577163192473431,5827952217859088807,1157719364809195857,16225110441732845825,11885301445091112880,1005838801386342187,693274015121420262,16178020694350688519,1360104748640919592,13984517211083730689,2160213935446323381,2450002451675979634,2401849134775935488,18203419950643278336,1012784211523289014,17304962768687161125,11416391214445888131,14875139803717852831,4922435624044006165,12731707328518222304,16937458417512828672,11465482935268805393,3021916110528230078,17365930809440122891,13713180559321800128,9008307646828722,6129400546263629842,2158123484347236385,3593721800916328259,17884321447776578038,17806969464729604893,1301823971158659082,2310638776972427760,3319399345134379520,5544238590546342144,7998405093099637489,1225260771621363894,5696512137713418992,11457169813295536575,284008320266035379,8003267077822163741,72359968360149689,207447222692937796,1157548730842603536,1172066477038179040,1154013321499959312,1157442835551621121,2306421360953399264,13382745372259001954,1009371663094493456,10520450375067437321,797702480598096640,362555167480874937,16143141525618819329,5788779259698741780,12717899283564201392,3377793180440222469,16163700610625966176,1792450313136922670,8565881684724170241,12623596017584049671,6774909179942473730,17847775258300428427,224619982242247453,3314948459464351792,16172427421545465864,9766071322689808422,9453128044830163496,175086772892673367,7066148927800820482,64193891528671270,806341195595334659,16083495579592700672,16154466022362120257,12960565128527938,3315845886524802187,1706865049056885129,1360104750257987600,4901113764588556289,4785272489250832,4556514161479169,17378836223515492369,1215989562451615991,16357639055735654144,10448370192538035745,3467887026421563484,12695849522543219968,578713035116854799,8277631577373020171,495801759869964400,16145422443141920784,161567736428768786,17487487287341089312,469184236928434199,3110580587655463456,14320211018667264,1432420669651095553,12718254272660439056,2998128524201427200,3436492367020648802,17595297701073920032,432461378742127629,1225036136714347150,8148983158776003451,16175523260528718817,13979190839839774800,218160712022465313,16155502726250279179,2315659587003351316,7936945781169344544,12688877315293323296,5766173240094231740,16213004366348747266,1259618186026356738,8142525864506791904,1224999852243423488,1689255779516903431,74035646024847472,554017649672894510,4785177976581633,6559492995273326849,8074955235699720449,16145422325299316448,16600427904163856,63595938006007595,1010301674860621829,87735776102777346,5840608255866724880,556388105491317013,10232569908117408526,76567034871284230,9259419526828720382,16145859896613539856,8070747433406070914,1157548318386009312,16258418452126223008,16076259149448810498,4638431539763265,4746650593442791743,11736398760415004425,7707259475764539397,9239970333134925585,3314937680706224607,1009087864523723211,16145422602102437873,18118288331226746993,1663327674238832981,49692444336395534,72347900776133360,16145413589083096336,3314967018855927734,2157980708327992841,3355357381731148004,2894002603900928578,5766048500933040281,37532931118901336,69998339090288216,12986121485390578152,6162578372236873218,193835036511887440,16155240759233740812,311276122695991360,7329615050782409392,10376977456183009760,6593375416680853248,7927232420838080262,187458302017331350,200856749047081218,3098753917416169515,648683892107520853,18193985102400718174,22606314207531487,361700864878268501,16513589274836948270,54799844374433793,12683739512780643163,2773696223392366677,5901437709977774350,2346940563935323678,10546116803462627372,1295254356792321536,10045722030854724443,10772443917227672262,13305885408127635541,2270579526109235330,3352284854197169745,7358917123275197359,17753295696634951833,12699315920290154583,6775102861232693352,193836332076777611,7492219567571209391,76295120544991408,626223609328708357,3136830499987175759,17703656388735740757,33763814676276320,10044139875833241606,13143953149773187174,1005640683236884552,468257838854915148,3110938137291386886,4559009488267810454,13836605308535202775,4613970831700878275,10016071799819230724,1083689853156049632,9980737822105021184,306320091350481148,13414832059903247364,16153004492688731042,7052494114312945795,12208981661701072,16158079963168775685,15474614064267326400,11725731920284411299,11724376507341733931,3144920258434147274,11889684803702415866,12313392624658885461,18082722940142663807,13283458061086880432,18162502222978662338,13473691855030561532,3115431744085140146,5766202195093490236,11725732589678404282,12694259705387363134,3135928110292912978,17488240082234291468,2174004543493266339,13447759667855567786,9224788336854152181,1009016520989084170,598418755487289348,12106380462795525,2013356014994948104,4658129769783626240,1295523829839975840,1054610162765767359,684365786766158396,13042472349763372318,3315406183220682757,2517688802916626436,13317980449540016304,12158096414118774920,12996062633559539547,3315947866161524741,6846228860397487368,8645222827681136129,12685660349108589040,17298871918687539330,9152370527542984741,13275536383932059400,229411456692400005,6562294142833834744,6557341765671586800,6594823649806299227,6865087114614811483,16334562126377383347,3101296826087813120,4340350396498555616,445295647579616224,411433816782023429,12737572692152815088,13897932554747120136,6945787071423875975,13449354188148835936,17302869625668894789,4632099715131608020,27783914462658784,6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w0,w7,w1,w2,w45,w5],[w13,w0,w7,w1,w26,w2,w3,w5],[w0,w7,w1,w26,w2,w3,w5],[w122,w7,w1,w2,w3,w5],[w0,w7,w41,w1,w2,w3,w5],[w0,w7,w41,w1,w3,w5],[w0,w7,w73,w1,w2,w5],[w0,w7,w1,w2,w491,w3,w5],[w35,w0,w7,w1,w2,w3,w5],[w0,w7,w414,w1,w2,w3,w5],[w0,w7,w198,w1,w2,w3,w5],[w0,w10,w1,w4,w2,w3,w5,w294],[w80,w0,w1,w4,w2,w3,w5,w64],[w143,w80,w0,w1,w4,w2,w3,w5],[w0,w1,w4,w2,w3,w5,w512],[w36,w106,w0,w1,w2,w3,w5],[w106,w0,w6,w1,w4,w2,w5],[w106,w0,w25,w1,w4,w2,w3,w5],[w13,w106,w0,w1,w4,w2,w3,w5],[w146,w0,w10,w1,w4,w3,w5],[w0,w10,w1,w4,w3,w5,w76],[w188,w0,w10,w1,w4,w3,w5],[w0,w195,w1,w4,w2,w3,w64],[w65,w0,w1,w4,w2,w3,w64],[w33,w0,w10,w1,w4,w3,w64],[w0,w10,w1,w4,w2,w181,w5],[w0,w6,w1,w4,w2,w5,w64],[w0,w25,w1,w4,w2,w3,w64],[w13,w0,w1,w4,w2,w3,w64],[w0,w1,w4,w2,w181,w5,w64],[w0,w1,w4,w2,w181,w5],[w0,w10,w1,w4,w26,w3,w5],[w65,w143,w0,w1,w4,w2,w3],[w65,w0,w1,w4,w26,w3,w5],[w65,w61,w0,w1,w4,w2,w3,w5],[w65,w36,w0,w1,w2,w3,w5],[w65,w0,w6,w1,w4,w2,w5],[w0,w10,w41,w1,w4,w3,w5],[w33,w143,w0,w10,w1,w4,w3],[w161,w0,w10,w6,w1,w4,w5],[w13,w0,w10,w6,w1,w4,w2,w5],[w33,w0,w10,w6,w1,w4,w5],[w0,w10,w1,w63,w2,w3,w5],[w0,w10,w1,w4,w2,w45,w5],[w13,w0,w10,w1,w4,w26,w3,w5],[w122,w10,w1,w4,w2,w3,w5],[w0,w194,w10,w1,w2,w3,w5],[w0,w10,w73,w1,w4,w2,w5],[w244,w0,w10,w1,w4,w3,w5],[w146,w0,w1,w56,w4,w2,w5],[w0,w1,w4,w2,w3,w5,w514],[w146,w0,w6,w1,w4,w2,w5],[w0,w88,w1,w56,w2,w5],[w0,w88,w1,w2,w3,w5,w76],[w0,w88,w1,w261,w2,w3,w5],[w0,w88,w6,w1,w2,w5],[w0,w88,w25,w1,w2,w3,w5],[w13,w0,w88,w1,w2,w3,w5],[w0,w1,w56,w4,w2,w5,w76],[w24,w0,w67,w1,w56,w4,w5],[w341,w0,w1,w56,w4,w2,w5],[w13,w0,w1,w56,w4,w2,w5],[w0,w1,w4,w2,w3,w76,w515],[w373,w0,w1,w4,w2,w3,w76],[w0,w6,w1,w4,w2,w5,w76],[w0,w1,w4,w2,w500,w5],[w156,w61,w0,w1,w4,w2,w3,w5],[w156,w0,w1,w4,w8,w3,w5],[w24,w0,w67,w6,w1,w4,w5],[w0,w6,w1,w437,w4,w2,w5],[w0,w6,w1,w4,w2,w5,w511],[w78,w0,w67,w1,w4,w2,w5],[w78,w161,w0,w1,w4,w2,w5],[w13,w78,w0,w6,w1,w4,w2,w5],[w187,w0,w6,w1,w4,w2,w5],[w187,w6,w1,w4,w2,w5],[w186,w0,w6,w1,w4,w2,w5],[w186,w6,w1,w4,w2,w5],[w346,w0,w6,w1,w2,w5],[w0,w99,w6,w1,w4,w2,w18],[w13,w0,w6,w1,w4,w2,w182],[w398,w0,w6,w1,w4,w2,w5],[w136,w0,w6,w1,w4,w2,w18],[w382,w0,w6,w1,w4,w2,w5],[w0,w255,w6,w1,w4,w5],[w13,w162,w0,w6,w1,w4,w2],[w231,w0,w6,w1,w4,w2,w5],[w98,w0,w6,w1,w4,w2,w5],[w0,w6,w1,w63,w2,w5],[w0,w6,w1,w4,w51,w2,w5],[w165,w0,w6,w1,w4,w2,w5],[w13,w0,w6,w1,w4,w26,w2,w5],[w0,w6,w1,w4,w26,w2,w5],[w122,w0,w6,w1,w4,w2,w5],[w122,w6,w1,w4,w2,w5],[w0,w194,w6,w1,w2,w5],[w0,w41,w6,w1,w4,w5],[w225,w0,w6,w1,w4,w2,w5],[w35,w0,w6,w1,w4,w2,w5],[w0,w1,w439,w4,w2,w5],[w141,w0,w1,w4,w2,w3],[w98,w0,w1,w4,w51,w2,w3,w5],[w98,w0,w1,w4,w2,w45,w5],[w0,w1,w4,w26,w2,w3,w5,w18],[w13,w0,w1,w63,w2,w3,w5],[w13,w0,w1,w4,w51,w2,w3,w5],[w13,w0,w1,w4,w2,w45,w5],[w13,w0,w1,w4,w26,w2,w3,w18],[w0,w1,w63,w51,w2,w3,w5],[w0,w1,w63,w2,w45,w5],[w33,w0,w1,w63,w2,w3,w5],[w33,w0,w1,w4,w51,w3,w5],[w0,w1,w4,w51,w2,w45,w5],[w136,w0,w1,w4,w2,w45,w18],[w304,w0,w1,w4,w2,w45,w5],[w13,w0,w1,w4,w130,w2,w3,w5],[w13,w0,w1,w4,w130,w3,w5],[w13,w0,w1,w4,w2,w288,w5],[w134,w0,w1,w4,w26,w2,w3,w5],[w165,w0,w1,w4,w26,w2,w3,w5],[w13,w309,w0,w1,w4,w2,w3,w5],[w13,w53,w0,w1,w4,w26,w2,w3],[w79,w0,w1,w4,w26,w3,w5],[w33,w0,w1,w4,w26,w3,w5],[w13,w141,w0,w1,w4,w2,w3],[w79,w0,w41,w1,w4,w3,w5],[w189,w0,w41,w1,w4,w3,w5],[w362,w0,w41,w1,w4,w3,w5],[w86,w0,w41,w1,w4,w3,w5],[w86,w0,w73,w1,w4,w2,w5],[w79,w0,w73,w1,w4,w2,w5],[w0,w421,w1,w4,w2,w3,w5],[w0,w1,w4,w2,w492,w5],[w224,w35,w0,w1,w4,w2,w3,w5],[w35,w0,w246,w1,w4,w2,w3,w5],[w223,w35,w0,w1,w4,w2,w3,w5],[w35,w243,w0,w1,w4,w2,w3,w5],[w35,w0,w1,w49,w4,w2,w3,w5],[w35,w86,w0,w1,w4,w2,w3,w5],[w364,w0,w1,w4,w2,w3,w5],[w383,w1,w4,w2,w3,w5],[w0,w426,w1,w4,w2,w5],[w33,w0,w1,w461,w2,w3,w5],[w66,w0,w198,w1,w4,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 183) (nx := stop_x_6) (decHints stop_P 3278 [11541334203304512815,9419510566785048736,306315452651972651,12683740440222163012,6907097273795084978,17881588197987721250,1581843735187438907,17726276664246142143,157065244621796893,31001976657543682,2203069750471311426,1103102642953281542,9851725290150568075,6919265522294996996,458147096552539140,10017904462237130592,9851725283581797088,4612917499544319076,306319953875413595,630749551342781454,16153014861612845576,13298019143028212402,13414890682990986882,433486874550470306,7393052422124953606,7575100237430187672,29367428221629112,4413534654513152038,4412699015476106539,28810895198368607,43216306006262418,11352643887063046,10097977599756674,3316059656645828742,1009087838764064923,144151334705630203,5764906603889296062,3098544873861960192,10026701769407611392,1248930278927420306,15060059212970742016,13310231158411802481,16145651092636631080,1225363973351792690,98518556306245808,1153353274145964049,12793346348111858446,11385662876850094088,795078896830701825,12965452800111329,8869752673692465329,72075255213187089,1153204628936384571,801087327152706272,584588449095475216,4468979309310181760,16144859375344844843,1225261684810887042,279505124636785424,6632413786975240464,7489679697334239761,24521242556698716,63344402767802635,148762688621164721,1009459448195796481,1009563126733866501,580402507093115016,3497890295256711429,12975020514021377,17473525761769489,135402155840942561,3319348230420955617,1156036425521633818,16145405836120292191,2315096568075652628,13065998060468047504,690247647365562472,9802944478746181808,76636029223764011,18279829489293595665,2765788595959798797,4684042971954471168,4927608801844133905,4684042748395847697,13033710928528080913,64194986656314976,9079556001305452561,6773696072611727873,8214616163279044794,504717640066990131,8072489031218693422,16177207067472326880,4912867198630494386,9812077743738405888,12889372778297575424,9718815275060560608,809916886406955010,179586532893524144,5767713646434091136,3316062219745145056,6070856978759812357,5332312584748335150,152562392326398016,16163431195926978688,794041667645612171,36310345027989472,13910388551855378456,11647119023880057112,720753930821083361,119925944632445088,5620803115270417168,94013746162696449,12303282229385161464,78777907356426251,6332078672833478974,9235543634870278144,4901115824595537936,7931648463548190736,1004320313653321984,12759597922884132945,1228090788241805536,13405841813254312170,12731987037231559952,11654205303357582864,135391643420987809,12758713236792486699,9822545589327395584,1504343016804979061,1188956202927657216,13026575589316759553,18121078973107643058,16280820193565551403,1346833647384240427,13447996225337825806,6291804661395612066,8147027224298909755,1153168900486462208,16225188217056376622,9203100830082517878,12622356204372539179,2166477732812284607,1225029768393502727,18122404705388781328,3155635166184698551,18122404696798846737,17490821482818532023,16221491074405640965,6332375922438254161,5258533152728575969,1016153353922519265,765922734434395066,17870300982332489998,1184537824294461451,1153203464379228176,1157430602782216672,1661287165809132464,16237593560236298111,8133966737727033346,11725784767002683921,12817626267930087393,2158879698178419701,3958312577921415,1270474321412817153,1154348536122832314,85006546857635329,5971896340854136944,1010777139048378480,361701040284044807,12158096245001563653,16158986123879252059,8103576643081088594,16145426945897730224,80502943119857744,526359336143105541,506415195842545422,1454405341862228238,1153215647674576912,505861114997637376,506424064952107265,3314932097821311233,7931983732989298439,1215989561436684544,5787407069165260816,2167040730359402512,1445110134987817028,1157443658762485806,410636875637723392,16213026897022496264,3315845886722105664,394170177036357633,1564995857764322832,9601136746343216942,3742578220497698904,1564354767226270641,1161963948632956958,12826850358426001424,4472081994188128514,73753513431142656,434067403900023263,306319584418400031,7016913901933625604,16201402920191798806,720858517828850419,11208320243724795726,7268846018315223056,10233779588260991008,1189097498930643206,17302866159079526416,7080799924490898406,6919371075696494690,626257567367230432,289360950126840330,14450799063123378244,6596553256037026435,146769452100967168,432510172613248262,49557192782647646,4687685367087804555,1013313081558218763,11605800292540486368,4505666237016576,12253749232093280929,5620686055432786289,17149901376294421000,16104310421346910728,2162011572699601777,16196947502056931586,6637744060466136514,1215990597765083616,1180057314409911776,79340830477196784,5620774951060693008,3096298530648065,72108282006779503,1014325431594512401,3314946214538622655,11168950028453583622,13897833632299488736,1201300136991459852,49557789616398560,12709967458117623134,1288049147923792130,5836686274669191184,575277737687646485,16145422325305584414,4684042748620440642,76565458575037152,17481845044084191248,1189477446347333787,180670655864111058,17741963687832854002,9358233743933510055,1157442765679026193,1157442834544989152,1226122874241343504,16213079685884608784,3111425496634691589,1445656660966117504,16145422548438417518,679481693576375826,40732370508515586,1162506982571114761,16146776923623658464,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 444 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w20,w14,w1,w4,w2,w3,w5],[w80,w0,w1,w4,w2,w3,w5],[w145,w0,w1,w4,w2,w3,w5],[w14,w0,w1,w4,w2,w3,w5,w69],[w0,w1,w4,w2,w3,w5,w69],[w134,w0,w1,w4,w2,w3,w5],[w378,w14,w0,w1,w4,w2,w3,w5],[w14,w11,w1,w4,w2,w3,w5],[w32,w14,w1,w4,w2,w3,w5],[w14,w0,w7,w1,w2,w3,w5],[w14,w0,w10,w1,w4,w2,w3,w5],[w24,w14,w0,w1,w4,w2,w3,w5],[w14,w0,w6,w1,w4,w2,w5],[w14,w0,w25,w1,w4,w2,w3,w5],[w14,w0,w1,w4,w2,w3,w5,w18],[w13,w14,w0,w1,w4,w2,w3,w5],[w53,w14,w0,w1,w4,w2,w3,w5],[w14,w0,w1,w4,w75,w2,w3,w5],[w33,w14,w0,w1,w4,w2,w3,w5],[w20,w0,w1,w42,w2,w3,w5],[w0,w1,w42,w2,w3,w5],[w339,w0,w1,w4,w2,w3,w5],[w0,w1,w126,w4,w2,w3,w5],[w20,w0,w1,w89,w4,w2,w5],[w0,w1,w89,w4,w2,w5],[w20,w0,w1,w4,w2,w3,w5,w94],[w0,w1,w4,w2,w3,w5,w94],[w295,w0,w1,w4,w2,w3,w5],[w20,w0,w1,w264,w4,w2,w3,w5],[w20,w0,w7,w1,w2,w3,w5],[w20,w0,w10,w1,w4,w2,w3,w5],[w20,w0,w6,w1,w4,w2,w5],[w20,w0,w25,w1,w4,w2,w3,w5],[w13,w20,w0,w1,w4,w2,w3,w5],[w20,w0,w1,w4,w75,w2,w3,w5],[w33,w20,w0,w1,w4,w2,w3,w5],[w11,w0,w1,w44,w4,w2,w3,w5],[w0,w1,w44,w4,w2,w3,w5],[w19,w11,w0,w1,w4,w2,w3,w5],[w19,w0,w1,w4,w2,w3,w5],[w11,w0,w1,w4,w2,w3,w5,w40],[w0,w1,w4,w2,w3,w5,w40],[w135,w0,w1,w4,w2,w3,w5],[w107,w11,w0,w1,w4,w2,w3,w5],[w11,w0,w7,w1,w2,w3,w5],[w11,w0,w10,w1,w4,w3,w5],[w11,w0,w6,w1,w4,w2,w5],[w11,w0,w25,w1,w4,w2,w3,w5],[w11,w0,w1,w4,w2,w3,w5,w18],[w13,w11,w0,w1,w4,w2,w3,w5],[w53,w11,w0,w1,w4,w2,w3,w5],[w0,w1,w455,w4,w2,w3,w5],[w121,w0,w1,w4,w2,w3,w5],[w238,w0,w1,w4,w2,w3,w5],[w125,w0,w7,w1,w2,w3,w5],[w125,w0,w10,w1,w4,w2,w3,w5],[w24,w125,w0,w1,w4,w2,w3,w5],[w125,w0,w6,w1,w4,w2,w5],[w32,w0,w1,w149,w4,w2,w3,w5],[w0,w1,w149,w4,w2,w3,w5],[w32,w0,w74,w1,w4,w2,w3,w5],[w0,w74,w1,w4,w2,w3,w5],[w0,w1,w4,w115,w2,w3,w5],[w32,w0,w1,w4,w2,w82,w5],[w0,w1,w4,w2,w82,w5],[w32,w0,w7,w1,w2,w3,w5],[w32,w0,w10,w1,w4,w2,w3,w5],[w32,w24,w0,w1,w4,w2,w3,w5],[w32,w0,w6,w1,w4,w2,w5],[w32,w0,w1,w4,w2,w3,w5,w18],[w32,w13,w0,w1,w4,w2,w3,w5],[w32,w33,w0,w1,w4,w2,w3,w5],[w164,w0,w7,w1,w2,w3,w5],[w0,w7,w1,w2,w3,w5,w83],[w120,w0,w7,w1,w2,w3,w5],[w0,w7,w10,w1,w2,w3,w5],[w24,w0,w7,w1,w2,w3,w5],[w0,w7,w6,w1,w2,w5],[w0,w7,w25,w1,w2,w3,w5],[w0,w7,w1,w2,w3,w5,w18],[w13,w0,w7,w1,w2,w3,w5],[w53,w0,w7,w1,w2,w3,w5],[w0,w7,w1,w75,w2,w3,w5],[w33,w0,w7,w1,w2,w3,w5],[w80,w0,w10,w1,w4,w2,w3,w5],[w106,w0,w10,w1,w4,w2,w3,w5],[w106,w0,w1,w4,w2,w3,w5],[w24,w0,w10,w1,w4,w3,w5],[w0,w195,w10,w1,w4,w2,w3,w5],[w0,w10,w1,w4,w2,w3,w5,w64],[w0,w1,w4,w2,w3,w5,w64],[w65,w0,w10,w1,w4,w2,w3,w5],[w65,w0,w1,w4,w2,w3,w5],[w143,w0,w10,w1,w4,w2,w3,w5],[w0,w10,w6,w1,w4,w2,w5],[w0,w10,w25,w1,w4,w2,w3,w5],[w0,w10,w1,w4,w2,w3,w5,w18],[w13,w0,w10,w1,w4,w2,w3,w5],[w53,w0,w10,w1,w4,w2,w3,w5],[w33,w0,w10,w1,w4,w3,w5],[w24,w146,w0,w1,w4,w2,w3,w5],[w146,w0,w1,w4,w2,w3,w5],[w24,w0,w88,w1,w2,w3,w5],[w0,w88,w1,w2,w3,w5],[w24,w0,w1,w56,w4,w2,w5],[w0,w1,w56,w4,w2,w5],[w24,w0,w1,w4,w2,w3,w5,w76],[w0,w1,w4,w2,w3,w5,w76],[w156,w0,w1,w4,w2,w3,w5],[w24,w0,w1,w261,w4,w2,w3,w5],[w24,w0,w6,w1,w4,w2,w5],[w24,w0,w25,w1,w4,w2,w3,w5],[w13,w24,w0,w1,w4,w2,w3,w5],[w191,w0,w6,w1,w4,w2,w5],[w78,w0,w6,w1,w4,w2,w5],[w0,w67,w6,w1,w4,w2,w5],[w161,w0,w6,w1,w4,w2,w5],[w0,w99,w6,w1,w4,w2,w5],[w0,w6,w1,w4,w2,w5,w182],[w136,w0,w6,w1,w4,w2,w5],[w162,w0,w6,w1,w4,w2,w5],[w0,w6,w25,w1,w4,w2,w5],[w0,w6,w1,w4,w2,w5,w18],[w13,w0,w6,w1,w4,w2,w5],[w53,w0,w6,w1,w4,w2,w5],[w0,w6,w1,w4,w75,w2,w5],[w33,w0,w6,w1,w4,w2,w5],[w231,w0,w1,w4,w2,w3,w5],[w188,w0,w1,w4,w2,w3,w5],[w0,w25,w1,w4,w2,w3,w18],[w98,w0,w1,w4,w2,w3,w5,w18],[w98,w0,w1,w4,w2,w3,w5],[w13,w0,w1,w4,w2,w3,w5,w18],[w13,w0,w1,w4,w2,w3,w18],[w0,w1,w63,w2,w3,w5,w18],[w0,w1,w63,w2,w3,w5],[w33,w0,w1,w4,w2,w3,w5,w18],[w0,w1,w4,w51,w2,w3,w5,w18],[w0,w1,w4,w51,w2,w3,w5],[w0,w1,w4,w2,w45,w5,w18],[w0,w1,w4,w2,w45,w5],[w134,w13,w0,w1,w4,w2,w3,w5],[w13,w165,w0,w1,w4,w2,w3,w5],[w165,w0,w1,w4,w2,w3,w5],[w65,w13,w0,w1,w4,w2,w3,w5],[w13,w0,w1,w4,w26,w2,w3,w5],[w0,w1,w4,w26,w2,w3,w5],[w13,w53,w0,w1,w4,w2,w3],[w13,w33,w0,w1,w4,w2,w3,w5],[w122,w0,w1,w4,w2,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 10968 [16301027402284994123,359761186828464373,6295532974054171428,4255377722568794711,1949533205802676450,3600379631279042530,16321313397762224615,2644540084885872185,3613210074118572850,16373737714449524278,3616983365431734704,2531906049332622306,801140521156276457,3616986439163018255,2246794508502209138,16346956308232740415,1946122260095054386,13673740853759061442,2615259531441090084,1021111754558661406,155135744035135520,2243267749935718434,11543574607847886596,17293909433842626879,2427522669777453269,3318906832590154019,18246113673912395266,5832279433079747331,1907713148891158195,16330322600854094768,12817993251586225849,16346978598845817779,8080573865500930159,2337376307884731911,5423542444097667804,8123088427868213762,2315890562070348514,2170773563967938574,2644706355891434208,17573691701108548462,3553114379928265356,17663106682885240606,2194910479126777667,6783456934702985698,1981060167362093643,7059144144312988130,8072524459785717616,5828380170538605282,16312286623178051810,3157835138647646789,3316144691439274398,2531925691121832421,3800392338011548491,17357835097649365979,12847978359924507536,17429848972845170100,12899040649283318548,4674630654201673591,13326555346755391037,2644460851775352835,8071297293839041075,3462760005008601095,3472328296227549232,4013235094517985310,5787190923603178560,225027152591717749,1436713204108547853,706917534002062320,234029333948400720,1040439199959915527,8045601240078835621,531272954822369282,4967562683013071151,5725746407515978576,5405641282322673669,364211034953921026,12698744694489804896,338362724784599041,3318976032927777355,16172704452284955906,1174606967895035388,373517410060927920,2316169631246917406,2729273707394953440,11746343285814009888,2453906573613265056,3977709604679707,216748728640471115,16086297465376411023,12686724830129947472,17428960305091649027,17460700949511331907,2450040661429575748,3674974682512949760,18014529355274022656,9291031880968429654,16151305606581060816,1957155119414784168,3580836843904564482,8877637142222957360,14997890760399125787,1006906167972275391,10555123543403724117,3459014633245573266,153211379133710880,146685709438214178,3472328312070276867,15682197828677680,16298775957194596867,16322442658346820144,16304123677054732784,16174401466615873615,4787334306683133474,5931929493994398290,8022093091507097266,2532339055433373558,13615352908003747621,3324833171409947123,2572595397220707878,3373157577374103326,4634171318476675870,2513139453018702898,3634412802076275614,2531922542259450659,2531906049316890894,10734691608783186739,17616805638631075378,3325360983385633907,1022793080384665523,2965944861467030063,16318713514704199225,3327244429608559170,5696529122294900815,5116368608307514924,2513061584484566896,3459712460354872094,5922852408109716034,5016768347744488530,17587739434488167615,8174441481702417636,2463804427949216306,1019872759567622927,8227372222468268191,2309820699226549327,517917462346784878,16082002563879199344,144680349602817872,1946155029346000930,8009459384783501042,972620242062607112,121679660563039246,17438748039040873035,8321365747777413856,477266056754270707,15561907964900159235,3324885932394429185,2171594989046672934,3369299036990487355,5116937054860485678,8286674140504393584,2742180625821607680,2466690716154306318,2163383702325879319,2337491558902935042,16303640127865758466,17662595822217388688,5323924235279721049,4901112939347594210,16379597960932905696,17956745150003861680,14389250858958467113,149611594441536308,187218120824382210,5268930715973023664,12974319048597713668,868084497357558859,17600089610601696832,521014645688086627,508272839246233607,15851070792323762076,5332431259899234805,13182107441208247300,2295692343031200592,459895941689225223,12947856895871524736,589410809348689923,2234639869644046862,2306406139818805001,16070825473361448719,1201607881202207824,16496967164427805936,5827377159846528480,7148953196543653628,16109924674465403702,4268904136078206753,16364736477117756219,15352200491804353264,2965540223613602079,216188414577848329,3975984101523490,554066106173758978,482729902768940638,1706868329060978480,16285860916759639520,8215377356516411125,16341295728115712626,1005114366439966707,2871593679120748517,4359251614189543198,16705812418314560331,2324459329789968146,5404922842930357250,2318367607072284452,4901075417812705312,64180903006303298,2765460881937719367,4949513384207103042,12700216320584490772,10534512178908562433,3761032885386248818,17510264791683358519,15123723920978498333,8278543221729151778,17501585871338336542,9447974166649496262,2525994725846228466,1941949393568508942,5630822060722889591,15124014630863292076,16074102565318948018,17384421245402070833,3252191860289077015,15164308455237496098,9435620302180724002,7214195061061531695,17960882547461682351,2534754593375956826,8321434036151789353,17862434953769485043,3325963159198377866,16078326901024171808,4033078392949449312,4980404148881562355,3980660154222377279,16069416105799837518,2477225046953632352,153159779854852128,18306855954356904475,1198506203079111301,743620607722587519,179866936065182448,1334736889766814500,17849701503753922655,2233963474352042871,17380317863289167674,8579480510582948058,4026787742487824098,17449336883350565346,18082040339529654945,8578019666381791026,517917133068182240,17369241499742445936,4552613549845897755,2821262372737507112,2525997538991808782,2492726387257875246,4247143264160255543,9155295835172250914,14691395255688105508,5935552895435513386,16522567660776677150,13669387402142359187,18433009789227548084,4123380466155009225,428874352318460795,17734599030850925247,4448909760442616795,12932992000547069503,833375111286610749,8506719943024664799,1583322161357373195,17849936579755306559,16103732562992264717,17945603962742633841,1691958708116126179,9736210060420362609,17415216682773903121,13199576373702383434,6285647664293845747,6980431836429416279,8463760621922178904,1833491804917665397,16080994336483709137,1202690996132599904,13045610157015169215,17349869015142818130,508655085996398365,12948131071108274928,12757098912871815955,13407205047017349553,2426365705727287545,17992829450402730801,16256861474378561309,10805940214459009748,17445537697844408576,2157789647847225117,14204115858820816648,4043654126840354301,10805366185391760562,17409788608293619647,14027628179076735399,2157430717090141690,9168135919386091368,8755524926295894014,16078425164210929521,11460677949617732225,5425445764713097215,1203359069397328146,17294965038400401783,12948131417118654330,13366416164871150355,1229147072016675249,16117071477815065584,9358383207819377521,2157543126009437982,1216554301259898872,12442340606924099147,1809867680104129041,17429257241475737361,699863053677559936,2662102376067578640,11190301655100405039,16073881492615754207,12691709036919135873,144680349439033892,217338540422464002,4763416431285268548,4115714063064776786,329289692509900336,12689738231550014583,2315890837742033665,7652608234961691,460741873727709723,2158072175056060966,4283054341043117929,2457559877539704891,144680345690833440,2765360932912738843,761635256549347807,7075747711524275127,12930743942800192114,3472312812063895553,2463539572569403426,3706518821870395443,16285581608160002480,657560867946111491,1418690007406686822,4262414206145411952,3459242677817684482,16072824519159447987,2670116769872357521,7197420775830332686,6128433581259791330,3701965903187825376,12692038279404126770,10635564925656309232,4292457318029919123,2175535694856925489,1945584826518087266,153369206487976377,2306091516036718064,8574906613107130880,3472328296356647168,8774050223551537200,4629765292480204859,267695912957582832,4268006187331500917,5766585574637831943,4277875281362137147,411429318811794176,12947852991212159233,16330316270654435331,2159232994745922098,2471073089771930361,2314325604220018208,8071347736451952678,297851134838677983,12691789170572673058,167460990326010436,4630230390165078530,292175906049557540,7353885963581628895,3484130198249489442,477908299116098371,12703249030432126071,9368193603474692868,2810522351319610235,2464091190918791182,178488082499571191,2170772411879457762,622023895733714464,2643650562266892144,144926636786207490,2775909390040039938,2157239823417343922,910253909478472618,121615037414563703,9284766507450282059,18087317716358570463,17356880720445878751,2964248349297875741,70710931606218791,3630731582109650867,2531642162515448034,16072944864420049458,16375901446139487153,8896679773054115314,3612303744750968593,2963693061653541411,3580611777745063457,1662825648259025678,11664057157386452519,2466690715802111527,7937486734728572453,17799073598755773985,3330942086738381341,2535004481754526464,17443094982631339811,16078537723470387997,14564062555949710001,16130519411763306359,2500081026432376497,13701945761989882641,1020362379728195108,3004427969215405609,2478917494821675602,5835290680444436006,3891222229876551173,3616966773598004003,4585191311038078731,1024202790839454009,3293163897627036795,1289009379812257824,7625598472446515,13969888074743544091,2504528059426670513,7723683296508641312,39541737929962240,2307162431769222641,8071297293747232770,3459677124609118215,18090978409793468128,486915821465289183,11664068643424551391,50066279217905420,79726710471265413,8773141062104250289,8773258785361281503,1154900196157845727,207536672570691664,320001318605157648,108391153363173855,2157470799342076176,30150739412148251,144356109719714619,432428028138926082,337772179701498800,17301528367530646414,13969885675936324637,2643615188887040010,16157259542127378464,2157242227626810864,16941962356533690491,441355100023161344,2162017043193201410,2643615191530713094,1369200273096638496,1153960545429091072,2440988382688452609,3459641928512111105,2458492744788810208,16505175402484241813,2676999385003234965,2676586395008836178,5931849092015645989,5902490807940829778,16806960916777058783,144680496542129745,5774180009275163138,5932688925612986402,18166947318511850021,16068936932467363984,4677832831730188753,2159863669534834784,11295554570250477373,2158862352610493785,7079186795666100333,7233922730121043442,16540909926899312363,2676586395008851493,5931894172966789714,6384306698766673186,13627314018147029471,3356277997381754454,10589169271247034546,3429824927217817081,11435416367031463833,16112028546518246082,11511727999917268417,1108150370621313503,15122912695054784694,16135586015923374956,6986280292577755089,2158456731351441887,2158316995108271134,7812785245435380814,360853007758647775,536174058085302789,17601480563628360164,16275732005946099469,10416987431304037383,10995589705248202896,306320163752658944,8133338237459432462,8133377810833697944,2158805447843618824,69003104649409966,888892607571762677,6827984045017784517,16072883977573159391,16126860232541404129,2161694698050026977,17428719517204340495,17428718480809647937,17794248797936803652,2328396226257542912,12707761425979924560,16081899134610976261,17323196596566592112,7567858089351716125,6558759510523109126,16094468345362773056,17428759035642577393,29754681776670216,5040337776327131238,145525028439066800,12155770147467904581,207692550755450984,4900745284762526724,4629771400364048448,2158455702646556916,10304245802565910687,4634396559747380320,2328449107041997908,2157336381998676000,17428859218400198141,4902689178310647052,15005153653114277695,4435833489004190473,6930228319973247448,351807703795618271,15272233679177248829,6961731412375313913,29789849038241856,2595486618618298470,4899950487833276895,17230192611546435136,12989794545201836511,9225639187955330549,3317475112240542432,12131441444754682980,19144972419072104,6919318664737195012,10484625323702550542,3356697284856348895,6990395185215945051,7227826298749359714,17705560634430718687,1037732157274677021,7591826183874635109,17879326049974644329,2157270178162815021,64809810691899645,16789858783044415887,3317192534948448512,17781900627948769510,17428676503839727133,10488721002019642118,6919333777301227867,4123097698332946659,206938223187915577,10533411772484497717,3310347724732435241,12746133174046624608,4854230462567526576,3940899551811548851,12912438139283388339,4567176909747338685,8625390722004957107,16396366757716150199,16308627286460512432,2814225360786171568,1949539681495295758,17934022163177517794,16690390758421860397,2935224216283262449,3310392292110885790,4901112955378812112,292174182631081024,577446873271939083,13294824472774221835,9286156398277554360,306319559851245748,828671722393886788,800790858761452032,3178057759304913163,7353074303897637265,1158233317001202587,12745639725708194225,12709208661910675216,17374240691595886344,12808792254320445480,1230290842272587536,2200854013472873230,12882981684454372459,7711019224120953600,3543761921088631812,2161922111645921659,13974687307790811791,15933164079729877984,1359823275726901120,365599714117951236,4625267645621546480,2949877280716362139,3320984737555844880,1442009262291943612,3310393949189578515,17852815410375876465,854330511448540609,833362507657752851,12732093390184963851,9273222453903753400,17296937532974433736,15122983292423049517,2369075857161520590,9657549392019738704,507517712607342770,16077300643632447767,11957074671759264786,15072976274708202208,11957304598101819568,6881793873428744799,3530840800597377306,13937308495388946907,16261355945256372498,8205553622850743795,13177967415500934673,10019973402620780304,157048612818983089,207037320960871185,15294557563108020410,1639041009292409841,1013804555144573137,13309556566312860427,17920122965210804405,16483489177553027373,3310445691241835280,3116739294261272850,3311293894913773503,2287594486417633570,17325612964315729166,1401146235463708717,1374630330831498014,17332998237282789809,1808672073867874605,17573591301084113712,12109599959944994333,4714996889789926932,7718907919507961791,16212977604625434806,1172112509331627841,16231325790039499777,199455000981533840,932472945182257328,12343319505410383681,7717950450227206964,835903410847035419,3310345987007361963,16069986155494879633,13074477101511281666,4255918412849738010,1779028702748414267,16275965132778102555,17298622490869239284,3459120832551264813,10022517837733412273,3312697884185543100,1016334746578522498,580702196487741772,13144231469601648779,1157711256433332232,1008910774699114772,1441638685522666207,72340172888608769,16081793243723557633,1014119281287761792,2166425695385860107,17874825262477159920,3310444247273987613,3314808613348700210,1153220576593108865,17942904144035710208,937557070268340493,4026413977368004464,16155784260856328240,2670111478379118645,2381884194596725646,16303629945788358414,1805368280231436857,2512850481659961138,208137130816337677,4908994306719614768,383056686000375405,292209367687491812,10416881871535153887,307054636119921376,4935955137000543296,17344171697691496000,13330667457929095437,5931894172463308800,5931914865874719314,16092650561460130386,3311310306303885618,136681155551188019,1228113664628870916,4657551806208248900,1156656417528753934,11534246481074793968,4696692563866854128,4688321997141443648,1248392037531721217,4698284874535308,14920934934791127057,3398858322615676401,4331884288242946266,16275906735800367889,17587701193565481798,3124955743582778157,6774224879491296017,12750304038220271096,59106579733032442,1216042285318483441,12380949532016384224,4469734674335313931,17298344495490109663,3665649185114349777,567980790382920201,1216022454113734136,15131284451698348203,4619289145695551712,9295449224400867739,12325821249518437890,12695836100932930225,15127878124647224090,76596654259586053,847878637419390018,806952560580973633,794898746862078644,4630831002126651408,1203270633191915780,3665667313696772273,16145405832383434269,14319489791298229,1009087864526016513,216455361400524292,4634274389084209409,1006432330347326960,16429348804177760377,16069130186388594512,1005112644941908530,5243366448007512201,1228657940768072065,1445941629428187392,4785146294219232,16104879284927806977,16145686392771510834,1576277531291553815,3499443008342922208,9225175098761871536,16671897681081055,640038383857642993,11028745463113056558,16270398982487667168,6836834638150636882,13696992461341422305,6908894230951632373,6569438745856327248,8871555193325835703,17799402203486565087,11310532170476518429,11245024897859700085,1783952641505959447,1013664917034242277,13451722075610956511,16114338039679487474,6779372173356503874,6065769548268805141,11527865881215235041,12545183439908945848,1562997255617351903,12543284592904115470,16081810984899043115,1015686918597123634,1014732770340322837,3107097969694794075,16225112766499889850,17411675624759489210,16076092895825826349,10439095546523096642,6628060600095149596,890338464960799006,16229757101384094177,16554636154715903410,16145648864200703505,360637619199542210,1192912601710313951,1157491628682639422,288512556273762560,1514810424124760325,1225226493070737422,63529979154026512,1175738961033933745,12889319786119303182,16229584571442726914,195924046582505735,4472087911328514305,3310393467900793088,6561212153632907732,4818620776102056161,12820074809410924062,12544129017545888229,16095321796482555739,16070251945134006082,1157566233067978834,7931880048183808736,1250594549097631760,16105171403595059536,90073096449950193,720875012105691393,580560689496609776,288602969899862207,16081820010107585796,12987046261293058370,4900745288522527811,1225264977036772416,17605714441945387231,75511934232831277,14992835072848950288,4984904590301589581,9583959148576103696,80522592418902107,91204845458238961,823877552916611807,3314943384422450063,3310196388503031355,17578076626998988964,4102841898420526904,17383964999130686175,72339142030659896,3312207168954997841,6561199578699325829,2166395445382615052,63343220806782989,1360104750524870145,1172066480511508801,1225047354281885712,13814545546304741632,11392790800448229861,6584014121299075387,13466261161926254878,5769308966135665941,16225888975675330576,3320753888659783696,9226202123414277648,39991097939726352,1155751613293518721,12968602496082655,2323892738155675873,1306059422776205552,17369856362495881760,16149925994719925549,144680475030626544,441390219357323815,3316742818129576195,1153220584136509154,288523602701062176,1013325386999730689,7052654677637205520,16096674377769160800,1229204380371519473,1154857942213787920,6946204359627702382,5061487085929667568,265730386829574401,644541843594469190,1154118052447797316,1459170958200148321,17573120513881932830,12686658803847946417,4818913302518517251,17318011833546572288,723443532519381517,153369160850629343,16285264751410414594,72661235098853632,144682536346377218,15856613546438697474,3472303959899775008,7936152295108173680,4469541649112773120,4251788233148859905,6919235486874329104,6919323842974506758,16069230524589368031,316061467938915426,5255795520450529286,2163212181419126843,11568351608509276383,289360950126838704,13130823006249304132,10323376539570690920,4611936708298257332,396843467824635396,145243553389387915,4901112939186226245,13308686930649572352,5063735279237144456,17609081738621562102,12656015568823853,4644950592428729039,2604248463274431552,2676586395008839205,16092650380461237573,2604819962158989906,17970177410861442341,1215994852204250669,770643370850652176,6922050082284240912,1153227194617966064,1157707681242148880,1112915775020138512,5715876666926821515,4687755593225486788,16088422923755450593,4255907760840132194,306262374917083451,5360091979792985876,5711517465355530993,800685925279581254,9358210991919945906,2022429714043093271,13015154388629045727,801100077563402489,18099759450634338625,10025207616784044466,11173625360837978294,12758948543481322287,12325152110920665936,16153876825865176545,1157574766404616945,17311907362897125536,4629983008676398184,2030860653027213316,17636927440311452033,2030918597441779245,1441444775503921198,4878554407811206414,7562743819429666565,1837996151382850607,17373870174166411505,12618519010204573544,1446027312696063412,12773947919368959163,6582874158241526034,6929665376327305953,16129129624468783232,7124430743609020002,16150155567981522959,17325355660378906752,17009535043156089357,1670255126315921632,6986197792256290928,5621530342937075184,2323892740775715039,2454477327755649632,1062884765726679600,2314888605711073538,2315109753375818242,16100421653687562754,3603000797970236498,1432162303762169902,16068861316226383968,12685145948499609106,17861294427045178864,17370791540319586093,17343377631442869008,2373976560890917165,15572868493473099249,1134658551510674928,5971680069082439697,1401427995296604405,1155930934223007551,48168440477858619,13380492583679151503,13045557876072952265,15114440087069371152,16073612860343828753,2166529461325511921,12761251768306808491,1228955990643118266,1110614543885755103,840784519890340641,17343814730289052081,16235675715816370477,16222230708032813745,3320686602806696624,1360339073002581488,12755164871763822081,4901112938175140099,292805461487453248,72355019969922590,292751843984162875,12682947329201889348,6945923090811457546,1157520959062675712,1157442765422860000,2315413227159805968,1017829046963150912,2310384336407372304,5976312165308571728,3468352315882086434,1162034394687500322,8443669863037542434,207482271772313456,1048848]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w122,w1,w4,w2,w3,w5],[w0,w194,w1,w2,w3,w5],[w0,w41,w1,w4,w2,w3,w5],[w0,w41,w1,w4,w3,w5],[w0,w73,w1,w4,w2,w5],[w225,w0,w1,w4,w2,w3,w5],[w0,w1,w4,w2,w493,w3,w5],[w35,w0,w1,w4,w2,w3,w5],[w135,w33,w0,w1,w4,w2,w3,w5],[w244,w0,w1,w4,w2,w3,w5],[w65,w33,w0,w1,w4,w2,w3,w5],[w0,w1,w429,w4,w2,w3,w5],[w156,w33,w0,w1,w4,w2,w3,w5],[w0,w198,w1,w4,w2,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 936 [1329179896715604546,16079650429015822946,4284195577903781666,2747519192879162385,2676581996946139873,2675461788423759137,1446080089193521445,3161918438998889183,2189246692083179745,16246504701944208881,1589227570183673526,5072441992286436882,4473114435956878321,1761715642560818710,12046553196539620849,12389796274067149286,5760631031344488769,1241651312674673766,12948941182115123556,17430820815783685907,1253720825963555101,17752651065242358971,4690818829237092397,16297988708996879937,16292021065829376579,16307782812852871728,2819878861661200912,3310481159407673694,11392385318156036021,4620694367665938912,4901115825315991584,4901057757443046464,378942359109239040,4683762742623355396,17384193649771811004,4616207575552157485,16082199096735109216,2486795485442953346,2169251444977459425,7053010529284107179,13399197212608632420,12802345792377750239,16582304362938831795,5971521020054125233,6995798201186968508,3320866299871041121,10024433366659368192,45581358604726528,72341273104748033,2306124558513675777,154673656537285122,153406203079295202,2162011499466392097,1009371534766244354,2512745375541101057,7936152269333991690,4611967566423659008,73591271302653152,72354467513352193,72076689479368961,1513773552226996798,4467853409152141749,1157707957966750740,5913508889755914254,2166337940792675856,1175968400097091088,423620381384904720,461021561920422160,42271759759761296,94024393269707697,1576277530754682896,2162011516646199297,1432162342678855835,1013328745586500011,1157442765375671824,76732168800172048,1216139222474350849,76565458575036432,16]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 164 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w14,w0,w1,w4,w2,w3,w5],[w20,w0,w1,w4,w2,w3,w5],[w11,w0,w1,w4,w2,w3,w5],[w125,w0,w1,w4,w2,w3,w5],[w32,w0,w1,w4,w2,w3,w5],[w0,w7,w1,w2,w3,w5],[w0,w10,w1,w4,w2,w3,w5],[w24,w0,w1,w4,w2,w3,w5],[w0,w6,w1,w4,w2,w5],[w0,w25,w1,w4,w2,w3,w5],[w0,w1,w4,w2,w3,w5,w18],[w13,w0,w1,w4,w2,w3,w5],[w53,w0,w1,w4,w2,w3,w5],[w0,w1,w4,w75,w2,w3,w5],[w33,w0,w1,w4,w2,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 164) (nx := stop_x_8) (decHints stop_P 1234 [16944731827303812939,15470746493308300157,15410116948376106679,1094921956395562455,1089390740296619991,13046820692638885043,17526056058959367972,3405268788094942144,2214571600362013680,5709543013202340818,15124410326883154736,3366404157313329095,7727719003387841887,13478935573568908157,12176829111955324347,17455808656381516669,17362472446150253452,4548898471699209803,5904760961869038387,14036645880667587572,2662169228809801516,2645500507401183731,1656866309046465055,13241404440218184591,15626279850695532772,8013296393065012008,13564611504484168114,14120261647263512036,10190356449800401422,15632961210879104335,17477670613100471407,7725559630780428995,12804379271164235054,2428098745174518001,12856424203916587755,13525078356041633590,2644934252254507953,12726947718062040911,7075751066372610547,12914946187953120178,1966698764424125235,17455712939598860875,14045371207007260473,3156802003740610343,18136765063387920415,17430264057255206785,13395041339610909520,7912581435942548659,17964634531385445878,13267465910948872065,4262132725119415281,1960107633523450466,17852747982235181811,1512382302612426704,17712928695034051855,18289066372389467600,14650064918239177680,17699002246001687639,6300366546643217620,10880502665828066805,17782356941333722783,17915132810174098598,5466163755979889441,3232226477550188815,14822685470194887643,16626655199272172980,14037353689392857792,5529028688910350007,8222994278487182523,3178412105192111007,5508451991403285839,18312163687024348319,16339592444527591382,17590581220875822769,2161340016808919013,13742407535163239219,2159410264828406606,13478864970114362195,11496672929149334715,17623462718656682831,15816436011827769334,9154113699595071974,15480249568074896635,1943517535380925254,7728932602069436612,7749686837221690398,2159985309404531806,908871678092614660,17996623552439913628,16195203443151838233,2878221330897182193,17349627041514013151,1941281085377612918,6555343160864535727,1949349388533849612,17632082106745834254,5701110792330022721,16263030117671739638,13240831113596878547,16437559981940060385,1016471072683003419,9173073614485227254,13307885240560841648,4259872114193883873,143486543097371422,13609257733591129190,9159041800902394803,17635465292844145395,16293447316162957057,15254738955901160388,12911718915275430732,4251950011497181921,16103748505228654139,13149471557034046545,2003322537293578750,7729724707627630524,4268230589519034100,11897942523073338317,18139606168062147387,5470938734523313571,17081620638713465836,18279966773819127420,2161357748156738435,4602077516165668102,17024731118048195322,16053853611807827693,1991997043287241661,12382364458535186413,4268167928397082539,1959903936804281821,12952025893618956415,15941401126841490275,12948888730603596571,17415899909352370913,12817733623289167621,12817720350500568766,16263271331131406006,1988325705829299121,5112120296001847054,7053114082994376013,17560745824011314847,7041517853393959770,1954064288815397662,17460283116405603166,1581243615977530978,2169360884771265307,1956234465305328118,7706698991742858079,1953262299017584187,1975741147724324459,7714133152185924366,3815779710800698142,13779876679415450445,8024287956913980404,15124913404120003807,15124133386414831556,2293440857596719860,2192078698969027574,18248334812269229871,18140330691445857058,12642433077322148795,5184126060500071351,4268131455146770351,2191972047514919350,1953272628905712411,1784635]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 15 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w1,w4,w2,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 15) (nx := stop_x_9) (decHints stop_P 46 [16954903930091123471,15327390788006915915,16047652648541877429,15568780545238363834,1121672349567766773,12979126038552113660,130416313078]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 14699890474499674547
def wit : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [5, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [12, 1]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [15, 13]⟩, ⟨.not, [8]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 7) (p3 := 55) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127684__k13

theorem PEqualNP.Outside.V_meta_127684__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699890474499674547 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699890474499674547 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127684__k13.upper, PEqualNP.Outside.V_meta_127684__k13.lower⟩
