import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127266__k13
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
def w1 : Nat := 12297829382473034410
def w2 : Nat := 18446744069414584320
def w3 : Nat := 14757395258967641292
def w4 : Nat := 18446462603027742720
def w5 : Nat := 18432388630850633676
def w6 : Nat := 18374966859414961920
def w7 : Nat := 2459565876494606882
def w8 : Nat := 12297641735351828480
def w9 : Nat := 18432107379212156928
def w10 : Nat := 12288259087233755784
def w11 : Nat := 3689348813882916864
def w12 : Nat := 6144129543616877892
def w13 : Nat := 18441958926089912302
def w14 : Nat := 12297829379609722880
def w15 : Nat := 18422818335611355050
def w16 : Nat := 9757796331596458
def w17 : Nat := 9570295239278626
def w18 : Nat := 47851476196393130
def w19 : Nat := 3684563667122271010
def w20 : Nat := 14766965554206919918
def w21 : Nat := 2863311530
def w22 : Nat := 6144317044709195724
def w23 : Nat := 17216961135462248174
def w24 : Nat := 18432388626559008768
def w25 : Nat := 18432332555757604044
def w26 : Nat := 12302614527228248064
def w27 : Nat := 15987178193492639744
def w28 : Nat := 6148914689804861440
def w29 : Nat := 18436892453817352192
def w30 : Nat := 4291624908
def w31 : Nat := 18437173774177533952
def w32 : Nat := 18446744070845125956
def w33 : Nat := 9607678634631714
def w34 : Nat := 723401728380766730
def w35 : Nat := 1085102592318504960
def w36 : Nat := 11578931322440163504
def w37 : Nat := 12288071586141437952
def w38 : Nat := 12297829382304604320
def w39 : Nat := 18085043209350738160
def w40 : Nat := 18446744073456906480
def w41 : Nat := 18422537230001766400
def w42 : Nat := 17216923606038006988
def w43 : Nat := 18446744069416812578
def w44 : Nat := 2459565875921944576
def w45 : Nat := 18384537154654240546
def w46 : Nat := 9838263506551089834
def w47 : Nat := 18432388627989550404
def w48 : Nat := 12297829379611951138
def w49 : Nat := 17352634144442609872
def w50 : Nat := 6144129546477961164
def w51 : Nat := 6153887339948474350
def w52 : Nat := 17352457672826310736
def w53 : Nat := 6153699838856156518
def w54 : Nat := 12288221703838402696
def w55 : Nat := 17362215469157907194
def w56 : Nat := 18446744072277895850
def w57 : Nat := 12302426809957023744
def w58 : Nat := 1084258154755919628
def w59 : Nat := 14757395259540303598
def w60 : Nat := 18437136390782189568
def w61 : Nat := 18441677528422547456
def w62 : Nat := 6148914692668172970
def w63 : Nat := 18445899635641872624
def w64 : Nat := 66992066674950382
def w65 : Nat := 3674993371882992384
def w66 : Nat := 17362204439681888498
def w67 : Nat := 3689348814691381296
def w68 : Nat := 18446744069987246626
def w69 : Nat := 18446744072277852160
def w70 : Nat := 17723060866057041396
def w71 : Nat := 18085043209519168250
def w72 : Nat := 187647121205930
def w73 : Nat := 9570298100361898
def w74 : Nat := 6148914691152302160
def w75 : Nat := 1085102592486935050
def w76 : Nat := 18422818331321958400
def w77 : Nat := 18446744073706143744
def w78 : Nat := 11574427654260697770
def w79 : Nat := 17216698429492559872
def w80 : Nat := 71777214277877760
def w81 : Nat := 15982393049595305420
def w82 : Nat := 15987178196928613580
def w83 : Nat := 17723071895533060092
def w84 : Nat := 572662306
def w85 : Nat := 18446744073692839680
def w86 : Nat := 14355442855575552
def w87 : Nat := 3689348814455579170
def w88 : Nat := 12288259084372672512
def w89 : Nat := 17216961131453612032
def w90 : Nat := 17348130476347162572
def w91 : Nat := 17709549861013353924
def w92 : Nat := 18374686483949813760
def w93 : Nat := 12659530246579202730
def w94 : Nat := 2459565876460920864
def w95 : Nat := 14757395255531667456
def w96 : Nat := 17506321826814554866
def w97 : Nat := 18398892593229332480
def w98 : Nat := 18442521884633399280
def w99 : Nat := 18446462602775101440
def w100 : Nat := 4289396650
def w101 : Nat := 3617008641903833650
def w102 : Nat := 18432388630598185152
def w103 : Nat := 18441958921796059136
def w104 : Nat := 144680345676153346
def w105 : Nat := 3679778518645866496
def w106 : Nat := 6153737222251509606
def w107 : Nat := 17506321826780868848
def w108 : Nat := 18437136395073748992
def w109 : Nat := 18446744072850558156
def w110 : Nat := 4293853166
def w111 : Nat := 280375465148160
def w112 : Nat := 9851546877755374
def w113 : Nat := 71776119077928960
def w114 : Nat := 3689348813885145122
def w115 : Nat := 3689348814455570432
def w116 : Nat := 5787213828393574560
def w117 : Nat := 11578754850823864368
def w118 : Nat := 12297641736783462400
def w119 : Nat := 14902075604643794638
def w120 : Nat := 17216961134889585868
def w121 : Nat := 67555025218437360
def w122 : Nat := 1080880403494997760
def w123 : Nat := 2459565880215797742
def w124 : Nat := 6149102336926023680
def w125 : Nat := 11574990612635754658
def w126 : Nat := 14757395259825520622
def w127 : Nat := 14762180403150192640
def w128 : Nat := 15987178196995985616
def w129 : Nat := 18441715057846788642
def w130 : Nat := 18446687779573189836
def w131 : Nat := 18446744069425725610
def w132 : Nat := 18446744073706209228
def w133 : Nat := 2861083272
def w134 : Nat := 4008636142
def w135 : Nat := 23925738092625920
def w136 : Nat := 3684563666264391680
def w137 : Nat := 8603695420111484774
def w138 : Nat := 8608480567157347652
def w139 : Nat := 12297829382470762496
def w140 : Nat := 14766965550768717824
def w141 : Nat := 14974415777431342284
def w142 : Nat := 17216923602029379584
def w143 : Nat := 17294086455919964160
def w144 : Nat := 17364456273855836410
def w145 : Nat := 18229723555195321596
def w146 : Nat := 18398892597507587840
def w147 : Nat := 18422818335600213760
def w148 : Nat := 18446742978492890880
def w149 : Nat := 71777214289019050
def w150 : Nat := 1085102592486932480
def w151 : Nat := 1229782937960972288
def w152 : Nat := 2464351023540469760
def w153 : Nat := 3689348814168133888
def w154 : Nat := 5787213829741015280
def w155 : Nat := 12297641735183400960
def w156 : Nat := 13527462202737033216
def w157 : Nat := 14770906264011328764
def w158 : Nat := 14973571339666640844
def w159 : Nat := 17361657973812822000
def w160 : Nat := 17365863605790044400
def w161 : Nat := 18374686483966525440
def w162 : Nat := 18432332551465992192
def w163 : Nat := 18436986277376819200
def w164 : Nat := 18446518897160749056
def w165 : Nat := 18446556425156689920
def w166 : Nat := 18446687779573137408
def w167 : Nat := 18446744069416821282
def w168 : Nat := 225176545447116
def w169 : Nat := 13511007736471728
def w170 : Nat := 14411517948592128
def w171 : Nat := 14636694493986816
def w172 : Nat := 47851476185251840
def w173 : Nat := 70369817935872250
def w174 : Nat := 71777214293606640
def w175 : Nat := 722838769837279752
def w176 : Nat := 1083695196212432650
def w177 : Nat := 1085102592570949632
def w178 : Nat := 1085102592570953484
def w179 : Nat := 1229820467385204736
def w180 : Nat := 2314885530852139554
def w181 : Nat := 2459528350792613888
def w182 : Nat := 2531906049315840546
def w183 : Nat := 3689348814738567936
def w184 : Nat := 6144129546480189422
def w185 : Nat := 6148914691230946560
def w186 : Nat := 6149102338273505520
def w187 : Nat := 12288259087065456768
def w188 : Nat := 12297829382461893120
def w189 : Nat := 12297922840961417130
def w190 : Nat := 12302427026135973888
def w191 : Nat := 12302427028999241728
def w192 : Nat := 12321754755499010730
def w193 : Nat := 15987178197198101724
def w194 : Nat := 17207353456827616460
def w195 : Nat := 17362206638705144562
def w196 : Nat := 18084480250807382256
def w197 : Nat := 18084767257870336000
def w198 : Nat := 18374966859426103210
def w199 : Nat := 18377781652132396810
def w200 : Nat := 18379189048490131200
def w201 : Nat := 18436986273085259776
def w202 : Nat := 18441958923226600772
def w203 : Nat := 18442240478376099840
def w204 : Nat := 18445336677098516720
def w205 : Nat := 18445899635894321148
def w206 : Nat := 18446462601596108800
def w207 : Nat := 14355445718887082
def w208 : Nat := 14355447147200460
def w209 : Nat := 14636694497194224
def w210 : Nat := 72056494543077120
def w211 : Nat := 1084821113299406606
def w212 : Nat := 1148435428713435120
def w213 : Nat := 3399988123170644514
def w214 : Nat := 3689348814738554880
def w215 : Nat := 5787213829738918096
def w216 : Nat := 6867812751100892484
def w217 : Nat := 12288221703840639658
def w218 : Nat := 12297829381900372104
def w219 : Nat := 12321568203588894720
def w220 : Nat := 12321755120565660330
def w221 : Nat := 14738254669346963370
def w222 : Nat := 15987178194065302050
def w223 : Nat := 15987178197213830604
def w224 : Nat := 17506054705618485248
def w225 : Nat := 18441865175543753386
def w226 : Nat := 18441958926087684044
def w227 : Nat := 18446462594185228528
def w228 : Nat := 18446556426588323840
def w229 : Nat := 11141290
def w230 : Nat := 857879330
def w231 : Nat := 3438202094
def w232 : Nat := 3002396888967850
def w233 : Nat := 9570299530903534
def w234 : Nat := 9626370332308258
def w235 : Nat := 9757796329324544
def w236 : Nat := 1130139275798118570
def w237 : Nat := 2464351024113132066
def w238 : Nat := 6144110851919201348
def w239 : Nat := 6144129543785176908
def w240 : Nat := 6144317043278610432
def w241 : Nat := 6148820867675914240
def w242 : Nat := 6148914694096486348
def w243 : Nat := 8603695419538822468
def w244 : Nat := 9838263505978427528
def w245 : Nat := 11574427654092267680
def w246 : Nat := 12249977906287782570
def w247 : Nat := 12288259087235984042
def w248 : Nat := 12297641735436042240
def w249 : Nat := 12302614530091559594
def w250 : Nat := 12659337080425021440
def w251 : Nat := 13527612320434006698
def w252 : Nat := 13889313184910721216
def w253 : Nat := 14762180406586166476
def w254 : Nat := 17339123139651239850
def w255 : Nat := 17352369437018161168
def w256 : Nat := 17357137813043085294
def w257 : Nat := 18398892597261168720
def w258 : Nat := 18432388629420048384
def w259 : Nat := 18432388630852861934
def w260 : Nat := 18432951589394120654
def w261 : Nat := 18433233068665667532
def w262 : Nat := 18437117699084517376
def w263 : Nat := 18437136395073801420
def w264 : Nat := 18441940234392235758
def w265 : Nat := 18441958921798287394
def w266 : Nat := 18441958925232032972
def w267 : Nat := 18446744069416856234
def w268 : Nat := 18446744070272463650
def w269 : Nat := 18446744072852786414
def w270 : Nat := 18446744073703980970
def w271 : Nat := 2271914
def w272 : Nat := 2863267840
def w273 : Nat := 4291559424
def w274 : Nat := 150117696964744
def w275 : Nat := 2814792717434890
def w276 : Nat := 9570295407577642
def w277 : Nat := 9607678632394752
def w278 : Nat := 9851254819979178
def w279 : Nat := 13511007735423136
def w280 : Nat := 13511009079718080
def w281 : Nat := 14073963587174450
def w282 : Nat := 14355442857803810
def w283 : Nat := 14355442858721328
def w284 : Nat := 23925740955937450
def w285 : Nat := 23925742382022570
def w286 : Nat := 45036683479613610
def w287 : Nat := 47851476195737760
def w288 : Nat := 68117983761924338
def w289 : Nat := 71777214280106018
def w290 : Nat := 216739039242486530
def w291 : Nat := 732409064908259362
def w292 : Nat := 868082074056920076
def w293 : Nat := 868645032600407054
def w294 : Nat := 1012762419733073422
def w295 : Nat := 1085102592570822410
def w296 : Nat := 1094109929014427682
def w297 : Nat := 1229782940824283818
def w298 : Nat := 1229782941969608430
def w299 : Nat := 1234605469262295842
def w300 : Nat := 2449995581257556514
def w301 : Nat := 2459565875924172834
def w302 : Nat := 2459565876492378624
def w303 : Nat := 2521772795535434274
def w304 : Nat := 3472328296227680304
def w305 : Nat := 3472891254771167282
def w306 : Nat := 3472893453794423346
def w307 : Nat := 3679778519452233744
def w308 : Nat := 3684563667071807520
def w309 : Nat := 3689348814740796194
def w310 : Nat := 3727629994842259626
def w311 : Nat := 4919131752989213764
def w312 : Nat := 5787213827046133840
def w313 : Nat := 6134746749469917098
def w314 : Nat := 6144166927012230980
def w315 : Nat := 6148633211964773716
def w316 : Nat := 6148914690950186052
def w317 : Nat := 6148914691235403076
def w318 : Nat := 6153699841717239790
def w319 : Nat := 6866968313285858628
def w320 : Nat := 11565420317564775048
def w321 : Nat := 11577242446809702570
def w322 : Nat := 11719107999768421026
def w323 : Nat := 12252792698994076170
def w324 : Nat := 12288259088664297420
def w325 : Nat := 12297266423929547432
def w326 : Nat := 12297679264773832704
def w327 : Nat := 12297829382470806152
def w328 : Nat := 12297829383903576046
def w329 : Nat := 12301770092109144240
def w330 : Nat := 12302427028831862832
def w331 : Nat := 12302614529924178096
def w332 : Nat := 12320347724212513530
def w333 : Nat := 12658122850304700330
def w334 : Nat := 14178673876263027908
def w335 : Nat := 14762180406385098960
def w336 : Nat := 14766965554004672736
def w337 : Nat := 14771750701823216844
def w338 : Nat := 14973850616428756992
def w339 : Nat := 14974134298210127822
def w340 : Nat := 15982393045874114560
def w341 : Nat := 15982393050165739468
def w342 : Nat := 15987178197200461056
def w343 : Nat := 15987178197501275886
def w344 : Nat := 17212138600439742464
def w345 : Nat := 17352457672825241600
def w346 : Nat := 17352598960070512848
def w347 : Nat := 17362220983895916542
def w348 : Nat := 17364456273855181040
def w349 : Nat := 17578380520330424560
def w350 : Nat := 17578380520380888050
def w351 : Nat := 17723634854076547070
def w352 : Nat := 18070969245931993800
def w353 : Nat := 18075472914111590608
def w354 : Nat := 18230286513536561392
def w355 : Nat := 18230286513738808574
def w356 : Nat := 18374403900635672816
def w357 : Nat := 18384537738769792938
def w358 : Nat := 18389322302270537472
def w359 : Nat := 18422818331324186658
def w360 : Nat := 18422818335359037600
def w361 : Nat := 18432107379215499264
def w362 : Nat := 18432388629420092040
def w363 : Nat := 18436986277125443664
def w364 : Nat := 18437117630362799308
def w365 : Nat := 18437136394218163404
def w366 : Nat := 18437173777613507788
def w367 : Nat := 18437173778217758928
def w368 : Nat := 18437173778455789312
def w369 : Nat := 18437173778469158860
def w370 : Nat := 18441865175541481472
def w371 : Nat := 18441902704967994572
def w372 : Nat := 18441958778630438912
def w373 : Nat := 18441958780061024204
def w374 : Nat := 18441958923228829030
def w375 : Nat := 18441958924659370666
def w376 : Nat := 18445336677350834170
def w377 : Nat := 18445618178097414144
def w378 : Nat := 18446462603024400384
def w379 : Nat := 18446744073423159296
def w380 : Nat := 18446744073423220462
def w381 : Nat := 1430585292
def w382 : Nat := 4280483618
def w383 : Nat := 4294901760
def w384 : Nat := 150117699201706
def w385 : Nat := 187647121203360
def w386 : Nat := 187647289633450
def w387 : Nat := 187649984473770
def w388 : Nat := 193166154181290
def w389 : Nat := 573988019505674
def w390 : Nat := 750597074758314
def w391 : Nat := 9570299526447018
def w392 : Nat := 9607681495706282
def w393 : Nat := 9757796331462816
def w394 : Nat := 14340870034879218
def w395 : Nat := 14349700487641850
def w396 : Nat := 14636694496258730
def w397 : Nat := 22518344429117600
def w398 : Nat := 22518345771315360
def w399 : Nat := 23925738097868880
def w400 : Nat := 47851480479105006
def w401 : Nat := 48038393162017450
def w402 : Nat := 49258872554782890
def w403 : Nat := 52636623814918314
def w404 : Nat := 71777214291247308
def w405 : Nat := 226027855159623714
def w406 : Nat := 361430414394658572
def w407 : Nat := 361695121819107276
def w408 : Nat := 940407674070958028
def w409 : Nat := 1081443362038484738
def w410 : Nat := 1085086035472220160
def w411 : Nat := 1085102592554307086
def w412 : Nat := 1148153949189964014
def w413 : Nat := 1157442767834620064
def w414 : Nat := 1157442768912572640
def w415 : Nat := 1229782938230460432
def w416 : Nat := 1229782938533634594
def w417 : Nat := 1230045643930599424
def w418 : Nat := 2315448489361940514
def w419 : Nat := 2449995581255328256
def w420 : Nat := 2449995584976519116
def w421 : Nat := 2450558539798815234
def w422 : Nat := 2459528350791499776
def w423 : Nat := 3399706644117860142
def w424 : Nat := 3467824627930247970
def w425 : Nat := 3679778519502566160
def w426 : Nat := 3679778522084068590
def w427 : Nat := 3684000708578915106
def w428 : Nat := 3684544975424594466
def w429 : Nat := 3684563667122139936
def w430 : Nat := 3684845146393948962
def w431 : Nat := 3689067335470166834
def w432 : Nat := 3689348813885153826
def w433 : Nat := 3689348814168142592
def w434 : Nat := 3689348816746228394
def w435 : Nat := 4552927220248752930
def w436 : Nat := 4919281870686178508
def w437 : Nat := 5787213829737869504
def w438 : Nat := 6076574518398440532
def w439 : Nat := 6124988953138320640
def w440 : Nat := 6134559248377599266
def w441 : Nat := 6134559251238682538
def w442 : Nat := 6144129544189540198
def w443 : Nat := 6144317044625043648
def w444 : Nat := 6148820850496045052
def w445 : Nat := 6148914692668129280
def w446 : Nat := 6149102336926067370
def w447 : Nat := 6149102338356608972
def w448 : Nat := 6192167936790036462
def w449 : Nat := 8608480570018430924
def w450 : Nat := 9982943851654580874
def w451 : Nat := 10127624197330734220
def w452 : Nat := 11569747514128072720
def w453 : Nat := 11578754850822815744
def w454 : Nat := 12249977906276641280
def w455 : Nat := 12288221705268939980
def w456 : Nat := 12293006778443563008
def w457 : Nat := 12297791853048793224
def w458 : Nat := 12297829379609766570
def w459 : Nat := 12297829382472990720
def w460 : Nat := 12297829383904668330
def w461 : Nat := 12297923203170304000
def w462 : Nat := 12302633218925920256
def w463 : Nat := 12321848213987393450
def w464 : Nat := 12587190073825341102
def w465 : Nat := 12659248767391674286
def w466 : Nat := 12731870419501494448
def w467 : Nat := 13455272147882261178
def w468 : Nat := 13898320521808760046
def w469 : Nat := 14757395256676992068
def w470 : Nat := 14757395258969869550
def w471 : Nat := 14757395258969878254
def w472 : Nat := 14757958217511128270
def w473 : Nat := 14762180404008071970
def w474 : Nat := 14762180406587215068
def w475 : Nat := 14766402595663564014
def w476 : Nat := 14766965554204691660
def w477 : Nat := 14766965554206788844
def w478 : Nat := 14766965554777353966
def w479 : Nat := 14767247033478597870
def w480 : Nat := 14983423114127265006
def w481 : Nat := 15046755950319947984
def w482 : Nat := 15046755950589436128
def w483 : Nat := 15914838024376868060
def w484 : Nat := 15986896717943201244
def w485 : Nat := 15987178197213773824
def w486 : Nat := 15987178197784264652
def w487 : Nat := 15991963342543934822
def w488 : Nat := 16204198715964976878
def w489 : Nat := 17072280789819780846
def w490 : Nat := 17076749272481792048
def w491 : Nat := 17207390840225197806
def w492 : Nat := 17216698429778886656
def w493 : Nat := 17216961135226446048
def w494 : Nat := 17216961135428562156
def w495 : Nat := 17216961135460019916
def w496 : Nat := 17221464803810143998
def w497 : Nat := 17289019829028581358
def w498 : Nat := 17289301308283481838
def w499 : Nat := 17303093792867548962
def w500 : Nat := 17352598960069410816
def w501 : Nat := 17361641481138535162
def w502 : Nat := 17361641481222553596
def w503 : Nat := 17362215469157773552
def w504 : Nat := 17362220966716047354
def w505 : Nat := 17365582190942810366
def w506 : Nat := 17365880098464464880
def w507 : Nat := 17651002172490708212
def w508 : Nat := 17699979565774075298
def w509 : Nat := 17719120156252632550
def w510 : Nat := 17722508936989573114
def w511 : Nat := 17723071895448908016
def w512 : Nat := 18085048707077308410
def w513 : Nat := 18086450584403049210
def w514 : Nat := 18220681033925283920
def w515 : Nat := 18374123533996261376
def w516 : Nat := 18374403900871474942
def w517 : Nat := 18374966859417190178
def w518 : Nat := 18374966859430559726
def w519 : Nat := 18375529817958448898
def w520 : Nat := 18378907569219370766
def w521 : Nat := 18379752002755231744
def w522 : Nat := 18379752006782873616
def w523 : Nat := 18384537150373756928
def w524 : Nat := 18384537154402447392
def w525 : Nat := 18384537154652012288
def w526 : Nat := 18398892593240473770
def w527 : Nat := 18398892596656393284
def w528 : Nat := 18398892597512044356
def w529 : Nat := 18398892597512830800
def w530 : Nat := 18413248040374304682
def w531 : Nat := 18420003542894575530
def w532 : Nat := 18422818332750271778
def w533 : Nat := 18422818334753475720
def w534 : Nat := 18422818335609126792
def w535 : Nat := 18422818335610699680
def w536 : Nat := 18424225731969744810
def w537 : Nat := 18432107378959712256
def w538 : Nat := 18432201129758315844
def w539 : Nat := 18432257496911358634
def w540 : Nat := 18432388627129442816
def w541 : Nat := 18437117703376076800
def w542 : Nat := 18437136393643229184
def w543 : Nat := 18437173778419875036
def w544 : Nat := 18441715057844551680
def w545 : Nat := 18441958921807200426
def w546 : Nat := 18441958922368721442
def w547 : Nat := 18441958925837332704
def w548 : Nat := 18441958926074314496
def w549 : Nat := 18443084842925093104
def w550 : Nat := 18446462598732840960
def w551 : Nat := 18446462602741415936
def w552 : Nat := 18446556426335703120
def w553 : Nat := 18446556426588344400
def w554 : Nat := 18446650248717314730
def w555 : Nat := 18446687779573154884
def w556 : Nat := 18446744069430182126
def w557 : Nat := 18446744070845169612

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
def s0_P : List (List Nat) := [[0,1,2,3,4]]
def s0_d_1 : List (List Nat) := [[w23,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w1,w23,w0],[w3,w23,w0],[w23,w0],[w7,w3,w0],[w311,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [14]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 5 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w1,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 5) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 4485090715960753726
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16,32]
def s1_QM : List Nat := [1,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w3,w96],[w119,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w3,w23,w0],[w7,w3,w0],[w3,w0,w71],[w34,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w1,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 7957419012188434030
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,32,64]
def s2_QM : List Nat := [1,16,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w1,w334],[w322,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w245,w1,w3],[w34,w1,w3],[w1,w252,w3],[w292,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w1,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 9114861777597660798
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,16,32,64]
def s3_QM : List Nat := [1,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 3 6 2 4 1365 4095 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,5,10,1,2,3,4,6,7,8,9,11,12,13,14]]
def s3_d_2 : List (List Nat) := [[w244,w23,w0],[w1,w3,w96],[w1,w3,w481],[w1,w3,w507],[w1,w466,w3],[w245,w3,w71],[w1,w119,w0],[w1,w334,w0],[w1,w483,w0],[w451,w1,w0],[w1,w252,w145],[w464,w3,w0],[w322,w3,w0],[w467,w3,w0],[w450,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 15 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w244,w1,w3,w0],[w1,w3,w23,w0],[w7,w1,w3,w0],[w311,w1,w3,w0],[w245,w1,w3,w0],[w1,w3,w0,w71],[w34,w1,w3,w0],[w312,w1,w3,w0],[w1,w252,w3,w0],[w1,w3,w0,w145],[w292,w1,w3,w0],[w304,w1,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 15) (nx := s3_x_2) (decHints s3_P 17 [802390081202897678,3877659]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 12 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w1,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 12) (nx := s3_x_3) (decHints s3_P 12 [196441185604656]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 10995706271387654296
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,16,128]
def s4_QM : List Nat := [1,2,4,32,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 31 3 5 32 1057 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w101,w1],[w438,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w1,w3,w71],[w312,w1,w3],[w1,w3,w145],[w304,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w1,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [12816]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 574780672900204538
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (1085102592571150095,4,[3,0,1],false) := mkSlice (w := 0) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(1085102592571150095,4,[3,0,1],false),(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_2
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(1,0,2)]),(1,[(2,0,2)]),(2,[(1,0,1)])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,8,16,32,64,128,256,512,1024]
def s5_QM : List Nat := [1,4,2048,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 6 6 127 9 7 128 72624976668147841 9223372036854775807 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,6,3,4,5,7,8,9]]
def s5_d_2 : List (List Nat) := [[w244,w144,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 1 [6]) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 1 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w1,w3,w144,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 1) (nx := s5_x_2) (decHints s5_P 1 [3]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 1 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w454,w1,w3,w0,w6],[w1,w3,w0,w6,w15],[w18,w1,w3,w0,w6],[w439,w1,w3,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 1) (nx := s5_x_3) (decHints s5_P 12 [20135631000609]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
theorem s5_n_4 : 4 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[w1,w3,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 4) (nx := s5_x_4) (decHints s5_P 17 [1432312302232740321,1966638]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 2233256542012841726
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
def s6_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096]
def s6_QM : List Nat := [1,256,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_4 : List (List Nat) := [[w1,w3,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 1 [94]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 2301374525774766064
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (3689348814741910323,4,[2,3,0],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
def s7_Z : List SliceD := [(3689348814741910323,4,[2,3,0],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[4,5,6,7,8,9,10,11,12],[0,1,2,3,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [16,32,64,128,256,512,1024,2048,4096]
def s7_QM : List Nat := [1,2,4,8,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_4 : List (List Nat) := [[w1,w3,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [190]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 2301937484318253042
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (6148914691236517205,4,[2,3,1],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (12297829382473034410,4,[2,3,1],true) := mkSlice (w := 1) s8_B s4_B s4_L (by decide +kernel)
def s8_Z : List SliceD := [(3689348814741910323,5,[0,2,3],false),(6148914691236517205,4,[2,3,1],false),(12297829382473034410,4,[2,3,1],true)]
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
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(1,1,2)]),(0,[(0,1,2),(1,1,2)]),(0,[(2,1,2),(1,0,3)]),(0,[(2,1,2),(2,0,3)]),(0,[(3,1,2),(1,0,3)]),(0,[(3,1,2),(2,0,3)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,4,5,6,7,8,9,10,11,12],[0,2,3,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,16,32,64,128,256,512,1024,2048,4096]
def s8_QM : List Nat := [1,4,8,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 12 12 63 10 6 64 18300341342965825 1152921504606846975 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,4,5,12,13,3,6,7,17,18,14,15,16,20],[21,23,19,22,24,8,9,10,11,25,26,27,28]]
def s8_d_3 : List (List Nat) := [[w212,w1,w3,w0],[w212,w1,w3,w6],[w212,w1,w3,w143],[w212,w1,w3,w98],[w332,w157,w0,w6],[w323,w157,w0,w6],[w157,w496,w0,w6],[w421,w157,w0,w6],[w333,w158,w0,w6],[w321,w158,w0,w6],[w158,w497,w0,w6],[w418,w158,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 12 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w121,w1,w3,w143,w6],[w122,w1,w3,w143,w0],[w1,w3,w143,w0,w98],[w1,w3,w143,w6,w98],[w1,w3,w143,w98],[w121,w1,w3,w0,w98],[w122,w1,w3,w6,w98],[w121,w332,w3,w0,w6],[w121,w323,w3,w0,w6],[w121,w1,w157,w0,w6],[w1,w157,w0,w6],[w121,w122,w1,w3,w0],[w121,w122,w1,w3,w6],[w122,w333,w3,w0,w6],[w122,w321,w3,w0,w6],[w122,w1,w158,w0,w6],[w1,w158,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 12) (nx := s8_x_3) (decHints s8_P 38 [651099018669428880,12731856173253964721,13023765476944844375,7047941]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 17 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w1,w3,w143,w0,w6],[w1,w3,w0,w6,w98],[w121,w1,w3,w0,w6],[w122,w1,w3,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 17) (nx := s8_x_4) (decHints s8_P 88 [1965317044427628919,9259437261779712811,12800086938547333915,3714121348017753639,12797941123381884160,4907868887606562350,11199057423709506304]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
theorem s8_n_5 : 4 = s8_d_5.length := rfl
def s8_d_6 : List (List Nat) := [[w1,w3,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 4) (nx := s8_x_5) (decHints s8_P 15 [13138653920817652046,689]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 7 := lowSearch s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 2305315235579174910
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
def s9_Z : List SliceD := [(3689348814741910323,5,[0,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,12],[0,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,4096]
def s9_QM : List Nat := [1,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 15 12 4 16 18764998447377 281474976710655 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_5 : List (List Nat) := [[w1,w3,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [3326]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 4466513084025683452
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,4,5,6,7,8,10,11,12,13],[0,1,9,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,16,32,64,128,256,1024,2048,4096,8192]
def s10_QM : List Nat := [1,2,512,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_5 : List (List Nat) := [[w1,w3,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [3582]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 4539134736135503614
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def s11_QM : List Nat := [1,256,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 15 12 4 16 18764998447377 281474976710655 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w1,w3,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [110]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 4611193429701836798
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,12,13],[0,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,4096,8192]
def s12_QM : List Nat := [1,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 7 13 3 8 78536544841 549755813887 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_5 : List (List Nat) := [[w1,w3,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [3582]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 7993448358971600622
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14],[0,4,8,12,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192,16384]
def s13_QM : List Nat := [1,16,256,4096,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w1,w3,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [190]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 9150891124380827390
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s14_B s3_B s3_L (by decide +kernel)
def s14_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14],[0,8,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192,16384]
def s14_QM : List Nat := [1,256,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 7 13 3 8 78536544841 549755813887 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_5 : List (List Nat) := [[w1,w3,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [3582]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 9475718203972813696
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s15_B s4_B s4_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[7,8,9,15],[0,1,2,3,4,5,6,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [128,256,512,32768]
def s15_QM : List Nat := [1,2,4,8,16,32,64,1024,2048,4096,8192,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 4095 4 12 4096 68736258049 281474976710655 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w1,w3,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [110]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 9842767174326323352
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s16_B s4_B s4_L (by decide +kernel)
def s16_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,4,7,11,15],[0,1,2,5,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,16,128,2048,32768]
def s16_QM : List Nat := [1,2,4,32,64,256,512,1024,4096,8192,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w1,w3,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [190]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 12225207730363214248
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s17_B s4_B s4_L (by decide +kernel)
def s17_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,5,7,8,11,13,15],[0,1,2,4,6,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,32,128,256,2048,8192,32768]
def s17_QM : List Nat := [1,2,4,16,64,512,1024,4096,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w1,w3,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [158]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 16918030148870662856
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s18_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 : List (List Nat) := [[w1,w3,w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 240939272995601662
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (1085102592571150095,7,[0,3,1,4],false) := mkSlice (w := 0) s19_B s8_B s8_L (by decide +kernel)
def s19_Z : List SliceD := [(1085102592571150095,7,[0,3,1,4],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,4,5,6,7,10,11,12,13,14,15,16,17,18,20,22,24,25],[0,8,9,19,21,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,16,32,64,128,1024,2048,4096,8192,16384,32768,65536,131072,262144,1048576,4194304,16777216,33554432]
def s19_QM : List Nat := [1,256,512,524288,2097152,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_7 : List (List Nat) := [[w1,w3,w0,w6,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [7934]) s19_cfg (LevelN_nil true s19_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_l_7 (by decide +kernel)

def s20_T : Nat := 243191064219876604
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,20,21),(1,0,2),(2,0,4),(3,18,26),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,6,[1,3,2,4],false) := mkSlice (w := 1) s20_B s5_B s5_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,6,[1,3,2,4],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,4,5,6,7,10,11,12,13,14,15,16,17,18,19,20,22,24,25],[0,1,8,9,21,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,8,16,32,64,128,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,4194304,16777216,33554432]
def s20_QM : List Nat := [1,2,256,512,2097152,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_6 : List (List Nat) := [[w1,w3,w0,w6,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [8702]) s20_cfg (LevelN_nil true s20_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T : Nat := 576459859084443440
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,26,27),(1,4,6),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (12297829382473034410,7,[2,1,3,4],false) := mkSlice (w := 1) s21_B s8_B s8_L (by decide +kernel)
def s21_Z : List SliceD := [(12297829382473034410,7,[2,1,3,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[4,5,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26],[0,1,2,3,6,7,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [16,32,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864]
def s21_QM : List Nat := [1,2,4,8,64,128,134217728,268435456,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_7 : List (List Nat) := [[w1,w3,w0,w6,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [8190]) s21_cfg (LevelN_nil true s21_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 8 := lowSearch s21_B s21_l_7 (by decide +kernel)

def s22_T : Nat := 576460726667837434
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,25,27),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (1085102592571150095,6,[0,3,4,1],false) := mkSlice (w := 0) s22_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s22_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s22_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (1229782938247303441,5,[2,3,4],false) := mkSlice (w := 0) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (868082074056920076,5,[0,3,4],false) := mkSlice (w := 2) s22_B s3_B s3_L (by decide +kernel)
def s22_Z : List SliceD := [(1085102592571150095,6,[0,3,4,1],false),(3689348814741910323,6,[0,2,3,4],false),(14757395258967641292,6,[0,2,3,4],false),(1229782938247303441,5,[2,3,4],false),(868082074056920076,5,[0,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_4
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(0,2,3)]),(2,[(0,2,3)]),(0,[(0,1,2)]),(3,[(0,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(1,[(1,2,3)]),(2,[(1,2,3)]),(0,[(1,1,2)]),(3,[(1,1,2)]),(3,[(2,1,2)]),(2,[(2,2,3)]),(3,[(3,1,2)]),(2,[(3,2,3)]),(0,[(0,1,2),(1,1,2)]),(1,[(0,2,3),(1,2,3)]),(2,[(0,2,3),(1,2,3)]),(3,[(0,1,2),(1,1,2)]),(2,[(2,2,3),(1,0,4)]),(0,[(2,1,2),(1,0,4)]),(3,[(2,1,2),(1,0,3)]),(2,[(2,2,3),(1,1,4)]),(2,[(3,2,3),(1,0,4)]),(0,[(3,1,2),(1,0,4)]),(3,[(3,1,2),(1,0,3)]),(2,[(3,2,3),(1,1,4)]),(4,[(2,1,2),(1,0,3)]),(4,[(3,1,2),(1,0,3)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26],[0,2,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864]
def s22_QM : List Nat := [1,4,134217728,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 32 32 127 25 7 128 (ofL [72624976668147841,580999813345182728,283691315109952]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[3,0,14,16,7,2,8,9,18,6,13,32,33,24,28,12],[34,35,37,1,19,20,38,5,11,22,23,25,26,27,29,36],[43,44,15,17,40,41,45,46,21,39,42,47,4,10,30,31],[48]]
def s22_d_3 : List (List Nat) := [[w463,w3,w0,w92],[w1,w3,w506,w92]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 2 = s22_d_3.length := rfl
def s22_d_4 : List (List Nat) := [[w189,w3,w0,w92,w4],[w1,w3,w159,w92,w4],[w192,w3,w0,w92,w6],[w1,w3,w160,w92,w6],[w210,w1,w3,w0,w6],[w210,w1,w3,w0,w4],[w210,w1,w3,w0,w92],[w210,w1,w3,w0,w148],[w189,w3,w159,w6,w4],[w113,w189,w3,w0,w4],[w3,w159,w512,w6,w4],[w113,w1,w3,w159,w4],[w111,w192,w3,w0,w6],[w111,w1,w3,w160,w6],[w192,w3,w160,w6,w4],[w3,w160,w513,w6,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 2) (nx := s22_x_3) (decHints s22_P 4 [1295850251]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 16 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w111,w1,w3,w0,w92,w4],[w113,w1,w3,w0,w92,w6],[w1,w3,w0,w92,w6,w148],[w1,w3,w0,w92,w4,w148],[w1,w3,w0,w92,w148],[w111,w1,w3,w0,w6,w148],[w113,w1,w3,w0,w4,w148],[w111,w189,w3,w0,w6,w4],[w189,w3,w0,w6,w4],[w111,w1,w3,w159,w6,w4],[w1,w3,w159,w6,w4],[w111,w113,w1,w3,w0,w6],[w111,w113,w1,w3,w0,w4],[w113,w192,w3,w0,w6,w4],[w192,w3,w0,w6,w4],[w113,w1,w3,w160,w6,w4],[w1,w3,w160,w6,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 16) (nx := s22_x_4) (decHints s22_P 110 [12365618400460806923,15891139969459919692,13513239367012550876,863455477907327212,858831496535850674,12876267608074853548,14028926911984615362,14611853978406076848,3178474479072517125,13602777091792450318,4255122349320549315,13577011726749743932]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 17 = s22_d_5.length := rfl
def s22_d_6 : List (List Nat) := [[w1,w3,w0,w92,w6,w4],[w1,w3,w0,w6,w4,w148],[w111,w1,w3,w0,w6,w4],[w113,w1,w3,w0,w6,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 17) (nx := s22_x_5) (decHints s22_P 160 [4632284545223871261,1809519935438405696,13026298770258703081,13405532415144939952,13405538294907511988,8884594204740989277,2493919697895667643,14315834916520575200,2765819830013597295,14389201366209537634,10092007374500660933,1258577359997513957,14084782946678586043,30501256174210104]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 4 = s22_d_6.length := rfl
def s22_d_7 : List (List Nat) := [[w1,w3,w0,w6,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 4) (nx := s22_x_6) (decHints s22_P 21 [16147621546267319947,13092439886958616661,6]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)

def s23_T : Nat := 1151795579198373882
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s23_B s12_B s12_L (by decide +kernel)
def s23_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27],[0,2,18,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728]
def s23_QM : List Nat := [1,4,262144,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 127 25 7 128 (ofL [72624976668147841,580999813345182728,283691315109952]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_6 : List (List Nat) := [[w1,w3,w0,w6,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [9214]) s23_cfg (LevelN_nil true s23_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T : Nat := 2233502832617520894
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,21,29),(4,13,29)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s24_B s13_B s13_L (by decide +kernel)
def s24_Z : List SliceD := [(3689348814741910323,5,[0,2,3,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,25,26,27,28],[0,8,16,24,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,1048576,2097152,4194304,8388608,33554432,67108864,134217728,268435456]
def s24_QM : List Nat := [1,256,65536,16777216,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 127 25 7 128 (ofL [72624976668147841,580999813345182728,283691315109952]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_5 : List (List Nat) := [[w1,w3,w0,w6,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [206]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 2302183774922932210
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,13,29)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (18446462603027742720,7,[0,1,2,3],false) := mkSlice (w := 16) s25_B s8_B s8_L (by decide +kernel)
def s25_Z : List SliceD := [(18446462603027742720,7,[0,1,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,4,5,6,7,8,9,10,11,12,13,14,15,17,20,21,22,23,24,25,26,27,28],[0,2,3,16,18,19,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456]
def s25_QM : List Nat := [1,4,8,65536,262144,524288,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 511 23 9 512 (ofL [18049651735527937,144397213884223496,2256206466940992,262657]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_7 : List (List Nat) := [[w1,w3,w0,w6,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 1 [7678]) s25_cfg (LevelN_nil true s25_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 12148926774706284680
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (18446462603027742720,6,[3,2,1,0],true) := mkSlice (w := 16) s26_B s5_B s5_L (by decide +kernel)
def s26_Z : List SliceD := [(18446462603027742720,6,[3,2,1,0],true)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,7,11,13,15,16,19,20,23,27,29,31],[0,1,2,4,5,6,8,9,10,12,14,17,18,21,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,128,2048,8192,32768,65536,524288,1048576,8388608,134217728,536870912,2147483648]
def s26_QM : List Nat := [1,2,4,16,32,64,256,512,1024,4096,16384,131072,262144,2097152,4194304,16777216,33554432,67108864,268435456,1073741824]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_6 : List (List Nat) := [[w1,w3,w0,w6,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 1 [9726]) s26_cfg (LevelN_nil true s26_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def stop_T : Nat := 6154018701691518958
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,19,23),(3,0,8),(4,7,23),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (71777214294589695,8,[4,2,5,0,1],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (1085102592571150095,8,[3,4,1,0,5],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (3689348814741910323,8,[5,2,3,0,4],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446462603027742720,8,[5,3,1,2,0],false) := mkSlice (w := 16) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (17361641481138401520,7,[5,3,1,4,0],false) := mkSlice (w := 4) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18446744069414584320,7,[0,1,4,3,2],true) := mkSlice (w := 32) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (71776119077928960,7,[5,2,0,1],false) := mkSlice (w := 16) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (3689292520605548544,7,[5,2,0,3],false) := mkSlice (w := 16) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (4294967295,6,[3,1,0,2,4],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (16557098929935,6,[3,0,1,5],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (217020518514230019,6,[5,3,0,4],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (1085086035472220160,6,[1,3,0,5],false) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (17361641477096079360,6,[3,4,1,0],false) := mkSlice (w := 36) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (16711935,5,[0,1,2,4],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (858993459,5,[3,0,2,4],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (4042322160,5,[1,3,0,4],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (4294901760,5,[3,1,0,2],false) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (264913582878960,5,[3,0,1,5],false) := mkSlice (w := 4) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (281470681743360,5,[0,1,2,3],true) := mkSlice (w := 32) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (67555025218437360,5,[4,5,0,1],false) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (3689348813882916864,5,[4,0,3,2],true) := mkSlice (w := 32) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (18446462598732840960,5,[0,3,1,2],true) := mkSlice (w := 48) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (64424509455,5,[0,1,5],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (4222124651642880,5,[0,1,5],false) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (217017207094444032,5,[0,3,5],false) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (11574427654092267680,4,[1,4,3,5],true) := mkSlice (w := 5) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (12249977906276641280,4,[4,5,1,2],true) := mkSlice (w := 9) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (15728880,4,[0,1,4],false) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (16711680,4,[0,1,2],false) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (808464432,4,[0,3,4],false) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (858980352,4,[3,0,2],false) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (4042260480,4,[1,3,0],false) := mkSlice (w := 20) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (1030792151280,4,[0,1,5],false) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (1095216660480,4,[0,1,2],true) := mkSlice (w := 32) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (264913582817280,4,[3,0,1],false) := mkSlice (w := 36) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (71776119061217280,4,[0,1,2],true) := mkSlice (w := 48) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (3472328295419215872,4,[0,3,4],false) := mkSlice (w := 36) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (3689292519746568192,4,[3,0,2],true) := mkSlice (w := 48) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (17361376563513262080,4,[1,3,0],false) := mkSlice (w := 52) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (281470681808895,7,[3,2,0,1,5],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (1095216660735,6,[2,0,1,5],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
def stop_Z : List SliceD := [(71777214294589695,8,[4,2,5,0,1],false),(1085102592571150095,8,[3,4,1,0,5],false),(3689348814741910323,8,[5,2,3,0,4],false),(18446462603027742720,8,[5,3,1,2,0],false),(17361641481138401520,7,[5,3,1,4,0],false),(18446744069414584320,7,[0,1,4,3,2],true),(71776119077928960,7,[5,2,0,1],false),(3689292520605548544,7,[5,2,0,3],false),(4294967295,6,[3,1,0,2,4],false),(16557098929935,6,[3,0,1,5],false),(217020518514230019,6,[5,3,0,4],false),(1085086035472220160,6,[1,3,0,5],false),(17361641477096079360,6,[3,4,1,0],false),(16711935,5,[0,1,2,4],false),(858993459,5,[3,0,2,4],false),(4042322160,5,[1,3,0,4],false),(4294901760,5,[3,1,0,2],false),(264913582878960,5,[3,0,1,5],false),(281470681743360,5,[0,1,2,3],true),(67555025218437360,5,[4,5,0,1],false),(3689348813882916864,5,[4,0,3,2],true),(18446462598732840960,5,[0,3,1,2],true),(64424509455,5,[0,1,5],false),(4222124651642880,5,[0,1,5],false),(217017207094444032,5,[0,3,5],false),(11574427654092267680,4,[1,4,3,5],true),(12249977906276641280,4,[4,5,1,2],true),(15728880,4,[0,1,4],false),(16711680,4,[0,1,2],false),(808464432,4,[0,3,4],false),(858980352,4,[3,0,2],false),(4042260480,4,[1,3,0],false),(1030792151280,4,[0,1,5],false),(1095216660480,4,[0,1,2],true),(264913582817280,4,[3,0,1],false),(71776119061217280,4,[0,1,2],true),(3472328295419215872,4,[0,3,4],false),(3689292519746568192,4,[3,0,2],true),(17361376563513262080,4,[1,3,0],false),(281470681808895,7,[3,2,0,1,5],false),(1095216660735,6,[2,0,1,5],false)]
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
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(0,[(1,3,4)]),(0,[(2,3,4)]),(2,[(1,2,3)]),(2,[(3,2,3)]),(1,[(0,3,4)]),(1,[(3,3,4)]),(0,[(1,3,4),(2,3,4)]),(39,[(1,2,3)]),(0,[(3,3,4)]),(0,[(1,3,4),(0,0,3)]),(2,[(2,2,3)]),(6,[(1,2,3)]),(10,[(1,1,2)]),(1,[(1,2,3),(3,0,5)]),(6,[(2,2,3)]),(2,[(0,2,3)]),(1,[(3,2,3),(3,0,5)]),(0,[(2,3,4),(1,2,5)]),(0,[(2,3,4),(2,2,5)]),(0,[(0,3,4)]),(9,[(2,1,2)]),(40,[(2,1,2)]),(22,[(2,0,1)]),(2,[(1,2,3),(3,2,3)]),(2,[(0,3,4),(1,2,3)]),(1,[(2,3,4)]),(2,[(1,2,3),(0,4,5)]),(1,[(1,0,3),(3,4,5)]),(1,[(3,0,3),(1,2,5)]),(1,[(3,0,3),(1,4,5)]),(2,[(3,2,3),(1,0,5)]),(1,[(3,0,3),(3,4,5)]),(2,[(3,2,3),(2,0,5)]),(2,[(0,3,4),(3,2,3)]),(1,[(1,3,4)]),(12,[(3,0,3)]),(10,[(3,1,2)]),(1,[(0,1,3),(0,3,4)]),(1,[(3,3,4),(0,1,3)]),(3,[(1,1,2),(0,4,5)]),(1,[(1,0,2),(0,3,5)]),(6,[(0,2,3)]),(3,[(1,1,2),(3,4,5)]),(1,[(1,0,2),(3,3,5)]),(6,[(3,2,3)]),(7,[(0,2,3)]),(7,[(1,2,3)]),(7,[(2,2,3)]),(7,[(3,2,3)]),(22,[(2,0,2)]),(0,[(3,3,4),(1,3,4)]),(0,[(3,3,4),(2,3,4)]),(40,[(1,1,2)]),(1,[(0,3,4),(1,2,3)]),(10,[(0,0,2)]),(2,[(1,2,3),(0,2,3)]),(10,[(0,1,2)]),(0,[(2,3,4),(0,3,4)]),(6,[(2,2,3),(1,1,4)]),(10,[(1,0,2)]),(10,[(3,0,2)]),(10,[(2,0,2)]),(2,[(3,2,3),(2,2,3)]),(0,[(0,3,4),(1,3,4)]),(2,[(3,2,3),(1,1,5)]),(10,[(3,1,2),(1,0,4)]),(10,[(3,1,2),(2,0,4)]),(6,[(2,2,3),(2,0,4)]),(29,[(0,0,2)]),(1,[(3,2,3),(1,0,2),(3,3,6)]),(11,[(1,0,1),(0,2,4)]),(11,[(1,0,1),(2,2,4)]),(12,[(1,0,2),(0,1,4)]),(23,[(3,0,1)]),(11,[(1,0,1),(1,2,4)]),(24,[(3,0,1)]),(2,[(3,2,3),(0,3,4),(1,2,3)]),(10,[(0,1,2),(1,1,2)]),(2,[(2,2,3),(1,2,3)]),(1,[(0,3,4),(1,0,3)]),(22,[(0,0,2)]),(22,[(3,0,2)]),(2,[(0,2,3),(3,2,3)]),(12,[(0,1,3),(1,0,2)]),(40,[(0,1,2)]),(39,[(1,0,3),(3,2,5)]),(10,[(3,0,2),(0,2,3)]),(29,[(0,1,2)]),(1,[(0,3,4),(1,3,4)]),(6,[(0,2,3),(1,2,3)]),(10,[(0,0,1)]),(10,[(3,0,1)]),(40,[(3,1,2)]),(2,[(2,2,3),(1,1,5)]),(0,[(3,3,4),(1,1,5)]),(2,[(2,2,3),(1,0,5)]),(0,[(3,3,4),(1,2,5)]),(6,[(3,2,3),(2,0,4)]),(2,[(2,2,3),(2,0,5)]),(3,[(1,1,2),(2,4,5),(0,4,5)]),(7,[(0,2,3),(3,1,4)]),(2,[(2,2,3),(0,2,3)]),(6,[(3,2,3),(0,2,3)]),(7,[(0,2,3),(1,2,3)]),(6,[(2,2,3),(1,2,3)]),(3,[(1,1,2),(3,4,5),(1,4,5)]),(7,[(3,2,3),(1,2,3)]),(7,[(1,2,3),(3,1,4)]),(1,[(1,0,2),(0,1,5),(1,3,5)]),(22,[(1,0,1)]),(7,[(2,2,3),(1,1,4)]),(3,[(1,1,2),(2,4,5),(1,0,6)]),(7,[(2,2,3),(2,0,4)]),(6,[(2,2,3),(3,2,3)]),(7,[(3,2,3),(1,1,4)]),(1,[(1,0,2),(3,3,5),(1,4,6)]),(3,[(1,1,2),(3,4,5),(1,0,6)]),(7,[(3,2,3),(1,0,4)]),(1,[(1,0,2),(3,3,5),(2,4,6)]),(7,[(3,2,3),(2,0,4)]),(22,[(3,0,1)]),(24,[(2,0,1)]),(0,[(2,3,4),(2,1,5),(2,2,5)]),(6,[(2,2,3),(0,2,3)]),(10,[(2,1,2),(2,0,4)]),(4,[(1,1,2),(3,3,5)]),(12,[(1,0,2),(3,1,4)]),(7,[(2,2,3),(3,2,3)]),(22,[(0,1,2)]),(22,[(3,1,2)]),(7,[(3,2,3),(0,2,3)]),(22,[(0,0,1)]),(31,[(1,0,1)]),(2,[(0,2,3),(0,4,5),(2,3,6)]),(7,[(0,2,3),(2,2,3)]),(7,[(2,2,3),(1,2,3)]),(2,[(0,2,4),(1,2,3),(1,0,1)]),(2,[(2,0,1),(0,2,4),(1,2,3)]),(34,[(1,0,2)]),(10,[(0,1,3),(2,1,2),(1,0,5)]),(10,[(3,0,1),(0,1,3)]),(7,[(2,2,3),(1,0,4)]),(9,[(1,0,2),(2,1,2),(2,3,5)]),(24,[(0,0,2)]),(22,[(1,1,2)]),(40,[(1,1,2),(0,1,2)]),(10,[(1,1,2),(0,1,3),(0,2,5)]),(22,[(3,0,1),(1,2,3)]),(24,[(1,1,2)]),(24,[(0,1,2)]),(6,[(2,2,3),(2,1,4),(2,0,4)]),(6,[(2,2,3),(2,1,4),(1,0,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,3,5,6,7,8,9,10,11,12,13,14,15,17,18,19,21,22,24,25,26,27,28,30,32,33,34,37,38,40,41,42,44,45,46,48,49,50,53,54,56,58,60,62],[0,4,16,20,23,29,31,35,36,39,43,47,51,52,55,57,59,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,8,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,16777216,33554432,67108864,134217728,268435456,1073741824,4294967296,8589934592,17179869184,137438953472,274877906944,1099511627776,2199023255552,4398046511104,17592186044416,35184372088832,70368744177664,281474976710656,562949953421312,1125899906842624,9007199254740992,18014398509481984,72057594037927936,288230376151711744,1152921504606846976,4611686018427387904]
def stop_QM : List Nat := [1,16,65536,1048576,8388608,536870912,2147483648,34359738368,68719476736,549755813888,8796093022208,140737488355328,2251799813685248,4503599627370496,36028797018963968,144115188075855872,576460752303423488,2305843009213693952,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 191 191 524287 45 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,35184439197824,4398054899728,288230925908574210,36028865738571776,4503608217321472,562951027165184,70368878395648,8796109799456,576461851817148420,72057731477143552,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[26,22,14,33,12,7,25,29,30,16,20,10,13,53,24,37],[6,50,32,87,41,42,61,28,36,17,80,85,21,31,86,19],[94,4,142,54,2,0,84,107,49,18,114,83,8,51,91,34],[75,39,166,40,1,111,124,35,47,123,93,102,11,97,126,116],[153,27,43,160,198,58,196,62,181,149,191,79,101,192,204,212],[267,15,46,82,96,158,195,197,203,209,217,227,298,349,95,129],[194,201,202,207,218,272,738,106,168,184,199,200,208,214,215,216],[223,234,246,251,266,277,283,294,296,356,416,429,90,147,162,178],[205,211,225,228,240,245,252,257,265,268,270,271,280,287,291,292],[309,359,386,528,9,169,193,220,221,224,230,232,241,247,253,260],[263,273,275,281,297,302,305,333,334,344,353,358,381,382,765,159],[206,210,213,231,242,243,248,250,261,269,279,295,299,300,303,304],[308,310,312,345,350,389,395,396,408,417,418,421,422,431,510,531],[595,649,45,69,99,119,128,145,148,222,229,235,239,255,258,259],[262,264,278,282,284,288,290,293,301,306,307,311,313,331,332,336],[337,339,343,354,355,365,375,384,387,393,394,397,402,406,409,411],[414,423,425,426,428,444,456,526,545,553,596]]
def stop_d_3 : List (List Nat) := [[w1,w0,w47,w108],[w51,w1,w344,w0],[w1,w190,w490,w5],[w51,w10,w344,w0],[w456,w0,w13,w2],[w1,w52,w60,w13],[w1,w255,w262,w13],[w51,w26,w0,w25],[w106,w52,w5,w2],[w51,w1,w0,w60],[w106,w1,w52,w2],[w12,w1,w52,w60],[w217,w52,w5,w2],[w54,w52,w5,w167],[w1,w514,w5,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 15 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w243,w1,w0,w9,w2],[w1,w0,w108,w13,w2],[w1,w0,w5,w542,w2],[w8,w48,w27,w0,w5],[w1,w27,w0,w9,w47],[w21,w1,w0,w5,w108],[w12,w1,w0,w108,w2],[w273,w1,w0,w5,w108],[w1,w500,w5,w108,w2],[w30,w1,w0,w5,w108],[w7,w22,w10,w83,w2],[w7,w22,w117,w10,w2],[w1,w0,w9,w60,w13],[w33,w22,w10,w0,w2],[w16,w12,w0,w129,w2],[w106,w1,w0,w9,w2],[w12,w1,w0,w9,w60],[w106,w0,w9,w5,w2],[w7,w329,w5,w4,w2],[w33,w139,w0,w5,w2],[w313,w10,w3,w510,w2],[w11,w37,w14,w0,w13],[w299,w51,w1,w0,w2],[w51,w1,w3,w351,w2],[w51,w1,w95,w0,w2],[w11,w51,w1,w0,w2],[w46,w37,w0,w13,w2],[w51,w1,w3,w83,w2],[w117,w1,w190,w95,w5],[w11,w22,w48,w0,w5],[w1,w330,w95,w0,w5],[w11,w215,w8,w48,w5],[w50,w1,w0,w25,w77],[w11,w184,w1,w0,w9],[w11,w1,w0,w9,w202],[w11,w1,w49,w47,w4],[w169,w11,w1,w9,w47],[w16,w11,w1,w0,w47],[w1,w345,w5,w263,w2],[w36,w1,w25,w4,w32],[w16,w10,w0,w5,w60],[w33,w10,w52,w5,w2],[w51,w10,w194,w0,w2],[w11,w37,w88,w0,w13],[w436,w51,w10,w0,w2],[w299,w51,w10,w0,w2],[w51,w10,w3,w351,w2],[w51,w452,w10,w3,w2],[w51,w10,w95,w0,w2],[w11,w51,w10,w0,w2],[w11,w318,w10,w0,w4],[w11,w10,w0,w374,w4],[w53,w1,w0,w166,w2],[w53,w0,w5,w166,w2],[w10,w487,w0,w4,w2],[w53,w10,w0,w166,w2],[w53,w0,w13,w166,w2],[w1,w0,w541,w13,w2],[w1,w0,w9,w262,w13],[w217,w0,w9,w13,w2],[w16,w54,w0,w13,w2],[w16,w1,w0,w60,w13],[w33,w1,w52,w13,w2],[w106,w0,w9,w25,w2],[w106,w54,w0,w9,w2],[w106,w0,w9,w13,w2],[w112,w54,w0,w13,w2],[w54,w0,w13,w2,w77],[w139,w0,w25,w13,w2],[w112,w1,w0,w262,w13],[w234,w1,w255,w13,w2],[w457,w49,w5,w4,w43],[w16,w12,w70,w25,w2],[w36,w1,w5,w166,w32],[w11,w36,w1,w9,w32],[w36,w1,w5,w555,w32],[w153,w36,w1,w9,w32],[w36,w1,w9,w25,w32],[w138,w36,w1,w9,w2],[w16,w12,w0,w25,w32],[w138,w1,w26,w0,w9],[w51,w26,w3,w0,w9],[w16,w12,w26,w0,w25],[w11,w36,w48,w5,w4],[w216,w1,w0,w5,w166],[w274,w51,w0,w5,w2],[w51,w3,w0,w538,w2],[w16,w106,w0,w5,w2],[w16,w12,w0,w5,w60],[w33,w12,w52,w5,w2],[w16,w12,w54,w0,w2],[w274,w51,w1,w0,w2],[w33,w51,w1,w0,w2],[w51,w1,w3,w55,w2],[w16,w106,w1,w0,w2],[w16,w12,w1,w0,w60],[w33,w12,w1,w52,w2],[w12,w51,w0,w25,w2],[w16,w106,w0,w9,w2],[w16,w12,w0,w9,w60],[w16,w12,w55,w25,w2],[w16,w326,w0,w5,w2],[w16,w217,w0,w5,w2],[w277,w1,w52,w5,w2],[w1,w95,w0,w5,w363],[w16,w54,w55,w5,w2],[w16,w314,w54,w0,w2],[w16,w54,w195,w5,w2],[w16,w54,w0,w5,w167],[w16,w54,w0,w5,w60],[w33,w54,w52,w5,w2],[w16,w1,w195,w5,w60],[w16,w1,w346,w5,w60],[w33,w1,w52,w5,w167],[w33,w1,w52,w5,w60],[w1,w52,w5,w60,w2],[w1,w0,w5,w60,w267],[w16,w1,w55,w5,w60],[w16,w1,w52,w5,w60],[w1,w52,w5,w60],[w16,w1,w338,w0,w5],[w16,w1,w338,w55,w5],[w1,w52,w5,w365,w2],[w1,w95,w52,w5,w201]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 15) (nx := stop_x_3) (decHints stop_P 79 [18316002314030092156,16356562783906258721,12752418293792503087,12745042569891352056,1007715036661938121,1121664928512221083,16356563617366099193,17739523833416839231,17424986745291550578,11172853568853839824,16127666933982098207,1139690741337030064,1133233636781002235,17081998334267952635,6124068360066764672,3343]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 124 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w115,w8,w14,w23,w0,w6],[w413,w297,w1,w3,w6,w4],[w414,w298,w1,w3,w6,w4],[w7,w10,w0,w224,w5,w2],[w7,w12,w0,w224,w5,w2],[w408,w7,w1,w0,w5,w2],[w394,w7,w1,w0,w5,w2],[w44,w1,w0,w5,w29,w2],[w1,w27,w0,w5,w29,w2],[w1,w3,w353,w6,w4,w2],[w7,w8,w1,w107,w5,w2],[w7,w10,w107,w5,w4,w2],[w7,w12,w107,w5,w4,w2],[w7,w1,w107,w9,w5,w2],[w7,w1,w222,w0,w5,w4],[w8,w1,w3,w222,w0,w6],[w44,w10,w0,w13,w4,w2],[w44,w1,w0,w9,w13,w2],[w44,w1,w0,w5,w61,w2],[w7,w243,w0,w5,w4,w2],[w44,w37,w1,w0,w5,w2],[w44,w22,w1,w0,w5,w2],[w243,w1,w0,w5,w4,w2],[w44,w1,w57,w0,w5,w2],[w44,w12,w1,w0,w9,w2],[w1,w0,w9,w5,w544,w2],[w16,w44,w1,w0,w5,w2],[w7,w8,w14,w0,w5,w68],[w7,w442,w0,w5,w4,w2],[w10,w27,w0,w13,w4,w2],[w1,w27,w0,w9,w13,w2],[w1,w27,w0,w5,w61,w2],[w181,w7,w10,w0,w5,w2],[w181,w7,w12,w0,w5,w2],[w7,w1,w0,w5,w108,w2],[w272,w8,w1,w27,w0,w5],[w21,w8,w1,w27,w0,w5],[w37,w1,w27,w0,w5,w2],[w22,w1,w27,w0,w5,w2],[w30,w8,w1,w27,w0,w5],[w1,w27,w0,w47,w5,w4],[w21,w1,w27,w0,w9,w5],[w1,w57,w27,w0,w5,w2],[w12,w1,w27,w0,w9,w2],[w16,w1,w27,w0,w5,w2],[w1,w0,w9,w5,w108,w2],[w1,w0,w5,w108,w2],[w273,w1,w27,w0,w9,w5],[w30,w1,w27,w0,w9,w5],[w48,w1,w27,w0,w5,w4],[w7,w10,w0,w91,w4,w2],[w7,w1,w0,w91,w9,w2],[w7,w8,w14,w0,w5,w69],[w150,w7,w8,w1,w5,w2],[w7,w8,w1,w39,w5,w2],[w7,w37,w14,w0,w5,w2],[w7,w22,w14,w0,w5,w2],[w7,w50,w8,w0,w5,w2],[w7,w22,w1,w83,w6,w2],[w7,w10,w8,w81,w0,w2],[w7,w8,w1,w83,w5,w2],[w7,w22,w10,w8,w0,w2],[w7,w22,w1,w83,w5,w2],[w7,w22,w117,w1,w5,w2],[w7,w22,w10,w0,w2],[w7,w8,w26,w0,w5],[w94,w8,w1,w0,w5,w2],[w8,w1,w128,w0,w5,w2],[w7,w186,w1,w0,w5,w2],[w7,w8,w38,w0,w5,w2],[w7,w8,w1,w5,w63,w2],[w123,w8,w1,w0,w5,w2],[w7,w8,w48,w0,w5,w2],[w7,w10,w39,w5,w4,w2],[w7,w12,w39,w5,w4,w2],[w7,w1,w39,w9,w5,w2],[w7,w50,w10,w0,w4,w2],[w7,w50,w1,w0,w9,w2],[w7,w14,w57,w0,w5,w2],[w7,w10,w0,w47,w4,w2],[w7,w1,w0,w9,w47,w2],[w33,w1,w0,w9,w13,w2],[w7,w10,w81,w0,w9,w2],[w7,w37,w10,w81,w0,w2],[w33,w37,w10,w0,w5,w2],[w7,w22,w37,w10,w0,w2],[w7,w37,w88,w0,w5,w2],[w7,w10,w196,w5,w4,w2],[w7,w187,w0,w5,w4,w2],[w7,w10,w0,w5,w99,w2],[w7,w10,w90,w0,w4,w2],[w10,w0,w9,w5,w129,w2],[w33,w10,w0,w9,w5,w2],[w7,w10,w5,w63,w4,w2],[w123,w10,w0,w5,w4,w2],[w12,w1,w0,w9,w129,w2],[w33,w12,w1,w0,w9,w2],[w16,w7,w12,w0,w9,w2],[w7,w137,w70,w5,w4,w2],[w7,w137,w57,w0,w5,w2],[w7,w137,w0,w5,w4,w32],[w7,w137,w26,w0,w5,w4],[w137,w57,w0,w5,w2],[w7,w36,w26,w5,w4,w2],[w7,w36,w26,w5,w4],[w7,w57,w26,w0,w5,w2],[w7,w57,w26,w0,w5],[w7,w26,w0,w5,w4,w32],[w7,w331,w0,w5,w4,w2],[w7,w12,w0,w5,w99,w2],[w12,w0,w9,w5,w129,w2],[w33,w12,w0,w9,w5,w2],[w7,w12,w5,w63,w4,w2],[w123,w12,w0,w5,w4,w2],[w94,w1,w0,w9,w5,w2],[w1,w128,w0,w9,w5,w2],[w7,w239,w0,w5,w4,w2],[w7,w155,w38,w0,w5,w2],[w7,w38,w0,w9,w5,w2],[w209,w7,w1,w0,w5,w2],[w7,w1,w90,w0,w9,w2],[w33,w1,w0,w5,w129,w2],[w16,w1,w0,w5,w129,w2],[w7,w1,w195,w9,w5,w2],[w7,w1,w0,w9,w5,w167],[w7,w1,w0,w9,w5,w60],[w33,w54,w0,w9,w5,w2],[w33,w1,w195,w9,w5,w2],[w33,w1,w0,w9,w5,w167],[w33,w1,w0,w9,w5,w60],[w1,w0,w9,w5,w60],[w33,w1,w0,w5,w2,w77],[w7,w1,w55,w9,w5,w2],[w16,w7,w1,w55,w5,w2],[w16,w7,w1,w52,w5,w2],[w1,w485,w0,w9,w5,w2],[w7,w139,w0,w9,w5,w2],[w177,w7,w1,w9,w5,w2],[w7,w1,w9,w5,w63,w2],[w123,w1,w0,w9,w5,w2],[w422,w123,w1,w0,w5,w2],[w16,w1,w3,w0,w91,w2],[w16,w34,w12,w3,w0,w2],[w19,w8,w1,w20,w0,w2],[w19,w1,w20,w0,w41,w2],[w19,w8,w14,w0,w5,w2],[w46,w8,w0,w15,w5,w2],[w10,w3,w39,w15,w4,w2],[w19,w1,w39,w5,w4,w2],[w397,w284,w1,w3,w6,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 124) (nx := stop_x_4) (decHints stop_P 154 [1148683129872101755,12835060072291860879,13055719125241531340,2271145788186500980,18141046991282471612,9443820816194140203,4580434122555783219,11957070809539096432,614511976259720751,6667508695687728320,17297515930852472844,5722785932662955825,17573139147448604661,5722785933990698771,13242778341950862005,10169076225981755639,17514361499538357519,2373884533818910768,3136670725588630449,37]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w10,w59,w0,w15,w4,w2],[w10,w3,w15,w63,w4,w2],[w10,w3,w0,w508,w4,w2],[w313,w10,w3,w0,w2],[w37,w88,w3,w0,w15,w2],[w10,w3,w196,w15,w4,w2],[w441,w10,w3,w0,w4,w2],[w10,w3,w0,w532,w4,w2],[w187,w3,w0,w15,w4,w2],[w10,w3,w254,w0,w4,w2],[w10,w3,w15,w204,w4,w2],[w10,w126,w0,w15,w4,w2],[w11,w12,w0,w15,w9,w2],[w19,w1,w5,w204,w4,w2],[w19,w1,w349,w5,w4,w2],[w308,w1,w0,w5,w4,w2],[w1,w335,w0,w5,w4,w2],[w19,w38,w0,w5,w4,w2],[w19,w1,w5,w63,w4,w2],[w46,w1,w0,w41,w5,w2],[w1,w221,w0,w41,w5,w2],[w11,w1,w0,w359,w5,w4],[w16,w1,w3,w55,w15,w2],[w278,w1,w3,w504,w15,w2],[w19,w10,w20,w0,w4,w2],[w19,w10,w3,w66,w4,w2],[w19,w10,w3,w0,w29,w2],[w19,w10,w3,w0,w4,w43],[w19,w10,w3,w0,w31,w4],[w19,w1,w20,w66,w4,w2],[w19,w1,w20,w49,w4,w2],[w19,w1,w20,w0,w29,w2],[w19,w1,w20,w0,w4,w43],[w19,w1,w20,w0,w31,w4],[w19,w1,w3,w66,w29,w2],[w19,w1,w3,w49,w31,w4],[w19,w1,w3,w0,w29,w43],[w19,w1,w3,w0,w29,w31],[w1,w3,w473,w0,w6,w4],[w398,w285,w1,w3,w6,w4],[w8,w14,w20,w0,w5,w2],[w1,w20,w39,w5,w4,w2],[w1,w20,w354,w5,w4,w2],[w38,w20,w0,w5,w4,w2],[w1,w336,w0,w5,w4,w2],[w307,w1,w0,w5,w4,w2],[w1,w20,w5,w63,w4,w2],[w19,w12,w20,w0,w4,w2],[w19,w1,w20,w0,w61,w2],[w426,w1,w3,w0,w6,w4],[w22,w448,w1,w3,w0,w2],[w18,w22,w1,w3,w83,w2],[w18,w46,w8,w0,w5,w2],[w14,w1,w42,w0,w5,w69],[w1,w142,w42,w0,w5,w69],[w1,w42,w0,w24,w5,w69],[w1,w42,w0,w258,w5,w2],[w22,w1,w42,w83,w5,w2],[w22,w10,w1,w42,w0,w2],[w17,w22,w1,w42,w0,w2],[w22,w1,w142,w0,w5,w2],[w179,w22,w1,w0,w5,w2],[w10,w8,w42,w0,w13,w2],[w8,w1,w42,w0,w5,w31],[w8,w1,w26,w42,w0,w5],[w1,w42,w0,w5,w372,w2],[w1,w191,w42,w0,w5,w2],[w115,w8,w14,w1,w0,w5],[w115,w22,w1,w0,w5,w2],[w150,w22,w1,w3,w5,w2],[w22,w1,w3,w0,w258,w2],[w115,w8,w1,w0,w24,w5],[w22,w1,w3,w39,w5,w2],[w154,w62,w8,w1,w3,w6],[w116,w62,w8,w1,w3,w6],[w50,w37,w1,w3,w0,w2],[w37,w14,w3,w0,w13,w2],[w11,w37,w14,w1,w0,w5],[w11,w22,w14,w1,w0,w5],[w11,w50,w8,w1,w0,w5],[w11,w8,w14,w0,w5,w13],[w17,w11,w8,w14,w0,w5],[w8,w14,w1,w156,w0,w5],[w22,w1,w59,w0,w5,w2],[w11,w8,w1,w0,w47,w5],[w21,w11,w22,w1,w0,w5],[w51,w1,w3,w0,w2],[w11,w37,w1,w0,w13,w2],[w11,w12,w37,w1,w0,w2],[w46,w37,w1,w0,w5,w2],[w11,w37,w1,w0,w24,w5],[w22,w1,w156,w0,w5,w2],[w22,w10,w1,w3,w83,w2],[w17,w22,w1,w3,w83,w2],[w11,w22,w1,w83,w5,w2],[w240,w117,w1,w3,w5,w2],[w117,w1,w190,w3,w5,w2],[w22,w117,w10,w1,w3,w2],[w17,w22,w117,w1,w3,w2],[w11,w22,w117,w1,w5,w2],[w22,w1,w3,w511,w5,w2],[w433,w22,w1,w0,w5,w2],[w22,w1,w3,w502,w5,w2],[w11,w22,w10,w1,w0,w2],[w22,w51,w1,w3,w0,w2],[w17,w11,w22,w1,w0,w2],[w22,w46,w1,w0,w5,w2],[w11,w22,w1,w0,w24,w5],[w30,w11,w22,w1,w0,w5],[w443,w1,w3,w0,w5,w2],[w1,w330,w3,w0,w5,w2],[w67,w22,w1,w0,w5,w2],[w22,w1,w3,w0,w102,w2],[w22,w1,w3,w5,w63,w2],[w22,w48,w3,w0,w5,w2],[w11,w10,w8,w0,w13,w2],[w46,w8,w0,w5,w13,w2],[w17,w46,w8,w0,w5,w2],[w8,w1,w156,w0,w24,w5],[w73,w11,w8,w1,w0,w5],[w11,w8,w48,w1,w0,w5],[w11,w8,w48,w0,w5],[w301,w8,w48,w0,w5,w2],[w215,w8,w48,w3,w5,w2],[w453,w1,w191,w3,w5,w2],[w72,w116,w62,w1,w3,w6],[w10,w3,w39,w13,w4,w2],[w1,w3,w39,w9,w13,w2],[w1,w3,w353,w5,w4,w2],[w12,w1,w3,w39,w9,w2],[w16,w1,w3,w39,w5,w2],[w62,w1,w343,w0,w5,w4],[w62,w1,w3,w482,w6,w4],[w116,w62,w1,w3,w5,w4],[w65,w116,w62,w1,w3,w4],[w1,w0,w9,w25,w226,w2],[w50,w1,w341,w0,w9,w2],[w11,w50,w10,w1,w0,w4],[w50,w1,w3,w0,w29,w2],[w17,w11,w50,w1,w0,w4],[w50,w449,w1,w0,w5,w4],[w11,w50,w1,w0,w9,w5],[w16,w50,w1,w3,w0,w2],[w50,w1,w0,w9,w25,w2],[w50,w1,w3,w0,w9,w77],[w11,w10,w14,w0,w13,w4],[w11,w184,w1,w0,w5,w4],[w184,w1,w3,w0,w9,w2],[w11,w14,w1,w0,w9,w13],[w11,w14,w1,w0,w5,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 124) (nx := stop_x_4) (decHints stop_P 102 [17369856064464221775,15126765625150651353,6880606264177516343,4753480597252871050,8643484348432221215,2252911690538152511,17739431676651455487,1006467514018689426,11498520881260867517,6853739511806163901,6849479638272569852,18347474660475211260,17388698225283398413,17574721535685771091,1107189733]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w11,w14,w1,w0,w5,w29],[w11,w1,w0,w5,w202,w4],[w1,w3,w0,w9,w202,w2],[w11,w14,w1,w57,w0,w5],[w11,w12,w14,w1,w0,w9],[w14,w1,w0,w9,w5,w164],[w16,w11,w14,w1,w0,w5],[w1,w0,w25,w5,w370,w2],[w14,w1,w0,w25,w5,w77],[w242,w1,w486,w0,w5,w4],[w437,w242,w1,w3,w5,w4],[w279,w207,w1,w3,w6,w4],[w279,w207,w1,w3,w5,w4],[w10,w59,w0,w13,w4,w2],[w1,w59,w0,w9,w13,w2],[w12,w1,w59,w0,w9,w2],[w16,w1,w59,w0,w5,w2],[w116,w62,w1,w3,w6,w228],[w116,w62,w118,w1,w3,w6],[w11,w10,w1,w0,w47,w4],[w1,w3,w49,w47,w4,w2],[w17,w11,w1,w0,w47,w4],[w169,w11,w1,w47,w5,w4],[w11,w1,w0,w9,w47,w5],[w11,w1,w0,w9,w47],[w169,w1,w3,w9,w47,w2],[w16,w1,w3,w0,w47,w2],[w21,w11,w10,w0,w13,w4],[w21,w11,w1,w0,w9,w13],[w21,w11,w12,w1,w0,w9],[w21,w16,w11,w1,w0,w5],[w1,w0,w9,w5,w263,w2],[w1,w0,w25,w5,w163,w2],[w1,w0,w5,w163,w263,w2],[w1,w3,w345,w5,w163,w2],[w455,w1,w0,w9,w5,w2],[w65,w53,w3,w0,w4,w2],[w16,w10,w3,w55,w6,w2],[w16,w12,w3,w55,w6,w2],[w36,w48,w3,w6,w4,w2],[w65,w36,w1,w3,w4,w32],[w36,w1,w3,w92,w4,w32],[w16,w1,w3,w55,w357,w2],[w280,w208,w1,w3,w6,w4],[w10,w3,w0,w509,w4,w2],[w16,w10,w194,w0,w5,w2],[w16,w22,w10,w3,w0,w2],[w33,w16,w10,w0,w5,w2],[w16,w10,w3,w55,w5,w2],[w16,w10,w3,w52,w5,w2],[w16,w11,w10,w0,w5,w2],[w22,w10,w1,w194,w0,w2],[w37,w10,w194,w0,w13,w2],[w37,w88,w3,w0,w13,w2],[w11,w37,w88,w1,w0,w5],[w51,w37,w10,w3,w0,w2],[w51,w10,w3,w0,w2],[w11,w37,w10,w0,w13,w2],[w73,w11,w10,w0,w5,w4],[w10,w3,w196,w13,w4,w2],[w318,w10,w3,w0,w4,w2],[w11,w88,w10,w0,w13,w4],[w11,w10,w48,w0,w5,w4],[w10,w3,w0,w374,w4,w2],[w133,w11,w10,w0,w13,w4],[w7,w53,w3,w0,w4,w2],[w53,w1,w0,w4,w130,w2],[w168,w53,w1,w0,w4,w2],[w53,w1,w95,w0,w4,w2],[w11,w53,w1,w0,w4,w2],[w46,w10,w0,w13,w4,w2],[w53,w0,w5,w4,w130,w2],[w168,w53,w0,w5,w4,w2],[w53,w95,w0,w5,w4,w2],[w11,w53,w0,w5,w4,w2],[w11,w10,w0,w9,w13,w2],[w11,w10,w0,w24,w13,w4],[w30,w11,w10,w0,w13,w4],[w10,w0,w9,w25,w13,w2],[w10,w3,w13,w63,w4,w2],[w419,w53,w3,w0,w4,w2],[w53,w10,w0,w4,w130,w2],[w168,w53,w10,w0,w4,w2],[w53,w10,w95,w0,w4,w2],[w11,w53,w10,w0,w4,w2],[w19,w53,w3,w0,w4,w2],[w53,w0,w13,w4,w130,w2],[w168,w53,w0,w13,w4,w2],[w53,w95,w0,w13,w4,w2],[w11,w53,w0,w13,w4,w2],[w136,w10,w0,w13,w4,w2],[w10,w127,w0,w13,w4,w2],[w10,w126,w0,w13,w4,w2],[w11,w10,w0,w61,w13,w2],[w11,w10,w0,w103,w13,w4],[w110,w11,w10,w0,w13,w4],[w187,w3,w0,w13,w4,w2],[w67,w10,w0,w13,w4,w2],[w10,w3,w0,w13,w99,w2],[w10,w3,w256,w0,w4,w2],[w10,w0,w61,w371,w13,w2],[w10,w3,w13,w227,w4,w2],[w16,w10,w0,w25,w5,w2],[w11,w1,w0,w29,w13,w2],[w11,w12,w0,w9,w13,w2],[w12,w0,w9,w25,w13,w2],[w136,w1,w0,w9,w13,w2],[w136,w1,w0,w5,w61,w2],[w1,w127,w0,w9,w13,w2],[w1,w127,w0,w5,w61,w2],[w110,w1,w127,w0,w5,w4],[w234,w1,w0,w9,w13,w2],[w19,w1,w5,w227,w4,w2],[w46,w1,w0,w9,w13,w2],[w46,w1,w0,w5,w61,w2],[w1,w126,w0,w9,w13,w2],[w11,w1,w0,w9,w24,w13],[w1,w0,w9,w13,w164,w2],[w170,w1,w0,w9,w13,w2],[w16,w11,w1,w0,w13,w2],[w112,w11,w1,w0,w13,w2],[w11,w1,w0,w9,w103,w13],[w110,w11,w1,w0,w9,w13],[w233,w11,w1,w0,w5,w4],[w11,w1,w0,w24,w5,w61],[w11,w1,w0,w5,w265,w4],[w11,w1,w0,w5,w61,w103],[w38,w3,w0,w9,w13,w2],[w67,w1,w0,w9,w13,w2],[w209,w1,w3,w0,w13,w2],[w1,w3,w256,w0,w9,w2],[w54,w0,w9,w5,w13,w2],[w1,w3,w9,w13,w63,w2],[w1,w3,w55,w9,w13,w2],[w16,w1,w0,w25,w13,w2],[w33,w16,w1,w0,w13,w2],[w16,w1,w3,w55,w13,w2],[w16,w1,w3,w52,w13,w2],[w54,w1,w0,w9,w13,w2],[w54,w0,w9,w25,w13,w2],[w54,w0,w9,w13,w2],[w238,w0,w9,w25,w13,w2],[w112,w1,w0,w25,w13,w2],[w1,w0,w25,w13,w2,w77],[w1,w0,w9,w162,w13,w2],[w1,w3,w347,w9,w13,w2],[w234,w112,w1,w0,w13,w2],[w112,w1,w3,w347,w13,w2],[w112,w1,w3,w255,w13,w2],[w139,w3,w0,w9,w13,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 124) (nx := stop_x_4) (decHints stop_P 148 [9463179600281528143,3401027917854072632,15001212160188550704,9837261152664388858,13685865320891260801,5694512007192850928,8979630044887189235,790910459639644028,16000723093862153775,13400829143332872415,17397149105861687631,18383596893979013987,18036884567280602893,13685610769041731443,11461089051059125628,8940759924588146930,1747323554906108751,4266863843943578447,17856474415353021823,3386739847946075188,17559470021432511998,17860238019828743394,13569182313252958010,1319242112648946]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w214,w1,w0,w9,w13,w2],[w177,w1,w3,w9,w13,w2],[w1,w3,w9,w13,w227,w2],[w1,w140,w49,w5,w4,w2],[w105,w1,w49,w5,w4,w2],[w1,w140,w0,w5,w29,w2],[w105,w1,w0,w5,w29,w2],[w1,w140,w0,w5,w4,w43],[w105,w1,w0,w5,w4,w43],[w11,w1,w49,w5,w4,w43],[w114,w1,w49,w5,w4,w2],[w1,w49,w5,w4,w130,w43],[w114,w1,w49,w5,w4,w43],[w11,w1,w49,w5,w31,w4],[w105,w1,w49,w5,w31,w4],[w1,w49,w5,w31,w4,w130],[w11,w1,w0,w5,w29,w31],[w1,w0,w5,w29,w364,w31],[w105,w1,w0,w5,w29,w31],[w17,w54,w0,w5,w29,w2],[w11,w12,w1,w0,w29,w2],[w46,w1,w0,w5,w29,w2],[w11,w1,w0,w24,w5,w29],[w114,w1,w0,w5,w31,w4],[w1,w0,w9,w25,w5,w31],[w17,w54,w0,w9,w5,w2],[w1,w26,w81,w0,w9],[w12,w1,w340,w0,w9,w2],[w152,w12,w1,w0,w9,w2],[w11,w12,w1,w70,w9,w2],[w16,w12,w3,w70,w9,w2],[w12,w1,w70,w9,w25,w2],[w36,w1,w95,w5,w4,w32],[w11,w36,w1,w5,w4,w32],[w36,w1,w3,w9,w2,w32],[w36,w1,w5,w4,w130,w32],[w168,w36,w1,w5,w4,w32],[w36,w1,w469,w5,w4,w32],[w153,w36,w1,w5,w4,w32],[w36,w1,w3,w9,w4,w32],[w36,w1,w3,w9,w32],[w11,w36,w1,w26,w5,w4],[w152,w36,w1,w26,w5,w4],[w36,w1,w26,w5,w4,w130],[w138,w36,w1,w5,w4,w2],[w11,w12,w36,w1,w9,w2],[w11,w1,w57,w26,w0,w5],[w152,w1,w57,w26,w0,w5],[w138,w1,w57,w0,w5,w2],[w46,w1,w57,w0,w5,w2],[w11,w1,w57,w0,w24,w5],[w1,w26,w3,w0,w9,w32],[w11,w12,w1,w0,w9,w32],[w153,w12,w1,w0,w9,w2],[w153,w12,w1,w0,w9,w32],[w16,w12,w3,w0,w9,w32],[w12,w1,w0,w9,w25,w32],[w138,w1,w26,w0,w5,w4],[w11,w12,w1,w26,w0,w9],[w152,w12,w1,w26,w0,w9],[w16,w12,w26,w3,w0,w9],[w12,w1,w26,w0,w9,w25],[w1,w26,w0,w9,w25,w5],[w12,w138,w1,w0,w9,w2],[w12,w46,w1,w0,w9,w2],[w16,w11,w12,w0,w5,w2],[w11,w12,w1,w0,w9,w24],[w12,w1,w0,w9,w164,w2],[w170,w12,w1,w0,w9,w2],[w11,w12,w0,w9,w225,w2],[w16,w11,w12,w1,w0,w2],[w16,w11,w12,w0,w9,w2],[w73,w11,w12,w0,w5,w4],[w11,w12,w48,w0,w5,w4],[w16,w58,w12,w3,w0,w2],[w67,w12,w1,w0,w9,w2],[w209,w12,w1,w3,w0,w2],[w216,w1,w95,w0,w5,w4],[w216,w1,w3,w0,w9,w2],[w12,w78,w3,w0,w9,w2],[w16,w12,w0,w25,w5,w2],[w16,w51,w3,w0,w5,w2],[w33,w16,w12,w0,w5,w2],[w16,w12,w3,w55,w5,w2],[w16,w12,w3,w52,w5,w2],[w12,w1,w3,w9,w63,w2],[w12,w1,w3,w55,w9,w2],[w16,w12,w1,w0,w25,w2],[w16,w51,w1,w3,w0,w2],[w33,w16,w12,w1,w0,w2],[w16,w12,w1,w3,w55,w2],[w16,w12,w1,w3,w52,w2],[w12,w51,w3,w0,w9,w2],[w33,w16,w12,w0,w9,w2],[w16,w12,w3,w55,w9,w2],[w16,w12,w0,w25,w2],[w12,w54,w1,w0,w9,w2],[w12,w0,w9,w25,w264,w2],[w33,w12,w0,w9,w25,w2],[w12,w1,w0,w25,w2,w77],[w12,w1,w0,w9,w162,w2],[w214,w12,w1,w0,w9,w2],[w177,w12,w1,w3,w9,w2],[w1,w329,w3,w5,w4,w2],[w36,w48,w3,w5,w4,w2],[w1,w0,w9,w539,w5,w2],[w16,w46,w1,w0,w5,w2],[w16,w1,w0,w5,w164,w2],[w326,w1,w0,w9,w5,w2],[w1,w0,w9,w24,w5,w164],[w217,w1,w0,w9,w5,w2],[w16,w170,w1,w0,w5,w2],[w277,w16,w1,w0,w5,w2],[w384,w16,w1,w0,w5,w2],[w16,w11,w1,w55,w5,w2],[w16,w11,w1,w52,w5,w2],[w16,w11,w1,w0,w24,w5],[w30,w16,w11,w1,w0,w5],[w73,w11,w1,w0,w9,w5],[w11,w48,w1,w0,w9,w5],[w73,w434,w1,w0,w5,w4],[w11,w215,w48,w1,w5,w4],[w94,w155,w1,w0,w5,w2],[w239,w1,w3,w0,w9,w2],[w393,w1,w3,w0,w5,w2],[w16,w38,w3,w0,w5,w2],[w16,w67,w1,w0,w5,w2],[w1,w3,w0,w5,w363,w2],[w319,w1,w3,w0,w9,w2],[w16,w1,w3,w90,w0,w2],[w16,w1,w0,w9,w5,w60],[w33,w1,w55,w9,w5,w2],[w16,w1,w55,w25,w5,w2],[w16,w54,w1,w0,w5,w2],[w16,w54,w0,w25,w5,w2],[w16,w54,w0,w5,w2],[w16,w238,w0,w25,w5,w2],[w16,w1,w0,w162,w5,w2],[w16,w139,w3,w0,w5,w2],[w16,w214,w1,w0,w5,w2],[w16,w177,w1,w3,w5,w2],[w33,w16,w54,w0,w5,w2],[w33,w16,w1,w195,w5,w2],[w33,w16,w1,w346,w5,w2],[w33,w16,w1,w0,w5,w167],[w33,w16,w1,w0,w5,w60],[w16,w1,w0,w5,w60,w2],[w16,w1,w0,w5,w60],[w33,w16,w1,w55,w5,w2],[w33,w16,w1,w52,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 124) (nx := stop_x_4) (decHints stop_P 282 [13947136866194770747,5833156267178198983,5722656135686714735,4971797881876894964,310737332452260159,9174382537227521822,5464259692555134974,12325788471214076747,430100294374060875,9189154721329983363,11835328122050704574,5711962283931996639,9041814351482060500,2373827674475200383,12660736410235567165,1287896439935982073,6906817151342982142,16116969299020492562,12627308285311381793,17858038433876751866,9727695761428139910,9853807583019720573,18311437192215365811,14624418431085584669,3394781505423342719,14122742297451348988,10341762059866421307,12668899332570689776,6905128800247288763,9045189855311957491,8013302589318626623,4047462890651703257,4587494499962029695,17532472609694351064,11592020231411694354,3400656977782869786,18045687271354484988,12664961559550447416,17694377751767624590,10101491468221615957,2160407891724466936,13082701898794893281,6192767223424033019,8450927]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w33,w1,w52,w5,w2],[w33,w1,w0,w5,w2,w267],[w271,w33,w1,w0,w5,w2],[w16,w306,w1,w0,w5,w2],[w16,w306,w1,w55,w5,w2],[w235,w1,w3,w52,w5,w2],[w1,w3,w52,w5,w201,w2],[w16,w1,w3,w503,w5,w2],[w16,w432,w1,w0,w5,w2],[w16,w1,w471,w0,w5,w2],[w16,w1,w3,w501,w5,w2],[w16,w1,w0,w5,w365,w2],[w16,w1,w3,w5,w63,w2],[w54,w0,w9,w5,w264,w2],[w314,w54,w1,w0,w9,w2],[w54,w1,w0,w5,w2,w77],[w1,w0,w9,w25,w5,w60],[w1,w462,w0,w9,w25,w5],[w139,w1,w0,w25,w5,w2],[w1,w0,w162,w25,w5,w77],[w1,w0,w25,w24,w5,w77],[w392,w1,w0,w9,w5,w2],[w280,w208,w1,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 124) (nx := stop_x_4) (decHints stop_P 66 [8006188542928485807,12661576300703587251,1581431108727171326,13526138357724462011,18307056670365170482,9957985562239188856,12745059606149926475,13362175131509913548,17924247947501845247,36921030164655975]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := ((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ (stop_d_5_3 ++ stop_d_5_4)))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 (LevelN_append stop_l_5_3 stop_l_5_4)))
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 623 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w181,w7,w1,w23,w0,w6,w2],[w7,w8,w14,w23,w0,w6,w2],[w8,w14,w3,w23,w0,w6,w69],[w115,w8,w1,w23,w0,w6,w2],[w8,w1,w3,w89,w0,w6,w69],[w8,w14,w3,w0,w6,w13,w2],[w64,w8,w14,w3,w0,w6,w2],[w64,w1,w3,w39,w6,w4,w2],[w184,w1,w3,w0,w6,w4,w2],[w297,w1,w3,w0,w6,w4],[w1,w3,w0,w6,w202,w4,w2],[w1,w3,w89,w0,w6,w61,w2],[w1,w3,w0,w6,w61,w103,w2],[w64,w1,w3,w356,w6,w4,w2],[w64,w114,w1,w0,w6,w4,w2],[w1,w3,w0,w6,w522,w4,w2],[w64,w38,w3,w0,w6,w4,w2],[w64,w67,w1,w0,w6,w4,w2],[w412,w1,w3,w0,w6,w4,w2],[w115,w1,w79,w23,w0,w6,w2],[w1,w3,w79,w89,w0,w6,w379],[w298,w1,w3,w0,w6,w4],[w7,w8,w1,w0,w96,w5,w2],[w7,w10,w0,w96,w5,w4,w2],[w7,w12,w0,w96,w5,w4,w2],[w7,w1,w0,w224,w5,w2],[w7,w1,w0,w96,w9,w5,w2],[w7,w8,w1,w119,w0,w6,w2],[w104,w7,w8,w1,w0,w5,w2],[w104,w7,w10,w0,w5,w4,w2],[w104,w7,w12,w0,w5,w4,w2],[w104,w7,w1,w0,w9,w5,w2],[w7,w1,w20,w0,w45,w4,w2],[w7,w1,w3,w0,w45,w29,w2],[w1,w3,w0,w45,w29,w2],[w1,w3,w107,w6,w45,w4,w2],[w44,w1,w0,w45,w5,w4,w2],[w1,w59,w0,w6,w45,w4,w2],[w1,w27,w0,w45,w5,w4,w2],[w8,w14,w3,w0,w6,w45,w2],[w1,w3,w39,w6,w45,w4,w2],[w38,w3,w0,w6,w45,w4,w2],[w1,w3,w0,w6,w524,w4,w2],[w1,w3,w499,w0,w6,w4,w2],[w1,w3,w6,w45,w549,w4,w2],[w1,w126,w0,w6,w45,w4,w2],[w7,w10,w20,w0,w6,w4,w2],[w7,w10,w3,w66,w6,w4,w2],[w7,w10,w3,w0,w6,w29,w2],[w7,w10,w3,w0,w6,w4,w43],[w7,w10,w3,w0,w6,w31,w4],[w7,w1,w20,w66,w6,w4,w2],[w7,w1,w20,w49,w6,w4,w2],[w7,w1,w20,w0,w6,w29,w2],[w7,w1,w20,w0,w6,w4,w43],[w7,w1,w20,w0,w6,w31,w4],[w7,w1,w20,w0,w15,w4,w2],[w7,w8,w1,w20,w0,w6,w2],[w7,w1,w20,w0,w13,w4,w2],[w7,w1,w3,w66,w6,w29,w2],[w7,w8,w1,w3,w66,w6,w2],[w7,w1,w66,w5,w4,w2],[w7,w1,w3,w49,w6,w4,w43],[w7,w1,w3,w49,w6,w31,w4],[w7,w1,w3,w0,w6,w29,w43],[w7,w1,w3,w0,w6,w29,w31],[w44,w1,w3,w0,w6,w29,w2],[w1,w3,w27,w0,w6,w29,w2],[w7,w1,w3,w0,w15,w29,w2],[w7,w1,w0,w5,w29,w2],[w7,w8,w1,w3,w0,w6,w43],[w7,w1,w0,w5,w4,w43],[w7,w8,w1,w3,w0,w6,w31],[w7,w1,w0,w5,w31,w4],[w17,w1,w3,w107,w6,w4,w2],[w17,w44,w1,w0,w5,w4,w2],[w17,w1,w59,w0,w6,w4,w2],[w17,w1,w27,w0,w5,w4,w2],[w1,w3,w49,w6,w4,w2,w43],[w1,w3,w49,w6,w4,w43],[w1,w3,w49,w6,w31,w4,w2],[w1,w3,w49,w6,w31,w4],[w1,w3,w0,w6,w29,w31,w2],[w1,w3,w0,w6,w29,w31],[w1,w3,w0,w6,w31,w4,w43],[w8,w1,w3,w0,w6,w31],[w17,w8,w14,w3,w0,w6,w2],[w17,w1,w3,w39,w6,w4,w2],[w1,w3,w0,w6,w367,w4,w2],[w17,w38,w3,w0,w6,w4,w2],[w296,w1,w3,w0,w6,w4,w2],[w7,w1,w120,w0,w6,w4,w68],[w7,w8,w1,w120,w0,w6,w2],[w7,w8,w1,w3,w107,w6,w2],[w7,w1,w107,w6,w5,w4,w2],[w7,w1,w107,w5,w4,w2],[w7,w1,w3,w222,w0,w6,w4],[w44,w7,w1,w0,w5,w4,w68],[w1,w3,w222,w0,w6,w4],[w44,w8,w1,w3,w0,w6,w68],[w44,w7,w8,w1,w0,w5,w2],[w44,w1,w0,w5,w13,w4,w2],[w44,w7,w10,w0,w5,w4,w2],[w44,w7,w12,w0,w5,w4,w2],[w44,w7,w1,w0,w9,w5,w2],[w44,w8,w1,w0,w5,w2],[w44,w10,w1,w0,w5,w4,w2],[w44,w12,w1,w0,w5,w4,w2],[w44,w1,w0,w9,w5,w2],[w7,w8,w14,w3,w0,w6,w68],[w7,w8,w1,w0,w5,w2,w68],[w7,w14,w1,w0,w5,w4,w68],[w7,w10,w0,w5,w4,w2,w68],[w7,w12,w0,w5,w4,w2,w68],[w7,w1,w0,w9,w5,w2,w68],[w7,w1,w0,w24,w5,w4,w68],[w7,w1,w0,w540,w5,w4,w2],[w7,w1,w59,w27,w0,w6,w4],[w7,w8,w1,w59,w0,w6,w2],[w84,w7,w1,w27,w0,w5,w4],[w84,w8,w1,w3,w27,w0,w6],[w84,w7,w8,w1,w0,w5,w2],[w84,w7,w10,w0,w5,w4,w2],[w84,w7,w12,w0,w5,w4,w2],[w84,w7,w1,w0,w9,w5,w2],[w7,w8,w1,w27,w0,w5,w2],[w21,w7,w1,w27,w0,w5,w4],[w1,w27,w0,w5,w13,w4,w2],[w7,w10,w27,w0,w5,w4,w2],[w7,w12,w27,w0,w5,w4,w2],[w420,w7,w1,w0,w5,w4,w2],[w181,w7,w1,w0,w5,w2],[w7,w1,w27,w0,w9,w5,w2],[w30,w7,w1,w27,w0,w5,w4],[w272,w8,w1,w3,w27,w0,w6],[w21,w8,w1,w3,w27,w0,w6],[w8,w1,w27,w0,w5,w2],[w21,w1,w27,w0,w5,w4],[w10,w1,w27,w0,w5,w4,w2],[w12,w1,w27,w0,w5,w4,w2],[w1,w27,w0,w9,w5,w2],[w30,w1,w27,w0,w5,w4],[w7,w1,w0,w197,w5,w2],[w34,w7,w8,w1,w0,w5,w2],[w7,w1,w0,w91,w6,w4,w2],[w7,w1,w0,w91,w5,w4,w2],[w34,w7,w10,w0,w5,w4,w2],[w34,w7,w12,w0,w5,w4,w2],[w34,w7,w1,w0,w9,w5,w2],[w7,w1,w0,w41,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 623) (nx := stop_x_5) (decHints stop_P 519 [17324994889889804529,12904525976935728673,5977320283259494254,8148053751429275580,13524586462096586071,15645224387413286843,13414884092209202098,13915843564032426530,8073740348281547523,16095310304730214624,138217609571074464,270476642414989553,17508041704460004110,5623488180694066912,16969919502544408066,1347325122840042020,12623453832143387039,16081800531538739890,4866139999460788576,16155261855205130303,13218313815628678352,2266138419650920881,13426629282587239165,6337921646333154557,17383757069071822667,2963090582160410849,3599712889891977263,5441853353983389755,13408376509004517768,17941627880055792895,9529485194445138467,1440904924308248705,12827820709950030655,17446999990844232445,1006870085287378772,2883804286501816509,11713475422153485407,11593946273077315058,2383011937891399099,8428710822580016114,12889547649051582395,9581554134306783988,3472140428732501919,8586714079367579779,9254653693218293754,12663101309885894450,12874068260418543474,6848559202988980408,16126842674580317181,17431236201649049056,8586839441450528269,540905993230321698,17300285363008322363,871867643826471063,17465453102609840]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w7,w1,w42,w0,w6,w2,w69],[w7,w8,w14,w42,w0,w6,w2],[w7,w28,w8,w42,w0,w6,w2],[w7,w8,w14,w3,w0,w6,w69],[w7,w8,w1,w0,w5,w2,w69],[w150,w7,w8,w1,w3,w6,w2],[w7,w124,w8,w1,w0,w5,w2],[w7,w8,w1,w3,w39,w6,w2],[w7,w8,w14,w3,w0,w6,w56],[w7,w8,w14,w1,w0,w5,w2],[w7,w8,w14,w0,w6,w5,w2],[w7,w8,w14,w0,w5,w2],[w7,w8,w14,w3,w0,w6,w85],[w75,w7,w8,w1,w3,w6,w2],[w21,w7,w8,w1,w0,w5,w2],[w7,w28,w8,w0,w5,w2],[w7,w22,w1,w0,w6,w2],[w7,w8,w1,w81,w0,w5,w2],[w7,w37,w1,w0,w5,w2],[w7,w22,w8,w1,w0,w5,w2],[w7,w22,w1,w0,w5,w2],[w7,w10,w8,w0,w5,w2],[w7,w12,w8,w0,w5,w2],[w58,w7,w8,w1,w0,w5,w2],[w7,w8,w1,w0,w5,w2,w40],[w35,w7,w8,w1,w0,w5,w2],[w7,w8,w1,w0,w24,w5,w2],[w30,w7,w8,w1,w0,w5,w2],[w94,w8,w1,w3,w0,w6,w2],[w8,w1,w3,w128,w0,w6,w2],[w7,w186,w1,w3,w0,w6,w2],[w7,w8,w38,w3,w0,w6,w2],[w7,w74,w8,w3,w0,w6,w2],[w213,w8,w1,w3,w0,w6,w2],[w180,w8,w1,w3,w0,w6,w2],[w7,w8,w1,w141,w0,w6,w2],[w7,w8,w188,w3,w0,w6,w2],[w7,w185,w8,w3,w0,w6,w2],[w7,w1,w219,w3,w0,w6,w2],[w7,w1,w39,w6,w5,w4,w2],[w7,w1,w39,w5,w4,w2],[w7,w62,w1,w3,w0,w6,w4],[w7,w50,w1,w0,w6,w4,w2],[w7,w50,w1,w0,w5,w4,w2],[w7,w10,w14,w0,w5,w4,w2],[w7,w12,w14,w0,w5,w4,w2],[w7,w14,w1,w0,w9,w5,w2],[w75,w7,w1,w5,w4,w2],[w7,w1,w0,w5,w206,w2],[w7,w1,w0,w6,w47,w4,w2],[w7,w1,w0,w47,w5,w4,w2],[w21,w7,w10,w0,w5,w4,w2],[w21,w7,w12,w0,w5,w4,w2],[w21,w7,w1,w0,w9,w5,w2],[w7,w118,w1,w0,w5,w2],[w7,w1,w0,w5,w203,w2],[w94,w1,w0,w6,w5,w4,w2],[w1,w128,w0,w6,w5,w4,w2],[w7,w38,w0,w6,w5,w4,w2],[w7,w1,w90,w0,w6,w4,w2],[w302,w7,w1,w0,w5,w4,w2],[w7,w1,w342,w0,w5,w4,w2],[w7,w303,w1,w0,w5,w4,w2],[w300,w7,w1,w0,w5,w4,w2],[w7,w1,w0,w161,w5,w2],[w7,w1,w6,w5,w63,w4,w2],[w123,w1,w0,w6,w5,w4,w2],[w7,w10,w0,w13,w4,w2],[w7,w1,w0,w9,w13,w2],[w7,w1,w0,w5,w61,w2],[w7,w10,w1,w81,w0,w4,w2],[w7,w10,w81,w0,w5,w4,w2],[w7,w10,w81,w0,w4,w2],[w7,w1,w81,w0,w9,w5,w2],[w7,w1,w81,w0,w9,w2],[w7,w12,w10,w0,w4,w2],[w175,w7,w10,w0,w5,w4,w2],[w7,w37,w10,w0,w5,w2],[w7,w88,w10,w0,w5,w4,w2],[w133,w7,w10,w0,w5,w4,w2],[w58,w7,w10,w0,w5,w4,w2],[w7,w10,w0,w5,w4,w2,w40],[w35,w7,w10,w0,w5,w4,w2],[w7,w10,w0,w9,w5,w2],[w7,w10,w0,w24,w5,w4,w2],[w30,w7,w10,w0,w5,w4,w2],[w7,w1,w70,w5,w4,w2],[w7,w1,w57,w0,w5,w2],[w7,w1,w0,w5,w4,w32],[w7,w1,w26,w0,w5,w4],[w7,w12,w1,w0,w9,w2],[w7,w12,w137,w0,w5,w4,w2],[w12,w137,w0,w5,w4,w2],[w7,w12,w0,w70,w5,w4,w2],[w7,w12,w70,w5,w4,w2],[w7,w12,w36,w5,w4,w2],[w7,w12,w57,w0,w5,w2],[w7,w12,w0,w5,w4,w2,w32],[w7,w12,w0,w5,w4,w32],[w7,w12,w26,w0,w5,w4,w2],[w7,w12,w26,w0,w5,w4],[w58,w7,w12,w0,w5,w4,w2],[w7,w12,w0,w5,w4,w2,w40],[w35,w7,w12,w0,w5,w4,w2],[w7,w12,w0,w9,w5,w2],[w7,w12,w0,w24,w5,w4,w2],[w30,w7,w12,w0,w5,w4,w2],[w7,w1,w484,w0,w5,w4,w2],[w7,w325,w0,w5,w4,w2],[w7,w315,w0,w5,w4,w2],[w7,w1,w0,w5,w377,w2],[w7,w423,w1,w0,w5,w4,w2],[w7,w125,w1,w0,w5,w4,w2],[w58,w7,w1,w0,w9,w5,w2],[w94,w7,w1,w0,w5,w4,w2],[w94,w1,w0,w5,w4,w2],[w7,w1,w128,w0,w5,w4,w2],[w1,w128,w0,w5,w4,w2],[w7,w38,w1,w0,w5,w4,w2],[w7,w38,w0,w5,w4,w2],[w7,w74,w0,w5,w4,w2],[w7,w1,w0,w9,w5,w2,w40],[w7,w1,w0,w102,w5,w4,w2],[w7,w1,w0,w5,w99,w2],[w7,w213,w1,w0,w5,w4,w2],[w180,w7,w1,w0,w5,w4,w2],[w7,w78,w1,w0,w5,w4,w2],[w7,w1,w90,w0,w5,w4,w2],[w35,w7,w1,w0,w9,w5,w2],[w7,w1,w0,w9,w5,w129,w2],[w1,w0,w9,w5,w129,w2],[w33,w7,w1,w0,w9,w5,w2],[w33,w1,w0,w9,w5,w2],[w16,w7,w1,w0,w9,w5,w2],[w16,w7,w1,w0,w5,w2],[w7,w1,w0,w9,w5,w2,w77],[w171,w7,w1,w0,w9,w5,w2],[w7,w1,w0,w9,w24,w5,w2],[w30,w7,w1,w0,w9,w5,w2],[w7,w1,w0,w5,w546,w4,w2],[w73,w7,w1,w0,w5,w4,w2],[w7,w1,w5,w63,w4,w2],[w7,w1,w223,w0,w5,w4,w2],[w1,w223,w0,w5,w4,w2],[w7,w327,w0,w5,w4,w2],[w7,w317,w0,w5,w4,w2],[w178,w7,w1,w5,w4,w2],[w7,w1,w0,w5,w378,w2],[w7,w123,w1,w0,w5,w4,w2],[w123,w1,w0,w5,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 623) (nx := stop_x_5) (decHints stop_P 961 [6521077625195025333,6120637962189140912,9623278318556905560,9885213750209002063,9159910970837385045,17907733515849220107,16177176474384616194,12734947253542389937,13527625740881760267,13280944812584919228,13308436464038624011,1967997768857546840,13807827485359540401,16193799728338505224,18157194294056725232,5696499376120186864,13874335960713572107,5749970824748092928,9243353206916594428,13091748440420418328,12665513450818334466,9230132311944264899,9345452397232763360,18252925425739291432,3070049806848587940,17815974386452471552,18079700519915564906,5693598036364164308,16174479372454425598,16177457689451880583,6845673696238498577,6847813994480142528,4468169927429222192,1014401145943821831,153131733760356311,8937709021715372862,7710377932219756412,2165491535087581743,18311472717452329003,18194261822760280297,4468502558815608884,7417516552392675807,13164333678723075723,13513895707264928530,12785576430295340331,847259329571616511,17339966884623421919,10518379303030435706,9723478397916020559,13970279228100882256,10519583954937949963,10037961615837236743,711814086568491184,1011636521721170702,2315097194332048203,134969314830221314,1287757573680537088,383615638167299582,890636382148144974,13970336487182826415,18429258312603078149,13835856167512838685,841891693933317647,679995117448924335,17294156124909409008,1364595493480251331,2246733879258771680,14461778690723321594,10042473773891694336,2306428999787362544,504419100259283936,15719555978674027278,5703705939345743487,12947604846969025724,12054987153316461172,2644862015565932327,18424217278799871346,525608303008893784,387286458600321422,13484049925433364411,16692393329655746165,4284255521115337649,13800984063140150135,5794843512844369664,18307659613223370683,7716793903171196378,268581964792469169,3420761208124546549,13704981413736870586,17875116374845257979,12772735760153441053,13433997969941852859,3151152075320245179,1347068114872049141,4746525394402455483,16157877708717825524,16077288475437630128,8367114445512184385,17884657823248151472,12624357497553785885,9833358114401817121,9184872610080370098,6155860453089206157,16174925056145809442,5408269539902534832,3166560896505907275,17622533793470829749,21291071971150682]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w7,w48,w1,w0,w5,w4,w2],[w7,w237,w1,w0,w5,w4,w2],[w237,w1,w0,w5,w4,w2],[w7,w249,w0,w5,w4,w2],[w7,w247,w0,w5,w4,w2],[w7,w1,w0,w361,w5,w2],[w232,w7,w1,w3,w0,w6,w2],[w7,w155,w38,w3,w0,w6,w2],[w7,w74,w248,w3,w0,w6,w2],[w173,w19,w1,w3,w0,w4,w2],[w101,w1,w20,w0,w6,w4,w2],[w101,w8,w1,w0,w5,w2],[w101,w1,w0,w9,w5,w2],[w407,w1,w3,w0,w5,w2],[w395,w1,w3,w0,w5,w2],[w19,w1,w119,w0,w6,w4,w2],[w1,w3,w20,w0,w199,w4,w2],[w34,w10,w3,w0,w15,w4,w2],[w34,w19,w1,w0,w5,w4,w2],[w34,w1,w20,w0,w5,w4,w2],[w18,w1,w3,w0,w91,w4,w2],[w8,w1,w3,w0,w91,w5,w2],[w34,w22,w1,w3,w0,w5,w2],[w1,w3,w0,w9,w260,w2],[w10,w1,w3,w0,w91,w4,w2],[w17,w1,w3,w0,w91,w4,w2],[w1,w3,w0,w91,w9,w5,w2],[w1,w3,w0,w91,w9,w2],[w34,w10,w3,w0,w13,w4,w2],[w34,w1,w3,w0,w9,w13,w2],[w34,w12,w1,w3,w0,w9,w2],[w16,w34,w1,w3,w0,w5,w2],[w18,w19,w1,w20,w0,w4,w2],[w8,w1,w3,w20,w0,w15,w2],[w19,w1,w20,w0,w15,w4,w2],[w19,w1,w20,w0,w4,w2],[w1,w3,w20,w0,w41,w15,w2],[w18,w8,w14,w3,w0,w15,w2],[w18,w19,w8,w1,w3,w0,w2],[w18,w19,w1,w3,w0,w41,w2],[w8,w14,w3,w0,w15,w5,w2],[w19,w8,w14,w3,w0,w6,w2],[w19,w28,w8,w3,w0,w6,w2],[w10,w8,w3,w0,w15,w2],[w19,w8,w1,w0,w5,w2],[w11,w8,w1,w0,w15,w5,w2],[w17,w19,w8,w1,w3,w0,w2],[w46,w8,w3,w0,w6,w15,w2],[w19,w1,w120,w0,w6,w4,w2],[w1,w3,w120,w0,w6,w41,w2],[w1,w3,w39,w15,w5,w4,w2],[w19,w1,w3,w39,w6,w4,w2],[w10,w14,w3,w0,w15,w4,w2],[w19,w14,w1,w0,w5,w4,w2],[w14,w1,w3,w0,w41,w5,w2],[w14,w1,w3,w0,w15,w9,w2],[w75,w19,w1,w3,w6,w4,w2],[w149,w19,w1,w3,w0,w4,w2],[w284,w1,w3,w0,w6,w4],[w1,w59,w0,w15,w5,w4,w2],[w19,w1,w59,w0,w6,w4,w2],[w21,w10,w3,w0,w15,w4,w2],[w21,w19,w1,w0,w5,w4,w2],[w21,w11,w1,w0,w15,w5,w4],[w1,w3,w82,w0,w6,w41,w2],[w19,w1,w3,w0,w146,w4,w2],[w19,w10,w0,w5,w4,w2],[w11,w10,w0,w15,w5,w4,w2],[w58,w10,w3,w0,w15,w4,w2],[w10,w3,w0,w15,w9,w2],[w10,w3,w0,w15,w24,w4,w2],[w30,w10,w3,w0,w15,w4,w2],[w175,w10,w3,w0,w15,w4,w2],[w440,w10,w3,w0,w4,w2],[w37,w10,w3,w0,w15,w2],[w88,w10,w3,w0,w15,w4,w2],[w133,w10,w3,w0,w15,w4,w2],[w176,w10,w3,w0,w15,w4,w2],[w10,w3,w0,w15,w4,w2,w40],[w35,w10,w3,w0,w15,w4,w2],[w10,w3,w0,w41,w15,w2],[w10,w3,w0,w76,w15,w4,w2],[w100,w10,w3,w0,w15,w4,w2],[w19,w12,w0,w5,w4,w2],[w11,w12,w0,w15,w5,w4,w2],[w12,w3,w0,w15,w9,w2],[w176,w19,w1,w0,w5,w4,w2],[w19,w1,w0,w41,w5,w2],[w19,w1,w0,w76,w5,w4,w2],[w100,w19,w1,w0,w5,w4,w2],[w19,w1,w0,w350,w5,w4,w2],[w290,w19,w1,w0,w5,w4,w2],[w136,w19,w1,w0,w5,w4,w2],[w19,w1,w0,w5,w4,w2,w268],[w230,w19,w1,w0,w5,w4,w2],[w19,w1,w127,w0,w5,w4,w2],[w58,w19,w1,w0,w5,w4,w2],[w19,w1,w0,w5,w4,w2,w40],[w35,w19,w1,w0,w5,w4,w2],[w19,w1,w0,w9,w5,w2],[w19,w1,w0,w24,w5,w4,w2],[w30,w19,w1,w0,w5,w4,w2],[w46,w1,w0,w15,w5,w4,w2],[w1,w221,w0,w15,w5,w4,w2],[w11,w1,w0,w41,w15,w5,w2],[w11,w1,w0,w41,w5,w2],[w100,w11,w1,w0,w15,w5,w4],[w11,w1,w0,w15,w9,w5,w2],[w30,w11,w1,w0,w15,w5,w4],[w38,w3,w0,w15,w5,w4,w2],[w67,w1,w0,w15,w5,w4,w2],[w1,w3,w0,w360,w5,w4,w2],[w1,w3,w0,w15,w102,w4,w2],[w1,w3,w254,w0,w5,w4,w2],[w1,w3,w0,w41,w76,w5,w2],[w1,w3,w0,w41,w24,w5,w2],[w1,w3,w15,w5,w204,w4,w2],[w1,w3,w0,w76,w15,w9,w2],[w1,w126,w0,w15,w5,w4,w2],[w1,w3,w0,w15,w9,w24,w2],[w16,w1,w3,w0,w15,w2],[w278,w1,w3,w0,w15,w2],[w1,w3,w15,w5,w63,w4,w2],[w391,w1,w3,w0,w5,w4,w2],[w1,w3,w0,w359,w5,w4,w2],[w19,w1,w3,w0,w15,w29,w2],[w17,w19,w1,w3,w0,w41,w2],[w19,w1,w339,w0,w6,w4,w2],[w19,w1,w0,w6,w266,w4,w2],[w19,w1,w3,w6,w204,w4,w2],[w295,w19,w1,w3,w6,w4,w2],[w19,w1,w126,w0,w6,w4,w2],[w288,w19,w1,w3,w0,w4,w2],[w17,w19,w10,w3,w0,w4,w2],[w17,w19,w1,w20,w0,w4,w2],[w17,w19,w1,w3,w66,w4,w2],[w17,w19,w1,w3,w49,w4,w2],[w17,w19,w1,w3,w0,w29,w2],[w19,w1,w3,w0,w29,w2],[w17,w19,w1,w3,w0,w4,w43],[w17,w19,w1,w3,w0,w31,w4],[w19,w1,w3,w349,w6,w4,w2],[w136,w1,w3,w0,w6,w4,w268],[w289,w19,w1,w3,w0,w4,w2],[w230,w1,w3,w127,w0,w6,w4],[w19,w1,w3,w0,w368,w4,w2],[w308,w1,w3,w0,w6,w4,w2],[w1,w3,w335,w0,w6,w4,w2],[w19,w38,w3,w0,w6,w4,w2],[w19,w74,w3,w0,w6,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 623) (nx := stop_x_5) (decHints stop_P 605 [16150003852735237930,3089506737938637617,5621090505793462286,9358545150282141491,267880480647087032,13491445314947365808,1004602747132803840,6489123838492676426,12514660442788756224,13237452025530252032,8033014891540188087,16183684989843912449,8897725264897505201,6322991993605303804,17310648342679977925,15488221126617493307,16129360044452224497,17369661460738604928,5472941499407922205,12877972833230050016,17501036015312224258,1408703869786779723,5899440355000941755,13773177233699421986,7777965325040082742,8920249586324651963,2369003706794380849,2157286009365418463,74364034880330837,18121427195312463964,292563680305930491,4223159209029883,13722202909686430590,11897938194732092943,17712578786829923343,11020585283538109725,2157500731635978720,3017512931680325621,11460830974598582127,3098538176157906684,13766980559316910123,13384464700182477752,7052606173147242027,3128594515316705269,2454509342347504384,17707902095803004511,18209383023372699165,4062774402854786589,4374459561428168979,881649373379316530,572572345103675960,5849682386232009715,1707124532609749551,10084392024590240531,3028140722449254322,13122908841135262522,14275830288182415377,7346045121494900753,17488070000240199602,17852598480033785373,255564169170646045,17853412303823355664,13769507304248440349,17874210166504103418,8534848334101508575,1088673909667946975,16075724075631582708,2160526876460580705,17522304650352648087,17480473418676504349,16106875536623474461,1977607219224783473,2161234218186825659,8335702]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w174,w19,w1,w3,w0,w4,w2],[w435,w1,w3,w0,w6,w4,w2],[w424,w1,w3,w0,w6,w4,w2],[w19,w1,w141,w0,w6,w4,w2],[w46,w1,w3,w0,w6,w41,w2],[w1,w221,w3,w0,w6,w41,w2],[w1,w3,w474,w0,w6,w4,w2],[w430,w1,w3,w0,w6,w4,w2],[w1,w3,w0,w6,w41,w266,w2],[w1,w3,w253,w0,w6,w41,w2],[w309,w1,w3,w0,w6,w76,w4],[w285,w1,w3,w0,w6,w4],[w100,w1,w3,w253,w0,w6,w4],[w305,w1,w20,w0,w6,w4,w2],[w1,w20,w0,w144,w5,w4,w2],[w1,w3,w20,w348,w6,w4,w2],[w1,w3,w20,w0,w147,w4,w2],[w1,w20,w0,w5,w4,w2,w131],[w114,w1,w20,w0,w6,w4,w2],[w1,w3,w20,w0,w198,w4,w2],[w1,w20,w0,w97,w5,w4,w2],[w1,w20,w0,w6,w366,w4,w2],[w8,w14,w3,w20,w0,w6,w2],[w28,w8,w3,w20,w0,w6,w2],[w8,w1,w20,w0,w5,w2],[w8,w1,w3,w20,w0,w13,w2],[w1,w3,w20,w39,w6,w4,w2],[w14,w1,w20,w0,w5,w4,w2],[w87,w1,w20,w0,w6,w4,w2],[w75,w1,w3,w20,w6,w4,w2],[w21,w1,w20,w0,w5,w4,w2],[w1,w20,w82,w0,w6,w4,w2],[w10,w20,w0,w5,w4,w2],[w12,w20,w0,w5,w4,w2],[w1,w20,w0,w355,w5,w4,w2],[w293,w1,w20,w0,w5,w4,w2],[w1,w140,w20,w0,w5,w4,w2],[w1,w20,w0,w5,w4,w2,w269],[w231,w1,w20,w0,w5,w4,w2],[w105,w1,w20,w0,w5,w4,w2],[w58,w1,w20,w0,w5,w4,w2],[w1,w20,w0,w5,w4,w2,w40],[w35,w1,w20,w0,w5,w4,w2],[w1,w20,w0,w9,w5,w2],[w1,w20,w0,w24,w5,w4,w2],[w30,w1,w20,w0,w5,w4,w2],[w1,w3,w20,w0,w520,w4,w2],[w12,w3,w20,w0,w13,w4,w2],[w19,w1,w20,w0,w13,w4,w2],[w1,w3,w20,w0,w61,w13,w2],[w1,w3,w20,w354,w6,w4,w2],[w1,w3,w20,w0,w548,w4,w2],[w1,w3,w140,w0,w6,w4,w269],[w1,w3,w20,w0,w518,w4,w2],[w231,w105,w1,w3,w0,w6,w4],[w38,w3,w20,w0,w6,w4,w2],[w74,w3,w20,w0,w6,w4,w2],[w67,w1,w20,w0,w6,w4,w2],[w1,w3,w336,w0,w6,w4,w2],[w307,w1,w3,w0,w6,w4,w2],[w1,w3,w480,w0,w6,w4,w2],[w1,w468,w3,w0,w6,w4,w2],[w1,w3,w20,w0,w200,w4,w2],[w1,w3,w0,w6,w526,w4],[w18,w114,w1,w0,w5,w4,w2],[w18,w8,w14,w3,w0,w5,w2],[w18,w22,w1,w3,w0,w2],[w18,w11,w8,w1,w0,w5,w2],[w18,w46,w8,w3,w0,w6,w2],[w18,w1,w3,w39,w5,w4,w2],[w18,w50,w1,w3,w0,w4,w2],[w18,w1,w59,w0,w5,w4,w2],[w18,w1,w3,w0,w47,w4,w2],[w21,w18,w11,w1,w0,w5,w4],[w18,w11,w10,w0,w5,w4,w2],[w18,w11,w12,w0,w5,w4,w2],[w18,w310,w1,w0,w5,w4,w2],[w18,w46,w1,w0,w5,w4,w2],[w18,w11,w1,w0,w9,w5,w2],[w30,w18,w11,w1,w0,w5,w4],[w1,w3,w0,w257,w5,w4,w2],[w18,w38,w3,w0,w5,w4,w2],[w18,w67,w1,w0,w5,w4,w2],[w236,w1,w3,w0,w5,w4,w2],[w18,w1,w3,w90,w0,w4,w2],[w1,w3,w0,w5,w545,w4,w2],[w18,w1,w3,w5,w63,w4,w2],[w400,w1,w3,w0,w5,w4,w2],[w1,w3,w477,w0,w6,w4,w2],[w1,w3,w0,w6,w543,w4,w2],[w405,w1,w3,w0,w6,w4,w2],[w1,w3,w475,w0,w6,w4,w2],[w14,w1,w3,w42,w0,w6,w69],[w1,w42,w0,w5,w2,w69],[w1,w3,w142,w42,w0,w6,w69],[w8,w14,w1,w42,w0,w5,w2],[w8,w1,w82,w42,w0,w6,w2],[w28,w8,w1,w42,w0,w5,w2],[w22,w1,w42,w0,w5,w2],[w10,w8,w1,w42,w0,w5,w2],[w8,w1,w42,w0,w5,w13,w2],[w17,w8,w1,w42,w0,w5,w2],[w12,w8,w1,w42,w0,w5,w2],[w8,w1,w142,w42,w0,w5,w2],[w8,w1,w142,w0,w5,w2],[w179,w8,w1,w42,w0,w5,w2],[w179,w8,w1,w0,w5,w2],[w8,w1,w42,w0,w24,w5,w2],[w86,w8,w1,w42,w0,w5,w2],[w445,w8,w14,w1,w3,w0,w6],[w8,w14,w1,w3,w0,w5,w69],[w115,w8,w14,w1,w3,w0,w6],[w150,w8,w14,w1,w3,w6],[w22,w1,w3,w0,w5,w2,w69],[w115,w8,w1,w0,w5,w2],[w150,w8,w1,w3,w5,w2],[w8,w1,w3,w0,w24,w5,w69],[w8,w1,w3,w0,w258,w5,w2],[w22,w124,w1,w3,w0,w5,w2],[w8,w1,w3,w39,w5,w2],[w154,w8,w14,w1,w3,w6,w56],[w8,w14,w1,w3,w0,w6,w165],[w14,w1,w3,w0,w6,w165],[w62,w8,w14,w1,w3,w0,w6],[w62,w8,w1,w3,w0,w6],[w87,w8,w14,w1,w3,w0,w6],[w75,w8,w14,w1,w3,w6],[w22,w14,w1,w3,w0,w6,w2],[w50,w8,w1,w3,w0,w6,w2],[w37,w14,w1,w3,w0,w5,w2],[w22,w14,w1,w3,w0,w5,w2],[w50,w8,w1,w3,w0,w5,w2],[w8,w14,w3,w0,w5,w13,w2],[w17,w8,w14,w3,w0,w5,w2],[w11,w8,w14,w1,w0,w5],[w8,w14,w1,w156,w3,w0,w6],[w186,w14,w1,w3,w0,w6],[w8,w14,w93,w3,w0,w6],[w14,w1,w219,w3,w0,w6],[w87,w8,w1,w0,w5,w2],[w75,w8,w1,w3,w5,w2],[w8,w1,w59,w0,w5,w2],[w21,w8,w1,w3,w82,w0,w6],[w8,w1,w3,w0,w47,w5,w2],[w21,w22,w1,w3,w0,w5,w2],[w21,w11,w8,w1,w0,w5],[w8,w1,w82,w0,w5,w2],[w22,w1,w3,w83,w6,w5,w2],[w11,w22,w1,w0,w6,w5,w2],[w22,w1,w3,w0,w6,w24,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 623) (nx := stop_x_5) (decHints stop_P 633 [1195175703744545043,220120884058263553,13942865312154849806,16147287991529156659,3967099356030441457,15167862009377943403,1098316330593032181,13105318644293549568,1737811167794832342,195541409140561759,7736581567623379072,10324535081734967979,3418758897328459258,918567326820343281,149029940931075568,8655351946237909536,17870310267477807328,3607984184291871723,6855899814971989026,17488083595430027511,16938566312031335131,10309079569940135871,14479985479144246843,13769170615306226931,9823675357492393359,12912631468675752277,3319313316498503864,18141057099821584863,17778156968154495005,3565466710660823325,5866830257737470431,5825609207979651451,16381905458559695089,3798819483936570560,4072582514571686120,3589154238455353685,13264166265703072643,18155707825883569943,15636233803741691771,14714329134032545324,14963524158862438419,17568322304999772980,17357236987213247448,1242084136064887069,14392538899504417843,14955064662695087356,15644925558578186289,14451128145066035323,16594498565047701378,13514576605699312,3522039209784641068,1708640777507379128,10056414723684955120,11664084380084466719,5340701260103307571,1725864503875260047,10312826811556405052,5340689613213801983,7117432804184027295,9658080247623201740,3473120321807245440,3593927341022240782,16393947287656465200,229986188479045104,13304159971688902963,1024515280559377656,614143784708001592,24845840]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w22,w1,w3,w83,w6,w2],[w240,w22,w1,w3,w0,w6,w2],[w22,w1,w190,w3,w0,w6,w2],[w8,w1,w26,w3,w0,w6],[w46,w8,w1,w0,w6,w5,w2],[w183,w8,w1,w0,w5,w2],[w1,w219,w3,w0,w5,w2],[w73,w8,w1,w3,w0,w6,w2],[w1,w191,w3,w0,w6,w2],[w37,w1,w3,w0,w13,w2],[w12,w37,w1,w3,w0,w2],[w11,w37,w1,w0,w5,w2],[w37,w1,w3,w0,w24,w5,w2],[w11,w8,w1,w0,w5,w373,w2],[w22,w8,w1,w3,w83,w5,w2],[w8,w1,w3,w83,w5,w2],[w22,w10,w8,w1,w3,w0,w2],[w17,w22,w8,w1,w3,w0,w2],[w11,w22,w8,w1,w0,w5,w2],[w22,w1,w3,w0,w83,w5,w2],[w22,w1,w3,w83,w5,w2],[w406,w22,w1,w3,w0,w5,w2],[w22,w117,w1,w3,w5,w2],[w240,w22,w1,w3,w0,w5,w2],[w22,w1,w3,w0,w5,w2,w557],[w381,w22,w1,w3,w0,w5,w2],[w22,w1,w190,w3,w0,w5,w2],[w22,w10,w1,w3,w0,w2],[w17,w22,w1,w3,w0,w2],[w11,w22,w1,w0,w5,w2],[w58,w22,w1,w3,w0,w5,w2],[w22,w1,w3,w0,w5,w2,w40],[w35,w22,w1,w3,w0,w5,w2],[w22,w1,w3,w0,w24,w5,w2],[w30,w22,w1,w3,w0,w5,w2],[w10,w8,w3,w0,w13,w2],[w11,w10,w8,w1,w0,w5,w2],[w11,w8,w1,w0,w5,w13,w2],[w8,w1,w3,w66,w5,w2],[w8,w1,w3,w0,w5,w43],[w8,w1,w3,w0,w5,w31],[w17,w11,w8,w1,w0,w5,w2],[w8,w1,w3,w70,w5,w2],[w8,w1,w3,w0,w5,w32],[w8,w1,w26,w3,w0,w5],[w11,w12,w8,w1,w0,w5,w2],[w8,w1,w156,w0,w5,w2],[w46,w8,w1,w0,w5,w2],[w11,w8,w1,w0,w24,w5],[w30,w11,w8,w1,w0,w5],[w444,w1,w3,w0,w5,w2],[w125,w8,w1,w3,w0,w5,w2],[w186,w1,w3,w0,w5,w2],[w8,w38,w1,w3,w0,w5,w2],[w67,w8,w1,w0,w5,w2],[w8,w1,w3,w0,w102,w5,w2],[w78,w8,w1,w3,w0,w5,w2],[w8,w1,w3,w90,w0,w5,w2],[w8,w1,w3,w0,w5,w372,w2],[w73,w8,w1,w3,w0,w5,w2],[w8,w1,w3,w5,w63,w2],[w447,w1,w3,w0,w5,w2],[w178,w8,w1,w3,w5,w2],[w8,w328,w3,w0,w5,w2],[w8,w48,w1,w3,w0,w5,w2],[w8,w48,w3,w0,w5,w2],[w8,w1,w191,w3,w0,w5,w2],[w1,w191,w3,w0,w5,w2],[w8,w1,w3,w193,w0,w6,w2],[w182,w8,w1,w3,w0,w6,w2],[w8,w1,w3,w223,w0,w6,w2],[w72,w62,w1,w3,w0,w6],[w10,w1,w3,w39,w6,w4,w2],[w10,w1,w3,w39,w5,w4,w2],[w1,w3,w39,w5,w13,w4,w2],[w17,w1,w3,w39,w5,w4,w2],[w12,w1,w3,w39,w5,w4,w2],[w1,w3,w39,w9,w5,w2],[w154,w62,w1,w3,w6,w4],[w1,w3,w0,w147,w9,w2],[w116,w62,w14,w1,w3,w6,w4],[w62,w1,w3,w343,w0,w6,w4],[w416,w62,w1,w3,w0,w6,w4],[w116,w62,w1,w3,w6,w4],[w62,w1,w3,w0,w5,w4],[w65,w62,w1,w3,w0,w4],[w87,w14,w1,w0,w5,w4],[w50,w1,w3,w0,w6,w9,w2],[w16,w14,w1,w3,w0,w6,w2],[w1,w3,w0,w9,w226,w2],[w50,w1,w341,w0,w5,w4,w2],[w50,w10,w1,w3,w0,w4,w2],[w17,w50,w1,w3,w0,w4,w2],[w11,w50,w1,w0,w5,w4],[w50,w1,w3,w0,w9,w5,w2],[w50,w1,w3,w0,w9,w2],[w10,w14,w3,w0,w13,w4,w2],[w11,w10,w14,w1,w0,w5,w4],[w184,w1,w3,w0,w5,w4,w2],[w11,w14,w1,w0,w5,w13,w4],[w14,w1,w3,w0,w9,w13,w2],[w14,w1,w3,w0,w5,w61,w2],[w14,w1,w3,w0,w5,w29,w2],[w17,w11,w14,w1,w0,w5,w4],[w1,w3,w0,w5,w202,w4,w2],[w14,w1,w57,w3,w0,w5,w2],[w11,w12,w14,w1,w0,w5,w4],[w12,w14,w1,w3,w0,w9,w2],[w11,w14,w1,w0,w9,w5],[w1,w3,w0,w9,w5,w370,w2],[w16,w14,w1,w3,w0,w5,w2],[w14,w1,w0,w9,w25,w5,w2],[w14,w1,w3,w0,w9,w5,w77],[w242,w1,w3,w0,w5,w4],[w14,w250,w93,w3,w0,w6],[w207,w1,w3,w0,w6,w4],[w87,w1,w0,w9,w5,w2],[w87,w1,w0,w24,w5,w4],[w75,w1,w3,w9,w5,w2],[w396,w1,w3,w0,w5,w2],[w207,w1,w3,w0,w5,w4],[w10,w1,w59,w0,w6,w4,w2],[w10,w1,w59,w0,w5,w4,w2],[w1,w59,w0,w5,w13,w4,w2],[w17,w1,w59,w0,w5,w4,w2],[w12,w1,w59,w0,w5,w4,w2],[w1,w59,w0,w9,w5,w2],[w62,w1,w3,w0,w6,w228],[w62,w118,w1,w3,w0,w6],[w116,w28,w62,w1,w3,w6,w4],[w21,w1,w82,w0,w5,w4],[w11,w1,w0,w6,w47,w5,w4],[w169,w1,w3,w6,w47,w4,w2],[w1,w3,w0,w9,w259,w2],[w10,w1,w3,w0,w47,w4,w2],[w17,w1,w3,w0,w47,w4,w2],[w11,w1,w0,w47,w5,w4],[w169,w1,w3,w47,w5,w4,w2],[w1,w3,w0,w9,w47,w5,w2],[w1,w3,w0,w9,w47,w2],[w21,w10,w3,w0,w13,w4,w2],[w21,w11,w10,w1,w0,w5,w4],[w21,w11,w1,w0,w5,w13,w4],[w21,w1,w3,w0,w9,w13,w2],[w21,w17,w11,w1,w0,w5,w4],[w21,w11,w12,w1,w0,w5,w4],[w21,w12,w1,w3,w0,w9,w2],[w21,w11,w1,w0,w9,w5],[w21,w16,w1,w3,w0,w5,w2],[w1,w82,w0,w9,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 623) (nx := stop_x_5) (decHints stop_P 1236 [1005726674908687404,106702172625695135,1011058722731593201,1022845103996518168,5621389605217712864,4430483220060097839,10312688751238323696,16167835375501359886,1012144230849446160,16097258356949252703,14955103901228015265,11462561136135570681,16072805597972404146,1707112731511946881,922325198030292239,1430824880995163920,801061393449128415,5836595715563635151,12817023490669286671,17658348147554590193,4268028226385689373,2167834368244839649,12817080841095143420,2157659126107193623,2058390447123804571,13483206300842766815,729322946722745585,17415947445803310849,12656787172974684957,2161078967724910066,16121616859036442810,12817100505538753201,13308453222671839518,17525953522239927640,17928612542086766508,16081261293610142749,13969968260737647553,13969897891872635909,2026048848561827862,8938061397609018336,12462451055231039424,17922584034141928399,16175657759637807036,3593928594055498673,2164060013889531952,16105782440664205320,8865249691904637633,3676006897538949243,601544944061002208,5404574639544203310,9476423504984064195,5419747166422506995,9823823866037997899,2161342852621471051,13970121024213147643,6020118492725648889,2159489344088247939,13969900188595357900,2158210361099820541,14700098834794610716,16072843270446317772,3679789185990603457,17524754698422522828,16084662398506585028,17492507703807624385,12768496023019674653,8901286103208656950,13319387655498547679,3473366247289682828,14358788688588803,8875278957124006659,16419031258206522113,18429256664256093682,5412816788383573773,16069027148826680819,16105784895163565969,584914348259721681,2884042218115981360,12648273457178343659,16099229375685008886,9642733960035808465,15815392670587739003,17850368446338946290,13289311012770512157,13296798428097447863,4048175487433958535,5319278432087196419,15122855680598466318,15122850955600403962,15122839069821886586,1237934644725449595,14780237695768506848,995822313105424520,16135585978578632624,16275763732824141777,16275988291212948001,367094075885231600,1017199847067017695,16275995851921818968,17884061199845158915,2159528097416240669,10344542317623643965,2157263177367081439,16275866245534965630,14460528412606794230,16275768212251939824,8926680686293674232,17300499968660741617,18262838298053442845,12833553466081025528,10019913094262562289,3093442972941267519,16135867470156980703,17527881673232744417,17907824917038787869,17501515017801436957,16275901429790662648,4360905786497300623,17573572418463465247,17906645399053737757,9507626050174045469,1138072728753004411,2163802728198774259,454028509187155970,148064011575373320,16306974865631478576,1022332739975323136,2522071880882664160,2306546842155348447,17938364544968891891,8153830836347309853,3713674680561011103,18154537005788110322,3545198475557707549,17762775302710097934,16127141716091658013,15783783252661120497,17650451425530885088,12933829918407152,14915972490221233059,3736821178371519671,13201373232645669599,1387159252849843984,6866597456379915763,3535575425558437680,207074530323286798,17710671474762951988,6930468302189977645,3963976226220859871,3314053248920264184,9916770455025300080,16084775356002606579,4087845554256476162,16072845919132855800,10389224773970162178,17428793669497324255,649327058666587083,1009061405544079198]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w30,w1,w82,w0,w5,w4],[w1,w3,w0,w6,w163,w2],[w1,w3,w0,w9,w5,w163,w2],[w1,w3,w0,w5,w163,w2],[w28,w1,w0,w9,w25,w5,w2],[w53,w3,w0,w6,w4,w2],[w11,w10,w0,w6,w13,w4,w2],[w125,w10,w3,w0,w6,w4,w2],[w16,w10,w3,w0,w6,w2],[w73,w10,w3,w0,w6,w4,w2],[w10,w1,w3,w6,w63,w4,w2],[w10,w48,w3,w0,w6,w4,w2],[w37,w88,w1,w3,w0,w6,w2],[w10,w1,w3,w196,w6,w4,w2],[w187,w1,w3,w0,w6,w4,w2],[w320,w1,w3,w0,w6,w4,w2],[w78,w10,w3,w0,w6,w4,w2],[w11,w1,w0,w6,w9,w13,w2],[w233,w1,w3,w0,w6,w4,w2],[w1,w3,w0,w6,w265,w4,w2],[w1,w3,w0,w6,w9,w31],[w17,w1,w3,w6,w63,w4,w2],[w1,w26,w3,w0,w6,w9],[w11,w12,w1,w0,w6,w9,w2],[w16,w12,w3,w0,w6,w2],[w73,w12,w3,w0,w6,w4,w2],[w12,w48,w3,w0,w6,w4,w2],[w36,w1,w3,w6,w4,w2,w32],[w36,w1,w3,w6,w4,w32],[w36,w1,w26,w3,w6,w4,w2],[w36,w1,w26,w3,w6,w4],[w1,w57,w26,w3,w0,w6,w2],[w1,w57,w26,w3,w0,w6],[w1,w26,w3,w0,w6,w4,w32],[w46,w1,w0,w6,w9,w5,w2],[w16,w11,w1,w0,w6,w5,w2],[w11,w48,w1,w0,w6,w5,w4],[w232,w1,w3,w0,w5,w2],[w276,w1,w3,w0,w6,w4,w2],[w291,w1,w3,w0,w6,w4,w2],[w183,w1,w0,w9,w5,w2],[w16,w1,w3,w55,w6,w5,w2],[w16,w1,w3,w0,w6,w24,w2],[w73,w1,w3,w0,w6,w9,w2],[w16,w1,w3,w55,w6,w2],[w16,w1,w3,w0,w357,w2],[w235,w16,w1,w3,w0,w6,w2],[w16,w1,w3,w0,w6,w201,w2],[w208,w1,w3,w0,w6,w4],[w17,w11,w10,w0,w5,w4,w2],[w125,w10,w3,w0,w5,w4,w2],[w175,w10,w3,w0,w13,w4,w2],[w11,w12,w10,w1,w0,w4,w2],[w16,w37,w10,w3,w0,w5,w2],[w16,w10,w3,w0,w5,w2],[w37,w10,w1,w194,w0,w5,w2],[w22,w37,w10,w1,w3,w0,w2],[w37,w88,w1,w3,w0,w5,w2],[w37,w10,w3,w0,w13,w2],[w11,w37,w10,w1,w0,w5,w2],[w73,w10,w3,w0,w5,w4,w2],[w10,w1,w3,w196,w5,w4,w2],[w88,w10,w3,w0,w13,w4,w2],[w11,w88,w10,w1,w0,w5,w4],[w10,w48,w3,w0,w5,w4,w2],[w133,w10,w3,w0,w13,w4,w2],[w133,w11,w10,w1,w0,w5,w4],[w53,w1,w3,w0,w4,w2],[w11,w10,w1,w0,w13,w4,w2],[w53,w3,w0,w5,w4,w2],[w11,w10,w0,w5,w13,w4,w2],[w58,w10,w3,w0,w13,w4,w2],[w10,w3,w0,w9,w13,w2],[w10,w3,w0,w24,w13,w4,w2],[w30,w10,w3,w0,w13,w4,w2],[w53,w10,w3,w0,w4,w2],[w53,w3,w0,w13,w4,w2],[w19,w10,w0,w13,w4,w2],[w11,w10,w0,w13,w4,w2],[w211,w10,w3,w0,w13,w4,w2],[w10,w3,w0,w13,w4,w2,w40],[w35,w10,w3,w0,w13,w4,w2],[w10,w3,w0,w61,w13,w2],[w10,w3,w0,w103,w13,w4,w2],[w110,w10,w3,w0,w13,w4,w2],[w46,w10,w1,w0,w5,w4,w2],[w11,w10,w1,w0,w9,w5,w2],[w11,w10,w1,w0,w24,w5,w4],[w30,w11,w10,w1,w0,w5,w4],[w187,w1,w3,w0,w5,w4,w2],[w67,w10,w1,w0,w5,w4,w2],[w10,w1,w3,w0,w5,w99,w2],[w320,w1,w3,w0,w5,w4,w2],[w78,w10,w3,w0,w5,w4,w2],[w10,w1,w3,w90,w0,w4,w2],[w16,w10,w3,w0,w9,w5,w2],[w10,w1,w0,w9,w25,w5,w2],[w10,w1,w3,w5,w63,w4,w2],[w1,w3,w0,w29,w13,w2],[w17,w11,w1,w0,w13,w4,w2],[w11,w12,w0,w5,w13,w4,w2],[w12,w3,w0,w9,w13,w2],[w136,w1,w0,w5,w13,w4,w2],[w1,w127,w0,w5,w13,w4,w2],[w211,w19,w1,w0,w5,w4,w2],[w19,w1,w0,w9,w13,w2],[w19,w1,w0,w5,w61,w2],[w19,w1,w0,w5,w103,w4,w2],[w110,w19,w1,w0,w5,w4,w2],[w46,w1,w0,w5,w13,w4,w2],[w1,w126,w0,w5,w13,w4,w2],[w11,w1,w0,w9,w5,w13,w2],[w11,w1,w0,w9,w13,w2],[w11,w1,w0,w24,w5,w13,w4],[w30,w11,w1,w0,w5,w13,w4],[w11,w1,w0,w5,w61,w13,w2],[w11,w1,w0,w5,w61,w2],[w11,w1,w0,w5,w103,w13,w4],[w110,w11,w1,w0,w5,w13,w4],[w58,w1,w3,w0,w9,w13,w2],[w211,w1,w3,w0,w9,w13,w2],[w38,w3,w0,w5,w13,w4,w2],[w67,w1,w0,w5,w13,w4,w2],[w1,w3,w0,w9,w13,w2,w40],[w1,w3,w0,w102,w13,w4,w2],[w1,w3,w0,w5,w547,w4,w2],[w1,w3,w0,w5,w13,w99,w2],[w1,w3,w256,w0,w5,w4,w2],[w35,w1,w3,w0,w9,w13,w2],[w1,w0,w9,w25,w5,w13,w2],[w1,w3,w0,w9,w24,w13,w2],[w30,w1,w3,w0,w9,w13,w2],[w16,w1,w3,w0,w9,w13,w2],[w16,w1,w3,w0,w13,w2],[w1,w0,w9,w25,w13,w2],[w112,w1,w3,w0,w9,w13,w2],[w112,w1,w3,w0,w13,w2],[w1,w3,w0,w9,w13,w2,w77],[w171,w1,w3,w0,w9,w13,w2],[w1,w3,w0,w9,w103,w13,w2],[w110,w1,w3,w0,w9,w13,w2],[w1,w3,w5,w13,w63,w4,w2],[w233,w1,w3,w0,w5,w4,w2],[w1,w3,w0,w24,w5,w61,w2],[w1,w3,w0,w5,w265,w4,w2],[w1,w0,w5,w61,w371,w13,w2],[w1,w3,w0,w5,w61,w103,w2],[w1,w3,w5,w13,w227,w4,w2],[w1,w20,w0,w66,w5,w4,w2],[w1,w20,w66,w5,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 623) (nx := stop_x_5) (decHints stop_P 864 [5586449202755545600,554323197530145503,206900102388712286,3310620912472043773,18375495230746840992,15035845666327814144,17904939931955695118,2922572377112995101,157433583783245947,5190622337805058830,14663864285914694703,1359809870667536392,1004440628434585585,5329130769290752568,17501051983497532127,11669073620652538381,18131737844670206289,72146108750608909,288600923281684495,13898165488086692638,1707164622888313074,16074775194460229680,1518521220269546337,18059170724755217921,13988427240340162317,17295218684480843781,3313700307643265142,1359863822379249041,11591997241076821498,1360027773714636301,2287286411905069757,3310393052580245437,2157766993675214737,16115004538107313217,9003027641000587298,8970048006120415967,16103754888821731808,18072893824991695906,4226672471428868,16103456625236714207,4680967203887367714,4045040615786226399,16108760059490935519,13839540697917753378,18360941634593631733,482132216008454969,16128003724586180494,9435097156763385378,13617142560894038751,17861381872683179900,17524314442239635501,1081127815687914285,3312333972751724016,14497895607977566067,15712485373323773895,11758325999996040640,1011114051247338511,50434567764504591,18316948732571824863,3310150321596068653,4818627498252361492,6065776710435741188,16069107418713703135,6655331223313708354,14133104064564507359,9524544914155777527,4818750643672113020,4818785827985559307,17573117206787459021,9524541193052812333,17961163816548286588,16094866909032285485,10277741943676054082,16084759259011691231,16105610256191454482,17887962521125385506,4818842758251971373,1664014288968759067,8867039297200846001,5971699510352545903,1526149292057769201,9777793059573857087,12957933514638883247,6629339530965081858,17861375019614285298,15393244087393755132,3311644220144349959,3312038751813630053,41990291222355829,17677436690191540075,7740330973675418925,1018904803322254047,17965667233870598879,5971663283331194743,3310836416867806716,11485073998685189093,3310496714958173125,5971516017478918085,3312906651570613749,207057959394446118,3311380336850367431,5971603978523434838,3665796153703017983,901896348778756152,2112997336737525237,5997354203086897969,5056972022215041759,3313034002110492147,3310286137959166806,13127425852998303654,14961203197826249347,3313632136790420976,15289145771475221940,16133070294116800443,16071955077138419042,12877691082760912482,2665958218457280706,5694570806393900139,17874207971785653586,3310834982335672381,3106926302107721527,3311221473152732656,8277448087219396375,4466718401529619191,10893629940242149599,11902436244488118059,5971609373921473247,10893635556332744186,16138664589171589343,198003214609415538,17537826095283317550,9430374510511523885,1598204689346667761,9430333307940429580,6209884230158066931,9781645627300131551,8515727686316786283,16069257311480914299,3311925694545968962,18109782264948816790,2373976850121308205,119]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w1,w20,w49,w5,w4,w2],[w1,w20,w0,w5,w29,w2],[w1,w20,w0,w5,w4,w2,w43],[w1,w20,w0,w5,w4,w43],[w1,w20,w0,w5,w31,w4,w2],[w1,w20,w0,w5,w31,w4],[w17,w1,w140,w0,w5,w4,w2],[w17,w105,w1,w0,w5,w4,w2],[w1,w3,w66,w5,w29,w2],[w17,w11,w1,w66,w5,w4,w2],[w1,w3,w66,w9,w5,w2],[w1,w3,w49,w5,w4,w2,w43],[w1,w3,w49,w5,w4,w43],[w1,w3,w49,w5,w31,w4,w2],[w1,w3,w49,w5,w31,w4],[w17,w11,w1,w49,w5,w4,w2],[w1,w3,w0,w5,w29,w43],[w1,w3,w0,w5,w29,w31,w2],[w1,w3,w0,w5,w29,w31],[w17,w1,w0,w5,w29,w364,w2],[w17,w11,w1,w0,w5,w29,w2],[w12,w1,w3,w0,w29,w2],[w11,w1,w0,w5,w29,w2],[w1,w3,w0,w24,w5,w29,w2],[w1,w3,w0,w5,w31,w4,w43],[w17,w11,w1,w0,w5,w4,w43],[w17,w114,w1,w0,w5,w4,w2],[w17,w114,w1,w0,w5,w4,w43],[w1,w3,w0,w9,w5,w43],[w17,w11,w1,w0,w5,w31,w4],[w17,w105,w1,w0,w5,w31,w4],[w1,w3,w0,w9,w5,w31],[w17,w11,w12,w1,w0,w4,w2],[w17,w11,w12,w0,w5,w4,w2],[w17,w46,w1,w0,w5,w4,w2],[w17,w11,w1,w0,w9,w5,w2],[w17,w11,w1,w0,w24,w5,w4],[w30,w17,w11,w1,w0,w5,w4],[w1,w3,w0,w5,w367,w4,w2],[w17,w38,w3,w0,w5,w4,w2],[w17,w67,w1,w0,w5,w4,w2],[w17,w1,w3,w0,w5,w99,w2],[w296,w1,w3,w0,w5,w4,w2],[w17,w1,w3,w90,w0,w4,w2],[w17,w1,w0,w9,w25,w5,w2],[w17,w1,w3,w5,w63,w4,w2],[w1,w81,w70,w5,w4,w2],[w1,w81,w0,w5,w4,w32],[w1,w26,w81,w0,w5,w4],[w12,w1,w340,w0,w5,w4,w2],[w152,w12,w1,w0,w5,w4,w2],[w12,w1,w81,w0,w9,w2],[w12,w1,w3,w0,w70,w9,w2],[w1,w57,w3,w70,w5,w2],[w11,w12,w1,w70,w5,w4,w2],[w12,w1,w3,w70,w9,w2],[w1,w3,w70,w9,w5,w2],[w36,w1,w3,w5,w4,w2,w32],[w36,w1,w3,w5,w4,w32],[w36,w1,w26,w3,w5,w4,w2],[w36,w1,w26,w3,w5,w4],[w11,w12,w36,w1,w5,w4,w2],[w12,w36,w1,w3,w9,w2],[w1,w57,w3,w0,w5,w32],[w1,w57,w26,w3,w0,w5,w2],[w1,w57,w26,w3,w0,w5],[w11,w12,w1,w57,w0,w5,w2],[w11,w1,w57,w0,w5,w2],[w1,w57,w3,w0,w24,w5,w2],[w1,w26,w3,w0,w5,w4,w32],[w11,w12,w1,w0,w5,w4,w32],[w153,w12,w1,w0,w5,w4,w2],[w12,w1,w3,w0,w9,w2,w32],[w153,w12,w1,w0,w5,w4,w32],[w12,w1,w3,w0,w9,w32],[w1,w3,w0,w9,w5,w32],[w11,w12,w1,w26,w0,w5,w4],[w12,w1,w26,w3,w0,w9,w2],[w152,w12,w1,w26,w0,w5,w4],[w12,w1,w26,w3,w0,w9],[w1,w26,w3,w0,w9,w5],[w12,w138,w1,w0,w5,w4,w2],[w12,w46,w1,w0,w5,w4,w2],[w11,w12,w1,w0,w9,w5,w2],[w11,w12,w1,w0,w9,w2],[w11,w12,w1,w0,w24,w5,w4],[w30,w11,w12,w1,w0,w5,w4],[w12,w125,w3,w0,w5,w4,w2],[w58,w12,w1,w3,w0,w9,w2],[w1,w331,w3,w0,w5,w4,w2],[w67,w12,w1,w0,w5,w4,w2],[w12,w1,w3,w0,w9,w2,w40],[w12,w1,w3,w0,w102,w4,w2],[w12,w1,w3,w0,w5,w99,w2],[w216,w1,w3,w0,w5,w4,w2],[w12,w78,w3,w0,w5,w4,w2],[w35,w12,w1,w3,w0,w9,w2],[w16,w12,w3,w0,w9,w5,w2],[w16,w12,w3,w0,w5,w2],[w12,w1,w0,w9,w25,w5,w2],[w12,w1,w3,w0,w9,w24,w2],[w30,w12,w1,w3,w0,w9,w2],[w12,w3,w0,w9,w225,w2],[w16,w12,w1,w3,w0,w9,w2],[w16,w12,w1,w3,w0,w2],[w16,w12,w3,w0,w9,w2],[w12,w1,w0,w9,w25,w2],[w12,w1,w3,w0,w9,w2,w77],[w171,w12,w1,w3,w0,w9,w2],[w73,w12,w3,w0,w5,w4,w2],[w12,w1,w3,w5,w63,w4,w2],[w12,w48,w3,w0,w5,w4,w2],[w46,w1,w0,w9,w5,w2],[w1,w0,w9,w5,w164,w2],[w170,w1,w0,w9,w5,w2],[w11,w1,w0,w9,w5,w225,w2],[w16,w11,w1,w0,w9,w5,w2],[w16,w11,w1,w0,w5,w2],[w11,w1,w0,w9,w24,w5],[w30,w11,w1,w0,w9,w5],[w73,w11,w1,w0,w5,w4],[w11,w48,w1,w0,w5,w4],[w390,w1,w3,w0,w5,w2],[w125,w1,w3,w0,w9,w5,w2],[w16,w58,w1,w3,w0,w5,w2],[w94,w38,w1,w0,w5,w4,w2],[w239,w1,w3,w0,w5,w4,w2],[w155,w38,w1,w3,w0,w5,w2],[w38,w1,w3,w0,w9,w5,w2],[w1,w193,w0,w5,w4,w2],[w67,w1,w0,w9,w5,w2],[w16,w1,w3,w0,w5,w2,w40],[w209,w1,w3,w0,w5,w2],[w1,w3,w0,w9,w102,w5,w2],[w276,w1,w3,w0,w5,w4,w2],[w1,w3,w0,w537,w102,w5,w2],[w182,w1,w0,w5,w4,w2],[w319,w1,w3,w0,w5,w4,w2],[w78,w1,w3,w0,w9,w5,w2],[w1,w3,w0,w9,w261,w2],[w291,w1,w3,w0,w5,w4,w2],[w1,w3,w90,w0,w9,w5,w2],[w1,w3,w90,w0,w9,w2],[w16,w35,w1,w3,w0,w5,w2],[w428,w1,w0,w9,w5,w2],[w33,w16,w1,w0,w9,w5,w2],[w16,w1,w3,w55,w9,w5,w2],[w1,w3,w55,w9,w5,w2],[w16,w1,w0,w25,w5,w2],[w16,w1,w3,w0,w5,w2,w77]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 623) (nx := stop_x_5) (decHints stop_P 1456 [9430335506936477152,3311978470991166981,192363925161836664,16285132769117031262,16101119636575247873,12864582872364713090,11490984993890367282,18306986778624778278,16132158537685015309,12466218528313029040,13439550004879457197,17331555557080313328,16106576477765486637,6980394901782400386,17336059156710829561,16071427320683927053,8467576231547636064,1045643976922443579,17835062871623664446,877988628840544525,3312275341677073119,16083113704676851769,16102670990591259282,3311080666943386032,13619023322025091097,10583337033749462461,3310799794670350614,3311609992640185177,11471085486281405305,3314005695779757862,5456161516197989288,9430497392925531955,63963026258080957,16730299944386101475,3312266881373757315,16086298848364240888,17308141512924105106,9916779135959521581,4233910405768319711,3418979994473577176,7124546373873446388,17825004893570560566,6860050902037861901,3551958282463087479,12788859236030214151,3146096364629209318,4468375103850118591,16175657758634782843,1955228556017414197,8228089244653652096,3312600601439215839,15649430583408294601,76569679179067616,12683033756727161520,16072793675909377532,10583398848627520384,34756791179921341,828013279725023355,16802358305212986639,5832438654634012896,10583193064238351631,10583266662793489919,556998091064688142,17344104194057826427,16070144459062566866,3312013656151946402,17296534924872773754,11736162985707506627,17428940400392867338,17310163492172413453,15721485772594858541,16080715984922180911,1228937069555743394,17555839548728258784,17617815728153467437,3683397637941034055,18023186619220296448,17296478585248348717,12889198710891710477,12744996846681760240,2589657721669407473,16092268226707370719,17380300455584939745,17416046562030336813,3797276518166186797,3800246278925528562,5420695624992289203,13092773121335014111,13232384787838873080,16155271714536626996,16162094192508486898,16197492863021034992,14487510122970689008,1023408360000360671,3076766699476407088,3314546931755310963,10583330804354042811,8334806094440276477,14640622614696665823,10583355702769479904,17357051028407070219,12889244056888007469,18099395192927855102,17635430798190477448,3513616585606175533,14041988528107723255,16105775222829692081,877625520703533762,3310641464999776991,890015873589501772,17358434176679711455,17316264898332909316,16108300509347015725,3045268059967061985,4336396631591824888,9403761705533759282,1800246740089050995,825130291512545330,17924265067811906360,13622893830029036589,53243812747351921,15194907631828255455,14416254262449024496,3312346754570036991,17641408144220868653,17856910365335510317,1247914619913120813,12029627939116938235,4336395451968831439,16084800478965584607,14551143434881631152,10033188561871686128,17857531170467476063,15195001713085955498,15195001157654273801,1228933848155106810,8948080560782694112,17090588667452514109,15311957567317663613,3313479258541207031,1021749595038998411,14969199870196256381,1033774572206159551,12889053841221323709,15623796063329791481,6895839936164802043,16108122410900663794,1568061215869752546,18430667974803074552,1006578443435605549,16347910635288130197,17785523314125142920,9848296999591583277,2158720458809860831,14042158964454645738,17321653193447513729,1089295781285809197,3310448333276099763,9300935860025353198,14041966549736283955,5441337052361601925,15328063251288605407,1093808335860319162,3399639319169478131,3311640159785770803,1278509917985389606,16079590084539530300,3310693141915236290,16347907415568736144,17897073964275159950,16734300890032209709,16394104496076820017,3326456841586552304,13970056290326732707,18281010195799924620,3314314918972534573,3800688300105260972,11592125734503117535,22659766446329339,17559817221192552193,3799897750451174445,13100740417220071457,17679145851033613492,6196094227005249718,2690303356764615391,12912122723851771394,3313350665059562291,4033029608028966860,4359749349353194463,17632525902912942815,3679401510650961768,2789162014965969681,2163052834406274352,512849776373408341,15194881525977988592,556115941188664832,3368905521237632,6128985337479028603,12684404981641545851,3115937342375854774,4463915912264674640,17090592905987341120,1082884749594063375,17442248109044457246,517348872918523696,12514692026747835103,1514299151252133809,3105000999773088526,16100436794685731669,17389206921838508035,16077056791495513901,17362185392793653474,4463835805978731549,3493720512]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w16,w171,w1,w3,w0,w5,w2],[w33,w16,w1,w0,w5,w2],[w16,w1,w3,w0,w55,w5,w2],[w16,w1,w3,w55,w5,w2],[w389,w16,w1,w3,w0,w5,w2],[w16,w1,w3,w52,w5,w2],[w235,w16,w1,w3,w0,w5,w2],[w16,w1,w3,w0,w5,w2,w267],[w271,w16,w1,w3,w0,w5,w2],[w16,w1,w3,w0,w5,w201,w2],[w16,w1,w3,w0,w24,w5,w2],[w30,w16,w1,w3,w0,w5,w2],[w54,w1,w0,w9,w25,w5,w2],[w54,w1,w0,w9,w5,w2],[w1,w0,w9,w25,w5,w264,w2],[w33,w1,w0,w9,w25,w5,w2],[w238,w1,w0,w9,w25,w5,w2],[w1,w0,w25,w5,w2,w77],[w1,w0,w9,w162,w25,w5,w2],[w1,w0,w9,w162,w5,w2],[w170,w1,w0,w9,w25,w5,w2],[w1,w0,w9,w25,w24,w5,w2],[w86,w1,w0,w9,w25,w5,w2],[w139,w1,w3,w0,w9,w5,w2],[w214,w1,w0,w9,w5,w2],[w177,w1,w3,w9,w5,w2],[w1,w3,w0,w9,w24,w5,w77],[w73,w1,w3,w0,w9,w5,w2],[w1,w3,w9,w5,w63,w2],[w178,w1,w3,w9,w5,w2],[w48,w1,w3,w0,w9,w5,w2],[w73,w1,w478,w0,w5,w4,w2],[w208,w1,w3,w0,w5,w4],[w301,w48,w1,w0,w5,w4,w2],[w215,w48,w1,w3,w5,w4,w2],[w94,w155,w1,w3,w0,w6,w2],[w429,w1,w3,w0,w6,w4,w2],[w248,w1,w3,w193,w0,w6,w2],[w425,w1,w3,w0,w6,w4,w2],[w182,w1,w250,w3,w0,w6,w2],[w1,w3,w479,w0,w6,w4,w2],[w427,w1,w3,w0,w6,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 623) (nx := stop_x_5) (decHints stop_P 411 [17488234860205783056,16104940394313146429,3109504580853825283,1431882164277010193,17360167186071633394,8159954859301228861,9312864460919201579,17470271787877602271,17566306924375289133,1247846681602531645,2157767445604856335,15194924338396716868,1274868330910264827,17487724679831354895,17731761902898319744,3311185730823511936,16123236257864617799,13920051686543523091,1572565292238009055,17488340809781088030,4463823823906479917,14173073542718814401,161561155715808755,10465787947094630187,17564640939749924683,4464741645531248909,10038927287614443826,18244609041055024095,12879505347424511789,18124889885695671135,16104940432198459373,3312242356919334258,18146707136630153129,3405352432969179131,13164438523198224059,3313859736578683670,4593585108458089278,13290931260931711967,12046550943020498424,10537846155527906015,5828680729668828691,8867927669390390099,4464055941387485521,3313368256223246496,3856070326919332702,8901447690454185998,9460797533226762577,4465109983926733656,5461619767842627504,9430467517004058931,8880175097863613937,18231661011803261819,2167129686916671533,14677862250261557555,9164244906635628411,3311029593805430264,8901286081548443638,16383540949078749672,9230042452012884736,2584823254857473840,10734927856902725757,13524511974456212443,3175436803629719037,76569994055119583]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ stop_d_6_7)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 stop_l_6_7)))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 1092 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w44,w7,w1,w23,w0,w6,w4,w2],[w7,w1,w23,w0,w6,w4,w2,w68],[w84,w7,w1,w23,w0,w6,w4,w2],[w7,w1,w27,w23,w0,w6,w4,w2],[w7,w8,w1,w23,w0,w6,w2],[w7,w14,w1,w23,w0,w6,w4,w2],[w21,w7,w1,w23,w0,w6,w4,w2],[w7,w1,w0,w6,w13,w4,w2],[w64,w7,w1,w0,w6,w4,w2],[w7,w1,w79,w23,w0,w6,w2],[w7,w1,w89,w23,w0,w6,w4,w2],[w134,w7,w1,w23,w0,w6,w4,w2],[w101,w1,w23,w0,w6,w4,w2],[w1,w3,w23,w0,w197,w6,w2],[w64,w34,w1,w3,w0,w6,w4,w2],[w19,w1,w23,w0,w6,w4,w2],[w64,w1,w3,w0,w15,w4,w2],[w1,w3,w23,w0,w6,w41,w2],[w18,w1,w3,w0,w13,w4,w2],[w8,w1,w3,w23,w0,w6,w2,w69],[w124,w8,w1,w3,w23,w0,w6,w2],[w8,w14,w1,w3,w23,w0,w6,w2],[w8,w14,w3,w23,w0,w6,w2],[w21,w8,w1,w3,w23,w0,w6,w2],[w28,w8,w3,w23,w0,w6,w2],[w8,w1,w3,w0,w6,w13,w2],[w64,w8,w1,w3,w0,w6,w2],[w8,w1,w3,w89,w23,w0,w6,w2],[w8,w1,w3,w89,w0,w6,w2],[w134,w8,w1,w3,w23,w0,w6,w2],[w151,w8,w1,w3,w0,w6,w2],[w1,w3,w23,w39,w6,w4,w2],[w14,w1,w3,w0,w6,w13,w4,w2],[w64,w14,w1,w3,w0,w6,w4,w2],[w14,w1,w3,w79,w23,w0,w6,w2],[w14,w1,w3,w79,w0,w6,w2],[w87,w1,w23,w0,w6,w4,w2],[w1,w3,w89,w0,w6,w4,w56],[w75,w1,w3,w23,w6,w4,w2],[w1,w3,w23,w0,w6,w206,w2],[w21,w1,w3,w0,w6,w13,w4,w2],[w21,w64,w1,w3,w0,w6,w4,w2],[w21,w1,w3,w79,w23,w0,w6,w2],[w21,w151,w1,w3,w0,w6,w4],[w1,w82,w23,w0,w6,w4,w2],[w118,w1,w3,w23,w0,w6,w2],[w28,w1,w3,w79,w0,w6,w2],[w1,w3,w23,w0,w515,w6,w2],[w64,w294,w1,w3,w0,w6,w4,w2],[w64,w1,w3,w0,w13,w4,w2],[w1,w3,w79,w0,w6,w13,w2],[w1,w3,w89,w0,w6,w13,w4,w2],[w134,w1,w3,w0,w6,w13,w4,w2],[w1,w3,w23,w0,w6,w61,w2],[w12,w3,w0,w6,w13,w4,w2],[w19,w1,w0,w6,w13,w4,w2],[w1,w3,w0,w6,w61,w13,w2],[w1,w3,w0,w6,w103,w13,w4,w2],[w110,w1,w3,w0,w6,w13,w4,w2],[w64,w1,w3,w79,w0,w6,w2],[w64,w1,w3,w89,w0,w6,w4,w2],[w134,w64,w1,w3,w0,w6,w4,w2],[w64,w1,w3,w0,w505,w6,w4,w2],[w64,w1,w3,w0,w6,w4,w2,w556],[w64,w1,w3,w0,w6,w521,w4,w2],[w64,w1,w3,w0,w6,w4,w2,w40],[w64,w35,w1,w3,w0,w6,w4,w2],[w1,w3,w79,w23,w0,w6,w2,w379],[w417,w1,w3,w79,w23,w0,w6,w2],[w1,w3,w79,w89,w23,w0,w6,w2],[w1,w3,w79,w89,w0,w6,w2],[w134,w1,w3,w79,w23,w0,w6,w2],[w151,w1,w3,w79,w0,w6,w2],[w1,w3,w23,w356,w6,w4,w2],[w1,w3,w89,w0,w6,w4,w380],[w411,w1,w3,w23,w6,w4,w2],[w1,w3,w23,w0,w6,w551,w2],[w134,w151,w1,w3,w0,w6,w4],[w1,w3,w492,w23,w0,w6,w2],[w1,w3,w23,w0,w6,w203,w2],[w38,w3,w23,w0,w6,w4,w2],[w74,w3,w23,w0,w6,w4,w2],[w67,w1,w23,w0,w6,w4,w2],[w1,w3,w493,w0,w6,w4,w2],[w415,w1,w3,w0,w6,w4,w2],[w1,w3,w23,w0,w6,w99,w2],[w1,w3,w498,w0,w6,w4,w2],[w1,w3,w488,w0,w6,w4,w2],[w1,w3,w23,w0,w161,w6,w2],[w1,w3,w0,w96,w6,w45,w4,w2],[w17,w1,w3,w0,w96,w6,w4,w2],[w7,w8,w1,w3,w0,w96,w6,w2],[w7,w1,w0,w96,w6,w5,w4,w2],[w7,w1,w0,w96,w5,w4,w2],[w288,w7,w1,w3,w0,w6,w4,w2],[w7,w1,w3,w0,w224,w6,w2],[w7,w1,w119,w0,w6,w4,w2],[w7,w1,w3,w0,w6,w519,w4,w2],[w104,w1,w3,w0,w6,w45,w4,w2],[w17,w104,w1,w3,w0,w6,w4,w2],[w104,w7,w8,w1,w3,w0,w6,w2],[w104,w7,w1,w0,w6,w5,w4,w2],[w104,w7,w1,w0,w5,w4,w2],[w17,w7,w1,w3,w0,w45,w4,w2],[w17,w1,w3,w0,w45,w4,w2],[w44,w1,w3,w0,w6,w45,w4,w2],[w1,w3,w0,w6,w45,w4,w2,w68],[w84,w1,w3,w0,w6,w45,w4,w2],[w1,w3,w27,w0,w6,w45,w4,w2],[w18,w7,w1,w3,w0,w45,w4,w2],[w7,w8,w1,w3,w0,w6,w45,w2],[w7,w1,w0,w45,w5,w4,w2],[w34,w1,w3,w0,w6,w45,w4,w2],[w18,w1,w3,w0,w45,w4,w2],[w8,w1,w3,w0,w6,w45,w2],[w14,w1,w3,w0,w6,w45,w4,w2],[w21,w1,w3,w0,w6,w45,w4,w2],[w409,w1,w3,w0,w6,w45,w4,w2],[w1,w3,w0,w6,w45,w4,w2,w40],[w35,w1,w3,w0,w6,w45,w4,w2],[w1,w3,w0,w6,w523,w45,w4,w2],[w382,w1,w3,w0,w6,w45,w4,w2],[w17,w7,w10,w3,w0,w6,w4,w2],[w17,w7,w1,w20,w0,w6,w4,w2],[w7,w1,w20,w0,w6,w4,w2],[w17,w7,w1,w3,w66,w6,w4,w2],[w7,w1,w3,w66,w6,w4,w2],[w17,w7,w1,w3,w49,w6,w4,w2],[w17,w7,w1,w3,w0,w6,w29,w2],[w7,w1,w3,w0,w6,w29,w2],[w17,w7,w1,w3,w0,w6,w4,w43],[w7,w1,w3,w0,w6,w4,w43],[w17,w7,w1,w3,w0,w6,w31,w4],[w7,w1,w3,w0,w6,w31,w4],[w17,w44,w1,w3,w0,w6,w4,w2],[w17,w1,w3,w0,w6,w4,w2,w68],[w84,w17,w1,w3,w0,w6,w4,w2],[w17,w1,w3,w27,w0,w6,w4,w2],[w17,w7,w1,w3,w0,w15,w4,w2],[w17,w7,w8,w1,w3,w0,w6,w2],[w17,w7,w1,w0,w5,w4,w2],[w17,w10,w3,w0,w6,w4,w2],[w17,w1,w20,w0,w6,w4,w2],[w17,w1,w3,w0,w66,w6,w4,w2],[w17,w1,w3,w66,w6,w4,w2],[w17,w1,w3,w49,w6,w4,w2],[w17,w1,w3,w0,w6,w29,w2],[w17,w1,w3,w0,w6,w4,w2,w43],[w17,w1,w3,w0,w6,w4,w43],[w17,w1,w3,w0,w6,w31,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1092) (nx := stop_x_6) (decHints stop_P 2361 [6126567804207412906,2368930718756963600,549168340243778410,2316272979834572843,361728363154418432,12682712016398654977,2162858454117793824,32616394153921348,78033440020186135,7710515508260652816,12540749399929821952,2166232549016211468,3115928824886392288,76578790515501824,16171034293264535760,5440594826192400416,5788165612720118623,9480332645994161072,9823791156646098507,2269823578316049247,7350772626497674882,5827740441397749760,3316901677596220933,13889115547958445747,72821411207396864,1153220919712874593,13331514719506335409,13975197668017090566,10377338283681671936,5827710942174319897,16255438741664860504,5443023325926264832,1226694396992598496,1019540306860245248,7040890255777866214,2172592537570011407,2470570810275975398,13976552409501155594,1551581537412298315,1153169474198180181,7364374092275815168,5107119438747017696,6917598326435103296,530869529505554544,8070945037656186992,45216181426339911,6341086971331429402,2388073917851911313,16286127446670067376,135670999443317248,3316340452476584162,2472635628924182562,2377919707570249248,1153417389996564510,229123933873440270,1158622953554708227,4630950561948348417,16171019346577199371,873148637361123344,6559123880932718304,3401015977125634305,4467782093402480791,1157426298258915340,1648370733850996737,16072785561446642400,6773698272082921808,7737466737644920844,3269667007788134624,4575905972867572,16145511386830629649,2787846152156905520,1316933855368880458,5740721737803524866,589786782767514181,148090088835858347,5788080964159997291,4279426288894436272,3352231792873806080,1760545171768824145,3317041890427207694,9227876806342494984,2747730196116439776,9683618128306922022,18689628145542891,8097476661217460962,8072524241347559904,5147616305746227936,4907235447821829184,4945330623138037777,2316013495566594720,2309818851881254926,4890718066708498,4906390816730127905,8154941404058026001,1042133881419096132,1006066773838423110,2162330637514729413,7450713289505665031,4908468536423507014,16583419612040139766,1589249572551992865,2382990613304184833,4822557018980310,2309801393076391953,1218054880790737632,6995800881246899782,11994130774423093702,1162493861931655207,6124914189217645572,16312286786942538017,5841169903205099105,144130719249211669,79252802695004450,1243187196969738768,13507679821306801083,13136006101731785515,13194996446782303088,8122087668655112416,12949959114611425797,8073741058908294000,17471476527400219575,8576191182264089585,13524612818461278566,12747251237325653787,8161089920232276987,13343896453181279044,4692751980136022019,3100533402138579211,845847645406819249,8277816553362337799,2842399553006601995,12949191160474570251,4304612200720758643,16569398294048128671,80515101999816747,16203717598432406286,1451320349515789010,2599333653525529842,82541622263001786,16153015143772465932,16149925439374275248,2328408427554930866,1084805939485213344,16145689094306991628,1157472437911335601,12686463197949987931,218706473535606802,5702953452722903167,499971181967845816,13475977215162364224,2324649809391256107,16000711150693834975,17415345388243575007,16000709560704790420,17356657820291799026,13452386158776394996,13231294590774616074,4375237825939550730,17153635707098099935,17329214195391052159,13836403051940245536,33570833184247476,17397604305330996215,1005269991781203762,17649852246471192815,8429609341139911,2215402681281544880,3102437742390339057,13836117637467533611,5111651735586949875,12929794556807819952,47859752033725172,3585361389354173659,17340192821126800458,1006400522528989274,662274336347884271,2171210016695459874,12610788618949265816,3081862911950982694,6980378483101515087,12705202184014414722,5047962552605712194,6637095006302255865,14678656229789606511,14226827189654894587,8072913443310545667,23958361333566287,12619092407756287787,10660269564250426038,16141165011736071759,12682400472647992769,16945949957976416282,16148694909953564788,1026836927200019137,12708329125516806000,4785328997072971,16186764301551599231,66405010062052274,229689263360245777,17594206955677640432,11461100811627732199,1103247828149223432,177593337163553822,7420032639852142382,30450]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w17,w1,w3,w0,w6,w31,w4],[w1,w3,w0,w6,w31,w4],[w17,w34,w1,w3,w0,w6,w4,w2],[w17,w1,w3,w0,w15,w4,w2],[w17,w8,w1,w3,w0,w6,w2],[w17,w14,w1,w3,w0,w6,w4,w2],[w21,w17,w1,w3,w0,w6,w4,w2],[w17,w1,w3,w0,w6,w4,w2,w40],[w17,w35,w1,w3,w0,w6,w4,w2],[w7,w1,w120,w0,w6,w4,w2],[w7,w1,w3,w107,w6,w4,w2],[w7,w1,w3,w0,w6,w525,w4,w2],[w44,w7,w1,w3,w0,w6,w4,w68],[w44,w1,w3,w0,w6,w4,w68],[w44,w7,w8,w1,w3,w0,w6,w2],[w44,w7,w1,w0,w6,w5,w4,w2],[w44,w7,w1,w0,w5,w4,w2],[w44,w8,w1,w3,w0,w6,w2],[w44,w1,w0,w5,w4,w2],[w7,w8,w1,w3,w0,w6,w2,w68],[w7,w14,w1,w3,w0,w6,w4,w68],[w7,w1,w0,w6,w5,w4,w2,w68],[w7,w1,w0,w5,w4,w2,w68],[w289,w7,w1,w3,w0,w6,w4,w2],[w7,w1,w59,w0,w6,w4,w2],[w7,w1,w3,w0,w6,w517,w4,w2],[w84,w7,w1,w3,w27,w0,w6,w4],[w84,w1,w3,w27,w0,w6,w4],[w84,w7,w8,w1,w3,w0,w6,w2],[w84,w7,w1,w0,w6,w5,w4,w2],[w84,w7,w1,w0,w5,w4,w2],[w7,w8,w1,w3,w27,w0,w6,w2],[w21,w7,w1,w3,w27,w0,w6,w4],[w7,w1,w27,w0,w6,w5,w4,w2],[w7,w1,w27,w0,w5,w4,w2],[w7,w1,w3,w0,w6,w368,w4,w2],[w181,w7,w1,w3,w0,w6,w2],[w8,w1,w3,w27,w0,w6,w2],[w21,w1,w3,w27,w0,w6,w4],[w1,w27,w0,w5,w4,w2],[w7,w8,w1,w3,w0,w71,w6,w2],[w7,w1,w0,w71,w5,w4,w2],[w173,w7,w1,w3,w0,w6,w4,w2],[w7,w1,w3,w0,w197,w6,w2],[w7,w1,w3,w0,w6,w199,w4,w2],[w34,w7,w8,w1,w3,w0,w6,w2],[w34,w7,w1,w0,w6,w5,w4,w2],[w34,w7,w1,w0,w5,w4,w2],[w18,w7,w1,w3,w0,w15,w4,w2],[w7,w8,w1,w3,w0,w6,w15,w2],[w7,w1,w0,w15,w5,w4,w2],[w7,w1,w3,w0,w6,w41,w15,w2],[w7,w1,w3,w0,w6,w41,w2],[w18,w7,w1,w20,w0,w6,w4,w2],[w18,w7,w8,w1,w3,w0,w6,w2],[w18,w7,w1,w0,w5,w4,w2],[w7,w8,w1,w42,w0,w6,w2],[w7,w8,w1,w3,w0,w6,w2,w69],[w7,w124,w8,w1,w3,w0,w6,w2],[w7,w8,w14,w1,w3,w0,w6,w2],[w7,w8,w14,w3,w0,w6,w2],[w7,w8,w1,w3,w0,w6,w2,w56],[w21,w7,w8,w1,w3,w0,w6,w2],[w7,w28,w8,w1,w3,w0,w6,w2],[w7,w28,w8,w3,w0,w6,w2],[w7,w8,w1,w0,w6,w5,w2],[w7,w8,w1,w0,w5,w2],[w7,w8,w1,w3,w0,w6,w2,w40],[w35,w7,w8,w1,w3,w0,w6,w2],[w7,w8,w1,w3,w0,w6,w2,w85],[w80,w7,w8,w1,w3,w0,w6,w2],[w7,w1,w3,w39,w6,w4,w2],[w7,w1,w3,w0,w6,w147,w4,w2],[w7,w14,w1,w3,w0,w6,w4,w56],[w7,w14,w1,w0,w6,w5,w4,w2],[w7,w14,w1,w0,w5,w4,w2],[w7,w14,w1,w3,w0,w6,w4,w85],[w7,w1,w0,w5,w4,w2,w56],[w75,w7,w1,w3,w6,w4,w2],[w149,w7,w1,w3,w0,w6,w4,w2],[w7,w1,w3,w0,w6,w206,w2],[w7,w1,w3,w0,w6,w198,w4,w2],[w21,w7,w28,w1,w3,w0,w6,w4],[w21,w7,w1,w0,w6,w5,w4,w2],[w21,w7,w1,w0,w5,w4,w2],[w21,w80,w7,w1,w3,w0,w6,w4],[w7,w1,w3,w0,w6,w146,w4,w2],[w7,w118,w1,w3,w0,w6,w2],[w7,w28,w1,w0,w5,w4,w2],[w7,w10,w0,w6,w5,w4,w2],[w7,w12,w1,w0,w6,w4,w2],[w7,w12,w0,w6,w5,w4,w2],[w7,w1,w0,w5,w98,w4,w2],[w58,w7,w1,w0,w6,w5,w4,w2],[w7,w1,w0,w6,w5,w4,w2,w40],[w35,w7,w1,w0,w6,w5,w4,w2],[w7,w1,w0,w5,w4,w2,w85],[w80,w7,w1,w0,w5,w4,w2],[w7,w1,w0,w6,w9,w5,w2],[w7,w1,w0,w6,w24,w5,w4,w2],[w30,w7,w1,w0,w6,w5,w4,w2],[w7,w1,w0,w5,w13,w4,w2],[w7,w1,w81,w0,w5,w4,w2],[w7,w10,w1,w0,w5,w4,w2],[w7,w10,w0,w5,w4,w2],[w7,w12,w1,w0,w5,w4,w2],[w7,w12,w0,w5,w4,w2],[w7,w1,w0,w5,w205,w4,w2],[w58,w7,w1,w0,w5,w4,w2],[w7,w1,w0,w5,w4,w2,w40],[w35,w7,w1,w0,w5,w4,w2],[w7,w1,w0,w9,w5,w2],[w7,w1,w0,w24,w5,w4,w2],[w7,w1,w0,w5,w4,w2,w132],[w30,w7,w1,w0,w5,w4,w2],[w86,w7,w1,w0,w5,w4,w2],[w7,w1,w3,w0,w6,w203,w2],[w94,w7,w1,w3,w0,w6,w4,w2],[w94,w1,w3,w0,w6,w4,w2],[w7,w1,w3,w128,w0,w6,w4,w2],[w1,w3,w128,w0,w6,w4,w2],[w7,w38,w1,w3,w0,w6,w4,w2],[w7,w38,w3,w0,w6,w4,w2],[w7,w74,w1,w3,w0,w6,w4,w2],[w7,w74,w3,w0,w6,w4,w2],[w174,w7,w1,w3,w0,w6,w4,w2],[w7,w1,w3,w0,w6,w99,w2],[w7,w213,w1,w3,w0,w6,w4,w2],[w213,w1,w3,w0,w6,w4,w2],[w180,w7,w1,w3,w0,w6,w4,w2],[w180,w1,w3,w0,w6,w4,w2],[w7,w1,w93,w3,w0,w6,w4,w2],[w7,w78,w1,w3,w0,w6,w4,w2],[w7,w1,w141,w0,w6,w4,w2],[w7,w1,w3,w0,w6,w200,w4,w2],[w302,w7,w1,w3,w0,w6,w4,w2],[w7,w1,w3,w342,w0,w6,w4,w2],[w7,w188,w1,w3,w0,w6,w4,w2],[w7,w185,w1,w3,w0,w6,w4,w2],[w7,w303,w1,w3,w0,w6,w4,w2],[w300,w7,w1,w3,w0,w6,w4,w2],[w7,w1,w220,w3,w0,w6,w4,w2],[w7,w246,w1,w3,w0,w6,w4,w2],[w7,w1,w3,w0,w161,w6,w2],[w101,w1,w3,w0,w6,w15,w4,w2],[w19,w1,w3,w0,w71,w6,w4,w2],[w173,w1,w3,w0,w15,w4,w2],[w1,w3,w20,w0,w71,w6,w4,w2],[w18,w101,w1,w3,w0,w6,w4,w2],[w101,w8,w1,w3,w0,w6,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1092) (nx := stop_x_6) (decHints stop_P 3336 [16068974314288705760,10377550218301471072,16081793595178414089,10512015087955224880,504682574225084895,2346535806219444848,3100518590466561054,1224999018815355648,76567035089433824,2162026951483681550,13524357239669325875,3098656798580419339,13235837658991961154,12344914420126657291,10467002770805179056,13524333868089606721,3099111585718234914,2309828391527907554,13205805767791784946,2925512083031068145,17476692391210664667,123693056969920797,18282555806756978715,1019010757828473381,2489275711399535395,17994963239954543795,194219983706651189,2457588343864498987,13196357376965519914,2193783542858326048,12317881660979044123,646325904045961954,7977723808797775128,15275286477555109401,5918026921549636232,17960150776590267362,2731184830012454930,4300759668882995230,13307895202539972857,12119431939651217661,11721454222550540331,8019744305373049314,17801445912285939114,5407151549836118966,12372815482776605882,5754433819793039408,2452870753296798200,2306159806807061855,3036104496619294478,17915796194091720490,17347642974093060107,16299418766927340152,13067804550465286323,17467486206663207588,3593674010630676251,16107217848102368443,2004979194411494449,3107521242713096095,2193994266280143797,2443233468179668763,18388724103573311262,15212581800273445917,6134487761278890610,4746555559860107298,293209524290843267,3390966795343044635,17362188122207623025,13950218859274023138,383964825959603345,18210311163741075717,1153227587882349597,13218805851736321177,1020456870357864881,6116453727089057563,5756477705098829426,2443330469922872830,6128875167646080798,3168297899098272994,4262707778371330536,4268023810817552443,1040525992019390583,8079551193328890592,4683874458660834818,8378683228557652244,12688624146143604743,6426378378051633424,17590479787061505814,504415736921784337,1041025459125963760,13794526651767001355,17829755036908199413,2283601136387636075,15856541635228909488,50630427858918161,19454701567271024,1013222023991664725,1224998228698575045,13835283125471632219,13486878258771314000,17366177036228493499,1346898514228000183,12704745671386755296,6562073415529925154,1536102500352596827,17560574972302922064,17749213141230376221,17677155775628247163,3865528787778110950,10615927381069170069,3396263584167058239,9376304566659288962,16092913096659828575,17503337282419000913,17927737753401816349,4089051892807690486,13791180889861884245,2164428543952729273,17332239473254381619,3098495420027207907,193756749471330321,6774928825050464944,3098523823621755359,15050880368324706992,17536753611652117435,2160656757108355027,18137046539199112564,13517024284230221925,15487944767605291151,18114004427657568000,13708686506688896920,17562559960332496899,32051929527871005,8205389295565062934,17614105685813754802,13791836113251292957,13718491720348802555,2159882703036264460,629297912207311015,8860972022743115298,2751176201057441819,18190565736124905330,7670309137621527,17452330846008803106,8205280009654093597,3666674595453541887,17807973871411955739,2678726023087333911,11022383170199188008,13773993518219795960,9223971231797354637,12685248306605993512,339423947280904192,3347428010689038991,8378720340019249920,2157358863244816391,1155912382696943688,10685099199248208196,4182312438061178890,731823648515760160,12913651776354257445,826141418188349441,2307168309287448586,2158019297168360242,2646357276264357764,157631208562074112,1297636583921418544,16285672790416167270,9799870871059009280,6134467851965300962,16426912656830036002,39441689703621120,17296390332633516319,2236352825304809617,94309277100609033,1508876336932857166,17294191584333585408,5692918302713249812,13474789580234755585,16648408822816552369,6125116442210738176,1224997838131458080,8140289305409948919,194220326755773195,6582874032714060255,130323030207487778,12836350134589055003,17447949768898269186,2316863552237029661,2172302784423350816,2368930650529684241,3128614913280487504,267929868741716737,5776713905733653168,189187136701014320,1959947689910672882,12754951572831640320,15632009913965082294,13898231598321353184,47602237905583344,5480895923894624341,6562501305780318540,13835863042533994843,15644938384001793485,12733770384181025835,3124639054028951778,13979737296627274207,17973601109139197448,18136523946223244317,17308163087489368165,13903721323125858395,2157431737161227771,362751840592195608,14064677805534409356,15644938383997636360,2157715947965587132,15921333053004394483,4187767921924083644,13879812795358911984,14325724953028260331,562681448181145083,993519373093963983,2157557429587280207,12731688936442814628,11540983922185018880,14271342765393576015,12817512755374661104,8498445925976776184,2157227105765616624,4595375801500670731,15852693762533742067,18028436287903440523,266239229270426653,10156725790066893023,16070446419009910960,16108001410915628721,13452778756348180913,1007594516306063848,13308377820653342662,10020423267505004296,13969884645279467294,13969952770853417232,8133624084175986177,4331886366189056176,8413251261505230080,8121960848625239851,12758892251186346837,18064464814134490035,13970015441196402205,2855994720494166966,13970016222616231415,2157680568140160889,17851175984510451643,828031071914347549,18046977871683921703,15122933306241383453,17446133458724673360,176270534244445469,9300463754851196402,12463377101705370408,2813466352269812191,16512689000161342066,2157984802772480944,15122961233584709485,16095003312831773625,16120337512851906449,13764041420457245489,2160269727092423430,17294894630015271101,12753051597474488105,7790646829245512627,16527399140234223419,18289645559421467568,17374360683943095581,17476248250778062365,17856528301540106986,17470061704718052125,2677990801633914397,9224183514773975592,2157226077357732392,6781846957621899326,8070644095386513888,5408295528095948272,18059615946658422256,11723638023095557661,11682539128215428864,16114592169880210261,18424753347027215425,18239013041231038237,2160850269361930827,2157261830691431134,176329771170407150,135687560166004002,2315428560678037632,14033515510683992183,17428855172782901010,8505934602769592433,2816552381018241789,1882879650721561870,14948768165786953486,7620617726389107952,8261654672812548134,8845597331160098562,1234361304380154391,13484453789197025906,13969967337944635237,504355086410196011,18435245803907096927,16138682185191993117,845358312375352513,4900047267791576560,8621000053057799168,8075007116485336560,13524557324752459367,2193504424738013467,18136250011870787430,2317004648636419357,1153225250568262111,16101038129001076049,2746676262808487537,1459489682472432347,1228969986908819457,2316463681684278207,2309823043186598942,8120588323370714126,8120238676606743007,721139006298587426,2314887256034349535,12042056661234971103,2635132457268141856,6607345673519740683,4953374895243808,10511122854318190113,4661472390544364069,16080948041498704875,6778001131239617777,1156885183341792784,1179694589993292129,17428668944675049760,1154347920074150005,12948896984747479398,13145641931083330494,16950226538453917443,59]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w8,w1,w3,w0,w71,w5,w2],[w281,w1,w3,w0,w6,w4,w2],[w101,w1,w0,w6,w5,w4,w2],[w101,w1,w0,w5,w4,w2],[w173,w1,w3,w0,w5,w4,w2],[w1,w3,w0,w352,w6,w4,w2],[w1,w3,w0,w352,w5,w4,w2],[w281,w1,w3,w0,w5,w4,w2],[w1,w3,w0,w197,w5,w2],[w1,w3,w0,w71,w9,w5,w2],[w1,w3,w119,w0,w6,w15,w4,w2],[w18,w1,w3,w119,w0,w6,w4,w2],[w8,w1,w3,w119,w0,w6,w2],[w1,w3,w0,w6,w260,w4,w2],[w18,w1,w3,w0,w199,w4,w2],[w1,w3,w0,w199,w5,w4,w2],[w34,w1,w3,w0,w15,w5,w4,w2],[w34,w19,w1,w3,w0,w6,w4,w2],[w34,w1,w3,w20,w0,w6,w4,w2],[w18,w34,w1,w3,w0,w5,w4,w2],[w34,w8,w1,w3,w0,w5,w2],[w1,w3,w0,w91,w6,w5,w4,w2],[w1,w3,w0,w91,w6,w4,w2],[w34,w10,w1,w3,w0,w6,w4,w2],[w1,w3,w0,w5,w260,w4,w2],[w1,w3,w0,w91,w5,w4,w2],[w34,w10,w1,w3,w0,w5,w4,w2],[w34,w1,w3,w0,w5,w13,w4,w2],[w17,w34,w1,w3,w0,w5,w4,w2],[w34,w12,w1,w3,w0,w5,w4,w2],[w34,w1,w3,w0,w9,w5,w2],[w18,w1,w3,w20,w0,w15,w4,w2],[w1,w3,w20,w0,w15,w4,w2],[w18,w1,w3,w0,w15,w4,w2,w131],[w18,w1,w3,w0,w97,w15,w4,w2],[w18,w8,w1,w3,w0,w15,w2],[w18,w14,w1,w3,w0,w15,w4,w2],[w21,w18,w1,w3,w0,w15,w4,w2],[w18,w19,w1,w3,w0,w15,w4,w2],[w18,w19,w1,w3,w0,w4,w2],[w18,w1,w3,w0,w15,w4,w2,w109],[w18,w11,w1,w3,w0,w15,w4,w2],[w18,w1,w3,w0,w41,w15,w2],[w18,w1,w3,w0,w76,w15,w4,w2],[w100,w18,w1,w3,w0,w15,w4,w2],[w8,w14,w1,w3,w0,w6,w15,w2],[w8,w14,w3,w0,w6,w15,w2],[w28,w8,w3,w0,w6,w15,w2],[w8,w1,w3,w0,w15,w5,w2],[w19,w8,w1,w3,w0,w6,w15,w2],[w19,w8,w1,w3,w0,w6,w2],[w11,w8,w1,w3,w0,w6,w15,w2],[w8,w1,w3,w0,w6,w76,w15,w2],[w8,w1,w3,w0,w6,w76,w2],[w135,w8,w1,w3,w0,w6,w2],[w1,w3,w120,w0,w6,w15,w4,w2],[w1,w3,w39,w6,w15,w4,w2],[w14,w1,w3,w0,w15,w5,w4,w2],[w19,w14,w1,w3,w0,w6,w4,w2],[w14,w1,w3,w0,w6,w15,w4,w109],[w14,w1,w3,w0,w6,w41,w15,w2],[w14,w1,w3,w0,w6,w41,w2],[w19,w1,w3,w0,w6,w4,w2,w56],[w87,w1,w3,w0,w6,w15,w4,w2],[w75,w1,w3,w6,w15,w4,w2],[w149,w1,w3,w0,w15,w4,w2],[w1,w3,w0,w6,w76,w4,w56],[w1,w3,w59,w0,w6,w15,w4,w2],[w21,w1,w3,w0,w15,w5,w4,w2],[w21,w19,w1,w3,w0,w6,w4,w2],[w21,w11,w1,w3,w0,w6,w15,w4],[w21,w135,w1,w3,w0,w6,w4],[w1,w3,w82,w0,w6,w15,w4,w2],[w1,w3,w0,w146,w15,w4,w2],[w19,w28,w1,w3,w0,w6,w4,w2],[w28,w1,w3,w0,w6,w41,w2],[w10,w1,w3,w0,w15,w4,w2],[w10,w3,w0,w15,w5,w4,w2],[w10,w3,w0,w15,w4,w2],[w12,w3,w0,w15,w5,w4,w2],[w19,w1,w0,w15,w5,w4,w2],[w19,w1,w0,w5,w4,w2],[w11,w1,w0,w15,w5,w4,w2],[w176,w1,w3,w0,w15,w5,w4,w2],[w58,w1,w3,w0,w15,w5,w4,w2],[w1,w3,w0,w15,w5,w4,w2,w40],[w35,w1,w3,w0,w15,w5,w4,w2],[w1,w3,w0,w41,w15,w5,w2],[w1,w3,w0,w41,w5,w2],[w1,w3,w0,w76,w15,w5,w4,w2],[w100,w1,w3,w0,w15,w5,w4,w2],[w1,w3,w0,w15,w9,w5,w2],[w1,w3,w0,w15,w9,w2],[w1,w3,w0,w15,w24,w5,w4,w2],[w30,w1,w3,w0,w15,w5,w4,w2],[w1,w3,w0,w6,w41,w13,w2],[w1,w3,w0,w6,w76,w13,w4,w2],[w100,w1,w3,w0,w6,w13,w4,w2],[w17,w19,w1,w3,w0,w15,w4,w2],[w19,w1,w3,w0,w6,w376,w4,w2],[w176,w19,w1,w3,w0,w6,w4,w2],[w19,w1,w3,w0,w6,w41,w15,w2],[w19,w1,w3,w0,w6,w41,w2],[w19,w1,w3,w0,w6,w76,w4,w2],[w19,w1,w3,w0,w6,w4,w2,w270],[w100,w19,w1,w3,w0,w6,w4,w2],[w135,w19,w1,w3,w0,w6,w4,w2],[w19,w1,w3,w0,w350,w6,w4,w2],[w290,w19,w1,w3,w0,w6,w4,w2],[w17,w19,w1,w3,w0,w4,w2],[w136,w19,w1,w3,w0,w6,w4,w2],[w19,w1,w3,w0,w6,w4,w2,w268],[w230,w19,w1,w3,w0,w6,w4,w2],[w19,w1,w3,w127,w0,w6,w4,w2],[w19,w1,w3,w0,w6,w4,w2,w40],[w35,w19,w1,w3,w0,w6,w4,w2],[w218,w1,w3,w0,w6,w15,w4,w2],[w1,w3,w0,w6,w76,w15,w4,w109],[w1,w3,w0,w6,w533,w15,w4,w2],[w46,w1,w3,w0,w6,w15,w4,w2],[w1,w221,w3,w0,w6,w15,w4,w2],[w11,w1,w3,w0,w6,w41,w15,w2],[w11,w1,w3,w0,w6,w41,w2],[w100,w11,w1,w3,w0,w6,w15,w4],[w431,w1,w3,w0,w6,w15,w4,w2],[w1,w3,w339,w0,w6,w15,w4,w2],[w38,w3,w0,w6,w15,w4,w2],[w74,w3,w0,w6,w15,w4,w2],[w67,w1,w3,w0,w6,w15,w4,w2],[w174,w1,w3,w0,w15,w4,w2],[w1,w3,w0,w6,w360,w4,w2],[w399,w1,w3,w0,w6,w4,w2],[w1,w3,w141,w0,w6,w15,w4,w2],[w1,w3,w0,w6,w536,w4,w2],[w1,w3,w254,w0,w6,w4,w2],[w1,w3,w0,w6,w41,w76,w15,w2],[w1,w3,w0,w6,w41,w76,w2],[w135,w1,w3,w0,w6,w41,w2],[w1,w3,w0,w6,w15,w266,w4,w2],[w1,w3,w6,w15,w204,w4,w2],[w1,w3,w0,w6,w76,w4,w270],[w309,w1,w3,w0,w6,w15,w4,w2],[w295,w1,w3,w6,w15,w4,w2],[w1,w3,w126,w0,w6,w15,w4,w2],[w100,w135,w1,w3,w0,w6,w4],[w1,w3,w253,w0,w6,w15,w4,w2],[w1,w3,w20,w0,w144,w6,w4,w2],[w275,w1,w3,w20,w0,w6,w4,w2],[w172,w1,w3,w20,w0,w6,w4,w2],[w1,w3,w20,w0,w6,w4,w2,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1092) (nx := stop_x_6) (decHints stop_P 2917 [1157721977658728705,1653347745152697614,9358511636905509809,1154117872043229232,19142570459595008,504657950497103906,2688952447430300018,16648404847431220738,4746917634577248256,8581327696165273687,8575055042458383733,266750794235359968,16648416321716291335,505445153823912887,2307187721028888327,2319949821275808225,1015405452194611456,2162010412807188752,16285421152047731218,162166235542388992,1302105570152615431,8142805532921497360,2522602174640349296,8575219209428037856,3468070803056099584,9106523669278105610,16649245866133487630,8205582014821627648,18366091818328526896,76807692338958109,16069881430994190817,63333713292695537,2162184247060914605,1297510710892364552,1419672951454776299,12818934495628735765,3715751242183655651,536059326406663689,76568910648053783,860714268516029776,1154258523118403088,16234358590817763358,2166809773012293489,17428667160479212290,1446695004439437180,17428668091313807122,11487485409851673373,17428655779773407555,57438846932303391,17501334602067739359,1418933076204654637,3316000355234102030,2159202302919184929,13831081448158855412,1290019688780598775,16316838799256589428,8625732784194130288,16085475855781921095,506388880578972913,8142912808597643084,1154891967653982432,21382352984166401,16086908390715883777,16090359955898482690,31526358929535088,5777540198402691815,76129909256413051,13779626182792371969,16100419211552108021,1226018687659609585,3310283926271375863,16104222709901241664,6031363413017227857,12691194260817128976,13273099873685614071,16113929979322002419,15254502533795543042,16116979752284258586,13164323456968362754,17779101923434049014,1924921384723734464,16077307814820896542,8133319511939025922,7066479799276867843,13619693483500003121,1346878322261548802,13605305183627062059,3310673565437378802,16217183940272859921,4711329402199216387,12890179579770246859,229996652718240572,14642349040444066288,13848572362624463718,217070056617607184,16213296072526524464,1153133435504646912,361588694075699201,17348172609426079749,3495321420049776941,1359838609464691728,5818898294727465745,10461281465979527424,3151318158364850448,17371192088699342011,1359806458914357549,13019917110593202951,6923100500039433404,85883064530698289,10514662790106993536,1012416279509798497,3593928637881390344,11246296625384074738,2431120123883532518,13142739625713000230,7608390385878637409,17518178874982868034,2427478540940210477,2464350954269478351,13538152505461104420,2346625004360438495,13920059869807325974,1016888738136001739,17308187894698152192,1162547730632618972,4768734431653378818,2896378206170983355,2512727613400023108,3459260394420318211,1153206346854973447,162939111382245406,16069406903058686478,8227498597767185698,1989291609991262722,3648529220543980255,13196355165771411976,11686262697406440489,4764823958419612563,148653981202260002,6773697112441020322,16222267153002131483,2512765230937935360,17429019815861990076,1224997816393314861,3473084759704345648,1130686150399234304,12817472266988220508,3310422781579046399,14546727953660506353,6700224915660005125,1090679251960472287,895001187867662,2534946130445270011,3687867831597862832,5993727822092492544,3665655437263355824,6655200675751681031,3310150189097688827,1122291258394344323,18089608265844600308,12741578282851234043,1130404674719842799,999292100773207870,16209350016020450573,1299765543174009044,52703997642257841,162937913087181535,4818573712053940912,16121525127080513028,12682466109491639618,4818617760536537874,4818733051469291303,2512728075376048938,8155441398949023245,1067071786480480944,18136526468306370747,3310916770989851693,16073139120698994916,2401226858905141330,1270669163058278939,3314124717820877659,11686262400940695539,3863853982358222603,16082954273415716815,17418997925809894738,1454090397494113581,17713228080050280208,4257890338753475117,3310717828102041073,9304851701969923524,13055355890177335090,3665865422827313936,11709683463283203882,50434529664438273,4818570950956026897,2167641962548609298,219923075045572832,6777993434088082444,913685576454103061,2167900616033841932,12807167373745214175,3599833993270452001,16070582837871717874,4818760560313741666,1153766252638186996,3310673505354309646,2180550363915289860,4328133060619865118,1166575102762962945,1156300029768904176,216774073565503374,4472286361046532577,1244732919735137036,1382026609392902879,6209885204194274802,10255504640312209441,3310710991366577952,3310236844422258550,195544707865522805,915638927638618369,7936414845163011,604291160326665665,5700976633670361823,5312667420657462203,16072801369010134801,7354395444693348882,6562036452308357809,3310902244663931227,12692320158856456993,2532204053752691634,7124584342280684255,3313913613869267900,16586179229246012226,2512907724213928859,4818694696201859772,3310475287383110325,1347339636870722726,1087388368641225439,3114008186682592508,16093382313864519467,10461285654849255026,3150394244505400363,8277395400481665759,3058752474932179529,4818771534308860639,16115055924625744457,16078995586437790834,18407020811018063218,1742315521251936301,4048157894459403195,4414335930919584479,17415903768042752030,2979181668006338861,57222331091800799,57206169868337887,1224998228751385311,14929648042809012531,6137825758795313983,5454105581397742019,16938602961741229243,7425858430630422060,7221230829311644383,1153278185323062086,36836951722102785,969082066364805124,16159622614693572976,9430289142455132209,16578898557682060817,3310816678708750832,1159169346927408855,2306424794031395168,5769112368504603359,3665965341451816965,12770007260852661746,17438531003901143872,13145079341929039917,1158920444611506177,17465555707412692993,1244138897602983981,7832236115700814080,3310147037041787793,2068219908071404501,72354882197044406,12118609216448573710,216668722004627648,7634234873432974126,7069513617835957097,7832235729328942578,4910781111017891396,1975816755876857442,901528073768732160,16076778509007237136,17295855430274403202,2031126936687793709,18020641468925899520,16069718897000703533,16159153154817141890,9430303561729835061,18339466561765372570,2157418913472837677,6703940072355228607,2967293827807810271,2468452099698122667]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w229,w1,w3,w20,w0,w6,w4,w2],[w1,w3,w20,w0,w6,w97,w4,w2],[w18,w8,w1,w3,w20,w0,w6,w2],[w18,w1,w20,w0,w5,w4,w2],[w18,w1,w3,w20,w0,w13,w4,w2],[w8,w1,w3,w20,w0,w6,w2],[w14,w1,w3,w20,w0,w6,w4,w2],[w1,w3,w20,w0,w6,w4,w2,w56],[w21,w1,w3,w20,w0,w6,w4,w2],[w28,w1,w3,w20,w0,w6,w4,w2],[w1,w20,w0,w5,w4,w2],[w1,w3,w20,w0,w355,w6,w4,w2],[w293,w1,w3,w20,w0,w6,w4,w2],[w1,w3,w20,w0,w13,w4,w2],[w1,w3,w140,w20,w0,w6,w4,w2],[w1,w3,w20,w0,w6,w4,w2,w269],[w231,w1,w3,w20,w0,w6,w4,w2],[w105,w1,w3,w20,w0,w6,w4,w2],[w1,w3,w20,w0,w6,w4,w2,w40],[w35,w1,w3,w20,w0,w6,w4,w2],[w18,w1,w3,w66,w6,w4,w2],[w18,w1,w3,w0,w6,w4,w43],[w18,w1,w3,w0,w6,w31,w4],[w17,w1,w3,w0,w144,w6,w4,w2],[w17,w1,w3,w0,w6,w4,w2,w131],[w17,w1,w3,w0,w6,w97,w4,w2],[w18,w305,w1,w3,w0,w6,w4,w2],[w18,w1,w3,w0,w144,w5,w4,w2],[w18,w1,w3,w472,w0,w6,w4,w2],[w18,w1,w3,w476,w0,w6,w4,w2],[w18,w1,w3,w348,w6,w4,w2],[w18,w1,w3,w0,w147,w4,w2],[w172,w1,w3,w0,w6,w4,w131],[w172,w8,w1,w3,w0,w6,w2],[w18,w14,w1,w3,w0,w6,w4,w131],[w18,w1,w3,w0,w5,w4,w2,w131],[w18,w114,w1,w3,w0,w6,w4,w2],[w18,w1,w3,w470,w0,w6,w4,w2],[w18,w1,w3,w0,w198,w4,w2],[w229,w1,w3,w0,w6,w97,w4],[w18,w8,w1,w3,w0,w6,w97,w2],[w21,w18,w1,w3,w0,w6,w97,w4],[w18,w1,w3,w0,w97,w5,w4,w2],[w18,w1,w3,w0,w6,w366,w4,w2],[w8,w1,w3,w0,w6,w97,w2],[w21,w1,w3,w0,w6,w97,w4],[w18,w8,w14,w1,w3,w0,w6,w2],[w18,w8,w14,w3,w0,w6,w2],[w18,w28,w8,w3,w0,w6,w2],[w18,w8,w1,w3,w0,w5,w2],[w18,w11,w8,w1,w3,w0,w6,w2],[w18,w1,w3,w120,w0,w6,w4,w2],[w18,w1,w3,w39,w6,w4,w2],[w18,w14,w1,w3,w0,w5,w4,w2],[w18,w14,w1,w3,w0,w6,w4,w109],[w18,w87,w1,w3,w0,w6,w4,w2],[w18,w75,w1,w3,w6,w4,w2],[w18,w1,w3,w59,w0,w6,w4,w2],[w21,w18,w1,w3,w0,w5,w4,w2],[w21,w18,w11,w1,w3,w0,w6,w4],[w18,w1,w3,w82,w0,w6,w4,w2],[w18,w10,w3,w0,w5,w4,w2],[w18,w12,w1,w3,w0,w4,w2],[w18,w12,w3,w0,w5,w4,w2],[w18,w11,w1,w0,w5,w4,w2],[w18,w58,w1,w3,w0,w5,w4,w2],[w18,w1,w3,w0,w5,w4,w2,w40],[w18,w35,w1,w3,w0,w5,w4,w2],[w18,w1,w3,w0,w9,w5,w2],[w18,w1,w3,w0,w24,w5,w4,w2],[w30,w18,w1,w3,w0,w5,w4,w2],[w18,w1,w3,w0,w6,w527,w4,w2],[w18,w218,w1,w3,w0,w6,w4,w2],[w18,w310,w1,w3,w0,w6,w4,w2],[w18,w46,w1,w3,w0,w6,w4,w2],[w287,w1,w3,w0,w6,w4,w2],[w18,w1,w3,w0,w6,w257,w4,w2],[w1,w3,w0,w6,w257,w4,w2],[w18,w38,w1,w3,w0,w6,w4,w2],[w18,w38,w3,w0,w6,w4,w2],[w18,w74,w3,w0,w6,w4,w2],[w18,w67,w1,w3,w0,w6,w4,w2],[w18,w236,w1,w3,w0,w6,w4,w2],[w236,w1,w3,w0,w6,w4,w2],[w286,w1,w3,w0,w6,w4,w2],[w18,w78,w1,w3,w0,w6,w4,w2],[w18,w1,w3,w141,w0,w6,w4,w2],[w18,w1,w3,w0,w200,w4,w2],[w1,w3,w42,w0,w6,w2,w69],[w8,w14,w1,w3,w42,w0,w6,w2],[w28,w8,w1,w3,w42,w0,w6,w2],[w8,w1,w42,w0,w5,w2],[w8,w1,w3,w142,w42,w0,w6,w2],[w8,w1,w3,w142,w0,w6,w2],[w179,w8,w1,w3,w42,w0,w6,w2],[w179,w8,w1,w3,w0,w6,w2],[w8,w14,w1,w3,w0,w6,w69],[w28,w8,w1,w3,w0,w6,w2],[w8,w1,w3,w0,w5,w2,w69],[w115,w8,w1,w3,w0,w6,w2],[w150,w8,w1,w3,w6,w2],[w124,w8,w14,w1,w3,w0,w6],[w124,w8,w1,w3,w0,w5,w2],[w8,w14,w459,w1,w3,w0,w6,w2],[w8,w1,w3,w120,w0,w6,w2],[w8,w14,w1,w3,w39,w6,w2],[w8,w1,w3,w39,w6,w2],[w154,w8,w14,w1,w3,w6,w2],[w8,w1,w3,w0,w6,w147,w2],[w28,w8,w14,w1,w3,w0,w6],[w8,w14,w1,w3,w0,w6,w56],[w8,w14,w1,w3,w0,w6,w5,w2],[w8,w14,w1,w3,w0,w5,w2],[w65,w8,w14,w1,w3,w0,w2],[w8,w14,w1,w3,w0,w6,w109],[w11,w8,w14,w1,w3,w0,w6],[w8,w14,w1,w3,w0,w6,w40],[w35,w8,w14,w1,w3,w0,w6],[w8,w14,w1,w3,w0,w6,w85],[w80,w8,w14,w1,w3,w0,w6],[w446,w1,w3,w0,w6,w2],[w8,w1,w3,w0,w5,w2,w56],[w87,w8,w1,w3,w0,w6,w2],[w75,w8,w1,w3,w6,w2],[w8,w14,w1,w3,w0,w6,w2],[w8,w1,w3,w59,w0,w6,w2],[w21,w28,w8,w1,w3,w0,w6],[w21,w8,w1,w3,w0,w5,w2],[w21,w11,w8,w1,w3,w0,w6],[w28,w8,w1,w3,w0,w6,w165,w2],[w28,w1,w3,w0,w6,w165,w2],[w8,w1,w3,w0,w6,w165,w2],[w1,w3,w0,w6,w165,w2],[w8,w1,w3,w82,w0,w6,w2],[w8,w1,w3,w0,w6,w146,w2],[w28,w8,w1,w3,w0,w5,w2],[w65,w28,w8,w1,w3,w0,w2],[w22,w1,w3,w0,w6,w5,w2],[w22,w1,w3,w0,w6,w2],[w10,w8,w1,w3,w0,w6,w2],[w12,w8,w1,w3,w0,w6,w2],[w11,w8,w1,w0,w6,w5,w2],[w8,w1,w3,w0,w5,w2,w85],[w80,w8,w1,w3,w0,w5,w2],[w8,w1,w3,w0,w6,w24,w5,w2],[w8,w1,w3,w0,w6,w24,w2],[w86,w8,w1,w3,w0,w6,w2],[w37,w1,w3,w0,w5,w2],[w8,w1,w3,w0,w5,w373,w2],[w22,w8,w1,w3,w0,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1092) (nx := stop_x_6) (decHints stop_P 3342 [3311714588286332402,16091364914033240937,770361899363847170,7712048088622269151,16145784192937569776,12325791092929048849,4418402231227450079,102197181276896363,8731906539903728641,689858900140790495,7710348576841687403,15821954326216259857,3312277539226463733,1958382902320448201,5094660325880175394,3428047918264611346,15470747811206848292,102177251042864627,1009266870172905565,13164190133495440095,6705739856864272134,120292388235354847,16099056630157220528,16103233954934367650,16625498578082408610,13520614624699741649,11736106535670656502,9430289589892996877,11736124530181680638,8490492758725146303,17374723997392829455,13902619448090495789,13164474073082868447,16088444324310363638,4425749029459448754,10583294394916089330,13164829999048613683,3312312722933820918,17848573612662846569,12369749876997589805,5454667573550035679,15793546010670345716,3312045350959394290,506479994231595450,8088670551257692932,291054605146834144,217301993675964639,504974083421635406,914389191924647439,16088899851224619854,9731706093946651712,569755866526528410,7714672831638663603,72093238510551073,16162297569371938592,7685594938257552,9852865732514527,5623322485167493378,1225072561428901363,76577368534188256,10583230563391386382,12690068404885725346,126908974521774625,5273134625808608014,4625214482682011392,16150504212441141472,12686643449041908144,1955180546836660748,1814986118317399822,11049673510276305683,16149383659535078931,72623025988771872,1382614289987647793,4062145672627819283,2070727620456336158,4373895475653252043,3521965739000062155,16226522440421606144,2167639453549707267,16069653816973218784,3183468656029598658,649838087483146512,2351525715837829855,2859707895390083856,4822117062342886476,14662343137193380900,17366210792973058783,7795152275556714797,2601721785678487297,5476427255714095619,3521939055404179520,5904842397945184304,17442723968923443744,10583349370469190701,12406839363703350063,1157442834700215007,6637744699838238192,17974112386177545696,5048986148846637,16145958680780660749,15050429632645894642,16077864700818354384,13218261934213807554,12840645811392715552,16072814198088543729,13597707441397431234,17419008302459399665,1700722348213275949,15194866975293189622,4408455269054230001,13415644967538206129,17564039722321501954,54289890212366893,2167040730177144078,17499349811449749308,16076462753751002413,17415704039402903506,82205184187623981,1158006592037335297,3310709690454098655,364792673120362653,1612311082804842785,3590177276254040080,3895555600904170994,1303036731949392142,12758727916285595681,17384248386268034245,7397712439071968045,5534133831711280196,3310148900856134303,229121800362016923,16074098234040180487,15793545627936236498,5841169903203898079,13237420987648065813,12805091498493079996,7630386480025073,5836682988981399026,81348127454413072,3310674600030035745,81646580974817531,16089975057901551918,1248972447568479569,1239955623520366923,4473012541269725919,13021412704105091347,10596457522972974878,8932047361478418251,10238108367815651216,5828200174368056031,17717969410900222270,3678928488294739501,11398039885240474415,17717651513744219955,3310530430082731565,1817538810962173949,2020179111226578325,16401597416799820080,10448366637893980560,4156310028694010163,1153227586312078649,3311134819282555705,4454868806311949246,17162649316035874126,3310201815142741491,3311102511466623998,7012246319849857055,3666070847859196176,17357415220497187120,17910616917721296685,6004196674351922733,16084009305693702995,3490058759532573938,7355280891904724496,5977182931025723409,4552562302610759499,16234190996431049187,1631743383659483591,3310446868272378654,1374497154222055759,3571636407152673552,9843157857614349203,9454554595881859123,1014154898920170207,16105174736033492504,10751078654891232081,5859632829217166105,7032802483877688312,11436003970792816918,9910537775825562638,14666085211225789129,16846671603670030027,17201057592213498753,14203779892646964115,7522373219419730662,8920374063650279094,10874901649452406921,4258484312947149771,1772330115693219473,17500930752015571403,1166495849961229977,14627782853477139216,3310146907283677441,434597445846097839,252448422009964814,14928863161328089347,16069756091464955888,17510275923987926770,653023147430576189,16089671870857625072,1288252944465064642,2323285722577536277,6161831379516720095,10317174691387928808,9799903423922442632,16091429571238267279,278975250718459395,1384890082040777927,8899491667421705493,9475823790183254139,4072114453840368515,4463074049311912707,7364388185358031232,14666140796566345984,6981573863012088011,7006258737954288611,14468251835437356,14988933097443871942,6962633126543724900,9880394664245212008,15917290105477473,17793736082571702323,4463927074799760608,217050196707705008,16176950759097828110,3328167696972911408,229845406874732552,4481087002372179560,3521955852304003120,17314933537349054944,278950158727757885,22523578121666061,14499135549937249,13852492234013733599,237405134941212208,5417320190731636272,3679426461030190064,1166518275048075312,13155394414798517011,232076122593827182,1384909688704041011,2175397273258996499,1289120475037519179,4030737266639901030,436571945192665091,5418818895109686030,221656138192389087,4463317382504463856,12890146806487003921,3461703367507828532,28766523578618699,3310395458030095251,580408909814237615,17500865089035961864,7257554158325991435,3459693834017223571,1374445836182872832,6103842804309372400,1161564448055669067,3316344792815964464,5418040555898769427,13279761024967992960,5425482968010935172,217020931741803702,12790753864359033091,1081954077695281172,1844227431289375872,1369157180359446886,12683598763970790160,4838057422360636,5765473798641961803,10029244253375331093,612545822222942944,5995614366289040144,16365662372863088008,16212977630443540480,3319171745935527937,17298344233716146059,1552334877472350525,17357307468934537022,628455643018395965,4336392363034402699,16252151919542287857,5764907269216221360,5764913191579877397,12735314497933185280,18090403431314406415,6923440969023403696,3459046332409381099,16144569834483453955,1432086628765927601,3823893707666166075,9308363535101911891,3691768842384884447,1156879819008056885,5404407871080620062,368735526108347888,135619527764402462,16227560302118449982,3521871057482998016,78738987759517171,10440209360075558401,3544671010338979312,6413569391621543449,1431916055566155825,1009094470953668623,13394052811297251379,1181627282473360920,1314470549654536222,4308753939207160799,3620320022766681027,6775859223186116656,3495885410392916705,1523306762873098496,1779347605371102175,16252236586470471857,9164246001705345284,2584910321619689355,628104933656]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w22,w1,w3,w0,w5,w2],[w10,w8,w1,w3,w0,w5,w2],[w8,w1,w3,w0,w5,w13,w2],[w17,w8,w1,w3,w0,w5,w2],[w12,w8,w1,w3,w0,w5,w2],[w11,w8,w1,w0,w5,w2],[w8,w1,w3,w0,w5,w205,w2],[w58,w8,w1,w3,w0,w5,w2],[w8,w1,w3,w0,w5,w2,w40],[w35,w8,w1,w3,w0,w5,w2],[w8,w1,w3,w0,w24,w5,w2],[w8,w1,w3,w0,w5,w2,w132],[w30,w8,w1,w3,w0,w5,w2],[w86,w8,w1,w3,w0,w5,w2],[w8,w218,w1,w3,w0,w6,w2],[w316,w8,w1,w3,w0,w6,w2],[w8,w1,w156,w3,w0,w6,w2],[w8,w1,w251,w3,w0,w6,w2],[w46,w8,w1,w3,w0,w6,w2],[w8,w1,w3,w0,w6,w358,w2],[w186,w1,w3,w0,w6,w2],[w8,w38,w1,w3,w0,w6,w2],[w74,w8,w1,w3,w0,w6,w2],[w67,w8,w1,w3,w0,w6,w2],[w8,w1,w93,w3,w0,w6,w2],[w78,w8,w1,w3,w0,w6,w2],[w8,w1,w3,w141,w0,w6,w2],[w8,w188,w1,w3,w0,w6,w2],[w185,w8,w1,w3,w0,w6,w2],[w183,w8,w1,w3,w0,w6,w2],[w1,w219,w3,w0,w6,w2],[w72,w1,w3,w39,w6,w2],[w72,w14,w1,w3,w0,w6,w56],[w72,w75,w1,w3,w6,w2],[w21,w72,w28,w1,w3,w0,w6],[w1,w3,w0,w6,w552,w2],[w72,w38,w1,w3,w0,w6,w2],[w72,w74,w1,w3,w0,w6,w2],[w72,w1,w93,w3,w0,w6,w2],[w72,w78,w1,w3,w0,w6,w2],[w1,w3,w0,w6,w226,w4,w2],[w1,w3,w39,w6,w5,w4,w2],[w1,w3,w39,w5,w4,w2],[w65,w1,w3,w39,w4,w2],[w154,w14,w1,w3,w6,w4,w56],[w1,w3,w0,w147,w5,w4,w2],[w62,w14,w1,w3,w0,w6,w4],[w62,w1,w3,w0,w6,w4],[w14,w1,w3,w0,w5,w4,w56],[w65,w14,w1,w3,w0,w4,w56],[w87,w14,w1,w3,w0,w6,w4],[w75,w14,w1,w3,w6,w4],[w149,w14,w1,w3,w0,w6,w4],[w50,w1,w3,w0,w6,w5,w4,w2],[w50,w1,w3,w0,w6,w4,w2],[w10,w14,w1,w3,w0,w6,w4,w2],[w12,w14,w1,w3,w0,w6,w4,w2],[w14,w1,w3,w0,w5,w4,w85],[w14,w1,w3,w0,w6,w9,w5,w2],[w14,w1,w3,w0,w6,w9,w2],[w1,w3,w0,w5,w226,w4,w2],[w50,w1,w3,w0,w5,w4,w2],[w10,w14,w1,w3,w0,w5,w4,w2],[w14,w1,w3,w0,w5,w13,w4,w2],[w17,w14,w1,w3,w0,w5,w4,w2],[w12,w14,w1,w3,w0,w5,w4,w2],[w11,w14,w1,w0,w5,w4],[w14,w1,w3,w0,w9,w5,w2],[w14,w1,w3,w0,w5,w4,w132],[w14,w1,w251,w3,w0,w6,w4],[w74,w14,w1,w3,w0,w6,w4],[w14,w1,w93,w3,w0,w6,w4],[w14,w93,w3,w0,w6,w4],[w14,w1,w220,w3,w0,w6,w4],[w87,w1,w0,w6,w5,w4,w2],[w75,w1,w3,w6,w5,w4,w2],[w149,w1,w3,w0,w5,w4,w2],[w1,w3,w0,w6,w24,w4,w56],[w1,w3,w0,w6,w362,w4,w2],[w282,w1,w3,w0,w6,w4,w2],[w87,w1,w0,w5,w4,w2],[w75,w1,w3,w5,w4,w2],[w1,w3,w0,w9,w5,w2,w56],[w1,w3,w0,w24,w5,w4,w56],[w1,w3,w0,w362,w5,w4,w2],[w282,w1,w3,w0,w5,w4,w2],[w1,w3,w0,w5,w206,w2],[w75,w65,w1,w3,w4,w2],[w1,w59,w0,w6,w5,w4,w2],[w1,w59,w0,w5,w4,w2],[w1,w3,w0,w6,w259,w4,w2],[w1,w3,w0,w198,w5,w4,w2],[w28,w62,w1,w3,w0,w6,w4],[w21,w1,w3,w82,w0,w6,w4],[w21,w1,w3,w0,w6,w146,w4],[w21,w28,w1,w3,w0,w6,w228],[w21,w28,w118,w1,w3,w0,w6],[w21,w28,w1,w3,w0,w5,w4],[w21,w65,w28,w1,w3,w0,w4],[w1,w3,w0,w6,w47,w5,w4,w2],[w1,w3,w0,w6,w47,w4,w2],[w21,w10,w1,w3,w0,w6,w4,w2],[w21,w12,w1,w3,w0,w6,w4,w2],[w21,w11,w1,w0,w6,w5,w4],[w21,w80,w1,w3,w0,w5,w4],[w21,w86,w1,w3,w0,w6,w4],[w1,w3,w0,w5,w259,w4,w2],[w1,w3,w0,w47,w5,w4,w2],[w21,w10,w1,w3,w0,w5,w4,w2],[w21,w1,w3,w0,w5,w13,w4,w2],[w21,w17,w1,w3,w0,w5,w4,w2],[w21,w12,w1,w3,w0,w5,w4,w2],[w21,w11,w1,w0,w5,w4],[w21,w1,w3,w0,w9,w5,w2],[w21,w86,w1,w3,w0,w5,w4],[w1,w82,w0,w6,w5,w4,w2],[w1,w82,w0,w5,w4,w2],[w1,w3,w0,w6,w369,w4,w2],[w1,w3,w0,w146,w5,w4,w2],[w118,w1,w3,w0,w5,w2],[w324,w1,w3,w0,w6,w4,w2],[w28,w1,w3,w0,w6,w9,w2],[w1,w3,w0,w5,w369,w4,w2],[w324,w1,w3,w0,w5,w4,w2],[w28,w1,w3,w0,w9,w5,w2],[w30,w28,w1,w3,w0,w5,w4],[w10,w3,w0,w6,w13,w4,w2],[w11,w10,w1,w0,w6,w5,w4,w2],[w58,w10,w1,w3,w0,w6,w4,w2],[w10,w1,w3,w0,w6,w9,w2],[w10,w1,w3,w0,w6,w24,w4,w2],[w30,w10,w1,w3,w0,w6,w4,w2],[w175,w10,w1,w3,w0,w6,w4,w2],[w37,w10,w1,w3,w0,w6,w2],[w88,w10,w1,w3,w0,w6,w4,w2],[w133,w10,w1,w3,w0,w6,w4,w2],[w10,w1,w3,w0,w6,w4,w2,w40],[w35,w10,w1,w3,w0,w6,w4,w2],[w11,w1,w0,w6,w5,w13,w4,w2],[w1,w3,w0,w6,w9,w13,w2],[w1,w3,w0,w6,w24,w13,w4,w2],[w30,w1,w3,w0,w6,w13,w4,w2],[w1,w3,w66,w6,w5,w4,w2],[w1,w3,w0,w6,w5,w4,w43],[w1,w3,w0,w6,w5,w31,w4],[w17,w12,w3,w0,w6,w4,w2],[w17,w11,w1,w0,w6,w5,w4,w2],[w17,w58,w1,w3,w0,w6,w4,w2],[w17,w1,w3,w0,w6,w9,w2],[w17,w1,w3,w0,w6,w24,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1092) (nx := stop_x_6) (decHints stop_P 4768 [17429228024551703947,17420554457470444093,2585033466796167741,628446984361164287,1225787244143566731,16069744928261094896,1781368270811497219,16073369283105557278,17812826237632976179,4785707003446077,12686658847722307925,5633423669788672023,158715633647681724,11762821729143995406,17324137470408850176,631051979087405,4463595048046997643,866573836998533283,1160859837034212848,1225072561478959227,16103466650005913824,16374511130381389107,7939265789679237120,230773231980576828,193760603177761852,1288042739111550780,5697633554616334,16104874758007545873,853634314419090243,820182396023415775,17632511999041637150,13636763049539425341,3726811731685493636,3725545840024270897,10537846168949498847,4309043497768596447,17312927422193808351,1431919763696141373,17907218993182948226,16213389958599373885,16145414851232260354,8863366511435918866,16068978839508779233,12791128999713446467,14275834353419234835,1013341542970112784,3882493471489098107,4377916291239592927,3724724535405855711,4890684565132489531,4890694528884676541,6864575450348323598,1013402133409641864,7052497478139981336,4289698054261996318,9975718920089743752,17875160613669187064,9826623455991116349,5827698865776583135,4890661269162504536,14736201521405917975,1153818913110098744,242636188194902032,12754477549169429299,3531699531111718663,6043602436343477011,12778173261523795447,3737721850227601719,12818088994993910585,16449652673208116,1155828474120630291,9803774571381468673,16179185226300141040,6992266352760271152,9359473987996877078,1226691072844149507,16176933366261612800,5787938384862457906,6995410954141842928,5418132786162611787,1011349526441901555,1225032218953254475,3460259918372582912,6990489978213059328,5425598757944164630,18019711173808451807,4466185305234955309,3810099165175434084,77408918757781761,3971601251045860179,4472606113609768470,1418090599560201183,8205388363964179219,1373599082206355793,17734667247736976897,16162064662886866857,1153220989735484912,392339834506633472,1665752638861553158,3679442091193355008,7191235076434407649,1023358616056312758,440798611479529737,888298764100451833,4786174404263952,7306550884390383635,1369393358500355007,4890743230958398313,17936495370114275263,15630651853355124509,77460149931351652,3679467838834284560,1153227173347217632,3472522252349604115,7012339081826814768,14356190180933904,12768570272903754207,9228211425884024844,16070167057025536784,16071098776372317203,3678037777894673265,15077485171640966704,4512247947229802721,16611113710714459798,16746220245756898482,16819090199035977364,269985014048448561,9259929073308600726,5431592620946884096,13020756102456062179,3798306237198938932,3315969063082222336,12899628954162310219,16070163091453850804,40697337083895379,3174584422961645064,7010751343491234662,12949603098102543049,4288473834672831283,4268053878055056313,4135202661909902259,4292839986320159563,3523141138990175589,4897870668150355,7150822194906403217,6931887982653083211,1180312860635738187,6938649550273908737,679674728795878112,1155178804545990153,3459063649720907264,6983225471535769601,3463549662346446422,1306081885361182305,5764906598815237136,16076662226257314325,8022000670149049618,1953188016926975919,2843025007588835762,11437026623159501234,16077413166994327960,4463739990479597667,2841245697635645494,9359182024700731826,2441432455790748639,16292653589642244635,4503003823194250868,17592229230819821026,1964663013296264765,9044445480673348,31807832680700674,16082355446513475074,17446980282004538979,4917407563024463421,3644027835091121186,17446949503141863236,11978999042481817149,2877839302782366180,4465604350363844672,3510061061189673189,3667056285040010207,7196472929090019376,17302832517721649163,3617338309983917629,2173047827597308130,19173292945913651,2949626808020099650,4620208625662967280,3459642430435905088,18387620232635561843,3995663768360240304,292175436992152323,1153239486273094068,40079256123546370,1459485198066532356,16288958367116828705,4465251819063811570,11288854428387344,18398294096299966498,17597305306902147073,2170779135650271856,1946118160814834176,9295448854282625136,3461298661536030464,1015718665755396179,86428292724547336,3679269230871719408,16155256509557760896,508925322917322791,76563392810055694,4463806115456619856,5846261040616104215,2827694039101399061,1954571310289089503,6286447236853214760,216770927317695992,17973738571668119346,2157914573080823357,6889248755207626520,4465727907885891060,8349394630575644535,11592419870154112506,15509826459334270752,17320041789553355562,16133932316914300733,11566334076900196211,6882049315868702898,647993346166898167,17430934024672480810,16133932335973238589,9648714291898974595,1046339465012020191,1766646765337006479,8349401586535227150,9225188289793619968,4464619599949594047,7511423855400050615,16731140363390976824,8479571254459888,155376652598370050,4540193839772008475,4674773660812050976,3315219972615187972,144804445508629508,17802153183441584676,11024988075838014464,2470544217199215104,1005430832510307876,10419145878349824247,4899991032554512905,2512729324860808777,306491219354059301,1441454246744556078,216225573670888241,18859047818297859,135955919250112007,12898365408690581552,4504717393080324,221307505761976371,3315180404322927377,2337491355699400196,82065394036048384,1166678671404306449,293646587644948481,306245942979334145,8800597009191198752,2465023169178637223,278997641467732531,734322300803135500,16082973446978863323,3515127618833222531,3963236322963042826,5196581128306389879,8091643674772845280,8590463144066851591,339090314758420275,2162658016078999671,16070162905973326051,15581874697112918915,16206271360916324611,17302832517373943859,17302872679377979453,3531104820555479101,76807969618961584,3687888572297385296,4785439693082737,65947622384468131,16149363631732720430,4218431404122643985,2166284752646969987,2194910514648084963,17519492810035999203,17335444825559753261,4689392055509889873,2511842275302187825,11836386770003632611,1818888789057135118,3788617148494156767,8800933298828084191,2465023169064999591,3618769284384891443,3684871969104065315,1157478102218191650,2401263099383394308,3521852154829725760,1012662372829168432,85587441101123074,4620729365204885555,16082361501521010752,1010083115552475027,10305325692340052194,162703067245081088,223776240077832224,1009484981229781056,17309182806724576770,4469261880040519997,2513054783208550562,180186730489025503,3602918334158205488,12195168500814063394,11530537775971500311,3467817630020567519,2140233545941647435,2140126511795097012,1382890066128605856,665954402823062578,17880098664176660620,12908505242640794610,3610526340860490273,12914849147192734532,2320676396604438324,184087934145528368,2440997743905407011,11867832756585258500,4463927079151393550,150114128083607753,10655237453010303491,2307162508528008701,16081972408918024490,8145390983458529171,4188722669559667675,12872377564250705418,13948737799479046196,2157233237411487496,10655316873322946440,17074170794612750770,2369037896326161375,18344250944265641731,11808195473997035821,8230526866224004599,17916409947083737503,11791394753905072701,3038278161637702202,13221921066116654887,8808466530381217277,3798929307548034015,12267228383808436187,6430564893534145416,230021205014435123,11808185601361744863,16121265934239576066,5426327393058813603,11530121296309009907,8296439934612946416,1297057299977742048,535936112989835553,2306438953139963918,1432007106997801474,2348976790277490691,33462889622798638,612711916826927847,10232708376574238754,289373937239990306,9571613793124384,148058371797356034,1010900890714374683,152560614550609410,2315446250307399184,16213523936391007119,1234795676532031012,76578794442407952,2337616962554828112,1224997853446832608,5621337928365236016,1946120866655953667,16172550511013596712,153145820690047010,1657607306384498720,5621057575471616224,17883233429605984258,17298616101923506749,3314948395925240381,1044896803204591112,155937722252435680,175085135756915230,16166796948076486696,14252660292789929408,263900226076149,4222189076152335,3626297255096197390,4878488820690854623,4257889585085743361,2211285083582571231,1535728641449676801,16141795998438523656,18086719644243984082,17299221102629765154,18016561895795517,17296129412021083906,8074866494106837805,1068777748897410283,18086732131667915743,1156228840393019409,16069050179459431921,16099029415359284530,11075441304543558323,14967911132565790464,5130408117883566856,16069982237537505569,915320341180373298,17593613493893706719,12948938761263883053,484101991726530042,13741572130715264688,482003817460051974,3495549959635233550,7710325269343513952,504539362467003888,4613779496745240396,13740490189833260032,265153856219037710,61695808856338480,14355430779138052,12691146696344929459,504534002070331425,17870318645373050912,3115911364640513085,13196414354685170160,12773003158111869360,1062480173626061843,3675055403252580624,63810020352849920,17452452151929534251,12266557]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w30,w17,w1,w3,w0,w6,w4,w2],[w1,w3,w70,w6,w5,w4,w2],[w1,w3,w0,w6,w5,w4,w32],[w1,w26,w3,w0,w6,w5,w4],[w11,w12,w1,w0,w6,w5,w4,w2],[w12,w1,w3,w0,w6,w9,w2],[w12,w1,w3,w0,w6,w24,w4,w2],[w30,w12,w1,w3,w0,w6,w4,w2],[w12,w1,w3,w70,w6,w4,w2],[w12,w36,w1,w3,w6,w4,w2],[w12,w1,w57,w3,w0,w6,w2],[w12,w1,w3,w0,w6,w4,w2,w32],[w12,w1,w3,w0,w6,w4,w32],[w12,w1,w26,w3,w0,w6,w4,w2],[w12,w1,w26,w3,w0,w6,w4],[w1,w26,w3,w0,w6,w4],[w46,w1,w0,w6,w5,w4,w2],[w11,w1,w0,w6,w9,w5,w2],[w30,w11,w1,w0,w6,w5,w4],[w1,w3,w0,w5,w203,w2],[w125,w1,w3,w0,w6,w5,w4,w2],[w38,w1,w3,w0,w6,w5,w4,w2],[w67,w1,w0,w6,w5,w4,w2],[w174,w1,w3,w0,w5,w4,w2],[w1,w3,w0,w6,w102,w5,w4,w2],[w1,w3,w0,w6,w102,w4,w2],[w283,w1,w3,w0,w6,w4,w2],[w78,w1,w3,w0,w6,w5,w4,w2],[w1,w3,w0,w200,w5,w4,w2],[w1,w3,w0,w6,w261,w4,w2],[w1,w3,w90,w0,w6,w5,w4,w2],[w1,w3,w90,w0,w6,w4,w2],[w188,w1,w3,w0,w5,w4,w2],[w185,w1,w3,w0,w5,w4,w2],[w183,w1,w0,w5,w4,w2],[w1,w3,w0,w9,w5,w2,w85],[w1,w3,w0,w24,w5,w4,w85],[w1,w220,w3,w0,w5,w4,w2],[w246,w1,w3,w0,w5,w4,w2],[w1,w337,w0,w5,w4,w2],[w1,w3,w0,w161,w5,w2],[w80,w1,w3,w0,w9,w5,w2],[w30,w80,w1,w3,w0,w5,w4],[w16,w1,w3,w0,w6,w5,w2],[w1,w3,w0,w6,w9,w24,w5,w2],[w1,w3,w0,w6,w9,w24,w2],[w86,w1,w3,w0,w6,w9,w2],[w16,w1,w3,w0,w6,w2],[w73,w1,w3,w0,w6,w5,w4,w2],[w1,w3,w6,w5,w63,w4,w2],[w1,w3,w0,w6,w24,w4,w132],[w1,w3,w0,w6,w375,w4,w2],[w73,w1,w3,w0,w6,w4,w2],[w178,w1,w3,w6,w5,w4,w2],[w48,w1,w3,w0,w6,w5,w4,w2],[w30,w86,w1,w3,w0,w6,w4],[w1,w249,w3,w0,w6,w4,w2],[w247,w1,w3,w0,w6,w4,w2],[w17,w10,w3,w0,w5,w4,w2],[w175,w10,w1,w3,w0,w5,w4,w2],[w12,w10,w1,w3,w0,w4,w2],[w37,w10,w1,w3,w0,w5,w2],[w88,w10,w1,w3,w0,w5,w4,w2],[w133,w10,w1,w3,w0,w5,w4,w2],[w10,w1,w3,w0,w13,w4,w2],[w10,w3,w0,w5,w13,w4,w2],[w10,w3,w0,w13,w4,w2],[w11,w10,w1,w0,w5,w4,w2],[w58,w10,w1,w3,w0,w5,w4,w2],[w10,w1,w3,w0,w5,w4,w2,w40],[w35,w10,w1,w3,w0,w5,w4,w2],[w10,w1,w3,w0,w9,w5,w2],[w10,w1,w3,w0,w24,w5,w4,w2],[w30,w10,w1,w3,w0,w5,w4,w2],[w17,w1,w3,w0,w13,w4,w2],[w12,w3,w0,w5,w13,w4,w2],[w19,w1,w0,w5,w13,w4,w2],[w11,w1,w0,w5,w13,w4,w2],[w58,w1,w3,w0,w5,w13,w4,w2],[w211,w1,w3,w0,w5,w13,w4,w2],[w1,w3,w0,w5,w13,w4,w2,w40],[w35,w1,w3,w0,w5,w13,w4,w2],[w1,w3,w0,w9,w5,w13,w2],[w1,w3,w0,w9,w13,w2],[w1,w3,w0,w24,w5,w13,w4,w2],[w30,w1,w3,w0,w5,w13,w4,w2],[w1,w3,w0,w5,w61,w13,w2],[w1,w3,w0,w5,w61,w2],[w1,w3,w0,w5,w103,w13,w4,w2],[w110,w1,w3,w0,w5,w13,w4,w2],[w17,w1,w20,w0,w5,w4,w2],[w17,w1,w3,w0,w66,w5,w4,w2],[w17,w1,w3,w66,w5,w4,w2],[w1,w3,w66,w5,w4,w2],[w17,w1,w3,w49,w5,w4,w2],[w17,w1,w3,w0,w5,w29,w2],[w1,w3,w0,w5,w29,w2],[w17,w1,w3,w0,w5,w4,w2,w43],[w17,w1,w3,w0,w5,w4,w43],[w1,w3,w0,w5,w4,w43],[w17,w1,w3,w0,w5,w31,w4,w2],[w17,w1,w3,w0,w5,w31,w4],[w1,w3,w0,w5,w31,w4],[w17,w12,w1,w3,w0,w4,w2],[w17,w12,w3,w0,w5,w4,w2],[w17,w11,w1,w0,w5,w4,w2],[w17,w58,w1,w3,w0,w5,w4,w2],[w17,w1,w3,w0,w5,w4,w2,w40],[w17,w35,w1,w3,w0,w5,w4,w2],[w17,w1,w3,w0,w9,w5,w2],[w17,w1,w3,w0,w24,w5,w4,w2],[w30,w17,w1,w3,w0,w5,w4,w2],[w12,w1,w81,w0,w5,w4,w2],[w12,w1,w3,w0,w70,w5,w4,w2],[w12,w1,w3,w70,w5,w4,w2],[w1,w3,w70,w5,w4,w2],[w12,w36,w1,w3,w5,w4,w2],[w12,w1,w57,w3,w0,w5,w2],[w1,w57,w3,w0,w5,w2],[w12,w1,w3,w0,w5,w4,w2,w32],[w12,w1,w3,w0,w5,w4,w32],[w1,w3,w0,w5,w4,w32],[w12,w1,w26,w3,w0,w5,w4,w2],[w12,w1,w26,w3,w0,w5,w4],[w1,w26,w3,w0,w5,w4],[w11,w12,w1,w0,w5,w4,w2],[w58,w12,w1,w3,w0,w5,w4,w2],[w12,w1,w3,w0,w5,w4,w2,w40],[w35,w12,w1,w3,w0,w5,w4,w2],[w12,w1,w3,w0,w9,w5,w2],[w12,w1,w3,w0,w9,w2],[w12,w1,w3,w0,w24,w5,w4,w2],[w30,w12,w1,w3,w0,w5,w4,w2],[w46,w1,w0,w5,w4,w2],[w11,w1,w0,w9,w5,w2],[w11,w1,w0,w24,w5,w4],[w30,w11,w1,w0,w5,w4],[w325,w1,w3,w0,w5,w4,w2],[w315,w1,w3,w0,w5,w4,w2],[w1,w3,w0,w9,w5,w205,w2],[w1,w3,w0,w5,w377,w2],[w1,w465,w3,w0,w5,w4,w2],[w125,w1,w3,w0,w5,w4,w2],[w58,w1,w3,w0,w9,w5,w2],[w38,w1,w3,w0,w5,w4,w2],[w74,w1,w3,w0,w5,w4,w2],[w67,w1,w0,w5,w4,w2],[w1,w3,w0,w9,w5,w2,w40],[w1,w3,w0,w102,w5,w4,w2],[w283,w1,w3,w0,w5,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1092) (nx := stop_x_6) (decHints stop_P 5018 [4046499606861689823,8865137984458580004,13856450428514861543,14033232651046291204,229736373358429954,3472279714426520291,217495495457648688,153124723807661572,33496014004531232,16956633972244486,3612743905248977049,16126314939800298293,13740487960952702147,6142352439606579214,4340898295594356992,4467644356132122848,10016158799564603615,14988213497623186189,17811750823400245424,14114002177718682178,8952575534790352742,163117120059879437,8133525146356698142,4615836331271176928,5621759930366652420,16160604691056853215,12889314288303341841,16108318068216693683,847767085742295491,8133227208578759694,626001516528606720,3317095601962806112,16202893715199426611,16087855126233876658,210611383636306115,16095869741314355998,21193284362570179,9286156362377457715,4645478368007900678,919824569961674523,22170411232838623,16095873177153968923,16069011893339950019,10956678317020674176,146508685438219488,4465651108920033794,2341344070213406881,651165314822127136,6128731765438749474,2012033648028490530,2872014197313180639,4463659984071721394,5409174737954491388,3311048499035058488,16072570760111251301,4300150167459200691,3580893641144751075,4914020028387546079,3797432593053724147,17800324363868847543,4463349886281060552,8589340503805292589,16213810801797894145,7256388684454297857,81292541696270523,9358288023654227728,3557670888478682623,1400847406065471447,2824376065564161905,12927076761200831987,3611379082529813363,14423411593032483,72340178156454146,4818869412801109505,72412698246082851,4274724475037758740,8409069137745916895,176221904462488334,1022371159006716975,233625407846658833,1224997791736922370,17365901066801906176,12805663649641319229,1157900234457342110,81363929191682593,1224996759819903008,1657922947219857632,146367135935906016,12691144918250291472,17334881805683195921,3310621046892186429,306559377276959581,8151534382597808161,1953155009659152519,16145440192409399312,18031851820884362035,6043848773724032541,3810080473691000837,1953187856020818691,2306179148147202816,986889966595889201,2327095199923383815,2560075389997821979,12827579973826982451,63505602044797697,1572845906108417331,2162573345849147408,11259971576602117,13691508497338997506,62520370051288578,373799953953652753,5620741031283654928,4853257226887170,16298562385614999635,3666053723857231872,85040842122756867,509155324330123552,2452262993210237808,1178005702818530080,1161967051493937168,1154294795402994350,216229192247942677,3738006383674523905,3593893599757328400,216227886580043267,16080994177753744014,3098564689513223891,4463595388187041872,15266987237071389020,17298343765212200976,1259823804053486909,3685683853924556816,9286577728805917663,9361733143479128547,3674991549981361025,1219071757691065104,3462763300982042848,17371143197856686384,1228026803174612285,12699250715235439583,1153874639689154818,1169813168651723743,73149409415869377,12961081552220983915,15266921378233466358,17681940394821157016,14114113779442351405,2428032952390155106,5124570706821177991,8206272759613389684,8101978066909285895,161581840262627360,77370709120123424,1244141258478323024,4463597255480643840,13513491323300321,229736373627060291,3674990279459340771,12827448038272578304,12961080452172484978,3459278944392199672,157641190588743755,441599216763145730,4899935086815740478,2306441166356288480,1432215119506440704,3316654843577585665,3312803104004513794,16071411371371257882,4465724611128851072,8287432543074058477,16134422195978567756,1134819540305182947,17501008209388768686,16129657390126581773,1130935531720277120,16419911202159607285,16150820791263296452,16175523590707071936,2162579821837827568,18086594908005568444,10132604327902968768,2482573019208474619,17555558015822978843,13683025476776345149,17295145534343739599,16212463873534413341,4464140419536520882,15633612812511666178,17852797170285035760,8349400805295563581,6681635800169570055,212759202269224796,18240386656593970624,18282627259456697,428932113434473439,4463189542542555632,4323304513003647,10321669807616754703,13398347696042537951,13902117203932475516,14672547664143184869,4463071696403690981,4681425909498253263,17856477712764236767,21937991692910397,11671960138504228336,17271872879276522402,8578138950692554945,17550032936255086347,3234674377648054845,17434523955034840882,16135621192275935037,17902898945281880547,4633636406653045309,9210950858298426591,1319341319515738113,11458008494954938647,8092397622660120049,649889438141777119,1662157037398263007,16155255136710359592,1225114342887785808,13970219407744455936,16122972362941013499,350999705019220963,1131253290379493309,14916066155939693106,18125984912235552519,13545847123084511,590860848824835842,22603725480627440,16086028841998790748,1150685029964058372,25999052300599548,392058398685732353,17685880966666400479,18203283616662771469,1165040363440709965,18381579908770667,12686133134212395999,5616200805000278027,3098601123379994721,17334722136082608171,1503963366812868421,13165915831344440099,4464179795281705401,16107987518658764735,18047013377711927572,1504109301160696381,13892783373732105712,166069226403089904,2656900926191848947,16095067042442326562,1451530174036047091,17295252895473463611,16086280148075893325,17992685641066226911,10542355139989566029,5616042208981624848,17572977911017925554,2100049003454672382,16072790665112455720,13865294497504559636,5746960296149442304,484049004419477506,5616255151884189756,14919300493429735427,16086022252461707011,9937322554359843,4463268707406503819,1038980548936122474,5616798826642738188,166418940319186385,5729227379076910576,5617048891633585650,8308564988904029523,17572774393707771103,18308504625004067254,17459887534886462285,3809934693651723487,17387817975074995709,1149507787427951839,17297318892832582462,8863101817212137805,3809852230773817536,12186160874360931087,4463156295777652752,879059600866816199,17316631804678055135,12683507770795803469,2471904539023855097,5616977531070596319,5616722871103523059,3809819120251494160,1634835449369348921,6701396162706202368,4323573750084879583,4962778008101602527,9081584375112265734,4962848376890765483,16208838788805160970,5618065571297352571,1013064664400384036,61883815971125168,17442196097546444919,17800319250202588685,15221594663223849140,14116259283898147056,8894169493348087668,8102223059878757599,15002701976844639856,17294121652165140597,382225491767059533,16577170490947359967,16085782556609305949,1225177345605764164,16082359951833751296,384177356986647380,16085779683159845726,319540085433304916,5616005248927531265,3519349735822463365,6115673009744031248,11911440820296810521,5619847217433940016,9940206673903963108,17357107494781736159,17297690307517013897,5425463227026736653,195147852942275328,11495990625917509470,409722743133916664,12746099485047632091,13411211621499012276,15780854618363935396,17676051994880816307,5616519812500206768,312120028018112372,1007193194108769503,17816485377106829172,17969607706297795661,9226386132980208973,6774914533234176008,1607212500032897247,12619123541234547759,4465321238923249414,2908799465802989811,144711612508407566,17294352570217025016,18145812216289431357,2273757828397172045,16073893662807683073,16073892630755279716,10439063693940359842,17438015057750331896,16078594274373588301,17359059127753035475,4156845404258510157,10758522770002339132,2451732755969822194,12370013972983576895,17538388045584061407,16662742203438679629,7268594733691675615,12788431696320417271,2528797210451630867,6704281906756579376,17306144031333736363,11637718851560461901,16085747387429347074,1225212529977855138,6115659598771830976,7268631687974584335,195454543784489663,17929760252656198367,17826618603687552333,18064706891096590157,16078756839327001133,5617325754272319588,6582856358370017303,1945598254766887168,15267356166137803999,6290953037310298880,17295876458556553392,17488004559103050113,8421529052935911245,18429257544381198337,13668434167128064080,2158491816918741005,16091625660857180219,1083525687694718080,11664165216327257589,91162137623725835,8413822546226778108,16103586320041332983,16647282265922734964,12731677322868432641,16068862163149331968,18335525177637338228,16162044672038991693,18158659791121813443,76567288995742943,38084848061561008,5615991505034534929,12817116094280294200,1314471363134430725,1157803671118973696,1157597696161975045,44490844803035872,16108025166655527089,3492627216578123396,17294750313411885616,17762442581506164813,13280546324778555469,11529906498894164448,16116428066195877898,5616833483643948404,9286156360700784680,17323111307774991862,16098132220411099405,60884342127135876,3318502955091468458,218992705976679923,3722852521146724842,4194175837555186602,721900512190788515,17935389764843922179,10024432813810399309,9574538518533037963,758942234158124543,153126187832970736,1113761131202086768,16161252999476316190,16086305578579135984,16071518440938928512,10727470892135086208,16869905870142578690,9800751841340846192,16321645077493485088,9800840901783126128,2699027449413237280,16767131028444615418,8751865216826953201,2179162436383596302,16083907737776862092,9574435351529727620,5616293158825357871,16108043525104656182,17921675454985400707,5618404222984485197,1689317487445217433,13352604112089100603,14505514064368113441,16130009271169167839,10018906018409217684,2389808245496237552,4201295273930659863,5618152597031555552,16145686504173273271,258076819759357745,11880229794008238862,9374371182956020,10727445706994787551,5616142363323797446,13985047936305590394,13308419569818241792,18428913628506021640,18146416152173090893,974149402093425213,12721414581955630303,206901427525253304,17988748007614430473,17350766257596508749,17575491722323961917,18430863687121885773,18432834014612945991,5619329759784548941,16105446230522469370,814572000234350468,18166199251973901707,15183005435705140447,17452436471007033520,16323945533697686301,3051286195316881312,2327795546950085282,13084328379186549983,12259443923438812660,8585979972906638114,11694523905880224946,17633926911583879722,5617311703448959821,1492997373118249035,2584841588762194149,10037951500693229042,15081987893707689459,9769679135046001887,12481913550307296223,6355576141127070523,5616896609267868430,16077324995897731243,16132261050666920884,16750081051762489188,16105402928502095393,16114911018724788660,3035957273801735348,9057627437015705386,5620233809339219383,13296952525834215302,5616895228942736180,1225016542224943275,145610528518074384,8277739381171101187,77651971433094919,383896752705503776,17802168713675276560,18160610330686794781,1016652493779632359,75999212985847824,8084102084457140603,1360104749380007687,12542578223500620033,364947769212220279,512855301748228871,1432267896254365968,8133227161554604033,1040638764994530929,8228957593377181920,16140124742564037087,13487849942596582036,13033266688760373471,2170370940317958398,7790650902884638976,5617155179650347264,1156891650822323129,5617996938351835920,17365051299191387916,3192473538732777549,16102340169865409809,16140072568557108161,3799986813440751140,16102617299935246195,21477821985895364,76567051464876066,991319068887744784,8205574415404191239,8293223764842150863,17430943915969754485,16120157640090153037,8229123861004631444,3617273920553953843,3040899739869889759,17372563827488138034,1146533308308352077,12889648492645244723,16083395735377361715,1734751301435200964,14186113492843361118,4825602731380114184,2656853046331835615,2843106463507369465,2381969565898842407,3523858863982047271,1303040803855945203,3687888669836107521,1153220594618077216,8074519482088824833,13024]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w1,w3,w0,w5,w99,w2],[w1,w93,w3,w0,w5,w4,w2],[w78,w1,w3,w0,w5,w4,w2],[w1,w3,w0,w5,w261,w4,w2],[w1,w3,w90,w0,w5,w4,w2],[w35,w1,w3,w0,w9,w5,w2],[w1,w3,w0,w9,w5,w225,w2],[w16,w1,w3,w0,w9,w5,w2],[w16,w1,w3,w0,w5,w2],[w1,w0,w9,w25,w5,w2],[w1,w3,w0,w9,w5,w2,w77],[w171,w1,w3,w0,w9,w5,w2],[w1,w3,w0,w9,w24,w5,w2],[w1,w3,w0,w9,w5,w2,w132],[w30,w1,w3,w0,w9,w5,w2],[w86,w1,w3,w0,w9,w5,w2],[w1,w3,w0,w5,w375,w4,w2],[w73,w1,w3,w0,w5,w4,w2],[w1,w3,w5,w63,w4,w2],[w1,w3,w0,w24,w5,w4,w132],[w327,w1,w3,w0,w5,w4,w2],[w317,w1,w3,w0,w5,w4,w2],[w178,w1,w3,w5,w4,w2],[w1,w3,w0,w5,w378,w2],[w1,w328,w3,w0,w5,w4,w2],[w48,w1,w3,w0,w5,w4,w2],[w30,w86,w1,w3,w0,w5,w4],[w1,w249,w3,w0,w5,w4,w2],[w247,w1,w3,w0,w5,w4,w2],[w1,w3,w0,w361,w5,w2],[w65,w38,w1,w3,w0,w4,w2],[w65,w74,w1,w3,w0,w4,w2],[w65,w1,w93,w3,w0,w4,w2],[w65,w78,w1,w3,w0,w4,w2],[w1,w3,w0,w6,w534,w4,w2],[w1,w3,w0,w6,w528,w4,w2],[w403,w1,w3,w0,w6,w4,w2],[w1,w3,w0,w6,w530,w4,w2],[w232,w1,w3,w0,w6,w2],[w1,w3,w494,w0,w6,w4,w2],[w94,w38,w1,w3,w0,w6,w4,w2],[w1,w3,w0,w6,w535,w4,w2],[w287,w38,w1,w3,w0,w6,w4,w2],[w155,w38,w1,w3,w0,w6,w2],[w385,w38,w1,w3,w0,w6,w2],[w74,w1,w3,w193,w0,w6,w4,w2],[w1,w3,w193,w0,w6,w4,w2],[w1,w3,w0,w6,w529,w4,w2],[w74,w1,w3,w0,w6,w553,w2],[w74,w248,w1,w3,w0,w6,w2],[w386,w1,w3,w0,w6,w2],[w182,w1,w93,w3,w0,w6,w4,w2],[w182,w1,w3,w0,w6,w4,w2],[w402,w1,w3,w0,w6,w4,w2],[w1,w250,w93,w3,w0,w6,w2],[w388,w1,w93,w3,w0,w6,w2],[w1,w3,w489,w0,w6,w4,w2],[w180,w78,w1,w3,w0,w6,w4,w2],[w1,w3,w0,w6,w531,w4,w2],[w286,w78,w1,w3,w0,w6,w4,w2],[w1,w3,w495,w0,w6,w4,w2],[w1,w3,w223,w0,w6,w4,w2],[w237,w1,w3,w0,w6,w4,w2],[w1,w3,w491,w0,w6,w4,w2],[w401,w1,w3,w0,w6,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1092) (nx := stop_x_6) (decHints stop_P 2305 [17357278782680855015,16124661256897396813,8149038612434784420,8782425093880379873,5621584644850102753,16077853009935216135,77652420302212036,16321080371419546960,3968764315156578304,6132993254637981168,5618086405396832273,1020333862500491168,3161682815109441563,16145527813225689120,14186199051379699824,382807140317924878,5617345391484731664,16118468763779461264,1954880169025863268,78057775077330472,9355348070375585554,3857436180979155496,5618256773862949601,1572283490371952397,5619688450984636795,16251304711173101626,16189738175782131632,63332532492689424,17348944243816662277,16157790667173620557,5958561582485078208,6472199589596099525,135509645327158769,9607233587903782736,1153169638254954547,18060805679668266207,5616336304030566989,13033201877774314365,5616425576205856279,5617048401250148765,18218432396769967277,16070299143556422989,18434604731910062644,4336489192526646861,3310164130554691644,158997094665748640,6358508337393978864,13970513747756334576,18108393566149407459,16491950173240184305,9029143174746267395,9101201884846116337,18006763076039795935,16083284448205852749,4466907684889558884,1514051776735556456,5617081299009344849,16131416622381719486,13827422170068678068,3809919175687478772,17644882904597810678,3594345627402306304,16221770090145862483,17515358872334032693,3675079202464546637,1377559818893013845,5616513331093385221,16228996469996445597,16105858611417060145,17330947438323564241,550811286228717389,3544668637236186608,5618375885483613827,9822721885614473567,12538919527024686303,12492209043658703075,247502199779758096,5615992047254308867,1240655201814262655,17581241457086837043,38929240860610125,4240942469496484835,230493027727279021,6775681052753006715,224618027907278047,9417062013827416670,6124914520046440674,7721690799978586144,96011555190542818,18006481055601844750,12835261696782043981,17644865550481023617,5616602391431479428,13033143878125150176,4477114819953565297,9360571469168566811,16302592917116417247,2457560392497520133,11479095046121655815,504686495915976416,11664375950312739134,1055161946573496799,505001313560404960,45880494223867393,231056244456689154,17574624426519115,2159195539348092727,5425436033882972286,3996020109677365104,13020028903315944311,18017356071377598212,12754496373241450013,1910435035090192388,2166284748438692096,16169398151534195168,16172444041441583152,5405167284988674323,12632027556517773546,2014480186672751290,1011684981133672481,18294712246686588410,13282205154769054541,5616809293983723572,720658950520683211,8296158427911681247,17158136572214781664,2157787317727804935,77652420302274782,16321080371437372752,16172444068824108544,17446384214182199571,1020067523984883229,72340107845181952,3089753027738341393,16235758466923422014,2586035831132135457,12903149370327110263,5422284366511478068,3674952900375967539,1384070395604313970,3984333164201775905,6980335331297046798,17501791955770347122,9588580404109059597,1308156250035396949,3680815401625825563,2488159015676237073,216243155689940704,11385665029249503234,1161933102179811362,1170971310291951664,11575623371098968288,288248085107353312,145610528463520176,2167006653281526019,580731475248349888,3471199994642559455,3657222158900276752,244884345909678787,1153205322343998979,17614144606240657686,17747506690353689456,16090780935965903949,373799937353203713,15217747188901806338,17747347152699745132,3522209544796557133,3595613158232888083,3552832977189336606,16597090995185956366,13142409971539961472,14799079846743715428,553649044088424011,5455334625169694832,1658667024851075239,158507061129253154,4573920573268878,338297806893617156,266556885321516549,5425433809741197440,338033090085540614,16072787418956038406,5408281106896520177,5408282961035071774,16225362681761844019,1491502139143566516,2167560598440856334,9225025094082822178,77758562364951986,2742111639017181456,14186060491545460215,73710357619114507,72903140189471490,7268839604773133166,9721952731455020928,4468468036134788592,576545860033380369,360437530313099361,38348786786918408,7090356872607596552,1536026544462439010,151835968964518402,1945607819979939312,1950111485355102464,16158934060224602208,148059144963752211,13402890288697171714,1459463835912892589,2306444657180086273,16290418221936558336,2368363371262652417,1432215127559888910,2198004016896880641,9814329920839358481,3319206264035086464,279504755816992896,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ ((stop_d_7_3 ++ stop_d_7_4) ++ (stop_d_7_5 ++ stop_d_7_6)))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append (LevelN_append stop_l_7_3 stop_l_7_4) (LevelN_append stop_l_7_5 stop_l_7_6)))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 965 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w7,w1,w23,w0,w6,w4,w2],[w1,w3,w23,w0,w71,w6,w4,w2],[w34,w1,w3,w23,w0,w6,w4,w2],[w1,w3,w23,w0,w6,w15,w4,w2],[w18,w1,w3,w23,w0,w6,w4,w2],[w8,w1,w3,w23,w0,w6,w2],[w14,w1,w3,w23,w0,w6,w4,w2],[w1,w3,w23,w0,w6,w4,w2,w56],[w21,w1,w3,w23,w0,w6,w4,w2],[w28,w1,w3,w23,w0,w6,w4,w2],[w1,w3,w23,w0,w516,w6,w4,w2],[w294,w1,w3,w23,w0,w6,w4,w2],[w1,w3,w23,w0,w6,w13,w4,w2],[w1,w3,w0,w6,w13,w4,w2],[w64,w1,w3,w23,w0,w6,w4,w2],[w64,w1,w3,w0,w6,w4,w2],[w1,w3,w79,w23,w0,w6,w2],[w1,w3,w79,w0,w6,w2],[w1,w3,w89,w23,w0,w6,w4,w2],[w1,w3,w89,w0,w6,w4,w2],[w1,w3,w23,w0,w6,w4,w2,w380],[w134,w1,w3,w23,w0,w6,w4,w2],[w151,w1,w3,w23,w0,w6,w4,w2],[w151,w1,w3,w0,w6,w4,w2],[w1,w3,w23,w0,w6,w98,w4,w2],[w1,w3,w23,w0,w6,w4,w2,w40],[w35,w1,w3,w23,w0,w6,w4,w2],[w1,w3,w23,w0,w6,w4,w2,w85],[w80,w1,w3,w23,w0,w6,w4,w2],[w7,w1,w3,w0,w96,w6,w4,w2],[w104,w7,w1,w3,w0,w6,w4,w2],[w7,w1,w3,w0,w6,w45,w4,w2],[w1,w3,w0,w6,w45,w4,w2],[w17,w7,w1,w3,w0,w6,w4,w2],[w17,w1,w3,w0,w6,w4,w2],[w44,w7,w1,w3,w0,w6,w4,w2],[w44,w1,w3,w0,w6,w4,w2],[w7,w1,w3,w0,w6,w4,w2,w68],[w84,w7,w1,w3,w0,w6,w4,w2],[w7,w1,w3,w27,w0,w6,w4,w2],[w1,w3,w27,w0,w6,w4,w2],[w7,w1,w3,w0,w71,w6,w4,w2],[w34,w7,w1,w3,w0,w6,w4,w2],[w7,w1,w3,w0,w6,w15,w4,w2],[w18,w7,w1,w3,w0,w6,w4,w2],[w7,w8,w1,w3,w0,w6,w2],[w7,w14,w1,w3,w0,w6,w4,w2],[w7,w1,w3,w0,w6,w4,w2,w56],[w21,w7,w1,w3,w0,w6,w4,w2],[w7,w28,w1,w3,w0,w6,w4,w2],[w7,w1,w0,w6,w5,w4,w2],[w7,w1,w0,w5,w4,w2],[w7,w1,w3,w0,w6,w98,w4,w2],[w7,w1,w3,w0,w6,w4,w2,w40],[w35,w7,w1,w3,w0,w6,w4,w2],[w7,w1,w3,w0,w6,w4,w2,w85],[w80,w7,w1,w3,w0,w6,w4,w2],[w1,w3,w0,w71,w6,w15,w4,w2],[w18,w1,w3,w0,w71,w6,w4,w2],[w8,w1,w3,w0,w71,w6,w2],[w72,w1,w3,w0,w71,w6,w2],[w101,w1,w3,w0,w6,w4,w2],[w1,w3,w0,w71,w6,w5,w4,w2],[w1,w3,w0,w71,w5,w4,w2],[w65,w1,w3,w0,w71,w4,w2],[w173,w1,w3,w0,w6,w4,w2],[w1,w3,w0,w197,w6,w2],[w1,w3,w119,w0,w6,w4,w2],[w1,w3,w0,w6,w199,w4,w2],[w34,w1,w3,w0,w6,w15,w4,w2],[w18,w34,w1,w3,w0,w6,w4,w2],[w34,w8,w1,w3,w0,w6,w2],[w72,w34,w1,w3,w0,w6,w2],[w34,w1,w3,w0,w6,w5,w4,w2],[w34,w1,w3,w0,w5,w4,w2],[w34,w65,w1,w3,w0,w4,w2],[w18,w1,w3,w0,w15,w4,w2],[w8,w1,w3,w0,w6,w15,w2],[w14,w1,w3,w0,w6,w15,w4,w2],[w1,w3,w0,w6,w15,w4,w2,w56],[w21,w1,w3,w0,w6,w15,w4,w2],[w28,w1,w3,w0,w6,w15,w4,w2],[w1,w3,w0,w145,w6,w15,w4,w2],[w1,w3,w0,w15,w5,w4,w2],[w1,w3,w0,w6,w15,w13,w4,w2],[w19,w1,w3,w0,w6,w15,w4,w2],[w19,w1,w3,w0,w6,w4,w2],[w1,w3,w0,w6,w15,w4,w2,w109],[w11,w1,w3,w0,w6,w15,w4,w2],[w1,w3,w0,w6,w15,w376,w4,w2],[w176,w1,w3,w0,w6,w15,w4,w2],[w1,w3,w0,w6,w15,w4,w2,w40],[w35,w1,w3,w0,w6,w15,w4,w2],[w1,w3,w0,w6,w41,w15,w2],[w1,w3,w0,w6,w41,w2],[w1,w3,w0,w6,w76,w15,w4,w2],[w1,w3,w0,w6,w76,w4,w2],[w1,w3,w0,w6,w15,w4,w2,w270],[w100,w1,w3,w0,w6,w15,w4,w2],[w135,w1,w3,w0,w6,w15,w4,w2],[w135,w1,w3,w0,w6,w4,w2],[w18,w1,w3,w20,w0,w6,w4,w2],[w1,w3,w20,w0,w6,w4,w2],[w17,w18,w1,w3,w0,w6,w4,w2],[w18,w1,w3,w0,w144,w6,w4,w2],[w275,w18,w1,w3,w0,w6,w4,w2],[w172,w18,w1,w3,w0,w6,w4,w2],[w172,w1,w3,w0,w6,w4,w2],[w18,w1,w3,w0,w6,w4,w2,w131],[w229,w18,w1,w3,w0,w6,w4,w2],[w18,w1,w3,w0,w6,w97,w4,w2],[w1,w3,w0,w6,w97,w4,w2],[w18,w8,w1,w3,w0,w6,w2],[w18,w14,w1,w3,w0,w6,w4,w2],[w18,w1,w3,w0,w6,w4,w2,w56],[w21,w18,w1,w3,w0,w6,w4,w2],[w18,w28,w1,w3,w0,w6,w4,w2],[w18,w1,w3,w0,w145,w6,w4,w2],[w18,w1,w3,w0,w5,w4,w2],[w18,w1,w3,w0,w6,w4,w2,w109],[w18,w11,w1,w3,w0,w6,w4,w2],[w18,w1,w3,w0,w6,w4,w2,w40],[w18,w35,w1,w3,w0,w6,w4,w2],[w124,w1,w3,w0,w6,w4,w2],[w8,w14,w1,w3,w0,w6,w4,w2],[w28,w8,w1,w3,w0,w6,w4,w2],[w8,w1,w3,w42,w0,w6,w2],[w8,w1,w3,w0,w6,w2,w69],[w124,w8,w1,w3,w0,w6,w2],[w8,w14,w1,w3,w0,w6,w2],[w8,w1,w3,w0,w6,w2,w56],[w21,w8,w1,w3,w0,w6,w2],[w28,w8,w1,w3,w0,w6,w2],[w8,w1,w3,w0,w145,w6,w2],[w8,w1,w3,w0,w6,w5,w2],[w8,w1,w3,w0,w5,w2],[w65,w8,w1,w3,w0,w2],[w8,w1,w3,w0,w6,w2,w109],[w11,w8,w1,w3,w0,w6,w2],[w8,w1,w3,w0,w6,w2,w40],[w35,w8,w1,w3,w0,w6,w2],[w8,w1,w3,w0,w6,w2,w85],[w80,w8,w1,w3,w0,w6,w2],[w8,w1,w3,w0,w6,w2],[w72,w14,w1,w3,w0,w6,w2],[w72,w1,w3,w0,w6,w2,w56],[w21,w72,w1,w3,w0,w6,w2],[w72,w28,w1,w3,w0,w6,w2],[w72,w1,w3,w0,w6,w2,w40],[w72,w35,w1,w3,w0,w6,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 965) (nx := stop_x_7) (decHints stop_P 10215 [17295967765245150181,3437920109567534457,17681237739129474645,6968970738677179825,4564102387424690358,13117691792922189392,11465696308198761824,819849410279612167,5815660830244517422,4688494314972558603,811866469726229574,1085638407038722273,13141703872710319889,7302115239433471488,815345824174926434,7184743808307869198,12733398030652322410,12746419627033146976,1109593467928317456,795842203048022257,12711889223702453094,1612666858255046233,6581368942582150582,1253607866029946469,6968816963358668379,5854523342095517195,362211017811453270,2257717800642592208,1010603883472488999,17322446481750032555,6558843116145303777,13142551431334703451,9183385207875596787,3340297832502358518,4568760268267848166,7019956996674895714,17312952263268808427,17035939674120894193,4278529311003036767,13755990795051958,16858698241067328930,2257753463025503014,4753392050646427239,16334822351839983608,6869099625207591153,10994096892714217918,7358069668178943689,6487050323107390976,434109593990878806,17426223325799836774,4923637629251249284,6987882267178048870,7662406783639953158,11580549804657911074,2245720003831295232,2279496669198224940,17906061272015380140,5449019965621345030,7367649358150287817,7302130151206576134,6930587189153915989,7845516231431837280,7071467475808707170,1008461483813914146,7369124989197969118,17729370694496937483,1037030828972641233,4268118232363566593,51334758655091190,7302128165738735110,1613802373687700066,2784978657558790374,7353827774447902902,4280138141002327620,7369122600468571883,13145380481604651787,16598006099106926441,13140112183243730178,17768941796037367542,16100920652046984871,11212672668108477680,2235594124261652918,7738379791291504238,13144237682527041131,11201562684193180089,12997780369054264670,5723237493459282790,7856202653226161881,6155131333131040432,2759001088486768406,12683551437545807467,11559426354457239733,17341955228710907936,7582520182231282,900556127507926790,12685319672254871216,12712937515028645125,3521604091997345498,13043949614822387732,2499287026006695958,4831782901617044395,7740843896906732784,500152379395215135,13174947192891370160,16624703802194964966,4831781866069757425,12712824815388908623,136953313988858342,4491951461155272198,7726881989289988159,5401820616168794880,1654527603730462230,18358598375858161648,7184937313606495322,17717581292910327355,18329053310825016845,11899181957532082432,3396367600065901093,12855155022006726182,7381950998568247472,9509771844092125687,2776918447467294491,2607056446082657615,17950814982051800101,5900424637294689549,4774978958643056866,2715919181528830242,16797893407638103329,12835788562811187745,7683257683891605025,17072132463515689007,7225696789722831974,7352477266363179534,12008115467294503408,821356137431061077,17484775987591163914,8285046940130927218,13040875573999415786,2025576520015960819,6919339163724833516,433161704125179558,2749139671125648742,9682844882458519014,5703353895231055215,7017844488750146158,6134490223106699867,6930585049113895510,4550362310401980768,10850867068688294502,13140976063078606374,816929102313004640,1217667738844414310,6585970615101187142,801184120200869467,6223780532741409638,16574928770489279077,7306296596970054385,1253705241798336693,1223120998719561206,2157477402926772838,821747942043174433,7184290367241578022,5973474421196984799,7369659476397671778,7184743799712540591,7212059478223381090,11053541468516259396,12834802324000219750,747706252592685091,6557341200010249632,4733847650200563984,451490561791108160,7714138535165823771,2172180123982275845,2315050741299044918,16285547282172087890,410183885706502144,16291126996129351088,7352983048916582464,6866882089116438027,17601790408328513265,13045616450556267361,815350591591779056,8121975895993564939,9012230039335811851,2573054802743129015,17345347930528199338,6141658074918729509,5119297599054717499,14676969630493368500,17345157355107640244,795952910076427061,1305464858086513563,16776065894715395373,1367246917970605488,13053957133778399631,751830326085389657,836350499241964955,5959028513065103543,202832449186177717,360368165966840719,12875992488198819931,12695254891267796738,9122974096904067849,6408908147830620301,472646333066502836,15181789413002743723,17367335160935124232,15123846230942417419,3593745561057343704,8949179175904606906,17343571286415978975,17518422992603552707,16114233368283045675,12988908142835245633,13472640825224596154,10162637283645665503,7214191841382378254,12322037164412453343,12334132453120229855,18066405130450775024,4968629263223778246,644033764681375552,13775192211969478811,308143790658552085,5899475070447066612,8930764564783237814,616759558578565344,13050851887152114475,637235916800453296,5899560540608575696,12694242938997378556,3072099405217671938,802473192674466034,2906267282539672075,16128500436934004510,10084394063223698753,16425342244991595234,4775027447720927711,16310646013316698402,2169361132866916944,2764958993496999929,2169360776502844318,8015761157717620706,18357166649924394489,11682106691826742006,11937179898994892274,2209967655347943973,1006285826746394021,13424040946369215107,841041337224157780,6170699936959171495,15799994921804540491,2025753654482375411,8205329143496483564,18035534550128090912,5976886536952555293,4746539958622700194,3414255313146708408,17463360824740442591,2473133092943447837,2356071873209856479,17879542455576588767,9408879380196923165,16263034001445507810,2157754317555228561,16076564400259277495,1949532127820131441,1234639773384421602,1019821355314557154,804224730715528731,1153218420330817035,821356576078279601,5815619467830408974,824353002439576331,13198914841012276087,811397968794340339,5814341780095915284,8122053958906015927,12259841996628263391,16216070581758505138,5121634774439377136,17343563423067540340,5196588542071618421,7393674121562229515,10672950967100184161,6565626001246381808,13381999554714513755,13151037638853587634,7617164801313016242,3130203001501145359,13775253547450022543,12875838210652318558,3124138437780002226,12878942396128949547,3142290916844287322,13907304400963119957,3099759684695561412,1959940042892860251,17488245427108774059,11408375183160585144,12925308437561826079,16120350845809923006,574700825759775297,16135296982557680095,16504833802571215985,12950998890773869488,1005071485443968498,9358395423385051059,17401692418027228767,3150538977001028469,2157733403270615519,17646608700113280825,4304081553078738732,16081013912011488043,5355994789734169233,1978284386585563732,17048917467866201775,2475324071816338930,3211593690637281679,5920876239645618354,10511251046187197061,17429595730272706432,3354943258009532701,1945585667591071246,17466698938079549932,10307066271376558876,8122817662865267215,13015930320040107514,11863794623439740836,12298198794816017493,11725713141540522837,4961748664204282709,17013391157770525659,17462459000617626777,12939368579147675421,9005125436802136612,7359623586999284458,17048917465097794631,2356071252212458562,17879542455576797663,9552661987467518620,17303512505628594655,12997304895955870212,13765937281325249200,652746736102716082,2009718025143135019,13146534146370855391,9358201505867301041,17359720631004598023,3239507730215403664,12721013018270233061,3110592069536514224,16071973035722080267,12878295245253555121,12816966031095488258,626527144594497366,12653690762778227167,17491887622894825660,6869711214962522909,16121746961512930806,17344630860358401137,17491887623028989868,6310070155021904669,794031906931818270,12818682829297730015,16092419057234222576,7790653143441626305,6967264223818138079,1996695548294611126,6582870792483587185,8120190654563500465,2157236503971592123,12876319877812498459,17489463120248222384,16332905160784583709,6850222083581982304,1029672406119423477,5385212216894945063,3297162335291917476,2160166229263479398,11588289241668254444,16085483414482964959,824357792031748801,15122993175630754315,6510608372182792098,2158580877731564299,9015633410317886557,17448525083265801714,15122842024038018333,821377120756443947,1842273717404633924,17801364153958288818,2158545693519788860,2572130579729474108,12779808758775742478,1994199491334510005,151906129352631370,2160295100487425824,6565668469707090669,11685557602504517024,2157754917774864610,2157842017644585742,12858430206005604910,5628921955841354272,1562755329606943202,5544529422790515547,2172619441631457835,16097724610288443947,16604241820182971873,6558954514358354097,5062240485169295462,6582967505216867174,1612594336743252406,10240605766520436283,1181649547441516720,1010603880879505424,13911637983089328299,1947162181444493332,12817638431277518896,7025443563651470259,14269093663755428118,7977655811320466786,856210602486267573,7055757762169223953,6989974775354057056,2213216764926680753,1601980874928033808,13131998504354505019,6922421179103032931,7294448629016046688,4255966524339869243,1352792953411843630,1617089066390586939,72504116757948716,5900930133087270155,1715341428581159652,17343562156252550935,16090268831935499217,16275792778596578785,16275743020865938362,4663728506720361981,16213257750998563710,13043837399218524161,8121363422968405760,2168220713272795393,17294071050642982672,346247138050838301,1158164119208398356,4931788007357288494,1202745320153329840,856210672045659915,12757302534690913083,17801334390522186576,1202658671987912221,12754389242272493067,799119652529680752,3395134058456281099,6158479247467966832,5700977825874454289,16244889605899531184,8205873028689432755,13045553807848879841,1288225073539010784,1249029085333938545,14178749864483464999,5828095821893197572,4681243256282157393,16090824777518882369,16284486223909885712,17833764011175415364,16235781298239356721,4675087286065520194,12853024895713534430,2181161760915656880,4272912320938762060,9082544671539327455,10312670401295308004,3450908878363365607,108613088772744112,16117848643026686436,16262249700749743888,1496537618402182512,1014405296308610078,6853899081215972629,1591484125818022326,2157591875784128054,5050451759737123263,6995798181107820102,4963323126767565590,1204642390345822484,4931970895386305612,1201137765752418583,3682640585830634689,8146432379400028443,7282712856304939340,7490013857148133653,16240228066975366123,1503849087176010592,17742913790282699697,14273611560598464117,2157753562104745314,1590548799828320767,13069975994673206798,13119517542637179827,7125733710109061475,14290963637835879953,1352893042792686514,7185823180857198945,16096168216348419643,1601981169319831312,3197888041631068475,1351410159983879089,1665786850921746732,524459218627654111,16068894010416624095,15848363532490182914,16074367138205327617,1013507490689540610,797542722582143243,16216080258180580369,4931788022722163058,13189727058748182039,206899995014532720,8825492249802797332,797431013389230258,17726976618744843031,13831081224851910701,1202758016192418019,8277810776098147102,795780408379797681,8146514266391933105,3317834305475014942,3346861808452245269,1013838488674188818,16216073705724005911,3310231588655194292,7043909570087018400,3310164442260708886,7678474704862965952,17391594908911801953,13903005771592298541,1302348507142087158,16123155632960396123,16075060307140416530,17753521720714290450,1563054397155864877,16137257222317759454,2247541845416439600,3312418275691646814,3311238233424541329,7223604421910913457,17513932783418945013,2075879044667334451,4523305272316452638,2462890322810435308,1973459404530490139,1564351278636597473,206913912287137638,10461285245598622143,1964182922526942155,13124297808162214898,3310627743602077937,18358680747185478640,1028561008353444397,2522550271257633318,5089681065241399142,6967682109714555206,14322060299599962371,15145027642297052878,7369037181535798372,12805481647803078162,1253717806653766065,3918513597472420096,7357700026068918043,3310858150581821211,16086929195811074819,14051287487803179072,1028560974749998798,7148020811460435750,7368783925752521115,7007955502197970449,6921577111918893915,1946033217617130286,1972653904645453410,2767908811680246880,2167939161525601858,1852497982748975382,7125082825683111446,2167467320795349174,2401937224885483035,540959287237260868,8299553700422213377,1040050671077307103,6582867456012464863,11173696954624519665,11191615522399170971,12817740616728502171,80276302503547365,3665666316484604183,90880203435224607,1516233608676791707,13093375077394825951,3312962967736227157,4818594602775874132,16071168796107954951,16573499907603761474,11198682727870524883,17727881253617366006,7738703713752015073,4818683061240218335,13093759715559792491,1615016635313560341,8002125638470381926,3580743625498925854,3103312138638614963,3665659284967055118,13158238239302822667,13781823197901877977,17488236097154657778,17501746071404741933,13065751746500830509,8356910261200825170,8443673591789202843,16072831764928336596,3121752291350329426,5355588275473945269,11212604431714177759,7934765135434003839,2390832933169328607,3310676502787337003,13056743474450059090,14064164090728853993,16081613383700012587,12951837841682521426,7074588573073885681,11194182541063302643,4661473801995401653,1158327387576210443,2333672977215065648,4927537650830951234,11212655845993243715,7357106846007518747,11701097997032030225,2169351515622564575,14691073972061344479,15217084495798918939,11176557254288939803,12975678784550472475,13066681891739794609,4928677368771065180,17755178081395480082,2168310457240904749,2158937335269823588,16241184302084579710,17734636804270043489,1973537478580536877,16370005641455341078,1469314905858336369,4931771540989941278,7124464133451342182,301162189331308137,7393559139418334753,1445114950398468831,14280340877419615758,7225540881027260897,17754392890708254478,17502696086071010861,7369651376147068461,1257312876348076767,4818585939865572942,16225655703618347537,16240228062510596416,1253203846236451171,17717557316060004575,2512760195657060653,17645424594798076775,7656927925276447757,17389206324569522399,792092999347803149,16077311201387025119,3311850201994359410,1008453458950414151,16083341828104511764,16090819696575518258,12713628033344549184,12768016222980534705,4818683152420434353,17445708380285022644,12709966449170625581,17731148264644916753,17415437447451440992,12773082658374377773,8277390109085930933,13218873165013961619,1315647142969467489,17447482626980516418,8782671156460311085,16663901440854594078,12835577461670572577,2676581966839685601,7395756902422302241,5063883462502102431,243360603540906337,7044586613181177696,1301087596166640054,1950399717948724758,78357362853994395,3918513597492960016,7407630708091576091,18229098143485870815,4674527784627219955,16357130407804888642,17417183795309460689,11199452677134530349,7009400039701616225,6800542871933311835,6926084683552137648,7393052719205015579,6211144977210893858,2456227913613321762,16289839081366623771,10870831195821597281,2765881091790611049,1973247782997223374,12369988183308501424,3750923508029782704,17528255933727994591,17430825028796784685,16075649380910102317,16098962401000075906,30179592571894274,5497798589540069547,16261106405950545681,2209889948467049904,1636402170909372895,2159724370091439531,12695074189179150303,17430820080988351403,9430372660805597229,16099047792650140346,3310484435726154626,12768846188752270536,1291048471085673242,3310545221249078961,17589140345821459192,16083495519035468077,16624073611880035218,5476846681548935177,92587679715529439,7578980929545198427,8046558177105222400,1004453547307936524,16069600119383588979,1237168329964063122,63464441975877111,5482926331545116993,13024815902022001377,2058953966095086794,1959940422444900609,1157613179021231073,216702038318903775,4684149225652490523,1015024346892165345,1050146867112837376,76578317151240619,1225079545062370800,504983094263022000,11736128853801567759,2676020104256430081,2383006890979304750,2383007995054334386,10388166012955985742,2171551959416300041,16114356336447303707,4919072062958334082,1946368403521683679,17415998219262993119,3720782314556604461,12337786227601113345,72141238889013043,1945592286508593409,4587277139979760,17356925810691777247,16169063904874338349,9956880090543435824,16080152987386459360,206990723836226194,1955129144771293629,13619693532497179056,2002863981388108209,16076473781278384863,13939782078338612386,1564351119285623572,4760900857907765760,16298784174736884242,16307783126395530737,2442993969057111673,2458432279737475374,1504785370268688923,17323146490576588942,129749936995622792,16112241138625323743,4674456029519486370,9515526264803560952,16139262727239300321,16086314378957357234,3311052002318750386,2397042280923521339,11897937932044054961,2013159572570927346,2427691137682782611,1923517196204192178,1013786785083247643,6561201154908090395,3310627378261131611,12889090627317996528,13164829859126459568,2162209472116370929,10668451648571452914,6925129007741546598,16069031705454517766,11181857659308480690,241793262778646785,1953190189837923332,3536253809983172083,1564350926808559088,3121521662870887168,4061969846890414303,3310895790362473006,125207003522866154,4373803601406849456,9430291342498087135,2524556101530419722,13955262932235190852,1154528647294488836,16082361278828321537,12344667501667156402,307582539669575083,2612701406037761348,16072808379382617281,12326821732155463440,1013788417238060049,13271539330127473488,8105514916125928112,12324857513809825809,3310709865866531157,773126798752483914,3310167299755642795,3314564521630232811,16074954213212156172,1926046454458025650,2030546096821787438,4336389065150427393,13092065469157617137,12756378732697149205,818171569327790869,2612709365309705028,2489415221102522912,8876028424241848091,1993751788445773299,12754477045938971059,1994019252963859221,12344843432227379978,1963901424349787563,14041942279736931667,12758698919899247035,12804880389744825781,13597175535451713009,1993720361827299770,13919590567474229777,3468970378689123348,15865605619156042463,14775771691009977843,59355210054579727,4336387325437014787,16225675555170902257,4616571397179380146,1946912794607431156,10583214020229452511,2612701406356972276,9020131396217143323,10173052231853255451,16076666556189559009,11821370340707007040,5927372980032221409,2873613358535467602,2585386273407099166,2513325938098185441,2558769520059696209,4837765070428750915,13743039481872786190,10761651687586142622,10634005016086647637,4148821557230735843,1556085144456520595,6221037984279501291,14142186298596200757,4071891944734720434,11039308826587403107,1518027741716715059,16257200781127652670,3311800964919270992,16074875510749868973,15195107836211109074,16140107156500065789,1860794860647092450,2159053032293335550,3328691047913049064,16347853458855235125,3311079088325856787,16002946299144954190,16380528297687339795,16253561292173749744,1799220994867519806,16086314587517743966,16074400479048505314,15194917446551296226,16347853568980301882,16106438948840928049,3310921523920869858,16081487424191982510,18004878923601616098,10029496776397105709,1809867134582912031,4341715421607759352,18420531240533234399,17946351808757828397,16085803297776660013,10588771106035724530,3185437878519803379,17957526129761599711,3311051667313749805,3459668737095644047,3342180430008999774,7160974088351211616,17500710307948608303,13775934386800485130,1600487704454455395,6989639660009897654,3680376936756085091,3823062346531943295,16362390067217689393,2157856762835644866,18387624308949994297,17437381811819699,4482443799858902499,17583142768475243487,7350964780786929725,7020749991184797023,16109672526518673153,4310753194511171298,4568952605716080184,6930588553760546291,3312786421781762783,16097699050093229806,278995029273361728,3474024180540322713,2168015174636753168,1420581593218245099,6116259797447093278,16279173538263224545,4476215412822094776,12699581418788552213,3311519371802595809,13852491985391055281,16127458368912638960,3338540982751920370,16072807231319311327,1242413040361414403,5986373524607079391,17501363209223753998,17731761439508480317,9092188472091963709,18150033256599122405,17947934686184603421,16077619751129424189,6131655148981582578,1431894078201418209,16077591043739213597,4463669621668311075,1548699090548940594,17524336140148139422,5643539328410947645,15254225420369992419,3329271589923697876,16021032165877031903,16423274403166303571,17631927777094591250,574511379088241213,4464401348903034699,13743274312439510418,1432032685387879187,6188855402151432499,16225892467955481374,16083285753143210719,1432109763233419523,4265949822878699100,3517277477806160179,16938440136138105823,16097610431041844449,12762396361389992995,3725336843405700638,11393583548874319150,4465014879742406931,16106385418268620530,4304899275733295411,12817635756855013345,1607000493181709854,3691609251146620734,8061825336298314043,16084009079736829104,216792764941273074,2234875297809030915,4845296299854193422,16074259746629111777,17307379744777311539,5994640680869179612,14918417950458328801,1167286567639048452,10237213077528633150,9177792769598762515,2184493569659826995,4033415010667829729,10740689929488068585,4256439735292184977,13972433860095162649,3357209082546926050,14524639591426267112,9910468058249113234,14051723632326351977,7516575882870862737,10895297758978303563,12696973809830945219,6204946026560008964,2023914386789452572,3737737192678803003,4382026748573790264,16814491695219678236,2023057535785878832,2034733210520372012,14522289167490204435,14092257752753410497,17891476965457773457,14787042569408504333,9913335344902280141,4128455379450640428,2033723582651798300,11300430604499214227,7127424670389952270,7046272944527436137,1627537112169015445,7523279193613578262,10609910722368397358,3179146064649807497,13334613759878403590,12948195370338433939,13085555283530592659,4463563882310645331,4257639294521719715,16097584937083981153,2032213467902798643,10642303041349444534,13070491014265516859,1265759139125072819,1232967132545390230,16255268868141751507,10452451838897757840,4464921914606261838,1421278866889594595,1601983712400427921,10851736345423668795,1217011034001645791,10455497830414018875,37265]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w1,w461,w3,w0,w6,w4,w2],[w241,w14,w1,w3,w0,w6,w4,w2],[w241,w28,w1,w3,w0,w6,w4,w2],[w1,w3,w120,w0,w6,w4,w2],[w14,w1,w3,w39,w6,w4,w2],[w1,w3,w39,w6,w4,w2],[w154,w14,w1,w3,w6,w4,w2],[w1,w3,w0,w6,w147,w4,w2],[w28,w14,w1,w3,w0,w6,w4],[w28,w1,w3,w0,w6,w4,w2],[w14,w1,w3,w0,w6,w4,w56],[w14,w1,w3,w0,w6,w5,w4,w2],[w14,w1,w3,w0,w5,w4,w2],[w65,w14,w1,w3,w0,w4,w2],[w14,w1,w3,w0,w6,w4,w109],[w11,w14,w1,w3,w0,w6,w4],[w14,w1,w3,w0,w6,w4,w40],[w35,w14,w1,w3,w0,w6,w4],[w14,w1,w3,w0,w6,w4,w85],[w80,w14,w1,w3,w0,w6,w4],[w1,w3,w0,w6,w5,w4,w2,w56],[w1,w3,w0,w5,w4,w2,w56],[w65,w1,w3,w0,w4,w2,w56],[w87,w1,w3,w0,w6,w4,w2],[w75,w1,w3,w6,w4,w2],[w149,w1,w3,w0,w6,w4,w2],[w1,w3,w0,w6,w206,w2],[w14,w1,w3,w0,w6,w4,w2],[w1,w3,w59,w0,w6,w4,w2],[w1,w3,w0,w6,w198,w4,w2],[w21,w28,w1,w3,w0,w6,w4],[w21,w1,w3,w0,w6,w5,w4,w2],[w21,w1,w3,w0,w5,w4,w2],[w21,w65,w1,w3,w0,w4,w2],[w21,w11,w1,w3,w0,w6,w4],[w21,w80,w1,w3,w0,w6,w4],[w1,w3,w82,w0,w6,w4,w2],[w1,w3,w0,w6,w146,w4,w2],[w28,w1,w3,w0,w6,w228,w2],[w28,w118,w1,w3,w0,w6,w2],[w118,w1,w3,w0,w6,w2],[w28,w1,w3,w0,w6,w5,w4,w2],[w28,w1,w3,w0,w5,w4,w2],[w65,w28,w1,w3,w0,w4,w2],[w10,w1,w3,w0,w6,w5,w4,w2],[w10,w1,w3,w0,w6,w4,w2],[w1,w3,w0,w6,w5,w13,w4,w2],[w17,w1,w3,w0,w6,w5,w4,w2],[w12,w1,w3,w0,w6,w5,w4,w2],[w12,w1,w3,w0,w6,w4,w2],[w11,w1,w0,w6,w5,w4,w2],[w1,w3,w0,w5,w98,w4,w2],[w1,w3,w0,w6,w5,w205,w4,w2],[w58,w1,w3,w0,w6,w5,w4,w2],[w1,w3,w0,w6,w5,w4,w2,w40],[w35,w1,w3,w0,w6,w5,w4,w2],[w1,w3,w0,w5,w4,w2,w85],[w80,w1,w3,w0,w5,w4,w2],[w1,w3,w0,w6,w9,w5,w2],[w1,w3,w0,w6,w9,w2],[w1,w3,w0,w6,w24,w5,w4,w2],[w1,w3,w0,w6,w24,w4,w2],[w1,w3,w0,w6,w5,w4,w2,w132],[w30,w1,w3,w0,w6,w5,w4,w2],[w86,w1,w3,w0,w6,w5,w4,w2],[w86,w1,w3,w0,w6,w4,w2],[w10,w1,w3,w0,w5,w4,w2],[w1,w3,w0,w5,w13,w4,w2],[w17,w1,w3,w0,w5,w4,w2],[w12,w1,w3,w0,w5,w4,w2],[w11,w1,w0,w5,w4,w2],[w1,w3,w0,w5,w205,w4,w2],[w58,w1,w3,w0,w5,w4,w2],[w1,w3,w0,w5,w4,w2,w40],[w35,w1,w3,w0,w5,w4,w2],[w1,w3,w0,w9,w5,w2],[w1,w3,w0,w24,w5,w4,w2],[w1,w3,w0,w5,w4,w2,w132],[w30,w1,w3,w0,w5,w4,w2],[w86,w1,w3,w0,w5,w4,w2],[w65,w1,w3,w0,w4,w2,w40],[w35,w65,w1,w3,w0,w4,w2],[w218,w1,w3,w0,w6,w4,w2],[w316,w1,w3,w0,w6,w4,w2],[w404,w1,w3,w0,w6,w4,w2],[w1,w251,w3,w0,w6,w4,w2],[w46,w1,w3,w0,w6,w4,w2],[w1,w3,w0,w6,w358,w4,w2],[w1,w3,w0,w6,w203,w2],[w38,w1,w3,w0,w6,w4,w2],[w74,w1,w3,w0,w6,w4,w2],[w67,w1,w3,w0,w6,w4,w2],[w174,w1,w3,w0,w6,w4,w2],[w1,w3,w0,w6,w99,w2],[w1,w93,w3,w0,w6,w4,w2],[w78,w1,w3,w0,w6,w4,w2],[w1,w3,w141,w0,w6,w4,w2],[w1,w3,w0,w6,w200,w4,w2],[w188,w1,w3,w0,w6,w4,w2],[w185,w1,w3,w0,w6,w4,w2],[w183,w1,w3,w0,w6,w4,w2],[w1,w220,w3,w0,w6,w4,w2],[w246,w1,w3,w0,w6,w4,w2],[w1,w3,w337,w0,w6,w4,w2],[w80,w1,w3,w0,w161,w6,w2],[w1,w3,w0,w161,w6,w2],[w1,w3,w0,w6,w4,w554,w2],[w387,w1,w3,w0,w6,w4,w2],[w1,w460,w3,w0,w6,w4,w2],[w458,w1,w3,w0,w6,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 965) (nx := stop_x_7) (decHints stop_P 8233 [1845932561008841282,1152381842588836642,2059003740033273362,9168821709894288019,16963113215442699299,9828566674687713686,461957088262984163,1037346434701399568,7400244732979208808,1612665253192164932,9670936381041481217,17429546494455768582,1954128086427771544,3312427535638340319,4774396902572071326,1301789826654278162,1955215695575929426,9912899841079843703,1018167858675205602,5264190155114209819,3312712102728294978,5179735791290673582,2180356030232150574,17415952114095483378,3314281769739432493,17464482949450668478,4890657550034207805,16976629961429887266,2443517374644059108,2428028309263754356,1967546431910781198,4890700192789952798,2443521940944719427,10511122410036674996,3310147581661024045,16347839065644859402,176328830104680717,3737711858038359007,224655690981029167,4148731910270556976,2507100923396760370,1162509629596574256,6981723894360105491,2745830599697770018,4774627105833362018,17969468497002129634,1985564353374907949,6200964726647985156,12832464959041578530,1307562670242734689,3892801008323150401,5179823752360848175,17502147212841518046,4464248734116623421,16457788434790872148,4465723525712709123,2829350191377827443,4463881086535220723,16429979869527270548,16308980262659964402,1234553912038609328,2382934460580503826,14140724362059051038,10511135591630717919,17417305280859730367,4890809268434887741,3610537671670050303,5136104098409164328,4463632936840400423,2683568225541808645,2495805694350170505,17807816021683397205,4463315767896708157,5931823747801604661,6043582704022512146,9601101920226065909,2829350327640075768,8742577103307938702,16763873323555168862,2428027212553646625,1959658619412361761,5923045066110022067,16295217483371139810,16667295714365219089,4890666265581117233,5631507480598150696,2604327580664209636,8876021070251025438,4768823313603682099,3333195674245653022,14212785251924713026,2427688818737824226,5169609161152980046,2443571331696827252,13106201958882075204,2370052927400450881,2384407793323008523,7081703096968163867,17538722718612120615,6043600103885135661,4839442372287213133,4747742087172998958,4687755873710640942,2586461732626226958,2180098334683936228,2181729333017829906,7608390863737173531,2202793012310712804,3603198229088182500,4821367438966991137,916772738854674462,2329450632471229156,4315604228436992435,1018131421451141168,2442233167707311649,2604257203330097380,3315853695260696846,10242384061394791923,458807524687298627,229738564664036870,3558933365137613283,17325630346356437760,81911430183527997,3474032263581245441,308001734114684931,4901113033636446788,3820483017733037824,3316634712914135584,4890663229001248243,13411969771019346727,11554585868364823076,3963408972977859106,1184459490837341063,9265661399499930231,16069585685431918667,3687432004506880867,11903300845185245490,3617276585346050613,13221920524834246193,3686270920651644477,2536619720362324962,16362442913052768818,1379001875368735504,11934788959547380499,16866845800194645546,1394526072600935920,17518521144816838116,13775934260040933933,11699869437812493192,3042787808140213754,792143027693830954,12839185790665751031,2025721728671003359,3595178988545782751,7196531779265782751,424497464510716990,7196474242861499137,5985299577887081014,11664052636165083984,16357287349165614084,3883426956880696064,3476185443147857392,6476634348022562368,4963483825911963201,4703413936696844574,1301788898457883214,3595031543121240658,4486445680448183067,16410626858726596162,3080196759599853121,16297949937803612394,5442863130310521567,8349662980226592323,4705772545413626400,3547325175552880942,4747641723217618337,17294669072824207966,229967259341191725,3469810139817839827,16446637871023981070,4828706776940602392,1445749159260926782,4890688459571991268,5133525370060153926,2698745802452526066,17520818804396012255,432877894543505213,5085476545765760822,10898134028374704670,11749363869290869394,1238831936428794847,4846176252789513987,12051055635214884611,11664217487496147935,4464117461882691384,4428128827620229063,16085290180975526475,12920181759722077811,4463634179327668781,1026859319090602999,4463324714559069984,1905997992182326023,2899749313489795747,17359734593545261843,16084674229068214908,16084188114481706115,4463809547986305027,11694619039336178311,15814458238183287331,4445679769537969591,17454318507843421151,16290332473486907453,3534823441966512690,3629402594653582641,16418848649706091022,2492529029222118577,2178090968520271655,4946151078337056306,11979340411757014594,10534064522926958308,17380199317350556210,3799227206479366957,8664361031757865444,4908419898097705890,2442095469764289603,4463685294288138800,14916541142067462664,3611398500525401128,3883283969888711647,8369135331792855582,2007248581477473054,4463597782017523192,16116199371346207303,2387229015087655811,1019257316524721119,8194143056948366881,17324829454590945177,3310198985338305053,17528027629995372611,16083228534823219261,3279710155258865011,12804345635461538227,6985084890868033825,2565138753605603763,1378720657557283379,3522398831454148944,16316790458780749347,7269400383876637104,16314736820558520350,6945025751370907122,9088423004279838361,2381884277460771417,7723445633467685665,6782952748844198294,2842861179100344806,16002747522458084302,3685599439768915442,1288607967605636626,5828405851758670494,16345882949097493105,135891107121602833,1018114942263329759,12911292512125084640,320230569829106465,16082387392580923940,2612159124247412883,2679126673717078542,2419522676605200161,2172232697543646990,8102544129418345969,3323806093005521632,7937631843911234527,257795352628719623,2395392269329768584,2428033049378820635,7936255283621999027,2172232697518106401,16757962327842939409,8591428378369909296,81363951201312291,4787412492423191,16150807755803922653,9452476041711712448,401910043235245824,1083326854210796528,4465539818715023562,17293857345185124201,1083695196211804477,38630240188763914,16071539331499442399,13907832716590582419,5445941840662437912,1877721791623860240,6899432170533937147,16806857677488386309,17294367989349007876,18018747275284586541,16139670644965020461,17358066969021713411,16771558956450498365,140156645819850999,11596949218685588447,17271481526318571760,742819084564913665,3101210688052304670,7717549054224675504,2163715832753777408,1010689140111469483,7740280565994532907,1225060728528584176,7758310185636025605,11168945769090512641,17510576996709669632,17717295340547238461,12104017743241275,16117023155204304939,32384958307940771,193702074520347615,12875804133103960107,1012645669613330178,16878918563497304322,1225577598060335360,17510576996709665792,13898120810746411581,45930933778062845,16069024822767698655,15986949439471224995,15110667314436312560,995302142669344781,12961092549955408093,4268831960795574274,15161854470600211952,17732410944553819613,1255165049102949181,17393426238241882134,12961092917040846093,5310834174732689687,16081144667688531044,14024170603948133555,18099387311292690029,6976312012677633757,7411919431182271455,6835582275929824732,17762748942645593821,995525165487871617,17416012512341577949,1950377544833489725,4733919903205237275,13218264271552860689,3310635227283135280,17412006227448279836,6774503806498478653,806961536511881758,8121972664394888987,12907983187777626597,2442617024256547633,2689252588988351259,2166261236171279115,6574717893795242007,13249907912212508785,13105889300348760800,1013433548323820048,1015330909497377759,6944568221903101458,16244686032938734048,1202478767605289990,4931788008162594862,17295831385789963792,13047123700449614909,12816975310318604816,17378315636209291522,809265478482950461,1661290649868087521,1202867787740876977,5121632068716402478,4818589314912815988,2159187115806305776,216951095538947781,3678087074107416843,1014369704450602290,2388281397708108055,2168256588596568353,8159136804621794803,4464013076781610098,1712457681726619756,16324490858937275230,16222293254003105298,4463597935102271008,5412748675753697212,16074687233364193649,1286661363307864227,1474894939319062034,2166814359799337486,2383040661703201083,2162132520254962186,4463654050779381233,11574493200922587141,6582905937087708656,1955154935741027762,2288918345404262917,12760669246320416528,17444048499430519153,367975904254762301,5985653414253637162,16072822413507567841,1237967439974507475,1464200538782507634,1572845963589276193,103603042702713358,16291126994622345502,6567058743122935281,2387718627928187170,17501574972008381937,2157757626939768125,14041966639634584955,9889324346199981589,4463272005909233136,16237131434577616683,1517992482244079194,1644903540425219854,12483408430517589329,4472608505906335280,16076957725847143135,16236568511411073619,13308663704802369110,17303312191424048625,17556121621682642237,581313943811639869,3607966133453009634,17469774627916688936,5845992167392275773,180627886949081426,2388337386164403698,11063564441204112882,12906883199862174211,4463645839874732465,2463725325154198046,9088561061634008031,1302176093804016051,2675452807061541666,4477055363196002597,2310311760030999841,3580391520231162656,17325630346356437760,2171581657283440189,18248007347461948208,238780188603589696,5922481115901063171,2382934533379134321,17553656932187066638,18056020761644078125,12919488115627739709,18103893975200112644,2511659333695298419,4022804221680165347,16077925445928176414,149306197757928675,63632183891410986,1020067630618378894,12689774239597395995,11025019961570615809,16072824681251479072,2386387612694619619,2689248356099755556,16083163992895394078,2342961551651701523,3594498756923556350,10136334190820335664,2310805074146775692,17298459088831647775,16076412369938193981,4463354597585781779,14466136833986790078,15789049418580003848,16419843110784205296,16419860237805043197,12718514974304231175,253291218037836751,16775830309501353612,2251219272066874869,17572766452056829983,5709996721604329970,17572770816000249776,12725936677575179270,433153717364792825,18320079113879961072,18284771983314861552,894818931914346301,16839038437601656304,3665823710234392243,12627519314358548924,1184467437897056301,3246087539496121311,18064201154729735135,5616217381657149245,73428736590393344,16074196851041109215,5616276054796993540,12736754104898552400,18066409686710005958,5616282867033927757,15495202825776193408,13255183322355617269,5617049786931917065,18304000117567254976,1504096728028737613,12370035012347710961,505211324279290544,5616128639335546352,12727522139118559041,397406414703625154,12330340843464105643,8164445607349772094,15570315403261061981,3101314242424425973,13889468421949485116,700577881204703923,15857274737883217346,17387833101942543068,1318983079796297207,12740974484012335281,5616307928588158296,18037565168558219314,9389432535880065613,18288485716647366130,585203733220879133,4463241219581412063,17921253241296646287,600068403789607229,15914838445269615583,36585308268977165,2272924788605002975,10075201044461276664,12740949762530747615,86939484806941448,18026332548787539339,6603017165483418445,17345456413913458002,16096232283427508029,4463663561496812068,8121972717330082453,16515629973708939749,2473406359248625441,54569908854370901,7155642427234779313,15077472605037424752,1202655744249541552,8277810776098147182,12785913642316008209,16216067076875816464,506395145583939057,1249035659617628529,16077412450442309671,801846569426909748,8463074089034178827,2157752752375230741,4463261893417569052,2656966884925366047,1290018388597530395,809252781800099339,12760680238747267339,5616394116004523536,12858182786679192515,1204443598022373600,1504166257727102731,1025678588508261880,3980395779971036961,797712226377326455,1011938873001947617,2453112743972178722,12785915000648043275,5616320929882575024,16101111074976054020,11750530104331546948,3536789453268916001,16304242247968101749,16072820094280158704,2675445238202246724,797766183307849234,16136184107869607694,4252029107015907604,2513327531430387982,797948621107569211,2384389992575185163,2381906692354941202,17430375400794675998,10389229235080612893,4962848376913911569,17572851398489689594,16306964793326063103,17970452838941140191,17658989156470065213,3809814738986452045,2032494626910187027,17369917865637987551,18394072949741179981,16295516525616366925,5616237355726544369,17722754296917652021,17871213487118553165,16331809208865919549,2891903743871345239,6115649842287271822,16317146074555556133,16105120829621277346,12097342934519549764,3666054183229972384,13059860596525245407,17339034991055612464,2646463892283360589,13818133404344033850,13410069539051499533,16084980863694079744,3631394376400765012,744465721847922218,5618983436537901317,6605130034304426933,1905997992182289243,11721235084780581090,16130618273506123534,5619389383603779315,11755322500697682707,11677331525075197731,5618981787077419595,4193476271716948819,2464797761692712370,17429549732577800867,17357705628942001485,3036007663563590973,16286790800420196897,2584928611604806900,5632177803309910020,16298087278715609627,16081827087913377665,503858573075164500,2394593487856119986,16081845628697710135,3612082949508371044,1236204060938547426,7268543892341120530,16222350843169410595,16245012850603532303,4478232990863987634,4762242429738886881,1216629742117196002,17518523034835767826,5926160114097583405,3594539083443089640,1216607515396530718,2455043311435379218,16469140667882398293,16287409211819892225,3472805682111046210,2390884886625095200,16308117275893703713,16149417753032397328,287707138011366193,16864821732184040932,586557890475984416,16332870044783609017,5360410669305078785,11603353874051694852,372146226089754906,1957379678320872100,7117376377575844138,2427476002455642729,5123445228555872658,13450111198785378887,5353128603646761489,17419280684226093282,4464388550617409069,8134250941253392786,2464841028809171570,15812615353622766010,5447415080519561927,15792437420896661938,17517606213682192496,3039959573995758141,2594391913729782386,12898364180369916337,2536152707439280145,5769993137716134686,2535775161712513113,5618769923181376759,16216404475917517206,17737161327339707972,2791138834629240397,16096200904400888852,3561435671972150372,17748107536577225951,6874503024860206677,17646352118420610544,16139825713717928816,4463567243266187474,17493070805214316211,3971103280745403213,640670276693063140,8606099014397939186,8421450933120942402,5616482420588207874,2598936860089668919,17326145178512396612,4485617243292557218,17510508681586990848,16087072539783778877,17513994133331397971,217261588296705613,8606113337624720868,1040666925706845767,2392947906034779103,8001526594151715906,18114286056609882294,3522868394811665709,12732314019048776818,12901457461662989808,4774981227766745888,4909561456122675806,1036636068440628994,7931463208152543747,17573330321389645332,16456421443079620141,1289241244427304465,16087172291948184318,1546106373409960913,16227681062879302116,17302315065061482052,16158433056024333597,951349759937740465,2370288950320643570,8596798245548847134,72425112578421794,18352459254562058975,6171987547520079693,2387721516609303056,5616466216742822948,4674505798741824054,4758336345817095753,16120439111195836964,1361235125733293172,16133949941060952347,1303327368587339218,4486320930823414244,233622815162365467,4675374277832466326,1956045340083614274,2730340431931139295,4909561511259779652,17484084134251721442,16076476558078016797,3737771204991123298,2611564545788066193,16078168489308783870,2381882077144296131,2442089191232643346,15122813642465680190,111796086938657067,12708364232445259803,16222216662970736145,14114002097449745907,18307662579011531306,215630233560028164,1953426777508524260,144590246135469088,1446821032801665329,12682668777953757732,14635575310858328833,3581221263601008192,2345883031847582236,4702350763714993947,1950076368729473326,1459800773500097819,4682932106884235585,3692374458088751134,16069826716046766528,4459753423770947267,11592751485579837488,12804034676404785636,2392848814696373793,12906826880239354178,2543276236964311473,1991068507921507355,2533874793488303071,2441835290432782914,16275730749167903810,3473123049287845410,2171632360995365069,4616530613096018736,3679511539453281334,4616526138761760785,3260025756220204083,7160726835492496178,3612733538042077795,1378720684128091683,3679511539453281088,4845893060408856593,599224095646614034,2363598375091375623,4412947260842582786,3328163552600204082,2536128031710454578,2559701683133424478,2081310906273112862,1233463076696678978,16362388963410989586,2525995671801241125,2171264028580962654,2873616649580287457,2369210475144421601,9574474765525974911,6718798765436841491,2643648646156787937,16222581731101887201,12808837399288091827,2441322365869694500,5412238296021742594,1518205998712626204,1318229840045027873,12961678805559221438,16220847646173187604,2971884382661410979,1247937313231636880,2181116076088288292,1013888914568552417,4774120277158007828,4485895008117367342,16221474245411177441,16543]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 260 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w1,w3,w23,w0,w6,w4,w2],[w7,w1,w3,w0,w6,w4,w2],[w1,w3,w0,w71,w6,w4,w2],[w34,w1,w3,w0,w6,w4,w2],[w1,w3,w0,w6,w15,w4,w2],[w18,w1,w3,w0,w6,w4,w2],[w8,w1,w3,w0,w6,w4,w2],[w8,w1,w3,w0,w6,w2],[w72,w1,w3,w0,w6,w2],[w241,w1,w3,w0,w6,w4,w2],[w14,w1,w3,w0,w6,w4,w2],[w1,w3,w0,w6,w4,w2,w56],[w21,w1,w3,w0,w6,w4,w2],[w28,w1,w3,w0,w6,w4,w2],[w1,w3,w0,w145,w6,w4,w2],[w1,w3,w0,w6,w5,w4,w2],[w1,w3,w0,w5,w4,w2],[w65,w1,w3,w0,w4,w2],[w1,w3,w0,w6,w4,w2,w109],[w11,w1,w3,w0,w6,w4,w2],[w1,w3,w0,w6,w98,w4,w2],[w410,w1,w3,w0,w6,w4,w2],[w1,w3,w0,w6,w4,w2,w40],[w35,w1,w3,w0,w6,w4,w2],[w1,w3,w0,w6,w4,w2,w85],[w80,w1,w3,w0,w6,w4,w2],[w1,w3,w0,w6,w550,w4,w2],[w383,w1,w3,w0,w6,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 260) (nx := stop_x_8) (decHints stop_P 1867 [2445651314933178012,6258630548350090079,18388075216105265935,12686615750855400451,15039427012146166224,9175225658852951769,6796282960662939349,2256318764857949727,4542764195033124340,17344557381896818867,15050868957669090801,15040280094425488987,15695245694571693561,15514872082816694984,5693379926583827144,6868004823280651768,12747947883825498111,7203737100739348208,16077389840648818863,11282908704385400288,9154585062961934158,13038166160084357306,8038208422436775152,795737396133699154,9172757167648607133,1137151618637041147,16190973468139786481,13039831600635234754,12631484176226545419,810851750785380530,13389405998243502548,14542324174685854160,17358784768884986038,7837663438459109405,1039276973913196229,6850240082473305796,14100608376095071817,7803317476925683398,6875966135438453774,13110176489314248393,14324211978346291423,17703533538868938484,7790745079226896144,5479707527590157614,4663863390252349759,14543221376193840139,5286963115090899430,13254546031945685854,1363118574682248303,432151946865262159,16117446392887056943,2267274107079541265,16553612929262012851,1291072390171392433,13170899203662110475,18071479926635041253,12635726905131052113,6176041869963556281,12318013351286650293,16551678312080088564,18207848757631969985,13875321182354886595,12416981353154532342,17973685085697019483,12032966479809974034,11461082343653711787,12748218432406429055,12661576297925523701,18071469396453358334,13154921183437565013,8714780130644069370,13971606796766026737,1639710558294650457,1519309764413905675,16221502078077637646,17056009136288949681,2187347534533484524,6570283143030564117,15212583281483912494,3593614877982318929,14847799589950578462,10368682384198237973,2157578122589762995,5860381442546196260,2158831037997990367,6598932294325368180,6569610168629287697,18328928472668681151,6562014516382600966,2158841929519980318,17779948485009466661,12794253638420782864,1539768225791831056,6133323117795333877,17502418746967200229,71591125909792029,16551262022875291227,2154675904954244689,16099393349795258415,15111017067637918289,3395086426507162073,15102009193845338545,16000722261888672497,10369522435581309170,17982945741128987060,5715594895224206365,16079837779855351054,9408736441736294497,17589903397419217949,6205380726120051824,17590439038847844164,2108842987381445733,5706593642603319546,2025516051470726911,10321774609037182143,12277339895029706313,3336826599507369459,11371110092398464581,16495590445706638564,4696777643657151922,3334147026732409311,1027227393770680799,16454761342069345861,1945325932115154000,16135340486401662538,17502373931510776385,2158475326741821213,17051137015910709847,13961667694936453860,2674379826783006286,4691996701124817375,8205307124236295966,16109689619216724442,17421926640163052401,284297551676382487,13983101025861445967,18172551282684473115,2124558082692953117,17600704450069938735,1958909566191321613,4733798062607641791,3335280703113535711,4742805261938440475,16432278520826057172,4746601974805237938,16520703434717142612,12746413237070011982,5900874766014633024,6563626157450817374,6582949794074976014,16082914743076094431,17683416898856088705,7052362267167642653,6583011765305941497,1034552609536826197,17371990908219195871,13326466122718975211,6560883626612214001,16095726389608701710,16076990378625880209,17695169896513487761,17225688812491236652,4394826561739603279,8006932028431438303,17806658371125124607,2157423025049678821,14919051577823005641,17430606170579398837,6098400811140747240,16509733707655830302,1819219989565138353,7052509412538457589,716598305658183163,10338843205929605617,5314038539340346678,18327576663510404910,16545734533585392642,15917265840665996865,16114511812836852465,15063166643382541217,12804524416661829041,18410463536914091605,17424960857593682699,9358284664185242851,810842431743675639,2108842541576363604,4701963066469822949,12779829138393291550,13295153158442336741,4748396292282335461,12996137579763227454,6072330382156382693,10254994380394851909,6792911870342050020,2184617341213360613,4991591354870944228,12818685182747755237,11326061258762830832,1127058728069073649,16453371222835532017,15196317165854268914,17368678469037952793,5828874957119097616,16271023669559107060,16436764194069229121,16452822746340266226,17358063863624651856,5828884001935608605,1028422585020183524,11889255673625658693,1278938667373155339,1464196617728895985,17950781381246453748,810941575295791371,1111898595017742052,3340296853747478433,16081868694328030143,6565765235543525297,3334121972583944027,12978911244542652895,4984998476478365253,17427437280224550158,15766861630070977333,1027121861257997553,15789046027901017691,15050784650814414683,14335773113387722491,2158429706609565275,9358298997439143303,6576858356040132030,1027917696468731316,1459481107690271835,2157781802501086811,5896410181882155276,5022739901837206852,3334163549450748945,1028426301354368603,2157475275473240293,16451900316916442140,4991214403890766928,16507133385894913294,2185853160485379649,284388]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 28 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w1,w3,w0,w6,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 28) (nx := stop_x_9) (decHints stop_P 64 [18113369520218247068,2282393703784684882,3400233056007590140,3602069855583273983,3411469888093769629,14051476698839042504,5736855822942575705,2278029823103912406,1007331045151341012,4898442222960880688,3462697669582782239]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 12292725372018032657
def wit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [11, 5]⟩, ⟨.not, [2]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [14, 7]⟩, ⟨.and, [12, 10]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 32) (p2 := 36) (p3 := 37) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127266__k13

theorem PEqualNP.Outside.V_meta_127266__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12292725372018032657 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12292725372018032657 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127266__k13.upper, PEqualNP.Outside.V_meta_127266__k13.lower⟩
