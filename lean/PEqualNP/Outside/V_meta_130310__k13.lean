import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_130310__k13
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
def WT : Nat := 0xfffffffffa00fa00ffffffffeeeeeeeeffffffff32fa32faffffffff00cc00ccffffffff00aa00aaffffffccffffffccffffff30ffffff30ffff5500ffff5500ffff3333f0f03030ffff3333ccccccccffff3333aa002200ffff333355001100ffff333344444444ffff33330a0a0202ffff332233223322ffff3030ffff3030ffff00ccffff00ccffff0000fffffafaffff0000ffffeeaaffff0000ffffbbaaffff0000ffffaeaeffff0000aaaaaaaaffff000044444444fffcfffcfffcfffcfffcffccfffcffccfffaf0f0fffaf0f0fff3fff0fff3fff0fff0ffaafff0ffaafff0f0f0fff0f0f0fff0f000fff0f000ffcfff00ffcfff00ffccffccff88ff88ffccffccff44ff44ffccffccccccccccffccffccaa88aa88ffccffcc55445544ffccffcc33003300ffcc330077443300ffcc0000ffcc0000ffaba8a8ffaba8a8ffaaffaacc88cc88ffaaffaa33223322ffa0ffa0ffa0ffa0ff88ff8888888888ff88ff00ff88ff88ff0fff0cff0fff0cff0fcc0cff0fcc0cff04ff04ff04ff04ff00ffccff00ffccff00ffaaff00ffaaff00ff00ffeeffeeff00ff00ffccffccff00cc00ff00cc00ff00330055001100ff000000ff00ff00fcfcfcfcf8f8f8f8fcfcfcfcf4f4f4f4fcfcfcfca8a8a8a8fcfcfcccfcfcfcccfcfc3030fcfc7474fcfc000054540000fcf8fcf8fcf8fcf8fcccfcfcfcccfcfcfcccfcccfcccfcccfca8fca8fca8fca8fc0cfc0cfc0cfc0cfbaafbaaf300f300fb88fb88fb88fb88fafafafafa00fa00fafafafa00fa00fafafaaaaafafaaaaafaaafaaafa00fa00fa88fa88fa88fa88fa00fa00fafafafaf8f8f0f0f8f8f8f8f800f800f800f800f4f4f4f4fcfcfcfcf3f3f3f3a2a2a2a2f2f2fafaf2f2f2f2f0fff0fcf0fff0fcf0fcf0fcf0fcf0fcf0f0fffffafafafaf0f0fffff0f0f0f0f0f0fffaf0f0fffaf0f0fff0f0f0fff0f0f0fcfcfafafefef0f0f0f010101010f0f0f0f000000000f0a0ffaaf0a0ffaaf050f050f050f050f000fc00fa00fe00f000f0f0f000f0f0eeeeeeeeeeaaeeaaeeeeeeeeee00ee00eeeeeeee22222222eeeeaaaa44444444eecceeccaa00aa00eecc0000eecceecceeaaffffeeaaeeaaeeaaeeaaeeeeeeeeeeaaeeaacc00cc00eeaa0000eeaaeeaaee00ee00eeeeeeeee0e0e0e0e0e0e0e0ddddddddccccccccddccddcc55005500ddcc0000ddccddccdd88dd88dd88dd88dcdc5050dcdcdcdcdcdc0000fefefefed8d8d8d8d8d8d8d8d0d05050d0d0d0d0cfcfcfcfcccccccccfcfcf00cfcfcf00cfcfcccccfcfcccccfcf0000cfcf0000cececece0a0a0a0acece0000cececececd05cd0500000000ccffccffccccccccccffccff88aa88aaccffccfcccffccfcccffccccccffccccccfcccfc88f888f8ccee0000cceecceeccccffffeeeeeeeeccccccccffccffccccccccccfcfcfcfcccccccccc0c0c0c0cccccccc88008800cccccccc44004400cccccccc0c0c0c0ccccccccc08080808cccc0000fcfcfcfccccc0000cc000000cccc000088880000cccc000044440000cccc000004040000cc88cc8888888888cc44cc4444444444cc04cc0404040404cc00ff00cc00ff00cc00cc00eeaaeeaac0c0c0c0ccccccccbbbbbbbbeeeeeeeebbbbbbbbbbaabbaabbbbbbbbbababababbbbbbbb44444444bbbbbb00bbbbbb00bbaaffaabbaabbaabbaaffaa33003300bbaa3322bbaa3322bbaa0000bbaabbaabb44bb44bb44bb44bb00bb0033003300bafafafabafabafabafabafa32f232f2babafafababababaafafafafaaaaaaaaafafaaaaafafaaaaafaf0000afaf0000afaaafaaafaaafaaaeaeffffaeaeaeaeaeaeaeae0c0c0c0caaffaafaaaffaafaaaffaaaaaaffaaaaaaff0000aaff0000aafaaafa00fa00faaaaaeeeeeeeeeeeeaaaaaaaaffaaffaaaaaaaaaaa0a0a0a0aaaaaaaa00aa00aaaaaa222222222222aaaa0000aaaa0000aa22aa22aa22aa22aa00aa00aaaaaaaaa8a8fcfca8a8fcfca8a80000a8a8a8a8a0f0a0f0a0f0a0f0a0a0a0a0aaaaaaaa99999999000000008f8f8f8f888888888c8c8c8c888888888c8c00008c8c8c8c88ff88ff8888888888fa88fa88fa88fa88cc88cc8888888888aa000088aa88aa88888888aaaaaaaa8888000088888888770777077700770077047704770477047700ff00770077007070f0f070707070555555555050505055555555500050005555550055555500554455444444444455445500554455445500ddcc5500ddcc55005500ddccddcc54545454fcfcfcfc5454505054545454545054505450545050f050f050f050f04f4f4f4f444444444c4c4c4c44444444454545454444444444fe44fe44fe44fe44cc44cc444444444488448844884488445544554444444444554454445544544444ff444444ff4444444444ff44ff4444444444cc44cc444444444455445544444444444c4c4c4c4444444444cc44cc444444444400440044440000eeeeeeee440044004444444440404040c8c8c8c840404040444444443f003f003f003f0033ff33ff22aa22aa33f300f033f300f03333ffff222222223333ffff02020a0a33333333303030303330fff03330fff033223322bbaabbaa3300ffccbbaabbaa3300ff00bbaabbaa33003300bb00bb00330033007700770032fafafa32fa32fa3272327232723272313031303130313030ff303030ff303030f030f032fa32fa3030fcfc7474fcfc30303030707070702a2a2a2a2a2a2a2a232322222323222222ff22ff2222222222332232223322322222ffff222222222222aaaa2222222211111111444444440f0f0ff00f0f0ff00f0c0f0c0f040f040f030f000f030f000f00f0000f00f00005ff05ff00000000050405040504050404040404cccccccc04040404cc04cc0400ff00ff00aa00aa00ff00fc00ff00fc00ff00fa00ff00fa00ff003000ff003000fa00fafafafafa00f300f000f300f000cccccc00cccccc00550050005500500054fcfc0054fcfc00440044444444440033003000330030000f000c000f000c000c00cc000c00cc000a00aa000a00aa0000ffff0000cccc0000ffff000054540000ffff000033000000ffff000032fa0000fcfc000054540000cececececece0000cceecceeccee0000cccceeeeeeee0000cccccc00cc000000cccc0000eeee0000cccc0000cc000000cccc000004040000aeae0000aeae00000f0a00000f0a00000000ffccffcc00000000f0f0f0f000000000cceeccee0000000022222222ffffffff54545454ffffffff50505050ffffffff00fa00fafffffafafffffafaffff5050ffff5050ffff333333003300ffff00fcffff00fcffff0000ffffeeeeffccff00ffccffccffccff00ffccff00ffafffafaaaaaaaaffaaf0a0ffaaf0a0ff44ff4444444444ff33ff00ff33ff00ff30ff30ff30ff30ff0ff000ff0ff000ff0cff00ff0cff0cff05ff0500000000ff030000ff030000ff00ffffff00ff00ff00fffcff00fffcff00fff0ff00fff0ff00ff00aa00aa00ff00ff0033003300fefefefe44444444fcfcf0f0fcfcf0f0fcfcccccfcfcccccfcfca8a8fcfca8a8fcfc000054545454fb00fb00fb00fb00f5f5f0f0f5f5f0f0f4f0f4f0f4f0f4f0f0f0f0f0fcfcfcfcf0c0f000f0c0f0c0eeeeeeeecccccccceeee000044444444eeaaaaaaeeaaeeaaee44ee44ee44ee44ececececececececeaeaeaeaeaeaeaeadcdcdcdcfefefefedc50dc50dc50dc50ccff0000ccff0000ccfcccfcccfcccfcccccccfcccccccfcccccccccaaaaaaaacccccccc00cc00cccc00cc00ccccccccc4c0c4c0c4c0c4c0c0c0ccccc0c0ccccc0c00000c0c0c0c0bbbbbbbb88888888bbaaffffbbaabbaabafabafabafabafababababababababab0b0b0b0b0b0b0b0afafafaf00000000aeaeaeae04040404aeaeaeae00000000aeaeaaaaaeaeaeaeaeae0000aeaeaeaeabababab00000000aaffaaffaaaaaaaa8c8c8c8c8c8c8c8c7474747474747474720072007200720066666666000000005555545455555454555550505555505055505550555055505454ffff5454545454540000545454544c4c4c4c4c4c4c4c3333330033333300333332323333323233303330333033303322ffff3322332232323232babababa30f0f0f030f030f03030f0f0303030300f0f0f0f0a0a0a0a0f0f0a0a0f0f0a0a0f0f04040f0f04040f0c0f000f0c0f0c040404048c8c8c8c00ff005000ff005000fc000000fc000000cc00cccccccccc00720072007200720044004400440044000f00f0000f00f00000ccccff00ffcc0000ccccfafafefe0000cccc00008888000000fc000000fc000000f0000000f000000000aeaeaeae00000000aaaaeeeeffffffffffff0000ffffffffcc00cc00fffffcfcfffffcfcffff2222ffff2222ffff111100000000ffff000055550000fffcff00fffcff00fff00000fff00000ff0fff0fff00ff00ff0f0000ff0f0000fcfcfc00fcfcfc00fcf0f0f0fcf0fcf0fc00fcfcfc00fcfcfafafafa32323232fa32fa32fa32fa32f3f3f0f0f3f3f0f0f300ff00f300f300f0c0f0c0f0c0f0c0f000f000ff00ff00eecceecceecceeccddccddccddccddcccccc0000cccc4444bbbbbbbbaaaaaaaabbbbaaaabbbbaaaababababa32323232aa88aa88aa88aa88a2a2a2a2a2a2a2a288aa88aa88aa88aa774477447744774455aa55aa55aa55aa55555555aaaaaaaa44ff44ff4444444444444444000000004400440044004400333330303333303032323232fafafafa22aa22aa22aa22aa0f0f0f0f000000000f0f0c0c0f0f0c0c0f0a0f0a0f0a0f0a00ff00cc00ff00cc00ff005400ff005400cc000000cc00cc0000fff00000fff00000eeee000000000000cccc8888cccc00000000ffaaffaaffffffffaa00aa00ffffffff0c0c0c0cffffffff0a0a0a0affff5454ffff5454ffaa0000ffaa0000fcfcf0f0fcfcfcfcfafafafaf0f0f0f0fafa0000fafa0000fac8fac8fac8fac8f5f0f5f0f5f0f5f0f0f0f000f0f0f000eeaaeeaa00000000d0d0d0d0d0d0d0d0ccffccff00000000ccccfcfcccccfcfccc000000cc00cc00c4c4c4c4c4c4c4c4bbaabbaa00000000bb88bb88bb88bb88abab0000abab0000aafaaafaaafaaafaaaaaaaaa8888888888888888cccccccc555555554444444433332222333322223300ff00330033000f040f040f040f040c0c00000c0c0c0c00000000eeaaeeaa00000000bbaabbaa0000000088888888fffffffff0f0f0f0ffffaaaaffffaaaaffff3333ff003300ffff00f0ffff00f0ffcc0000ffccffccffaaffaaaaaaaaaaff44ff44ff44ff44eeeeaaaaeeeeeeeedcdcdcdcdcdcdcdccececececececececceecceecceecceecccccccc04040404ccc0ccc0ccc0ccc0bbbbbbbbbb00bb00bbbb0000bbbb0000aaeeaaeeaaeeaaeeaaaaffffaaaaaaaaaaaa0000aaaaaaaaa0a0a0a0a0a0a0a08c8c8c8c0404040488cc88cc88cc88cc55005500ff00ff0044cc44cc44cc44cc33cc33cc33cc33cc33333333cccccccc040404040404040400aa00aaaaaaaaaa0050005000fa00fa0000ccccaaaaaaaa0000aaaa0000aaaa00000000fcfcfcfcffffffff55005500ffffffff22222222ffaaffaaff00ff00ffaaffaa55005500ff000000ff000000cccc0000eeeeeeeeaaaaeeeeaaaaeeeeaaaa2222aaaa2222707070707070707050005000fa00fa0033333333330033000f0ff0f00f0ff0f004cc04cc04cc04cc0000fafa0000fafa0000000044444444faaafaaafaaafaaaf4f4f4f4f4f4f4f4f0f00000f0f00000bbaabbaa33003300aaaaaaaaeeeeeeee555500005555000030f030f030f030f00000cccc888888880000cccc00004444ff00ff0000000000ff00f000ff00f000fefafefafefafefafaf0faf0faf0faf0f0faf0faf0faf0facccc000044444444c0c0c0c0c0c0c0c0bb00bb00bb00bb0044444444eeeeeeee44440000444444443333ffff0000000033333333222222223333333300000000000f0000000f0000fffffff0fffffff0ff0fff00ff0fff00f0fff0f0f0fff0f0cc44cc44cc44cc447272727272727272554455445544554433330000333300003232ffff323232320000ffff0000aaaa0000eeee0000eeeeff00ff00ffaaffaaff00ff0055005500f000f000f000f000aaaaaaaaaa00aa00555555555500550033003300bbaabbaa0c0c0c0caeaeaeae0000ff000000ff0000000000ff00ff000a0a0a0a0a0a0a0a00fc00fc00fc00fccccccccccc00cc00332233223322332200f000f000fa00fa0000ffffaaaaaaaa0000ffaa0000ffaa0000f0f00000f0f0ffff0000ffffccccfafafafa00000000eeeeeeeeaaaaaaaa3030303030303030ffffffffccccccccffffccccffffccccff0cff0cff0cff0cfcfcfcfc54545454f2f2f2f2f2f2f2f2eeeeeeee444444443300ffff33003300fcfc0000fcfcfcfcf0f0f0f050505050aa00aa00aa00aa0000ff00ff0000000000aa00aa00aa00aaffffffff88888888ffffffff33003300cc04cc04cc04cc04f000f000fa00fa0000000000fafafafaffffffffff00ff00ffff3333aaaa2222bbbbbbbb00000000fff0ff00fff0ff00fcfc0000fcfc0000fafafafa50505050770077007700770044444444cccccccc22222222aaaaaaaa0f0c0f0c0f0c0f0cffffffff44444444eeeeeeee00000000cccccccceeeeeeeecc88cc88cc88cc88aaaaaaaa222222226666666666666666ffff0000ffffaaaa0000cccc00000000ff88ff88ff88ff88eeee0000eeeeeeeea8a8a8a8a8a8a8a800f000f000f000f00000cccccccccccc22222222222222220f0f0f000f0f0f0000cc00cc00cc00cc0000fcfc0000fcfc0000ccccaaaaeeeecccc0000cccc0000555555550000000032fa32fa32fa32fa0f000f000f000f0000000000eeeeeeeef8f8f8f8f8f8f8f8f300f300f300f300bbaabbaabbaabbaa50505050fafafafa0f0f00000f0f0000ffccffccffccffccfcf0fcf0fcf0fcf000ff000000ff0000ffff000000000000f0f0f0f0fafafafaeeaaeeaaeeaaeeaaffffff00ffffff00cccccccc88888888fff0fff0fff0fff00c0c0c0c0c0c0c0c00ff00f000ff00f05454545454545454c8c8c8c8c8c8c8c8aeaeaeaeaeaeaeaecc00cc00cc00cc00ffff333300000000fffff0f0fffff0f03232323232323232cccccccc4444444400000000ccccccccffaaffaaffaaffaa5500550055005500cccccccc0000000033003300330033008888888888888888ffffffffaaaaaaaa00fa00fa00fa00faeeeeeeeeeeeeeeee5050505050505050fa00fa00fa00fa00aaaaaaaa00000000fcfcfcfcfcfcfcfc0000cccc0000cccc4444444444444444cccc0000cccccccc00000000aaaaaaaa0000ffff00000000fafafafafafafafaffff0000ffff0000ffffffff00000000f0f0f0f0f0f0f0f0ff00ff00ff00ff00ccccccccccccccccaaaaaaaaaaaaaaaa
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
def s0_d_2 := dS 88 [0xa9b0d03891335b133d4e13317fd3361d781329033079336dd03308fd3307ed1301f3d30118d30160d3b88833]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s0_P 0 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 15 = s0_d_2.length := by decide +kernel
def s0_d_3 := dS 75 [0xb0d0134a90134013484013d13478013461d013401364c5d01342801342b0134018834b80134]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 15) (nx := s0_x_2) (dH s0_P 0 18 [0x2ddddd1ddddddddd0d]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 12 = s0_d_3.length := by decide +kernel
def s0_d_4 := dS 4 [0x133]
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
def s1_d_1 := dS 10 [0x7fd3207ed2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s1_P 0 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := by decide +kernel
def s1_d_2 := dS 22 [0xb0d033013d332803308833]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (dH s1_P 0 2 [0xdd]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := by decide +kernel
def s1_d_3 := dS 4 [0x133]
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
def s2_d_1 := dS 10 [0x66d3219de2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s2_P 0 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := by decide +kernel
def s2_d_2 := dS 21 [0x78133c5d1332b13318833]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (dH s2_P 0 2 [0xdd]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := by decide +kernel
def s2_d_3 := dS 4 [0x133]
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
def s3_d_2 := dS 4 [0x133]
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
def s4_d_1 := dS 10 [0x56d32160d2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s4_P 0 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := by decide +kernel
def s4_d_2 := dS 20 [0x61d13313632b13318833]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (dH s4_P 0 2 [0xdd]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := by decide +kernel
def s4_d_3 := dS 4 [0x133]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (dH s4_P 0 4 [0xdddd]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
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
def s5_d_2 := dS 4 [0x133]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s5_P 0 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 13599952493558414524
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,16,32,128]
def s6_QM : List Nat := [1,2,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_1 := dS 10 [0x6dd3274d12]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s6_P 0 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := by decide +kernel
def s6_d_2 := dS 21 [0x78133c5d13328133b8133]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (dH s6_P 0 2 [0xdd]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := by decide +kernel
def s6_d_3 := dS 4 [0x133]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (dH s6_P 0 4 [0xdddd]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 110339874523447688
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (1085102592571150095,5,[0,1,3],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(1085102592571150095,5,[0,1,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,128,256]
def s7_QM : List Nat := [1,2,4,16,32,64,512,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 8191 3 13 8192 67117057 549755813887 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_5 := dS 5 [0x1324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s7_P 1 1 [0xeee]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 202102117111825102
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
def s8_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,64,128,512]
def s8_QM : List Nat := [1,16,32,256,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3 := dS 5 [0x1324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s8_P 1 1 [0x0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 209983536720642794
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,5,6,7,9],[0,2,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,32,64,128,512]
def s9_QM : List Nat := [1,4,16,256,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 1023 6 10 1024 1127000493261825 1152921504606846975 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_4 := dS 5 [0x1324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s9_P 0 0 []) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 272471935047697352
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,6,7,8,9],[0,1,2,4,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,64,128,256,512]
def s10_QM : List Nat := [1,2,4,16,32,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_5 := dS 5 [0x1324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s10_P 1 1 [0xeee]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 623758066183571624
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,32,128,2048]
def s11_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 4095 4 12 4096 68736258049 281474976710655 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 := dS 5 [0x1324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s11_P 0 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 628261734531467448
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceD := [(71777214294589695,3,[0,2,1],false),(12297829382473034410,3,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,16,32,128,2048]
def s12_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1]]
def s12_d_3 := dS 12 [0x4b0134b81324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s12_P 2 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 2 = s12_d_3.length := by decide +kernel
def s12_d_4 := dS 5 [0x1324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 2) (nx := s12_x_3) (dH s12_P 2 4 [0xd01d]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 772379121664133816
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s13_B s5_B s5_L (by decide +kernel)
def s13_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(12297829382473034410,4,[1,2,3],false),(71777214294589695,3,[0,2,1],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(1,0,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,4,5,7,9,11],[0,1,2,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,16,32,128,512,2048]
def s13_QM : List Nat := [1,2,4,64,256,1024,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[1,0,2,3,5]]
def s13_d_3 := dS 15 [0x4b033a43ad323a4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s13_P 4 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 2 = s13_d_3.length := by decide +kernel
def s13_d_4 := dS 20 [0x4b013250132b950323a4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 2) (nx := s13_x_3) (dH s13_P 4 9 [0x411d23d32]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 3 = s13_d_4.length := by decide +kernel
def s13_d_5 := dS 5 [0x1324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 3) (nx := s13_x_4) (dH s13_P 4 11 [0x2dd20e1d3e19e0]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 3386195639074172670
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s14_B s3_B s3_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(18374966859414961920,3,[0,1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192]
def s14_QM : List Nat := [1,256,4096,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1]]
def s14_d_3 := dS 13 [0x1d1d34188324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s14_P 2 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 2 = s14_d_3.length := by decide +kernel
def s14_d_4 := dS 5 [0x1324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 2) (nx := s14_x_3) (dH s14_P 2 4 [0x1d0d]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 9849522676848167088
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s15_B s3_B s3_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(17361641481138401520,3,[3,1,0],true)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [16,32,128,2048,32768]
def s15_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1]]
def s15_d_3 := dS 12 [0x4b0124b81324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s15_P 2 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 2 = s15_d_3.length := by decide +kernel
def s15_d_4 := dS 5 [0x1324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 2) (nx := s15_x_3) (dH s15_P 2 4 [0xd10d]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 9870352142957185274
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s16_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 := dS 5 [0x1324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s16_P 0 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 9998143732328729280
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,3,[1,3,2],false) := mkSlice (w := 1) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s17_B s5_B s5_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,3,[1,3,2],false),(14757395258967641292,3,[0,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[6,7,9,11,15],[0,1,2,3,4,5,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [64,128,512,2048,32768]
def s17_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,8192,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1]]
def s17_d_3 := dS 14 [0x13d32410d1324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s17_P 2 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 2 = s17_d_3.length := by decide +kernel
def s17_d_4 := dS 5 [0x1324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 2) (nx := s17_x_3) (dH s17_P 2 4 [0x1d0d]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 10002647400676625104
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (3689348814741910323,5,[3,0,2],false) := mkSlice (w := 0) s18_B s0_B s0_L (by decide +kernel)
def s18_Z : List SliceD := [(3689348814741910323,5,[3,0,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[4,6,7,9,11,15],[0,1,2,3,5,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [16,64,128,512,2048,32768]
def s18_QM : List Nat := [1,2,4,8,32,256,1024,4096,8192,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_5 := dS 5 [0x1324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s18_P 1 1 [0xcee]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 10083713430938749936
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s19_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s19_B s3_B s3_L (by decide +kernel)
def s19_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false),(12297829382473034410,4,[1,2,3],false),(14757395258967641292,3,[0,2,3],false),(18374966859414961920,3,[2,1,0],true)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(1,[(0,0,2)]),(0,[(0,1,2),(1,0,3)]),(1,[(0,0,2),(2,1,3)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[4,5,6,7,8,9,11,15],[0,1,2,3,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [16,32,64,128,256,512,2048,32768]
def s19_QM : List Nat := [1,2,4,8,1024,4096,8192,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 10 10 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,2,3,1,6,7,8,9,4,5]]
def s19_d_2 := dS 13 [0xa3d2823b82a23]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_2 : LevelN true s19_T 2 s19_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s19_P 10 2 [0x76]) s19_cfg (LevelN_nil true s19_T 1) rfl rfl (by decide +kernel)
def s19_x_2 := toC16 s19_d_2
theorem s19_n_2 : 2 = s19_d_2.length := by decide +kernel
def s19_d_3 := dS 28 [0xa3d059240592a24a3d0124012a24]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 2) (nx := s19_x_2) (dH s19_P 10 4 [0x76dd]) s19_cfg s19_l_2 s19_n_2 rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 4 = s19_d_3.length := by decide +kernel
def s19_d_4 := dS 49 [0xaa0132501d1d325c803240593240591325a901325013d1325]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 4) (nx := s19_x_3) (dH s19_P 10 19 [0xe22e1dd22541dd543098]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 7 = s19_d_4.length := by decide +kernel
def s19_d_5 := dS 5 [0x1324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 7) (nx := s19_x_4) (dH s19_P 10 20 [0xd22dd122dd1d1d31e03e33e]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 12320910682756000508
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s20_B s5_B s5_L (by decide +kernel)
def s20_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,8,16,32,64,128,512,2048,8192,32768]
def s20_QM : List Nat := [1,2,256,1024,4096,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_3 := dS 5 [0x1324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s20_P 1 1 [0x0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 12465028069888666876
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s21_B s3_B s3_L (by decide +kernel)
def s21_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192,32768]
def s21_QM : List Nat := [1,2,256,512,4096,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 := dS 5 [0x1324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s21_P 1 1 [0x0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 12605767705760411376
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s22_B s2_B s2_L (by decide +kernel)
def s22_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[4,5,6,7,9,10,11,13,15],[0,1,2,3,8,12,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [16,32,64,128,512,1024,2048,8192,32768]
def s22_QM : List Nat := [1,2,4,8,256,4096,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 := dS 5 [0x1324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s22_P 1 1 [0x6e]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 12681204150587666428
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s23_B s6_B s6_L (by decide +kernel)
def s23_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,4,5,6,7,8,9,10,11,13,15],[0,1,12,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,8,16,32,64,128,256,512,1024,2048,8192,32768]
def s23_QM : List Nat := [1,2,4096,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 15 12 4 16 18764998447377 281474976710655 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 := dS 5 [0x1324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s23_P 1 1 [0x6e]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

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
def s24_d_3 := dS 5 [0x1324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s24_P 0 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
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
def s25_d_3 := dS 5 [0x1324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s25_P 0 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 3369625182795944
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (71777214294589695,6,[0,1,4,2],false) := mkSlice (w := 0) s26_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (1085102592571150095,5,[0,1,4,3],false) := mkSlice (w := 0) s26_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s26_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (1229782938247303441,5,[2,3,4],false) := mkSlice (w := 0) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (281470681808895,4,[2,0,1,3],false) := mkSlice (w := 0) s26_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (14355442858917939,4,[0,4,2],false) := mkSlice (w := 0) s26_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s26_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_8 : SliceProp true s26_R s26_T (4222189076152335,3,[0,4,1],false) := mkSlice (w := 0) s26_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_9 : SliceProp true s26_R s26_T (723401728380766730,3,[1,4,3],false) := mkSlice (w := 1) s26_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_10 : SliceProp true s26_R s26_T (6148914691236517205,6,[2,3,1,4],false) := mkSlice (w := 0) s26_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_11 : SliceProp true s26_R s26_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s26_B s10_B s10_L (by decide +kernel)
def s26_Z : List SliceD := [(71777214294589695,6,[0,1,4,2],false),(1085102592571150095,5,[0,1,4,3],false),(14757395258967641292,5,[0,2,3,4],false),(1229782938247303441,5,[2,3,4],false),(281470681808895,4,[2,0,1,3],false),(14355442858917939,4,[0,4,2],false),(47851476196393130,4,[1,2,4],false),(2459565876494606882,4,[2,3,4],false),(4222189076152335,3,[0,4,1],false),(723401728380766730,3,[1,4,3],false),(6148914691236517205,6,[2,3,1,4],false),(3689348814741910323,6,[0,2,3,4],false)]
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
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(0,[(1,1,3)]),(10,[(1,0,1)]),(10,[(2,0,1)]),(11,[(0,1,3)]),(10,[(0,0,3)]),(11,[(1,1,3)]),(3,[(1,0,2)]),(0,[(1,2,3)]),(11,[(2,1,3)]),(10,[(2,0,3)]),(10,[(3,0,3)]),(11,[(3,1,3)]),(0,[(2,2,3)]),(3,[(3,0,2)]),(10,[(1,1,3)]),(10,[(3,1,3)]),(6,[(1,0,1)]),(10,[(3,0,1)]),(3,[(3,1,2)]),(1,[(2,2,3)]),(10,[(2,1,3)]),(0,[(1,1,3),(0,0,4)]),(1,[(0,0,1)]),(0,[(2,2,3),(1,1,3)]),(10,[(1,0,2),(3,1,4)]),(10,[(1,0,2),(0,3,4)]),(3,[(2,0,1)]),(3,[(0,0,2)]),(10,[(1,0,3),(0,1,4)]),(10,[(1,0,3),(3,1,4)]),(11,[(1,1,3),(3,2,4)]),(3,[(2,0,2)]),(10,[(2,0,3),(3,0,3)]),(11,[(2,1,3),(3,1,3)]),(10,[(3,0,1),(1,0,2)]),(10,[(2,1,3),(3,1,3)]),(3,[(2,1,2),(3,1,2)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,5,7,11,12,13,14,15,16,17,19],[0,1,2,4,6,8,9,10,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,32,128,2048,4096,8192,16384,32768,65536,131072,524288]
def s26_QM : List Nat := [1,2,4,16,64,256,512,1024,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 47 47 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[3,1,6,2,7,5,8,4,9,17,16,23,29,26,0,22],[10,18,28,13,11,40,25,24,39,19,37,14,33,31,36,41],[30,47,38,49,52,64,65,91,128,213,12,32,50,53,58,61],[68,72,73,82,84,89,102,126,127,152,153,156,163,170,180,210],[222,20,43,48,51,54,55,56,59,60,66,67,69,70,74,83],[85,86,90,92,93,95,96,101,107,108,111,123,125,132,135,140],[144,161,162,211,212,256,21,44,45,62,63,75,79,81,87,88],[94,98,100,103,104,105,106,109,110,113,114,119,120,121,122,129],[138,146,147,154,159,160,164,165,166,167,172,173,183,187,191,196],[203,204,206,207,220,221,250,251,252,253,254,255,269,279,15,27],[34,35,42,46,57,71,77,78,80,97,112,117,118,124,130,131],[133,134,136,137,139,142,143,145,149,150,151,155,157,168,169,171],[177,179,181,182,185,186,188,189,193,194,195,198,200,202,205,208],[209,216,217,223,224,227,235,237,238,239,241,243,245,246,248,249],[264,267,268,270,271,274,276]]
def s26_d_3 := dS 58 [0xfa1b8924fa998934fa39d8934faccd89241b5b5c2432172f54995b35c4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s26_P 47 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 7 = s26_d_3.length := by decide +kernel
def s26_d_4 := dS 633 [0x1b01e62f551b08fd2551b02fd25564e012551b0f7d25599c6e135599a4e035599bdd1355994dd03554cd44d015534e44d01559944d015544d0163d554cd01539501b72f5395013d72f55018a6c550136c882f5010fe6c559901f0e55013762f3bd5995ad1355fa1b048251b05c4825fa51d1a035fa990348599035c4858930bd2551b8948255fa1a89325fa8932d95fa4a89325998934855fa8932395fa89a7d32539d8934855fa8932a8d5ccd8948255fa0a7d32539d0348555b32bd2551b5b482551a5b35c255b35c2d955b326bd5551d1a5b3555b32c0e558cd5b32554a5b35c25995b348555b35c239551d5b3b9551b5b1255fa1b0125fa990135990135c5998913559957d035501d01372d501d9901359901398d501da2d01350131eb95501d01b939563e0325501d1a0348524d9901359901368d524d4a04825]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 7) (nx := s26_x_3) (dH s26_P 47 18 [0x3c9bab7b3cdabd0afed2cd09bdd7bd]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 69 = s26_d_4.length := by decide +kernel
def s26_d_5_0 := dS 1457 [0x348256038d4825d96fa1a034826fa03482d9603482a0e561a035c4826035c482d96034826bd56fa035c25651d1a034856fa51d0325603482c0e560cd034825603482581e68cd0348256fa4a0348264a035c48260348282d56990348559903485396990348256034863d5396fa03482396035c4823964a04825396a2d034825603482592d60348b95d9651d0348b9560482b953961a893482568934825d96fa8932554a893482568934825396893482b95689a7d3482568934825a8d6fa89032560a7d348256034825a8d61a5b3482565b34825d965b35c25551d5b32554a5b3482565b348253965b3482b9560130bd2560132bd2561b0148256fa1a01326fa0132d960132a0e560135c2d9601326bd5651d1a013560cd0132560132581e6fa4a01326990134856fa01323960135c239651d013b9564a891325689132539699b3d0135609e0348256000e48255990135d6d6dcd01253964a57d0325657d03253960330e2550330e48256013dee2560132f72f5601d1a013501d1a0135601372df85601d4a01326018ee3256013231e5601d0132396013298d39699013f85659d4a0125632e013256a2d013f856013f85bd5601d013b95601f8b9539601d03482560348298d561a0348f85603852f4825659d0482559cd013559cd0135a1e624d4a013269901365624d013239601368d239624d03482560368d482564a0648256,0x132e72f564b01dad25601dad2b9565ad13253960131fe25649d0135d960132b62f56f0d69d0125699013590d669d01253960136c590d64b49d013560132a62f5633e01325619d013290d601325bd90d6990133a560133a6c5615e0132561bb0d0125601fce32560132a72f56b3e01325601325292f601301e5d96a90372d2561aa9035d96a91b03256a903282d5699a9035599a903539699a903256a90363d5396a94a025396a2da903256a9032592d6a903b95d96a902b95396030bd482560372d482561a03485d96032bd482561b0482551b04825d961b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_0 : LevelN true s26_T 5 s26_d_5_0 := levelStep_fast (nl := 69) (nx := s26_x_4) (dH s26_P 47 328 [0x32d2033003033e02b012a02b2aba52a112a1535fe0e2a0131fe1afe19fe34fe14fe0012a2bdb17fed16fe38c3d7c516bfe0db13fe3d0e50a0a412fe1036c08feac11fe02b18febcbaba15fe10fe52a2bd9c0dcb2b2b2a2a2b11bb110e617fed316fed8ddac9c33fe32fe331e0d03d3a03d8d031ad3a03dd06cfe00d1a1a3d51a888c13fe36c3d7cd1cdd336cd11fecb3e0bd3b3bbb4b4bdd331e4bd1a1ad3b1a1ad03d3b112ffed00d2301308fe5c0ffeba0efeead0d003d20340e5b0e0a440a4cba22d20e40b0e3a0b8840b0b55369fe2c2efe222efe0bfe6afe0e2d0bfe023c0320dfeab10cfedd028b8b0bfe2a0260dab662dd2c0d34d2a00e402dfe442dfe000e2a22ea0e27b9b09fed0d7b05b5b1d0]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_1 := dS 833 [0x1a03a52f25601372d5d9661d1b012561bc5d01256fbd1b0125602fd325d960138d2592d603e52f25d964ac4e03256f0d1b01256f0d01282d5601390e5d961a0f7d32560f7d325d96990188356a2d99013569901372d5643e990135699017ce35673e9901356990c9e1356a2d990153960b9901356fc9901356990135396990135d961b0125396994a0153964a0163d539601282d5396994a0135699a9d01356a9d01363d56d3e0135396990135abd601363d5abd6bdd132539699add01356c3e0135396990135b1e64dd03253969901e3d539601e3d63d539644d0125544d0125396016c5395380136c5623e0136c560136c082f5615d0136c5613e0136c562b0136c56b80136c560126c53960b0136c56fc0136c560340e25d964b1a0172d561a99013564b990153964b1a015396012f0e539615d01323bd6990135b6d61a0135b6d615d0132b6d639e0132b6d6990135599013592d61b012592d60136c5d961b01b95d960138db95d9601382db956f0d01b95d969901b9539601b9539d9699013b9569932d01356e5e01325619d32d0132644e01325601311eb95693e013256]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_1 : LevelN true s26_T 5 s26_d_5_1 := levelStep_fast (nl := 69) (nx := s26_x_4) (dH s26_P 95 98 [0x2a2a2dd3ffe70fed12ad20fe0d16dea0cfe2adba93222a2a092995c1ffeea5ba28bd2999b1efeba8bd23afecc39fe1dfeddddcc11dd737fe16ffe6d1dd11d121cfe6dd612a2a0e0197766ea36fe010]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5 : List (List Nat) := (s26_d_5_0 ++ s26_d_5_1)
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := (LevelN_append s26_l_5_0 s26_l_5_1)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 234 = s26_d_5.length := by decide +kernel
def s26_d_6 := dS 1331 [0x974a01253964a01325397a9d013253970132539abd7add013253970132539b1e701e3d325d9701e3d253964a0132560136c5501326c560340e25513afe2554b1a013564b012539601323bd5601325b6d603fd3255a2d013256a2d0132b95719d0132560132592d60132b9592d701325bd56013b95d964a0132b957f0d012b956012b953960132b953970132b9182f5732d01325d97f0d32d01325732d013253974b32d01325732d0132b957013211e56013dad2565ad1325549d0132561a0132590d70132590dd9769d0132564a0132590d7f0d0132590d70132590d39701e3d32590d74b0132590d70132b9590d74a01323a57f0d01323a5701323a539701e3d323a571ab0d013257b0d01325d9701dce325601325982f6013201e561aa903256a90325d96a94a03256a90325396a9032b95603482551a0348256034825d96fa0348256035c4825651d03482564a034825603482539603482b956893482558903482565b3482551a013482570134825d97fa0132560135c25651d0132564a013482570134825397013482b9578913255b3d01325397b3d034825601300e256dcd0132564a01325d6d701325d6d39757d03255034825d6d601d013256013298d561a013f8564a0132f8570132f8539759d013256013f8b95603482f85600ae1325601325a1e6066d325524d01325601368d2564a013625701362539703648256,0x1a015ee325701372d2561a01372d2571a016ce32571a0135d961b0132561b01325d97fbd01325d9701325d992d70138d325d975dd01325d9701325d9392f74a01325d97013282d564a013282d574a01ece32574a01ae13257f0d1a013257f0d01325d97f0d4a0125601325396013290e560f7d32559901355990135396990132569901325397013253992d701363d53961a013253970132539d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 234) (nx := s26_x_5) (dH s26_P 47 2106 [0xfe17b0e6ecd503301eb044011ddd5dc6ad53030ddeb1d1e121fe0a0a404072fe3cfe0a0ad6d66d11556a6ad66d0e51e15660408871fe3bfe3a3ad3ad3a3d5e3d8d83a8d80e0d4d2e3a0e01e8d30e40401e3a0e3002e8d4d2e3a04e8d3bd3b1e3d33d1e3d1cd1c3b1cd3b8e033e01dfe71cfe552cad337033031bfe3d38fe37fed1303552dadd1afedb31e7a37a37a0e321bfed662e7a1e3002207d3327d7718fe0e7a1e70e9a0e30e9a3202039ad55bc532e53357dd7333e51e300220d71a35fe0e1a0e0a330d530e0add3030a0a34fe0a1e5d55303552aa1e2d8d81e200335e03303ee4d2fa0e01e4002e3ad33410e8ac2e8fafa0a0a1e277225e4d80a0a4e289c20e821e80e1a1e20e43385e433fe1a1b7720e0ad2d16efe0a201e2d8d8de27e37e4001e3a34344d4d1e82e4001e3a08831fe14fe0e27c12fe22ffe0e40ffe0e6b0e41e21e6b66cbd15e44e2776c71d13e4370e40efe7722772e2dd0e22a2a8a4cca22caca21e50eca22bbdcaca22d710fe1d227bb2022cb2dddd25c02d822440dfe8465fe1e8d871e27e4ddd220eaa88d0e2111e8aa22aaaa2e8554d4dd0e3a344dd1e811e80e05e3a088221e13e20e18e1a22dd5e23e11e4114e0a0e41e25e15e41e003ee4223c0afe0e49b6e2660efa5e44e2772cfafa1b1b3e4370e409fe0e70e1b2e2d77b1a1a0e0a2d220e0add204d4d1e3a1e0d13a3a2e0404403e8,0xc202076656fe5a2e71e61661e71e622e6788fe30703731e60702726630fe22711d17676d1d158fe57fe224bfe22fe22665a5a0e9d9766d1e896e61171e97676d1e9d1995c7990e6d20e14afe21fe0bc5662aa5da2fa8030ad5537a0a8efe190fe0c20331d1d76355fe6691fe18ffeaa20e52e7d155fe15d534e5320203501155dd277dd330a30e0a331e0a334e0a0e2778d81e200335e03303ee4554fe8afe1e538a8a1e533152fed15e8a5771e5d2308dfe53fe31a1a31a1a330e1a0e9a5a5a52fed22e35e1a9a77d17a7a0e0a310e0ad5d1301a5d0304d2d33103d336dd035335535335533535d55353355d03026a17d1d1d151fe1250fe6a2e67d20e10e1a115e1a11d251fe23e13e3111e0a76d66d4e14e50e6020885503fe52a2a1e8a6a1e503fe128fed15e8a5503fe5d0e5d127fe154bfe40401e56a50e102fe1e628fed5102fe3e1a12e1a11ddd527fe5d502fe1d1e14afe7e0a10ad6d66d0e1d4e6040883e5151e6a5e35e18e036e06a6a01fe57ffe48fe7cfe6a2a2a556a4c44fe20fe0e6a01fed3346fe1ecd104405501fe6ad0e6a325fe3d7efe47feddd1dc1d16a22fe55404043fe3efedd0e326fe7bfe379fe74fe7a7a42fe340fe1e3525fed5326fe10010440dd326fe1e3546fed53d78fe45fe0e9a101333dfe367fe4040d6ad1e36a6a73fe55331ffe366fedddd331e56a6a0440dd11eb12b11a1a41fe1e,0xa5a05fe80fe5dda2530da25554fe356771222e7a9fe5dfe5a995a5a59fe303083fe24fe20202775dfe077d1a1a772a72a2a55a8fe9d158fe210e962fe5a7fe08fe768fe1e7d70e19dfe70e1fb2bfe3e90e70e1991e0a111e0a26966d6e6031e602088d6d65e15e32e1885b85b65b861e13e35cfe2a2bfe2a93feba8cfeba2a4ffeba77fe19fe2a17feea15feea2aeaab2abaeadea92a98fe06fe9dd2abaddbaeaddea2a2a5ffe5cfe5ffe2a9ffe2aa5febaa3feba4efe76fea1feeaa0feea0e9d5bfe06fe961fe992a56fe99d04fe94dfe23fe9d11fe9660e92afe5a5a955330022092afe95bfe94fe271662bfe2afe960fe66fbd95efe5a5efe69efe699a4fe5a2fe5994cfe75fe28b28b9906fe25afe6776699d2d157fe11dd111e7d1d5a1102feeb1dd0a300dbd9dd53fe30ad0ad20a2000afed9d29cd0a20a5a5a05fe59afeda211dddd2e79cfe9bfe4e172e10e5a9975e1a7605fe60e1d3e17d8bfe76dd62e188d876d862e8d8d0e5a77605fe1e6d6e60366d87fe1e60266d8676d65e3ae1880b8780b861e31e19e25e1de43e12a5afe2a2a220e2ad2a2a97fe2e2a222a2afbd2a11d1e9d9d17792e13e5a1172e1717703011d7702011fbd2e9d0e95e13030112020dd1e6a5e15e32e1884b84b1e3a1e13e31e72a2a28feec5abb665a79703300220662a959fe91e692fe89fe6695e67a7a330022066dd9d5a303027fed,0x2a2a55d779963fe660e9fb9a6fe0e97792a9977303085fe82fe98c202006fe299fe63fe177077222a2a03fe01fe1e21e7daafe60fe5a5a86fe84fe49fefcccdd13e5a9929fe03300220acfe29fe96fe00fe1722ad19962fe5d6661fe29feabfe2a2ad95fe5]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 138 = s26_d_6.length := by decide +kernel
def s26_d_7 := dS 164 [0x1a01325601325d964a013256f0d0132560132539601e3d32564b0132560132b95632d0132560132590d601323a56b0d013256a903255034825501348256b3d01325601325d6d60132f856780132560136256]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 138) (nx := s26_x_6) (dH s26_P 47 895 [0xcfe00fefc2cfe2cfe373d0707fe07fe272d07d6d6d6e1ec1144fe7a3efe7a67a3afe62e188fa8fa8fa862e8fa87ad1120e1d3e1001e1d31e100e123e1dddd9923fed4ad99d9d900fe7dfefcdd1147fe1197afe1dc22fe13d0a0a3d0a0a43fe0a3dfe0a90a39fe0a11afe0aac8c12d0a0a2d0a0a13fe0acb0a90a4c0a10a09fe1e0a64fe76d71e1d3e1d114a4a1e1dd4e179a1ffe769acc65e1019a9ad1311881b8781b863e1011b1bd1211881b89ad2e4a0e1d1123e142fe51efe2e52e1880c20c1e22e80c25d0e1d0e14a2e1001e1d31e1010e20e1ddd6ddd60e4ad4a4a0e1dd1dd12e211e4a41fe53cfe536553d2e56619fe515fe7c52aa2aa22aaaa22aaaa0e4a0dfe0e2aa212aa2575d77dd75dd500e36e03302ee02e50e3d0e310e3d2e34e0d01e30e0d2e355d5d5d2e313dddd5dd51e35e0331e0330bee0355337e5dddd51e36e533be5330bee0d5d55e16e00e302ee0d0e1d0e120e1d3e1db336e0d5d5d1d151d103ee0d3e0d6ad6a3d3d3d36ad1d16a1d10e012fe030fe06a00cfe0dd33d0107b0d5d533d0e3d0e3d0e355d1d151d0e533003300330033002e3de0d305ee00e2778d81e28e0d0e00e2de07e210e2dbe400ae2d2e212d8d81e2d204ee0d3e41e03e21e07e422d0e2d2d5e2d8d8d2e211e2d2202ee0d1e05e25e07e41e25e15e01e18e09e4d0e2d8e26e0d5e43e2d0e2d6e2d1d11e205ee0d1e0be27e0,0xe4a04fe4a4a774ffe81fe7225fe1e4a7540fe2e51dfe1cfe518fe32fe52ca270e4a0ffe0e2ca2ca2ca251e4a04fe4a1d24fe7dd1755373d55caca1e2070e204fe4a4ad3e4add1d23fed1d50fe4efe49fe48fe0e4a45fe4a4a3d553d5521fe53ffe2e538fe1bfe5bc6dfe522dada22dada2da2da2e2da2da2da2575ad74dfe1100fefc115a1eb171a20fe75a1a3bfe1a136fe1a16fe14fe171a10fe75a1a0efe1a11a9b1e1a07fe0e15a5a24fe7dd274]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_x_7 := toC16 s26_d_7
theorem s26_n_7 : 20 = s26_d_7.length := by decide +kernel
def s26_d_8 := dS 6 [0x13255]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_8 : LevelN true s26_T 8 s26_d_8 := levelStep_fast (nl := 20) (nx := s26_x_7) (dH s26_P 47 39 [0xd4ad4adddd4add4ad0d04a0d0dd0dd0d0d04a0d0d0d2e0]) s26_cfg s26_l_7 s26_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 9 := lowSearch s26_B s26_l_8 (by decide +kernel)

def s27_T : Nat := 202380293553717198
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s27_B s14_B s14_L (by decide +kernel)
def s27_Z : List SliceD := [(1085102592571150095,5,[0,1,3,4],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,2,3,6,7,8,9,10,11,12,13,14,15,17,18,19,22,23,25],[0,4,5,16,20,21,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,4,8,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,4194304,8388608,33554432]
def s27_QM : List Nat := [1,16,32,65536,1048576,2097152,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_5 := dS 6 [0x13255]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s27_P 1 1 [0x9e]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 9261847833517535624
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (281470681808895,6,[0,2,3,1],false) := mkSlice (w := 0) s28_B s18_B s18_L (by decide +kernel)
def s28_Z : List SliceD := [(281470681808895,6,[0,2,3,1],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,7,8,12,13,15,19,23,31],[0,1,2,4,5,6,9,10,11,14,16,17,18,20,21,22,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [8,128,256,4096,8192,32768,524288,8388608,2147483648]
def s28_QM : List Nat := [1,2,4,16,32,64,512,1024,2048,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_6 := dS 6 [0x13255]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s28_P 1 1 [0x20ee]) s28_cfg (LevelN_nil true s28_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T : Nat := 9849650495074925808
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,22,23),(1,8,10),(2,0,4),(3,2,10),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (6148914691236517205,5,[2,1,3,4],false) := mkSlice (w := 0) s29_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s29_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (17361641481138401520,4,[4,3,1,0],true) := mkSlice (w := 4) s29_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (18374966859414961920,4,[1,0,2,4],false) := mkSlice (w := 8) s29_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (12297641735351828480,3,[1,2,3],false) := mkSlice (w := 17) s29_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (17361376567555522560,3,[3,1,0],true) := mkSlice (w := 20) s29_B s3_B s3_L (by decide +kernel)
def s29_Z : List SliceD := [(6148914691236517205,5,[2,1,3,4],false),(18446462603027742720,5,[0,1,2,3],false),(17361641481138401520,4,[4,3,1,0],true),(18374966859414961920,4,[1,0,2,4],false),(12297641735351828480,3,[1,2,3],false),(17361376567555522560,3,[3,1,0],true)]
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
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[4,5,6,7,10,11,12,13,14,15,20,21,23,27,31],[0,1,2,3,8,9,16,17,18,19,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [16,32,64,128,1024,2048,4096,8192,16384,32768,1048576,2097152,8388608,134217728,2147483648]
def s29_QM : List Nat := [1,2,4,8,256,512,65536,131072,262144,524288,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 6 6 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,1,5,3,4,2,6,7]]
def s29_d_4 := dS 32 [0xa3d0125506e01355c828325528593255]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s29_P 6 0 []) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 4 = s29_d_4.length := by decide +kernel
def s29_d_5 := dS 50 [0x1d1d3256c801325605913256b0d013256013d132562813255]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 4) (nx := s29_x_4) (dH s29_P 6 15 [0x704d2604d3dd440e]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 6 = s29_d_5.length := by decide +kernel
def s29_d_6 := dS 6 [0x13255]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 6) (nx := s29_x_5) (dH s29_P 6 22 [0x1e12e233d1e1d33dd55d1ae0d3e]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_l_6 (by decide +kernel)

def s30_T : Nat := 9852745689027312640
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,18,19),(1,8,10),(2,8,12),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (1085102592571150095,6,[1,0,4,3],false) := mkSlice (w := 0) s30_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (6148914691236517205,6,[2,3,1,4],false) := mkSlice (w := 0) s30_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s30_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (361700864190383365,5,[1,3,4],false) := mkSlice (w := 0) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (18374966859414961920,4,[1,0,2,4],false) := mkSlice (w := 8) s30_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (1229782938247303441,4,[2,4,3],false) := mkSlice (w := 0) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (2459565876494606882,4,[2,4,3],false) := mkSlice (w := 1) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s30_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (723401728380766730,3,[1,4,3],false) := mkSlice (w := 1) s30_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_9 : SliceProp true s30_R s30_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s30_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_10 : SliceProp true s30_R s30_T (1085086035472220160,3,[3,1,0],true) := mkSlice (w := 16) s30_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_11 : SliceProp true s30_R s30_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s30_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_12 : SliceProp true s30_R s30_T (17361376567555522560,3,[3,1,0],true) := mkSlice (w := 20) s30_B s3_B s3_L (by decide +kernel)
def s30_Z : List SliceD := [(1085102592571150095,6,[1,0,4,3],false),(6148914691236517205,6,[2,3,1,4],false),(17361641481138401520,6,[0,1,3,4],false),(361700864190383365,5,[1,3,4],false),(18374966859414961920,4,[1,0,2,4],false),(1229782938247303441,4,[2,4,3],false),(2459565876494606882,4,[2,4,3],false),(11574427654092267680,4,[1,3,4],false),(723401728380766730,3,[1,4,3],false),(868082074056920076,3,[0,3,4],false),(1085086035472220160,3,[3,1,0],true),(13889313184910721216,3,[0,3,4],false),(17361376567555522560,3,[3,1,0],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_12
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(2,[(3,1,3)]),(1,[(0,1,3)]),(2,[(0,2,3)]),(0,[(0,2,3)]),(1,[(1,1,3)]),(1,[(2,1,3)]),(1,[(3,1,3)]),(2,[(3,2,3)]),(0,[(2,2,3)]),(3,[(3,0,2)]),(0,[(2,2,3),(3,1,2)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[10,11,12,13,14,15,16,17,19,20,21,23,27,31],[0,1,2,3,4,5,6,7,8,9,18,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [1024,2048,4096,8192,16384,32768,65536,131072,524288,1048576,2097152,8388608,134217728,2147483648]
def s30_QM : List Nat := [1,2,4,8,16,32,64,128,256,512,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 24 24 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[5,9,6,10,4,3,7,2,1,12,11,15,0,17,14,16],[20,21,22,24,27,28,8,13,19,25,26,31,18,23,29,30],[32,35,36]]
def s30_d_3 := dS 10 [0x81dc806d34]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s30_P 24 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 1 = s30_d_3.length := by decide +kernel
def s30_d_4 := dS 74 [0x81d014fd35b6e13255cae1325581dc828355c82835d9581d06d132506d13b4d25c806d3255]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 1) (nx := s30_x_3) (dH s30_P 24 2 [0xed]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 8 = s30_d_4.length := by decide +kernel
def s30_d_5 := dS 150 [0x5dd0325503be13256013462f25681dc801356c80135d96014fd32560132272f5681d0133a561ab3d13256b3d13b4d2561a281325681d2813256281325d962813b4d256c828325506d13255]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 8) (nx := s30_x_4) (dH s30_P 24 80 [0xe90e31e160e16ba1b00aad101660016603b36361601ba0b6cacad6110aad016fadd10a0a19a1e00e101dd8a668a00d2e08a600]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 16 = s30_d_5.length := by decide +kernel
def s30_d_6 := dS 83 [0x1a01325681d01325601325d96013b4d25632d0132560132590d6c801325601323a56b3d132552813255]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 16) (nx := s30_x_5) (dH s30_P 24 269 [0x30e47a6a6a7a7a6a1bea4bea1a0e45540e74401100220342e938b6b30e9ba2b331a3370e35330110e030e21e3440e3471e351e344d31330307b439233e3a33aa3a4330e4335a1a1a1e5a1e1a110105a1a5b2e4a0b4a10a0a101e100dada1222e0d441511772e10e02e200411d151173e91e14e22e0220e0dd10a0a1100111e20fa1e0d33101170e151e10e02e2133dd0e410a71e150e0a1e13e20225e0d33d552e62e59e20e501ee2dddd552e62e51e0d8e0d01ee0]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_x_6 := toC16 s30_d_6
theorem s30_n_6 : 10 = s30_d_6.length := by decide +kernel
def s30_d_7 := dS 6 [0x13255]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := levelStep_fast (nl := 10) (nx := s30_x_6) (dH s30_P 24 27 [0xdddd2a2a2e72e2ad0d0d0d02a2e7dae8d2e8]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 8 := lowSearch s30_B s30_l_7 (by decide +kernel)

def s31_T : Nat := 9852750018354348016
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,18,19),(1,16,18),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s31_B s19_B s19_L (by decide +kernel)
def s31_Z : List SliceD := [(1085102592571150095,6,[0,1,3,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[4,5,6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,23,27,31],[0,1,2,3,18,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,524288,1048576,2097152,8388608,134217728,2147483648]
def s31_QM : List Nat := [1,2,4,8,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_6 := dS 6 [0x13255]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s31_P 1 1 [0x22ee]) s31_cfg (LevelN_nil true s31_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 7 := lowSearch s31_B s31_l_6 (by decide +kernel)

def s32_T : Nat := 9992010862625997040
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,16,17),(1,12,14),(2,0,4),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (3689348814741910323,5,[0,4,2,3],false) := mkSlice (w := 0) s32_B s12_B s12_L (by decide +kernel)
def s32_Z : List SliceD := [(3689348814741910323,5,[0,4,2,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[4,5,6,7,14,15,17,19,21,23,25,27,31],[0,1,2,3,8,9,10,11,12,13,16,18,20,22,24,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [16,32,64,128,16384,32768,131072,524288,2097152,8388608,33554432,134217728,2147483648]
def s32_QM : List Nat := [1,2,4,8,256,512,1024,2048,4096,8192,65536,262144,1048576,4194304,16777216,67108864,268435456,536870912,1073741824]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_5 := dS 6 [0x13255]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s32_P 1 1 [0x9e]) s32_cfg (LevelN_nil true s32_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 6 := lowSearch s32_B s32_l_5 (by decide +kernel)

def s33_T : Nat := 12153804500346010828
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,8,12),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s33_B s17_B s17_L (by decide +kernel)
def s33_Z : List SliceD := [(3689348814741910323,5,[0,2,3,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[2,3,6,7,10,11,12,13,14,15,17,19,21,23,27,29,31],[0,1,4,5,8,9,16,18,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [4,8,64,128,1024,2048,4096,8192,16384,32768,131072,524288,2097152,8388608,134217728,536870912,2147483648]
def s33_QM : List Nat := [1,2,16,32,256,512,65536,262144,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_5 := dS 6 [0x13255]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s33_P 1 1 [0x6e]) s33_cfg (LevelN_nil true s33_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 6 := lowSearch s33_B s33_l_5 (by decide +kernel)

def s34_T : Nat := 12308318817893740224
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (6148914691236517205,6,[1,2,4,3],false) := mkSlice (w := 0) s34_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (281470681808895,4,[1,3,0,2],false) := mkSlice (w := 0) s34_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (12297829382473034410,4,[3,1,4,2],false) := mkSlice (w := 1) s34_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (361700864190383365,4,[1,4,3],false) := mkSlice (w := 0) s34_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s34_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_5 : SliceProp true s34_R s34_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s34_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_6 : SliceProp true s34_R s34_T (23925738098196565,3,[1,4,2],false) := mkSlice (w := 0) s34_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_7 : SliceProp true s34_R s34_T (47851476196393130,3,[1,4,2],false) := mkSlice (w := 1) s34_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_8 : SliceProp true s34_R s34_T (217020518514230019,3,[0,4,3],false) := mkSlice (w := 0) s34_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_9 : SliceProp true s34_R s34_T (3689292520605548544,3,[2,3,0],true) := mkSlice (w := 16) s34_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_10 : SliceProp true s34_R s34_T (17361376567555522560,3,[0,1,3],false) := mkSlice (w := 20) s34_B s5_B s5_L (by decide +kernel)
def s34_Z : List SliceD := [(6148914691236517205,6,[1,2,4,3],false),(281470681808895,4,[1,3,0,2],false),(12297829382473034410,4,[3,1,4,2],false),(361700864190383365,4,[1,4,3],false),(868082074056920076,4,[0,3,4],false),(4919131752989213764,4,[2,3,4],false),(23925738098196565,3,[1,4,2],false),(47851476196393130,3,[1,4,2],false),(217020518514230019,3,[0,4,3],false),(3689292520605548544,3,[2,3,0],true),(17361376567555522560,3,[0,1,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_10
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(4,[(3,0,1)]),(0,[(1,1,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(2,0,3),(1,1,3)]),(5,[(1,0,2)]),(3,[(0,0,2)]),(0,[(1,1,3),(0,0,4)]),(0,[(1,1,3),(3,0,4)]),(0,[(2,2,3),(1,1,3)]),(3,[(2,0,1)]),(3,[(3,0,2)])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[6,7,9,10,11,13,14,15,16,17,18,19,22,23,25,27,29,31],[0,1,2,3,4,5,8,12,20,21,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [64,128,512,1024,2048,8192,16384,32768,65536,131072,262144,524288,4194304,8388608,33554432,134217728,536870912,2147483648]
def s34_QM : List Nat := [1,2,4,8,16,32,256,4096,1048576,2097152,16777216,67108864,268435456,1073741824]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 23 23 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[4,6,10,3,8,7,9,5,0,1,12,11,13,2,32,14],[17,29,30,31,33,34,15,16,18,19,20,21,22,26,27,35],[36,37,38,41,44,47,54,55,56,57]]
def s34_d_4 := dS 121 [0xa5e01255e81382d55e8ded32554be815d953dde82b955e826d2b955e826d325597e13255e81351e55e8150e25525ee848d255e8eed48d255e8eed3255]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s34_P 23 2 [0x2b6a]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 13 = s34_d_4.length := by decide +kernel
def s34_d_5 := dS 380 [0xb9e1325501cee255c7e13255012c72f5583e03255013282d560ded325599013256013b4d23964b1a012564b0125d961a012b9563dd02b955026d2b955026d12b9569dd12b955026d32559dd13255381a013260132862f5694d132550da12b956013251e560150e2550b012b956f5d13255012a2551ae813256e81325d964ae813256e813253964be81255e812b955e8132b95638e813256e8da132560be813256e8a9e13256e81325192f6e8e8e1255e8148d255e81348d256e8a5d13256]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 13) (nx := s34_x_4) (dH s34_P 23 159 [0x1e500e2111e53e1441e14400251ba02aa1b20e354415514a0b152200229afa0220221e0228aea033221e12002447a6a4e525150e21e52211d202514b423bdaca12e500e2112a4a5a1dd71d1e3130a0a0e3dd1a1a2e31a1ad31d1d3d733110e30e1dd1e37d3]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_x_5 := toC16 s34_d_5
theorem s34_n_5 : 43 = s34_d_5.length := by decide +kernel
def s34_d_6 := dS 119 [0x1a01325681d01325601325d96013b4d2564a01325601325396aa0132564b01255012b9550132b956380132560da132560b01325605913256e813255]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 43) (nx := s34_x_5) (dH s34_P 23 341 [0x2199ebcbbb9558b5a1122022440063399d3a99211e21e120e100e2d22e62e122990e211e2db23e6d25e2a7b2a0e9191199fb0e1010d1200d140104e1290e20020e00e36b0e312d0e2d022e01e300d2212d0e21e025e03e35b3001e10e20e10a220e02e1d1d15e01e3bace30a9e01e2d2211e022abd022dd09b011e0ad2e0aaa1e0a550011e2004e27e0d22e0d23e34a2e3d60e022e60e09a0e714d4e41e7d744960e0d3e614d41e0d2e48a2e70d4000e47a0e71e604e41e7d7661e10e02e63e0d1e44e1d1d1d1ad1a1d1add1a1ad7d7d711a1a73d3ad3a0e8d33add3ad773a]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_x_6 := toC16 s34_d_6
theorem s34_n_6 : 15 = s34_d_6.length := by decide +kernel
def s34_d_7 := dS 6 [0x13255]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := levelStep_fast (nl := 15) (nx := s34_x_6) (dH s34_P 23 28 [0xddddd0d0dd0dd00d0d0d0d1e01e8dbe]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 8 := lowSearch s34_B s34_l_7 (by decide +kernel)

def stop_T : Nat := 18351660655171630596
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,1,9),(4,34,50),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (281470681808895,9,[3,2,0,5,1],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (1085102592571150095,8,[4,5,3,0,1],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (18446462603027742720,8,[5,3,2,0,1],false) := mkSlice (w := 16) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (71777214294589695,7,[5,0,4,1,2],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (17361641481138401520,7,[4,5,3,0,1],false) := mkSlice (w := 4) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18374966859414961920,7,[4,5,2,0,1],false) := mkSlice (w := 8) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (6148914691236517205,6,[3,4,1,5,2],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (14757395258967641292,6,[2,0,3,5,4],true) := mkSlice (w := 2) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (65535,6,[3,2,1,0],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (4294901760,6,[3,2,1,0],false) := mkSlice (w := 16) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (4222189076152335,6,[5,4,1,0],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (1080880403494997760,6,[4,5,0,1],false) := mkSlice (w := 8) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (93823560602965,5,[3,2,1,5],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (264913582878960,5,[3,0,5,1],false) := mkSlice (w := 4) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (57421771435671756,5,[2,0,5,4],true) := mkSlice (w := 2) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (1085086035472220160,5,[5,3,1,0],false) := mkSlice (w := 16) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (6148914689804861440,5,[3,4,1,2],false) := mkSlice (w := 32) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (13889313184910721216,5,[4,5,3,0],false) := mkSlice (w := 6) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (18374686483949813760,5,[5,2,0,1],false) := mkSlice (w := 24) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (64424509455,5,[5,0,1],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (56294136361779,4,[0,3,2,5],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (723401728380766730,4,[5,4,3,1],false) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (3689292520605548544,4,[0,3,2,5],false) := mkSlice (w := 16) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (6124988953138320640,4,[4,2,1,5],false) := mkSlice (w := 8) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (11574427654092267680,4,[5,4,3,1],false) := mkSlice (w := 5) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (14757170082422194176,4,[2,0,3,5],true) := mkSlice (w := 18) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (17294086455919964160,4,[1,0,5,4],true) := mkSlice (w := 12) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (18374966855136706560,4,[4,0,2,1],false) := mkSlice (w := 40) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (18446462598732840960,4,[0,3,1,2],false) := mkSlice (w := 48) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (3855,4,[3,1,0],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (65280,4,[2,0,1],false) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (252641280,4,[3,1,0],false) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (4278190080,4,[2,0,1],false) := mkSlice (w := 24) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (16492674420480,4,[0,5,1],false) := mkSlice (w := 8) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (1080863910820577280,4,[5,0,1],false) := mkSlice (w := 24) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (21845,3,[3,1,2],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (1431633920,3,[3,1,2],false) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (93458488382720,3,[2,1,5],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (3377751260921868,3,[0,5,4],true) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (4222124651642880,3,[5,1,0],false) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (4222189075169280,3,[4,0,1],false) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (57420895262343168,3,[2,0,5],true) := mkSlice (w := 18) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (864704322795998208,3,[0,5,4],true) := mkSlice (w := 10) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (1080880403243335680,3,[4,0,1],false) := mkSlice (w := 40) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (6124988951712235520,3,[4,2,1],false) := mkSlice (w := 40) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (6148820866244280320,3,[3,1,2],false) := mkSlice (w := 48) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (13835269164735971328,3,[0,5,4],true) := mkSlice (w := 14) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (13889101254044418048,3,[5,3,0],false) := mkSlice (w := 22) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (1095216660735,6,[5,0,2,1],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (18446744069414584320,6,[4,0,3,2,1],false) := mkSlice (w := 32) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (16557098929935,6,[3,0,5,1],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
def stop_Z : List SliceD := [(281470681808895,9,[3,2,0,5,1],false),(1085102592571150095,8,[4,5,3,0,1],false),(18446462603027742720,8,[5,3,2,0,1],false),(71777214294589695,7,[5,0,4,1,2],false),(17361641481138401520,7,[4,5,3,0,1],false),(18374966859414961920,7,[4,5,2,0,1],false),(6148914691236517205,6,[3,4,1,5,2],false),(14757395258967641292,6,[2,0,3,5,4],true),(65535,6,[3,2,1,0],false),(4294901760,6,[3,2,1,0],false),(4222189076152335,6,[5,4,1,0],false),(1080880403494997760,6,[4,5,0,1],false),(93823560602965,5,[3,2,1,5],false),(264913582878960,5,[3,0,5,1],false),(57421771435671756,5,[2,0,5,4],true),(1085086035472220160,5,[5,3,1,0],false),(6148914689804861440,5,[3,4,1,2],false),(13889313184910721216,5,[4,5,3,0],false),(18374686483949813760,5,[5,2,0,1],false),(64424509455,5,[5,0,1],false),(56294136361779,4,[0,3,2,5],false),(723401728380766730,4,[5,4,3,1],false),(3689292520605548544,4,[0,3,2,5],false),(6124988953138320640,4,[4,2,1,5],false),(11574427654092267680,4,[5,4,3,1],false),(14757170082422194176,4,[2,0,3,5],true),(17294086455919964160,4,[1,0,5,4],true),(18374966855136706560,4,[4,0,2,1],false),(18446462598732840960,4,[0,3,1,2],false),(3855,4,[3,1,0],false),(65280,4,[2,0,1],false),(252641280,4,[3,1,0],false),(4278190080,4,[2,0,1],false),(16492674420480,4,[0,5,1],false),(1080863910820577280,4,[5,0,1],false),(21845,3,[3,1,2],false),(1431633920,3,[3,1,2],false),(93458488382720,3,[2,1,5],false),(3377751260921868,3,[0,5,4],true),(4222124651642880,3,[5,1,0],false),(4222189075169280,3,[4,0,1],false),(57420895262343168,3,[2,0,5],true),(864704322795998208,3,[0,5,4],true),(1080880403243335680,3,[4,0,1],false),(6124988951712235520,3,[4,2,1],false),(6148820866244280320,3,[3,1,2],false),(13835269164735971328,3,[0,5,4],true),(13889101254044418048,3,[5,3,0],false),(1095216660735,6,[5,0,2,1],false),(18446744069414584320,6,[4,0,3,2,1],false),(16557098929935,6,[3,0,5,1],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_49
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_50
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(0,[(2,2,4)]),(0,[(3,2,4)]),(1,[(0,3,4)]),(0,[(0,2,4)]),(1,[(1,3,4)]),(0,[(1,2,4)]),(1,[(2,3,4)]),(1,[(3,3,4)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(2,1,2)]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(2,2,3)]),(1,[(1,1,3)]),(0,[(1,2,3)]),(1,[(3,1,3)]),(0,[(1,1,4)]),(0,[(3,1,4)]),(0,[(1,0,4)]),(0,[(3,0,4)]),(1,[(3,0,4)]),(0,[(3,3,4)]),(1,[(1,1,4)]),(0,[(1,3,4)]),(1,[(3,1,4)]),(0,[(1,1,3)]),(0,[(1,0,3)]),(1,[(3,0,1)]),(5,[(3,3,4)]),(10,[(0,2,3)]),(1,[(0,3,4),(1,2,5)]),(11,[(0,2,3)]),(2,[(0,3,4)]),(0,[(0,2,4),(1,2,4)]),(0,[(1,1,2),(3,2,4)]),(0,[(0,2,4),(1,1,4)]),(0,[(2,0,4),(0,2,4)]),(1,[(3,0,4),(0,3,4)]),(0,[(2,0,1),(0,2,4)]),(4,[(3,0,1)]),(1,[(3,0,1),(0,3,4)]),(8,[(1,2,3)]),(2,[(3,3,4)]),(8,[(2,2,3)]),(0,[(3,2,4),(1,2,4)]),(0,[(1,1,2),(1,2,4)]),(2,[(1,2,3)]),(8,[(1,1,3)]),(14,[(1,0,1)]),(0,[(2,1,2),(1,2,4)]),(2,[(2,2,3)]),(0,[(1,2,4),(1,0,2)]),(9,[(1,2,3)]),(4,[(0,1,3)]),(3,[(0,0,1)]),(0,[(1,2,4),(1,2,3)]),(2,[(1,3,4)]),(1,[(3,1,3),(1,3,4)]),(4,[(3,1,3)]),(3,[(2,0,1)]),(0,[(1,2,4),(0,3,5)]),(0,[(1,2,4),(3,3,5)]),(1,[(3,0,1),(1,3,4)]),(0,[(2,2,4),(1,1,5)]),(0,[(2,2,4),(3,2,4)]),(2,[(2,3,4)]),(10,[(2,2,3)]),(0,[(3,2,4),(1,1,5)]),(11,[(3,2,3)]),(0,[(3,2,4),(1,0,5)]),(0,[(3,2,4),(2,0,5)]),(0,[(3,2,4),(1,3,5)]),(9,[(2,2,3)]),(0,[(2,1,2),(3,2,4)]),(0,[(3,2,4),(1,0,2)]),(0,[(3,2,4),(2,0,2)]),(0,[(3,2,4),(1,2,3)]),(0,[(3,2,4),(1,1,4)]),(0,[(3,2,4),(1,0,4)]),(0,[(2,0,4),(3,2,4)]),(1,[(3,0,4),(3,3,4)]),(0,[(3,2,4),(1,0,1)]),(0,[(2,0,1),(3,2,4)]),(0,[(3,2,4),(1,0,3)]),(1,[(3,0,1),(3,3,4)]),(10,[(0,0,3)]),(0,[(1,1,2),(1,2,3)]),(4,[(0,2,3)]),(0,[(1,1,2),(1,0,2)]),(30,[(1,0,1)]),(9,[(1,1,3)]),(0,[(1,1,2),(0,4,5)]),(0,[(1,1,2),(3,4,5)]),(0,[(1,1,2),(1,0,4)]),(0,[(3,0,4),(1,1,2)]),(0,[(3,3,4),(1,1,2)]),(0,[(1,1,2),(0,0,5)]),(0,[(1,1,2),(3,0,5)]),(0,[(1,1,2),(3,3,5)]),(4,[(0,1,2)]),(0,[(1,1,2),(1,0,3)]),(4,[(3,1,2)]),(2,[(3,2,3)]),(0,[(2,1,2),(1,2,3)]),(10,[(2,0,3)]),(11,[(0,1,3)]),(10,[(0,0,2)]),(0,[(2,1,2),(1,3,4)]),(0,[(3,3,4),(2,1,2)]),(11,[(3,1,3)]),(2,[(0,1,3)]),(0,[(2,0,2),(1,2,3)]),(2,[(2,1,3)]),(11,[(0,1,2)]),(2,[(3,0,3)]),(0,[(1,1,4),(1,2,3)]),(2,[(1,2,4)]),(0,[(3,1,4),(1,2,3)]),(2,[(3,2,4)]),(0,[(0,0,4),(1,2,3)]),(2,[(0,1,4)]),(0,[(2,0,4),(1,2,3)]),(2,[(2,1,4)]),(0,[(1,2,3),(0,4,5)]),(0,[(1,2,3),(3,4,5)]),(0,[(2,0,1),(1,2,3)]),(0,[(2,2,3),(1,4,5)]),(1,[(3,1,3),(2,4,5)]),(0,[(2,2,3),(2,4,5)]),(0,[(2,2,3),(1,1,5)]),(0,[(1,1,4),(2,2,3)]),(0,[(3,1,4),(2,2,3)]),(0,[(2,2,3),(0,0,4)]),(0,[(2,2,3),(2,0,4)]),(0,[(2,2,3),(3,3,4)]),(0,[(2,2,3),(2,0,1)]),(1,[(3,0,1),(3,1,3)]),(11,[(2,1,2)]),(0,[(1,1,4),(3,3,4)]),(0,[(3,3,4),(1,0,3)]),(17,[(2,2,3)]),(17,[(0,0,1)]),(6,[(0,0,4)]),(16,[(0,0,3)]),(2,[(0,3,4),(1,2,4)]),(29,[(2,0,1)]),(30,[(1,0,2)]),(48,[(0,1,3)]),(48,[(2,0,3)]),(49,[(0,0,4)]),(16,[(0,1,2)]),(0,[(3,2,4),(2,1,2),(1,2,4)]),(0,[(2,1,2),(1,2,4),(1,2,3)]),(2,[(2,2,3),(1,3,4)]),(0,[(2,1,2),(1,2,4),(0,3,6)]),(0,[(2,1,2),(1,2,4),(3,3,6)]),(4,[(3,0,1),(0,1,3)]),(3,[(2,0,2),(0,0,1)]),(2,[(3,0,3),(1,3,4)]),(1,[(3,1,3),(3,0,1),(1,3,4)]),(4,[(3,1,3),(3,0,1)]),(14,[(0,2,3)]),(2,[(1,3,4),(3,0,5)]),(29,[(0,0,2)]),(48,[(3,1,3)]),(8,[(2,2,3),(1,1,3)]),(0,[(3,2,4),(1,1,2),(1,0,2)]),(9,[(2,2,3),(1,1,3)]),(0,[(3,2,4),(1,1,2),(0,4,6)]),(0,[(3,2,4),(1,1,2),(3,4,6)]),(2,[(3,3,4),(1,2,3)]),(8,[(1,1,3),(0,0,4)]),(0,[(3,2,4),(1,1,2),(0,0,6)]),(0,[(3,2,4),(1,1,2),(3,0,6)]),(2,[(3,3,4),(2,2,3)]),(10,[(3,1,2),(2,2,3)]),(2,[(3,0,3),(3,3,4)]),(2,[(2,1,4),(3,3,4)]),(31,[(0,0,2)]),(10,[(2,0,1),(0,0,3)]),(1,[(2,3,4),(1,1,3)]),(48,[(1,0,1)]),(1,[(3,1,3),(2,3,4)]),(2,[(3,0,3),(1,2,3)]),(48,[(3,0,1)]),(1,[(3,0,1),(2,3,4)]),(32,[(1,0,1)]),(2,[(1,2,3),(2,1,3)]),(9,[(1,1,3),(0,0,4)]),(2,[(0,1,4),(1,2,3)]),(2,[(1,2,3),(0,1,5)]),(0,[(1,1,2),(0,0,5),(1,2,3)]),(0,[(1,1,2),(3,0,5),(1,2,3)]),(2,[(1,2,3),(3,1,5)]),(0,[(2,2,3),(1,1,2),(0,0,6)]),(19,[(0,1,2)]),(2,[(1,2,3),(3,0,5)]),(0,[(1,1,2),(3,0,5),(2,4,6)]),(2,[(3,0,3),(2,2,3)]),(19,[(2,0,2)]),(30,[(2,0,1)]),(19,[(3,0,2)]),(2,[(3,0,3),(2,1,3)]),(31,[(2,0,1)]),(32,[(1,0,2)]),(11,[(3,0,1),(0,1,2)]),(2,[(3,0,3),(1,4,5)]),(2,[(3,0,3),(2,4,5)]),(2,[(3,0,3),(1,2,5)]),(0,[(2,2,3),(1,1,5),(0,0,6)]),(2,[(3,0,3),(2,2,5)]),(2,[(3,0,3),(2,1,5)]),(2,[(3,0,3),(1,2,4)]),(2,[(3,0,3),(3,2,4)]),(2,[(3,0,3),(0,1,4)]),(2,[(3,0,3),(2,1,4)]),(2,[(3,0,3),(2,1,2)]),(1,[(0,0,4),(3,3,4)]),(1,[(0,0,1),(3,3,4)]),(1,[(1,3,4),(0,0,1)]),(2,[(3,0,3),(2,2,3),(1,3,4)]),(1,[(3,1,3),(3,0,1),(2,3,4)]),(1,[(0,0,1),(2,3,4)]),(31,[(3,0,2)]),(2,[(3,0,3),(1,2,3),(0,1,6)]),(2,[(3,0,3),(1,2,3),(3,1,6)]),(19,[(3,1,2)]),(2,[(3,0,3),(1,2,5),(0,1,6)]),(2,[(3,0,3),(1,2,5),(3,1,6)]),(50,[(1,1,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,9,10,12,13,14,18,25,26,28,29,30,33,37,41,44,45,49,50,51,53,55,57,58,59,60,61,62,63],[0,1,3,4,5,6,7,8,11,15,16,17,19,20,21,22,23,24,27,31,32,34,35,36,38,39,40,42,43,46,47,48,52,54,56])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,512,1024,4096,8192,16384,262144,33554432,67108864,268435456,536870912,1073741824,8589934592,137438953472,2199023255552,17592186044416,35184372088832,562949953421312,1125899906842624,2251799813685248,9007199254740992,36028797018963968,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_QM : List Nat := [1,2,8,16,32,64,128,256,2048,32768,65536,131072,524288,1048576,2097152,4194304,8388608,16777216,134217728,2147483648,4294967296,17179869184,34359738368,68719476736,274877906944,549755813888,1099511627776,4398046511104,8796093022208,70368744177664,140737488355328,281474976710656,4503599627370496,18014398509481984,72057594037927936]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 279 279 34359738367 29 35 34359738368 (ofL [34359738369,35184372089856,36028797020012544,1073741824,1099511627808,1125899906875392,33554432,34359738369,35184372089856,36028797020012544,1073741824,1099511627808,1125899906875392,33554432,34359738369,35184372089856,1048576]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,36028797018963967]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[16,17,19,30,14,29,11,44,8,40,12,24,47,35,20,46],[32,42,34,9,96,36,4,45,199,31,92,41,138,101,117,88],[13,190,192,43,97,33,139,134,37,107,110,80,22,78,115,146],[158,155,55,95,235,239,210,23,121,102,1,64,209,153,250,50],[105,228,91,147,220,172,76,154,21,56,194,81,195,62,52,2],[69,73,205,177,185,211,49,18,161,167,165,212,233,54,171,90],[163,248,53,70,99,151,169,189,141,230,176,242,244,83,140,213],[120,133,114,135,38,71,159,39,48,61,245,63,232,257,72,162],[98,111,173,204,0,86,122,129,255,247,51,6,75,109,214,74],[137,175,236,238,65,77,148,150,152,259,144,149,254,59,156,207],[252,256,67,112,224,227,261,164,178,202,253,281,89,145,180,208],[237,264,279,280,283,58,66,104,106,143,157,179,187,223,275,284],[94,166,183,219,262,282,339,3,5,93,186,193,251,260,265,269],[301,306,337,394,399,27,28,57,60,68,125,160,196,225,240,241],[249,263,268,273,295,302,338,340,348,381,383,397,402,414,430,431],[441,465,499,500,103,108,132,168,170,174,203,206,226,234,267,276],[286,288,294,300,307,308,311,324,335,341,342,349,354,355,366,369],[387,395,396,401,405,409,416,417,427,429,434,439,442,467,469,479],[508,511,514,520,527,123,246,290,296,303,304,305,309,310,317,318],[327,333,343,344,346,347,350,353,360,365]]
def stop_d_4 := dS 281 [0x85e013250893d6932525d012a2525d1e932525d0137a525d691325089829018508079186859801814c50181684c5290184c2522d014c25079184c259829580185580791868535d5a0181564d5a018155a013de25985a018155a0181685295a0182522d5a01255a079182535e0182450840d16f8518162c4d50829781825798292858572858796857816b50d25]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (dH stop_P 279 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 30 = stop_d_4.length := by decide +kernel
def stop_d_5_0 := dS 1470 [0x8546981dd01546980168c46016868c469801649a860168649a8612dba01246e2d581816269858018166580181686640d58016267586a162670d3d16267ba580126295801862622d58016267982958016580791862675807916865a018125735d5a015764d5a01575ab5d012664db5d0154675a016fd265a01816267985a01575a016857295a012675a079126735d5a0166764d5a0166b5d016854698292c05462c079685469804ad1546e8581816260cb18624640d016f8460818162f860871686f86087c816f867162c4d5c8196f8546297801824622d780124607918d1d2467807918246087818162608980181360801813686088b013686ea013684608290183260822d0132608079183262978192546013688c460136849a865a01813265801813686295801832622d580132658079183263b0c280246701660e2638ba280246798292804698292800a46728079684628079680a462858181626798285816672858168667292858626982928585467285879626285879685467285a1626728150d626728581368672928583260132c82f501330d2fb63b37d28024601bfd6b32601bfd50d326018150d326016b50d326e2d5816b326f2d0181326f2d016b3260cb6b32467806ed16b2678016beb26087816b882608781818826778150d882678188249a86285816b326cddab1320a6a903249ec63b03482ec60348249ec6,0x7d76a16267c7d6a1626ba0181246ba012e0d46ba01249468bba01246d2eba01246ac7ba0126ba012782f467ba01d0d269829018459829141e546798290cc4698290cc0a46798ba014698290182467290cc246290cc20a46079186845734d079684607918682460898018166080181686608716804d66ea9801646ea01686460840d016260876a16267a1d01626087ba0126ba0129b460871e962608290186260822d0162608798290160807918626087079168601814c2501814c626798014c5701684c5729014c26707914c26acd0168546ba01925469829019546079196]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 30) (nx := stop_x_4) (dH stop_P 279 153 [0xabfeaafe2a2a96fec8feabfec9fe96fe12bf707fe07fe85fe07fe07feabfe8bfe12af129fd96feeefed1e5c9fe12bf12afeefeda6fe8b0e21fed21fed5dd6bfe5a112fa9fe3aaafeedfec8fe121f907fe5aafec7fe11ff71fe62fedc8fec6fe79fed55125f124f3e9d0e2b77d0e0afe97718fe5a79d5edfe121fc7fec6fe1e9bd2b99d0e0afe5d5dd78b75a7afed85fe7afe07fed07fe0e055707fe07fe0e2bd2b08bfe8bfea9feda9fe71fe79fe71fe62fe79fe71fed79fed5a5dada3a78fe78fe3a0d95fe5]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 := dS 1237 [0x801813e0e6083ed181326ea016ee3467a1d013b0e6a1d01813268ba1d01326080181bad26080c01812608a3d01812608775d01360801812a26088b012a26ea012a24608181e93260871e953d26088b1e93260871e933a60893da9032608018137a6088b0137a6ea0137a46080181380d60869181326711d6913260811d691326083b6932460869132e0d608093869326088b69132608d2d69132608f8d6932460875ed13263b91d0324611d91d01326f8d91d0324608780130d26080120d30d260893d03482601320e2463b0370d246d2d01370d260801320e26f8d0370d24693d0132f1d60821d0181f96080181bcf96ea21d01f946ea01bcf946018120df9260821d018136080181bc36088b01bc36ea01bc34601932372f46c8d2d019326018a4d193260181932f1d6023d132f1d6023da4d132693d01db3260a4d19132601819db326023d1db326012a28c46012a249a861e93249a860137a8c460137a49a8669132382f4611d69132463b69324a866913249a860c9330d24693d03482460c9ffe25460c93d52f246f4e0c932460c934824960aae1813265801811bd265801813cad601811ee32646e01813260d3d1813265801812a2658018137a60831d018326082dd01326080cb183260840d013f86018132c4d61c15fd254615fdc0d2546087818176d26785a01812645e0181246980181684670cc16846380cc6845,0x5ae18124609ed181246bb9ed1254604ae125461c57e12546dbd38012a2617d70153d2670128d53d26dbd380137a63b8949e32463b8989e32463889bb324608181304d2675e018132608bcd018126080181dfd26080dd0181260801811bd2608181afd3260801813cad60]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 30) (nx := stop_x_4) (dH stop_P 303 34 [0xe596bd97fe07fe07fef1fecafef0fed6beffe6b18fec5feeaea3ddd3d85fe07fe7afe2a8a111eac]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 269 = stop_d_5.length := by decide +kernel
def stop_d_6_0 := dS 1545 [0x269a013249608016b32608016b8832708018188327ea0188324770150d32670150d883270188328c4701883249a8758016b32658016b88327580181883277f2d013267f2d0188327016b32f84770cb8832470cb88320a4708718832f8778016b24678016b882477801818824709d7801eb882777801eb88279a02d78012678018828bd479a3878012678018824947087781882608781eb882570802d781882470878d818825708387818824778150d8825477819188254778c91882547387818824a87016b624628016b3247087281883277285818832772878188247b0db8018324774d018124628e013546c8b8018324740db801324770b7d13247a9b80324947013dfe54618e01354638b80693247b801330d247b80348249473889b80324738eddb803247bab80125473852d012466cd52d01546ddd52d015469852d0154652d01685466cd52d016547ddd52d0165477ab13246ab1320a46abc8e132547cddab132547ab0eb325602dab0324638ab0324678ab12546f6d3803482473b0132ec6013249ec638a90324ec76913254ec70134820aec738034824ec73c01813463c01349468b3c01346383c0164678e016546018137b463b0137b46018fe6546380167b4638b803487b47ab137b546ab74d125467018a262f24701818a2463b018a246018a249468b018a246d2d018a246383c018a4638018a7b4638283c0346,0x29285862547285879625472816d4d546285a16254728150d62547728162f847798280134798280130a477280136847729280324729280320a47728581362728581368547292858325477287807c12772807c162714d013249670132282f67013eee2fb7018132fb68b0132fb67013482fb70dae132567003d7c1327737d280124737d280120a4707ae1354607c1ffd254707c1310e5476913254fb7707c13f3d277013f3d2fb7018118d246ab7c1325473828ab032472878ab12547013249e4d6d5e013246d2d0132e4d6018160d2460160d249468b0160d2464b016b324778016b3247e2d016b32479a0181326016beb3269a09d013269a01328bd69a92e013269a8b013]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 269) (nx := stop_x_5) (dH stop_P 279 583 [0xe4a1a0e0efe0e2c3e51eea2c0a0eda2e3a1e0a2e34e3a2a2a3a3a2a2a1e3a1eea3a3a2e7b2e3a2a2a2e3a7e2a3bea125f3bea3a2a2a5eea2a2a1e3bc7fe2aeaea2e2a3abe1bfe0c0c2eda1e7b2edabe1bfe0c0c1eda30eda32eead0eea311ffc8fe3ac6feaafeda0e25fe3e0d0e0bd0e0b0011dfd0bda0eec65fe0b0b0a3a3a85fe30eeadea7afe2eea0c0eea37afe123f3a124f3e0d0e3b00d3bea3b2aedfed91e49fe50eeadea2a2aeac7fe511ffea53ac6feda95fec7fe00d51a1e11eda50e0a7a1e11eda50e0a85fe001e75fed95fed95fe11df075fe095fe0ba595feba95fe95fe05da95fe0ad2e05d0a1e2a0eea1e2a0eea2aea7afe3bea00d002a91fe3e51eea0eba0e3a33a28a8a2a071fe27fe27fe2c4a4a32fe32fe5a72e4a1e713afe11b8a8a2a78fe27fe27fe10e4125a23fe23fe0a1e7a0e11e3a777aebeb0e7a663e7a8b8b7a7a8b8b1e21e7a771ebeb2e13e7a8b8b1e3afe1a2e3afe1e168b8b2771e4a1e2c08bfed1e3a9eba003e7a0e23a4a4a79fe2eda8e4a71fe78fe3e3ad4ada0add3e3a1eea1b1b1e4a1e27fe3e3a3dfe3dfe4e3adada6e4a2dfe2dfebaba20a0a2dfe2dfe0e20e3a0eba771e2dfe773e25e31eea33bbbb1e0a1e38b8b3e5a665a5a7a7a1e3a27a00e4a00e4a3a3a2a2a1e3a1eea3a3a6b6b1e0a1e3a2e4a7e3a6e4a0e2a2e3a1e4a2dfe2dfe2eba2e4a0a0a1e3a0a0a1e2dfe3eba,0xdd5add5a007e5a001e5a00d5a5d154fe0239b9b2a0e0defabfe0afe92a296fedaabfe96fe55d5ad0e0dadac9feda4a4a0eda1e01e74a4a000eea0e4a1eea1edadda6e4adda4a4a0037d2c]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 1536 [0x62f8547c816f854a87389810d016479885d01654785d079625474b018162470181d1d62477818162467801816247ac018132698018134601813684670e5d13684701368e0d46ac8b013262cd0132468b01368463884d013684738094d13684701368494629018324622d0132460791832460801813627087980136087013686013689b46080d813685708380136847ea01362470872901327087079132798019135470191368547290193254712d0136846980c9135470c9136854778c916254738013684a87013628c470136249a875801813627758013686729580132775807913272c01368547292c03254704ad13254728b1dda13247016dda1324728c1dd813257016dd8132573828b1d132473828c1d1324738016d13247280132c6d4740d28013247c82803249473828032dc638280ad03247280132a6d4770c28012470c280120a47280593249472801330d24708280181327ea28013247728f2d013272801328c4728013249a87285801813277280150d327728e8581327731d280324731d280320a4738c82803f84728780181247287801249472801816247d9d016254772801d0d62701660e254779828016479807e016547728016864798280168547280162494738280596247ba28012547729280624798292805469829280254772807962472807968546280796825477285816269828581654728581686547,0x75801686675801686277c85801627586a1625470d3d1625477580591627ba5801254772958016279829580154775807916275807916854755d95d01654795d07916547099e16546019fe654675a012535d5a0154664d5a015465ab5d0125475a016fd254775a01626985a015465a0168546295a0125475a0791254735d5a01654764d5a016547b5d0162547982c0165472c01686547292c0625472c0796254704ad16254726e0162547e8018162477e801d0d6273898e801647e801624947e80158d5467e858162638062d6246018162f847701686f84770cb162470cb1620a477c8016f847087162f86081686f854708c816f8547162c4d54619162f8547c91]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 269) (nx := stop_x_5) (dH stop_P 309 725 [0xbabd998b8bd277d2771acd1fefbfe176feaefe19dbad0d9fafeaaea0e7abab2b77abab771e2dfe66707fe07fe0e790e055707feadfe772b2bd0e2b0e5a2ebaeaaa2a159ff8fe8b0afe2d0fe0c3fe2d010ff2cffe00d001afe1afe7d0fecffe0e2bd2badfe1e762fe02b0ddbd0db8cfe0d2b2b3e0557db0acac0adb7d3a23a07a7a2eab1b1b3150f1e2a552a2a3e50eea58a04feacfecefe14ef5aaea557eea332a2a221e2af7fe38a2a331b1b0afe0afe2a0e04fe1e2a14cf142f04fe2a02eebcde40fe7b7b5eda2205eebc2a2a4ecc21fe21fecdfe27fe7b1e1b149f141fd2a32e2a148f140fd2a1e32ad0e2a2e4af6fe13ffd2af7fe14cf149ff6fed59b02fe1e7d3770e37702fe02fe0e98b8b902fed14bf1e8b2ffe97ebc14bfd22a2a14af6adfa10ef0d3d0d2a2212a6b6b2dbebc1a2a2211a2a22a55145f2acdfe6adfa42fe3d53142f141f13ff5d718fe18fe07fe8b8babfe3e8b0e0afed2e0afe96fe05d3d0d6bfe126a011dada39da112eda2e13eda443737d3512bf124fdababa00a3fe0e4accfeeaaafeeffe003da5adaea5eadada5ccfeaaea154fe54fef4fed2a2a54fe54fe13bff3fe2b78a2aabab11139ff2fe0afe8b2a24b4b5a1a1a0a54feda513cf0ad25a13bfcbfedd1acafe1e11a11aab1a139f97fe0dd1af1fe9e5af3fef2fecbfe97fe00f0fe007fe07fe550e0effed0e54fedcafe45fe5adf1fe5a,0x7718fe16cf1e07fef2fe8bd3fe18fe1e8b0e0afed2e0afe71e07fe907fe90173f0172f5dd25ad00dbdbd5fe18fe07fe07fe9d25a592d4fecbfed2fe05d5ddcafed1fe145fe1fbfe5aab16cf97fe50fdfeddf1feab5aaefe191ab3afe27ab0eac2abab1e28b8b5e5a8b8b661e5a97795e0916af77169f9fefe9166f9003eaadaeaad2b2b0e7acac0eeb5a5a667e9d0afe0afe0e976fe76fe0afe8b8b167f92277d977fcdd0baba2b2b95a9164f718fe18fed3fe918fed2fe18fe18fefdfe1e9f0fe0160f15ff1e53eaad2eaad2b2b0e7acac0eeb1e15e9bd0afe0afe0e976fe76fe0afe0afe2e9fcfe911d5a5050efada]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 1496 [0x80cc62463898016846980164946016864946016862494709016249640d01624676a1624607d6a162547c7d6a162547706a162470b0181624770b0168647701ead624701ead620a470162a6d4670158d2460158d20a460591816247ac7059162705936d6254770591d0d627798059164705916249477ba0124609ba012547ba0d81254738ba01246ba01ace2547ba01254692f77ba016247acba012547ba01d0d2547701e9624729018624622d0162467982901469829010a46982901d0e54798290154c1e798290cc5469829097d154798ba01546798290124798290120a47290cc254607918624645d791625477916296d5477079168460791680a4634d079685467079168247baca0125479829ca01547ca0791685470801816260879801660870168660816804d6547087016862708980d81657080d81686570838980164708380168647ea016246087c801627086a162547a1d0162547087059162708ba012547081e9625470872901627089829015470870791627080791685477014c257014c62698014c54601684c54629014c254707914c2547acd0162547980191654701916865473801916247c80196254705919625472901962547079196254783d019162471dd0162547980c9165470c9168654738980164a8738016864a8701628c46016249a86ba01254a8798290154a8707916854a87580181626798580166,0x78580181260132b82f46013249b8d6c5e0132463b0d7d324601bce3246b2e0132463b056d324629d018162470e7d1816247e2d01816247f3e0162547b1dda1624604be16254745d55d162547ac018162652e036d1624707be36d162470181d0d626980181646981641e5467980cc1647980181624745d9816546981696d54670cc162470cc1620a47018168646d7e1686546734d01686477016804d6470181686247b1d1686546c1d16865467980168460cc168546734d0162479801fad546c1dd8162569899d015463cd01624638b1d1624638c1d162460162c6d462cd01624638980cc6463898097d16473]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 269) (nx := stop_x_5) (dH stop_P 374 895 [0x522b1fe2a2a1a2f19df2e2ad8fe170f2aacfe56e2ad7fe16ff2a98fe1eaa99fed4fe13bf0e2a8a8adcfe2a2ab3fe6b6bd5e2a7b7b13af2e7b2219ff7b22abd2a6bdd1a6e5a1e1aababd20e10e1a1e1219cf2d219bf2dd111a4e5a1e2a19af198f0e2a551e2a189ffffe2acefeabdbfe2a70e2a188f16cf139f2a226b6bd5e2a7b1e32fe0e7b138f7b22d32fe3e11a1a77d50e1a197f196fd8fe189f3a3aeaf8fe14efea187f186f4eea99fe02fe9b9b8b0e7d112f185f02fe0e7a5fe0e702fe188f98b8bdafea9fea9feda9fe184f02fe0e8ba4fe8bd7dbdb78bd0fe01afe07fe112fa6fea9fe21fe112f110f2a194fa9fe6bfe2a193fddda0ebafa2eba22cffe0d9fe3ad07fe0190fd22ad222a2a9afe02fe0b1fe07fed2d180f155ddb99fe10efd3add6fed6b2ab0fe11affe188fd182fd6b2a17ef121fe10e507fe07fe7707fe1e59e05e5d6e502fe185f702fe02fe184f07fe02fe00d6fe02fe02fe182f1e62fe02fe02fe5e5d5da6fea6fe0e7110f110feb115e7d2e21fe8b8b6bfe6bfe21fe181f21fe1a1a1edbd505babad0dfa2771b0fe2a2affe117ef2a6b6b21fe0a0a8cfe00d0d146fd00a0ad552a1a2a27a11a2a217cf2a17af17bf2a179f55dd22fafa42fe3a3addda3a3e2b55d22a6b2a6b176f175f170ffffe55fafeea55ccfeead0eea16bf165f0eead4fe18fe62fe62fef3fe7164f18fe0e78b2e7d2e2b,0x552eea5187f550e30e3a0eda2e3a1e0a1e6a336b6b3e0a0e32eea6b6b0a0a3e36b6b3e0a59fed2a8a177faaea3aabac775a5a0eac0ebbab0e2b1aabab73afe4e2aea2a6eea2adada2a2aeaea2a2a3e5eaea2a2a2b2b1a2f1e2a2b2b1e2a197f176f8a8a2ab5fe774e1aacac2bddfe1a1e9dcfeb3fe2ab4fe8ab5fe19df0eac2abab1e20e7acac2abab0022b4fe19cf728a2eecfe0e2ab5fe0afe0afe2a2a19af2a2a221e2a196f175f04fe04fe8b8b7e5adbfe2a78b0afe77dafe2b5fe198f8b8b5e5a8b8b5e5a1e62a2a1e72a2ab4fe71e2d0e8ad84fe2b2bdffe8a2e5a4e11e71a1a2771e11e20e5a0e3a0e00e0dfe0eac2b2bac0e7a3e2b2dada221eaa1e5a1eda2b2b0e5ababa0e8a1e3a553e5ada0e8a1e7bdadafa2eda221e7adffe0e5a6eac0e22dfe11dffe1e5a1e7a5eac0e7a0e5ad1e5a221eac222a2a3e7b2b17af8a8a2b2b7b0e2b2a2a2b2b3e7b0afe179f21fe21fe2b0e7b0eda50eda1e2ab2fe174f2f9fe0e26e2a1acfdefe0e22e2ad22ad25a05d9fe173f77270e23e2a0e70e8a1e2a4e74e2a3e7b1e71aaf2a1a5f2a01a3f2ab3fe2a1a8f7b2a2a9afed5feb3fe2e2d1a7f2d25a1a7f225a1113cf2e5a22dd25a0e2129d2121a5f1a3fb3fe27d2dababd0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 := dS 1586 [0x4701348249a87ea0132a8647d580181327580e7d18132727d580181327580181388d27e2d58018132758018176d327aa580181327c858018132740d580132675806a132770d3d1326090d3d1325758059181327758012a260958012a25775801e9327a95801813277580137a609580137a57013efe54675806913275801330d265801813482778958013270d3d1325a87c8e9d013257e9d05913257e8013c6d46e8013a6d4608e80181327eae801324738e801f9247e801328c47e8013249a87e8580181327018132f4d60132d82f468b0132f4d6016de324601817ee246018133d2463b0133d2463b062d3246014ce3246a2e0132463b046d324647d01813f847e8d018132631d01832462dd0132460132a82f460cb183246c801813f84740d013f84638013f8dc608018132f8708731d013270870cb1327087c8013f8770132c4d631d01932547c80193f854795e013254747e018124638f9d01346e6ef9d0135470132e82f46013249d8d6018143d2460143d249468b0143d24601fde3246e2d78018124778018176d2477806ed181267801812d1e678fdd018124778018166d2477898e01812477801814de24765d78012561cc878125471c785912547c8781c0d254778591c0d25470978012496087801812608781c0d256ea78012463878019124783d78019124778fdd0c92547780c966d2547780128c467801249a86,0x380191f924783d0191f924721d019135470191bc3547018db3246080a4d1326080a4d1db32708018db326080181db32711d01db32670191db327c2d0183246c2d07ad3246018c932460c93fd32547015ce325470c93952f2547c91304d25470c966d3254707adc93246aa01328c4725d0132a86aa013249a870c9132496c801328c47c8013249a870c0c9125470c91bad25470591328c4705913249a8775d01354a8712d012a24638012a24a87381e9324a871e933a54a87a90c9d1d2547a901328c47a9013249a8712d0137a46380137a4a877691324a87691320a4a8738691324a8769da1324a8701330d24a8770c93482470c934820a474b0c94825471cd0c934824709bec93482470dac9348247380c93482470134828c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 269) (nx := stop_x_5) (dH stop_P 433 592 [0xda3a3adada8e3a94fe3a3a4a1c2f0eda5e3ada3377fe3ada3da2a22a2fa1d0fa7fe51cff3a1cef2a21e1a20e2ad2ad2d1a1c5f1cdf6a8afe4a1ccf33a1c8f1e1a20e2ad2ad02fe02feddd31d102fe0a0a2a1c7fddadd1c2fdd1c2f226cfeda3adda2eba4e9a3d5d3d35177fea3adead331bcf0e07fe307fe174f1e390e322173f907fe07fe307fe07fe307fe307fe172f0033d0e36a6a51bbf07fe18fe1e12fe99d2e12fe5a70fe518fe99e2fe307fe18fe1e10fe99d2e10fe5a66fe10fe10fe0e5a10fe10fe5a018fe02fe02fe0e518fe1e502fe5518fe002fe6a3a3baba051accccdada1e7a3e71e8a392fefafe1b5f1eea331eea6a6a3ecc6eda6e1b1e31e73e31eea2a2a3e31eea6b6b336b6b1e0a3e36b6b5eda1e2a3e35eea7b7b5eda1e31e7b330e7b3e0a1e34aea335eeab6fe38a2a1e31b8f38a2a2e32e7b1eda4a334e4ae1fe38a159f4aea31e8a1b6f30e2f9fe4e23eda0e3b6fee1fef8fe1b5fd3d9b9b02fe9dcffed07fe0e007fe4e7adfe9b01e3d38cfe022a3e51eea0a0a1e321a0e6a1ecc3e3a331ecc4e3a2a2a3e3a1eea2a2a2e7b2e3a2a2a2e3a8e2a0e34eea5ea3aea5e0fe1e51eeaaa4e5ea0e5ea5504fe8a8a0e504fe8a8a50e155fa505ba5d505ba5d7b7bdada50eda55eac6feeadea14ef3eea16bfdea0eba1e51efa0da0ebafafa0afa1eba225e0a2efa1e5fafa3afa4ffe0eda3e3a85fe553a5,0x1e0a2abbbb12a6b6b20eea0e2a1eea32eeae3feead0eea4efe4efee3feb7fe3a3a1eea1d2f0eea3a1d2fb7fe33995e0b7fe1e4efeb7fe3ad3a0ddd0e3a0e2a3a0e2a0e32eea2a2a21a22a2a2eea3dada3a3ada]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 := dS 1636 [0x1e93247081e933a54708701e932701e9329b4708a901813270811da901327080938a90327eaa90132470870137a6080d8137a5708380137a470137a9b4608701380d60876913260876913247087691325708691325cbd708691320a47080969132570869d813257083869132470869da1324708691327bd47085ed13254708706913270691329b47791d01324791d01320a4708791d0132791d01327bd470801330d26080181348270811d01348270801330d247080938034827ea0134824708789013278901329b47701370d24701370d20a47c2e01370d247013c52f70d2473801370d2470da1370d24708701370d2701370d27bd47a1dca01325708691329b4791d01329b4701370d29b470801813e1d27ea013e1d24708018132f1d711d0132f1d608018120d26ea0120d2460181f924605e012546080181f92608721d01f9608701bcf960821d0d81f957080d81bcf957083821d01f947083801bcf947ea01f924621d01f99b4601bcf99b463801f9e1d2470801813f92708721d013608701bc36080d81bc357083801bc347ea013f924701bc39b46018193246023d13246c808be19324738c80193247c80da1932470c0191254783dc8019324754e0191254708018193260801819132708023d132608023d1913270191fd13257ea019132477019132f1d738019120d24783d019120d24721d0191f95470191bcf9547,0xf2e890132477890132e1e7084b0181327080181d1d32708b0d018132708013d1813270847d01813270829d01813270801813261e7080e7d18132708fcd01813270827d0181327080181388d27080ced1813270878018132708e2d018132708018176d32708018120d32708023d18132708018a4d13270811d013fee270811d023d13270811d013ce3270893d01326018120d24608aa018132708018132b97eaaa01324709ea01326ea013362f247ea013bee24708c801813270840d01326eac801324708706a132706a1329b477a1d01326a1d0d81325738a1d013247080b01813270870bc80137080132a6d6080181323a70870c012608059181327ea05913247087059133a70875d013547087012a26080d812a2570838012a247012a29b460871e9326081e953d254708d81e932570838]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 269) (nx := stop_x_5) (dH stop_P 470 588 [0xd9fe07fe2a9190f099dd20af0e92ffe20af1d0a3206f9b9b889e7e9fed77fe9b0e7d31e737d205feae8fefa203f206f9be7fed28a8a1902fed204f9912fe12fe2ffe9204fd22a2ad20e4a92a9201f9e7fed200f9907fe92ffe9ddbdb200fdd502fe9b1fe07fe52a1fdf1fafea1f9f9771f7fd01eefb9fe1fbf6a2902fede6fe9910fe10fe2ffe9e6fed22a2ad20e4a92a0e9b02fe77d3770e3702fe75fe75fe02fe75fe02fedb8fe75fe02fe18fe1f0fdd32a1caf02fe02fed1cbf6bb9fedb8fedd1d102fed6bd75fe75fe02fe18fe02a00d0e002fe02fedd088d02fe1e6f02fed02fe0e51e6f3ad551e9f2a52ada6a0e202fe018fe2a0e0d3da22d8a202fe2a21e5f0e20a2d2a20d02fe02fe2a22d002fe2a02a551d7f1d6f0e9394e71e3a1d6fd55eaeae5fe4eeada0efa5eba221e2a3e51eea993e1221e3f1e2f3a3aeaeae5fe4eea902fe7799d115f90e7115f0e702fe98b8b99c5fec5fedc5fe90e8bc5fe9115f7ac5fe115f7a2a1e1fc5fe22a1e0fddda6eba0a0a771e2a773e91e2a8b8b1def1ddfd902fe1e7d3770e37702fe02fe98b8b0e902fed1dcf1e8b2ffe91dcfd22a2a1dbf6ad223e1b8b8b0beaea3e4a2eea0bea4aeaea2e4a1eea1d9feaddadea2a2daeb2a331eea1d7feaea1d2feaeadeaea3eaea1d2fe3fe3a3a0eea1d6f0eeab7fee4fe0eea3a3ab7fee3fe3dada6a0e0a99dd1e0a92a2b9192a6b6b2,0x2a002fe30ead6cfeeada7fedddd3eaddd5ead8afe14ef143f3a1bdfe0fe1befe5fe3aeae4fe4efe4efe1d8fe4feea7953a4efe67fe67fe1fef1eaf5e3aea1e3a1e4f1e3a1d4f2e3a83a3a5e51eeadada6a4eda6adada6a6ad3ea20bf0e91b6f9b2fe883e930e92ffe96ada33]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 := dS 1575 [0x473884d6a132473894d6a1324707d706a132706a132582f4770c7d6a13270181bad2460c01812463b0c0124642d018132473b42d013247a3d0181246a3dbb012547775d0134601812a2467d5d012a24770e5d12a247012a2e0d46bb012a25471c012a2547012a249468b012a2463884d012a24738094d12a247701bde3247701ede32470181e932477d5d1e932477e5d1e9324717d701e932701e932682f4770128de9327701e953d24717d0153d25470128d53d254701e932e0d471c1e93254701e93249478b01e93247701e933a47a978018124738a9bb03247018137a467d5d0137a4770e5d137a470137ae0d46bb0137a5471c0137a5470137a49468b0137a463884d0137a4738094d137a470181380d463b01380d460691813247702ed1324770e9e132477d5d69132477e5d691324702ed132547d5d691325473b06932463b06913247069132e0d471c691325470938069324706913249478b06913247d2d06913247ebd70691327069132482f47704ed6913277dd01330d247f8e01330d247780130d2467801814824705dd2d013260bbe132460901330d24738bb034824705d0132496890181324777dd01324778dd0132478dd01325473b89032463b89013247890132e0d4789bb1325471c891325470938890324789013249478b89013247388984d13247388994d132478984d132547d2d8901324778901ed1327,0x97d18132470181304d24708ed18132470bae1813247bcd01812460181dfd246a7e018132470dd018124601811bd2460181afd324703ae181324701813cad4601813e0e4603ed181324767e0181324727d78018124778018188d247018132d1e601811de24601812fe24608e018134601813c62f46f7e018124601816fe24654d01832463b54d0324601841d32463b041d324682e013246bb8ed13254774e65d01325765d00be132571cf9e132547090132c6d6090132f82f60c3d13249640d58e01324740d0aed13247013291edc6018132dc6013291e46013249dc68b0132dc6706a13b0e4706a1813247708ae1324770aed1324706a132e0d47bb6a1325471c6a13254706a13249478b06a132473809ae132]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 269) (nx := stop_x_5) (dH stop_P 536 658 [0x2eea336b6b5edabbbb2eda4e4a232a015a5a6a6a5a5a4eda0e3dada0e30eda0e3b2eda1e4a0e22fe8a8a2ac2fe322fe22fe335e7b5eda2a2a0eea0e33eea337e7b5eda2a2a3e7b3eda1e2a6eda6e2a32aea32a2a1e22fe032a113da7bda32a111acf32a0defe3e3209f552a3e3e9fe30e2a8a1e3f5fe3e7bbb3e3ea2a57b7b84fe84fe550e1b2e4a207f51b4a5dd2d206f322a1b1b1e4a3e12fe205f1bbf04fe2a12fe9222a912fe12fe20e4a970fe92a21d23dfe3dfe12e4a12fe12fe1cff27fe7b204f12fe3dfe2a7b6e2a21d70fe0222a22fe22feea552a3e8fe3930e921df3992a521cf9921df21cf2201f2d22a5d5a91a1a0552a9557b1cefda552a200f2e7fe04fe8a23e10fe1fdfe2fe04fe2a10fe9222a910fe10fe20e4a966fe66fe2a2110fe10fe8a8a12e4a10fe10fe1ccf10fe7be6fe10fe10fe2a7b6e2a21d66fe1e30e2a2e4a1faf38a2a1e30e21e6b26b4a7b7b2e4aea551f9f2a022022302fe02fe302fe02fe0016b116f33116f0e6b1f6f1c9f116f3e6b116f6b0a0a4a4a6b0a0a26b4a4a0551f5f2a013b9fe16b6b551c8f7bda0e5b8fe2aea551f2f2a002fe302fe02a5018fe02fe502fe91fe552a1e51ecf0e52a2a552a2a0eea6b6b0e32eea2218f51eda30eda2a3eaea29921e00e84fe1e6b336b6b84fe84fe6b6bdd226b7b7b0e84fe2a300218f1011d56b6b7bda0e52a3da550e12a3eaea18fe50,0xea32a2a55ea30e2a4a217f5ea32a2a55ea333a2a3e3215f30e2a8a3e3214f552a33ea2a0e50e1b2e4a213f55d3e12fe212f1c0f04fe2aea552a211fea32a2a3a553e10fe210f1bff04fe2a1e30e2a2e4aeafe38a2aea5520ef2a2a3eaea04fe8a8a5e51eea3e51eea2a2a3a3a2a2a1e3a1eea3e3a1eea1b1b3e31eea3e51eea3e3a1eea1e2a4eea2e2a7b7b2eda2e7bdada2e3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 := dS 20 [0x18dbe32460181ce3246]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 269) (nx := stop_x_5) (dH stop_P 548 8 [0xe32eea1e5eaea]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ ((stop_d_6_3 ++ stop_d_6_4) ++ (stop_d_6_5 ++ stop_d_6_6)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append (LevelN_append stop_l_6_3 stop_l_6_4) (LevelN_append stop_l_6_5 stop_l_6_6)))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 902 = stop_d_6.length := by decide +kernel
def stop_d_7_0 := dS 1595 [0xb8012a2547b81e932547b801e932540838a9b803247b80137a547b801380d547b869132547b806913254087b8013482408b80d83482540838b8034824789b801325408eddb801325408015de3254738b80132f8408c8b8013f854083878b801247012de254698b8016547b801686547b8016862540838b8016247b80591625408b8162f854752d01254652d016254798b8013547b8013685477b81883247ab132546abb8132547b80eb88325702db80883247ab032546ab08832547b801eb325738b8088324778b81882547ab0132547f6d38013247f6d013482540801913254701320aec60c91325470d81325ec73801324ec70da1324ec7a9013254ec0801348254ec0873c013463c0d813547383c013463c016546383cb80134770137b460137b0a46380137b460da137b460167b546018837b54738b80137b47b8013487b5408b818837b54738b801327b408c8b80137b54083c0137b5473874db80124774db818825477018a2467018a2547018a20a4600d018a2547018a73d254781d018a2547018a25d9470d818a254738018a24638018a25470da18a2460b018a254705918a2547e8018a2547018a2f8547b8015fe8a2540838b8018a2473c018a5463c018a2547018a7b546018a27b5473c0138a5470138a7b54728b8003d3254083828b803247c828b8032540828b88832547283c013547280137b54728018a2547,0xc9188325408380188324a808758018832701883d4d547f2d0132547f2d01883254082c0188325408019fd325477018832f84089a0132f8570cb88325470818832f8540877801882479a78012569a7801882577801eb2567801eb882577801eb882540802d780188247780d818825408387801882470878188254778188254a877018862479a01625601eb62567281883247287c188325408281883254fb087280188324089a280132572801eb32570828188325408285818832540828781882547b80181324788e01325470132d62f547b801aad3547b80134bd547b8e01325477aab801324080bed132547b81c0d32547b8013249477c8b80132408b80108d3257b806a13254080b7d132547b80b7d13254080cb80125470ad0132547]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 902) (nx := stop_x_6) (dH stop_P 279 2513 [0x4a1eba6e4aba0ad24b4b5a003e41e040e0d40e4a440a0a8a5a3c3c5a4b3a00aba4b3e01e0a1e3c3e44e0442e02e0a1e3c2e41e00e4a2eba220a0e8a0e4a0e0a0e4bfe1e13a6e4a003e13e0d10e4a111e05e5b1e02a772c1e5b02ee01e0ad772e2ad0e2a7afe2e3a0e01e0a2a2a0a4e2aae3a3c775e2a2e3a00a2e0de6b0e04a4ad1e0a7b774a1e6b08ee03e5a5e3a7e5a8e72e3a0e3c0e5cfe3eab4e3a0eba2eab3eba0eeb5e2a2eba2e75eeb7e5a4e0a005a5a4a4a0e11e3a7afe0e4a0a4a4a3c774a1e17e05adadaba03ee11ebaab5a5a0a26e1d0ebad4aab5a5a2e2a0e0a4eba0a0a2a2a0a4e10e0a7eba0eab772e2a3e0a3aab5a3a03ee1d6e0a2e107ee0a771e14e71e4a5e5a2e72c4a4e5a001e4a0e3c0e1c3e11e3c5a5a2e00eabae72e0a1e1a1eab0e1a3e01e0a0be5a6e75a5a3c5a1c1c5a5a0110a0a0e4a2eba71feab0a0a79fe5a0a0a4bfe4bfe4a4a1eba6e4a7e01e0a0e04a4ad1e0a1e2dfe05ee02eeb2dfe2dfe2eab7e00e0a3c3c774eab7e04eeb112eabbe01e0a1e01e0a1e5a0e04a4ad1e0a5e5a0bee01e0a1e01e0a03ee5ade01e0a1e01e0a0e2dfe0a4c4c0e3c4aab4a4e06e3c3e01e0a1e1c1e01e0ade5a5e021eba78fe42e0a6e15eba4b4b3a00aba000e11e0a11000e4a1e0d4a4a1e0a0e40e70e02e4a0e4c0e4a3e400e4a4b4b1e041e02e4a4e4b0e4a4400e4a0e1a1e11e02e4a3c771a2e10e1a,0x1e4121f400c7fe103e12e03e13a3a000e1a2e0f3fe10e04e1a2e0af2fe10e0a1e3a7e01e0a1e01e0a177405ee01e0a47740efe110efe8e0d011d0a10e0a2e44e1a0e01e13a3a1e1044000e11e3a112e3a0e40e3005500e12e3a0b0b0e00e10e40a110eba442e0acbfe10e0a0e3a2eba003e13e0cafe101a1a0e7a0e12e03a3ad0a10e0a2e41e10e02e0a1e4d103e100e14e01e0a1e41e15e05e14a97fe1e0a0e3a2eba220a0e6a0a0e20a0e10e4a0e0a9a4a4a220e4aba0ad21b1b630fe30fe115ee19fe00a2e00e0a2e90e0a2e90e04a4ad1e0a977994a96fe905ee017ee0bfe00330e4a2e3a0a4a4a5e00ebadadababadada20eec0e4aeffec9fe7eba31eba9ababad0eba3a3a0eba0e3a233a3a2120e0b0e4a9a3a1e0a0e3a1e0aba6e0a8a0e4ad5001977d8a2d1003a0baba0a1ad5e01e2de008ee2d0e1b129f1e3a2e1b1e3a1e47c7c0e3a129f0e4a24a4a1e7c9e03e41e21e43e21eba0e2eefe2278fe04ee4d0ebad4a4e20eba2e1b7e01e20e03a3ad1e21e2dfe3e02e23e05e2dce24a40a0a0e4a2eba220a0a71fe2dfe0a0a78fe40e0a6a0a43a6e4ade35e8a03ee08e3d14ee3d9ebb05ee0de6a5e8a1e6a4e8a123f8a8a4a440aae6abbbb3e6ade35e7aae38a8a07ee0a2e06e2b1e01e0a1e6d60e03a3ad1e0a5e5a5e02e6ae033446a6a40e0aae7a1e040e00e4a0e04aedfe0a0a0e4a2eba0e48a8a0a0a79fe5a0e,0x11eeb111e72eeb0e42e1c1a1a0e10e70e12e1c773e10e70e11e74eeb1e41e11e1c5e12c0e4a3c11a0e112fe992e4a0e40e64a1e3c0e11e4a112c4a5e7a99221e4a5a5a0e4a1c117a5a1a27a7a1a414bfe4bfe14aeffe220e4a4bfe4bfe7e1f6fe0e10e4bfed6e4a2c0e4a3c11a0e110fe992e4a1e4d44a1e3c0e11e4a111e70e10e4a770e4a1e72e4ad775e1c3e10e72c4a5e7a0e4aabfe0e4a0e10e4a11d007a11a3afe7a7a1128a37fe37fe2ad0e91fe7c7c1a40e1cdfe14bfe197fec9fe0e4edfe44143f0e4bfe1e1d91fe10e91fe22d1444b4b11001d44b4b1101a1a5e05e0ace7a7e05a0e48a8a5a5a425a04b0a112eba220a0e8a0a0a4cfe0e0a4bfe4bfe2e10e3a4eba7e01e0a0dee107ee0771e177177111e72eebf5fe171a1a0e13e7677aafe0e78b8b771e18b8b3c3c5a5a1a112e8b22a2a2f4fe18b228b8b124f5a8b8b10e8b71e5a26623afe26601e1baba5a5a10a0a112ebaeefe20a0a123f8a0a0a141f10a10e0a0e3a4ebad15a5a267a2663e09e5a2e721e77a7a1a1a7e01e0a0e03a3ad1e0a1e7a05ee00e0a7a7ad77d2e7a9e01e0a1d711d3afe4e1000e7a00112e00e0a2266d622d007e1771e10e7111e72eeb0e1c3e10e75e1c20e78b8b3e48b8b440e0bff118b8b990bff28a8a20e40e60bff1e3c1e10e0efe112a2a3e013af2a2c2c004e2ad2a00d0a5e40dee1d00d0a2a2a0a1e45e100e4a0e02e0a,0x1e51e7a5e51a7a7a03e51a11001ee51e1fafa10ec0fe2e7adc0fe0e01e11a1ad1fe1a0e16e1adc0fe100fa56ffe0a0d1fe1a01a1dda11fafa4e7aaefe0e1a0e16e1ad6ffe2e46fe0fafa56ffe0a0fbfe01a1dda11fafa2e7ada2e7afafed0fe14cfe0e10a2e7a0e1d6ffe2e0ad00a1e055dd0a0dd0e0a1e7efe1e0d0d07efe6e051a1a0e03e1add0c9f005e1a1e2a2e0aaaa2a2a7723e2a1e047fe47fe2a00e2a0e0ad1e2aaa3e2a72a2aab07ee15e010bee01eaa7e17eaa01ee15eaa1a5a5a00e51e3a3e10e2a0e2c2e04a4e2a2c02a4a2c000b08cfeacfe98fe2a003b00d0b110e00e1a0c2a2a1a1e42e10e1a5e00b0b1e41a1e10b0b10e1a1e0b0e42e1a0e0b3a3a0e1ad0b0b4a2a7a1d047a7a10d0c8f9e7a3e00e1a3a3af7fe4ad4a1e3a1eea0e4aea4a4a30c6f0c6f312bf1b4a4ac8fe34a4ad54a4ac6fe2a5e4a2a2a2e0baba7e3a226e91e4b2e77e3a3e04e9b2e44e3a440eba1e3a116e3a0e3c1e11e3c0e33a440e3a0eba1e3a116e3ad775e1c3e10e72eba3a3a0e14e3a2299660e90e09e128a8a2a028a0e00e16e3a1e41e12e04e12e3a2e4a2e3a0e30551e3a6e4a14af145f2e3a7b7b3a30e3af0fe4e3a12af0c5f3a0e33a3a553a3a85fe7b3a3a0b0e3a28a8a2a3a014bfd3ad3a3a1e10e3a0e14ea2fe0e33a1e3c0e12e3a0b0b0e3a01444b4b0e1da2fe3e1300339a9a0e4a6e4b2e44b4b4e10044b4b0e177,0xbaba4aba3a2a0a0f8fe4a4aecec3b3bda0ebad0fed2ad0ac1fe33c1fe518fe18fe51e0acfe0acfe4e0fffe16cf0e0dd3e3bd2e3b3e05e3b0e0ace7a2e05a5a07a0e0d3b3b0e03b3b0a7e03e3b2266221125e0d03b3b0a0e0109a9a33b0e01007a7a1e01e0a6e7ace0a03b032332322a16affefed31a2a2a0cae7a00ee7ddbe7a3e1ad392e055d3fe277200fcfe1e098fe098fe0e05e47fe2a2a0a0add3e6ffed0e6ffe2e49fe160f1e49fe1e7a9e00e49fe6e7a1106ee01d2feda10e49fe6e7a1a1a0e16e1a00c0fec0fe0e0defa]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 1676 [0xfb73801324fb7a9013254fb0801348254fb087280132fb7382801324fb08c9d01325fb7281c0d32547728003d13240828003d1625408003d7c1325408c9d003d13254085cd003d13547280cb32547728013286d40837d280125473828013286d40828016286d5408b9d07c1325408b9d01386d5472801ffd254728a5d032547281e93254755d07c132540855d013254fb082801310e54728013962f54728079325472869132547728013f3d240807c13f3d25408013f3d254fb082b0181324794e013246b4e01325472b01324947382b780124772b28132472b287c132540828ab13254728ab032547382b28032472b28781254728ab0132540800d01325e4d73801324e4d70da1324e4d70118d29bd4670160d24600d0160d25470d8160d2547380160d2460160d2f8547280160d25470160d29bd46016b3246016b883247018188324701ade32547013ee32547041d88325479a4b0132579a780132579a013271e69a0132662f579a01aee32579a7013269a00d0132579a019ee32579a01883271e79a7018832709d01eb883279a013256701eb883279a01eb32579a02d013269a02d0132470188328bd47012ee325479a0d8132579a38013269a3801324709380883247018832494708701883270801eb88325080802d018832408080d81883250808380188324080150d325470150d883254080191883254080c98832547,0x8382801324082801f9254728f2d01325408c2d28032547382801324a80872858013272895d01354728013d4d547280178d2547280150d325408728e8013240828e85813254082808ad3254738fc280132408280133d25477280132f840838280132f840831d28032547c828013f85408280143d254728019fd3254087287801247b2d2878012540828780d81254083828780124772801624700d28016254082801673d254082801d0d62540898280165479828016254082801686547280168625408280d8162540838280162470b28016254082805916254082928062547280796254728ca1625472858162547fc2816254728162f85477280136240898280135472801368547292803254728581362540872807c1327287807c1254082807c162540814d3801324714d0da1324714d07c13257280c93254728c3d13254770132fb60d81325]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 902) (nx := stop_x_6) (dH stop_P 371 2337 [0xc03ee073b3b99e7a9e71e4990c3b3bbe7a3e0efe9e92e1b1e2abe05e1bfed2e1bfe05ee01bfe0044000e3b7e7a4e73e40e3b9e7a3e0efe4e91e1bfe0c0c3e1b6e2a002a2a02a0e00c0c3b3b0e01e1b1e2a0e02a2a02a0e00c0c1e1bfe3e2a3b3b0e02a01e1b1e2aaffe2a3b3a3a164f2a2a0b65fe3b0e2a3a1e3b17ef2a3b3b2e2a31ee0c1e1b1e2a2e0d3fe2a2a0b000e2a0d2a4e3b4e2a3baffe0e3b0c3b3b1e43e17e010e00e25fe2e3b1e46e12e0de4d2fe2e15e46e12eda1e44e12edaaffe3b1e0c1e45e13eda17cf1e3bd3b3b5e44e10eda2e3b2e0c0e3bd3b7b2e3b0c3b0c0e3b2ecc1e7b0c3b2e7bfdfe7b7b0b0e7b3a004e40e3a9a0e3a23a3a1e45e19e0111e43b17af0e3b0c3b3b1e41e19e01e40e3b0e0de4160f2e14e42e2a0e0c1eda1e44e12eda17afdadaddada1e45e13eda179f1e3bd3b3b0c0c3e44e10eda3e3b57fe0eda1e4880e10eda112eda13b2e41eda0c0cdada0e3bd3b7b2e3b57fe3b7b0e3b2ecc1e7b3b0e7b0c3b2ecc3a3a3bd5fe15ff7b7b0b0e7b3a9339902fe02fe50e0fefefcfe75fe0e08cfe08cfe0e0dd3e65fed0e65fe00174f173f0e07dfe09a365fe0d1fe0b25fe2a7a10bda9aaefe65fe37a1ec2a0c9a365fe0fbfe0bda8dafafe65fe0a7a1ec0a0a2add0b0b2e05eec1e0a266221120ececce0ad0ecec0a2a2a0e0a159f10ecec0a0a2a0a0af9fe4a4a1e04e1a3a3a2e04e1a,0x2e2a06fe06fe0eea5e02a771b1e01e1b1e2a08ee01e1b2e2a80e2a32e3a2eba7e3a9e7a2e73a3a3e7b0e3a7b7b0e3a30e3a188f3a3a330e3a48fe3a3ecc50e7b184f1e7b0e3ababa10a0e7a0e10eba3e7a0e0a141f7a7a1e3a46febaba1e2c1e2a13af2c004e2a2cd7fe2c1e4a0e1d002e4a1e41e17e012e01e0a4772e1a1e10a2e1baba42e0acbfe99fe6eba1e0110a0a0e7a1e05e7acafe189f0d0ad1100e1a0011002e41e3a2e7a005e49e17eba48fe1eba3babad0eba0e3a5e47e1d3a3e0ad0e3ababa6e0abefa0dee109ee07e5b1e01e1b1e2a02ee01e0a0e1b2e2ad0e2ad6fe2e3a0e05e7a5e3a7e7a2e700441e13a3a0e11e3ad6fe0e3a0a3a3a1e41e17e01e405ee11eba1e426e1d0ebad1e1b2e2a0e0a1eba3e01e0a0de7a7e70e5a003e10e00e1a2e12e01e0a1e42e10e1a3e05e40fee105ee03beaea3b3beaea3b2ad2a1b0e0ceaea0e0c1e1b2e2aeaea3b1e1b2e2a2e06fe3b178feaea170f3b1bea16bf1b167fd2acffe2aead0e06feadfe2a2aea2a0c0c2a2a17ef3b2e1b1e2a1e0c33e2a177f16ff166f2a2aadfe2e2aea3b0feea2a2a882e1b1e2a3b3b2a2a3b3b38fe1e2a176fd4fe165f2a4a4a0e2aea4a4a993e44e3b00ee7a5a90e3b000e7a4e47a7a9a9a7a7a22ae7a9e0441e0be7a5a5a0e07e7a1e70c3b3b5e7ace70e49fe2e96e10e1a0e49fe4e92e18e94e1bfe2e91e1bfeb0fe2e1b1e2a01ee0,0xa6a20e4b3e10e1a3e4bd35fe2e40efe0efedcfe0e4c110e1a21fe991a28a8a21e41e11e4c10e1add41a1a19ff3e1a2e11e1a1ddd4b4b55b3fe19df2c02c0e0dafe332c52c18ef52e03b6e2cd1a1a0d1a1a01a1a01edad0b1e4a2eda23322114a4a0eda0eec220e4a1eec3eea23322110e4a0e0b0e9a1eea4a4a2e09a9a1e4a196f0b0e0ce3a0e1a1e00e1a00e4a0e01e1a3e01e1a9e91e0977992c197f904ee0d0977990bd9d0e2c198f2eda00331e4a04a198f1e4a5e04a4a3dada21dada55dada0e4a5eda0b0b5eecddada0b0eda8a22c50019779afe8a2d1000b0ecec0b123e02c2c0e0b977992cb1fe90e02c04e2c0eda34a4a0b4a4a00e4a1e0d01e4a0e1a0b0b0e1a0e4a0113a3a1a1a2e31e52e4adafe92c2c31a00e1a6d24b30600272c2e4a0e1a0e4ab2fe40e1a2c1e4a0e1a41e1a662e1a2e4194f37fe3722c2cdd0e10e1a377336a6a31e4b18e1a14dfe14a4a24a4a14c0e5a21a1a2c5d9fe72c4a4b4b1e41a1ad4b4661e40e1a2c0e4a1a110e1ad992e4a1e42e10e1a8e73e1a1e42c4a7e7a0e91a1a0e22e4a2c190f392a4a2c5979afe2c0e4a1a110e1ad992e4a1e42e10e1a2c4a4b4b0e11a1a110e1a3772e4a4e4b3e10e1a2c4a10efe0efe1a1a115e1a3e12c4a6e7a1e1ad0e1a0e4a2e118efb1fe22c2cd0e0efe114b4b12a6bd1000e0efe14b3a3a1b1b2a2a1e3a0eea2a2aea0e2a1eea2e1bd0e2a185f,0x7739932332d4b3ae70e1a5a4dfe14a44000e10a0a1e12e01e0a1e4b2e10e1a00b1c5f2c1a7f3023322314a1c3f5a2e43dd1a1a443e11e7d4a5a0e407001e1000e4b1e12e05e35fe2e10e1a13e098fe01e37fe037fe55b3fe2e027720e098fe1e37fe0a0ad2e83fe00a83fe083fe0a001a52e0dada6afe6afe10a10a4dfe4dfe115dada527a7a20a0a111e4dfed83fe0a0e83fe0a0a4cfe4cfe01bef1bcfe2fe1b5fe0fe00b5fe0e01a7f37fe0e02a0aaaa19df2e027720cfe2a2a2002a2a0a0ad2e89fe5a5a1a6d601a2772d1a1a00551ad2d0def111b4f110e1ab4fe1a1a10e1a2b772b2b8a8a261a1a3e11e1ab6fe5a5a1a6d2b6fe1b3f5a5a266220e5a1a2ab2d0ddf1b6fe1e11b1f111adffe1a1a0e5a0e1a0afe8b8b1a22a2a22e11e4c5a5a210e1ad1b0f1e5a2661e4c5a5a289fe0a54fe01a52e011da11e1fe110d8f0d8f5a5a4dfe4dfe0e1babadadaaa28a8a21e10a0a11d89fe10e89fe0a0a33fe33fe260eab006dd15a5a260662d0dafdd1e1a1acf5a4e1a3e100e11a1d0d9f11dd0e11adefe5a0e1a15e1a3e1001e1a0d8f54fe1a1a005a5a0e1a111a1a0e003fe0e1a01a1a1e0d1e54fedd00d8f0d8f0add1e0d5a0d0110054fe54fedbdb550e0d003e5a001e20e02e5a1eabd0d7f54fe54fe000ee5a0011a1a0e5a2e1a0e00b1a6f1a4f1a3f2cddfe37fe5037fe37fe0e47fe2a2a2dd0e11a1a110e1a377336,0xdada8a3fe4dfe10a0a3b4ad001e10e01e12e01e0a9771a2e10e1ad1e1a5e03e11e0babaecec0e3bdad4ad1c6f0e0b5feddfe0e0acfe4e0c1fe33c1fe518fe18fe50e0acfe174f01c7fd6e0b0eec0e0a0e405e0b1e4c003e40e0ecec0a3e4b1aaf5a0e07a05e0b5e4b007a7a0eec1e0a0e1a5e0bdb331a2e10e1adecec0a1a8f0e1a001c6f0b0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 1597 [0x710d079162540885d0162547018136247ac701326ac7013257ac0da13247036d13254779801346980130a46980da13467013684609980135470901368547013fad2547ac0d8132570d8136854799d0132547ac380132473898013463801368460136249477290132472901320a477079132470791320a47ca0136854729ca01325408ca079132540808701362708980135470801368547080d81362508083801362408082901325408080791325408019136254089801354a870136854a870c91362540838013624a80829013254a80807913254a80875801362758013685472958013254085807913254082c013625408280181324736e0132547d9d013254728d9d0132540828a6e0132540854d2803254728041d3254728b1d13254728c1d132547016d13254728016d132540856e013254753e0132547013221e54728013221e54082801aad3547280134bd54716e013254737e01325477aa2801324087280132b94080900d28013250828bb132547280bed1325408280d813259c081c281325473828013249c080938280324738280324a0d728013249477c8280132408c8280d832540838c82803247280108d32572801325dc7280ad0132540872801323a4080c28012547280b7d13254083828059324728012a254789d28132547280137a5472801380d547282ad132547728013482408087280132708280d8132508,0x80168625408080d816257083801624708c801625408080591625408082901625408080791625408014c2546014c6254701916254701d0d625a879801654a870168654a8701686254a8080c91625473801624a87c8016254a80805916254a80829016254a80807916254a8087580162698580165475801686547580168625408c8580162540858059162540829580162540858079162540895d016546016d4d5465a0125465a01625472c01625477e8016247e801d0d62540898e8016547e80d8162540838e8016247e80163a547e80791625408e8ca162547e858162547a5d0162547fc0168654738fc016247062d16254770162f84701686f8547380162f8470cb162547c8016f854708162f8547162f854a879810d0165473810d01624]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 902) (nx := stop_x_6) (dH stop_P 461 2641 [0x6e92e0b7a7a60e0111e01e75e1012e00e4a1e04a0e01e5a2e044001dafd1a1a1e01e5a01a1a3e04b4b01dcf1d9f4e0a10e01e5a007a7a004b4b01dbf1d8fd0e0339a9a25e4bbe010e00e4a2e02e4a4e4b4a4a0e1a70e4a1a1a444e0b5e9b4a4a0e1a7e0b5e4c3e43e71e40b0b111a110e1a4e0b2e1a2e40e1a0b0b111a110e1a5e0b1e4b2e10e1a90e4a1a0e14e0b2e92e10e1a99111a0e15e0b1e99e1392a8a8a28a239933222aecec904a4a0e0a112e04ababa0e1dd000e4a3e3553e00e4a014adaddd334ad4aec3eda0e4a1e15eda0e44eda1eec1cfe1cfe1e4a441eda1eba1e15eda0e0b4a0b0b1cfe0b4a0b0be4fe1cff0b1c9f1c1f1b8f7b3a7b3a3a19cf0b4a4e0b0c5f0c5f33cc57b7b53a3a7b7b392c2c0b07c2fec2fedc2fe900e6afe1c3f6afe144a443e11d4fda0e40a0ae3fe1d0ec2fe0e35fe07ff0b0b114c1e13a1e0b5e4c0e0b0e3a11001100dda0e12e01e12e01e35fe5e4c0011d014b770e4b7fe37fe3714bf2c2cd0bdd0e10e1a377336a6a22e48e1a0e4a0e4dada2e6afee1fe40a2e44a0e6afe6a6a4a4a11d6e4a2c0e4a1a110e1a12fe991a5e35fe2e10e1a00e4a1e91e01e42c0e4a1a110e1a10fe991a5e35fe2e10e1a2c4a4b4b0e11a1a110e1a3772e4a4e4b3e10e1a003e7a000e10e1a5197f72fe2c2cd0b1e08cfe09339902fe02fe50e08cfed2ea3fe1e0fffe1cbf0a0fe0a3fe01a1a3b3b,0x51e6f2e53a551b2e2a1f1f1e3fc3fe2a1a3f2a3001e1b0e2a4e5b0e72fe06b0e2ad2e2a32a2ad0e2a1aee2efe2a72fe2e2a00323322a2a4e5b1f0f1e2f72fe2a2c2a2072fe72fe4a4ad5e2a16ee34fe8b8b03fe03fe6bfe21fe1a21fe21fe3e1a8b3e21fe5e03fe8b111e1a39a0e1a0010011291f7f302fe02fe1f6f902fe02fe771afe001f1f02fe02fe1f0f1afe02fe02fe1afe9b9b1e1afe1e05e42fed42fe554e039fe0d330e76a6a39bfb9e70e31e6a229b9b2efb1eff114e7d922fe2e9b9feb8fe22fefb98b8b1e91e8b2299d8a2e922992efb1eef110e8b3d42fe556adfa42fefafa118a8add0e7f303baba6b2a7a11edf11050d04a2a1c14a15110ddd4a8a5511551130fe30fe1a0e6a3e32e9b7a7a1a1a1ebf6a39b1abe799d1a3e2ffe9e911a1a1eaf1e8f2ffe1a94e8b0e1a03add1e1a8a27a111c1c112d1efada6a6ad1dadafafad8ad2a6b0e5f3a003a3ababa2a4a1003a3a18fe3318fe18fe1e4fc1fe18fe18fe775001e3f18fe18fe1e2f518fe18fe507fe01e51e0ddfe0e01afe1afe3e06e5d2e5d2e21fe8b8b6bfe6bfe21fefcdb3e8bdcfe8b3e21fe0edb0e68b1edb2efc1e1f110e8bd19ff47a7a11e0f1303baba551e5fe0d03c1c1c14a191103dfad4a5d11921123e0b1cdf1c8f1c2f1c0f4aea1e4a884a4adbfeea4a4a1b334a52a2a4e4a2a2a90e4a1a1a4e0b5e94a4a0e1a0e9ecec0b91bff5e0b,0x5f7214f7e7221a7f05e2bd0e8ad268b8b0afe9e2ce5a213f0e1a3e65a5a2eacbe5a0eac220e8a0a225a5a5eac22dd8e5a00558a8a25a5a2e623fe5a5a110e5a1e60e1a5a5a0d23e5a212f20ef1e20e5a0e06e5a000e2d7e2b01fe01fe7d0acac0ad2e7d3e745fe0d5e0221e1aaa7e76e1adac2bd0e720df2abab77221e71e21ebb20cf1177224e7d2baba0e20a21eba0e28a8a1eab0e0a0e3a4eba3c1c20bf16110e0d3eabd000e24e01e22eab1163e03206fea2a2a882a2a205f32a2a204f1b2a2aeaeaaa2ad2ad2a2a551fbf1e2a1f9f3e2a227e2a1f8f1e5f55d5d2a2aea2e97791e2abe09772e5d0e2a201f507ee00e6b44ee09fe0e00e1990e0339a0e4a24a4a26621e17e05e38a2e5b31f7f1e38a2e5b1a6f2a2a708ee3dae377ee5cae21b1b9921fe1e25b5b0e221fe21fe1f6f991e4f8b2e22e5b1a4f2a2a8b5e22e5bd0e2ae7fe8a8b8ad8a1e3771e17e70e32e6a0e6c3e16e7993e4991e13e8b2299d8a3e92e12e8b2e0339a9a226623e7ae13e011201f3e55e00e2b1e10e021fe21fe1e421fe21fe2e11e21fee7fe0e21fe221fe21fe4e7c0e9b9fe21fe21fe0afe0afe8b1a8b4e51e11e515e51efa22662556e11e51efa113edad1efa1e6b2332aaaa6e15efad0edabe11e6a8a6e10aee6a3e17e6a5e202ee46bfe6bfeb8fe1e8f6bfe2e26e1e6fe0e6bfed8a8e2d8ad8a7e57b337b7bdcc7b5e57b2b2b5ae7b5,0x3f77242f241f240f7723df23bf18fe18fe239f21bf2e00e5b5fe8e0233f22ef4e07eaad00eeaad2b2b0e7acaceb23affc1e745fe45feb4fe73e2b22dffc7226f112e78b1e7677235f0e7d1e0afe778b76fe76fe0afefc238f1e8b1edbdffe8b3e0afe22cffc8b228b8b234f5a8b8b225f110e8bd72edb66292660ddbdb69500ababad01d0ddfc0edb6925a5a0dd1acfab5a22bf224f1500ababa551222f0dddefe50236f5a22af223f1221f11003eecb1e2abdabd1e02e23e05e2dae205eeaa1e6d6003ecb1e0a5e5a7e06e61aaf2e0ddeaa003ecb1e0a977901ee04eaa99d77d9d9d93e0d9eaa9d7fcfcd9fc0cbcb0adfcfcd1e01e91a9f04eaa2266d622d00d11221f02e01fe00dd2ecb0a0add50e04eaa22662d11d6e021ff7220e721bf1e01e2aa77003e728a8a72a2a20e70e58fed2e58fed261e2b2727721ef2abab7721e72e23e6771121e71eab3e7058fe2262b2b05272dadad0eab0eac0a1e2aadada0e216fe112eab8a8ad0e58fe23e58fe25e7d3e2dfe1e720e71e2dfe663c0e2dfe05fe05fe1121e01e1aac2b03fe3e70e1a2e70e1a71a1a1e0d4e2bdb0acac0adb1e7667792e0557db211f2e72eab1e70e24e72e24eab11722e78b8b3e5a8b8b2e20e5a2e8b2e24e5a0e8b5a5a0eac0a1e8a5a5a3eac0e221af5a5a0e11e0a0e3a2e8a005a5a00d0a4e5a1e01e0a8e5a9e0aa4e72b2770cfe7218f2a77217f21,0xd78b213f001fe2bc2660edb660ddba3a42fe1e3a002b2b52e05a5a0e5111e3addda1eba0eacfababa1e42fe0a2eba28a8a20efa254f110a3ecbd0ebad212f3a00ababad22a26db253f110d0ddfb0d259fedb252fabab5a5a0dd0e7f3a00aba6b2a259f251f11024ef0dd6b2a258f250f15110d0bee5003efa1e0adb77db1e507ee0d9e5dbd7fbfbddbfb4e5226620e0fafa0adfbfbd1d151e03e45fe3e0dd00d0adddd0e0559c9cd1e0a2662d1152e0210f30fe4e00ecb5e1a3a3a0e0baba1e3a1a1a2e3a7731fe1a3ea5fe773e1a11a1a24df24bfa5fe246f1a2e71a1a2e71a0e78b8bbc1a3ea4fe8b8b3e1a5a1a1a27711a1a24cf24afa4fe1a245f2e8b1a1a8b8b1abc261a1a273a0028b1a01a0e03add0eba3a1a1a2e3a9c0e3a23a3a266223fe113a4e0eafe1e9f4e00ebadada2fafacbcbdabadd1dada4ebaacacfafad3a3ecbd0eba3a3a0eba2a220ef3a003a3a00ababa1a59fe23a002d1a01a2a6bd0e5f3a003a3aba2a6bd1003a18fe24]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := dS 1519 [0x254700ed16254701bfe6254700fd16254701cfe62547041d162547b1d162546c1d162546a3e01625477cd016254745d16254616296d546016296d547ac701626036d162547701d0d62604e01625477980164698016d0e5479801654c1e7980cc1654798097d1654779801624771d980165479801673d5470cc1625477016864624e016865470168654892f734d01686547016804d654770168624700d0168654701686549c798016854634d016254706ad1625470900d0162570901d0d62570998016547090168654709016862540801fad6254767d16254687d1625460d816259c7ac0d816257980d8165470d816865470d816862540899d016254701c0d6254771d3801624738016249c7ac38016247389801646389801624738016864638016862470938016247016249467c80162470108d625601625dc61ad1625466a16254606a16254770b0162470b01686547380b01624701ead625470f5d162547701623a470158d254642d0162547705916247ac05916254080591d0d6254089805916547090591625408059d816254083805916247ba012546ba016254701e962547729016247982901546982901254770791624771d07916254080791673d25408079168546079168254798ca016547ca01686547ca0168625408c8ca01625408ca059162540829ca01625408ca07916254080870162608980165470801686547,0x10d01813247010ee3254710d013249473810d013f847f9d0135460fbe1325470d81325d8d73801324d8d770143d2460d8143d2547380143d246785d0132477019ad3247019ad3f85477801812467806ad1254709b2d7801257780d8125a0d71c7812546781c0d25467801c0d25470938780124738780124a0d778012494608778012608780d812570838780124778019125477801db2547c2d78012547780c91254738780124a877785801262c780125477801cfd254761d0181324701cce3254761d013249470cbe1325473801324b8d70da1324b8d770d7d132470d7d1320a4770156d32470156d320a4701816246017fe625470fed16]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 902) (nx := stop_x_6) (dH stop_P 622 3356 [0xabab5a5a2d59fe59fe5a5a2e59fed9e2ababd1d1d4e2122274f263f247f23cf5e21b6f11142fd7ad7a2e227ff0e22e7a3e2d21d1d2e227ff5a5a227e5a2250051e2118e5a1e2d20e1a005ae28e5a262f1a3e25a5a2a2a285f27ef4e2a261f23bfc3fec3fe1b5f2a50052772e2a00cfe0cfe06b0e2ad2e2aaa2a2ad0e2ad2a6b2ad6b7e1273f260f246f23af6b2a2a6b1b4f04ee1611d7ad7a6b2a2a7ad2e1ab7ad7a0e1d11dd7aab7aab7a2a2a5eab7a7aab1b3f1e7a5e12211d2e7a0eab27a7a1e2a278f275f3e2a00527721e2a25ff239f72fe72fee0fe2a22a2a06b6bd5e2a3c6b2a2b1103c3c772ddd2a6b2ad6b5a3c5a2e32fe8e1dae164e1272f25ef245f238f6b2a2a32fe32fe5a5a3c1b1f2e122e1d32fe5a3c5a3c5a2a2abeab64e5a2e13c5a5a3c05fe05fe1b0f1220e7acac2b273f1a73e1a72e2b2e1a7111e1a4e78b8b1a1a7776fe0afe1a272f1e8b1e03fe1a8b2e0afe1e1a225a5a28b110e1a72e03fe66225a5a203fe500ababa1a1a001d1a0e03fe5a5a2d1a0ababa1a1a001d1a1a0011202fe270f7726ff26df267f77264f261f02fe02fe25ff0e0214f001afe3e05e42fed2e42fe5e025df25cf6e039fe00d7eb0e726cf26afeb260ffb1e79b0e78b2e75cebeb31fe31fe0eeb25bffb7256f114e7d8b0e0f3f778b26bf269f0f3ffb25ef1e8b98b8bd1a1a228b0ebc8b8b25affb8b25a5a2255f110e8b,0xedabe1ac26af24bfac8a8a2e11eac12a8f1d2e120df5ad5a2a7f3e31fe3e17e31fe1eac0e12a8f5e5a21ef5a5a20df220eac2e5ad5a5a2e1216fe16fe5eac112e8a0e176fe76fe25a212a8fce176fe269f24af76fe1e25a5a21e12a6f9ebc223ebc5a25a22d2e5adada20e19eab5a5a1e25a5a22a5f5ebc0e25a5a3e1dada11dada10eda2a4f0eda0eaa0eab5a5a22e12eda0eaa2e60fe02eeaa7bd2b2bdd5d2eaa5c1eaa7b2b2b292f1e7b0eaa248f3e3a21df2b2b3a0e51b8f7b7b3a0e2a220e2a267f240f2215f22aaaa20e00e24e2a00222a2f29ff0e23e2aaa2a2ad0e2a1e27e17eaa05ee18e21e3a1e10ae20fee19e00e24e0ae20fee19e00e23e0dae20fee11ad1ad5e27e1d21e11a0055e25e11a266f1a23ff7e23e172b2b29df22a1e724e729cf2a2a721e70e2bd2e8ad25e5a22ab8b8b60e22e5a663eab1a1a61e11e8a0eac4e5a0eab5aab1eac5a5a2e8add62e5a00552a2a22e1be5a3e60e71eab1e72eeb5e61eab2e2b1e1a6e72a2a5b1e2a299f3e2a0e72a5e71e2d1e2aaa3e2ad0e2bd6e2b11ee10e72eeb21cf3e66e1771e1771e6111e71eeb9e63e1296f294f293f1e22a5000e2291f28bf20e5b2277264f23df0e20288f0e2d2e59fed28af1259fedabab5a5a0d289f1525a2d22e5a772e227ff5a5a3e11e25a5a25e5a290f1259fe26266059fe220e5a28ff160026e5adada0e228ef5a5a2e11e8ae1fe,0xe8bae5ad1e8b2b7f8b8b20e8bd23e5a276f2e10e2ab8b8b5a1e22e1663eab1a1a6d21a8b8b0afe4e28b8b6be5a26ef1a4e6225a5a0afe8b8b20e5b2b6f20e5b50020e5b2229df2a25b275f22b4f2a226df241f28b218f21e8a0cfe228ebcdbc0e0afe6e5a4e28e5a8b1a1a622bc63e28b8b3e5a559e5ad1e8bd8b8b1e6d9e2abab772b2b2a8f4e21220e72eeb3e6b6fe1174e61e6bd2e63e2d27e5a2250051e28e10eab1a1a0e00e15e3a226621e14e00e1a1e11e5a553e5a1e00e5a0e7111e72e11e01ecb2e10e0771e1771e1771e6c10e75c5c70e31fe772b3f173e16e78b8b115a5a77118b8b1e18b8b10e8b228b0ebc8b8b1e125a5a212e8b5a5a75a5a2bc266225a5a2e0d73e1552a2a22662006e18e02e72a2aab0fee19e07e17e01e0a11ee1be013e08e5a4e2b1e0d0e00e0dfe1e140fe1eaa110012e01e2b0e10e02b2b10e2b3e10e2b31fe0e2b5c2b2b2b1f12b2e17726cf2b0dfe0dfe1a71a0e2b14e2b0afe0afe115a5a2b2b0afe0afe3e10e0afebc0e0afe20afe0afe1e125a5a28b8b26bf0afe7c7c1a8b1a8b5a5a2b5a5abc2266225a5a23eaad2b4e10e54eaa1ecb22662551e155aaaa001e1a0e05ecb0eaa1a1a66221ecb3a5e01e2b52e1a02eac2dada22eda23eac111eab2eda1ecbd0eda4eacae5ad1edad0eda0e8ad5a7ecb2211dada1e1dada1dada40fe40fe1eda1e6b25a5a2aaaa0e10eda3ecbd0,0x25eaa1e5cfe2e2d1175e22e720ecb2e25eaa2eab11722e701eeaa2e22c1f1e23ecb1e22eabdab27af1e06e23e001eeaa7e21eaa8e22c0f1e23ecb0e23a3a773a2eab1a1a279f7e3a3e03e1aba3a3a772e3a7e20e1aabab03e5b2a77296f1e2a1e05b3e05e40fed2e40fe5e0aa9e00e6b001101e1295f2e1559c9cd2a22d26621e10014e03e5b1eaa0e02a2b2b294f1e2a1eaa21ff2b2b01e501eaa1bef2a2a0deaad8eaa111ecb2e1554eaa226621e10e3a1a1a02e5b2b2b772b285f2e5b7270f77243f70e8a1bcf2a2a2e75b2b6f5b2c3f2a2a2e75c3e31fedae31fe5e2b2e5cfeacac2b2b772b283f5cfe0e72c1f77d0e764e70afe0e631fe1e2b5c1e2b2e5dfe2b2b77acac2b282f5dfe3e764e78b0e7decfe2b2b2abf8a0e1281f2e5a772b2b2a2a227ff5a5a2e11e6771a5a5a22b5f5e5a772aafeb280f1a0e71eeb220e1a110e7222e70e22dfe2dfe7e72e5b2b6f25b2a77293f27ef5b3e724e7222bff2a2a1e74e2bd2e8a0eac2ab5dfe5dfe0e722e75c2231fe31fe0e21e5dfe2b114e75e2b0e5cfeacac22772abab2d77d77222e722dd112b5f5a5a2b2b2a9f8a4e5a27cf2e5a00552a2a23e1223e5a1e6771a5a5a02e5b0afe0afe8b8b25b2b6f5b2a8b8b0afe1e5b278f2a2a2bbf2a28b26ff8b8b242f8b1e28b2baf2e2fe2a2a8b29ebcd6ebc0afe0afe5a0afe0afe8e5a4e28e5a8b1a1a622bc5a3e28b8b5e5a,0x12eba3a3a7a7a0e10e0553a3a0e8a3e7a2e02e7a2eba3e3a8a0e3a23a3a26623e0f8fe1e051e3a0dd3a213a3a1e9f0ebadadababadada5ebad0fe5efabafad3a3efad0eba550eba07fe7707fe02ee07e505525df4e5d04ee54efa1e0a5505e5226623e01e52e05efa0e0a4e7a1efa0e17e02e50e13e5eaea54eea1b332a9c6e2a0eea7efa0e50efe0efe6627e17e0efe550e7b0e3a53a3a2e52d6f4e3acc333aaa2e7b0e3a2eba3e3a9a0e4a24a4a26621e17e00e5adada26e16ebad3a3efad0eba0e50e5aeaea27e1d3a3e0a0eba6e0a2a2a1e023321e2aae06e2ad0a2e7b0e01e4a223321e6bbe01e1b3e2a6e02e0ad1e2a33e2a0e033d0a7b0e0a2ecc1e6bd0a2e7b7e0aaeaeaaaaa2c9feaea2c6faa2a2c5f2c2f2a2bdf2b9faaaaeaeaaaaa2a29ef2a297f287f0e2a27bf2aaaaaeaeaaaaa2ad2ad1e2a1eaa271feaea244faa220fea219feae9fe2afe207f1c0f2a2aead2a2aea5eaa61e5a5eaa1e61be5a3e6aaaa5a5a551e5a5eaa5e5a1e61a5a5a2e01a1aba1e3a6eeb2e1a110e73e65e2b0e25e2b1e5dfe1e2acac20eabd12b003e22e2b20eac5e2bcb2b2b0e23eab112b0e28e061e5a0e0552a2a21e61be5a08e6005a5a04e5a0e055cbcb5a5a229e5a9e06e2b0e02b2b8a8a2b1e62b8f60e02b2b2aff8a8ad2b5e5a5e06e67e06e2b1e01e0a1e62b7f61e02b2f3a3a2aef1e0a5e5a6e03e63e05e70e2cb2abab2,0x3a0ecc0e3a1e32f4f3e3a0ecc50e27fe2f2f7b2ecc0e3a0e22eba2f7f6a2e42e30e6a0ae20e033d5e205ee05e2744d4e00e47c7c2e3a9a0e4a24a4a5e7cae01e31e42e3a21e37e0ae23e48ebad3a3e6ad0e6a0e3be21e05e203ee08e2d0e2a2f1f2e3a001e7c3a3a0e11e3a2f1f0e3a23a3a5e7c7e01e205ee11eba2e26e1d0ebad2a8e21eba227e05e24e04e1b221e07e28e02e0ad1e2a31e2a00e209e5a4e05eaea0e5eaea5504fe8a8a04fe55eaea0e04fe8a8a04fe1e52e1feaea2d8f504fe8a8aea1c2fea165feadeadead55d52e8ad5d5d5d59ce9fe207f0efa5e5226624e08e1a3e12e71e50efa2e7f105e7ad00e51e02e50e103eefa1e5d77dde501ee0500ce52e0f3efa1e51aa6fea6fe3a3efa1e5da6fea6fed01a1a3a09ee52e05efa0e51a1a66baba52e02e0f6e3a1a01a00e1a01a07e1a7a7afafa3eda1efa112e2f0efa0e50e3afe7a7a252eda4efa2e80fedada5e7afafa2eda3e7a0e102ee5d2e52550e27fe8a8a27fe0e52d9f3e527fe8a8a3a1c1f3a15ff3a01ee5aa5597794e0fcfe005e1afe01afe1afe1e4ffedae4ffe8e0233f1afe005efe00ba54ffe1e50e0fbfe00d3a3a5505001e7a1e3aaa50da3ebafafefafa0afafa4ffe4ffebaba0a2eba27a7a22def110e0acbfa0a1efad0eba1e0d0a990e0558a8ad1e0a26622e0f9fe2e0f9fe003e30fe030fe5e0118a8a10e0a1e7a994e7a5e02e7a0e,0x4fe04fe3e3eaea0e1b3eea0e1bd0e04fe2f3f2a6e1b0eea007c7c5e6a1e35e7c443e00e44e00e31ecc0e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 := dS 1659 [0x8580132709c85801325085806a13254080d3d1325477580591327095805913250858012a25475801e932540801cde325477a9580132709a9580132508580137a5475806913254080d9e1325477580134827095801348250889580132540877e0132547580c913257c85801325a808580591325a808e9d01325609013d4d56059178d2547aa2c01325408c82c013254082c01348254082c06ae13254082c0134fe25408e80181324787e0132547e80d81359c7017de3254738e801349c7e8013249477e80133a47087e80132708e80d81325080838e80132408e801f92547e80191325408e80c9132540838e801324a8087e85801327e80178d25472ce80132540870132f4d60ebe1325470d81325f4d73801324f4d77a5d0132477018ad3247fc0181324738fce80134770133d2460133d20a46380133d2460da133d2467062d13247062d1320a4738062d324638062d13247062dda1324770146d32470146d320a4702e01325638046d3246018132f847e8d7013260132f62f5470132072f547731d01324731d01320a4770cb132470cb1320a47380cb132470cbda132470cb1b52f25477c8013f84709c8013f8540838c8013f847c80cb13547013f85dc60870132f870831d01325408080cb132540808c8013f854080132c4d54701f92f8547019132f854080c9132f8540831d013254a8080cb13254a808c8013f854a808,0x1db329b4701db20d25470191db32540807ad1324a870181324a8712d01380e24712decd0132477c2d01324712dc2d01324770c913247aa0c913254084b0c913254080c9132b954080c91d1d325408b0d0c913254081cd0c91324755e0c913254080c9132972f5408e4e0c913254080c913162f25408780c9132540812d0c91324738aa01324a808380c91324701328c4601328c4a87013249a86c80c9132540838c801324a808018ce325470bc801354a8080132672f5470c01254a870c91323a5408380591324a808059133a54a808f5e0132547012a254a871e93254a877a901324a808a90c93254738a901324a8080133fe25470137a54a8701380d54a876913254a8770134824a808013f52f25470c934825470c9134825408380134824a808080c91325708380132a875801813267aa580132709aa5801325087c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 902) (nx := stop_x_6) (dH stop_P 761 2313 [0x5ee17e32e107ee0a5e35e8a9e00e4a9e3d4a4a5e39ebb7e0de6a5e5a1e6a4e8a21af8a8a4a0a440bee6a5e5a1e6a8e7a5a4a440a1e434e4a5e6a2e35e5abe0a2a2a1e01e35e8a1e38e02e0ad2a1e30e2a1e300ebb1e02e3d37b9ebb00d32ecc9e01e407ee11bee01e407ee11e6a43e8a6e17e6a2e13e8a3308f0e380e34e8a33307f32a33304f34a303f0e32a334ad0e3300f31b1b0e3ea8a219f9e8abe05e3d2e304ee0be39e9b6a2e33e07e33e0de5a6e71e8a2fff38a2a1c5f2a1e35e8a0e72201e3d2a4e3d0e2a337b3ebb7b1c4f7b5e3d37b8ebb0e32fe02c2e8a2e32c5e8a0e5b1e2c2fef38a217f2c16af1b1b2033d5e2c31e4a2ebb1e33e32fe5ebb0e6b4a1ebb216f4a169fcccc32fe32fe3e5a1e6a445e8a113e7a5a4a2e436e4a34e5a31e4a2e3445ebb115a5a5ebb5a4a2e42c4a6e5a4a5a2e4a5a5a7e63c5a0e1a5a5a11e8a2c2c2fdf30e2215f20e02321e71e3d0e3d23026a6a3e5a2e25a1c3f0e4301f6a2e5a0a0a4e32c4a4a1e32fe4e7a5a4a4e42e63e007ee6c0e3d1e25e5a1e02e29e03e9b2fff332fef2fdf6e7214f9b00fefe3e3d32fcf3e70e30d3039a38a8a12fbf1102f9f0d9b9bfb938a8a5a4a44a440d212f026adbdb5a2faf400d9e33e05e9b6a6a31774adb8e7211f9b08e2bde5a6e7d4ad6a2d444a26210f003a6a2466446eafe1a1a2a33a003a3a9a6a33a0049b9b1a1a6a220ef3a3a0,0xbfbfcfc18fe3307fe518fe18fe0e518fe18fe55320f18fe18fe0518fe5e51afe5d18fe5e5d2e59a3fa5afafadfc44b4b1a1a55fb5512fe12fefa5fc55fc4e5223320efc4e5000efbba3a1a1a9a1e3a01ee06a31ef3a039a9ad6a51a31df5e81a3359a9a1e8d33d51a1a515ee09e6c9a9a1e85e5a0eee0553e0330e17e30edb55a5a3e11edb5a5a06a1661616a4a4a3036a6a9a3fafa4a4a6a6a04a4a3fafa4a4aeaea331b1b221e1b31af315f3ea0e04fe220f881b1b314fea4e04fe6e1b331e0442e0ae04fe1e43e00e42e33e03a3a1e7a7e6a1e35e7c3e45e73e41eda1eba1e7ad1e6a0e30e6a3e32ecc33316f330e27fe21df4e33e27fe2ecc3302e1b8e70e1b1e3d5e1b94e73e979793392fe92fed1e92fe2e92e3a1fe092fe3392fe0a22318f6a6ad3e9d0a9ae70e0a4e97110e1a96a221e71326a2233a07272baba2e6adad6ad07fe4e721bf07fe01c6f4e03e07fe7c1fe7c1fe332fcf7733d6e32e6a3db4e76e32e1a7110e1a6a7726177ae21e05e203ee08e2d0e1b312f2eda0e03e4339a0e4a24a4a5e7c7e05e4312f3e35e09e23e45edadda5e6ad1e6a1e29e702e73e23e74e1b6e75b2a2a5e28e70e2ad1e2a31e2a8a8a3e3ea332eea3e3d0e8a30ff0e8a4a2a2a4a4a2a2a0eea0a0a224e6a3e42f7f20a0e30e6aae8a2e35e8a03ee08e3d6e3006eebb3e3d9ebb05ee01e305ee11e6a2e8a6e17e6a2e13e6a1e2,0xfe2c4a1ad4a4a24a3e1a002e1a0e02e1a14a7adada1347f6aba344fd4ad6e3abe7a4e3a99d1a3e2ffe6e97a7a1a1a4ad2ffe1a1a0e90e1a70e6a3e39e9b1774a6a39b1a5e71afb1a1add0e1a1e0efe4add0efe1a1a111e1a30e1a02fe02fe003a2a341f81fed34e3a9a0e3a221a1a3320e1ababa3a3a1a1a6e3add00e1ad0e1add995e1aba4a33bfd1a2a291dadaba1dd2ad5ba3a1a1a9a1e3a01ee0da3eba1e9a81e9a5ebadbaba331f335330f3332bf5327f321f5d33d5dd1e5315f33ea2d8f5ea244f1e5f51c8fead4feeadeadea03ee826fe8831e18fe5518fe1e3992e62fe07fe62fe07fe007fe62fe03e3d6e30e7a6a07fe07fe330e07fe307fe240f1e3993e07fe0e707fe32ef01e332df307fe0e3d6e3d07fe335a39a9a32cf6a6ad1a1a23ff24b4b19d1e3dbdbd6a6a33db331edb2e3dbdb1e32edb2e331ffdb3db23ef99dbdb07fe0e307fe07fe50e07fe32af0e07fe307fe07fe23df07fe0328f05e399d6e35329f0e5a6ad1e12fed70fe70fe1e12fe1adbfc3e12fe0edb6612fe12fe1edb2efc4a114a99d5fc27a7a1a997e35a5a1e31edb115e5a4e37a5a99dbdb18fe0e518fe5518fe1e51afe5326f07fe18fe0e31e18fe55018fe323f01e5d6e5fa5a325f37a7afad1e10fed66fe66fe1e10fe1adbfc3e10fe1edbd5a10fe1edb2efc4a114a99d0fc3afe7a7a0efb555e7a4e5227a7a337a7a222e7a5e5fcf,0x6e2a00e2a6e01e1b3e2a4e3ad2e2a33a3a187f0e3a00e2a6e01e1b2e2a5e0d1e2a0bfe0bfe3a3a1e48fe002c341f1e0233222a2a99ae3ad1e2c0a1e3a33a3a1a6abbbb16133ff6a226614ad3a2d21a6a221122134bf4ad6a22665a5a3a3ad2a23aba1a1a3a3a4a33ef1e3a1b6a6a3dfe3dfe2a2a4a4a8e3a357f5e3a35bf4a4a21e3a1b20e3a03aba3ba3a6a323a3a4a8a20e3a2c2c1a1aba3a0e1a2a6b23a3a1a1a8a221121e9f53a04ad1212001a1a1e0933991a1a5be0d0e2c0bfe0bfe0e3a1e0bfe7adada135af6a358fbaba4a33bf0eba443322114a4a8eba357f1eba0e0bfe0e4a0bfe0bfe1e4a1e9a4e6adada3a0e9a3a3adada3ad6a6afa1e9a48fe48fedada48fe48fe356f6a6a352ffa34af33affa5e3a317f6a6a3a2daffa3a249f1e7f3a1caf3a172f3a3a9a9a1e3a80e3adada3a3adada3a3adada3a88e3a26fed83a3adada3a0e33a3adada2e5d3353a19cfdadad3a1e8355f33351f5349f339f56e8316f333a2d9f53a248f1e6f51c9f3ad5fe3a6a23a04aba7badadababadad6ad34e92e2ffe6a3a3a0e2ffe5e9baba3a3a998e3a6a2350f7e6a0e38e9b6a3a3a77ae3a70e6a8e34477354f6a32e76e1aba4add6a295adada2fa34efba34dfd4ad6a2d9b34cf0eba7e3a9e5a2e3a99d1a3e2ffe6e93afe3afe1a1a4ad2ffe1a1a0e90e1a6e91e2ffe0e90e1a4a4ad2ffe2ffed1afe2a2c3a003a977346f74,0x3e04e3b0a0a3e1b0e2a992e2a0a1e1b01ee07a7a8a8a7a0e0a5e7a996e7a7e0d02c0a002a2a0e0a26feeaea6aeaea1b2aeaea8a362f3a2aeaea35bf3a4a882aeaea0e0b1e3a5eea26feeaea3eaea1b2aeaea5363f3a2aeaea361f3a4a33187f3a2aeaea0a0a4a1e35eeaae91e1b9e3a6e1b3e04e93e2a3e3a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 := dS 1710 [0x540808701323a7080c0125470132572f547087059132708059d8132508083805913240808059133a540808012a2547081e9325470801e932540802be132547087a901327087a901324080809a9013250808a90d81325080838a90132408080137a5470801380d547086913254708069132540891d01325470891d0132540808701348270870134824080809013482508080d813482508083801348240808890132540801370d25470801370d2540808c8ca013250808ca05913250808a901329b408080134829b408087013e1d27080d813e1d25080838013e1d2408013e1d29b470870132f1d70870120d26080d8120d25708380120d2470120d29b46701f92463801f92460b01f925470591f9254708701f9260821d01f95470801bcf9547080d81f9257083801f924701f929b4601f9e1d254701f92f1d547087013f9270821d0135470801bc3547080d813f925080838013f92408013f929b47701913247aa0191325408019132b954083801913247c801932547c801913254080191323a5408059193254701913482540883d0191324765e0191325408019132872f540801913062f2540808701913270838019132408080d8191325080883d0191324080191329b4701913e1d25408019132f1d5408019120d25470191f9254701913f925408701db324708701db3270872e01db32408080d81db32508083801db32408,0x7069132477069132540806913254cbd080691320a47090691325408069d813254083806913247380691325408069da13247ebd069132540804ed69132540842e069132540815d069132540801330d246018134824705d0da1324709701348240809013482e0d408bb01348254081c013482540805d380132470938034824701348249477890132477890132540889013254cbd088901320a47098901325408890d813254083889013247388901325408890da1324715d89013254088901ed132540889013254e1e088901325a8d408385b013247ca012a2547ca0137a547aa77d01325408c877d0132540877d01348254080801813260811d013260801813247087aa013270870132b9708aa0d81325080801c0d32570801fd132570838aa013240808093801327ea01324608ea013247087c80132708c80d81325080838c801324080806a1325408a1d01325470870b01327080bc8013]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 902) (nx := stop_x_6) (dH stop_P 869 2747 [0x5a6e79387f0e9386f6e902fe02fe9902fe02fe95e05e43fed43fe1e1afe3e043fe0d330e76a6a39fb9e70e31e6abbbb992efb36cf114e7d922fe2e9385f384f22fefb93e8b1e91e22fe382f2a92299114e936bf110e8b3d43fe56ad43fefafa1fafad3e02e2a6a0e9d994efa2e99e2a5e00b00b0e0990b0b2e0233222a2a28e00e0ad1e2cd4a3e0b6a6b6b66161996a2211221dada37ef4a0eec443322110e4a2def254f0a4a4a3b3b4e0b5eec1e937bfd34a0e92faf9253f9003e91e7dd4a4a6a24a4a0b00a2c72c0ad30fe96a294a4a90e4a0e94a4e90e099252f90992c0a2a294a4adadad4a1eec1b6a6a3dfe3dfe2a2a0e4a2ddf24ff0a4a4a3b3b0e0b1e0a1e4a91b24a4a0b00a2c9772c0ad30fe94a4a6a324a4a2c0a2a6b24a4a0e9339902fe02fe57e0dd0e67fedd3e67fe0373f1e0364f0364f0e067fe0dada867fe0a0a372f36ef0a0a14a374f6a367fe001ddada6a67fe0a0a371f36df0a0a2ad3eec0e0a995eec1e0a933992a2a57e09776a2231332d1e96a6a22fe22fe339931e0d0a9930fe30fe0e0558a8ad1e0a26621e30fe9e0dd00d0a1e90e055cbcbd1e0a977991159e0dd992a5511551153e02e1b0e2a992e1b6e02e0a0c2a3e3bd1e2a9339902fe02fe0e97e0dd3e4efedd0e4efe00364f0364f2e0d4efe0da6ada4efe37a12c0a0a2a57fe6a34efe0025fe2a7a100da8da4efe0a7a14a0a0a2a57fe,0xafbfb93391afe02fe02fe0e1afe02fe02fe1afe1afe3a9f02fe02fe01afe02fed02fe5e6cfed6cfe3a1f02fe02fe01afe02fe556dfed30055d33a7f2a2a022a6dfe9a83abf6cfe516a36cfe9da8d6cfe53a3f110a21197fe2addfb0556bd4bfcfcdd100336a6ad6a22d233230fefbfb3e30fedd9930fe30fefb30fefbfbfcfc30fefbd06a6a55d39cf130fefb36a6a031ef0d51a31df1afe977d28a2a2a0d01afe06a6a0a2d2a2a08a2a4e9797795e03e93fed93fe7e72ffe093fe3393fe0a0a32389f6ad6e6a7e3dfe6e1b5e04e933996e73e3d35e7373f0e0d302e97791e1afebe05e5ffed2e5ffe5e01afe6e05ffe00ba0e55ffe1e55e07a7a507a7a1e3ada0efa4eba5ffe5ffebaba52eba27a7a21fa0a372f7a7a0a3efad0eba0feefa0e0a6e8a09ee09e5b1e097791e2a03ee08eaad6eaa1ecb05ee11eba318f5a5a0a26e17ecb2e13ecb773e10e75e2b5e5a2e7995e5a0e9552a2a0e9d99112e5a221a5a5a09392f77391f99779902fe02fe9be05e43fed2e43fe5e01afe6e043fe00d7eb0e7390f38efeb9fb3e73e96b0eeb38bf0eeb699370f114e7d9102f2e938ff38df102ffb93e8b1e96b6b9938af2a9923e936ff110e8bddba3a43fe1e3a5e05a5a55111e3addda5eba1e43fe0a2eba389f5a5a0a0efa36ef110a3ecbd0eba01eecb2e2ad77d93ecb0e0a2a2a7791e2a0dee00e0a6e9d0a9717797e08e2b01ee,0xed2e77fed977fe4e93990993e0f0e92ffe977fe36a75a5a03dff8da77fe327a7a137ef110a3def2a2add1a1a266f2d21dbd922fe0e9dd22fe39ff99265f12e91e22fe0e6a6e930fe30fe10e70e22fe33dcf1e72e9b992e7d1e35e7337d3d5f28a8a14a5a5a4333d9f1e9b1afe1e9b990e33d6f5e7d1e381e3d35e70e37d330e76a6a0e30e9b2e70e36e6a37cf110e70efb660e9b7e6a5e311e9b29b9b6a317707e70e93d6f991afe0e93d4f999b9b99264f90903d0f93cbf0d1ea7fe6e9332ffe9a7fe53d3f03cef0e5afa3d2f0a3cdfa7fe214a445a5a4a4addd9b3ccf28a8a125ad922fe0e9dd22fe91a0e9fb1a1a1e22fed2a2e922992efb4a11912fe12fed922fe2e9d9dd22fe22fed5e9db94a4ad5fb99262f2d21adb993e5a0e95e22fe2299115e7a5adbdb22fe22fe02fe0e1afe02fe1afe1afe02fe3c5f902fe02fe3c1f31e02fe550002fe02fe3c0f3b5f02fe02fed2e8afe1afe02fe5502fe03b1f087fed550039773bff22a2a03b3f087fe3c7f9773bbf8afe0e7a8afe3c4f303baf7a7ad3c3f6a0a3b9f8afe2114a4a7a7a4a4add922fe0e9dd22fe91a0e9fb1a1a1e22fed2a2e922992efb4a11910fe10fed334e76a6a39bfb5e70e36e6a29b9b2efb4a110e7dddddfb7efedddd7efefb337efefb1a1ad39ef7efe1efb4a4afcdd01a7efefb6bd7afcfcdd6e7afbfb00336a6a20e7a228e7a0efbd00fbd39df7,0xbdd20a24a0e6b6a6a0e2d1a0e32fe0a1e4d6b16b10af1e11e2a3eaea31e40e11e10af1e13e6b2a2a224b6b6bd44b4bfcfc1a550d6bd14bfb31a1a014b6b6b1a1a8a0a2e11eba1e40e4bfe8e10e3a4eba0e70fe12fe12fe2e1a3e12fe5e03fe4a110e1a0e66fe10fe10fe2e1a3e10fe5e03fe4a110e1a016033030e6a3fafa3ebfd3eafd3e5f3ddf3daf3d8fd3c9f3aefddddddddd0e831afea300fea2e1fdea271f1f8fea1cdfea176feadeadea39bfea399fea397fdea393f388fea379f378fea367f366fea377fdea369fdea0e82e977993c8f3adf9be0977993ad9377fd3add3a4e0398f8e0365f004e8eaea88eaea0e8eaea3e8eaea1e80eea83eea1b331bd5eaea395f2aeaea381f4aeaea36af2aeaea380f4aeaea0c2a1eea31e02fe9902fe2e9b99b9099b094fe94fed1e94fe0e932e92ffe7e9339902fe3e71e3d33e70e3794fe7a7a9a2eba8001e32e0f4e1a2e02e39a89a1e3a1e00e83e3a375f2e3a94fe2117a7a2a2a3e9f3c7f3abf1eda81e9a2eda80eda0e6a0eda112eda3e8f0eda11dada5e9ad6a6afafad1e9a3e3f6a6a3d7ffa3c6f3aaffa0e9a338f9a9a319f6a6a0a2dfffa0a268f1f2f0a1ccf0a175f0a0e26fe2e9ad6a6abafabadba0e0a57fe57fe2ebada4eba2e26fe30eba338fbaba39af6a6a0a396ffa0a0a38cf383f0a0a374f0a57fe0a2e6a0e93dcf0e92fdf9267f3e90e793e2f077fe77f,0xa223bef2ad1a1a3d1a5b30030553bdf2a5b6b6ba8fed6bd6b6ba8fe6b30030e6b223320ea8fe0e6b220a8fea8fe3bcf345f6b6ba8fe1e6b1e4a425f0553bbf16bd7a13a1a1a0e4a423f6b7a101e50033baf1d1a7a7ad3e7adada30e7a227e7a27a7a3b9f344f7a4e1f6fe11dd7a16b6b0a7a7a26b6b6a6a0e217a10a1a1a21e7ad6b6b116b3eaea30e7a227e7a1e6b3b8f343f7a5e1d1a001afb6bd7afcfcfbfbd1a1a53afe7a7afbfb1afcfbfb1a8a8a2a7a6b6b02a7a6b6b51b8a50e5b0e6b1e1b5e5b2e2a418f2a52e1b1e20fe1e2a553aff3acf342f322f51b8a8a1bd2a2add2e5b1cef2a2a146f3eaea32e1b0e2a553e2a0e53e2a3aef321f415f2a2aead2a3e5ad0e50efa1eea3e49e5d53eead0e57b580e5ba0a417f40ef05115516a340df0552a30fe110212e5a2eda416f0efa0e53e44e12eda0e5220eda440efa0e13abffa40cf1fa10efa0e51e41e5d97fe51e82fe0e5d57b2e52520e55ecc550e7b256ecc0e5339f40bf7b7b3a57b7b145f37fe5b5b37fe3a9f320f37fe1e5b2a2a33405f0e0403f323320e5b1e37fe00e37fe1e6b37fe5bd40afd3d36b6b3026a6a237fe37fe1a1a3d35b2a30033005b6bc4fe6bd6bd0e6bc4fec4fe1e6b7b7b30030e6b223320e6b1ec4fe0e32fe06b6b40cf13006bdd1a1a05040af6b11d1a300e51a30fe044d1e44dfe4dfe4e1cdfe3dada31e40e11e4dfe1cdfe4e1dd6b6,0x5b47fe47fe5b300421f03341ff23320e47fe0e5b0ec3fe47fe47fe3c0f3bff3b5f346f323f47fe1e5b2c2c1e6bd423fd3d3dd6b0336a6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 := dS 1593 [0x470181324a0d767d0da13247c1d0d81325765d01325687d0d813257aa1c013254083cd01324638041d1324738b1d01324738c1d0132470132c6d460132092f46093801329c738bb013247380c3d132473867d0132473887d013247aa01324947090132496c80181324740d013246c8bb01325408c80c3d13254081cc801325408c801c0d325408c801324947e2e0132dc6380132dc670132dc60d81325dc73801324dc7381ad013247706a132470906a132540806ad813254083806a1324707d06a13254080c7d6a13254080b0181324770bc80134770f5d132470f5d1320a470132a6d460181323a4770c012460c0120a460c0da1246090c0125470132472f547380c01246742d01324742d01320a473842d01324742d0da1324714e42d012547383ad0132470591813247bb05913254080c3d5913254081c05913254080591c0d32540805913249477059133a4775d0135460d81325bbd73801324bbd77012a24609012a25470d812a254738012a2463889d013247701e9324717d01e93254080128de932540801e953d25470901e93254080d81e93254083801e9324701e933a547a901813247a9bb01325408a91c013254080938a903247a9013249470d81325c8d73801324c8d70da1324c8d770137a46090137a5470d8137a547380137a46701380d4601380d0a460901380d5473801380d460da1380d46382ad013247,0x13d181324747d0181324729d0181324701813261e470e7d1813247fcd0181324727d018132470181388d2470ced18132477801813247c5d01813247e2d0181324784e01813247018176d324738e0181324701dde32547d6e0132547f6e013254768e013254771d0181324786e013254796e013254701813249c7754d01324754d01320a470fae1325477041d13247041d1320a470da41d1324762e041d132470abe41d13247014ee32547b1d0da1324766e0132547b7e013254705be13254706be13254717e013254727e0132547a8e01325470181324e6d70eae13254776e0132547aa01813247018132b9470965d01325701370e2e0d47013efd2e0d47aabb01325408bb01d1d325408b0dbb01325408bb013d13254080c3dda132]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 902) (nx := stop_x_6) (dH stop_P 1073 2883 [0xf34ef70fe2e26e1d0e70fed4a8e2d4ad4a22baba0e25a5a4eba4e2115a5a8a8a5a5a3e40e3a2eba300449f033447f4e20e5b446f2243ff77033d0f93cbf9328f0e2288f1e2c22d3d3d440fddd1a99445f1a2d21a399d1a1a5444f27a7a1a01a22fe22fed20e1ad1ad6e27e5a3cff1a4e25a5a055192d25a3a1a1a0e90551440f225a01a1a33cefd1a3dada34e2116e5a3cdf34df0e25a1e4dd25a0a5a5a4a22d23e427e5a3ccf34cf0e7a5a1e41b1b552e2a2e4a3c9f327fd2a3eaea343cf1b4a4a432f37e2aea4a430f4a43df21438f7717a0558a8a1437f77426f017a05a5a443c7ffafa135e1425f5efa2e3afe0e4ad4a3efa224a4a557b550e7b257b7b0e27fe0e7b55349f57b7b14af5e5436fcc7b0e33e7b3a7b424f3a6e7a2e53e011de7a3eda557efa5511de7afafa3e51efa3eea8e21b1b992c4e210fe10fe3c5f99326f10fe2e22e5b2c2a2a2c8e2d0e2a435f2ad2ad2a2e92e4a9325f90e11e04fed4a6e90e4ad1a1a910fe10fe444a4a0e11e10fe435f0e4a24a4a4e7c0e93c4f10fe10fe11ad1a4a1e202ee166fe66fe3c3f347f66fe2e26e1d0e66fed4a8e2d4ad4a01ee32e8a2e5b33c1f1e32e8a2e5b2c2a2a78e3d16ee3d6e22e6b1e36ebb2e6b4a7b7b74e34e4a3e70e32e6a4e6c3e12e706ee6a4e11e6a2e8a6e18e6a3e13e6aae3ce18e33e13e32ebb5e12eeb0eba1e11eba1e7a227a7a8e10e3a2eba,0x29ef0e34e8a4e1b31b33dcf323e2a1e2c1b459f2334e2a0e1b0771e35e8a0e1b4e71b1e76e1b330ecc2e39ebb0ecc2e71e4a2e305ee8a6e386e8a33dbf5e331bf5e8a29af8a8a1d2f2a2a73e345ff1e2ad1e2a333e1b2224fe3e2a3daf345df33ea1b8a8a2aae33d9f5e3b7fe2a2a7de5b1e8a4e3d0cee3d03ee31d0f7b7b703ee6b1ebb01ee32e43e35e407ee6b1ebb3e37711770e12e70e37e6a1e72e9b333e12e6a7e3de17e705ee6a03ee11e8a3e6a2e47e6a7733e72a2a0e3005e75b5b70e8a772203e3d4e3d33e77b7b1e36eeb6b6b70ebb770e35fe331e6a0e8a0e15e6a1e11e8a1e12e39e6a1eeb0e17e31e11ebb1e13e37711771e5a1e75eeb4e14e6110eba1e8a0e11e6a445e8a6e12e34e6a332e1b0e4a0e3eaea0e1bd0e04fe458f2a5e4a3d8f32bf04fe297f1b4a4aea44cf4ad454f2125a5a00efe1a445a5a05453f2e5f0442f28a8a1995a5a06a6a251a70022e3f01a335ecc27fe27fe4e30ecc50e27fe452f0e27fe0e3351f27fe292f1cffcccc3a441f3a1e2a459f1b1b8a8a2e1b3d6f322a243ff24e2ad2e205ee133d5f350f32e22e109ee46e5a2e33e02201ee5a5eda337e6aae21b1b992c5e212fe3d4f9932af12fe2e22e5b2c2a2a2c8e2d0e2a451f2ad2ad2a2e92e4a9329f90e11e04fed4a6e90e4ad1a1a93e12fe0e11e12fe451f0e4a24a4a4e7c0e93d3f12fe7c11ad1a4a1e203ee170fe3d2,0xada56e17e5a5edad3e6a334e40e5a0eda43df417f1eba4a4eba2330e20a0e10a0efa0a111e0a0e3a2eba312eda233221155114eda1e4a477f0eda25fe25fe4eda4dada3e11eda1e47e10e0b4eda1e1baba40a0a0e10a0a112eba0e40e6a0a0e20a3e10a4e10e3a4eba0e35e7b55358f57b6e34e7b3a7b8a3a5e87b3351e81ecc1e7b1e8cc33da2e2f5da2a4f7b54a7b7b4a8d8cc334a57b7b1e5da19cf4addada2a2a331b1b1e04fe1e2a3e5f330f1b303f04fe2a2af7fe882a2a473fea4e04fe3e8aea2a46ef2aae21b1b9935e233e4f9932ff30e2302f2e22a3f221d6f2a2a14cfde20e24fe0e3d2ad2a26613a00ababa46af013013b025fedada1a1a001a32e6f303baba469f21b1b6619902f9f06a6a332e4f303baba1a1a001a0e33ecc2e7b3355fcc327fe7be4fe7b1e3471f37b2e3472f30ecc4e7b3a7b468f3abe21e05e205ee08e2473f0e2a470f2eda1e207ee11eda0e2301f0e22e11d4f2e1d0eda470f6a8e21edabe21e05e205ee08e2d0e2a470f2eda001e7c332e41e133470f0e32335e7cbe07e203ee1bedadda3e6ad1e6ad6a6a4e21e0a0e10a0a0e12eba2e20a1e23e10a4e10e3a4eba300463f033461f4e237fe37fe3773e2f32ef1e22a2f229ff2a2a2e2dd467fd3d30312d31a1a0d1a467f20332f9f771d1a3dada31e25e10e25e1dd22d4a30addd1a1a2a1f2d3d1a1a24b02a0f332e1b2e4a3ddf38a,0xe32e5a1e35e5a6e6abbbb5a4a5a4a5a5a0a3e0111a1a6a6a1a1a228e5a3e01e4a0e6a0e31eeb2ccf5aea1def2eea5ebb4a114a3e300e4a4e02e4a5e4b3e0771170e11e75e35fe7e10eec6e0b5e4c3e04a4a4e40eba0e32fe1e3a3e32fe0e03a1e3c0e10e4a1e3a7e40b0b111a0e15e0b1e47e10eec1e0a0e1a4e0b22331e1a0e94e10eba0e3a0e4a5e3a0e23a0e33a0e23a111e4a4e10e52a2a5e51e2a3e51e2a4e55eea0efa6e51e41e14e02e10efa2e0a4e522332e1a3e00e8a0e52a0e04fe1e2a3ebf331f8a2a3eaea558e2a8a2a8a2a0e35e04fe0e53e2a225e2a3eaf304fe3304fe04fe2a110089a333e00e82e9a1e42e12e0117e6a0e0ae3dfe6e1b7e06efa2e92efa8e2a5e0210160322125a5a0210ababad01e5fe02121102e3b12eea233221123a3a2e25fe4eea3e4a1e1b0e2a551e2a1e81e2a1e85eea0eec0e0b4eaea3e13e0b1e42e14e0b110dfe0dfe6a0e30e02e0dfe2b2f5a01dcf1e3a0e30e0115e305ee11e81e42e7f6e182e9a1e43e10e0dd010e3a004003e10e3a0e3000e11e3a558a8a10d01607e2de41e320e32e22b0f221e43e3ae22e34a1e5a2e48e7a5a4a44a5a5a0a1e6a1e35e6a1e8a2aff5ada1daf2eda5e8a4a114a3e6a32e6a8a8ada1eba2e8a2aef5a0a1d9f0a2e6a0a5e8a0e10a0a4a110a2e30eee6a0efa479f4e6a336e8a5e6a31cf5e8a2adf8a8a1d7f5a5adabe509ee19e527fe5a5,0xe3eaea0e1bd0e04fed04fe04fe3e8a3fbf336f04fe2cff4aead4a8a8a554a0e53e2a3faf552a0e51e8a6e2aea5d51b1b50e4a553e2a3f9f335f48bf2a3eaea3d1b4a4ad31e2a2e5ea4ad4a3eaea32e1b0e2a553e2a555e2a3f8f334fd2a2aea48af2a2a550e4a221e2a2e54e8a1ffe1e4a3f7f552a52a2a1e51e8a1e543ef41bf1e5dd0e53f6f55eae9fe5207f580e5d55e8a4a2a2a4a4a2a2a52a2a3e5ea1e51eea2e8a2afe554a2a2a4a4a2a2a0eea3e0b3f5f333f2eff2cef0e4aea4a4a884a4adbfeea4a04fe04fe3304fe04fe2a2a511fe1e4a2a2a3e3a0eea1e2a3eea2e1bd0e2ad5e2a0eea3b0feea2a2a882e1b1e2a3b3b1e2a3b3b1e2a3f4f332f2eef2a4a4a2e2aea3e3a1eea2e4a2eead1b4a4ad34a4ad54a4ad2a4a4a08fe0e4a0eea0e3b001a4e3b8e5a1e3b0e1a1e4a0b0b110e4b3e15e0b1e47e100e4a991e05e0b5e4b3e00eba9e3a22774e1c992e70e36e54eea4e04fe30e1b30e1b30e1b333eea00110e00e19e37e14e6a3e0a5e35e4c3e04e34e8a482f32a33480f34aeaea0e3222a330e04feeaea1e37eea2a2a00e2a1e8a5e0332e05e8a3e033d2a4e320e2a00ebb000e7bd37b3ebb5e0336e27fe472f37b6ebb5e0110e0336a6a25e4b2e02e1001e8a1e05e8a9e033d1e2c24a7e3d4a4a3ebb2e3d4a4a9ebb7e031e5a2e45e5a5e6a4ebb5a4a44a5a5a0a4a2e5a1e6a8e7a5a4a5a4a5a5a4a3e6a4,0x2a0e52e2a0e4a2e52e8a5e2a3fff552a2a4a4a2a2a52a2a334a0e04fe3e1b3fef337f1b309f04fe2a882a2a473fea0e1b8e2aea2ad2a34a4a0e33e1b3fdf38a2d0f0e34e8a2cfe2e1b31b4e3d1e2ad1e2a333e2a335e1b3fcf3d33ea1b8a8a2a30e4a221e1b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 := dS 43 [0x12e018132474b018132470181d1d3247b0d01813247]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 902) (nx := stop_x_6) (dH stop_P 1176 114 [0x7e52eea4e8ad4a55d2a556b4a55419f2a3eea0e32e52a2a1b1b222a2a1b1b33402f3304fe04fe20af0e32e8a4a2a2a4a4a2a2a3ea3d351e8a1e58a8a2e54e1b0e57e1b401f58a04fe04fe209f5ead58a8a552a2a1e51e2a400f552a2a150f0e51e8a2e2a20fe2a2aea5d5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ stop_d_7_7)))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 stop_l_7_7)))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 1054 = stop_d_7.length := by decide +kernel
def stop_d_8_0 := dS 1641 [0x136254082807c132540814d013254714d2801325408013254fb728013254fb08c9d280132540828003d13254085cd280132540828013286d5408b9d280132540855d280132540828013f3d2540872b01324700d2b013254082b0d81325408382b0132472b0132f854082b780125472b01625472b281325472b280325472b2801325408f1e0132547013254e4d72b01329bd472b0118d25470160d25462b0160d254770188324700d0188325408018832549c089a0132569a01325479a018832579a0188325408013254792f701eb325601eb88325701eb8832540802d018832470901883254080d81883254083801883247ca018832540808018832540801883254a808580188325408fc0188325408018832f85408780188254701886254728188325472801883254082b088325477b801324700db801325408b801373d2540879db801325408aab801325408b80132b95408b2db801325408b80d8132540838b8013247c8b8013254080bb801325408b801323a5408b80591325408a9b801325408b80134825408e8b801325408b80132f8540878b8012547b80162547b8013625408b818832547b808832547b80188325408f6d0132547013254ec73c0135463cb80135473cb8013254080137b546b80137b547b801327b540874db8012547018a2546b8018a2547b80138a2540828b803254728b8013254082bb8132547,0xb016254701623a547059162547290162547079162547ca0162547080162547016254a87580162547e80162547fc01625470162f854710d016254770136247ac01325479801354601368546090136254080d813625408380136247290132547079132547ca013625408080136254080136254a8085801362540872801324700d280132540871d2801325408280132549c082801373d2540879d280132540828013254e6d08aa2801325408280132b95408b2d280132540809280132540828013254a0d08280d813254083828013247c828013254080b28013254082801323a5408280591325408a9280132540828013482540828ca0132540808280132540828013254a80828580132540828e801325408fc2801325408280132f854082810d01325408287801254761d280132540828016254728]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1054) (nx := stop_x_7) (dH stop_P 279 7244 [0x994ad4a08ee022e0a15fe2e0a221e0661e0221e0caca1e0d5e015fe015fe2e02023e0d00a0a62e023e9bfe9cfe9cfe0aca2e021e03a3a9cfe9cfe2e982e0d2e0d3a3ad9cfe9cfed0a99bfe9bfe99dd90fee0dae2400d2d5e21e04e2d2271fe44003ee27e01e0a0e04a4ad1e0a44a44ade00e44e08e0a221e0123f11ff1e071fe6e00e0a1e3c2e41e060ccfe4e00e0a1e3c4e44e0441e05e0accfedcdc4e3cedfe3c0044e00e0a3e3c2e41e00e1cd0e3d0a03ee630033d1dfe1dfed0a5e60e02e0a4e6d6679fe0d8e01e0a1e00e0a2e1c0e04a4ad1e0a138fdcdc4a1c4ad4a05ee0d4e08e0a2ccfe00661e0121fc6fe1e079fe8e01e0a1e01e0a4e1cdcdc04ffd0a4dcdc4addcdc4a8e0441e02e0a0e4d44e06600c7fe01af005bfeae01e0a0e04a4ad1e0a3cdcdc4ade0d4e08e0a221e0661e08c2e0de05fe3e0ca005fe05fedd00d0ad00d0add0a9eca100d1dd1d0a1d1d1eca0e02e0ad0d022eca78fe118e01e0a1e01e0a1dcdcd0e04a4ad1e0a1dcdc4a1e103ee00e14e08e0add1e0dd1e01e05fe78fe8e01e0a4dcdc41e01e0a1dcdc05fe9e16e0111e02e0ad3c00d01af002e05fe4e01ae01e0a1e01e0a1adcdc0efe1bee02e4addcdc2e1a08bfe050fe50fe1cfe3e04a4ad4a4a1e0addcdc4a0efe1a1a4a2e0d41e02e0ad400d5bfe008c8c00d10042e02e4a4dcdc405fe1105fe0e43e05e40dee1ce03e1007ee420e0,0xeeb0a1eebd1e105fe0e16e46edc441e72eebddcdc0e45e1c3e10edc2c4a3e43c3c3a001e4a0e405fe0e3cd10e43c3cd2fe4a1e4040d4d03992e4a0e40e64a2e3ceefe11e4a0e40e1c64a4a2e42c4a4414ad1e4a3c3c0e105fe05fe14a0e154a149f1e4a0e24a0e64a4a0e05fe0eca1e4a113a002e4ad411ddc3e10011dd10e01e13e05fed054f4003a3a11fe11fe40e054f3e41e1dd054f2e43e1d4405fe05fe11a0e45150f148f5500ff00ff20e40e613bf28c8cd0e05fe2e11a1a441e00e47e7441e02e0a0e466dcdc2e3caafe3c00efe0efe4e00e0a3e3c2e4dcdcddcdc3e01e0a04e1cd0a1dcdc4ad6edcfdfe1c00441e02e0a0e42dcdc6e1cc8fe1c00efe0efeae01e0a0e03a3ad1e0a3cdcdc3cde08cfe4e08e0a221e0661e08c2e0de05fe005fe05fed005fe05fe7e01e0a1e01e0a1ddcdcdd0e03a3ad1e0a1dcdcd1e1ae0d0005fe1e00e14e08e0acdfe21e0f5fe61e0dd0033fe8e01e0a1ddc11d411e01e0a1dcdc05fe9e1001c1c1e05fe2e0111e01e0a0e200e60023fe23fe00e05fe2e11e010e0d1e052f0a5e421ee13e02e0a0e413af44f2fe2e1d4d448bfe47e01e0a1e01e0a4dcdc41e0d3a3ad1e0a1e41e101ee08bfe05ee0dd9e0d04411fe0a40e0a2e41e10e03a3ad0a40e0a2e41e12e02e0a1e4d102e14a4a8bfe44e02e0a1e4f4fe40014fe14fe02e1d404ae00e0a2e90e0a2e90e04a4ad1e0a9dcdc,0xe1025fe001a0a019f019f0a0e42e1a6e05e40fee1ae03e105ee028fe28feae0d6fe7772fe1e0b0fe772c72fe2c170f2c03ee0aefe7e0f6fe21e0142f31e00cfe0cfe1e0cbfe5b1e01cfe3e07e11fed00ee11fe4e7baba1e3a445e3a22dcdc6e1cf1fe1c005bfe5e3a4e1c4a444a3e01e1cd01e1c3e72e3a3e3c3e45e3a446e3a0e466770e21e0d3a3a4e3cf0fe3c0043e01e11e3a115e3a0e200e6000e05fe3e16e3ad411ddc5e13e01e1d01e1d057f43e11c1c11a0e4399331dfe1dfe20e45e1c2e11a1a441c003a3a11fe11fe444e1041c0e00e40e1c1e43e70eeb5e3c6e14edc441e72eeb0e3c3e13e3c5e1c3e10edc0e04e10e0446e3a0e40e3005503e12e3a0a3a3a0e11fe2e42e13e0d2e3a00e3a1e4a16ff0e3a11fe0e4a0a4a4a4dcdc3c3c114a3e00e4a2e0d0e3a80e014cf4e3a146f400e300550096fe11e4a881e0f7fe4a3e0badadababadadaba44bfe144dada4a2e4175f1d4fe111eba40a16af4fefe4bfe0ad3fe10a85fe4a0e4adfe48ba98fe0a14bfba80a145f2143f41dfe0a140f1dfe13cf139f4416fe16fef3fe4bfe11c9fe1124f120a1cfe85fe4a0e4dae11fe0ade11fed055f12e42e3c169f3c17afe0e4399331dfe1dfe20e40e6138f1e3c3e17afe44d3a40e0440a0a40e11fe5e3c0edc4d0dd4771e41edc0e4a1e72e4a0e46e1c129f10e4a3e71e4a4e1c0e40edc0e40e00e1c0e41e1c4e711fe,0xe41e12e0e0fe3bdbfe14a4a0e101a01a01e47e1dd1e19a9a6e47e1d00ee43b1b1fdefe3b1e4198f3e11cfe3e1adfe1dae06fe3efe13efe113e06fe3e05e3b0e25fe1a1a33bbfe1e1a3b25fe0e05e1a0e03e3b07a7a2e1a000e3b0e00e3b1e00e11e1ad00a4e088d89a9ad1e0a9dcdc99fbfb50dd0a0e03e0addfe197f7efe0e0d8fe0d8fe2e028fe0a0a06fe06fe0e0a47a7a014fe14fe00e100dd0d112e006fe03e7dfe007a0041e1a0e3b3e081a1a2e0881a1a9a9a1a0e7dfe1a1a3391e1a10100d0dd7dfe4e01a1a001a196f4e1a0e0d3b3b3e05e3b1e0abafedcdcbafe5fcfc503b3b0a5e0d7fe0d7fe0e03e25fe4400d7a0014fe14fe00e100dd0d112e07a7a2e033441dfe1dfe40e0a8e7a1e041e05a5a043e01e0a0e7a14fe7a7a110e7ad7a7a3e4d064f1a0025fe25fe019f019f0a05e7ad04433441dfe1dfe44221e4661e420e1a60e423e7a4e4d3e7ad0e1a0e7a2e1a0e40d2e46fe7a003afe1e46fe51d0d0e0d5dd0a0a2afe46fed4e46fe2167a6127a7a00d1d0e46fe0a1e7a1e0d0d02e0a1a7a7a099fe8c1a99fe1a008cfe0009ee14fe0e1d2e86fe5a00ab1e86fede1d01e1daa1e19c86fe1e10ffe0ffe1e160e120cee13e02e0a1a5a5a014fe14fe1133fe3e100d2e8ffe5e424ee1d4ad2e4a0e42e1a0e8ffe118bfe1d8ffe1d011d0b1108fe2c111cfe1cfe2e43e10e01ad1ad4a2c2c4a1e4d1a1a5e18bf,0x2fe1cfe9afeb2fe9afe00aefe000c7e06fedd7e06fed8e06fe0e3b1e7a1c6f045e3b0e25fede7a5a5a5bfe0e402e3b4e7ad7a7a2e43b3b3e7a01a1a0e006fe03b000c00a003b3b0e03e7a1e43e0d7a7a2e088449a9a44226e7a2e4d3e7a6e05a5a040e05e0c1d144b6fe1e0c1e41e11e0c401a3f019ffd0194f1018ef1100e0cd0c0c40d0d110e2fe112e0d07e0cd2e0441e0c12e0d00e0c1e9442e0e2fe25fe25fe1b8f1e0c1e41e10cee03e0c9a9a1e020e060e0200e10e03b3b0e18e01e47e11bef0c12e0c6e409ee11e0c1e4b3fe3e118ef3e1000e0cd0c0c1e41e153fe53fe1bff1e12e0d03e0c1e47e11bff0111bdf3b10c0c25fe2e47e14e011012e028fe28fe00e06fe001e41e10e3b0e12e01c1f0e09a09a2e02024e0de418ee108ee05e81334de9a1e81e41e15e8433419df51193f151e8b1fe11cffe1e47e19a9a12e53fe6e46e13bd1e53fe1e41e1d11bff05ee11e53fe1e419cf3e1b1fe1a1a1b4f1a3b2e1159f1d3b1e53fe3b3b1e44e1d01e11e3b0e25fe2e41e10e3b06fe0e3b28fe3b3b1e41e10e08e13b3b1b4f1a3b19bf110b1a01a00e101e47e1dd1e19a9a6e407ee11a1b3f1a3b1e419af3e108fe3e1f9fe1dae06fe2e28fe6e06fe0043e088119a9a11882e43e100e1fe3b0e13e00e4a2e028fe28fe00e06fe001e41e1d1012e03b3b0e4d015e3b0e25fe2e41e13b3b5e40e3b06fe0e3b28fe3b3b1,0x8e7a4e067a7ad7a7a2e0443a3a3e10e3a38fe0e3a0a3a3a1e41e12e0115e010e00e183a3a0e3b3e450e11d7f2e11bbf1e3a1e405ee11eba1e41e5f3e11e0f2e180e11dcf8e416fe2e11d6f5e111fe11d1e38fe1e1b2e2a0e0a1eba28fe128fe13e01e0a0be7a7e75a5a3e0330a0a1dfe1dfe0e0a16bf0e7a00e40e020e7ae4fe1e7aae01e0a0e03a3ad1e0a1e7abe0e5fe3e0de23fe116e022e0a2afe2e0a20e060e014fe2e0160f23fe9e01e0a0fee19e023fe23fe11be00ffe2e0a9c2e0a20e060e0167f1e12e0d1e071f0a5e40dee1d002e4a1e41e10007ee1fbfed117e01e0a1e01e0a1dcdc405ee01e0a4dcdc2e1a1107ee0f8fed4e03a3ad0a10e0a2e41e10e02e0a1e4d104e15e01e0a1e41e100111e01cfe0a0a0e08fe3e48c0e11d4f1e10e0acfed4e05e40fee108ee022e0a9a9a9e422e1ca3e15e09a03b2e02024e062e044d0e00e7baba412e021e03a3ababa1e9442e08011e03a3adbabad0a1e41e115ee05e40dee1ae03e1be03efe3efe7e41daf2e1e3fe3e18e05e40dee1ae03e1be022e0ad0a9e4ca1e12e0d2e69fed0041e69feaeca4400d1d1e69fe1e41e10e02e0a40d022ecad114e05e40fee1ae03e1be069fe2e0ad0a9e421e12e03b003b3b003b2a47fe2a1b3b3b1c7f01c3f0e0881c0f3b22a31b32a21b47fe47fe5b2a5b2a22a2a003b1e1b1e2a1e01b5f001aaf01b01a4f0dcfe47fe0dafe2a0b,0xad4a977991a1a4a0aee0221e09a9a1e040e060e020e010e0f7fe3e00e4a2e00e1ad04a003e4a9771e1a4a4a0e1a001cfe4a4a08fe08fe0e4a44b4b2e1ad4a4ad000e0b0e09a07e36fed04e36fe62e042e01e36fe12e022e00e36fe2e912e0cefe2e0d0b0bd1e36fe97799dd911ee008fe03e36fed00e36fe4b0041008c1000e4ad36fe7e0190f00e0b1e0203f04a0b9cfe9cfe0b977991f1f1eaf90e0190f0b0e4a1e1a4a0e1a1e0bd02e4a1fef331e1a4a4a0e1a3e0b44b4b2e1a0e0d1a1a0e0d077f4c2e40b000b0b2c2c3e4c2e41a1a4cd0e411df101a0d99d21b1b21fdf44a4e4c3c3c11df0e4b442c2e4a1a1a40e1a3772e4ad44a4e4b4a4a0e1a0b001e4a4e4bd4a4a3e4d076f5bfe000b0e076f0e4ad1e4b8c1e4bd076f15bfe5bfe0e4a1a0441a4b4bd4dc4dc377331dfe1dfe30e41e5bfe1f6f44a65a5a6dcdc442c2e4a1a1a40e1ad992e4a1e4d41e1a4a4a0e1a0b001e4a0e48c0e1ad0e1ad44d1a1a0e5bfe2c4a18c0e11a1a110e1ad4ad2e4a4c5a5a4a0e8c2e10e1a0b002e4ad411d5bfe1e1d11d1a1a0e8cd074f1000b0b2c2c0a15bfe5bfe0efe0efe7e13e0efe110e1ad1ad1a6b2a2a1a4c5a5a1a0e8c1e10e8c10e1a5e02a771b1e01e1b1e2ade01e4fbe020e030e00cfe0cfe1e01d9f5b1e006fe3e07e38fed00ee38fed01e38fe0e05e7a5a5a0e080e01ddf00883a3a3b3b3eeb220e7a1d8f1e7a5e3a,0xe1ad0b0b0e0ecec0a1e0237f0e021af213f0e0d7fe03e0bd400d4b008c8c00d1004a114e05e0bbafedcdcbafe5fcfc50e0d7fe1b0f0dd07cf001e41ad42e1a40e1a0b000b0b2c2c4e4cb9fe0e4d11e1a300331dfe1dfe20e40e63e1a002e40e4b61a1a0e4004b4bd0a42e0219f4b0e042e01e0a5e4b00440e01e0a0e4b8c0e4bd0e4b4a1102e4debfe1a000b1eebfe04e4bdebfed1a11a1ae6fe1a4ad4b440e4b0e1a218f1a1a40e1a300331dfe1dfe221a1a0e4b3e4221a5e4b1c1c0e1a004c0e4000e40e00e41e01e0a0e48c0e4cd12e44e01e0a5e4c00441a5f0dd2e4cfe4b004c1e4cfed00d0ad1e4cfe4c4b4b4c0e02e0a1a4b4b0e5fe0099fe1a0001ee8c33fe8c8c5211f1e051a3e4cfe0a0a4c4c1e4b4c4c0e014fe99fe1a5e8c00110e00e1a2e12e00e0a226622e10e1a0e02e0a44b4b033fe2e10e014fe1a1ad2e33fed00d1e33fe100d1e33fe1dd1dd100d1d1e33fe1d1dd0e1d1d0e0d2e0a1ad0d1a00e8c100e100aa210f1e0aa1a5e33fe2200f61a61f8f21a00fe1a1e18c8c0e00e1d33fe1000b1e33fe1d4b11d411008c1e33fe18c18c1e1d1e11eef2e10efe0efed4b4b0e8c2e1a10e1a5001a0e33fe226620e8c3e13e8c3e10e8c00e1ad1e0b4aecec4e0b44b4b4c4c110b4a1001a1add1e3f0d9fe0101a020df04a5e0be7fe331f7f51f2f1ebf52e03bd9fe3e02e72c2c1e90b0b2c2c2e90e04a4ad4a4,0x9f03e4a43345114a5e0cefe4a4a0e0b11ec4decec4dfe1ec14dfe144d4ad14a252f0e424bf41e1ec242f23efec4235f232f422af4dfe1220f14dfe11e0f0e185fe4aececeafe4ae9fe204fecec441dfe4a1dfe1f9f444dfe4dfe1e124a11fe85fe4a0e1dae08fe1cfede08fed080f0e1dd080f5e4230f4c1e17afe399332a2a22664a1e42e17afe11d0b11d0111cfe1cfe10e08fe0e44e101a1a0179fd12c4a1e40e4b21ff444a4a3772e4a0e45e4b0e4a0e4001e4a4e4b1e44a4a444a4a440e4b0e41e4bd07ff1000b0b08fe08fe111cfe1cfe0e4d1e18c0e16e41a11044b4b1e1dc377332a2a217cf1d1e4b1e41e1dcdc112c4a44ad4a4e40b001e4a0e48c0e4cd10e44c4c21ef440e4ad40b8fe41a03992e4a0e40e64a1e4c0e4a0e40e4b64a4a2e42c4a441e10e1a110e1a51a207f1e4a226640e8c3e10e1a0b002e4ad411d4b3e1d0e1a1edf0e1a8c8c1e13e8cd07ef1000b0b08fe08fe111cfe1cfe3e48e12e1a110e1a51a206f552a2a21e405fe1a1a1e11e8c10e1a0eec0b0b1e1a0e021bf1a000e1a3e0b04b4b2e1a001a1a000e1a1e0b1e02e0bbbfe332e1a00e1a0e0b3e00e0bd00a0e0dd0a5e0d8fe3e0881a1e0a9dcdc99fbfb90e0d8fe001cfe0a0a08fe08fe0e0a44b4b08c8c00d1004a110e01a8fd0e008fe03ea0fe004b0041e1ad010020cf04ada0fe6e00e1a81a1a3e00e0b881a1e0883b3b89332e1a0,0x7fe0229f217f01e4f00b2fe9afe0088212f0b0020af0205f00b0b2201f32c31fbf22c37fe37fe5b2c5b1ecf22c0e006feb2fe9afe1cfe7e08fed00ee08fe0e0b0e4b25dfecec0b4b228f40405e0b5e4b00442e0b4e4b4a114a01a1a0d1a1e0bdd1e0b0e01e4c0e41e00e41e0883b3b25e4c0044001cfe1cfe00e08fe4e4c1e42e031a1e03d3e008fe03ebcfe000b0b0e04e4bd0100d04a025af258fbcfed1e0d5e040d0d3e0d01a0e0883b3b25e4b00442e0b42e0b3e4c5e401a4c4c227f0e405e0b4e4d41ad4d4e4c00440e0b2e11a110e1a4e0b226622e10e1a3e0bd411d4b4e12e1ad1a1e1d1a1e10008fe008fe001cfe00a004b004110e04e14e00e1a51a1a3e051a1a0e0883b3b226622e10e1ad083f43e14b4b110e1a399332a2a21e41e11e4b10e1a0b000b0b08fe08fe443e12e1a4b4b0e10e4b1e1d082f1000b0b08fe08fe5e4c5e13e1a110e1a377332a2a20e4c3e17e4c3e10e1a0e0b4e422cf1e105e0b1e41e100114a4a1cfe0b0b0e08fe2e42e10e01a1a3e0d000e4a257f1e4a3e04a4a884a0e03e4a43399110e4a1e11cfe4a4a08fe08fe0e4a44b4b4c4c110e4ad0e020bf0e00b0b1e084a3e008fe008fe001cfe00a001e43e10e01256fec0e12e01e10182f0d0e0883b3b81e41e100110e0bd0e0b0e4a253f4a0e0b08fe0e4a1cfe4a4a44b4b4c4c110e4a243f0b22bf221f100e4ad4a0e8fe4a1a2e0b20,0xe02200e9c022660d102e11e00e17fe2e11e012e0555a5a1d015e513311d415e5151500e58e11e59c0e52552662d152e11e52552e11eaa00282f3e500e501a05a25a0efad0e180e1d1dfe1e1d40e116fe16fe1116fe16fe1116fe16fe1116fe16fe0aee1fafa281f27affa25a5a23e16fe110e16fe2e1d07ee9c113e9cd2a6b2ad6b5e47e23fe09ee1287f280f279f275f6b2a2a6b1e423fe2e1214f2e180e100e1221e19a9a6e42e19eca013e23fed2a4a2ad4a1c3c1c3c4a2a2a4a6e11e05fe08ee100e180e13b0e120e11e1c40e19eca286f27ff278f274f4a2a2a4a3c1c1c3c05fe2e11eef1e105fe05fe0e11e05fe3e05e51a331a1adbbfe1a5e51a770efe0efefafa5d1a1ad51a1a551e1a00e53e1a02e522660e20e50e00e50e00eaa0e00eaa00110e1ad00a3e01e0a9d3fbfbd9fb1e01e0afbdcdc01fe0e0dd0adfbfbd01fefbfb01fe1e09b9b1e01fe3e020a0a9c9c0a0a226600e50e01fe2efb1e0d112e09c03e39fe0060020e56e13fe2e0881a1e39fe1ad31a1ad91a11a1a2e01e13fe1e01e39fe1a770e0efe100dd39fed1a1ad0efe1a1a0efe3e09b9b0e13fe2e1ad9e5fc33fcfcdbafefc5e5fcdcdc50e0fafa0adfcfcd5fcfc51e0db01e51e0213f02e50e200e60001fe01fe02552efc1e0d110e00b000b0b000b25ff37fe25ef37fe0b000b254f2c24ef2c37fe2c245f2c0244f0023df0238f0233f022df3,0x60e0dd00d0e016e09c06e39fe4e062e022e00e39feaaaa2e000fe2e0d01e39fe1ad77dd12e0d1e03a3ad1e39fed77dd1a1ad00ee02a4f0013fe3e0d07eeaafcddcdcdd003ecb1e0addcdcddfcfcd8e02aff2e00e521af2e08eaad21e0d61e0dd00d0e013e0d3e20e03e21a00d2e2d0e2abab00d2d4e2d0eab1a1add0e0d02e204e21a1aabab0aa20e0be200fe0e21e6d0e210e20e62e06e2b1e01e0a1e6d20e03a3ad1e0a5e5a6e02205e6219f7e05e0a3e61e2d0e013e0d2e56fe661e0aa64e56fe6607e65a5a002b0e56fe222e600fe2e6d5a5a002b2d0e56fe212e6d6d0e63e5a0d0d01e0a0e23e601e2218f1a5a5afdfe00ae21e02e2d1e20e03a3ad1e22eab088fabd3e06e20228e0be21e6d0e013e05000e529ef01e5b881e5b29af31e5b297f21e5b0e00cfe0cfe5b5b0cfe0cfe5b5b0cfe0cfe0e5b2a2a00528a8a228cf2e5b28af2a0cfe1e5b0cfe0cfe55285f00277f028a8a03e0cfe5b5b1e0cfe217f2a2a0205ee9cd6e9cd0d3e02e7fafaaaaace01fe1e0293f55290ffafad517791e10aee0221e09a9a1e040e060e001fe01fe6ecad00e18e0d0e3d24e633296f13328ff1dfe1dfed262eca3284f27df331dfe1dfe262eca216f11fcfe05ee6d09ee244295f1292f128ef5e2caca1e2288f283f27cf276f6e22eca215f11d1fe005a3e088113b3b81d311d410e0aaaadada17fe17717fe1e1007e1001e17fe3,0xd1e7ffe7e2b772b1e7ffe1e6d5a5a772b2bd0e7ffe2211e62e5a0e72eeb4e621ff11dcaa0e600e620e69c3e6d60e10e60e200e6d0e6d1e08ef21100e1aa0e19c9c1e10ffe0ffe9e66e1ca4e1d04ee13e63e10e72eebd2e1012b2f4e62e1dae21d1d2e2d0e25a5ad1d1d6e23e1aa0e20be2dd1e2caca1e20e62def2d4f2c7f2bff8e221ef11d2fe2202d0e2d1e2efe6b5aab5aab5a2a2aab6e1dd0aee12ddf2d3f2c6f2bef6b2a2a6bab5a5aab0e23fe21df2e1aa0e100e10ffe0ffe1e19c9c1e120e166e100e100fe0e1d1e34fe6b5ad5ad5a2a2a6bae1dd08ee100e1aa0e19c0e120e160e124e12dcf2d2f2c5f2bdf6b2a2a6b2b1f5a5a2a1f0e05fe21cf2e122e101beaa005eaa1ad77dd3ecb1eaad77dd1a1ad8e02b0f2e00e521bf2e07eaa00aaaa00aaaa00aaaa00aaaa00aaaa00aaaa1e0d00a7e01e0a1e01e0afbddcdcdd1e0d3a3ad1e0addcdcddfbfbdbe02a5f0001fe6e00ffe2e0a9c2e0a20e0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 1573 [0x8aa013254a8080132b954a808c2d0132547c2d013254a8080c91325470c913254a8083801324a87c8013254a8080b013254a80801323a54a80805913254a808a9013254a80801348254a8080801325a8775801326aa58013254080958013257c85801325408580591325408a958013254085801348254085801325a8795d013546013d4d5460178d25462c013254701cfd325477e8013247e8013549c709e801325408e80d8132540838e8013247e80133a547e8ca0132540808e801325408e8013254a808e85801325408013254f4d7a5d0132547018ad325477fc01324738fc013247fce8013547013254492f70133d2546062d1325470146d3254770132f847e8d013254771d013f8547090132f854080132f854a0d08380132f84731d01325470cb132547c8013f8547080132f854080132f854a808710d01324710d0d813254083810d01324710d013f8547013254d8d70143d254685d0132547019ad3254777801246b2d7801254709780125477801254a0d7780d81254738780124678ca01254708780125477801254a877858012547761d01324761d0d813254083861d013247013254b8d70d7d1325470156d32547701624600d016254771d01625470162549c701673d2547ac016254701d0d625479801654698016254701686546016862547b2d0162547090162547016254a0d70d816254738016246c80162547,0xa90d8132540838a9013247013254c8d70137a54601380d5462ad013254706913254770134824705d01325470901348254080d813482540838013482478901325475b0132547aaca01325408c8ca01325408ca0591325408a9ca01325408ca013482540877d0132547018de325470870132608701324708aa01325408080132b954080809013257080d813257083801324708c801325408080b013254080801323a540808059132540808a90132540808013482540808ca0132570801329b4708013e1d25408080132f1d5408080120d254701f925460801f9254708013f92540801913254708019132540801db325470801db32540812d01324a87701324a87e3e013254a80801380e254a808ecd013254a80]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1054) (nx := stop_x_7) (dH stop_P 765 6832 [0xef3eaa2b6f2b2b00e5aaaa0000fe0eaa226f110d2e5c5eca1318f1310f1308f1e5c2e9f2eca2e2f2daf2cdf2c3f1e5c0e6225f11166fd6d61e5cca31dfcad1162a3f6d6d2e5c66d0e6d25e5caeca31df2ca5a5a772b2b307f0e5c212e62f1f22e8f2eca0e72eeb2b5f2e62a3f1e2224f117aa0e600e620e69c3e60e2d60e10e61e200fe0e6d2e73fe5ecad2d2e2ca31dfca1317f130ff1306f1e73fe1eca2e4f11d122e1f2d9f2ccf2c2f0e73fe2e22adfd2223f11165fd2e2d0e2d8e27ecad22ecaaa0e20be2665a5a316f130ef1305f3e22fbf210e21eca2e3f0e1d210e22e0f2d8f2cbf2c1f3e22adf22a9f0e24e600fe0e2222f11164fbeaabe1003ee15eaaab5a5a0552e10eaa0ffe2eaa9c2eaa20e168e11e00e1d0e13e0d2e01e60fe1e0d01e60fe1d77dd01e10eaa304f0e60feaa1772f0f1e1be017fe6e00ffe0ffe1e09c9c1e020e060e0d00e10e0aaae09c09c2e00ffe024e062e023e72a2aaa07ee13e0de1d4e0dce013e06eaad4eaad5eaa1d2b2bdd2eaa10ecb1eaa12b2b2eff1e12eaa9c2eaa0ffe0eaa20eaa60eaadaa0e10eaa1e02d7f5eaa2b4f2b2b00e5221f110aaaa00d0eaacbddcbcbd1cb1dd1dd1d1cb12faf12eef1e1cb2d6f2c9fcb2b3f2acf2a8f2a2f0e16fe220f11d3fedae9c0ffe3e9cdae203ee12e27e12dff2d5f2c8f2c0f4e22a6f1e22e1daa1e1d01e10ffe2e29c3e2ae1d01e1dd1e1,0xa0e09c0e5b345f0e0343f4e07e2bfed00ee2bfe005a5a550e11e52bfe0e52552662e50e055ce3a4330aa3e1881e0d53e05adada203ee11eba25a5a216fe16fe6e180e1347f0e1220e8a0e19c8e10e2d6e2bfe2e18e2bfe0e10e09c03b2e02024e062e023e7baba0a05eeca12e0d1e055dbabad0a17791e10fee0d2a00d0a4b004c0a2a2a0a11ee11e080e13b0e120e11e4b26e13e02e0a4c4b4b08c6e1008c2e100d2a00d0a5e4be11e080e19c9c1e1226e40cee13e02e0a1e414fe2e18c12e14fe2e100aa00aaaa332f00330faa5b32ef329f5b325f320faa00aa302f2fcf2f7f2f4f2eaf5b5b2e7f02dbf002c4f02b7f02aaf00e0cfe229f0dafe00ffe7e9cd6e9c4eaa200eeaa1e631ff5a5a31af3ecb1eaa5e5a5eaa4e6228f5a5a05eaa3e6d0e610e6d0e610e600e6d0e64e07e21e02e2328f1e20e0aaaa30bf1e22eab5dfeab2e6f9e00e26e00ffe2e29c5e2d0e010e0d0e01be09c06e61fe3e00eaa3e03e212e0d2e01e61fe1e631ef212e0d2e0312faaaa30af0e61fe25e5ad4e0d9e03e63e08eaa23eaa8e23eaa2e2327f3e2d216ecb7e2d2122abab5cfeab2e5f1e07e2d200d2d3e2227fabab0d009fe7e01e09fecaca1e08eca1e0311faaaa309f0e09feaa1772f3f1e1be0ca6e00ffe0ffe1e09c9c1e020e060e00eaad00e18e0d02eeaabeca8eaa20eaa60eaa00eaa319f3ecb1eaa12b2b2f2f3e1daa13eaa2c,0xd1e25e61e02e205ee0d68e0361f5e09c06e2001eee2442e0d2e0d3a3ad9e211ee0d09ee24400d1d9e21e06e22eca22ff110d04ee207ee41e08e22a0f221e400e41e08406ee23e48c0e400dae2de11e080e19c9c105ee204ee44e04e2d0e22e18c2e102e1005005500528a8a20356f0034ef028a8a022df0dcfe0be0cfe9c0cfe0cfe23e2afedae2afece535ef4efa1e51e7a5e53afe7a7a022cf11001ee512e522e52afe2e520e560e51e00e5d8e53e06c2e00e80fe55d0e00e5359f0e80fe5977901ee001ee17fe017fe1e0221e02afe2afe1e020e060e057e05e17fe0e02afe06e64fe4e062e022e00e64fe0e53e035df55358f0e64fe51e7a07ee007ee3bfe0e16e50dfe8e5d0efa1e57c0dfe0dfe7c2e52afe2e520e57c7c0e0dfe0e51e0355f5e57c0dfe0dfe022bf0dbfe055d500d5d0eee5aa55fa28afafaddfa28a8a2fa354f34fffa28a8a222af1e5f198ffefebe16fe9c16fe16fed5e2afe227e2afe03eefa1e503fe7703fe02ee07e500550055005500550003ee507e5d00a7e01e0a1e0d55d1e0a977901ee0197f00de01fe001fe1e022e0a2afe2e0a20e060e0d0e0d3e02baf01fe2e02afe06e5efe4e062e022e01e5efed2e0d1e055d0e5efe0a977904ee0196f0009ee13fe013fe13fedde5003efa1e0adb77db02ee08e5221e0661e0d0e0d1e001ee50552d1f0e51e05e5b1e027721e2a6e02201ee0220e8,0xe3d8ade43e02e0a43e62e18c2e102e10033388f2e382e301ee8a6e3385f2e3383f337ef6e8a0379f1e3223e301e8a2aaf8a8a233f01a4f004ee3d6e3d5e307ee6003e6a1e35e60aee022e39c2e3ce633003305ee001ee64e6a1e25e66e39e07e35e033ce084e3006e9b446a6a31334a37dfae70e32e6ad772e31e02775e6c0dfe0dfe3e00e6a8e33e0d07e3003e3ae7a0e05e4ae77e6a01ee8a6e6a12e1dfe381f7a37cf6e8a1e6a223e1dfe36bf1e8a2a8f8a8a232f4416af06ee6a223e1dfed0e3d6e305ee19e63378f371f332a2a32e62e1231f2e180e100e1221e19c9c1e102ee600e120e1d0e3d4ace63e7a4a44a4ad4a4ad4a37bfae63304a07a1e31e1dfe33137bfce6cacad0e61e3377f370f331dfe1dfe4a4e62a7f66e6fe4a41a2f44a1e427a04ad2e204ee67a7ad433d1e21e6d2e63376f36ff37e22a6f22230f44169f1e2d06e2625e602e2d9e36e9b6a6a0ad77ddae72a5f9b00ddfe000e32e6ad772e30e020e9bd0e9bd441e00e6a8e33e021a1a2e088e32be9b400d6a3d1a1addce72a4f1a001abe21e05e23e02e200ee03e20cfe2e2366f2e2363f0e0362f1e0ae2d00ee3cfe001e7c3a3a0e41e3a3cfe0e3a23a3a5e7c1e00e43e02e3368f3e3a0e450e7c365f13e4881e0d3a3e07e2de41eba2e236bf1e22a2f221e480e2367f3e216fe2e2364f19e40e1dfed2e3cfe6e28e3cfe0e23e005ee60e03a3a,0xc0e93a7f0e30e7c2b4f301a2e339cf041e33e7c2e4881e4d342e30e2d3e201ee46a3a6f3a2f6a6a397f5e22b3f221e480e239bf8e28e40e8ad6e1efe4e2be1efed1e233001ee606ee40e72eeb1e401e62b2f22ae40e28e40e62e6a303fe8e72b0f0e1a03e30e00e63e1a0441a1a1e31e01e34e03fe71a71a2e32e01ebbfed00a2e0dd0a9ce70e0a4e979791e720a0a1efe1efe1eeb00e70e020e9d0e9d4402e3001efe03ea1fe0061e724e93afe3afe00dda1fe9ae761a1a0e03e3877001e73b3b4e971a70e1ad332e06a6a0adb8e72affdb0237f03e30edb66332edbd1a00d44005e34edb7bafe7bafe33375f770e09c07e2d01bee2442e0d2e0d33d9e20fee0d04ee209ee41e78e22aef22b9fe4e400e4846e24e47e23e460e404dae2be100e180e19c9c100ee2ca112e208ee41e76e22e162e101236f2e1ae8a2e35e8a002e3de08e30cfe2e8a396f2e8a392f0e038df1e0ae3d00ee3ae8a2e6a5e7a2e6a397f5e8a2acf8a8a235f440a8e6a16fe2e8a394f2e8a390f38ff1e8a38af11e8a2ce6a22be8a0ae20e033d5e201ee001ee26601ee00e42e036af22e09c4e326e316ee6331e06e6a1e35e611ee0d0e3d205ee610033d8a8ad25e60e02e0a2e62eca234f110d0e3d0a03ee633000e3d8ad0e8ad0a7e6331e01e31e8a0a0ade63e02e0a4e62abf664a044008c4a001e4d0e3d6e3de1d01e1881e19c9c1e1226e4ae1,0x5fe0e01edb631edb5e8d3359a9a1e83cbf333c7f53c2f3bdf509ee03b6f6c9e013e02e9a7e0558e0d1e3dbdbd6a6a0e3dbdb0e33b9fdb3db2c0f3e30edb66331edb0e1333b3f11391e30e0db1e30e9a5edb0e7dbd0e01edbd31edbd1e3d6a6a3db7e30edb50edbd0edb2e33b8fdb2bffdb0d03e30edb66332edb3b5f1334a113221e3d7a1e399d1e5fc5dfafa0e5fc1e51a5fc2e50e250e6522552efc4a11501fe6e5ddbfc0e31efc550fcd0e01efcd51efcd2e500fc5efa0e5fcfc33db50efcdfafa0e5fcfc2e51adfcfc05fc2e50e250e655dfc52efc1e52552efc3b2f11501fe50e9a7e01e80e02e51a3351e0d09a9a1e8d33d51a1a504ee0d09ee003ee9a5e21e04e22bcf2223cf44003ee23e802ee655d3e9a1e85e65e84e62bbf6623bf01a9f0be89eca3e9a1e8133d1e15e83a0f33022eca23af11005ee8d3357e9a2e8d334a54ad55e839ff33034df502b8f273f04a001a6f00de82d1e324a5514a1d552e08c4a11a6f00be89e10e819e9a2e86e49e15e9abe18e81e434cf2e18c2e102e10020e06e21b1b0030e23a9f3e203a8f003a1f3305e22b7f22238f1b1b0881e239ef0ce239af0e2399f0e230e29e1efed00ee1efe7e000ee246e03adf333abf5e208ee020002ee20e60e70e00e4000e46e7877001e73b3b3e92e41e72200e1efe000e4663e97c7c2e0221e0d41e01e3d1e32e41e31efe0e32330e466331e7,0xbaf2e3a3a3f0372f0350fd02caf27bf020cf4a0dffe1acf084a0083a003d1f00d01e0bfe2e3a003a3a003a3a3e00eba3a1a1a14e3a9a0e3a83a3a933991a1a5de03d0f9a9a6a6a2da6a6a2ba1e9a1bafafa1da3efad6a6afa1baeafeda1dadba1e9a3e8f6a6a3e2ffa3dbf3d2f3efa3d0f1e9a3a2f6a6aba34fffaba2c9f27affa23efbadefebadd7e9adde9a85e9a9924fe93ebefe9e9199ddbefe33e6f99330e93b9f936ff92c8fd9909909919989900990e890e9a5e90e71a1a070e6a3e36e9b7a7a774a6a33d7e7471e3008e33e9b993e70e6a8e3001e3d4e79a0e3888e9bd1e9b13fe1e9b177d6a3990e33e1fbe7992cfe93ebdfe6e97a7a994adbdfe0e9dd9909909922e9889a9a0e913fe0e9d0e91e30e93b8f92c7f1a090d91a01a01fe1ffe1a3e87fed87fe61a1a22e1a13fe11a11a1ad1a4ad87fe13fe13fe3e1a50e1ad1a1a01a1a01a1a11a1a800889a9a8d91a1ad31e1a5500e1ad1e1a01fe20fe1a3e6dfed6dfe61a1a441a1a01a1a01a1ad0e1a00889a9a1a0e6dfe1a1a3392e13fe0e1a11a11a1ad1add6dfe551a1a13fe13fe1e1a54e1a26fe00a7e00e0a2e90e0a2e91e0d3a3ad1e0a977991a1a904ee0209ee03cef3353ccf333c8f53c3f3bef53a1f33034ef502c4f277f023df01aaf0de83ffe7e8d00ee8d1e31edb3cdf6a6a3fc1e51a5fc3e30edb5e45fe2efc3b4f11396e32e45fedb45fedb0db4,0x6d24a30fe30fe14a1d30fe30fe3e02e0a3a4f0373f0353f30fe02cff27ef04a00b4fe008c4a001b4fe00d00a3e0411fd0a992e088d89a9ad1e0a93399fbfb5de019fe0e0ad0e0ad0d0d30fe00dd2e0402f0e01402f0e0d2e57fe5e4be10c0c1e181e19a9a12e57fe6e47e1005ee43e02e0a1e4352f2e18c2e102e100d00a4e088406f89a9ad1e0a93399fbfb51e0dd0a99de057fe0e0ad0e0a47a7a0d7a00e100cefe402f0d5e026fe0e08a2e03fff2e03fef2e08a6e93fcf2e03eff2e0977991a1a907ee088de9ad6e9a3ffe0e032e022e05b2e026e93fdf2e03fbf2e0933993ddf3d6f507ee03ffe0ae8d6e800e6a3e33e08e93a00baba8e3a27e3a4e9392e700d1e3a22e3a5e066e3a9e93a3a00baba3a3a77ce3a00d1e3a6b3a3a3e93e01e3a00baba6e3a27e3a4e91a92e1a998a1a3ebffebe911a1a3faf3eefbffe1a9330e90e1a61a1a01a1a01a1a14e9b9a9a82e9b1a9b3e1a0e6a8e3001e321a5e300ee911a1a3f8f6a3933991a9e7d2e48fe5e4ae1003ee15e3a1e4351f2e123ff2e1810e00e13e48fe9a9a6e48e11e00e180e100d01e48fe2e3a003a3a003a3e01eba3a1a1a7e00bfe2e3a883a3a9a9a0e3a933991a1a53e0d1e0bfe3a3a003a0e0bfe3a3a003a1e0bfedddd3a1e04a4a3edf1e0bfe3e9f4a3e3f4ad3dcf4a3d4f3d3f4a13a1e084a0bfe0bfe9a9ad4e0bfe2d64a6d24a2d14a1d24a1e03d1f003,0xe92290e2cfe2e9220e942ff0e9419f4a90e499299099d9909933dd0e74fefb01feddd74fe01fe01fefb551a1a501fefb80081e74fed9fbfbd31efb5500fbfbddfbfb1a1a0e74fe0e1ffe43df226620e01fe2efb4a114a550efb07a0d7ad0efbdd0e81fe800fbfb88fbfb9a9afb0e81fefbfb33901fe0efbddd81fe55fbfb01fe01fe51a1a5dfbfb001fefb1a1a0e81fe0e20fe43cf22662dfbd3efb0fb00e01fe2efb418f11150f555e81a3359a9a1e8d33d51a1a503ee0aae01e80aee03b7f0e03ffe06ee9a2e9003e9a1e0a97799dd90bee01e8438f00e6a0e0433f8a1e0429f421f1e040ff0e0404f3e0d00a5e00e0a5e9dd0a979779be020e0ad1e0a0e90e00e320e9428f0e940ef440e0d8e37e96a6a393399ce70e32e6a20e93e060e9427f0e940df7a7a0e0d00a7e01e0a9e01fe1e0d55d1e0a97791e01fe0bee022e0ad2e0a20e060e0ca01fe0040cf0e0403f3e0d1e6efeaaaa00aa1e6efebeca100aaaad1e6efe1d1d1e10e02e0a3a5f0374f022eca241f110d00a7e00e0a2e90e0a99d77d91e0daaaad1e0a97799fbfb90bee06efe2e0ad2e0ad0e0d0e01e01fe40bf0e013e0d00a3e00e0a99d0e9d3e90e0a5e9dd0a9fbfb99fbfb9be06b0e0ad0a3e92e01fe4e040af110e0d1e19fe0b0b000b0e19fe0b0b000b1e19fed30fed30fe0b1e04a4ad1e19fedd4add4a30fe4ad4a0b0b1e01e0b9a9ad4e19fe2d64a,0x413f0408f00e841fed26fe81e01e81e0882e981e00e893399451f446f51e08800ee08e8d2e84e0200e30e00cfe0cfe1e0432f5b1e0420f0e0409f3e041fe41fe00d90b8f4e946bf468f0b8ffb991a0e9fb2e9b9a9a32e9b99b9099b0e92290e8a3e90e01fe2efb41ff119330efb0996990efbd8e37e96a6a393399fb9e70e31e6a22993e303e90e01fe2efb41ef110e74e88fe2e98467f0e88fe897799450f445f905ee026fe26fe8e0802ee06c9e017e00c1e05e8d3359a9a1e8463f33459f544ff444f5526fece803e83a7f330355f502d7f282f0243f0e0fe00e8d0e82e9a43af1e30435f5042bf423f0411f101406f08d1e85e9ad6a6afafad1e9a462f6a6a458ffa44ef443ffa0e9a3d0f0e9a3a6f6a6a0a354ffa0a2d6f281f0a242f0a1b1f0a8de26fe86e9a3d0f9a2439f1e6a20a16fe16fe434ffa10a431f142af422ffafa41df412f10a1405f98fe0a6e9ad9ad0e9ad90b6f2e9dd0b6f345ef0e943ff0e9376f92d5f89900990e890e9a5e90e79d0e92290e24fe9229966992299110e941cf41bf90e19933199099d99099d330e76a6a33d5e74e33e9b994e70e35e6a220e9b430f0e9b4a1172e30774770e3d2e300e380e39a0e381e3d1e9b01fe2e9b6a6a3990e3457fbe70e32e6ad773e30772771e3229b9b110e9b41af110e7d90b5f0e9dd0b5f0e9d0e9889a9a0e901fe0e9d0e90e343ef0e92d4f9090d9d0,0xe50e10e5d1a1a150f55445efa0e55e40e57e42e520fe0e52551e417fe17fe52e15444f547ef11051116ff5d1a53e4d0e186e43e16fe5e1d6e47e1fafa443f3d2ffa1e447df2e1476f116fe6e1d4fe1d5e20fe1e23e13e20fedd6bdd6b4b44b44b44b47e8c0eca44d1d1dd1d6b1e4caca0e8c0efe0efe442f1a3bcf1ad1a6b44b4b48c3eca0e1a1e1fffe3d01a0d31a6b6b9a1a9ad6b6b441e4b441eca4e8c0fffe3e8c0e17e01e0a9eca0e03a3ad1e0a1e41e19e02e05fe1e00e14e08e0a440e1c0e00e05fe6eca8c00e13e02e3fafa31a552e1a3e35e03fe473f111a1a6e32e90fe1a90fe2e1a881e03fe001e03fe3303fe03fe6a0e303fe03fe343ff3303fe303fe2dff3e35e03fe472f11391e30e003fe1e30e9a5e03fe0e71a1a0881e03fe001e03fe0e6a303fe7e30e03fe50e03fed0e03fe0e343ef3303fe2def1a01a03e35e03fe4a113221e307a1e399551afafa0e51a552e1a2e522662e54a111a1a6e5d03fe1a0e31e1a52e1a0e501a1a01a1a0e57efa0e51a1a3303fe51a1afafa0e51a1a0e56e1a2e52266201a1e5115e5471f110e1a05ee8d3355e9a1e8d334a54ad509ee0de8200e30e020e0100e57e0be89e1ae9a2e86e45e13e000ee110ee046df1afe46cf1afe464f45ff45df45af1afe452f447f1afe3a8f0379f0356f1afe02dbf285f0244f01b5f05e26fed6e26fe43bf0437f0436f1afe042ef426f0,0x557a7a10e51e17c7c0e11e51ffe0e525526622550e11e4a44ff55114a4ad1a2e54a7f03e4a4a2f410e31e11e50e117fe17fe51e101495f07a27a25e10e4d5e123e10efa44ef3dbffa27a7a216fe6e1175f180e14a6f0e14a1f21e149df6a7e149bf0e1494f0e1d7e1ffe3e1be1ffe0e09a09a2e02024e062e023e7fafa504eeca0e52e3bfe2e0d55dfafad55e7a0dee0d07ee244d1d1d9e2474f44df3d9f3c1f6e22eca248f11174fd0e3d205ee61d133d6a6ad22e62eca344cf3d8f336a6a22e62eca247f11173f7e01e0a9eca0e03a3ad1e0a5e7ace04eca246f7e08e0a20e060e00e23fe3eca2e23fe0e13e0dd6bdd6b7a3afe7a3afe7a3afe7a6b6eca1e14fe7a7ad1d1dd1d6b1e7a14fe2eca31a0d01a3d6b6b9ad9a1a6b6b21a67a61a27a0e14fe2eca2e14fe111e14fe1a44bf44af3d7f1a3c0f1ad1a6b1a7a7a3afe14fe5eca1edf1a11172fd5fe0e1528a0e500e5b30e5b1e8a223e0cfe3e5b2a2a48af2a50e1b0e21e5b0e0cfe55447f446f3d6f3bef528a8a2483f2e5b05b0cfe2e5b245f2a2a170f23e20fed5bde20fed6e20fe3e06c0e00e7fafa4aeca441e055486ffafad51e41e10aee0221e09a9a1e0440e6c0e03eca1e50e18e0d82fe0e400339a9a10e82fe3e43e15485ffa6e1445f3bdf47ff11017fe0e10e82fe0e20fed21e40]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 := dS 995 [0x18132460fed132547019ce3254719e013254700ed13254771d701324700fd132547012ce3254759e0132547079e1325477013249c754d0132547041d132547b1d0132547c1d01325477cd01325470132772f54745d0132547013296d54701aad35460134bd54601be132547010de32547d8e013254702ae132547701324e6d7b5e013254700ce132547e7e013254769e01325477aa01324770132b94748e013254706ad1325470970132470900d01325709013259c709aa01325408090132b9540809b2d013257090132e0d470901370e25408090132562f540809013efd25408bb01325470c3d13254703e01324a0d7701324a0d70901325a0d767d013254787d01325470d813259c7aa0d813254080d81325a0d71c013254701c0d3254771d3801324738013249c73801324e6d738aa013247380132b94709380132473801324a0d7013249467c801324709c801325408c80d8132540838c80132470108d325601325dc6013254dc71ad013254706a13254770b013247090b01325408380b0132470bc8013547013254592f729e01325470f5d132547701323a4722e01325470c0125460901323a54083801323a4742d01325473ad0132547705913247090591325408059d813254083805913247059133a547013254bbd7012a254689d013254701e9325477a901324709a901325408]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1054) (nx := stop_x_7) (dH stop_P 1195 3697 [0xd4e6071e18c1a0e13e005ee60e033d1e0a5e68e01e67e00e14e08e0a20ce6caca1e08c00e13e08e21b1b9932e24bdf2e230e203e20cfe2e24b9f2e21e345af993c8f34e22f4f222c1b1b2c22024b4fbe2d00ee2cfe2e90e4a3e48990e02e4a0e417fe0e94b8f10e4993c7f92f0f404b0f0e424a4a2cfe2cfe0e4a0e4664e95e36990e4d9d93e35e47c7c0e32cfe0e32330e466331e7c992e34bbf02e4a0e450e7c4b7f7c7c2e0dfe1e4631e4459f37c2eff4a43dd4a4a04aff05e2be44e280e24baf3e216fe2e24b6f2e21e6a458f3e2f6a4e22eef2224bf4e44b5f24aef0e2d6e2cfe4e2be2cfed2e201ee10eee4d44665e21e3457f3e1f31e22e62e14e44adf220e09a06e20019ee2442e062e0d33d9e20dee0d07ee244d1d1d9e2475f456f3dff3c6f6e22eca24af11178f008ee20e03a3ad9e23e02e28e0249fae005ee2caca1e0600e43e0d08ee231a0d01a3d05ee2cacad227a7ad4d2d4e2d3e24461a4467a1a455f454f3def1a3c5fae22ebf2e2b8fe1a44177f176f528a22e5b1e0cfe552c2a528a8a20cfe0cfe0e5b0e5452f451f3ddf3c3f528a8a20cfe2e5b2c2a2a2c30e5b00e5b4a4f21e5b4a0f33e5b1e0cfe00e5b49af5b5b6b6b7e1ffed00ee1ffe2c4a7a7a4410e4a4a9f4a4e1450f3c2f17fe18810e03e4a4a3f41149ef33e101496f0e124a4a1ffe1ffe4a4a226620e17fe0e11e4ad1a1a4a0e16e17fe,0xfe68fe124fe24fe9e2de9a9e21e88e2301f221e8251f1117efd09ee244004def1d9e21e04e237af2e2300f22250f111e09a07e2d026ee2440e01e312e0d33d9e214ee00aee20e03a3ad9e21e02e28e02fff11e00e17e0ce206e2caca1e08c00e13e0d07ee244d1d1d9e231a0d01a3d07ee28c1a1e10affe1a461f1a3cafbe22fef12fdf0e1a1e1affe0e100ee34d4f6e8a345ff1e34e8a2fcf8a8a2c1b1b72e39e8a2e200e34d3fbe3d05ee30e4a1e43e70e4003e33e9b994e70e32e6a0e45e6c4a4a2e70e33e40e35e6a02ee41e6a4e8a2faf8a8a1e42e6aae8a2e46a6a4401ee6a22be6ad2e205ee1345ef3e6f32e22e10eee48e21e61e44bcf0e40e09a4e326e311ee60fee413ee0de605ee45e01e45e047e08e0abe6caca6e43e0d0e3d3de609ee400e41e31e6a33ce65e41e72eeb6e62f8f663e40e602ee34cff4e8a0cfe5e8a2e3223e34bdf2e8a345df1e34c9f2e3033a9f5e8a2f7f8a8a24ef2a2a70e2d4e38ae3d6e33e006ee6440e01e6a1e35e60cee022e39a2e3ce60e30e18e0d0e3d7e34ccf1334caf6a6ad21e4345cf3e4f336a6a21e624df1117af03eeca1e6330e1001e39a0e383e3d1e117fe3e1775e49e70e32e6ad3e72e12e702ee6ad4e116fe2e105ee41e6a4c7f2e14c4f443e8a6e13e6a24e6a2e13e6ad0e3d302ee6447733d6a6ad35e630e732eeb6e62f5f0e1a1e173301a071e31e6a337e6caca,0x1a51e011a0bfe3a3346af8e81a1e3035bf535af1a1a30cf1a2e5e8fe1a01a181f0ae6ade41e9a20e6a2e230bf221e47e9a4e24e9a7e27e46a6a226a6a0e23e9adde6a02ee8a442e6ad6a6a4eff1e9a5e8ad2e6ad2e6a3abf5e8a30af8a8a258f44dad6a08ee9a223e9a1e8a1e1cefa05ee12efa1e14efa26a6a2fa6e1d104ee9a3e13e9a6e202ee1fafa468f3eef6a2e26e18118a8a1e29e18a8a118a8a0e14eaf2e8a6e2be8a2e6a05ee207ee11e6a21e15e26e102ee6a3e13e6a0e9ad3e9a16a6afafa0e10e9a2e44a9f1485f1fafa467f1e9a46a6a4359ffa1304f1fa257f4a1e1fe14a4e9fde9a83e9a2e41e6a44fafa1e12efaddaeafe4adda98fe4a1e85e29fe19aae405ee19a9a9e1d2e1d2eda1e4358f2e1256f2e1889e9a2e13e9a02ee8d3355d2e80ffe1e84e2f334bef54a8f484f50e83eaf3e83aaf3336cf357f5349f303f28df5255f1e6f1b6f180fae21b1b99334d4f6e23464f993ccf30e237ef2e2302f22254f2a2ab0fe881e24dff0ae22e8a00e24dbf1e29e24fedce24fed21e24fe1e91e1991e40e93cbf437df9189900990e810e9a5e90e714daf0e12290e24fe7e933d9d92e31e7c332e42e10e324fe0e32334e7c0e9463f3437c1253f13dd2e34def011e33e6a4e14cbf31014d9f07e26e49e16a462f3e8f6a0e237cf0e22e1252f2e19a9a1e14e0f4ddf2e2ae14dcf0e14d8f0e1d2e24fe6e23e24,0x9a9a5e90e4005e49e02200d6a2e01e462e97c7c4e00e6c005e3008e9446a6a31330e4a9e00e32e6a1e41e02e90dfe0dfe2e04e9339a9a5e92e1005e17e06b6b00dfa3e91e53e01ce01e0a1e01e0ad77d0e03a3a4eef1e0a4e6f774c2fd4abf488fd03ee025cf7e08e0a20e060e0221e0caca1e080e019e02e73b3b25fe0e025fe25fe3b3b25fe1a770efe0e025fe25fe4edf3b3bd25fe4e5f774c1f0efe1a1a0efe000c4e00e25fe0e3b0e020e060e020e010e030e0108ee020bf7e0ae401ee13e07e109ee0889e9a2e16e9a0e032e022e05b2e025e90e51e01e81e1b1e2a0bee029fe0ae8d6e8de40cee107ee02ae02e19e02e7ecec40e00b0becec0b17740e00b0b4ecfececd0b1e41e17e046e0314f11e00e19e01eec20e060e020e01e120e01e18cbe01e0a1e01e0a17741e04f7f3a3a4ebf1e0a1e41e17e046e0313f11e00e14e08e0a221e0661e0221e0caca1e08c00e13e009ee0dfe444e6a1e35e7a02ee303e3d2e33adf5e0dfe312f0dfe0dfe25af4408e30e52e11e58a0e32334e7c0e946bf55134f6f1a2e30e0dfe3e34e1330e10e0dfe0e10dfe0dfe10dfe0de40cee1d1de8002e1d01e81e435df6e109ee8d3353e9a1e84e4f334c0f54aaf487f559e0a0e30035cf54e0259f2e08e86e9a200e30e0221e0caca1e019fe0e013e005ee81a3350e846af9e9a4e821a1e323a5511a11a553e9a1e84e3f334bff51a,0x3fe3eca0e1a1e100e11e51e005ee51e04e523321e50bee02be5d6e80bee5be1be51e456e15e522e59a9a6e48e11e00e1d0e10bee5be1de59a2e5221e10e0dfe557e17e57c5a5a056e151e10e511eefa1e517703fe1e1ce02eca4e0ce50e00e90fe7e5221e00e1551e00feefa1e0a177db1e1be02e54e0de5dbdb0e45fe0e02556ecad00e13e0ae20e59931e25b5b0e25546df993cef32e22e5b25ff2a2ad6fe3228a8a225e8a228a8a228a8a228a8a1e29e8ad00ee8a2e306ee22e321e35e21e5b5546cf1e321e35e22e5b25ef2a2a702ee3d6e305ee81334003e9a1e81e41e104ee00e100de8440e30e0221e0caca1e08c00e13e005ee813343e9a1e81e41e1de8441e344551e1558c1a111e07e8433035ff1a1a31bf0e1a1e100e180e07e9882e0933992c48af503ee08e829fe2e84e0200e30e020e05b00e57e044fe44fe009e6c9a9a1e85e7a1e84e6c31af6c6c25df4409e6c0e48803e82e9a6e6c1e51e00e40bee6c12e07a7a4eff0e0bcf35e7a09ee02be028e033e02e92e1990e1993cdf910e6c001e9b9a9a444e1019b0e12290e8a6e90e5500f1a1a90e13e6c0e16e37e90e1995e17e70e31e6a22993e10994e6c3e12e71e405ee11e81e435ef2e103ee41e03e82e9a1e40e11e51e04f8f1d14e9a0e0ae9a2e99a9a003e9a0e29fe977994a489f90aee01e8502f00e6a0e08a0e0501f00efa7e00e90e01e6c001e7,0x52fe10ee303ee47e39a3306ee24e08e233cf221e431e41e309ee28e39a3305ee20e303ee44e02e20e30e22e1d2e102e1009ee24e6a9e28e308ee06e24e36e2caca1e0d00e43e00fee6a9e25e006ee20e30e4009e301ee08e303ee8a519f2e0516f0e01e35e8a0dee02be3d6e3d0e3d6e3ce109e19e60e0336a6a043e62e126df2e131e1221e1221e19a9a1e1de61e00e1d0e1d0e3d3ce63e7a1e0334f4f4a4ad39e6441e01e39a9ad0e6a22d3de63e0336a6a04e633af6626cf4a01cdf40267f4a00d7a5e003ee60e0334f3f6a6ad35e67e07e6339f60e026bfce01e6a33ce60e010e0267f7e005ee61e04f9f334f2f1e0a5e68e08e6338f60e026af7e08e0a20ce6caca1e0d0e013e080aee22e800ee41e88e2336f221e45e806ee23e4266f0e40402ee9a1aee22e803ee45e8d2e1012e26e1008ee23e9a9e23e0be2335f21e00e47e005ee2caca1e0d00e43e009ee811ee23e9a1e244266f1a44d3a5e23e800ee2334f2333f0e1a1e40808ee23e9a9e21e82e20eca3e2263f11186f3e803ee63e9a1e85e65e82e62eca262f11185fbe89e12e800ee1ce80e11e326e18e8933917fe6e1261f2e101be89e1ae9a2e86e46e12e800ee18e81e43bfe2e1d2e102e1be89eca3e9a1e813391e1be02e01fe1e00e100de8200e30e00e01fe6ecad00e13e0de89eca3e9a1e813391e1de8291e3290e13fe5eca261f91e1d3a7e893301,0x851df51af88d508f8505fd504fd8829fe4fbf884e8f4d5f4d0f4c3fd4acf48cfd0e29fe4fbf88dddddddd1e8470f46ef400f3cff83aff398f389f36ef360fd34bf341f29ffd272f1e9f1d0f189fdddd3e803ee65e9a1e87e6de8de68e84e633ff664a444a271f907ad7a093e803ee60e819e9a2e86e49e10e801ee48e82e62e1d2e102e13e003ee6003e9a1e85e67e01e69e0de8be6caca1e0d0e013e05e803ee63e9a1e85e6de8de6271f91719d77e86e633ef0e1a01a00e60ce22e35e205ee08e2d7e39e23300338e0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 398 = stop_d_8.length := by decide +kernel
def stop_d_9 := dS 326 [0x701324600d013254771d01325470132549c701373d254779d0132547013254e6d7aa01325470132b9547b2d0132547090132547013254a0d70d813254738013246c801325470b013254701323a547059132547a90132547013482547ca0132547080132547013254a87580132547e80132547fc01325470132f854710d01325477801254661d01325470162546013625472801325472b0132547018832547b80132547]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 398) (nx := stop_x_8) (dH stop_P 279 2323 [0xe00fe174f160f140f12afd2e0ffe6262e2cacad0eca8ca3e0ffe1e2d8efe1ecad8dfe0eca00fe00fecaca0e00fe4e0ffecaca00fe00fecaca00fe00fe0eca11d1d1d0e0ffe22662d2ecad100fe1eca0e00fedddd0e0ffe226600af3e00fecaca1e00fe173f11129fd2e1cfedddd1e1cfed8cd8c1e1cfed8cd8cdddd1cfed1e1cfedddd8cdd8cdddd1e1cfeddddd8cddd8c15fffcfed1fe13fff5fe71fe79fe8ddddd8d5e1cfe8dfed8efed8efed8dfed8c8ccadcad8c8c50fe71fe79fe28fe13fff5fed2e3efed0041e3efe10023fe1e3efe423fe14400d4d1e3efe1e41e10e02e0a451fed4d23fe51fed151fedddf4fe478fe51fe80d4d0843e3efe15fe15fed0e3efe8dfe48efe48efe48dfe400fe00fed1ca4dcad100fe428fef4fe450fe78fe51fed2e28fed4d41e28fe114fe114fe1e28fe414fe1484ddddd4d8dd28fe28fe15fe15fed4e28fe8dfe48efe48efe48dfe414fe14feca1ca400fe11d4d28fed1e28fe1e41e1f4fe3efe4dddd1e28fe4dd4d14fe1d114fe13ff1cfef5feddd007feefeaafec8fed2e50fed00d1e50fed0005fe1e50fed05fed05fed00d0ad0e50fe0adddd05fedd05fe0e02e0ad51fed51fed05fe51fedd51fe71fe79fe78fe51feddd80d51fed0851fe4afe0a15fe51fe15fe0a4afe51fed8dfedd8efe51fed8efedd8dfe51fe00fe00fed05feca51fedcadd00fe51fe1cfedd3efed51fe,0x1c6f01fe01a6fdafe0affe0146f041fee8fe03e3ffe15fe15fed0e3ffe2d606d2000fe00fed01feca0dcadd20ddaefe0dd125f00e8e8fe3ffe015fed7e41fed2e41fe6d20602d80081e41fecad13fe13feca013fe13fe80081e41fed13fed13feddd5fe0cefe0dd80088d0e41fe8dddd13fedd13fe2e8d081faf889a9a81ecf01d6f01c5f13fe01a5f194f017cf0145f0d07ee8d3355d3e9a1e8d33d5dd52e8d2e81ebf3301c4f501a4f193f017bf0cdfe08e8d21e8d61e800fe00fe1e8dca1e8d0e8d0e83ffe88d5e2d00ee244d4d2d4e2d3e2dddd2e21e5f5e21a3f2217af4496fe80e2d05ee2d0e2d0e20e6d2e9efe05ee630033d0e9efe25e60e01e0a22d5e61a2f66179f0143f080e6d0e620e615fe3e600fe2e6d2e6d0e6d0e60e2d2e63fe66d0e6864e63fe66d0eee63dd33d0e63fe2d2e6d6d6e63dd331dfe1dfe0e23e61d2f1e6ddfe66178fd2fe142fc9fed09ee24400d2d9e21e06e2d1e2dcfe22177f44080e2dbe200fe2e2d2e2d0e2d0e20e6d2e7bfe6262e2dddd2d0e7bfe22662dddd0e7bfe22662176ffdfe141f12bfde00fe0ffe00fe00fed2e9dfe6002e29eca100d1d0e9dfe226621eca0e01e0a2266000fe00fe2eca175f11080ecad0eca0ffe0eca15feca1e20e60eca0ffe0ecad0ecad0eca0e00fed2e0ffedddd1e0ffecadcad1e0ffecaddcadddddd0ffed1e0ffedddddcacaddddd1e0ffedddd,0xfed9ad16fed16fe9add9a261f259f250f24af16fe241f237f16fe9a227f209f9a1f0f1e6f1dbfe3fe1c8f16fe1c1fb4fedbfe16fe185fd3fe148fcbfedae15fe0ffe3e15fed09ee244d4d2d2e2258f6e2233f226fe9fe1fef4e21d8f2e2dffe22184f44cafed81e2dd1e20ffe2e215febe22e6d0e2d0e2d2e9ffe02ee644d433d0e9ffe22d6e63225f207f331dfe1dfe24e61acf66d6fe4497fe80e6d0e620e615fe9e62e2d0e6d0e6d2e68fe66d0e680e615fe15fe62e68fe04ee6d4e600fe5e644d433d0e68fe0e23e6249f2e63224f206f331dfe1dfe2d2e6d61eff5e6defe66182f44f1fed07ee244d4d2d6e2d2e280e2dbe200fe2e2d0e22e6232f223f205f1fdf8e21aaf22181f44f0fe22d2d0e2d2e7cfe6262e26eca2e00fe1d1d2d0e7cfe2266200fe00fe2eca231f222f204fe6fe0e7cfe2266200fe2eca180f11effe80ecad0eca20eca9a0ecad21ecad63eca1e00fed0ecad0ecad2e5afe6262e2cacad0eca80eca15fe15feca2e5afe1eca1e6227e00fe3eca11d4d2d1e5afe0e40e21eca1e00fe230f221f203f1fbf0e5afe22662d2ecadca00fe2ecab0fe44abfe05ee8d3353e9a1e8d33d5dd58220f6e81eef3301c7f501a7f196f017ef0f6fe08e820e860e820e8ca0e8d0e8d0e841fe88dd3e3ffe880080e3ffe880081e3ffed01fed01fe8d00d88d1e3ffedddd01fedd01fe8d8e8fe082e0a1edf01d7f,0x7e2d2d4e21e87e2d2d3e2b6fe2218ef4413afce8beca3e9a0e8226621eca4e82266200fe2ecab1fe11139f8e8d21e8d64ecad0e8d0e8d0e8d0e80e215feca7e55fed2e55fe62eca255001e22e8be00fed2ecad11008826af0e55fe226621ecad2ecad1e0889a9a2266200fe2ecad8fe110d0aee24427ff4270f2269f5e2caca1e2234f22bfeafe200f6e22ecad7fe44138f822667e25e62266226622660e2d2e28226617ee2127ef133268f2e21e65e22eca322af20ef32e21e65e22eca99fe11ccfe05ee84334827df4e9a1e81e41e15e843341ccf51e0fe15189f44f3fe0e80ffe2e815fe2e820e860e820e8ca0e844fe88d0e8d0e8d2e29fed80d080e29fe880081e29fed17fed17fe8d8274f00e8267f1e29fe263f25af251f24cf17fe243f239f17fe8229f00e7fe81e29fe1f2f01ddf01cbf17fe01b1f19bf0188f014af044fe274f03e29fe15fe15fed0e29fe2d606d2017fe17feca0cad200e8d0d5fe0d0125f0274f29fe015fed7e44fed2e44fe6420602480081e44feca13bfe3bfeca02110081e44fe43bfe142e8d0826ff88266f0e44fe81e41e1d0aefe0cefe0d1e0889a9a8401dcf01caf3bfe01b0f10187f4406e8dbe8d3352e8d0e9a1e8262f3324bf5242f238f52e815fe2e80ffe0e820e860e820e8ca0e829fe0e8228f5e81f1f331d4f1c9f51c2fb5fe19af5186f164f149ff2fe88d8d0e89add9a9a16,0x829ff29af880cfe28bf8286f0cfe285f0cfe8282f275f8264f25bf254f24df0cfe244f23bf0cfe822df22cf213f201f8b9fe1e7f1e0fe4fe1cdf0cfe1c3f1bdf19ff0cfeb2fe166fd0fe13cf0ffe7e15fed6e15fe4e804ee655281f3e9a1e85e65e84e61bcf66d9fe165fcffe13bf5e8be6d0e8d0e8d0e8d0e8d1e28806ee244008826cf9e21e04e21def2e21bbf22190f4400e60ffe2e215fede2d0e2d0e2d0e2d3e215fe67e52fed2e52fe4e680bee6d2e6d68280f00271f8826bf0e52fe25e6d2e6d1e0889a9a2b8fe5e6e2fe669afe0adfe08e823e80dee26e9a]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 36 = stop_d_9.length := by decide +kernel
def stop_d_10 := dS 7 [0x132546]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 36) (nx := stop_x_9) (dH stop_P 279 55 [0xd2e4afedddd1e4afed00fed00fe1e4afed00fed00fedddd4afed1e4afedddd00fedd00fedddd1e4afeddddd00feddd00fedddd]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18351660655171630596
def wit : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [10, 1]⟩, ⟨.and, [5, 4]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [14, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 16]⟩, ⟨.and, [17, 15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 2) (p1 := 6) (p2 := 14) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130310__k13

theorem PEqualNP.Outside.V_meta_130310__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18351660655171630596 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18351660655171630596 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130310__k13.upper, PEqualNP.Outside.V_meta_130310__k13.lower⟩
