import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_129101__k13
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
def WT : Nat := 0xffffffffffffff00fffffffffffff0f0fffffffffff0fff0fffffffffff00000ffffffffff0f0000fffffffff5f50000fffffffff0f0f000fffffffff0f0c0c0fffffffff0f05050fffffffff000f0f0ffffffffc0c0f0f0ffffffffaaaa8888ffffffffa0a00000ffffffff8888aaaaffffffff5f5f0000ffffffff5050f0f0ffffffff30303030ffffffff22222222ffffffff0f0ff0f0ffffffff0f0f0c0cffffffff0a0a0a0affffffff0a0a0000ffffffff00ff00ccffffffff00f00000ffffffff00220022ffffffff000f0000ffffffff0000fff0ffffffff0000fcfcffffffff0000a0a0ffffffff00000a0affffffff000000f0fffffff0fffffff0fffffff000000000ffffff0f00000000ffffff00f0f0f000fffff5f500000000fffff0f0ff00f000fffff0f055555050fffff0f00f0f0000fffff000f0f0f0f0ffffd0d0ffffd0d0ffffccccffccccccffffccccff00cc00ffffccccf0f0c0c0ffffccccddddccccffffcccccfcfccccffffcccc55554444ffffcccc0f0f0c0cffffaaaaffffaaaaffffa0a0ffffa0a0ffffa0a000000000ffff5f5f00000000ffff5555f0f05050ffff3030ffff3030ffff303000000000ffff2222ffff2222ffff222200000000ffff0f0ffffff0f0ffff0f0ff0f00000ffff0a0affff0a0affff0a0a00000000ffff030300000000ffff00f0ffff00f0ffff00f000000000ffff00aaffff0000ffff0022ffff0022ffff000f00000000fff0ffff00000000fff00000fff00000ffddffdd00000000ffdd0000ffdd0000ffaacc88cc88cc88ffa00000ffa00000ff550000ffff0000ff33ff33ff00ff00ff33ff00ff33ff00ff33ff0000000000ff0fffff00000000ff0fff0fffff0000ff0f0f0fffff0000ff0f0000ff0f0000ff0cff0cff0cff0cff0aff0aff0aff00ff0aff0aff00ff0aff0aff00ff0aff00ff050000ff050000ff00fffff000f0f0ff00ffffcc00ccccff00ff0aff00ff0aff00ff00ff0fff00ff00ff00ff0aff0aff00f000fffff0f0fcfcfcfc00000000fcfc0000fcfc0000fafafafaf0f0fafafafaf0f0fafaf0f0fa00fa00fa00fa00f5f5ffff00000000f5f5f5f5ffff0000f5f50000f5f50000f5f0f5f0f5f0f5f0f3f3f0f033330000f3f3f0f000000000f3f33333f0f00000f300f300f300f300f0fff0f0f0f0f0f0f0fcf0fcf0fcf0fcf0f0fffff000ff00f0f0ffffc0c0ccccf0f0f3f300000000f0f0f0fff0f0f0f0f0f0f0f0fffffff0f0f0f0f0fffff000f0f0f0f0ffffc0c0f0f0f0f0ffff5050f0f0f000ffffff00f0f0f000f0f0f0f0f0f0c0c0ffffccccf0f0a0a0ffff0000f0f000f0ffff0000f0f000000f0f0000f0f0000000000000f000fffff0f0f0f0f000f0f0f0f0f0f0f000f000fffff0f0eaeaeaeaeaeaeaeadddddddd00000000dddd0000dddd0000d0d0d0d0ffffd0d0d0d00000ffff0000cfcfcfcf00000000cfcf0000cfcf0000cf00cf00cf00cf00ccccffffcc00ff00ccccffffc0c0f0f0ccccccccc0c00000cccccccc88880000cccccccc00cc0000cc88cc88cc88ffaac4c4c4c4c4c4c4c4bbbbaaaa33330000bbbb3333aaaa0000b0b0b0b0b0b0b0b0afafaaaa0f0f0000afaf0f0faaaa0000afaf0f0f00000000aaaaaaaaffff0000aaaaaaaaaaaaa0a0aaaaaaaaaaa0aaa0aaaaaaaaa0a0aaaaaaaaaaaa0a0a0000aaaaaaaa00a000a0aaaaaaaa00000a0aaaaaaa00aaaaaa00aaaaa0a0a0a0a0a0aaaa0a0a0a0a0a0aaaaa000000000000aa00aa00aa00aaaaaa00aa00aa00aa00a2a2a2a2a2a2a2a2a0aaa0aaa0aaa0a0a0a0ffff00000000a0a0aaaaa0a0a0a0a0a0a0a0ffffa0a0a0a0a0a0ffff0000a0a0a0a0aaaaa0a0a0a0a0a0a0a0aaaaa0a0a0a0a0a00000a0a0a0a00000a0a0a0a00000a0a000008888aaaa8888aaaa88888888aaaaaaaa77775555000000005f5fffff000000005f5f5f5fffff00005f5f0f0fffff00005f5f00005f5f00005f005f005f005f005555ffff5050f0f05555ffff4444cccc5555777700000000555555550000000055555050fffff0f055554444ffffcccc555500005555000055005500550055005050f0f05050f0f03f3f33330f0f00003f3f0f0f333300003f3f0f0f0000000033ff333300ff000033ff00ff33330000333333330022000033330000f3f3f0f033330000bbbbaaaa2f2f00002f2f00000fff0fff0f0f00000fff0f0f00ff00000fff00ff0f0f00000f0fffff0c0ccccc0f0fffff0000f0f00f0fafaf0000aaaa0f0f0fff000000000f0f0f0fafaf00000f0f0f0f0fff00000f0f0f0f00000a0a0f0f0f000f0f0f000f0f0c0cffffcccc0f0f0000fffff0f00f0f0000f0f000000f0f0000afafaaaa0f0f0000000000000aaa0aaa0aaa0aaa0a0affff000000000a0aaaaa0a0a0a0a0a0a0a0affff0a0a0a0a0a0affff00000a0a0a0aaaaa0a0a0a0a0a0a0a0aaaaa0a0a0a0a0a0a00000a0a0a0a00000a0a0a0a00000a0a000000ff00ff00ff00f000ff00ff00a000a000ff00000000000000f0ffff0000000000f000f0ffff00f000f000f0ffff000000f000f000f0000000f000f0000000f000f0000000f0000000aa000000aa00aa00220022ffff0022000fffff00000000000f0000000f00000000fff00000fff00000ff000000ff000000fcfc0000fcfc0000f0f0000000000000aaaa000000000000a0a00000a0a000000f0f0000f0f000000f0f0000000000000a0a00000a0a000000ff00000000000000f0000000f0000000aa00aa00aa00000000fffffff000000000ffffa0a000000000ffff303000000000ffff222200000000ffff0a0a00000000ffff00f000000000ffff002200000000fff0fff000000000ffaaff0000000000ff33ff0000000000ff22ff2200000000ff00ffaa00000000fcfcfcfc00000000f3f3f0f000000000f0f0000000000000aaaa000000000000a0a0a0a0000000000f0ff0f0000000000f0f0000000000000a0a0a0a0000000000ff00000000000000f000f0000000000000f0f0000000000000aaaaffffffffd0d0d0d0ffffffffa0a0a0a0ffffffff00f000f0ffffffff000000aaffffff5500000000ffffff0000000000ffff0000ffff00aaffff0000ff550000fff0fff0fffffff0fff0fff0ffff0000fff0fff0fff0ff00fff0fff0fff00000fff0fff0ff00fff0fff0fff00000fff0fff0ff00fff0fff0ffaaffaaff00ffaaffaaff00ffaaff00ffaaff0000000000ff55ffff00000000ff22ff2200000000ff0fff0fff0f0000ff00ffffff00ff00ff00fff0fff0fff0ff00ffaa00000000ff00ff3300000000ff00ff00fffffff0ff00cc00ffffccccff000000ff000000faaafaaafaaafaaaf3f3f0f0f3f3f0f0f0faf0faf0f0f0faf0f2f0f2f0f2f0f2f0f0f000f0f0f000f0f0c0c0c0c0c0c0f0f00f0f00000000f0d0f0d0f0d0f0d0f050f050f0f0f050f030f030f030f030f000f000f000f0f0f000f000f000f000cfffcccccfcfccccccfcccfcccfcccfccc0ccc0ccc0ccc0cc0c0f0f0c0c0f0f0aaaaaaaa88888888aaaa8888aaaa8888a8a8a8a8a8a8a8a8a0f0a0f0a0f0a0f08a8a8a8a8a8a8a8a5f5f5f5f5f5f000050505050f0f0505033003300330033000fff0f0f000000000f0ff0f0000000000f0fafaf000000000f0f3f3f000000000f0f0f0f0a0a00000f0f0f0f000f00000f0f0c0c0c0c0c0c0f0a0f0a0f0a0f0a0f000f000f000f0000ff00ff000f000000f000ff00f000f000f000f000ff00f000cc00cc00cc00cc00aa00aa00aa000000aa00aa000000aa0022002200220022000f000fffff00000000333333330000ffffffff00aa0000ffffff00ff00ff00fffff0f00000f0f0ffffcccc0000ccccffff0000ff000000ffff0000f0f0f0f0ff55ff55ff50ff50ff0fff0f00000000ff0aff0aff00ff00ff00ffff00000000f5f5f5f5f5f50000f5f5f5f500000000f3f3f3f3f0f0f0f0f2f2f2f2f2f2f2f2f0f0fffff0f00000f0f0fafaf0f0fafaf0f0f0f0fafafafaf0f05050f0f05050eeeeeeeeeeeeeeeed0d0d0d0d0d0d0d0cc00cc00cc00cc00c0c0ccccc0c0ccccc0c0c0c0f0f0f0f0aaaaaaaaaa00aa00aaaaa0a0aaaaa0a0aaaa0a0aaaaa0a0aaaaa0000aaaaaaaaaa00aaaaaa00aaaaaa00aa00aaaaaaaaa0a0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa0a0a0a0000000005f5f5f5f000000005555ffff0000000055555555ffff0000505550555050505033333333003300000f0fffff0f0f00000f0f0f0f0f000f000a0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa0a0a0a0a0000000000fa00fa00fa00fa00f000f0000000000000fffff0f0f0f00000ffff0000ff000000f0f0fffff0f0fffff000fffff0f0ffff555500000000ff22ff22ff22ff22ff0fff0fff0fff00ff00ff00ffff0000f0fff0fff0fff0f0f0fff0f0f0fff0f0f0f0f0faf0f0f0faf0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f050505050f0f0f050f0f0f050f0f0c0c0f0f0c0c0f000f0f0f000f0f0c0c0c0c0c0c0c0c08888888888888888333333333030000033333333222200002f2f2f2f000000000f0f0f0f0c0c0c0c0f0f0c0c0f0f0c0c00ff00ffffff000000ff00ff00cc00cc00ff00f000f000f000ff00cc00ff00cc00fc00fc00fc00fc00aa000000aa0000000f000f000f00000000aaaaaaaaaaaa000000aa000000aa00000000ffffff00ffffffff0000aaaaffff0000ffffaaaaffff000055550000ffccffccffccffccff30ff30ff30ff30fafafafaf0f0f0f0f500f500f500f500f0f0fffff0f0f0f0f0f00000f0f0f0f0aaaaaaaa0a0a0a0aaaa0aaa0aaa0aaa0aa0aaa0aaa0aaa0a50505050505050500fff00000f0f0000ffffffff00ff0000ffffffff0000f0f0ffffaaaaffff0000ffff0f0f00000000fff0fff0ff00ff00fff0fff000000000ffaaffaaff00ff00ff0fff0fff00ff00ff00fff0ff00fff0ff00ffaaff00ffaaff00ff00ffaaffaaf0faf0faf0f0f0f0f050f050f0f0f0f0ccccccccffffcccc50505050f0f0f0f000aa00aa00000000000f000f000000000000f0f0f0f0f0f00000000000aa00aaffaaffaaffa0ffa0ff00ff00f000f00055550000ffff000022222222222222220c0c0c0c0c0c0c0c0000cccccccc0000ffffffffaaaa0000fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f000000000ff0fff00ff0fff00f055f055f050f050ccccccccc0c0c0c055555555505050500f0fffff000000000055005500500050ffff0000fffff0f0fff0ff00fff0ff00ffaaffaaf0a0f0a0fafafafafafafafa0f0f0000ffff000000ff00f000ff00f0ffff00ffffff0000ff00ff00fff0fff0f0f0ffff00000000aaaaaaaaaaaa00003030303030303030000a000a000a000affffffff33330000ffff00000f0f0000ff000000ffff0000f0f0f0f0ffff0000aaaaaaaa0000aaaa44444444444444440f0f0f0fffff000000000000ffffccccfffffffff0f00000ffff0f0fffff0000ffa0ffa0ffa0ffa0f0f0f0f0f0f000000f0ff0f00f0ff0f0f0f00000ffff0000ccccffff00000000a0aaa0aaa0a0a0a00000cccccccccccccfcfcccccfcfccccffffff00ffffff0000a000a000a000a00000aaaa0000aaaa00000000fffff0f0ffffffff0f0f0000ffff0000f0f00000fcfcfcfcfcfcfcfcffff0000cccc0000f0f0f0f00000f0f0cccc0000ffff00000f0f0f0f0f0f00000000ffff0000f0f0ffff3333ffff000000ff00ff00ff0000aaaa0000aaaa000000ff000000ff000000aa00aa00a000a0ff00ff00ffffff00ffffcccc00000000aaaaaaaaa0a0a0a00f0f0f0ff0f0f0f0ffffffffff00ff000000ffff0000cccc0000f0f00000f0f0f0f0f0f0fffff0f0333333333030303000000000aaaaaaaaf0f00000f0f00000cccccccccccc0000fffff0f0fffff0f0ffffffffcccccccc333333330000000000000000f0f0f0f00f0f00000f0f00003333000033330000aaaaaaaa00000000f000f000f0f0f0f0ffffccccffffcccca0a0a0a0a0a0a0a000ff00ff00f000f0ff0aff0aff0aff0af0f0f0f0000000000a0a0a0a0a0a0a0a0000ffffffff0000ffffccccccccccccfff0fff0fff0fff000f000f000f000f033333333333300000f0f0f0f00000000fffffffff0f0f0f0f0fff0fff0f0f0f000ff00ff000000000000ffff00000000ffaaffaaffaaffaaffff000000000000ffffffffffff000000000000ffff000000aa00aa00aa00aaaaaaaaaaaaaaaaaaff00ff00ff00ff00ffff0000ffff0000ffffffff00000000ccccccccccccccccf0f0f0f0f0f0f0f0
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
def s0_P : List (List Nat) := [[0,1]]
def s0_d_1 := dS 12 [0xd811d220d1b2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s0_P 0 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := by decide +kernel
def s0_d_2 := dS 22 [0x11d503501b3d81031020d3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (dH s0_P 0 4 [0x10dd]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := by decide +kernel
def s0_d_3 := dS 4 [0x5103]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (dH s0_P 0 4 [0xdddd]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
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
def s1_P : List (List Nat) := []
def s1_d_1 := dS 10 [0xc5e025b4e2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s1_P 0 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := by decide +kernel
def s1_d_2 := dS 22 [0xbc503574d034c503527d03]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (dH s1_P 0 2 [0xdd]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := by decide +kernel
def s1_d_3 := dS 4 [0x5103]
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
def s2_d_2 := dS 4 [0x5103]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s2_P 0 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 7957419012188434030
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32,64]
def s3_QM : List Nat := [1,16,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_1 := dS 10 [0xa3e125e4e2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s3_P 0 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := by decide +kernel
def s3_d_2 := dS 22 [0x11d513574d13d851319513]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (dH s3_P 0 2 [0xdd]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := by decide +kernel
def s3_d_3 := dS 4 [0x5103]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (dH s3_P 0 4 [0xdddd]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 9404222468949967490
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,128]
def s4_QM : List Nat := [1,4,8,16,32,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 63 2 6 64 65 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1]]
def s4_d_1 := dS 12 [0x21d192d864d2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s4_P 0 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := by decide +kernel
def s4_d_2 := dS 22 [0xd85131951321d50364d503]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (dH s4_P 0 4 [0x1dd]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := by decide +kernel
def s4_d_3 := dS 4 [0x5103]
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
def s5_d_2 := dS 4 [0x5103]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s5_P 0 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 13744632839234567870
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16,32,128]
def s6_QM : List Nat := [1,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 3 6 2 4 1365 4095 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1]]
def s6_d_1 := dS 13 [0x4c20d2a2d27d2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s6_P 0 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := by decide +kernel
def s6_d_2 := dS 23 [0xa2d5135120d34c503527d03]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (dH s6_P 0 4 [0x1dd]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := by decide +kernel
def s6_d_3 := dS 4 [0x5103]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (dH s6_P 0 4 [0xdddd]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 36592305326653570
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
def s7_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,7],[0,2,3,4,5,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,128]
def s7_QM : List Nat := [1,4,8,16,32,64,256,512,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 16383 2 14 16384 16385 268435455 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_4 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s7_P 1 1 [0xbe]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 169450521589580378
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false),(14757395258967641292,4,[0,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,0,2)]),(0,[(1,0,1)]),(1,[(2,0,2)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(0,[(3,1,2)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,16,64,512]
def s8_QM : List Nat := [1,4,32,128,256,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 10 10 2047 5 11 2048 17600780175361 36028797018963967 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,3,2,4,5,6,7,8,9,14]]
def s8_d_2 := dS 16 [0x7d0ead3b9d507d3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s8_P 10 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 2 = s8_d_2.length := by decide +kernel
def s8_d_3 := dS 63 [0x50e104410ead44b9d51445157e44d8a2d144a5d510451097e482e5104510fb4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 2) (nx := s8_x_2) (dH s8_P 10 2 [0xdd]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 9 = s8_d_3.length := by decide +kernel
def s8_d_4 := dS 89 [0xe8d5104598510455104a85513ad04502e510456510455104285b3e51045a2d51045d85104551020d451951045]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 9) (nx := s8_x_3) (dH s8_P 10 42 [0x109801107601dd5dd014011223100a01d10dd10dd01]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 12 = s8_d_4.length := by decide +kernel
def s8_d_5 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 12) (nx := s8_x_4) (dH s8_P 10 20 [0xdddd14e01e1dddddddd112e]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 264027556895392682
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s9_B s2_B s2_L (by decide +kernel)
def s9_Z : List SliceD := [(1085102592571150095,3,[0,3,1],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,32,128,256,512]
def s9_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_3 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s9_P 1 1 [0x0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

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
def s10_d_3 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s10_P 0 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 776882790012029640
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,3,[1,3,2],false) := mkSlice (w := 1) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,3,[1,3,2],false),(14757395258967641292,3,[0,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,64,128,512,2048]
def s11_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1]]
def s11_d_3 := dS 13 [0xa8d5044d81044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s11_P 2 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 2 = s11_d_3.length := by decide +kernel
def s11_d_4 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 2) (nx := s11_x_3) (dH s11_P 2 4 [0xd1d0]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 786453085251308266
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,32,64,128,512,2048]
def s12_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s12_P 0 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 787579002338282222
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,32,64,128,512,2048]
def s13_QM : List Nat := [1,16,256,1024,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s13_P 0 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 1943895850660535034
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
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
def s14_d_4 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s14_P 1 1 [0x6e]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 4395017349002837246
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (12297829382473034410,4,[3,1,2],true) := mkSlice (w := 1) s15_B s4_B s4_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[3,1,2],true)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(0,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(1,[(2,0,1)]),(1,[(0,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(1,[(2,0,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,4,5,6,7,10,11,12,13],[0,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,16,32,64,128,1024,2048,4096,8192]
def s15_QM : List Nat := [1,256,512,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 10 10 31 11 5 32 1162219258676257 36028797018963967 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10]]
def s15_d_2 := dS 12 [0x60ad03615ad3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s15_P 10 0 []) s15_cfg (LevelN_nil true s15_T 1) rfl rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
theorem s15_n_2 : 2 = s15_d_2.length := by decide +kernel
def s15_d_3 := dS 64 [0x50ad04451ad044515ad4451f6e445155e0451023d451017e451088e4574d1b44]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 2) (nx := s15_x_2) (dH s15_P 10 2 [0xdd]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 9 = s15_d_3.length := by decide +kernel
def s15_d_4 := dS 92 [0xe8d5104598510455104a85513ad04579d51045a8d51045510433d5507d1045bc5104511d510455101b45574d1045]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 9) (nx := s15_x_3) (dH s15_P 10 42 [0x9018dd010176015014dd01013201dd01dd010a01d01]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 12 = s15_d_4.length := by decide +kernel
def s15_d_5 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 12) (nx := s15_x_4) (dH s15_P 10 24 [0xdddddddddddd00111e0111e01e1]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 9851774511022115000
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s16_B s5_B s5_L (by decide +kernel)
def s16_Z : List SliceD := [(71777214294589695,3,[0,2,1],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,16,32,128,2048,32768]
def s16_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s16_P 1 1 [0x0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 10374200039378030584
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s17_B s6_B s6_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,4,5,6,7,8,9,10,11,15],[0,1,2,12,13,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,16,32,64,128,256,512,1024,2048,32768]
def s17_QM : List Nat := [1,2,4,4096,8192,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s17_P 1 1 [0x3e]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 12144704658644576394
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s18_B s4_B s4_L (by decide +kernel)
def s18_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,7,11,13,15],[0,2,4,5,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,128,2048,8192,32768]
def s18_QM : List Nat := [1,4,16,32,64,256,512,1024,4096,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s18_P 1 1 [0x8e]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 12303458967907904190
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s19_B s6_B s6_L (by decide +kernel)
def s19_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,4,5,7,9,11,13,15],[0,6,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,16,32,128,512,2048,8192,32768]
def s19_QM : List Nat := [1,64,256,1024,4096,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s19_P 1 1 [0x8e]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 12609708415564820222
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192,32768]
def s20_QM : List Nat := [1,256,4096,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 15 12 4 16 18764998447377 281474976710655 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3 := dS 5 [0x51044]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s20_P 0 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 169728302894481150
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,19,27),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (71777214294589695,6,[1,0,2,4],false) := mkSlice (w := 0) s21_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s21_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (3689348814741910323,5,[0,3,2,4],false) := mkSlice (w := 0) s21_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (14757395258967641292,5,[4,3,0,2],true) := mkSlice (w := 2) s21_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (6148914691236517205,4,[2,1,3,4],false) := mkSlice (w := 0) s21_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SliceProp true s21_R s21_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s21_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_6 : SliceProp true s21_R s21_T (57421771435671756,4,[4,0,2],true) := mkSlice (w := 2) s21_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_7 : SliceProp true s21_R s21_T (3689292520605548544,4,[0,3,2],false) := mkSlice (w := 16) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_8 : SliceProp true s21_R s21_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_9 : SliceProp true s21_R s21_T (1080880403494997760,3,[0,1,4],false) := mkSlice (w := 8) s21_B s2_B s2_L (by decide +kernel)
def s21_Z : List SliceD := [(71777214294589695,6,[1,0,2,4],false),(18446462603027742720,6,[0,1,2,3],false),(3689348814741910323,5,[0,3,2,4],false),(14757395258967641292,5,[4,3,0,2],true),(6148914691236517205,4,[2,1,3,4],false),(14355442858917939,4,[0,2,4],false),(57421771435671756,4,[4,0,2],true),(3689292520605548544,4,[0,3,2],false),(14757170082422194176,4,[0,2,3],false),(1080880403494997760,3,[0,1,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_9
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(1,[(0,0,2)]),(1,[(1,0,2)]),(0,[(1,1,2)]),(1,[(2,0,2)]),(1,[(3,0,2)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,17,19,20,22,25],[0,8,16,18,21,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,524288,1048576,4194304,33554432]
def s21_QM : List Nat := [1,256,65536,262144,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 15 15 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[9,6,8,1,2,4,7,11,0,5,12,13,14,3,10,16],[17,20,21]]
def s21_d_4 := dS 16 [0x51048e3551019e35]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s21_P 15 0 []) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 2 = s21_d_4.length := by decide +kernel
def s21_d_5 := dS 66 [0xd811d50436d8501b436a5d51035a5d51020d3611d5020d4365020d1b436510fb35]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 2) (nx := s21_x_4) (dH s21_P 15 15 [0xe0d0e01010100d1e0]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 7 = s21_d_5.length := by decide +kernel
def s21_d_6 := dS 49 [0x11d50435501b435a2d510436d851043651020d43619510436]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 7) (nx := s21_x_5) (dH s21_P 15 125 [0x6e62e01e61e908a6a04e4113e407ee22e10e92e25e107a5a00e2a1e05002a334e04400e100701a1add1a1a0e00e51a3351000a0a54110e53e71d0d1e0a77551414dd772e05054a4a2e054a33080e0d2e04450e11e5]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_x_6 := toC16 s21_d_6
theorem s21_n_6 : 6 = s21_d_6.length := by decide +kernel
def s21_d_7 := dS 6 [0x510435]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 6) (nx := s21_x_6) (dH s21_P 15 25 [0x7e31e81e32e1d4d3a41e31e8dddd43a3a4]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 8 := lowSearch s21_B s21_l_7 (by decide +kernel)

def s22_T : Nat := 9840287088410343672
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,6,14),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (6148914691236517205,6,[2,1,4,3],false) := mkSlice (w := 0) s22_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (14757395258967641292,5,[0,4,2,3],false) := mkSlice (w := 2) s22_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (17361641481138401520,4,[4,3,1,0],true) := mkSlice (w := 4) s22_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s22_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (57421771435671756,4,[0,2,4],false) := mkSlice (w := 2) s22_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (280375465148160,3,[0,2,1],false) := mkSlice (w := 8) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (17294086455919964160,3,[4,1,0],true) := mkSlice (w := 12) s22_B s2_B s2_L (by decide +kernel)
def s22_Z : List SliceD := [(6148914691236517205,6,[2,1,4,3],false),(14757395258967641292,5,[0,4,2,3],false),(17361641481138401520,4,[4,3,1,0],true),(47851476196393130,4,[1,2,4],false),(57421771435671756,4,[0,2,4],false),(1229782938247303441,4,[2,3,4],false),(280375465148160,3,[0,2,1],false),(17294086455919964160,3,[4,1,0],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_7
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(2,0,2),(3,0,2)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,4,5,6,7,11,12,13,15,16,17,18,19,23,27,31],[0,1,2,8,9,10,14,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,16,32,64,128,2048,4096,8192,32768,65536,131072,262144,524288,8388608,134217728,2147483648]
def s22_QM : List Nat := [1,2,4,256,512,1024,16384,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 13 13 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[4,7,6,5,3,0,2,9,8,10,15,13,14,1,11,12],[16,19]]
def s22_d_4 := dS 55 [0xadb514500d64d103564d1040d350a694c14500d4c10354c1040d35]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s22_P 13 1 [0x1]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 6 = s22_d_4.length := by decide +kernel
def s22_d_5 := dS 60 [0xa69514500d5103551040d35694c104360a4c104364c1043a964c1c90436]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 6) (nx := s22_x_4) (dH s22_P 13 21 [0xa5a0e1d112ad221ad0ad30d00d]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 7 = s22_d_5.length := by decide +kernel
def s22_d_6 := dS 71 [0x8a510436510437b6695104360a51043651043a9651c90436985104365104a8364c10435]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 7) (nx := s22_x_5) (dH s22_P 13 135 [0x3e11e00e40e04e11e01e44e26e13e01e4007a20e16a4a24e13003344211d2110e20a71102202230031e717d1e103e120e106631e92a92e20e600e2d0e27223031e81a80e21e12e03e23e01e46e22e67e03e43e0dddd1e00aee3]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 9 = s22_d_6.length := by decide +kernel
def s22_d_7 := dS 6 [0x510435]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 9) (nx := s22_x_6) (dH s22_P 13 25 [0xd0d0dddd0dd003032e033a39e5d3e]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)

def s23_T : Nat := 9851868261568273916
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (17361641481138401520,5,[4,3,0,1],true) := mkSlice (w := 4) s23_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (281470681808895,4,[1,2,3,0],false) := mkSlice (w := 0) s23_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s23_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (56294136361779,3,[2,3,0],false) := mkSlice (w := 0) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (23925738098196565,3,[2,1,4],false) := mkSlice (w := 0) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (71776119077928960,3,[0,2,1],false) := mkSlice (w := 16) s23_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (1080880403494997760,3,[4,0,1],true) := mkSlice (w := 8) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_7 : SliceProp true s23_R s23_T (1229782938247303441,3,[2,3,4],false) := mkSlice (w := 0) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_8 : SliceProp true s23_R s23_T (17294086455919964160,3,[4,0,1],true) := mkSlice (w := 12) s23_B s2_B s2_L (by decide +kernel)
def s23_Z : List SliceD := [(17361641481138401520,5,[4,3,0,1],true),(281470681808895,4,[1,2,3,0],false),(18446462603027742720,4,[0,1,2,3],false),(56294136361779,3,[2,3,0],false),(23925738098196565,3,[2,1,4],false),(71776119077928960,3,[0,2,1],false),(1080880403494997760,3,[4,0,1],true),(1229782938247303441,3,[2,3,4],false),(17294086455919964160,3,[4,0,1],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_8
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,4,5,6,7,8,10,11,12,14,15,19,20,21,23,27,31],[0,1,9,13,16,17,18,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,8,16,32,64,128,256,1024,2048,4096,16384,32768,524288,1048576,2097152,8388608,134217728,2147483648]
def s23_QM : List Nat := [1,2,512,8192,65536,131072,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 9 9 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[7,4,8,0,5,3,1,2,6]]
def s23_d_4 := dS 8 [0x511ad435]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s23_P 9 1 [0x2]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 1 = s23_d_4.length := by decide +kernel
def s23_d_5 := dS 46 [0x985143579d5103551033d35bc5143512e5104551049ae5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 1) (nx := s23_x_4) (dH s23_P 9 36 [0xe420e11e2d001e14e22e024e01e2111e010e044111e01e5]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 6 = s23_d_5.length := by decide +kernel
def s23_d_6 := dS 6 [0x510435]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 6) (nx := s23_x_5) (dH s23_P 9 29 [0x1e42e3d1e31e5d10d81d2e3d61d72e10e32e0]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T : Nat := 9852460889745848570
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (3689348814741910323,4,[2,0,4,3],false) := mkSlice (w := 0) s24_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (17361641481138401520,4,[4,3,1,0],true) := mkSlice (w := 4) s24_B s10_B s10_L (by decide +kernel)
def s24_Z : List SliceD := [(3689348814741910323,4,[2,0,4,3],false),(17361641481138401520,4,[4,3,1,0],true)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,4,5,6,7,11,12,13,14,15,17,19,20,21,23,27,31],[0,2,8,9,10,16,18,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,16,32,64,128,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,8388608,134217728,2147483648]
def s24_QM : List Nat := [1,4,256,512,1024,65536,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 2 2 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,1]]
def s24_d_5 := dS 6 [0x510435]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s24_P 2 3 [0x110e]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 10088062660852580234
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (3689348814741910323,6,[0,3,4,2],false) := mkSlice (w := 0) s25_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (12297829382473034410,5,[2,4,3,1],true) := mkSlice (w := 1) s25_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s25_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (361700864190383365,4,[3,4,1],false) := mkSlice (w := 0) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s25_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (1229782938247303441,4,[3,4,2],false) := mkSlice (w := 0) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (2459565876494606882,4,[2,3,4],true) := mkSlice (w := 1) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (18374686483949813760,3,[2,1,0],true) := mkSlice (w := 24) s25_B s2_B s2_L (by decide +kernel)
def s25_Z : List SliceD := [(3689348814741910323,6,[0,3,4,2],false),(12297829382473034410,5,[2,4,3,1],true),(17361641481138401520,5,[0,1,3,4],false),(361700864190383365,4,[3,4,1],false),(868082074056920076,4,[0,3,4],false),(1229782938247303441,4,[3,4,2],false),(2459565876494606882,4,[2,3,4],true),(18374686483949813760,3,[2,1,0],true)]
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
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,2),(1,1,2)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,27,31],[0,2,4,5,6,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,134217728,2147483648]
def s25_QM : List Nat := [1,4,16,32,64,67108864,268435456,536870912,1073741824]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 13 13 511 23 9 512 (ofL [18049651735527937,144397213884223496,2256206466940992,262657]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[7,0,3,5,2,1,4,8,9,6,10,11,12,13]]
def s25_d_5 := dS 9 [0x510fad7b5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s25_P 13 4 [0x2a2a]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 1 = s25_d_5.length := by decide +kernel
def s25_d_6 := dS 34 [0x8a510436ded510436510437b6510fad436]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 1) (nx := s25_x_5) (dH s25_P 13 78 [0x1e01a1a1e02200e4001100e600e300e53e00a0a1e02200e4001100e600e300e55e03a0040023e8500200d3e040023e75002]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 4 = s25_d_6.length := by decide +kernel
def s25_d_7 := dS 6 [0x510435]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 4) (nx := s25_x_6) (dH s25_P 13 26 [0xdddd42424242ae1993535351e22e3]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def stop_T : Nat := 17318015638836342864
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,21,23),(2,0,4),(3,5,13),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (71777214294589695,8,[4,2,5,1,0],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3689348814741910323,8,[2,3,0,4,5],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (12297829382473034410,8,[3,2,4,1,5],false) := mkSlice (w := 1) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (14757395258967641292,7,[3,2,4,5,0],false) := mkSlice (w := 2) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (281470681808895,6,[2,3,5,0,1],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (14355442858917939,6,[2,5,4,0],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (47851476196393130,6,[4,2,5,1],false) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (14757170082422194176,5,[5,0,2,3],true) := mkSlice (w := 18) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (1095216660735,4,[5,2,1,0],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (281470681743360,4,[1,0,3,2],true) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (868082074056920076,4,[4,0,3,5],false) := mkSlice (w := 2) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (3689348813882916864,4,[4,0,3,2],true) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (4919131752989213764,4,[2,4,5,3],false) := mkSlice (w := 2) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (844437815230467,4,[4,5,0],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (2814792717434890,4,[4,1,5],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (13511005043687472,4,[0,4,5],true) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (45036683478958240,4,[4,5,1],false) := mkSlice (w := 5) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (72340172838076673,4,[4,5,3],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (360293467831665920,4,[4,1,5],false) := mkSlice (w := 8) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (720586935663331840,4,[4,1,5],false) := mkSlice (w := 9) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (1224997790627664128,4,[2,4,5],false) := mkSlice (w := 8) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (2314885530818453536,4,[3,4,5],false) := mkSlice (w := 5) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (2449995581255328256,4,[2,4,5],false) := mkSlice (w := 9) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (13369548,3,[4,2,0],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (2290649224,3,[3,4,2],false) := mkSlice (w := 3) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (225176545394688,3,[0,3,2],true) := mkSlice (w := 34) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (3377751260921868,3,[4,5,0],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (289360691352306692,3,[4,5,3],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (3689292519746568192,3,[0,3,2],true) := mkSlice (w := 48) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (9838113388281462784,3,[5,2,3],true) := mkSlice (w := 19) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (14757170078986272768,3,[0,3,2],true) := mkSlice (w := 50) stop_B s2_B s2_L (by decide +kernel)
def stop_Z : List SliceD := [(71777214294589695,8,[4,2,5,1,0],false),(3689348814741910323,8,[2,3,0,4,5],false),(12297829382473034410,8,[3,2,4,1,5],false),(14757395258967641292,7,[3,2,4,5,0],false),(281470681808895,6,[2,3,5,0,1],false),(14355442858917939,6,[2,5,4,0],false),(47851476196393130,6,[4,2,5,1],false),(14757170082422194176,5,[5,0,2,3],true),(1095216660735,4,[5,2,1,0],false),(281470681743360,4,[1,0,3,2],true),(868082074056920076,4,[4,0,3,5],false),(3689348813882916864,4,[4,0,3,2],true),(4919131752989213764,4,[2,4,5,3],false),(844437815230467,4,[4,5,0],false),(2814792717434890,4,[4,1,5],false),(13511005043687472,4,[0,4,5],true),(45036683478958240,4,[4,5,1],false),(72340172838076673,4,[4,5,3],false),(360293467831665920,4,[4,1,5],false),(720586935663331840,4,[4,1,5],false),(1224997790627664128,4,[2,4,5],false),(2314885530818453536,4,[3,4,5],false),(2449995581255328256,4,[2,4,5],false),(13369548,3,[4,2,0],false),(2290649224,3,[3,4,2],false),(225176545394688,3,[0,3,2],true),(3377751260921868,3,[4,5,0],false),(289360691352306692,3,[4,5,3],false),(3689292519746568192,3,[0,3,2],true),(9838113388281462784,3,[5,2,3],true),(14757170078986272768,3,[0,3,2],true)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(2,[(1,2,3)]),(2,[(2,2,3)]),(2,[(1,3,4)]),(2,[(3,3,4)]),(2,[(3,0,1)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(1,[(0,3,4)]),(2,[(0,2,4)]),(0,[(0,0,2)]),(1,[(1,3,4)]),(2,[(1,2,4)]),(0,[(1,0,2)]),(2,[(2,2,4)]),(1,[(2,3,4)]),(0,[(2,0,2)]),(2,[(3,2,4)]),(0,[(3,0,2)]),(1,[(3,3,4)]),(3,[(3,0,4)]),(7,[(2,1,3)]),(3,[(2,2,3)]),(3,[(1,0,4)]),(1,[(1,1,2),(0,3,4)]),(1,[(1,1,2),(1,3,4)]),(1,[(1,1,2),(2,3,4)]),(1,[(3,3,4),(1,1,2)]),(6,[(0,0,2)]),(1,[(3,1,2),(0,3,4)]),(6,[(1,0,2)]),(1,[(3,1,2),(1,3,4)]),(6,[(2,0,2)]),(1,[(2,3,4),(3,1,2)]),(6,[(3,0,2)]),(1,[(3,3,4),(3,1,2)]),(6,[(1,0,3)]),(6,[(2,0,3)]),(6,[(1,2,3)]),(6,[(2,2,3)]),(5,[(0,1,2)]),(5,[(3,1,2)]),(3,[(3,1,2)]),(3,[(1,1,3)]),(3,[(3,1,3)]),(7,[(2,0,2)]),(5,[(2,1,2)]),(5,[(1,1,2)]),(2,[(3,0,1),(0,2,4)]),(2,[(3,0,1),(1,2,4)]),(2,[(2,2,4),(3,0,1)]),(2,[(3,2,4),(3,0,1)]),(0,[(1,1,2),(1,0,2)]),(0,[(2,0,2),(1,1,2)]),(0,[(2,1,2),(1,0,2)]),(0,[(2,1,2),(2,0,2)]),(2,[(0,2,4),(1,3,5)]),(0,[(0,0,2),(1,3,5)]),(1,[(0,3,4),(1,3,4)]),(0,[(1,0,2),(3,3,5)]),(2,[(1,2,4),(3,3,5)]),(2,[(2,2,4),(3,2,4)]),(6,[(1,0,2),(0,3,4)]),(6,[(1,0,2),(3,3,4)]),(5,[(1,2,3)]),(6,[(0,0,2),(1,3,4)]),(6,[(0,0,2),(2,3,4)]),(6,[(2,0,2),(3,0,2)]),(18,[(3,1,2)]),(1,[(1,1,2),(0,3,4),(1,3,4)]),(1,[(3,1,2),(0,3,4),(1,3,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,6,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,29,30,31,32,33,34,36,37,38,40,41,44,45,46,47,48,50,52,54,60,61,62,63],[0,1,2,3,5,7,8,9,10,11,23,35,39,42,43,49,51,53,55,56,57,58,59])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16,64,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,68719476736,137438953472,274877906944,1099511627776,2199023255552,17592186044416,35184372088832,70368744177664,140737488355328,281474976710656,1125899906842624,4503599627370496,18014398509481984,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_QM : List Nat := [1,2,4,8,32,128,256,512,1024,2048,8388608,34359738368,549755813888,4398046511104,8796093022208,562949953421312,2251799813685248,9007199254740992,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 101 101 8388607 41 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,1125900041060368,576460821022908416,35184376283136,18014400656965888,1099511758848,562950020530184,288230410511454208,17592188141568,9007200328482944,549755879424,281475010265092,144115205255727104,1048576]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,8796093022207]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[18,21,15,25,17,22,7,23,16,13,24,4,20,14,27,30],[5,29,6,3,8,26,43,44,51,28,42,46,39,2,50,47],[48,40,45,38,0,53,60,41,36,1,62,77,73,52,71,89],[19,58,34,70,64,35,37,98,33,90,86,87,31,32,74,83],[76,82,72,79,88,80,81,49,78,85,84,91,93,75,95,109],[63,120,143,171,105,111,141,148,149,176,108,110,122,155,156,174],[181,345,430,1023,1024,1032,1033,61,65,104,113,118,119,124,125,131],[159,160,161,180,183,193,194,200,201,208,251,422,433,518,519,54],[56,59,114,117,123,126,128,130,140,145,147,150,151,152,153,154],[158,166,167,170,172,173,175,184,205,207,250,330,331,335,336,355],[356,357,374,432,512,10,11,55,101,102,103,106,107,112,121,129],[135,139,146,157,168,169,177,178,185,186,187,188,195,196,197,202],[204,206,209,210,231,234,241,254,265,266,268,317,338,344,346,348],[375,376,391,394,402,404,406,410,421,423,425,431,435,449,489,492],[505,515,531,582,584,596,9,100,137,142,162,165,179,189,190,191],[198,199,203,218,232,233,235,236,242,259,260,263,264,267,269,270],[271,272,273,274,299,306,307,312,316,322,323,324,327,333,334,337],[347,350,351,362,363,379,380,381,386,389,390,395,396,397,398,399],[405,408,411,412,413,415,418,420,424,438,447,450,451,452,474,493],[497,498,499,502,513,529,530,545,546,547]]
def stop_d_4 := dS 99 [0x7c86158576885835c86158357381a0d58588a0d58325a0d583b8257387a15857a88583257a583b82571a615850430db8085]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (dH stop_P 101 1 [0x7]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 11 = stop_d_4.length := by decide +kernel
def stop_d_5 := dS 1068 [0x367158e7d326158e7d32086738ab1584688ab584326ab5843b82601dc8785046c8785b904673809515860988558326095583b82673860d0910660d0988032660d0903b8267387a091067a098803267a0903b826880451d3260451d3b82671a515846c86106a2668806a326688005d32601dc860426c86aa1026c86b9042601dc8604367c8648106738604d106764888036688015d326c86481036738615857386158367615830866885832568858320866b9583208661581830866583b825381a0d5832671a0d583261a0d58320861a0d5818326387a15832677a1583267a158320867a1581832673861058668805832660583b826c86104686604b86808673860910660988032660903b8267ca648106648880368664803b86867648e9036a3d6880326c8610a826c8610a83660a8b82086760a8b8266101cd32668d6103267689158366ea15832661583ba2671a6481061a615832661580b326761583996610a85a08688025d2832601dc8042826c8b904282601dc8042836e3d0283b826c8104286860428b868086880430d32610430d180860430d3b82673809102860988028326090283b826880b0d2832698f8d882832698f4e028326c898102826c89810283698028b8208698029e2832698f8d283b826798028b8269810285a086c8510f826c8510f83650f8b82086750f8b826510f85a086880f8283260f8283b826,0x58d50f9426c851394367c8515846788558436c851584]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 11) (nx := stop_x_4) (dH stop_P 101 92 [0x31bfe721fe15fe0a0a11afe2ffe70fe1afe2ffe70fe1afe2ffe70fe6ffe12fe1bfe721fe15fe20fe1afe0e7d15fe721fe021fe772fe2ffed17d0e771fe70fe20fe01d1010d1011d1afed01d11d061f12fe14fe7adfe1e712fe14fe2e76ffe6ffe17d717063f6efe76efed4a4a]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 109 = stop_d_5.length := by decide +kernel
def stop_d_6_0 := dS 1597 [0x8798b902832087981028182087981028183087389810281837798102818279b9802818327980283b82698028183b82798ea10283279810283ba2771a10428271a9810283279810280b32779859102827985910282087981bb028327981028329c771042818d27104285a0862c98102832798102835a27798102829279810282920877c3d1028327751068e3278850a7d43275b90a7d432751078e32087c8d8510427c8d8510437d8504b820877d8504b827d851045a08710e510432751077e43277510c7d327510c7d32087738510f827738510f837751faf8327751f9f832738510f820877510f830878850f83268850f8320875b90f832087510f8182087510f818308738510f818377510f818279b50f81832750f83b82650f8183b8275ea10f8327510f83ba271a510f8327510f80b327759510f82759510f8208751bb0f8327510f8329c72c510f8327510f835a277510f82927510f8292087386b10f832776b10f83276b10f8320876b10f81832788504f8327504f83b82738610f83277610f8327610f832087610f818327195c1f943278899d504327c819510427c81951043719504b82087719504b8271951045a08753e5104327b2e510432738610fb3277610fb327610fb32087610fb18327381910f832771910f83271910f8320871910f818327761035d3276107bd3265195e0432734d5185e0437734d510437,0xda880428327c81042826c8104282087b90428182087c81042836c810428327e3d1028183270428b8208670428b82604283b8d0d2771012d283271012d2832087104288c208771042850d2710428f7d3277ca104282773810428687104282b20878804283268710428186808785d1042832704283b826873810430d327710430d32710430d3208710430d1832738091028327709102832709102832087091028183277e90428327106c4283273c104283273a1428326698804283273810b0d2832710b0d283208710428328d2765d10428327700d102832700d1028183271067d428327f5d10428327db142832654d0428321c773898102827738981028377981fa283277981f9283273898102820877981028308798880283269888028320]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 109) (nx := stop_x_5) (dH stop_P 101 281 [0x7d0a7734fe48fe70e0ad74cfe7d7a7aaaaa7a30feaa0e7ad7114bfeaaaa6e7a7733fe73fe70e0a715fe77a7ad1e71ba770a17fe734fe0a4afe32fe7799d22fe7063f33fe77179cd0a74fe31fe770122fed1d1d17fed01d11d1e0749fe71caad17a17a711e0148fe30fe10e0d4ad4a6ffe0e4a14ad73fed015fe04a15fed4add4a6efe0e4a1d4a4a1e14a77a7a1e0a720fe77a7a1e0a0e7063f20fe14a11d4a1772feaa71fe71afe72ffe770fefa37172fe71fe10e04a6ffe4a4a14ad1afed02ffe04a2ffed4a6efe4a4a1d4a4a1e14a70fe14a11d2001024a114a74ad74ad2001024a114a17336733fa90010baba114a014a114a771177e0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 1516 [0x10a827738610a8377610dbd32776102cd327761faa8327761f9a832738610a820877610a83087a3d61032087610fbd320876880a83266880a8320876b90a832087610a8182087610a818308738610a818377610a818279b60a81832760a83b82660a8183b827781d61032781d61032087761032d32761032d320877648891037689158326648ea103276ea10a8327648103ba27610a83ba2771a61042776f3d103271a64810327648100b32776481039976158329961a610a8327610a80b327659158326765910a82765910a8208761bb0a8327610a8329c77610418d2776106a292761045a0866100bd32661583292676d3d103276102bd3262c610a8327610a835a277610a82927610a8292087761023d32761043cd2087761044cd27761c1d432761c1d432087761d1d432761d1d432087761a4d432761a4d418327761e4d432761e4d418327691e043248d71fd6104327cdd61043277617ad4327761bad43277610bbd3277516ad4327751cad43276aa8850327c86510427c865104376504b8208776504b8277651583276515832087651045a087610443d20877610453d277610e1d327610e1d32087761022d32761022d320877610f1d327610f1d183276103bd326644d0432f0d76109bd326751c1d432751c1d432087751d1d432751d1d43208738c8d10283277c810428277b8d10283271025d28320877880428327,0x38610ec3277610ec327610ec32087610ec183276104f7d3277ca610427738610468761042b208768804326876104186808785d61043276043b82687386091032776091032760910320876091018327ca64810327648102b327386481036877648103687648103680876481018368776e904327648e90326387a10432777a1043277a104320877a104183276106c432763c10432763a14326761042d32761042d3208766988043276d8d10323b764810323b76488b0326761002d32761002d183274b6101bd3276104328d2765d61043274b6481032761067d43276f5d1043276db14326654d04321c73861040d32761040d320877386]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 109) (nx := stop_x_5) (dH stop_P 131 431 [0x90020baba224a71efe53fe7061f55fe52fe71dfe74412fe4ad7adfe54fe77179cd51fe750fe714fe4a53fe7d05fe0102d22007fe1d71efe1001acd78fe0c0202d2cb72d7c78fe2dcd7222e75e82001024a114a20027700e820077271c3e20e73e21e82024a0e2022710200e8dc9dc10baba27090f18fe0910e04ffe190ba9773e12fedba1194adaffed01cfe04a1cfed70eba3e14fe1d705fe77fe714efe07fedd717708afd7112e72e1aefe7088f70e10e75514e5d0e7d4a76fe7271c1c76fe086f27085fd7084f211d77dd73e10e71e173e5114a77117114e72e10e712e51e10baba7eaea7ea1e735feeaea2e7adfe0a0a7adfe1e21e53e75e12e71e12e510e59c9c03eba07735fe11baba11d771170708007742007718044a2014a575520207755720dada0e0a7a0e0a01100a110100a7adfe3fa7cbcb0c0c0a4cbcb0cbcb747c7c44a3e02a717a7a3e0747174dfe1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 1511 [0x327c898510427c89851043798504b82087798504b82773898485107984888503279848503b8276fd51043275104b8e327a3d88504327c85104a827c85104a837504a8b820877504a8b82751041cd32768d510432778951584375ea13943275ea1584327513943ba27515843ba2771a48510471a51394327513940b3271a51584327515840b327751584399751086e432771a7851047739d5104379851045a0875104a85a08751076e4327e0e51043278826d50432726d5b904327c849510437a2e51043275136e04327749d51043729d44d50432738610cbd3277c8610427386106a3277386106a277610ebd327610f96a32761b1d06a3277616ad4327761cad43276106a3208776aa1032761005d320876aada103276100cd320877688043276aa8803266da8804327c8610426c8610420876aa101820876b904182087c8610436c861043276aa10183276104bd18327604b820867604b8266043b8d0d2773864810673864810377604d10327764810308764888032664888032087648b903208761015d320876481018308764803b8266107c3fc27764813932764813932087386158326761583266158320866158183261a0d583257a15832538610583277610583276105832087610581832776481583276481583208761587c32661583fc267648781037648781030876481cb03276481030c2761048c20877610450d27,0x513942b3273851394368775139436875139436808751394183687748e950437e95394326884a043264a043b8263810451d327710451d32710451d3208710451d183273c885043273c5b904327c851e80437093a513263a5141d3263ae9543263a590d43263a80d143263a4a143263a5116e04378ed3a5104373a510430ae780e3a510437383a51043773a5104373a510430873a5104183710d51040c273c51043275106c432751cb04e0d273a51432651394323b788504b0d32758b3943264b51394327db518ad432759ddb514327db518ad04271dddb510427db510427ce759ddb5104279851f96a32798aa8850327885046bd]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 109) (nx := stop_x_5) (dH stop_P 155 445 [0x2024a224a78fe3e24a81fe334a80fe01d11d361e05e21e014a4a114a0049fe1e2161348fe7330fe3673fe7315fe0e34ffe090f18feaffe1cfe4efe77fe708af7aefe1e7088f76fe7ffe77ffe086f17085fd7084f120fe3fa3fa35fe37dfe777efe7d900e190201b1b5dfe5ea1eca103afe1cb0e10baba41ffe7deaea774ffedfcfc4ffe1e755fe7090f0a0a7d26fe7739fe7deadeaaaeaaa18fe7a7aead25feaa715ea44aaaaa2eea3e754fe7affe0a0a2e71cfe0a0a70eaa0e75bfe79fe711fe11fe0e77cfe7d5afe25fed0e71ffe19fe01ffe771dfe1e759fe24fe71e12fed25cfe7bfe74c7afe77d4cd758fe0e750fe5e757fe23fe71e14fe0705fe10fe750ffe07fe5bfe75afe77b1fe38fe7707fe70111e755880d7d19fe708af084f770a4f37fe07fe19fe7701199775588019fe05fe0e7d758fe1010dd7171d17780800a3f36fe0e7d7705fe77011e7177d1e7080b0fe56fedddd002e102ee08e17e0ddddde102ee079feac0110d0c010110101010d1cb10199d7c707fe7205fe7705fe05fe07fe07fe5e03e55e005fe05fe07fe0e75e03e55e0727710ca0aa0104a70]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 := dS 1243 [0xb90426c8cc51042701dc850436c85104269bc850426c8504b826e3d5043b8277c8485104773804d5104774888504378850415d327c8485104375139f5e432773851394375139d5e4327751394308751e51394327885394326885394320875b939432087513941830875139432be2753943b826792d513942792d51394208752ad39432692d52ad39432775139455d275139455d208792d514355d2773851584673851584377515843087885584326885584320875b9584320875158418308755843b826716d158432716d158432087158e7d32538ab15843277ab1584327ab158432087ab15841832773851058478850584327505843b82738ab1043277ab104327ab10432087ab1041832751096e4327d0e510432719d06d50432769d510430878850f4d43277c878510477383c51047778885043788506c43275b906c4327c87851046c8785104087785b904180875106c418087c87851043778504b80865104a8e3275126e043275139cb43275139430c27885048c267851048c087778510450d7c85104686504b86808673809510609885032609503b82638095158327709515832709515832087095158183273860d0910327760d091032760d09103208760d091018327387a091032777a09103277a0910320877a09101832773809510470988504327095043b8277ca485104748885043687485043b8687ca51394327,0x7c842e51047c851046a27c851fa0427c8510f9427c85c51042789d51f9432793e10432087da51fa4327da514ad432751ebf94327885046a3278850f94327885005d43278850425d32758dc85042601dc850426c8aa510427c8da510427c851eb0427c88850426da885041827c85]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 109) (nx := stop_x_5) (dH stop_P 189 333 [0x77efe7373d34a15dfe33afe0a4a4dfe73770e5a8e3b7fe30b6f75fe3326fe3767373772e36b6fe339fe4cfe2e36b2fe07ff337377337377330e73771e34bfe37dfe5ffe77cfe1ffe87fe5cfe25fe3ffe5efe07723ffe220223eba27d00e71eba774a0e71e924a4a084fe75bfe71e0a85fe0e7d5afe5efe787fe19fe087fe783fe759fe71e0a3efed7bfe177afed758fe7782fe757fe71e0a3dfe0a86fe0a1b8fe0add0a5e00dee185fe38fed37fe01d136fe1d56fe3779fe0a3724fe0a4a3723fe0a4a014a114a1e7377d7b6fe7d13fe13fe713fe13fe7713fe0e7331eba334a7331e71e355fe34fe4e30afe0afe3e37733773354fe33fe784fe3cfeb5fe5e3783fe3bfeb4fe33782fe0c0fb3fe84fe38fed37fe01d136fe1d56fe3cfed01d11db5fe38fed37fe0102d22036fe1d56fe753fe17fe0a0a752fe32fe0a0a4a751fe31fe0a0a4a1efe71dfe4a750fe5a4a0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 570 = stop_d_6.length := by decide +kernel
def stop_d_7_0 := dS 1717 [0x10f818320873819510420873819510430871951fa4320871951f9432087195c1043208713e51043208763e51043208381951042080871951043080888195043278819504320808195b90432080819cc10432080899d510432080823e51043208081951041820808195104183080838195104183087195104182089b19504183208195043b82719504183b8208195ea10432081951043ba2081a19510432081951040b320875919510420859195104208081951bb043208195104329c082c195104320819510435a208719510429208195104292080838194910432087194910432081949104320808194910418320838619104320876191043208619104320808619104183208746d5104320846d5104320808afd5103264a10432649104329cd7756d5104320856d510432080883e5104327510432bce7510436ae27510432dbe71ed5104327510437ae27c2e5104327510432dce7386b5104320876b510432086b51043208086b5104183208385104fb320875104fb32085104fb3208085104fb183208610fb32638d81910432087d8191043208d819104320808d8191041832081910f83267621d1043208fdd5104327510431ae277510435d32088dd510432751047bd32761035d32675117d0432085117d0418320834d51043634d510432751043acd6510432acd761e51042651041be26751077d4320851077d4183208,0x7d85104182089bd8504183208d85043b827d8504183b8208d85ea1043208d851043ba2081ad851043208d851040b32087d8595104208d859510420808d851bb043208d85104329c082cd851043208d8510435a2087d8510429208d851042920808386d8104320876d810432086d81043208086d8104183208751097d4320851097d4320808510f7e3267b5d51043208b5d5104320808510c7d32640e51043275104324de7510436be27510432cbe751018e326edd510432751043d9e2751087e43275104324ce751058e32638d851003d32087d851003d3208d851003d320808d851003d18320838ac510432087ac51043208ac5104320808ac510418320838510f83277510f8327510f832087510f81832789510f8327510f83299759510f8327510f8329276b10f8326385104f8320875104f832085104f83208085104f8183208610f832638d8510f832087d8510f83208d8510f8320808d85]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 570) (nx := stop_x_6) (dH stop_P 101 1206 [0x213ee0715fe03a3a01b20fe0113a3a04a13a03a0ca72fe14a3a03a0771fe11fe7317fe3632fe3103a33022fe10e30d13310e0fc4a2eba0a0a3373661eba6e4afc4a74fe664a14a1416644a410e6d104a41d31fe73d36049fe015a5a44a49fed00fe4a4eba0a0a332e4a3661eba2e4a1d35a5a316604a16633fa01104a16606e1330fcfc0133003a3a110074f100fe00fe0133779b68b1e1d166fa1e3010b4a1da314a0e5a730fe701101b73fe0c0c0010110080baba11eaea0ca1bfe80ca14a1017721fe7748fe771073f1e304ee118ee01e3de019ee2a0e09e84e6cd71d331e82e32e79e15e31e89e13e85e69e0be2a5e69e0be2a661e1883e61e89e14e62e77e13e8331e03e2a2e32e79e45e39e063de2a0cfe08800bfe20010558800baba11009fe866014a0efe35a5a0730fe3006da73fe90099101066baba110ca1bfe05a5a99ba721fedddd06e925ee415fe620fe60113a4a13a072fe614a71fe6dddd0bee20cee071afe0c0c557711066113e53e61e59e14e62e75e10e37e50e7dada1afe700775560e01e30e72e32e72e12e30e2a2e10036604eeba2e12ffe1e07dea71e0d02ee04b4e11e4b13ee06efe3363c3c0113d116733635a5a11665e011ee5d13fe13fe2e79e17d13fe75e09e53662e79e11e305ee02c4e12c2c8e106ee07e301ee032e12c2c5e31106ee008fe0eee505ee1a1e6de019ee501100115a5a446,0x5a7750fe4a57fed4a00fe1e4a7332e4a366301fe01fe4a4a78fe07ff3e4a1d35a5a774ffeaa090f36604a36601c18fefa606feaffe03a3a04a366aaaa1cfe74efe0e1777fe1708af73304a73377aefe7088f03a3a0b1fe14a7337776fe9b67086f8b611d7085ffa64bfe703a3a034fe0c0c00113a3a0024a13aeaea033feca14a703a04afe770a3f0a4f711e3de019ee51bb0fed71dca38fe7dd70bee20fee030e73e34e3a6e0a5e34e3a661e31333e3a5e67e0be2a5e67e0be2a1e6de019ee5663a3a3e64e3a2e31e3a5e64e3a2e73e3a5e37e09e2a5e37e09e2a1e3de019ee50cfe03a3a00bfe0113a3a04a13a03a009fe14a703a00efe0cfe03a3a00bfe0113a3a04a13a66009fe14a35a5a00efe37fe36fe24fe1efe084f0cfe0cfe15fe0efe1efe09fe24fe2002011444a4a11e0cfedd23fe1dfe4efe086f35fe0bfe0bfe20fe09fe23fe0efe1dfe200200d0e1d444a4a11e0bfe23fe0bfe24fe0cfedd52fe51fe02022010dd4a14a1d177fe085f1e09fe4dfe09fe09fe72fe1efe1dfedd0cfed0bfed02022014a4a1d1dd4a11e0efe75fe0efe0efe71fe0e11e4a3e24e1d4ad4a0e28e4a11d4a4ad1e26e4a1e12e4a1e2dd0e4a114a4a2e2d4ad4a2e29e4ad4adddae21e4a1e15e4a2e1dddd00eee209ee074bfe0cfe20022002da34fe0bfe200220099106620202d1ca33fe09fe05a5a202022d74afe0efedddd00eee,0x57fe71dfe035a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 1678 [0x3b8260428183b82777810428320878104283208081cb04283271042830c271012d2832679381042832087971042832087910428320808791042818320879781428327104288c32710428350d27ca10428327104282b32738104283268087104283268081042832680808104281832680810430d326091028326e9042832671e8042832081e804283208081e84283268710d10428327104283e0d273869104283208691042832080810dc42832710428323b710b0d283268b042832670a1042832080a104281832080a69142832710428352d27104283272d74b10428327104283c0d277104283a920810428183a920800d1028326381c9042832081c904283208081c94283a92770d1042832710428321c7389810283277981028327981028320879810281832778910428320898891028327ea10428327104283ba271a10428327104280b32771042832990898102832997759104282759104282087985910283271bb042832710428329c72c104283271042835a27710428292771042832920810428292087981028329277bc1042832087101b4283208c3d1028326738d85104208738d851043087d851fa432087d851f9432087dfd51043208720e5104320838d85104208087d8510430808d888504327d888504320808d85b904320808510a7d4320808efd5104320808d851041820808d85104183080838d8510418308,0x6510435a20876510429208651042920808d93861043208d9761043208d96104320808d96104183208610443d3276104353d27610e1d32676491043208649104320808631d1043276104362d2761022d32675b610432085b61041832086104345d2761043263d7610f1d3263869a104320869a104320808636d104327610432f0d7610abd326791d5104320891d510432080851c1d432651d1d4326510436cd275104327cd751a4d432651e4d432651048bd32751043248d7381e2d042832083810f2d42832087381042827738104283773810428320871fa04283208710f9428320871b1d04283208381042820877104283087710428320808da104283208081eb042832080888042832688042832087b90428320871042818208710428183087104281832080838104281837710428182771d1042818320810428183d0d2089b0428183270428]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 570) (nx := stop_x_6) (dH stop_P 168 1647 [0xdfe1ffe1e0bfeaaaaca3dfe7b3bfe1e0bfe00d0e1d444a4a442203dfe1b3efe6bdd83fe82fe5e09fe101009fe09fedd4a14a1d13afe5cfe09fe09fe202009fe09fecaca3cfe3bfedd6bd1bd1e0efe10100efe0efe4a1d1dd4a10efe0efe20200efe0efe3e71c1c2e11e4a4e1b3fe4a81fe4a0e14e4a0e26e4770e7aaadaa0e7a0e4c1c1c2e7a1eaa991101e7a4c4c7a0e75e7a1e1c7a4b17a7a0d1c1cbbbb8e7a1c1c7a7a1c80fe7a7a4b7ffe06fe1e7a0e9c4e7a0e06fe99112e7aaa7a7a0e9c2e7a2eaa7aaaaa7a7a07efeaa7a9c3e7abbbb2e7adaa74c4c0e1c711d4a4ad8e11e4a1e14a6e50e40a75dfe79e0a7a7a0e11eaa1e4c7a1e0a7113afe770e1c0e70e7a4e0add0e14a4a114a4a0e10b6f4a26fe4a2e14e4a0e24e47aa2e0a7d0e70e06fe7a7a2e0a1e799116e0a0e71c1caaaa3e0a1e70a0a77010d7bb4e71e1c0e0a7a7a0a77dfe74e0a0e4c1e0a2e71105e7b2fe77a77da0e9c1e0a1e70a0a770107cfe4e73ebb9c0a0a0e79c2e0a71ffe73e0a0e74c7a7a7d11774c4c7aaaaa9caaaa7a77111e7ad4e0a7115cfe70e7a4e0a0e71c4ad4adddce11e4a1e17e22e4717711025fe1b41147d7a70bee111ee073737fe7bfe36aa36fe7afe56fe13379fe30331bd3a0724fe0aa23fe04afc1e4a733736635c5c4a4a55fe4cfe7e4a15afe664a5c54fe4a19fe6611c53fe0dd4a13acadd58fe752fedaa51fe71efe0,0x7aaaaa0e7a7aad79c1c7a7a1e0a73cfe772e7a0772e0a73bfe0e7befe2e0aaa0aaaa0e74ba10d1e718cfe0e7aa7aaaa1e0a1e70a0a774140c0f7bb1e0a2e7befeaad7a71e7abe00fe9e01fe00fe01fe01fe7ba0e5f2ebaaa7a7aaa0e00febabab5fe1e01fe0e70e7a0e9cdaa3e0a1e70a0a77bad7b4fe77aa0f0fb9fe7710dbfca0eff775e80da7a07e89e10da7a0e7de8de17dd701ee01dee170e6f0ffe01aa0edf10101010feba117a7a00eef7a71babdfe6e3a3e20d9f10aad7117ce0ce9bbaa99007117d7a09ee05e7abcfe7a9e87004e7a9e2aabbfe70079e8be18bfe0a0e4f0e0f0e706feddaadda0e3f0dff05fe05fe0dcf4c01100117a7a07ad8afe7a0e2f0defca1007fed17a1cdd0a0e1f0ddf0e79c1ddddd03ee81dee1dddd0fee115ee07d7a701ee818ee1dd71005e8d107e8772e04e9001da7a13e09e91da7a0e707ee05e7aaa70d7f06fe73ffeaad188feca0d6f1c7aaaaa1e80eaa7a7a05e8de1707a0eaabe8de1daadaa01ee01dee17aa7a701ee818ee10d4f17a0d5f2e06e15ffe102e7ada1705ee05e0a0e7ada177a7a04ee06e9007a7a1e89e1700da1e19e22e7ada077e8be17a0d3faad7ad89fe717a7ad7ad0fee111ee0ddba1003e8d103e1aaaa7e01e0a0eaa7a7a2e0a9e900717a0eaa05ee0bbd5e9005efe86fe3efe3cfe5e0cfe777b3cfeca3efe1e0cfe011444a4a44220dd3dfe3bfe1e0bfe5,0xc6fe10a0a00fe00fe0100a79c833779b0a74c68b1d0a71c6fa1e0a2b8008aac4feaa90feaa0b0bdada0cbcb4a4800b0bdadac5feeacac3feca44a5b0e0aaad70e2b0e02eaa7e44baa5e2a70e2bd0eea0a0a6e08e2a0add0a2e8a2e027ee48ffe0c0c00b0cbcb74da8efe3770aa1e4dada0b0b7e07e2adadaca0e70e0cb6e0ae2a7dd72e8a2e029ee4c2fe0c0c02b44adac1fe31eea0eda0e702e73e0ae2a00dada2b2beaea002e0c000c2e0ae2aeadead1e0d2e027ee47a7a0b084a45b7a7aaa0e71e05b5b0b0b002e71e07e2a0070b0b0eaa002ecb00cb3e04bd9e2a7aaa7aaa1e0d2e027ee4bffe101fcb740c102f100f7dd701ee019ee57dd70bee20fee05e67e0be55e67e0be51e601ee019ee51e6de019ee55e37e09e55e37e063be50e71d0e706fe0770a0a770a778bfe5efe75e0a7a7a0f9f7d0a0aaa7a7aaaaa7a86feaa1e7a777a7a0f6f7aaa7a70f5fb8feaaaa1daa85fe0aaaa0e71aaaa7a1e0a73efe71e7acaca4e0a2e7aaa3dfeaa3e7acaca0eaa7a7a77aaa40fe4c77a7a60fe10cad7a7a1ba4740fe7a75efc5e5cfc5c5c7babafe70d8f7a7aba0efcbabab7fe1e5c5ebbfcaebb7ad1e7a76e7a1e5c7aead7a7abab6fe5c14e7a4c1e7a0f7f6e7a1e1c7aea17a7a484fe1cbb3e7aaaaadd5e0a778afe83fe77d1e70f3f1e0a77d7a0eaa2e7aaaaa7a82feaa0e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 1585 [0x10a8329977659104276591042087648591032765910a832761bb043276104329c72c6104327610435a2776104292776104329208610429208764810329276d3d10326610a83292776bc104320861023d32676101b43208648101b32761d386104320861d76104320861d610432080861d610418320861043cd327610434cd27791d6104320891d6104320808610409e3276104399e2761c1d432661d1d4326783d6104320883d6104183208610436cd276104327cd761a4d432661e4d432638b3d61043208b3d610432080861048bd32761043248d738ac610432087ac61043208ac6104320808ac6104183208386b6104320876b610432086b61043208086b6104183208778d61043208610449e3276104321ce7610439e3276104389e27617ad432661bad4326386a6d10432087386510420873865104308765106a3208765c1043208788d51043208386510420808765104308086aa51032080868850432768850432080865b9043208086cc10432080898d5104320808651041820808651041830808386510418308765104182089b650418320865043b8276504183b820893d61041832087648510320864851032080865158326386510a8320876510a832086510a83208086510a818320865ea1043208651043ba2081a651043208651040b320876595104208659510420808651bb04320865104329c082c651043208,0xca610432761042b327386104326808761043268086104326808086104183268086091032664810368664810326876e9043267a104326761e804320861e80432080861e8432687610d10432761043e0d2761042d3263866910432086691043208086486910327610dc43276104323b768b0432670a610432080a61041832080a669143276104352d2761043272d761002d3264b610432761043c0d27761043a92086104183a9208648103a9273861c904320861c90432080861c943a927670d1043276104321c761040d32638610a83277610a8327610a832087610a81832781d61032661032d32676891043208648891032768910a83276ea10432761043ba271a610432761040b327761043299086f3d1032664810329976]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 570) (nx := stop_x_6) (dH stop_P 272 1933 [0x22f120f807c44a0cc1fe121f11ff1eea0c0c7c7c01e7002e7c3e0ce5000c0c7c7ceaea002e0c0e00e0c2e0ce5eadead003ee917ee5eadead001ee217ee57acb084a4ac7a1eaaacaccbcb01e7002eac3e0ae5007cbcb0eaa002ecb0e00ecb3e04bdbe54bfe03a3a034fe200113a3a0024a13aeaea033fe14a703a04afe0cfe30fe08800bfe73fe200203a3a8800baba48009fe8eaea01bfe44a0efe808021fe71afe11bf11af25577aad0e0aaeaea701e72e0273e0ce50e7aaea72e027001e73e084e71e475e07aaea70e0aa9e04b43eea0e4b7e57dea70e005ef8e0ce57dea700aee94b4e41e4b0cee07dea7001ee217ee50aacac660a11fe11fe0a0a3115f0e11fe36114f0e0c0550eaad0c0c0133ddaaaa80a07a0116f55eaea021e7a0a0a4a4a74afc7fceaea4a1efc6e4a7733736630a8e4ad12fe12feeaea4a7a112fe664a524a1eaea47a05cf6640cb4a411e7a4a44cbcbd113f0ad7a0a0c9fe0a014140a0a5a5a44ac9fed0a0a1e4a74a00fe2e4aaaeaea4a1e00fe3e4a7332e4a36630a4e4a1d74a00fe70a0a5a5a344a3310e0ac8fedada0550ca0a550501bc7fe7a7a0add0a04ee100110011001100be107ee00a0a0110dada90010110094a110107a7a14a10100a0a7a1eaeaaaaa660fcfceaea07a4b1c36633fa7a0110088000fe00feeaea07a36600a110a10a101773300a0afcfc0100a0a3300a0a001100880,0xa2e7d1e1c22eaea01cd1c4b4b4eea1e1c4b4b1c8eaea07a7a4b1c141fea13ff06fe06fe13bf777a7a0e9c0e70e06fe99111eea44880aaea0e06fe0e713ef3eaaeaeaaaaa13af4b9c3eea1e4baaaaeaea07a7adaa140faa91fe74c4c0e1c5577dea77e04b4e54b4b4e6a18ee022d77dd72770220e71e5723e7d16e511d4a4ad112e9119eba1e16e4a0e7cdfe5e70a0a70eaa0e11eaa1e4caaaaea0e7117137f70e1c0e7ea2e70a0a771e27554e70e9226e7d1ae5dd13eba110e4a136f4a135f4a2e1ce4a7aa2e7d770e06feeaea2e799114e70a0a80800e71c1c0eaa071e1c2e70177d4b4e71e1c770800a0aeaea0e712df770a0a0e73e4c001e71102e78801e7cbfe7ea77aa0e9c0e7071e9c0e7017712cf3e73e4b9c0e79c80800a0a79c4e7cafe4e74c0a0a74ceaea7d7d11774c4cea12ff0eaa9c9c5aaaaea77441eead7eaea2e711712af0eea5e71c0a0a71c3e72e2770222e755770e6ad77e5d1ae57dea77e09e5d18ee04ad4addd117711ce91e4a1e1ae47aa129f255771107dea7006ee94b4e14b4b11ee42041142e7927e95e7be8ac0a7c8008aa127f90fecbcb0c0c0cbcb4a480cbcb0c0c128feac3fe44aac0aaad70e7c0e04eaa7e44baa7e570e7cdea0e0ac8e0ae58ffe126f124f80cb0cbcb740c8efe125f123f770c0ccbcb0e0aa8e0ce50c0cca0e70e0cb8e0ce57dd7003ee917ee57dd700eee20cee0c2fe1,0xf7dbfe779c1d7c175fdddd04ee2ae0eb11ee009ee2de08a09ee800d22ddddd1e21e0179f1e252e22e9001e28a2be07dea7d0eee20aee8dddd001ee219ee5aa171f20d02dca170f740e00e7d200e20e06e87704e90e7aaca1be95e01aaca0e70e004ee95e07dd706e925ee4aa06fe766feaa02d167fe1cea0e02e27216df200e250e216cf1e2001101ee0aa0e70eaaeaea0de23e81170ca0eaa0d3e2dce25e87aaea7d10ee20aee8aadafe20167f44a168f7d9fe0992e81eea65fe20e02eeaaa2701e70003ee95e00eeaaa17eaea002e90e000ee95e0eadead06e925ee4eaea166f4e21e1700aa0e20e0d6e21e82eeaaa07700ee23e8ead20ead1ea2d27002e2005e23e0be87161fd02dca160f4a40e02d2aaaa4e0aaaa006e90eaaeaea11e09e97e071ca0eaa002e90e08e94bd5e47e0daadaa06e927ee4d8fed7fe27fe64fe773eac7b64feca27fe9009911444a4a44880dd93fe63fe62fe149faaaacdfecafe1e0cca93fe7b63fe99d0e0d0e9d0e1d444a4a4488093fe1b27fe6bdd92fed5fe0d0909d961fe148f1010cacadd4a14a1d1137f12af80801ecb64fe63fedd6bd1bd7709091010774a1d1dd4a180801e7c7dd75e00aee5993e0ebae07dd700dee90dee3ad2fe1e7571c1cd7222e7570e5145f7d0fe70224e7d100ee513e91e4a4e1d1fe4acffe1eba00ee4a77daaaad1e4cca3eaa991101e4b7a7a8eaea04c4cc,0xe1feea180f4e87007be21e8aa189f7000eaa17ff00ee25e899fe184f717ef7706feac97feddaad183faaddfe05fe17af4c0c96fe011990011eaea0ead98fe02defecadcfe1007fed1ea1ccb68fedd181]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := dS 1673 [0x878a1d5143273851013d43208751013d4320851013d432080851013d418320801e5104327510435ae275b510dc43208695104345d208c0e51043263d087851043263d0875104f1d32085104f1d1832087dd510432751043bd32775137d0432085137d0418320849d51043275104321de7751057d4320851057d4183208889a504327594e104327e99a50432772e51043279a51043c0d2085c4e10432762e510432729d510432f0d0878510432f0d0844d50432f0d7515e0432f0d744d9a504327add510432751049bd327584e104327510432ace73861e2d04320838610f2d43208382fd61043208738610427738610437738610432086106a32676106a327761fa0432087610f943208761b1d043208788d610432083861042087761043087761043208086aa103266aa10320876da10432080861eb043208086880432668804320876b9043208798d610432080861041820876104183087610418320808386104183776104182771d61041832086104183d0d2089b604183276043b826604183b8273ed6104183208386481032776481032764810320876481018327648107c327648103fc2764813932661583256105832664815832676781043208678104320808648781036648781032761cb04327610430c2779386104320879761043208796104320808796104183208796781432761048c3276104350d27610ec326,0x71e510432751043bae27510443d2087d95043dae277510453d2775104e1d32085104e1d320808751b4d04320851b4d0432080851b4d432687751047d4320851047d43208087384951043087574e104320874951043080888495043278849504320808495b90432080826d51043208084951041830808495043b82777849510430878495104308084951cb04320849510430c208ca49510432084951042b3208384951043680874951043680849510436808084951041836808e949504327495104323b084958b043275a4e1043274b495104320832e5104327495ea10432084951043ba2081a49510432084951040b32085d4e10432722e51043273831d5104277831d5104320831d5104292751041862d27785104362d20831d5104362d2087510422d3208510422d32080838a1d510432087a1d51043208a1d5104320808a1d51041832]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 570) (nx := stop_x_6) (dH stop_P 397 1666 [0xad5fe0eea0eaa7a7a7aadd7a0feaa79c1cea0eaa64fe770a0aeaea04e763fe77a2fe770a0a7aa01eaa0e744a17d00e711b2f0e7aa7aaaa5e74177d4fe74060f40a0a4b4e7a2feaadea71eeaeefe2e01fe4b5e01fe774adffe2e4aaaeaea4a0e01fed3feba774a14fe2e4aaaeaea4a0e00fe1e4a0e70eea0e9cdaa7e74ad7714cf74a14fe70a0a44a7780a42fe769fe0e717ef3e7edfe19ef71eac77ca70225e700880d7d28fe79cfeddfed2fe91fe77aaaa41fe62fe1a3feafe9dfe1e0cca28fe7702299772cacad088028fe1b0e7d7a0fe2020e6fedcfedd7275d2771bd1bcaca9efe61feecfee9fe199f80801ecb0e7d771b77dbfe2021e7577dae71a1fe8fe70e7c0802b2b771b1bcaca5e02e54c4c0e09ffe09ffe0e0e7fe0ae51b1bca0e75e03e5caca9ffe0d2e0197f9e07dd77e04e53e93e0eb0eee0dddd10ebeb1010146f1cefe1139f1130f2e180808080d0e0d2e5dddd11e03e10011001100110004ee18e08a03ee07dd77e04e55e2d0e0d1e04e50eee079cfe62feaa20173f702e6fe71174f61feca06ee219ee07dd771e24e79bfe2193f225e73e2de077d2e20aaca02e200aaaa8e23e80aaca2e7d20ea03ee23e877190fe0fe0ffe0ffe002aa191faae5fe1020022010fe4a22eaea09afeeacae4fe744ae2fe7e3fe3e794e80e0172f20aad72270e004ee94baa447e07227dea0e004ee95e0dddd003ee91eee4,0x46d73e93e01662e79e45e3be0635e43a3a7e01100115a5a0011631e7a4a4a7a1e30e7a37aae4a3e05e85e15e01e41e81e32e88e4a02e7a3e05e87e16e7a5a5a02efa666efa0e2a2e4a1e68e2a662a2a5e31e2a9e4331cef447445e32a337d3343e7a105f7a0e45e31e2a1e4fcfc8e2a41e7a0e2a2e31e2aae4a3eaa3e35e03e2a2e50e7a2eaa8e04e72e5c0fe1e07a7a5e931139e95e05e301ee93a3a6e077d7717706fe0770a77842fe2e799fe7d8fe061f061f0a0a1e7eaea71caf1bcf7d0eaaeaaad7feaaea7a7aeaea1eaa1b8feaaaea769feaa71cbf1b7fdaaf3feaa1e02be01aee5d0eaa1baaaa95feaaccfedadaf3fe0eaa0e1b0aa1c8f05aa1c7f550c0c0d6feaad90aaaa1aa95fe94fe2d0aaaa1e7d1aaaa119fdd0c0aaaa8ea7ea1e727feeaea0a0acaca2e70eeaaaaa93fe1eea7a7acaca2eaa7eaaaf2feaa28feaaf0fe4c7cadeaf2fecaeffe5e08e51c1c18ee0ead1eea1bafeaa3feeaea01bef1eea51eea2eca157fdcbeaea00b0bd2eaea1bdf10157fca09eaea1cad4a47f0feea71adf5e5c774a188f716ffeaea4a0e5c155fbabace4b774a12fe712feeaea4a0efc5e4aead1eea7eadea3e5c1acf5cdeaea4a5c154f41eea12feeaea4a7a7aea4c1eea1b9fea5ea3e1c1abf1c1eaea41c153f4b1eea05cfeaea47a7a0cb4a44cbcb7aaaaadd0e7d1e798fe792fe7d1e71b4f770a0a77dea0eaaeaaaaaeaa,0xe3442e0a4e2aae4a3e35e2a0e43e0a63efa336e2a0e31e0a2e361e0ac5fe0a33442e0a0e2a6e31e2a4e42e0a31e0ac4fe0a1e300aa90fecb0e0c05cbcb0c0c30a5507ac3fe303d001d66030a1102e306e8000e13e01101664a4a13631d2f67704a4a1e0a774a4a773661e7ae4a1d4f171d3f7dd06d36774a4a1e0a774a4a3e71a1a70e62e74e4ada717a0307a00da66036003a3a0035a35a5a0acac0e3da010cb14a17a14a0a0e5a1e45e83661e7ae4a0111e45e83661e78e4a5e15e05e15e0332e15e85e09e1366073660fa636011073616605efa4e2a2e4a7e2a1e7443e0a5e2a9e40e730a0a70e11fe5e0a337731d14e73e4a2e0a1e41e32e5a770e5a60e0a2e7d6610e06aaaa8ffe0c0c0ecb001ecb7707747a8efe70630da3601011014a4a116607a3614a775a5a04e85e01331103011001166014a4a1315a5a444a31e15e05e89e11e0de89e11e31e07373306675a75a5a1463300dadac2fe0c0c0e7c001e0c5567c1fe1e03e35e00e566330e2a2e500acaccbcb8e04e72e5106f1e01cff5a5a0101105a5a730a0a5a5a4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 := dS 1640 [0x75951584327a1e51043275145e04327d1e510432781e51043270959510327594a1043275135e0432751047e432759510423b74b5951042779859510420898595104208087595104a8208595104a820808751bb04279851bb04320851bb04a8320851bb042087985104329c085104a8329c089dd51043275104d8e327785f9d14327c1e5104327510432fce75dd510432751037e432751e8dad4327d2e5104327510432cce7751045a277510418d27751046a29208751fa04292087510f942920875c51042920851045a08651045a20875100bd43275107c429275139432927515843292751043fae277d3d5104320851042bd3275104323ce75146e0432751cb04292751043aae2751048c292751043eae2709510329274a10432927a0e510432710d51042927714d5104320814d51041832087914d514327510c6e43275104326ce775194d0432085194d041832085194d43268739d51043275104322de751042923b74b510429272c985104320898510435a20879851042920898510429208082c5104a832085104a835a20875104a8292085104a829208087d9d5104320852e5104327510432ece70ed5104327510433ae277510423d32087a9d5104320851043c9e27510432ebe77c3d510432087c9d51043208d988504327d95043b827d97785104308d978510430808d9e9504327d958b0432770e5104327510434be27,0x8951584327b1e51043277788951043080989510327894a104327e1e510432770d8951043789510431c751027e4327485ea1043208785ea10432085ea1e8043208985ea10432085ea104a83208510418ba274851043ba2087851043ba20851e8043ba2089851043ba2085104a83ba208785e6d14327695e6d1432751e887d432751c987d432771a5104277f3d510432081a48510432084851040b320874851043990851394329975158432997510428e327724d5104320824d5104183208751c4d04320851c4d041832081a78510432087851040b32087785104399087924d514327095103299751c4d4326874a104329971a51e804320851e8040b3208510d6e432721e510432770d5104399751043991c71a98510432089851040b32081a5104a832085104a80b32087e9d51043208595139432]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 570) (nx := stop_x_6) (dH stop_P 471 1509 [0x5e36fafaccfefafa616fafa1a1afafa663c1e62e71e6733771d8f1d7f764e0afe661e0afe2e61e0afe2e62e0acbfec6feb2fe0a70ab1fe0a074f661e0afe63c3c65e733770e0afe4e362e7fa0e0a770e0a3e76e5717703e5131f7e50e72e3112e73e34e53e7be92e73e96e53e7ae23e72e23e1130f24e16e33e7333e762e30e76e512ff77000e4c002664e78e04e2a2e512ef1e03e37e0639e530e11e702ee22e13310e31e10e32e231e20e13e39e92e363efa4e4a99441e34e91e5a442efa2e4a99443e3de23e5a1e10e30e23e120e13e34e17e5a02ee53e38e23e5a3e28e2a332e94e0a5e99e4331e02e73e4a2e0a1e41e3664114414114a4a5a5a331e20e4a1e22e31e7110665e70e4a8e27e83e3be23e81d9f5a5a0101105a5a75a5a15a5a4460e32e20e72e064e12e0d71e01e73e016616e07e0a5e39e02c2c5e45e03e32e14e33e21e13e33e2112efa111e37dfe2002201d8f55baba7cfe23377fa1ffe68b0e21d5cfe266fa12df90031d7f1133baba6fa12cf68bcafe11d6fa12af7a5a5a0101107a1e0a3e01e7a2e76e43e0a5e35e063be2a663e23e61e29e15e69e25e0a1e7129f900995560a14a4a113a3a05e69e94e74e40e0a5e63e9be49925fe2002200101100a331e4a0a3e3730a8e4a0e0a333e4a0a6e3aaaa30a4e4a00e0a440a0a111e0a885e30e88e4a111e0a883e30e88e4a00e35e85e0de15e08e16e0,0x4efa1e0332e93e61e738eba1e82e38eba1e81e1f3f4fe37a7a141f80fe7e37140f25564c4c1c1c1e1f13ff361e0f1def550e06fe713ef3606fe06fe9c9c1dff1ddfd791fe1dcf244d77daeba1e40e4a3e511d77dd7ae21e71e12e0acefe22e11e36e6223307e54114a4a14114a4a5a5a133c0113d1165a5a33615a5a446f4fe361144113fe13fe04fe04fe364661d71173e91e31e75e32e16e3be53e3773e267e31e23e36e26e35e2a36011036166775e33e23e61e31e08fe4e22e133995e31e99e4331e00e30e0a2e92e30e41e33e94e30e4a997ffe02204a7efe266013bf3006066baba13af0a314a4a110a0a0772e4a441e4a4e72e58e4a770e177110e7139f22e11e76e24e0a0efa4e74e599116e0a5e34e5991107e513efa4e75e29e10e32e91e34e9ae4a0e38e5a2e10e3be50e33e5a2e2a1e32e28e4a1e31e21e3ae20e2c4e34e22e11e79e90efa3e72e0a2e133110e30e21e31330e21e31e13e35dfe1e213afe22cdfe0e1137f0e735e0a772e610b6f233099009136f0e1a3e33e70baba26fe2330033baba135f002e31e74eaa5e0442e31e2a2e52efa8eba7e50004fe5efa5e01eaa1e3fafa3e91e02efa2e79e45e3004e9333e032e032e42c2c3e33a3a7e014eba2e34ebaae12efaceba3e81e736eba1e02efa2e79e43e32e0232e031e44e31e00e0a2e05e31a2e7fa70e0a1e65e30e1a0efa33fa134f39fe3fa6,0xd72e23e72e2146f26e11e4f71e2f74e24e0a2efa336e54e6991101e64e577fa73313e31e14efa0e10e3de513e31e23e2a4efa0e28e4a11e35e2116efa6e22e32e133e90e0a30e76e4a1e33e40e4a111e34eba1efa0eba3e4a4e36eba2efa667eba3e4145fdd30e1c7736610360b3fe26606003d1fe3e33c3c1e76e362e7fa0a0a70e0a0e7d0fe30e1cddfa37704fe04fe3661fa336677fa34a81fe26633fa066baba3facffe2e12e030e21e3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 := dS 1723 [0x851043087985106a320879851fa4320879851f94320874fd5104320877fd51043208389851042080879851043080898aa51032080898885043279888504320808985b90432080851046bd3208085fd51043208089851041820808985104183080838985104183087985104182089b98504183208985043b82798504183b820838984851032087984851032089848510320808984851018320875104d7d32085104d7d32080848510328cd724e104326795d5104320895d51043208088fd51043275104325de7510438be27510432bbe7ddd510432751043a9e275104c8e3275104322ce738b2d510432087b2d51043208b2d5104320808b2d51041832087385104a82087385104a830875104dbd3208751042cd3208751fa4a83208751f94a83208385104a82080875104a830808a3d51043208085104fbd32080888504a832788504a83208085b904a83208085104a818208085104a81830808385104a81830875104a8182089b504a8183208504a83b827504a8183b8208781d5104320881d51043208080951032654e1043267510432d3208510432d320808510469e3275104320ce75104379e27510432fbe72ed5104327510439be270fd51043275104326de73898510a83208798510a8320898510a832080898510a818320838c2d510432087c2d51043208c2d5104320808c2d51041832087488951043088951394327,0x5f6d04323b74858b0432758b04322a77958b0432758be80432758b0dc432758b04323b73876d5104320876d51043208080a510dc43208695104352d2087851043272d087510402d3208510402d1832087b6d51043208b6d51041832084b51041bd32084b14e5104320851043c0d27bfd51032664e1043264b51043275104328d2765d51043274b4851043208510e7e4327513943a927510435be27700d5104320800d51041832088a51043c0d2085104b7d3a9208510433be274b51e804320890e51043277c6d51043208c6d510418320851067d4327f5d5104327885c90432751043f9e2711e5104327e95c904327db514326db51042651c9043c0d208db510432770d51043a92085104321c7785104321c0854d504321c7525e04321c754d5c90432770d5104327510dc43275104323b738510440d3208510440d3208085104352d2751043272d738d5d51043208d5d51043208087389851042087389]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 570) (nx := stop_x_6) (dH stop_P 487 1093 [0x62f87fe19e39e9638e49940e62e36e97e4a333e91e02e32e79e45e3be23e85e3de23e8161f20023303320baba4160f5e601ee95e05e301ee95e00e31104a1101330f7fe5efe73f9fe86fe361f5f320a6fe33b8fe39013385fe2d033203efe03dfe01f8f520e3f6fe4ebab7feba4a7337366baba8e4adbab6fe11f7f334a524a84fe23340d24a42d1f4f83fe73d82fe363cfe0f8fe3bfe00c0f25a5a44af8fed1f0f6ebab5feba4a7332e4a366baba4e4a1db4fe35a5a3f7fe0e3d302cad21b32d0e5a71eef71eff74004e23e01e90e01e3000ee219ee2a0ffed74d10fe331e23e34e26e0a5e3de23e85e69e0be55e39e0be5333e23e39e21e85e6be23e85e39e0be55e39e063de50cfe05500bfe20022550024a5533009fe14a35a5a00efe73d8fea5fe36d7fe1ebf15df095fe9d6fe331394fe33027fe093fe0f5fe1157f90ba9156f73373667eba4a0a4a155fba4a3ebad33ba154f11339ba153fd1eaf92fedd5fe64fe0a4fe63fe015a5a3d4febaa4fed7332eba3667eba4a0a4ad3feba4ababa1d35a5a314cf762fe05fe1e7f7161fe1e8f07fe1e35e023ee51e3de019ee5149fdd71148f5e39e09e55e39e09e55e6be93e3a5e3be93e3a333e03e31e09e15e69e07e530e73e34e96e0a5e34e96633e93e3a3390010baba1314a301100103a3a1104a110133014a15a5a07d2fe71e6faa442e71e94e51e5f71e3f1e78e4a,0x5e301ee23e80e72e216cf1e80eaa660e3d470e17e0a2e31e7ae23e816eba2e31e98e4a441e13668eba3e85e3de23e85e305ee25e80e31104a11013300173733066075a75a5a14610e0dafe20022005a5a22556d9fe01011014a4a115a5a016afe169f21e315e6be23e81e35e021ee51e3de019ee2a333e23e31e29e17e605a5a21e1a2e6115a5a0168f0d5f3e6167f0d4f4e6aaaa0020e1a1e5a44110166f6afe105e21e04e2022e04e25e02d27006e2034e45e06e5a00ee23e060d3f200220255689fe25a5a0075a95a5a0371a311991e107ee95e011017e25e85e09e101011014a4a115a5a08e30028e613367fe88fe13303e366fe3ffe6e30021e62e311030e62e36eba7e4a1e007ee25e06e26e05e2ae10e62e35e98e11e30332ce6113302e7a65fe05ffe02e4d33d000e20020e644110de209ee0dddd1e09e10175a75a5a061a61a2e2330110e6be98e073379e03e67e4371a3117105e39e0635e45e03370e45e3dc339dc37330e40a330e41]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 := dS 1649 [0x709e950326e95041d326ca590d04327590d042b32709590d0326ca80d10432780d1042b3270980d10326e980d0432680d90d04326384a10432774a1043274a104320874a1041832710451d326ca4a1043274a1042b327094a103264a1041d326e94a043264a90d04326384a5104320874a510432084a51043208084a510418320851e8f2d432773851e8043085106c432751e806c4320875106c43208751e804308083c51043273c51043208083c51e8043208885e804327885e8043208085b9e80432080851e804183080851e843d0d275e8043b8270951e83268751e841d326873a5143263a514326873a51e843273a51e84326808e95e8432687590de843268780d1e84326874a1e84326873a510436ca51e804320851e8042b32083851e80436808751e8043680851e804368080851e80418368083a5104327e95e8043277785104320878510432080877851e8043087851e8043080851cbe804320851e80430c2083810d51042710d7851043208510418e0d27751e804320851e8043208087851043e0d20810d51043e0d2087510442d3208510442d320808797851432751e84326877c5d51043208c5d51043208086988504327695139432731e5104327510e6e4327510dc437b20851008e32644e104326d8d5104323b08485104323b0851e804323b0834e5104323b08385104b0d32085104b0d3208085f6d0dc4327,0x51048c20877851048c3208795043cae277510450d27785104350d208385104ec320875104ec32085104ec3208085104ec18320838d2d510432087d2d51043208d2d5104320808d2d51041832085104f7d3277ca510427738510468751fa43268751042b208751eb43268788504326875104186808785d51043275043b8268738095103277095103270951032087095101832709515832660d09103267a0910326ca09510327095102b32738095104320870951043208095104320808095104183208ca51041d32751041d2b327513943686ca48510432084851042b3208384851043680874851043680848510436808084851041836808513943268751d4d432687510438e3275184d432687510437be2751aad4326877e9504327e95041832748e9504327e9504322a78ae950432779e9504327e95042b32]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 570) (nx := stop_x_6) (dH stop_P 514 1581 [0xa5a225a5a33133d1e35a5a0175f21afdddd01ee018ee11e35e81e33e29e13e3de25e81e35e023ee2a1e30dee20dee81e30bee80dee21e3de21dee2a0110011001011001104a11330133014a15a5a335a5a01e733225a5a3e2363217f0e7331100220021e3100e7131174f0dbf101000e3770773377173fb9fe033001199009910efa33441107219f218f033030e74a773665eba8e0ad1d7d3661e70e37e74a3e71a1a70e66eba2e0a1e3216f109e21e0215f197e20e32e705a5a5e32e22e0a5a5a00172f00d9f04e41135a5a32002233441103e3d1e2d22214f1e1a8fe11fcfe1e1fbfe1e8003e21135a5a5e96e01e10091740a0e01e3d177e23e3d149e21e3d10a7e83e3d107e8de209ee0dddd1e09e1360336300135a35a5a020cf0e320bf010120af4a10209f5a114adddd2e2001100115a5a9e902ee036633e01e19e41e13665e9ae1744fe77143fe37133205f06643fe0044fe033208f67377333e73e4a3373d16644fe14e5a1e75a5a0e760e0a0e743fed7177d133d60e0171f20022003320774170f0e02e2204f101e3d107e20101100a11013300e31e60e4a16ff0d8f5e30eba3202f3664a0a0a30e6dbdb0e31e066441e072a7fe24e021e4fafe43e82e00e25e88e05e21e01e75e3be23e01eaa00991e3de019ee51e3de019ee2a3316ef2a7fe13316df2d100e10111a0d7f200233033202d10d6f5e32e233ae13e8,0x228f3770e34a337700fe30a3321ef30e4adffe0e5f23cf1e37239f235f231f2e31102e31100220d5e305fe238f234f230f1e30030e12e32a2a11002205e31330d1e311e31330233007fe237f233f22ff6e35a5a1e3133d1e35a5a335a5a07236f232f22efddddde119ee0ebfe0e0ddddde122ee0dddd04ee2ae0ebfe0cee01e35e21e37e15e83e3be1be822df7184f0e0f0a0a97fe20020220d05fe183f0dff05feda96fe200991022003307fe07fed1defe0def233007fe7a68fe05a5a271d181f0ddf25a5a0e0a175f337e81e33e29e13e303ee23e8ce23e005ee207ee822af180f36227f100990017ff35a35a5a0226f1717ef3225f33daafdfeddfe224f020ca2d2dcfefffe7072ddbfe5a5afefe00d22ddddd007e9775e2220f27e43a3ade01e71e207e23e81e02e21e3de25e01e304e20332e2442e28e05eaa1e20eaa8e23e01e5a04e20775e255e81e3fdfe317af0dcf1e30e7dcdc991144119e35e75a5a1e0a0e71e610e3d774edc179f24e0a3660e3ddcdc0e17e0a4e31e79e86e724edc2e37edc2e314e94e31e98e4a3e301ee85e21e3de11bee21e30dee80dee21e37e21e33e29e13e303ee23e81e35e127ee5335e81e33e29e13e303ee27e81e35e125ee51e30dee80dee21e3de221ee51e397fe21df2e3003a3a1102e31103e396fe21cf1e320020030e12e3441105e303322330d1e311e3133068fe21bf6e35,0x5e31e0240f3d3e3633009afe0eefd144735a35a5a10e36eba6e31e94e41e323ff0e3191f0edf1e3003e4a1d33663367190f2002330ffee5fe900992033910feba2e4fe05a5a25a5a72bae3fe0e31100113a3a04a13a33014a4a115a5a08e35a5a1e35a5a0772e35a5a0e2febdfe22af3e1febcfe3e3113323cf322df331e73311fe30a3399fe8bfe5e323ef3e30e00e301e23440e33e03e312e3189fbbfe4e301e20e30e05e323bf322cf335c37229f3770e34a77fc30a3321ff30e4a188fbafe445e2c33d5e31e70e30afe0afe1e323df1e398fe8afe331e7e0fe0e6f6e30099114460e310e3110332e2c9b7e3d3323af322bf3301fe37]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 := dS 1701 [0x2638510584320875105843208510584320808510584183208ab104326748515843208485158432080851587c4327515843fc27786d5104320886d510432080850430be22a7775d51042773851042a7510408d208788504322a75043b822a77e5d51043208e5d5104320808751d4d04320851d4d043208087d6d51043208d6d51043208088a8850432719d51043282d0806d5043282d7505e043282d78a06d50432751e5e43265107e4326385184d0432085184d0432080869d51043275104320de738510f4d43208510f4d43208083896d5104320896d51043208085156e432651b6e432673d510a6e43208f0e51043275104323de77851e2d43277387851047738785104308783c5104320873c5104320877851043080878885043277888504320808785b9043208085106c4320808785106c4320878510418087785104183080871d78514327785043b8277487851043084878510430808785107c432087851043fc2087851394327778510432a0878510432a08087851043282d0841e510432773d78510432085166e043273851cb04274851cb0432085104180c2748510430c20851cb0430c2087510412d3208510412d320808766d5104320866d51043208087951f9432779da5143277988504327795043b827783a514327793a51432779783a5143208793878510430879778510430879785104308087978510418308,0x885041820875b904182087cc51041820808c8510436c85104327aa5104183208da510418320851eb041832088850418327cc5104183208738510427510418208751044bd183208e3e5104183208e3d5104183208f3e51041832089b504182087504b8208650418b820877504b8265043b838d2709d504183b820859ad04183b820871d5043b8275043b8d0d2709d5104183208519ad0418320893d5043b8277384851047738485104308704d5104320874851043080848885043274888504320808485b904320808510415d3208084851041830808485043b827385107c427510418fc275107c43fc20838513943277513943275139432087513941832792d5139432751394355d2738513904320875139043208513904320808513904183208748513943208485139432080851397c4327513943fc2738515843277515843275158432087515841832716d1584326ab15843]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 570) (nx := stop_x_6) (dH stop_P 578 1599 [0xe8fe0a256fddddde01bee2a79dfe0ffe07fe72199f05fe10fe771e05fe07fe07febe05e5e7fe7e005fe05fe07fe0e7de09e5197f4e0cbcb0e0c0a550cbcb0c0c6e39e7337733e573773e300330e730a0a77ae33e72e361e74e35e7337737334e76e39e7337737332e700171033132003d002d330372800c0ccbcb077550ecb660e365c5c5e3664a3251f4a4a0a0a4e3253f105e33e5cd334a5330e2a5c5c0e55e33e513345c5c8e534edc4e37edc6e3de019ee51e3de019ee572e3220202330252f334a27d1e01e73e031136e07e0a6e303ee95e01a011033133010d10e30eac4a550cbcbacac1e6de019ee51e6de019ee5033aaaa1e01e71e00eaa6616e07e0a6e3be9635e45e03e733001efa1e737e0a24ff24bf7d633247f7733d30e724ef7724ef1e74a0e0a6e73662e736e0ad7124df249f724cf7aafe03dd7733dd1e7d77a9fe1e7d73efad713fe3665e01eaa1e31e7d713fe0e74a0e0a6e71a1a70e63e732e0a9cfeaa72e6feca7731d177d6612e22e0243f2242f22e06e0a77077072710e0337e0de24e05a5a3e0de23e06e72e3779bfed130ca02e5a770e5a61e70193faa660d1e170f0f200220033207710eff0101100a1101330e03e21e30e231e11e21e91e31334eba33241f330e62eba8e4a0e36eba6e31eba4e4a3e20035a5a1e25e18e02e31e06e4110e013320cf023ff20bf14a4a11240f20af114a4a209f,0xcf7e0a281f7d69fe6327cf26af327efda1fe30e7280f28fe27af269f0280f3e7229ff6fe71adf74e0a3660e3278f4a77268f25bf7e0ad1acf227ff277f267f71abf4c276f266f773d4c1aafd7a0fe36275f265f4e7228f1f0f7eefe76e0a1a1a70e61e7273f4a77264f25af3e0a0e732e7332e0a2e5a1e70e5a60e0a0e70e09ffe727cf0e7225f1e710fe1e7997d6e0a7d27af70ffe224f272f26ef770ffe0ffe10fe27af770e0ffe992d44774455027af0ffe0e7d7275f1e10fed02010fefffe271f26dfdd7274d20e0a05010fe10fe0e7d770ffe3e7fefe70d77477d3e0a0e7dd3e026cf0e41e072a7fe74e026cf1e4d4d2e476afe27dd7e026cf0d6e45e0225f702200630224faaaa6022002202020fffe2330ca364a2fefe2020e75a5a224a741fe05fe10fe759efe0ffe07fe771e0ffe10fe10febe0be50ffe0ffe10fe0e7de0be526bf726af77239f7edfe71e0a260f7707fe2e70116e0ad7d269f7238f05fe1e6f1dcf771a3f05fec8fe05fe05fe263f25ff07fe269f771e05fe01199772a2a110269f05fe0e7d7265f0e07fe22010237f07fedd7171d10e0a010ecfe07fec7fe07fe07fe262f25ef0e7d7705fe3e7010236f1e7177d4e0a1a1f71e0a25df0add0a5e01dee1dae0dddd5e016ee1ebfebe025cf3719ef0a259f01100110d305feeafeda258f0110011013303101007fed1e9fe7a257f15a5a33101771d,0x33d1e3d373772e63e3d1e3249f4e30e61b9f0f7fd62e1a1e6aaaa1f5f1ebfaa9e62e7a1b8f114f0f6f7aaa7a7afe7a32fe1e62e35a35a35a35a1e6d337a7a5a5e327ef33aa3663247f33217f3666e37a331d2f36631b7f0f5f00ee300991102e610e31105a556effe3775a5a05a1163775a5a10e5a775a5a4464e35e733635a5a3e0a0e75e6db0e3460e5a775a5a00e730a0a773e3286f1e3d31e74e361e709225a5a34ba1b5f44a4a3a3a5a5a0255283f0f4f25a5a3314a4a115a5a033d31e73770e31e61a1ade62e75e6a9fe7323df371e671f4f1eaf71e66e0a1b4f113f0f3f0a70a58fe0a31fe3e3d37e7335a5a1e0ade73371e3c7f8fea4fe76e0aa2fec9febefe0a70a57fe0a49fe601ee1aae5a3e71eaa5a5a775a5a0e713c5a5a35a5a343c5a5a733635a5a34e5a2eba8e5a1eba4e4ade5ad5a5a2e75a5a1eaa0a5a5a4a1b2f8cfe4a114a4a5a5a335a5a733615a5a44664e0a4a4a0a8e5aaaaa4a0a4e4af7fe742fe70a3e726bf25]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 := dS 648 [0x385104cbd32083830e5104320838c8d510432083873e5104320838c85104277c85104273851046a320873851046a2083851fa04320873851fa0420875104ebd3208700e5104320838510f943208738510f942087b8d51043208743e51043208510f946a320851fa0f94320851b1d046a320851b1d0f943208385c510432087385c510420875104bbd3208789d510432087510b7e432085c510f94320851046a32080851fa04320808510f943208085c51043208087aa51043208514ad0432080851005d4320808c3e51043208087da51043208aada51043208510425d32080833e5104320808751eb043208da51eb04320851040cd320808ffd5104320808788504327aa88504327da88504327885eb043277cc51043208dacc5104320888cc504327c8510426c851042087c851041827aa51041820808da5104182080851eb041820808]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 570) (nx := stop_x_6) (dH stop_P 652 564 [0x61cdf30222e33a3a00fff60e32200e31100e730a0a773e33e73635e0a0e5a282f3250f3d31ccf8dfe1e33c3e37329df329cf329bf2e329af0a0a2e31cbf3002337331cafd2e3130373d1c9f90099003a03a3a00e311033733d0fdf200220010110100aa00eaaa6fe1c8f0e30e4cfafaaaaafafa1c7f10110efa1a3fafa2e33e11fed6aaaa119f2e0c0aaaada3360299f11da03011001da022feda03a3ad10ecaaaaa0aa294f5f3fe297f044fe01134a41a03343fe31295f293f14a4da0da0e0b36f2fe3ca00eca0296f0ca33caca3364a4fa31330310292f1f1fe7ad4a5501ecb63d10044fe1a3feca0d199ca0033202291f10fcf4a110103a3a30d1143fe00e303390baba41c0f4a43a03a0111e3280f324ef37a7af0fe40fe3e30e73dbaba3d4a4a0a0a2e3661e5a1f8f5c1bef5c116f5c5c66735c5c3e64af5fed4a4a0a0a4a3e628af61e5a1bdf60fe1e673371e67f5fed7334a0a0a4a1e61e5a73370e66eba7e4a301e0b07a7a07a07a7a01e5a4a7a4a4a73fcfc2e7a4a7aae4a1e724bf7323ef377f9fea5fe7e7fa3fa2e0a1bcf115f0f9f0a70a7bfe0a17fe1e0a2e35a3735a35a5ad33d330a0a5a3328ef33728df3328cf24af328bf1e3289f1e30a33288f1bbf0f8f332e61e34e7335a5a1e3285f33284f3e0a0e75e3d61bafd328af637d3736]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8))))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 1255 = stop_d_7.length := by decide +kernel
def stop_d_8_0 := dS 1534 [0x276104329276bc1043276101b432761d610432791d610432783d6104327b3d6104327ac61043276b610432778d610432738651043208765104320865104320808651041832086485103276510a832768951043208651043299086595104320865104329208d961043276491043275b610432769a10432761d510432791d510432783d5104327b3d51043273810428327710428327104283208710428183277810428327791042832710428326871e8042832769104283270a10428327104283a9271c904283279810283268910428327104283299759104283271042832927bc10428327101b42832738d8510432087d851043208d85104320808d85104183208d88951043208d85104329908d85951043208d851043292086d810432751097d4327fcd51043275104325ce7b5d510432751067e43276ed510432751043e9e27cfd5104327d851003d327ac5104327510f83265104f8327d8510f832738195104320871951043208195104320808195104183208891951043208195104329908591951043208195104329208194910432761910432746d51043272dd51043275104329cd756d510432792e51043279ed5104327510438ae2703e51043276b51043275104fb327d819104327721d5104320821d5104183208621d10432751b5e043275104328ce751a5e04327510432ae27510435d3275117d0432751077d4327,0x5b51043268085b695104275b69510432085b5104a9275104345d275b5104345d208bcd510432751043263d75b51043263d08aed51043275104f1d3275137d0432751057d4327389a510432089a5104320808789a510432089a5104326808699a5104279a5104a9279a51043a9208899a510432089a51043299089a510432920836d510432736d9a510432083dd5104327510432f0d79a510432f0d08d3e51043275104abd327f1e5104327510a7e43275b9a104327386104327761043276104320876104183276481032667810432779610432761043268761e8043276691043270a610432761043a92761c904327610a83266891043276104329976591043]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1255) (nx := stop_x_7) (dH stop_P 101 5569 [0xe46bfed6bfedddae91e6bfe2e90e14114e45e1334110e40e10e41e10e66e99a0e16a1e1dddd5e008ee43e10bee0affe07ee018fe1e0dddd00eee96e80088008800880e03e8a4afeae91e3a0aee05e8a7dd77e807ee106ee89e41a0e165e80aee11e30dee96e3ace08e11a0e065e000ee40e062e11a2e3d4e86a12ee89a4e16a0bee1d5e1d03ee87dd701ee011ee2a8e11a0e065e000ee41e1a7e807ee10fee8d0e1d1e1a01ee86a2e19aae11e601ee019ee2ad0e0d1e64e000ee411d0e1d4e602ee817ee117ee81e1a01ee019ee2ad0e0d1e1a4e000ee4dddd001ee905ee59e0bcbcce80088008800881e0de4dddd0990099009900ae91fee19e06e8ad00ee0dddd0bee20dee3aae0d8e01e3b5e33c0e68b8b649fe0eda6e3aaaa648fe621fe66ffe60eda0e60e700991100e8b2e61eda0e65335330e64e33e75a5a2e30e9b3e69b9b1e0a770e2b6e30e1a1e657663e715fe66efe2e0a7dea701e6a02ee04b4e54b4b557e00e50055005500555e01bfe7e009ee2abe6a1e35e54e15e01a50e65e55e12cee51e62e51a2eacfede503ee19a5e50e9a6e59a9a19ee51e65e59e1611661e1a4e57e1661e103ee60e9a14ee511d0e1d4e600ee5de12dee56d6700d0e0d0e01e61a11ee09a4e6a1e9a9e8a04ee19e6ad00ee56d6d05ee0dd1e0dd1e0d1a1e0d69e01e9a4e19a9a00ee10e9a14ee56d6d6e20011000e10e60aee02aee5,0xa6e33e3a119a16ee3a1e6de019ee2ad0e0d3e66a2e0d001ee166d0e6d4e616ee3ade617ee3a1e1ade019ee2ad0e0d3e1a6a2e0d5e06a2e19a5e1dddd0bee211ee3a003a3a003a3a003a3a0e0bc0de1dddd0bee210ee3a003a3a003a3a003a3a0e0bcbcde1dddd0808080880101012e0d1d1d1d6e26ebcd5ebc31fe2e1dddd088008800880088008800880088000cee817ee57e8ad00ebcce0dddd0bee211ee3a003a3a003a3a003a3a0e06abe231fe0e081fe80fe26fe19fe5b55fe51fe5b5b22fe5b0a0a3371a661a735fe07ff75b5b0dfe660dfe5b22fe2b19fe0b26fe800991144baba10e5b0e03116113006dd39fe59feb0fe24feda54fe1efedada74fedada78fe331cfe1a66aaaa4dfe4bfe1bdada8b668bda74fe0b39fe2b59fe8000e9d0e1d44baba0e4d1eda0e0d111a11d001a39feda26fe5bdd5bfe5afe08088010ddba1ba1d138fe23fe2e0b0d0b0b53fe1dfe0b0b17fe0b0b1d16606610d04ffe334efe1a661aca75fe34feca0b0bdb66db0b17fe19fe59fedd5bddad0808801baba1d1ddba12b52fe1e2b50fe2b2b32fe2b0a0a3371a660e1a105a015a11a1a074cfe33fe72b2b9b669b2b32fe0e11eba0e90e1446e14411441665e99a0e16a3e1dbad8eba4e43e10e411dbabadaeba1e1ba112e411444e10e40e10e40e14411441661e96e4dd0eba11baba11443e13340e10e62e96e4dbadba18eba4e43e10,0xfe1e5b22fe73371a661a6b6b0d6f89fe87fe84fe0c0f75b5b0dfe660dfe5b22fe2b40fe0bc0fe3a003a3a11444a4a10e5b0e033a3a63a3a3006ddbffe60febefebdfebbfe1eda74fe0e6f330e3f1a661a1b1b0d5f88fe5efe83feb5fe1bdada8b668bda74fe0bbffe2b60fe3a000e3ad0e1d444a4a10eda0e0d3a3a1a3a3ad001abffedac0fe5bdd0fdf0fcf03a022010dd4a14a1d18cfebcfe1e0bbafe1e0b17fe3ad3a660663a0d00e5f330e2f1a661acaca0d4f3ffe86fe82feb4feca0b0bdb66db0b17fe40fe60fedd5bddad03a022014a4a1d1dd4a11e2b8afe1e2b32fe73371a660e1a3a05a03a5a3a1a1a07b7b0d3f5ffeb8fe3cfeb3fe72b2b9b669b2b32fe0e11e4a3e26e1d4ad4a0e28e4a733136616a0e285fe2e26a119a9a2e19a9a1e13a4a3e1d4a4ad1e26e4a1e13e4a2e13a4a1e19a9a1e1733136616a0e23efe57e1dd0e4a111e4a2e1d4ad4a2e28e4a73311a6616a0e23dfe57e19a9a1e13a4a1e14ad4adddae21e4a1e15e4a4e173313a00cf1e19a9a1e11a6616a0e2b7fe2e26a119a9a2e1dddd00eee26e3a003a3a003a3a003a3a5e03bfeae20cee05e8a7dd74e3a1e81a0e3a60fee3a3e71713e3a119a18ee3a1e3de019ee2a0e3a1a0e060e06a2e0d5e06a2e19a2e118fe3e062e3a1a2e315ee3a9a2e3a16e317ee3a7dd70bee20fee00e3a1a0e060e06a2e0d001ee11e1a5e3ad0e3ad1e1a0eee3,0x7a6dfe117f7a7ac6fe7a7a3e0b1eca7a6dfe7a6dfe94fe727feaaddd5bd7dadaade2bde7b2b7b7b762fecffe7aacbfecafeaa170d1d071e2b7121f0e7b3e745fe7aabb76ad45fe45feddbb745fe45fe3e2b2e745fe745fe7dd706ee861fe12ee19e9d0e1d8e16a2e8dde2dddd02ee0d02ee00ecc8e92e09e2d0e0d5e005ee90e0d2e1d1dddd3b4e1dae1d14eeb06ee8cefece13eebd4e16a0aee17dd706ee0dce01e8d0e0d5e005ee9004ee9daadaa0aee8131f17ee1d0e1d0e107e16a2e2d5e26a2e1d2e17ad7ad06ee0d4e002ee9be0d0e0d0e014e005ee911d0e1d17ad7ad0006ee8d4e26a06ee8127f1dee1daadaa0aee0d9e0d0e0d0e014e005ee9004ee9dddd5ebc101010103ebc11ff1119f1116f1c5fe12ebc3e202020203ebc6a6a2e27d7a75e8c5e6a8c6a6a11911917a7a92e1d2e6a4ebb1e6abbbb4e6a2ebb5e6ad0ebbd0ebb5e8c3e6a1e90e13ebb0e1d2ebbd7a7ad7a7deecde6aec6a6a12ebb9911911917a7a92e1d1e6a1ebb5e6a2ebbae6a7daad7a75e03fe5e6a03fe6a6a19191191192e1d1e6abb3e6a4ebbae6ad0ebbd0ebb0e15e03fe3e6a1e90e15ebbd0ebbd77ddd7a70e1de02fede6a02fe6a6a191912ebb991191192e1d3e6a5ebb1e6a0ebb4e6a2ebb2e6a7d7a714ee0bb4e1bbbb03ee10011001100115e000ee97d7a703ee8991199119911998e1d222e6a0fee104ee28ffe8efec0fe40fe8b,0xeaea41eec7e43a4a4a2e4b1e47334366558e4dd0a0a2e4a444a4a554545eaea41e03fe7e4d4ad4a2e54e4a0e42e50e4b773341a66558e4661e43a4a1e44ad4addd110a0a553e6a6e41e4a1e44a4a554540e52e4b0e455eaea41e02fe3e41e4b1e6a73343a4a4a2e4b1e41a66552e41e4b3e6adddd06e8a0fee48a3e002ee8ad0e0d0e03e8ad005ee46e8a7dd706e8a0eee41e3ad0e0d5e0d006ee48a8a06ee05e8aeadead06e8a0fee42e8a01ee0d0e0d0e05e8ad005ee46e8adaadaa06e8a0fee4d0e0d0e05e8ad00aee48a8a00ee05e8a1e301e8ace004ee51e005ee8a1a0e061e004ee47dd75e00fee402ee6c5e8a1a0e063e0d2e0dde41e601ee008ee502ee0d0e0d1e62e0d2e0dde41e1a5e013ee401ee5d0e0d0e01e8a04ee4dafed9fe169f67fe7a94fe77e5b5e6b5b6b6b7d4fe145f7139f7a7a129f1e5b7124f0e6b2e71e7a3e5b2e7039f7039f2b94fe70b67fe7a5e5b5e6b0d171d0717bb7bb717ddd66fe65fe27feaa7eda5e1bda1b1b153fd3fed1fe13efaaccfe12cfaa1eda1b123f1e1b120f46fe11af46fe118faa46fec8fec7feaa3eda1e1bc4fe46fe90fe46fe0b66fe65fe2b27feaa5eda5e1b0d1aa1d0aa46fe46febbaabbd1aa66feda65fe67fe5b7ad7add15df95fed6fe03ee0bdeca0bcaca1d07a17a0d92fe14cfd0fe91fecdfe7a7a128f1e0bca122f1ecaddbb7a6dfe6dfebb7a6ad17a7a6dfe,0xde4dddd00eee96e3a6e0bcce80088008800880e04afe0de47dea701e6a02ee04b4e41e4b7e007ee5d0e0d0e0d0e0d0e01bfe0e0d2e0d8e41b5f1b4f69fe41fe0a6b6beafe7e3fe5b75beaeadcfe0e5b1eac8bfe5b51fe5b772efe73371a661a0eac89feac35fe0dfe660dfe772b41fe0b69fe0e6b3a3a11444a4a0e4d3e5b0070033a3a63a3a3006dda1fe9efe1a0f1b1be9fee6fee5fedae2fedae0feda181fdaaa0eda1e0cbbfeda1efeda49feda16fe0c3396fe1a661a0e0c88fe0c4dfe8b668b1b1b0ba1fe2b9efe0e1b0e0d3a3a11444a4a0e4d3eda00aa00d3e0c001aa1feda69fe5bddeefe9ffe0d3ecaebfeca1010cae8fedd4a14a4d19bfee4fe0e0b0ea1e0b0d0b0be1fe0bdffe0beaeadbfe0e0b1ecbbafe0b1dfe0beaea2dfe0ecb661ecb0dcbcb3368fe1a661a0ecb3ffecb75fedb66dbcaca41fe9efedd5bddad0a1e7b880107b9dfe4a4d1dd4a1799fe2b72b180f2baa0e2b0d1e2b071e2b1e7c8afe2b50fe2b7747fe73371a661a0e7c05a1e7c1a1a1e7c5ffe7c4cfe9b669b770add0a7e0ae50055005500555e06e2a0e6a7e0d6e08a8a8e08a8a06ee03e8adddd01e3a10ee10011001100114e08a8a03ee17e8a06ee00a0a2e41e4a444a4a554545eaea41e8c3e41e4b3e6ad4ad4a0e54e4a0e42e50e4b77334366552e41e4b3e6a661e43a4a1e411d4a4ad553e6a0a0a8e4a1e44a0e52e4b0e4554545,0x7e02e8d0e0d0e06a2e0d0cee90dee0daadaadce820df0dee2d0e8d0e80ae86a2e2d212ee8eadead0ae3ad03ee40aee0d0e0d0e00e86a2e0d006ee488d0e8d8eadead0e0d0dee8202f09ee214ee8daadaa000ee3ad5e0d0e0d0e00e86a2e0d0cee90fee0ddddd03a0d3a03a03a101010100e6af9fe11eef11eaf11e0f5e13a3a03a03a03a08a008a008a008a3e47dea7d5e6a0e242242eaea40e6ad0e6a4e4b4e6a2e4b5e6ad0e4bd0e4b3e6a1e90e22e4b774045f4045feaea40e8c1e44b4b0e6a0e4b443a0e4b0e4d2e4bdeaeadea7d4b7e6ad5e6a222e4b442242242eaea40e6ad6a6a1e4b5e6a9e4b3a2e4b4474044f4044feaea40eec5e47daadea7d5e6a224242242240e6ad6a6a4b3e6abe4bd0e4bd0e4b6e6a1e90e22e4b774043f4aaeaea40e03fe1e43e4b443a2e4bd0e4bd77dddea70e4d2e6ad4bae6a2242482e4b442242240e6ad1e6a5e4b5e6a2e4b2e6a74042f43a2e4b44042feaea40e02fe1e44b4b1e6a7dea7006ee3a4b4e44b4bbe20022002200220e03e6ad6e90cee07dea7d7e844884488448822ee90dee8dddd06e8a0fee48a2e002ee8ad0e0d0e098fe004ee47dd706e8a12ee48a8abe05e8ad0e0d0e0defe0e0d2e0dde4eadead06e8a0fee42e8a00ee0d0e0d0e00e3addfe0e0d2e0dde4daadaa06e8a16ee4ce8ad0e0d0e00e3a97fe004ee4dddd00eee20eee3a003a3a003a3a003a3a0e03bfe,0x2efe71dbfac7aceaea1c9f5b5bacac1c5faca3feac772efe7ba9fe7caabfeea5e6b0d878d072efe2efe4b74b72efe2efe0d1eac07ddd253f252f245faa23df6e1b234f22dffffe21bfaa20ff44feaa0e1b1fdf1b1b1f8f16fef6fe16fef5feaa16fe1e5f1e4faa1e1b1dff16fe1ddf16fe0cf4fe0c1d5faa1cff0caadada0c0cf3fe0c1c0f0c1bdf0c16feca253f252f7b245faa3e1bd0d0e1b0d8aa8d0aa16fe16fe4baa4bd16fe16fe0d1e0c0aa253f1b252fabfe6beadeadd249faafe247fdd7eca23cf6eca8d0ea8ea0d233f22cffefe21af214feaeaa7fe0eca1fcfcacadd4bea2dfe2dfe4bea6ad4eaea2dfeea2dfea5feeaea1e3feaea1ecaea2dfeea2dfecbcb0eacbcb0dcb1d9fcb1d4fcbeaea1c8f0b0bcbcbf2fecbf0fecbeaea2dfea9fe7245faaddd6bd71bdaa23bfde7b7722bffdfe7aa20ef43feaa870d8d070e7b1fbf7b3e747fe7aa4b76ad47fe47fedd4b743e747fe747fe71d8f7c7aa1cef7caa7c7c0d7c7c072b2b7c7cf1fe7c1bef7c7747fedddd232f231f021ff21ef0a8fe0205f01f7f6a1eff6a1ebf6a1e2f6a06a1dcf1e6ad0d0d01faf0ddd02e58a8a08a8a08a08a1e02e58a008a007dd7dd8e822af08ee29e9d0e8d2e81faf2e86a8e20fee8dddd06e3ad7e0ccde90bee01e2d0e0d0e03eccd006ee40e0d2e8d8ddddd87eebdd01ee8219f3e8eb5e8d4e26a04ee28a4e8d09ee87dd70ae3ad,0xe600ee00dee216ee02e32e7adcfe7a1e30e7a37a37a37a32e63e3003a3a116e7a0b7e30660ecb166036d1e649e7adbfe0b5b3e30e7a37a37a37a33e60e0116e41e870268f02e8ae43664e87e41e1d01e13e32e08a4e84e0d15e48a17e01e8d332e1003e32e88e41e09e411ee001ee40dee18a1e1a5e806ee113ee013e000ee4133d61a61a009e802ee41e87a7a5a5a00e3a2e8ce42e3440e4a0e32e2a2e31e2a2e42e66a0e44e30e2a4e4a0e41e8c0e01e6d41e63e31e2a5e42e37e7a0e2ad332e6444e31e2a2e46a444e63e33e2a3e42e31e40e4a4e7a2e2a1e31e11e2a2e42e66a1e471a331a2e707a7a773301a7a7a2e04e31e2a2e48e5b17af0e5b9e41e5b631eac1e0acac0017131e46767445e5b0e1a3e7a1e00e31e1a1e07e44e1a1e09e40b331e1ade019ee2a0b0e1a4e005ee40e0632e0b331a331a1a00cbcb00cbcb033cb07a7a1a1d001300d3301a7a7a2e09ad6344636ad15e31e2a2e402ee0b179f9e0b5e1a7e0d31e48e7a0e05b0e34e1a1e08e41e1ade019ee2a5b0e1a01ee06a2e49a5e47a1a7a1a00d0e0d04e8a3e01e8a0aee00eee2a4e56e8a97fece07a1a7a1a9e01a02ee40fee0d0e0d0e08a8a1e016e005ee47a1a7a1a6e800110e00e3a1100be80cee416ee01e65e00dee42e1a9e06e6de01e8a25df25cf25bfabfeeaa9fe723ef5e6b7722ef224f7215feaea204f0e6b1fef6b2e71eea2e72efe7,0x3e5a2e08a4e84e0615e48a11e02e12e0d5a5a2e1003e5a2e88e41e09e41aee8be000ee40e3a61a61a2e07e14e0d5a5a1a1a4e80e4664e127df3302e88e40e3a5e813ee108ee08a18e002ee41e65a5a660e2b1a5a0e2b2e7007c7c007c7c066775a5a0170015a00d662e067767766446641e5a1e2a2e402ee2b17ff9e2b5e61e09e44e2b3e00e5a0e0da0e5a1e08e41e6de019ee2ada0e601ee06a2e49a5e40e03eda1a3633633000c0c000c0c0330c06631d001300d3303662e06644664463362e31e2a2e402eeda17ef9eda5e61e09e44eda2e02b0e5a4e61e08e41e6de019ee2a2b0e64e005ee46d6d00d0e0d0be8a0dee00dee55e06e8addfece06d6dbe00e66e0d0e0d0e02e18a8a13ee912ee06d6d6e80011000e10]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 1661 [0x27510dad4327f2e51043272c5104327510435a27751042927751043292085104292087510418329208485104329208510432922a08d3d51043278a510432920878510432920879510432920851043292680851e80432920814d51043275194d043276951042927695104329208510429a92751c9043292089851043292085104a8329208d9d51043277510433d3208510433d1832087bc51043208bc51041832085175e043275104329ce75165e04327510434ae27510423d327a9d510432775101b432085101b4183208485101b432085101b4322a088a5101b432086dd5104327510d7e4327ced5104327510c7e4327c3d5104327c9d5104327d93851043208d9751043208d95104320808d95104183208d978510437d97851043208d951043687d95104326808d96951043208d951043a9208d98951043208d95104329908d95951043208d95104329208510443d327d9510443d32085104353d27d95104353d2085104e1d32751b4d0432751047d432738495104320874951043208495104320808495104183208784951043778495104320849510436874951043268086949510432084951043a920889495104320849510432990859495104320849510432920831d510432731d49510432085104362d27495104362d208510422d327a1d510432751013d4327d94910432775b510432085b51041832085b7851043208,0x78951043208895104183208488951043208895104322a088a8951043208788951043778895104320879895104320889510436878951043268088951e80432086989510432088951c9043208988951043208895104a832085ea10432751043ba275104f8e3275e6d10432751087d4327e2e51043271a510432751040b32775104329908510418329908f3d5104327485104329908510432992a088a510432990824d510432751c4d043277851043997785104329908795104329908510439968751043299680851e80432990869510432990851c9043299089851043299085104a8329908e9d51043277595104275951042087485951043208595104322a087859510432087959510432085951043268085951e80432086959510427595104a927985951043208595104a8320851bb043275104329c75104e8e3275f9d1043]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1255) (nx := stop_x_7) (dH stop_P 640 5357 [0xa8a1e109ee802ee18a0cee87e000ee400d11ddddd2e08a7e83e0d17e48a16e04e82e3a35a5a1e08e42e0112e47e83661e08e471d104e81e4d111e48a8a110e01e1d02e1d17008e88e4118a11e07e8d102e11e01a661e0ae42e7440e4a0e70e2a441e8c3661e2a2e46a44664e4d7d1e74e4a0e41e8c1e46e8c44d77d1e2a6e4a1e45e0a0e2a442e13661e2a8e4772e4a443e70e2a44111a1a40e62e2a1e48e0a2e2a4e4a0e41e03fe1e4677d770e43e73e2a5e42e71e40e4a0e74e2a441e02fed71e4661e428ff340e62e2a2e46a44662e4d2e1a0332eaad3300e1a2e01e30e1ad31e2a2e48eda184fdeda63e1a0c0c0e00e1a00e1a11a0e40e1a60e1a5eda772e4334e0da1e028cf3e08e4dada0b0b3e09e40b0b28cf661a60e0b2e6d61e05a5acb02e682e6d5a5a012e601e62e009ee602ee0b183f9e0bdada0b0e73e0ae45a5a8e00b0b1a28cf0d6e08e47dd74e8a0e060e01a001e8a0eee00aee2a8e56e8adefe00ee0dddd5e0d08ee90fee08a8a1e02e11a0e065e005ee4dddd4e01e3a1100110011007e81e00eee20bee018fece01e35e00dee48a03ee08a05ee01e8a2e5a1a1a0e61a1a66181fda1e5a0e0c627af6276f6272f2e632e5a8003a3a112e5a1eda2b4e5a1e1a5a5a1a1a615a5a1a1a41a1e60e1a661e2b180f2b3e5ada5a5a76279f6275f6271f2e6330e07e14e01a661e88e17027bf02e88e4111e0d11e0,0x3e31e2a3e460e46a1e40e13e31e2a2e46e3ecec1e40e0a1e44eec1e14e31e2a2e46a44662e4330e45e5a1e42e0a2e2a7e4a3e31e2a2e46a44662e4661e4d31e43e33e2a4e47efa0e4a1e0a02fe02fe4e42e0ad31e466442e31e2a3e460e46a1e40e1ad33633e2b1e0330a3e1a7c7c01a1a0a0a3303e1a0011a3e01e33e1a6a1a449a1a632e2a2e402ee2b189f9e2b3e33e07e4d1e37e02b2b000e30e0631e08e43e5b1a66d1e61e0330a02e682e60a33012e601e62e007ee602ee5b188f9e5b3e38e03e37e00e5b1a0e36e08e40add0a4e8a0e060e01a08a8a11ee009ee59e06e8a98fece00add0a9e0d4e06e88a8a1e01a0e0612ee91e3a10ee00add0a6e80e00e3a110011ae00fee116ee072b0f2e72a1f1e0a75b5b55fe77291f370e63e7289f7284f6e0a0b1e73a3a111e7440a0a1e5b00776e5b7d2aef72a7f2a0f77da3dadae0fedada54fe0eda66aaaa96fe28bf1b288f0e3f283f1cfe8b660e6cfe0b2aef0e7003a3a11447741eda0b0bd2aefda0e7d72a9f0800ecb10102a6f29ffdd7474d4772e0b30b0bdffe0b0b53fedadda0b0b3663ca68fe28afca287f0e2f282f4efedb660e6cfe0e7d77da3e729ef10177477d5e0a071e2b772b2b52fe771a1a7728ef670e1a5b5b771e2b3e7286f7281f4e0a1e09e413ee001ee40bee18a8a0e17dd3e70e16e46e8290f028df2e0285f00118e4d1d4e84e48a8a0e13e3a8,0xa4e41e9a0fee02e3a003a3a000e3a0e65e005ee4ae32c6f61b2e8b1e60e8b1ddf90feda662c5f68b660e70099333e64330111e3441104e36e74e6431e644e75a5a02e9b665e79b9b1e0a774e0a6e79891e06a6ade91dcf9e83660e00e93e83e90e17e52e31e73e82e0996e305ee9ce5887e31e06a6a8e98e52e30e00e92e84e06e51e35e917ee43e98e11a40e65e90aee41e34e91e81a40e61eee907ee41e903ee41e613ee9de41e99e4d0e4d1e64e90aee41e61e92e644661e1a4e92aee41e901ee46d6701e8002e81bee4c3feae80088000e80e61e009ee46d60a5e00cee11e0114e000ee10011000e10e65e005ee42e30a0a31e0ae3fe5b2e3003a3a115e0a4e5a730a30a30a33e0a2b3e32c2f0e3dada33e2feda1e38003a3a111e30e434eda1a0e32b8f33aaaa32b7f32b5f32b2f2e3da31a1a0b0b333eda5e30330ecb13302c1f3d1e341e32e0b030e0b33e1fe6e0bdada1e32baf33660e3ca32b6f32b4f32b1f2e30b7e35a5a0a0a335a5a33433d8e0a99fe2b3e35b0e0a30a30a30a33e0a1e09e418ee8be000ee40e3a0add0a2e07e16e035a5a3e89e0a00a1e08e40e3a09ee88e111ee88a1ce002ee47e32e08a7e83e0d17e48a11e00e14e08a11e01e3a4e32e02b3f00116e42e03e14e02e34e81e4d3e13e31e08e4111e0d11e03e5a7e80e5a5e10e07e8d5a5a2e1002e5a1e09e45efa33fafa3e2a4efa0e2a7e4a,0x4661e4d330e66e960e46a5e40e2c3e1d4e31e14e3d1e26a7e20e33e12dcf32e22e2c6a1e12c2e34e202fe1e1d5e120e13e7444e72e41e1d71e4661e4d340e64e93e75e96a4465e44e0a6d6d6e8d2e1607ee20dee8d0e1d0e1440e6de21e9aae16d6d8e0d1e00e64e0d0e0d0e02e16a6a15ee910ee01e309ee208fe08fe111a3e201ee12200ee1d1146e16a9e15e3be22e60e31e1a3e27e120e11e31e44e26a11665e1dae66a6604ee24e65e1ae63e205ee122be13e38e90e61e32e13e93e34e92e66a3e4993e44ad4addd0e595500ee91e4a1e46e4ac5fe0e522334220e40e20e41e20e64e96446a6a3e4badbaddd0e1339110e90e10e9116603ee91eba0e1615e6a7e11e0f3e56d60a5e00fee42e02fe0e63e0be4d0e0d0e0110e65e005ee48e31e4c664c1e33c3c5e4c6da664c1b1b1e39333e69330e1b991100e8b1e6441109e33e60e9c0e69c9c6e75a5a09c669c1e30e9b5e61e9b6e0a775e33c3c8b8b0e61dffc4fe4e3aaaa62caf68b0e62c9fdada0e60e700991100e8b1e6441100e61331330e64e33e75a5a2e30e9b0e60e9b3e0a0e74e30e1a1e613663e79b4e0a1e302ee25e01a10e65e21eee12203ee11e62e11a2e317ee29a5e10e9a6e19a9a0bee1be21e607ee2611661e1a00ee2661e103ee60e9ace12205ee1d0e1d4e602ee231ee1be26d6709900990e00e613ee99a4e19a9a16ee11defce06d60a03ee09,0xe81efa05ee09a4e49e9a03fe1e003fe03fe04ee2ad0e0d0e02e03fe5e005ee4633662e736677337366372d7f2d3f701ee9a2e0a66371e7f191f113f0a70a0eef0a56fe4e9a1a33e8b4c4c03074c4c071317035e9a071317032e62fcf32f6f2f5f660e9b2fcf1a32e9b2e7079c9c039c9c3667733717031307366372d6f2d2f70e9b9a9a3e9b6e9a4e9b2e9a2e9b1e0a17031300a0a66371e6f190fc9fe0a70a0edf0a79fe9a9a1e9b1e3cd7e73371e3c72d5f2d1f78b8b2e3c1e8b2e3c2e8b6e0a1e5fe5fec8fe0a70abdfe0a24fe3c3c1e8b0e69bd373d3d131d30e3c2e8bd0a0a2e30e62e32eff661b36632e3f662def366332e3c3e8b668bda662cff36631e4fc7fe60efa9b330e755991141e61e8b411468b0e61edb5e6dd2e66e712e673371e672d4f2d0f766edb2e61edb2e61edb2e66e0a1e3fe4fec6fe0a70abcfe0a23fe661edb9e38b338b8b6e72e2f662ddf3615a5a3e33e9b663e79b4e0a770e0a3e7994e71e27702253e7551e72e51e2f54e0ad71e5661e5d350e61e5d455d1550e6a664e5996333e5dbe32e70e51e6a0e75540e2330221e6a67e31e7ae56d676a6a001e6a02ee00bee51e1fce0d0e0d0e02e6a8e002ee53e33e50e622660222e31e5666e51e31e90e541141e66a6a3e53e7444e78e104fe2e72e25e122e0ad71e1661e1d310e65e26a11664e13e33e930e42e1f37e96efa4e4a0eba0efad31e,0xa11a1a4ae1a4e8b1a1a1e62e712e67337730ff30df762edb1e61edbae62e0aa5fe9bfe117f0a70a8cfe0a38fe4e6309f03ee62e72e2577550e71ebf54e0a2e6a1e599886e0a1a1a50e61e5d455d17e5661e5d71e52e37e73341e2631e6a4e34e5d333e563e32e599880e31e52e72e104fe04fe1e11e0a4e73e2304f070e17e0a1a1a10e62e28e1661e1d71e10e34e90e32eba1e32e97e4a0e31a330e65e96a44664e4661e4d31e40e31e12e3d1e26a3e20e32e22e2c6a12c2c5e303fe1e1d1e122d332e12c2c3e36e20e31e12e72e11a1a40e66eba445e76e0a7e92fff4a4a1e4677d7705e0a9e208fe00ee17e25e08fe4e26e08fe7e1d08ee16a1e1a1d06ee2606ee1be27e65e24e64e1dd55eba442e4a116f5530bf4a308f4a2e98e4a23340e20e60e98e4660e40e21e4dd13391669eba11baba6e11eaf1e530afba307fba2e93e169eba1e16d1a1a309f61a2e73667733736637dd70e61e0dfe0e6d61a1a830703870317130708ee9a3e0a6637a4fe193f115f0a70a0f0f0a37fe17031302e0a2e62edb331a331a1a07830382e7366317031307733736637dd79a9a4edb0e9a6edb9e9a17031303e0a66371e8f9afe114f0a70a0eff0a36fe1e9a1efa00d0e0d04e6a001e6a001e6a09ee09a4e59a9a21ee51efa5e0d2e01aae09a4e4be9ad0e0d0e06a6a000e603ee910ee01efa7e8d0e1d0e11e66aae8d2e11a0eee212e,0x6f3332f66330f32cf6e30e3cda6631df7a7af6fe11af0e8b3e641e30e755991140e8b1e6441147e30dfe2e38e7331f6632ff7335a5a6e30e9b669e0a0e76d676a6a001e6a03ee09a4e59a9a04ee51f0f8e09e6a1a00e68e002ee522d77dd5e7227702251e71e52e0a1eff554e6a3660e3d455d17e57e6ade31e51e6a4e7334833022631e6a7e37e53e31e50e6226601e25e33e5d332e6554e30e541140e6a664e56d6d6e832bf2e1604ee101ee8ae46a0e11a10e65e805ee16d6d9e0329f1e00e6006e26a6a1e01a00e68e01e9a4e402ee9a10ee01e04fe07ee204fe1e104fe04fe03ee12e27e406ee144d77d7d13fe79e232e11e04fe2e15e0a0e72e43661e28e13e31e9d33e432e94e32e4a996a6a1e44e12e34e96a44664e42e16a16a6e302ee23e2c01ee20e2c1e12c2c09ee1be20e43e16a01ee3d1e26a00ee2d31e1330e22e2c6a11e2c4e3ec1e1d7e12244d77d5e90e74e13667eba1e47e4a2e0a3e39e2667e308fe08fe4e122d332e6114e34e26a11664e13e38e90e6d332e61e4d0e3d1e33e97e36a4664e4993e4d4a4ad552e255beba1e44e4a119f55220e40e20e40e244224426699ae4dbabad110e90e10e91133916605eeba1e1ba9e11eef1e56d60a05ee09a4e49a9a9e42eec0e63e09e43e11eec1a00e65e005ee42e73377310f30ef73cae8b2e0af5fee6fe118f0a70abefe0ab0fe1e0a30cf04ee3c666e1,0x663e93e73e96a4461e46e0a347f7341f75e933cf0e4a3e16a7705e0a0e2331e12e08fe2e21e120e13e31e233df060e11e60e13e34e26a11664e1661e1d61e10e40e6d0e3d1e33e93e32e92e66a1e93e43e35e933bf4a4a0e01e6d4665e4a55e21e4a4e211ff3e5346f4a340f1eba8e4a224422442663e96446a6a3e4660e40e21e413391669e91eba1615e6a3e1f9fe5e5345fba33ffba0e93e169eba1e162e1ad332eaad33d0e6aaaaddaa04ee8b661a1a2e61a1a661a1a661a1a661a1a5e67a7a33297f2e7a1f5f199f11ef7aaa7a0f6f7a57fe1e611e60e1a661a60edb2e6d1e6d331c02e682e6d33d12e602e61cdd1cdbdb2e9a8e66edb2e62edb7a33296f12e603e7a1f4fe7fe11df7a1c7a0f5f7ab1fe661edb1efa4e6a0e01e61a001e6a001e6a04ee02cee51efa5e0d4e0d0cee96a6a1e02e11a00e602ee910ee01efa4e81e90e16a0e11e61aae8d2e1d03ee22e9a9e115ee81efa5e00dee48c1e08c8c00ee05e8c1e11a00e65e005ee4633af1e6338f3306fe1e632ef33327f1e606fe321f31ff06fe01ee67a33295f2e7af8fe197f11cf7a06fe7a0f4f7a0a4f1e61a60e0dfe3e680e600e600e618e600e610e61a1a3e60e9b3e1a337f33aa2e1a1e60e1a32df33326f2e1a1e61a1aaaaa320f31efaa61e9b9e6de9a7a33294f2e1a1e61a1a7a7af7fe9cfe11bf7aaa7a0f3f7a0a3f1e633d1e61a3e3339f661b33,0x1e3354f3350f331e3c2efa668b7a7a1f8f120f61e8b3c0e61a0efa6fa6fa6fa60efadada0e60e755991141e61e8b4114db6e35e7335a5a3e31e9b663e79b2e0a772e0a1a0e6344f660e1a1e61e9b3e7fa6fa4e0ad1e70e253e750e751f7f5e5349f7343f70e6a1e599226e0a3660e3d455d1550e6a664e59e6a4e35e7334221e6a66e30e75e56a6a4e31e799220e31e50e62e22e355662e53e30e6a1e599220e60e53e30e541141e66a6a3e5661e5d61e59e204fe6e29e122ae12e04fe4e26e04fe11ee16a6a0e17d13fe3e73e13e04fe0e22e1772e1348f7342f2e733ef070e17e0a3664e26a11663e14e46a6a1e132e93e34eba3efa1eba8e4a12e35e960e46a3e40e10fee26a10e2c6e201ee122ce13e2c4e24e2c4e17e3d1e26a8e2330e22e2c6a0e13e2c2e28c1e1d3e120e145e34e20e31e10e71e13]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 := dS 1600 [0x2087969510432086951e8043208510dc432769510dc432080dd51043275104323b7695104323b0860e51043275104b0d327695f6d0432758b043266958b0432776d510432770a510432080a51041832080a78510432080a51043268080a695143270a695104270a69510432085104352d270a5104352d208ccd510432751043272d70a51043272d08bed510432751043a927510402d32751c904327b6d51043277ed51043274b51043274b51043a92085104328de751043c0d2751043c0da9208751043a92085104183a92084851043a920851043a922a0800d51043278a5104a9278a51043a92085104a97b277951043a920851e8043a9208695143a9270a5104a927c6d51043273851c904320851c9043208087851c904320851c90432680851c943a92751c904a92751c9043a920870d510432770d51c90432084dd51043275104321c751c904321c085106e043276951043276951c90427510440d3270a51043270a51c94327d5d51043273898510432087985104320898510432080898510418320898485103275104d7d327dcd51043275104328cd795d5104327510498e3274ed510432751043b9e273fd5104327b2d5104327385104a8320875104a832085104a83208085104a818320881d5104327bdd51043275104327de7510432d327fed5104327eed510432751043abe27510459e32798510a8327c2d5104327,0xd2d5104327ca5104327ca510432680851042b32751042b3268083851043268087510432680851043268080851041832680809510326095103268709510432751041d32687485104368748510432680851043682a7510432682a088a5104326808510437b2680878514326877951043687795104326808e9504326e950432687590d043268780d104326874a1043264a104326874a51043273851e8043208751e804320851e80432080851e80418320851e843268751e804368751e8043268087851043277851e804377851e804320810d510432710d51e804320851043e0d2751e8043e0d208510442d3277951043277951e84327c5d5104327386951043208695104320808486951043208695104322a088a695104276951047b2769510437b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1255) (nx := stop_x_7) (dH stop_P 853 4985 [0x40e062e21a2e3368f7e2d12ee29a4e26a04ee28a4e8d0aee87dd701ee018ee51e21a0e063e0cc02ee41e3d0e2d1e1a25ee26a0e29a221aee81e601ee019ee5d0e0d1e60e004ee466d0e6d4e62aee217ee81e301ee019ee5d0e0d1e1a0e004ee4dddd00eee212ee3a0055005500555e0bcbc06ee437ef37df378f36ff7337366335cf1e6b35cf6b6b6fa6fa0a89fe0a358f1fef6beafe6b6b7b36ffca378f9930060039960e6b991144baba44110dd377f36ef36af33366f366335bf1e1b35bf1b1b30ef2d1f68b68bda88feda357f1fdf1be9fe1b1bca377f7b36ef99d00300d9930e1b0e9d0e1d44baba44110377f1b378f6bdd371f370f0d06696609d9369f33365f36631eca35afca10100eca35afcacaddba4ba1d430df2d0f6fa6fa10100b3ffe0b356f1fcfcae8fecaca36ff36efdd6bd1bd73373660e1a095a905a01a1a91e7b359f7b10100e7359f7b7bba1d4ddba469b69b10100a5ffe0a355f1fbf7b9dfe7b7b7dd75e016ee11fafbe01e91a0e063e0eb02ee11e311ee905ee3a8e11a0e9607ee98e3a0e962e01a2e3d0bee09a4e16a02ee18a4e0d08ee07dd70e01a0e9629ee90bee3aa6fece3a1e3de019ee5d0e0d1e1a5e06a2e19aae11e60fee90dee3ad0e6d1e606ee98e3a00d0e0d4e606ee029ee51e3d0e9d1e1a26ee918ee3adddd001ee91fee46ade0dddd5e00cee11e005ee80011001100115e005ee4,0xee0d0e1a4e005ee40e0631a1a631a331a331a1a0099009900900905a5a913b7f001300d0330035a5a2e09ad6344636ad4434bf33322f2e35e90e3a003a3a003a0330035a5a006afe0125f06e45e39e00e303b3f0e34e1a4e0d38e4ae01e303ee0d0e1a0eee96a0e49a4410ee01e3be2603ee10fee8d0e1d1e1aae26a2e19aae11aee912ee86aae1ad1ad1a099000e90e200993e00eee919ee51fffce01e69e0601ee40dee0d0e0d1e64e005ee41e61e06e1abe409ee0ce66a8e0d1ad1a5e005ee4ae3a1e001ee3a003a3a003a3a003a3a5e005ee43aaf3a9f3a3f399f394f0e6b35cf0e6b124f6b0cfe733736636b35cf0e06fe66fa382f0a0a35fe7b399fca3a3f0e6b9911444a4a44110e03226223006dd3a2f398f393f0e1b35bf1b310f2d5f1b1b123f1b0bfe390f3338cf36631b35bf0e4c668b381fdada4dfeca3a2f7b398f0e1b0e0d0e9d0e2d444a4a44110e0d22322d0033a2f1b3a3f6bdd39bf39af0d3eca392fca1010caca35afcadd4a44a4d430ff2d4f1010caca122fca09fe2d26606620d038ff3338bf3663ca35af0e1c66fa380f0b0b75fe399f398fdd6bd1bd391f1e7b220107b7b359f74a4d4dd4a110107b7b121f7b0efe73373660e1a205a025a21a1a07b359f0e9c669b37ff0a0a4cfedddd7e00aee5220bee038ef07ee0368f1e07dd70e01a0e2629ee21aee81e3002ee91aee51e21a0e061e004ee,0xa6626cf1208f812df886e10e5a2e1d7e5a01ee20e68e19e81e5a63e5a3ccf661b1a633661a1a3e6da663c5f61a44fe12cf66d1e5a20099111e5a441103e5a4e6d1e5a3cbf6671a605a5a0e1a660e1a5a5a04e611a2e60a663c4f61a1a5a5a043fecafe2d270025e06a6e2006e23e0205f3e8d202e21e01a660e0d005e22e02e23e0d7e5a2e000ee20e5a8e29e06d6d04e2ae012ee512afae80022000e20e68e002ee510ee211ee021e08e25e0233d61a61a3e01e63e20e06e27e0d5a5a01e90e04e22e0ae66a663e05e29e002ee217ee83e5a4e20e00e18e97e8d2e5a1e08e41d177e02e1002e2d101a6601ee9ce07e60cee20fee86a102ee1a0eee211ee06a13e000ee46d6d5e00cee14e03e800ee10011000e10e65e005ee42e30e63e3733b0f33e6204f129f33acf0a3e30099110d4e31105e30662266030e6d5e3ca33aff366d1e645e61660a7fe128f33abf0b30e0110e011703b7f019e98e03664e2d06e13e3001e94e22e01e2d4e34e0d1ae40e3abe05e61e0332e25e1ad66e1a02ee6113306e7a202f0127f06e400ee27e0d10eee90dee0133d61a61a006e23301e15e03b9f5a5a0d11a1a05ee902ee031a331a1a077077090770330030d2e034cf33323f2e35e93a3a03300a0a03a00fafe0126f06e42e1a63631a1a991e01e917131e463631e41e3a00331e00e3000e31e1a9e95e04e35e03b8f335e41e30bee90d,0x2e28e43bff103e5a001e93e20e5a112e0615e43a3a7e03c0f3e5a2e28e41e60332ce6113302e7a20df0131f02e404ee1a02ee63bdf1a66de21aee89e000ee43bcf10061a61a2e233011ce98e0d5a5a1a1a4e20e4664e13def3302e28e43baf101e65a5a65a5a661a5a661a7077077009900990667705a5a00170015a00d662e067767766446641e5a5e93a3a00a0a003a3a003a3a00a0a660020cf0130f06e45e69e066e46e00e5a0e03adf0e5a1e08e41e60bee90dee03adf0e6ae06a2e49aae42e61a3661a363363300990099009009066913ddf001300d033003662e06644664463362e35e90e3a003a3a003a033003660020bf012ff06e45e69e066e45e03aef0e5a4e61e08e41e60bee90dee03aef0e64e005ee4113d3f0e13d6f4e608ee23e607ee117ee86d6d09900990e00e66e90dee019ee520afce01e39e02e1a3e03b3f0e03b8f1e1a11ee910ee06d6d5e013ee404ee3a003a3a000e3a0e65e005ee41e60bee20dee83d6f0e64e205ee16336333d0f3323660e23113c7f16631e21e3311f662d8f61e23e133299f16631209f812ef888e11a31e61a322030d2203c7f1e103111e6110d1e1031e14e5a7e20e64e17e8d3e5a1e2ae13d3f5e6d4e26a09ee29a4e16a04ee18a4e1d08ee81e65a5a65a5a661a5a661a2e7072207223caf660e25a1171105a11071663bbf0e22e766116641e5a6e21e0a1100a1100a0,0x37e06e25e0d332e0224e34e250e23e6f23e8de21eee8ae07e29e06a1e1a6e009ee213ee8004ee2033aa61a6aaaa1e1a1eaa3e0ae27e03f2f5a5a21e94e25220e63e80e21e05e22e02e34e21e43e5f3e13e31e08e43c6f330e033002e13669e96e0713edf104e23c8f011e43e4f4e131a331a2e732d3e1a63631a1a2207031e2311713dff133e20311074e32e26311633e12e0a27ef131fcfe8137f1e80311075e133223e32e233ae16e80e31e1a2e23b1f30e13e9f0e13e3f4e11e30dee20dee83b1f2e1a6a2e2d5e26a2e19a2e1d2e18a5e1631a1a631a331a331a1a0d220322d33235a5a0e2031103edf11311d15a5a31e263116342e3312f332d9f31e24e103110d13329cf15a5a31fbfe8136f885e15e38e2336e15e83b2f0e34e1a4e23e8f0e13e2f4e11e30bee20dee83b2f0e1aae26a2e19aae1d1ad1a022000e20e90022001e20008ee220ee5135f9e01e3be21a03ee10fee8d0e1d1e1aae29a8e161a61ad2d21a6622d1d1661a1e28e9a3e12bff129bf1661a1210f8134f885e11e3be2603ee10fee8d0e1d1e1aae26a8e1d1ad1a5e00cee11e0111e001ee80011001100115e005ee462e1a1e620ffccfe3e5a1b63dcfaaaa2e63dafdada2e5a20099111e5a441103d1f4e5a1e1a5a5a0e1a61a1a5a5a1a1a41a1e6115a5a020efcbfe3e5a3d2f5a5a763dbfaaaa2e63d9f0a0a60e01e15e96e01a661e28e1703ddf,0x91fe0b3f7f0b4efe0e7d772afe5e740cf1070d710e71a1a77401f671a1a770773d6f7703e7377477d7e0a772e0a006e3d0e2d2e705a5a2dddd0e135a5a020e022d0e1d5e36e9d0e1d02e0a5a5a00219f0cefe06e408ee2d1be008ee10dee800d11ddddd001e97e20e0115a5a2e0d101135a5a4e0d100ee40e3a03ee07dd77e23faf07ee106ee89e41a0e165e205ee11aee912ee86a07e17dd73e01e1402f03fef2e03faf6e48e0d1d2e23f9f7e1d2e1a03390e1a01a1a402f330301a1a3e01e30e1a2e4f35e93a3a330301a1a0e0218f013bf06e43b2f0e1a60e1a2e91e00e90e1a11a0e40e1a631e40e3a0e1a770e0330e0d1e03fdfbe96e072afe29fe17e0603fdf5e4661a0e63d6f2e6d61e05a5a902e69902e63fef5a5a012e602e63e008ee63a3a5a5a012e602e60e0217f013af06e41dd0e76e05a5a4e0d01a3fdf0d04ee9ae07dd70e20099009900990012ee919ee5216fce01e35e03faf07ee905ee08e11a0e065e005ee41e35e0d03ee90dee0d7e06a8e00add0a5e005ee46e3a1e005ee3a0e00e13a3a003a3a5e005ee41a2e30e6330e63215f139f3e3733ebf3660dfe332e63e1f0a0a3e300991102e31103c2f4e31e1a06623616606633d1e611e6166063214fcdfe3c3f5e3ca33eaf366db332e63e0f0b0b325e04e200a8fe1e0723eef2006a22002e250e23e7f23e80eaa660e0d006e23e81e0d21e03e3000e,0x2e22eeb0fee202ee821ffde86e0d007e27e0d22ddddd004eeb0e03e23e00eeb449f1e253e26c6c7e021ef1e02e935a5a0e0d005e26e01eeb6e305e29e00eee215ee83e91eeb01ee31e02eeb0e06e2d02e20e04e2448f1e253e23e6c9e03e3006eeb001e24e0447f1e251e26c6c7e0d332e2004e30e0d005e27e03e2d9e5a002eeb3e02e20e5a3e2d3e061e255e26c6cbe013faf6e30fee20dee86a0e13f9f28ee20fee8ebeb7e000ee45e3007e93faf1e13e0446f17e43a3a9e00e32e03f9f7e46d6dd2d2d6622446f140af1663bef2e82c0f129df16626ef121df813ff3e803ee9a1d162e1d2e3d4e2d03ee2416f9e243cf4e1431f06ee86a08ee10e4d2e1d2e3d4e26a03ee2415f9e29a06ee143bf4e1430f0aee80e3ad2e1d2e3d4e28a03ee2414f9e2d4e1d04ee118fe0aee8dddd0202020220101012e034ef1328f1315f12e6f1e23e10101010021cf0d06e40e0d2e1d2e3d4e2d03ee2413f9e2d4e1d04ee18a0aee8dddd5e00cee10011001100115e002ee40e3a11001100115e005ee4742af2e740ff77403f370e63e733e74e0a29fe1e70e977d1300771773b2f7707e0a7d426f7407f3340ef2cfe407f366aaaa38cf3fcf1b337768b68b21bf13efda3f8fda1cfe29fe426f0e70099110ddd47744110426f2afe0e7d741ff02022010406f3340dfddd2bfe406f3663ca38bf3fbfca33dd7474d4776fa6fa101021af,0xa226f8d2fe885e11a0e63adf0e61e20e600e6060e18e6060e10e6331e12e3460f1e245af3e20e32e261e1442f1e143ff1e1435f3e81a3e33e29e10e1a46df3360e1a3b8f3e1a456f3323e1a2201a0e233410f0e1a11e1a01a10e1a1e21e33e1a11632e23e1332a2f3e1a01a11a1aaaaa225f8146f885e10e31e11e365e345ff1e2459f7e20e36e2445f1e1441f5e143ef1e1434f7e83e346ff1e3467f345ef336b37455f3770e340ff7761e30dfe1e35b30a3343af342ff32a1f224f145fd4e300991102e311033d1e31a33d1e3466f345df331b31b454f332cfe0e340ef05fe05fe44bf1e38b3e3da3da33439f342ef32a0ffffed1fe3adf3313313303e32002d030e12e3441101330331333b8f5e361e3d1e346af330332465f345cf33ca3ca453f313133d3032bfe0e340df07fe07fed1e313361e3db3e313300b30b33438f342df329fffefed0fe5e3d33d3e3464f345bf337b37452f335a5a2770e340cf15a5a07744af1e39b2e3133d0e32b30a33437f342cf329ef15a5a0fdfecffedddd1010101034ff132af1316f12e7f3e101010104e1220202020eb00d4e2d00d1e0d2e1d2e34e141cf3e1444f4e1440f00ee143df4e1433f04ee16a0cee2dddd022002200220000ee21eeb0eee5220f0e0140f9e02e90eeb2200228e0ebce28a2e021cf0e00e9d2e1d2e3368f03ee241bf9e2443f4e16a04ee18a4e1432f0aee8,0xdddd5e00fee402ee3a5e13a3a003a3a003a3a5e005ee46470f1e6457f3320e62233411f12e61e28e63e1332a3f2e7]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 := dS 1447 [0x7385104183208751043277510418275104338d27510418338d20871d510432771d510418320851043d0d275104183d0d2089b504183275043b826504183b8275104183b820893d510432793d5104183208384851043208748510432084851043208084851041832085107c4327485107c4320851043fc274851043fc20851394326513904327485139432751584326510584327485158432786d510432775d510432775d5104322a08510408d327510408d322a08385104322a0875104322a085104322a0808510418322a0848510322a7e5d510432751d4d04327d6d5104327388a510432088a51043208085104b7d3278a5104b7d3208ecd510432751043282d78a51043282d089fd51043275184d04327510f4d432796d51043275ed510432773d510432773d510437b2085104329de7510435cd27510435cd7b2087510437b20851041837b2088a51037b27b0e510432751aad0432704e510432738785104320877851043208785104320808785104183208487851043748785104320878510432a7785104322a088a785104320878510437b20851cb043277851cb043208510430c2778510430c208510412d32766d5104327793851043208797510432087951043208087951041832087978514327797851043779785104320851043268751048c3277951048c32085104350d27795104350d2085104ec32751e804327,0x51045bd3273851045bd320851e2d043273851e2d043208510f2d432738510f2d43208a6d510432738a6d510432087385104277385104377385104320851043208751041832751046a327751046a320851fa04327751fa043208510f943277510f943208751b1d0432085c510432775c51043208385104208775104308775104320808aa5104327aa5104320808da5104327da510432080851eb0432751eb043208088850432688504320875b90432087cc5104327cc510432080851041820875104183087510418320808385104327385104183]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1255) (nx := stop_x_7) (dH stop_P 1142 5065 [0x2cfe2bfe0e75e25a00ee15e8404f11a48ef1d6e28e17dd70e9002200220022000cee220ee563fe9e00add0a5e00cee11e005ee80e00e3a1100115e005ee42e3482f30e722efd4fe2e300991102e3114e5a73479f772e3475f0a0a3469f4e3481f330ffe0ffe3322dfd3fe1e32000e933d12e344110e31a0e347bf33aaaa3478f32afe2e3474fdada31330333d3f3307e30332d31330303480f3310fe10fed1e341e3133022cf14cf3b1f3303313301e347ef33660e3ca3477f329fe2e3473f0b0b7e35a5a3347ff0e35a5a0773433d1e35a5a022bf62fe3e3471f3373476f772e3472f0a0a1e32e705a5a5e32e22e0a5a5a0022af061fe05e435a5a190e298e11e31e06e441afdddde218ee89e000ee4412f100dddd3e20e0115a5a9e9ae035a5a1e2ae147df047af1e08e440bf11e062e11a2e3368f14eeb03ee23f9f9e29a4e16a04ee18a4e118fe0aee80e1ad3360e1a3b1f0e1a1e03390e1a01e1a9900e1ad330303e1a0011a3e01e30e1a2e9f1e1a6a1a449a1a636e93a3a330303e1a003a3a0e0229f0149f06e43e34e03300ee9d0e35e03000e30e0631e08e4663d3f0e61a66d1e61e033902e69902e6d33012e602e63e008ee63a3a33012e602e60e0228f0148f06e43e34e05a5a00ee95e0331a0e36e08e4dddd1ecc0e20099002e909ee00ecc7e019ee5227fce072afe29fe79e03f9f3e04e21a0e0612ee910ee0,0xe01100110e00e65e205ee16aa6aa8e044cf1e00e66e0d0e0d0e02e26a6a13ee912ee06aa6aa5e013ee402ee500550e0ae8a05ee44abf74aaf2e7482f2e0a2e7492f370e63e738e0a2bfe2e7d030e17e0a1770773b3f77177d7d4a7f749df498f3481f3407f350f32cf772c2f2a7f234f153f2afe407f366aaaa36af48df1b0efa668b48bfdada0e3f2bfe4a7f0e7009911447744110425fdd4a7f2cfe0e7d4a1f74a0f020249cf497f10103480f3406fdd7171d113fe13fe0e0a0102c1f2a6f233f92fe429fdd29fe406f3663ca369f48cfca0efa66fa48af0b0b0e2f77d7d772cfe5e747ff0e7d701711e7177d5e0a2e71a1a77490f671a1a771773aef7713e736e0a01ee2ae0232f11ee8ae07e29e06a20e07dd773e04e25e0a231f3e0491f248ff26a223e08e0ad0d0e0d000e17e0a3e96a26e00dee210ee006ee20e70077dd70e01e73e0ae27e02e935a5a7e22e80e21e04e23e03667e22e870d770e05e23e81e0d22e0d00e72e02200ce27e0d022e01e21a667e22e8d2e1ad331eaa2233405f0e1a11a1a1e23b3f0e1a60e1a1e20e1a00e1a01a0e11a1a2e30e1a2ebf36e21a1a11630e1332a5f0e1aaaaa230f8d5fe5e801a10e1a1e1772232e172cfe2bfe001ee25e8405f1e148ef6e2648ef6e1661a0e63aef2e6d1e6d5a5a202e621e6225a5a404f12e60612e61e204ee63e15a5a2a4f12e603e7a22ff864fe885e1,0x12ee910ee07dd706e8a0fee402ee6c9e8a5500555e005ee41a1a2e60e366b6b3e3664b9f34b5f2e34b3f0a0a2e30e6b992202e3880ca7e33eca33266036d1e651e68660caca6b5e3664b8f34b4f2e34b2f0b0b331a332e1a1e6b6302ee6b77330303c9f01700133e05e363556313e7535503300a0a050550055001e6b2e02e2a4e31e6bae0ae50e32e1aca33e06e51e3de019ee5ca0e1a7e002ee50e0632eca331a331a1a01eeca1d001300496f33035a5a2e09ad6355636ad15e32e50530e500550050330035a5a01eca2e02e2a5e34eca6e0d3be56b0e34e1a3e06e51e3de019ee56b0e1a2e0d2e0d2e06a2e59aae5d1ad1a8e044ef001aae0d0e0d0e06a6a1e0115ee912ee0d1ad1a6e200110e00e911ae02e11e00fee213ee0d1ad1a01ee008ee51e0de500550e0ae8a05ee41e6de019ee57b0e62e0d2e0d003ee56336337e1b494f3303662e04e32e50565533036601e1b2e05e2a1a3be1b00131d00551e61e2a1e54e0aeaa4e09e57b3e5a5e05e501b5e60eee09a4e66a20ee51e65a5a660e7b1a5a04ee7b775a5a0170015a0aaaa661e02e766556612e5a2e75601e0a55005500a0a6601e7b2e02e2a00e5a2e01b04eeaa8e001ee51e5a669eaa66aaaa4e6da660eaa667b4eaa99221e5a2a2a8809e5a1bceaa66aaaa625a5a02e651a1e6aaaa66aaaa5a5a0eaa7e6ce017ee56a6a00ee1a6aa6aa7e0111e001ee210e,0x1eca2e02e2a1b1bca2e75a00ee09e5239f001eca1a4ecf0d5e04def0e04cff07e5dddd8ecc458f451f0d0d2e0353f4335f431cf42f2f5e95505050502ecc6e4dddd5e0499f1e0458f451f1e03f5f0e03cef0e0becc2e21a0e0616ee914ee07dd7cc08ee009ee5238fbe01e9d0e0d3e0eb001ee5dddd6eeb0ebeb10100463f1eeb352f1334f131bf12f1f1e23e101010100237feb19ef2eebd0e0d2e1dddd4e02e90eeb1100112e0368f6e20011001100114e02eeb19ee1236f4e08a4e0dce07dd7eb08ee009ee5235fde01e2d0e0d3e0cc001ee50add0a01ee004ee51e009ee8a5500555e005ee434cbf1e66e6b773300e62e0ce6553301e61e6b2e02e2a1a30e6b3e65e6b00e616e61e2a0e50e6333e05e76e07e51a3e37e05e50e1a4c9f33630e7b3e1a00ee7b773303e1a0011a2e02e73e1a6a1a559a1a61a1a3e753553303e1a0010e1a1e7b2e02e2a0e31e01e364e33e700ee05e5d39e53e34caf336e7337732e7330e77b2e31e7992202e388033d1e31a33d2e31b30e1b4c6f334c4f498f6e3da334c2f5e1b03323e30e1b0e0399221e32a2a8800334eca5e361e3d3e3033eca3ca30eca23304c5f334c3f497f3d1e355e383300b334c1fcaca7e36b2e39e73377335a5a5e3533d1e733775a5a0e76a6a6e3de014ee53e6a03ee07dd77e005ee20cee01e900110011005e205ee17dd70ae9450f8e04e26a6a1e01a0e06,0x61a00fe241f1a3f155f00fe01fe00fe0f8f00fe7afe1e31e1ad6e61e9bd0e1a5e73e1a01fe7d1a1a77337d33d3e1ad1ad1a1a77395f36bf75e0a3e1a4f9f1a00fe1a1a77240fecfe154f0a70a0f7f0a58febe30e9b3c3c6e7d33d35a5a2e35e62e9b4e7fa3fa4e0a772e0a1e5a5e00bee42b1e02b2b4e000ee2b0e02e2b5e005ee42e5a1e1a5a5a1a1a5a5a1a1a40a0ad4e5a1e2b0e1a1a1f0a5e5a1e7c5a0a70a5a0a5a3e0a4f8f74f7f4e7455f394f723ef72e0a4eef370e61e74ebf4e5f774ddf4d7f9e0aca70e6b007799225e0a00776e6bd7d4f5f71b1b31b49df454f393f1b354f336f7723df1b1a0f2e1b660e34eaf4e4f4e1f36af4dcf4d6f4d2f38cf8b338b4cefdada96feca4f5f770e1b992299772a2a880cacad4f5f1b0e7d74f0f3eca3ca202049cf453f392fcadd7275d20e0a08023cfcaebfecaca1bd1bcaca3660e34e9f4e3f4e0f369f4dbf4d5f4d1f38bffa33fa4cdf0b0b68fe0e7d771b1e72e7b01e7452f2020391f1e7577d4e0a23bf72e0a1a1a774edf670e1a6b6b771e7b1e74e8f4e2f774daf4d4f7e0ad2e1abe1b63e1a5e1b49bf3300e1a2e01a1a0011a1a2e30e1a2f3f32e51a1a5561a1a335355330301e1a1e1b1e500552e02e2a773002e1bcacabe05e523af5e0aa1e04ecf2e064ecf04dff0e04d0f07e5661a60eca2e6d1e601eeca49af5a5a012e601e62e008ee6555a5a012e602e600,0x3d3374f0f33aa366335a5a3d33d4a0f3341ff366335a5a3d1e39b8e3db32e60a33d7a332a9f366335a5a3247fd6fe50af3e64e6b773371e61e6bde65e5b6b6b9e5b1a2e65e6b00e618e65e5b01ee1a77399f36ff73e1ade62e0aa9fe41fe94fe0a70a40fe0a19fe4e62b2b01ee61a1a1e650af37e733775a5a3e30dfe3667e0a0e7509f32e73636e0a50af3e1a5e1b2cfe332afe1e1a1e1b01ee8b5eda1b1b9eda62e1a5e1b00e1a10e1a5e8b5edad1a7e73370e1a77398f36ef2e71e1a501f1a3c4e7fa3fa6e0a245f9efe27fe0a70a60fe0a59fe1e0ad1a1a6a02ee1a002e7b1e5a7b7b0e00e7b001e7b2e01e7b00ee029ee5be5a23e5a3e1a0e7b0e75a5a775a5a3e7577500f1e75a5a775a5a0e71e5a5e049ff2e01a02ee90dee03aef0e010e01a0e015e005ee42e5a1e1a5a5a9772e1a5a0e1a771a45a5a4fdf5a5a1a1a5a5a0244f93fe5e5a15a5a75ad772e5ad0a0a5a1100e13d6f2e5a02e11a04ee241ef5e11a06ee215ee8be5a01e5ad5a5a71a5a5a2774e1a5a0e1a772e5a15a5a4fcf0e5a0a5a5ad15a5a1a243f157f1e1ad1a1a0dfe2e1a1e73e1a9c9c51a1a773373e1a41a11a1a77397f36df71e0a3e1a41a11a1a77242fedfe156f0a70a0f9f0a7bfe5e39a1abe9b1e9a6501f1ad61a1e64eff01fe4c7f01fe1e9a1a661a49ef486f468f41df1e9a1a661a01fe396f36cf01fe00fe2c3f00fe2a8f1e9a1a6,0xcf1e6d0b0ba0fe6529f650ef6e2488f2e1601ee10dee800e13b1f0e1010e65e205ee16d1e6516f6d6623e6524f1e5a51ff1e611e616651cf24ff162f06524f29fe332bfe1e6ca376fdca3e6d0b0b8dfe6525f650df8e046cf0e00e63e010e03b8f0e0100e612ee910ee06d1e6515f60669524f3e61e5a16d2bfe3329fe1e6ca39cfdca6651ef1e645e63a66024ef161f0bd0b25fe6521f650cf4f4f5c4c8f5c4c0f665c4a6f487f46bf422f3f6f663c1f5c3a0f374f5cfc2c4ffc2adffc66270f5c24df1adf160ffc5cfc102ffcb2fe03ee9a6d5e6514f66d2e65c5c4f3f335c1e6d2e6d64a5f33421f1e65c39ff373f5cfc2e651bf7a7a332acf2e7a24cf1acfd8fe7a5c7a101f7a7dfe6a09ee68b5e6513f6652e61c1c4f2f331c1e612e6464a4f33420f1e61c39ef372f1c9a04ee612e647a7a332abf2e7a24bf1abfd7fe7a1c7a100f7a7cfe2e651df650bf5e00dee42e0b0e6ae03e0b0e03e0b0e65e005ee46d1e6512f6066cbd660d1e642e7a3e61e5a1aaf0b0b1ffe1e0b30b0b2e7aa0fe7aca7a8dfe7a25fe3e60e1addd30e6d336e7d33d4a1f7346af3775a5a7739bf371f7d0e3d330afe330afe366504f3503f502f64e7fa3fa0a33d6e0a249feefe15df0a70a0fdf0a5bfe1e0a0e6d61e1a1e66eaa1e61a0e62e1aaaaa39af370faa5e63e1ade64e1aaaaaaafe9ffe95fe7aaa7a0fcf7a5afe1e6331e61e1ad3e,0x259f1ba2fe1b1b531f0e1a1e1b3e1a01a53bf051a539f2a2a550d1a530f1a8e046ef001a8e010e03adf0e01a0e0114ee912ee0d0e1a1e33a7f37af2cfe332afe0e1aaaaa3a5fd1b0e1a2f9ffafa68b68b258f168fc2fe7ffedadda3afe530f0e1a9001e1a53af0e1a153af1a44a4a443a3a0d1a52ff1a7e23d3f0e100e100e11a7e2489f5e11a14ee210ee8d0e1a2cfe332afe0e1aaaaad37bf1b1e33a6f379f0e1a2f8f68b60efa257f167fda106fdadc1fe7efe52ff0e1a21ad2053af1ad3e1a11a538f1532f111a5e30e1a8b8b1e6fa61b6fa6fafa3c3c2efa660efa256f166fda66fa60efa0e73dbaba3d31e8b3e1a4a0a0a3d1a52ef1a5e00dee42eda6e0ae4dada0e06eda5e005ee4d1e1a2f7f1e31b2fdada5dfefafada62edaaaaa42fed1bd106fd3afe8b660efa52ef0e1a0c001a01ad444a4a41eda0e1a0eda650af1e62e71e6733773a3f378f705ee62e0aabfe69fe67fe0a70ac0fe0a26fe1e66a0e6509f15ee6aaaa3a2f377faa03ee66e7a253fa1fe66fe7aaa7abffe7a39fe1e6caca04ee1a50af1e61e1a52df661b4f5f33aa529f66525f4a7f33426f521f1e68b5e6da6651df7a332aef252f65fe509f33ca3d3d3d2e3d0b0b3652df650ffcaca001eca00ee009ee5251fbe01c1c0e03eca0e68e002ee56d1e6517f3e6caca1e5a528f6603a1fca520f1e651e65660250fca28fe3eca3caca3e6d376fd39,0x1e3005e6b1e62004e6b05ee02cee5de30e7335e7330e71e31e6b2e6336302e35501e35e04acf3e00e65e03b3f0e010e0100e614ee910ee05e3775e373d35e6260f16df3d0a3e3000e6330e614e33a3a01e37e200e13b2f0e11e60ae242bf11608ee29a4e16a5e10eee8ae3d371e3774e60dfe1e325ff16cf0a33d2e363200e32e63e31161e35e00bee45b3e00e600ee2a3e5b0e05b5b0e65e005ee45e3effe4e0a2e7a30a30a30a32e63e30060632e61e5b0e60e5b4f8f774caf774abf7346ff3773aaf37ef7e7fa6fa11fe0a0a11fe0e0a25df1b5fdafe0a70a8ffe0a81fe1e0a1a1a2e7363663c63c2e0a1e673544f3542f353ef2e3536f0a0a351afdd31a0e60e1a1e6aaaa3a9f37dfaa9e61a0e60e7a25cf1b4fd9fe7aaa7a8efe7a80fe06ee602ee1a511f61a1a661e1a4f7f33aa36634aaf3342af3666e37a332b0f366325bf169f2e363636362e3dada0e60e73545f3543f353ff2e3537f0a0a3510f331a1a5e6509f66deca12e6062bfe3329fe1e61eca9a60beedbde0bcaca9e0b1e1a509f0e62e1ace7b773373e1a01a10e1a1e7bbe9b9a1a9e9bde2b7b7b9e2bd1a531f1a0e1b0e020e05e1b2e01e1b08ee01bee525afce0d0e1a1b331eaa0e32eaa3a5f37bfaa3a8faaaa2faf68b6fafaaaaa42fedaaa]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 586 = stop_d_8.length := by decide +kernel
def stop_d_9 := dS 312 [0x385104327751043275104320875104183274851043275104322a78a5104327510437b2778510432779510432751043268751e8043276951043270a510432751043a92751c9043279851043275104a8327895104327510432997595104327510432927510433d327bc51043275101b4327d951043274951043275b51043279a510432761043266510432710428326d8510432719510432721d5104327]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 586) (nx := stop_x_8) (dH stop_P 101 2880 [0xd0f4f0dd0e1f08a8a1ffe0d08a8ad018fe0d017fe06a49a09a46a03b8dfe3bdddd08a08a08a08add0dd0d0d2e0d4d4d4d1e2a2e43b3b8dfe6e3bb2fe5e3b4afe5e3bdd8cfe0dd0def08a8a5cfe0d08a8ad01cfe0d031fe06a49a09a46a03bd3b6d6d08a08a0668ad0d0dd0d62e064640e61e2a2e46e3bb9fe3b3b7dfe9e3bddd0ddd02e8a25fe0d08a8ad077fe0d0074f06a49a09a46a03bb9fe3bd1ad1a08a08a08a08ad0d0d1a0dd2e0d4d41a4d1e2a2e43e3bb9fe2e3b7cfe9e3bddd0ddd02e8a5bfe0d08a8ad0aefe0d048fe06a49a09a46a03bd3bddddd6eabdddddddd0eabdababd6ad6ad6ad2e6ad6ad6a8ad8ad8ad8ad3b3b8a8ad8ad8ad8a6addddd5e8a8808080800e8ad00d6ad6ad6ad1e6a2e43b3bd0e3bd0e3bd0e3bd2e3b4e8a4ffe0e3b22fe0e3b20fe0e3b6a0e8ad0e8ad0e8ad0e8ad3e8a76fe0e8a30fe0e8a9a0e8a2e6adddd5e3b5eab3bababdddddddd1e3babd1eabd6ad6ad6ad6a2e3b2e6ad6ad6adddd08a08a08a0220101012e0d1d1d1d6e26e3bd6e3b1bfe2e3bd3ad0d3ad0d3ad0d3ad0ababd0d0ddd02e8afb19a09a1fb03b1bfe3bdddd0909090880101012e0d9d9d9d6e91e3bd3e3bd3e3b1bfe5e3bd1d0d1d0d1d0d1d08a8ad0d02e8afb19a09a1fb03bd3b6d6d06a06a0666a10101662e09a4efb2e9a4efb1e9a6e3bd7e3b2e9ad0e9ad0e9ad0e9ad0e9aab0e9ad0e9ad0e9ad2e9a1efb,0xa08a08a08a8a76fe08a8ad0086feab7efe2eab5e16d6dd6ad6ad666addddddd66d6add6afb4e9a4efb2e9a2efb8c11ef8c8efe8c660e6f6ab8fe5dfe36fe8c6a8c1efe8c07ff9a9a4efbd0e9ad0e9a6a0e9ad0e9ad0e9ad3e9ad0e9a3b0e9a0e6ad2e9ad66d6dd2e9a6a6ad6ad6ad666ad2e9ad9addddddd66d6add6a1e9a5efb9e9a3b2e9ad9aec11dfecc2feec660e5f6a85fe3afe56feec6aec1dfeec4bfe1e9a6d1ad61ad6ad6a1a666addddd1a6d61a6add6a9a3efbbe9a03fe11cf03fec1fe1a661a6a3efe0b6f79fe03fe6a03fe50fe03fe34fe1e9ad0e9ad0e9a1e6a0e9ad0e9ad0e9ad3e9ad0e9a3b2e9ad0e9ad9a6ddd6d0e6ad6ad6ad2e9a6a6ad666addddd2e9ad9add6d6d6add6afbfb5e9a5efb2e9a2efb02fe11bf02fe106f3b2e9ad9a02fe660e4f6a3dfe26fe24fe02fe6a02fe78fe02fe33fe9a9a1efb6d6d9a6a6a9a9a6a6a9a9a6a6a9a9aae6a2202026606a1e9a4e6a9a4e6a9a9abe6a0e9a6c6c08a08a6603b1e9a4e6a2e02e2a6d6d06a06a066220101662e09a4efb9a9a4efb2e9a1101016600b7fe023fe06e4d0e9ad0e9ad0e9ad0e9a8a0e9ad00e6a2e9ad0e9a3b0e9a6d6dd6ad6ad666a9a9ad0e9ad0e9ad0e9ad0e9ad0e9a8a224141662e9aefb5e9a2efb1141416646ab6fe455fe883b2e9ad2e49a9a1efbdddd08a08a08a08add0dd0d0d2e0d4d4d4d1e2a2e42e3b8dfe3e3b39fece3bd,0x22f121f1c4fe90fe160fe18bfe189fe857fe885e1dddd09090909fafe6afea6fe0ddd1eff0f2fe2e0ddddd1d7f0dda2fe06a0edfe0d06a0dd0e0fe416cf4d8fe4d2fe6e99a06a49a46a3a3a03a03a03a0088fe0b1fe3e03b0d03b031fe2e4d1ad1ad2d2d1a2dd22d1d1dff1def1ddff1fe142fe1a1e2dffe1dafe1d7fe1a1d1fed0fe1e23e1120f1c3fe10f9f0f8f1bbfe1a13ffe80a4f885e1ddd1ddd11d4f42fe1a6a29cfe1d26a11d6ff1fe1fbfbd19a1d9ad16a1d13b13b1aefe16d6d09090669d0d0ddda3fe628fe2e064640e65e93a3a03a03a66005ffe00a3f06e4ddd0ddd0da3fe66a0ecfe0d06a0d28fe06a69a09a66a0d03b03b0074f0d6ddd6dd6d6da3fea1fe6d2d2d26a69bfe66a2dd6d622d1df1fe1b2f1d1d61bbf1baf1b9f1e261619a66a69a66a615df66cffe61e23e111ff18ffe3b177fe63b6d110f7f66bafe8afe187fe8b0fe885e1d1ad1a09090909d0d042fe1a28fe0ddd1e0ddd0ddd0dd1a6a01a0f0d06a0dd0184f4d9fe41a4141f6e99a06a49a46a3a3a03a01a03a005efe038fe3e03b0d03b048fe2e4ddddd5eab2202020200eab9afe0eab183f6a169f6a95fe6a140f5e23a3a08a08a08a01eab37feabbc06e4d2d0d2d0d2d0d2d0ab9afe02e6a9a09a46a6ad01e8a30fe0ddddd0d9d0d9d0d9d0d95eab9afeab2201010102e6ad1eabdefe6a168f6ad6fe6a13ff6a9a16a6a9a02e6a3e108,0x6a6a9a09a2a6a6ad01e8a5cfe00e6add257f024df0dddddd25ffababd7eabd041fe0e7fe0d023ef23df0217f216f01f4f01c9f2e09a2a6a6a9a06a6ae3fe6a175f6a65fe6ad3fe2e6a06a130f08a8a1ffe08a8ad6c6c08a08a08a01eab2e02e2ad1ad1a4eabaafe0eab23cf0215f0f8fe1a01c7f1c6f2e0e2fe6a174f6a1a6a62fe2e6a06a12ff6c6c08a08a08a01eab2e02e2addd0ddd01eabaafe0d09cfe0d01a0f06a6a9a09a2a6a6ad01e8a5bfe0d0ddd0dd6d6d4eabaafeababd3eab23bf0214f0d0ecfe09bfe0d0f7fef6fe01c5f62e066a66a9a66a6a9a06a1e62e6a06a66c6c08a08a8a25fe08a8ad6c6c6601eab2e02e2adddddd2dd2d2d2230f22ff22efa8fe1fafe6afe11e1f11bdf1e2e1fe99fe1171f170f1162f161fe1e23e1124f123f1c6fec5fe140fe1bcfe10d4f87afe885e1227ffafe6afedd1d2f1dda4fe16a29dfe1d26a122dfa8fe16a19a19a16a1d13b13b11cfe1dddd09090909dddfcfefbfea6fe01f0f0f3fe0cc0e0cc0189f416ff4161f4149f5e93a3a03a03a03a000d3f058fe06e4dfcfefbfeddf4fe0ddeffe06a041fe0d06a0da6fe06a49a09a46a0d03b03b017fe0fcfe1faffbfedda5fe11cff1ddddddddd2ebebe7fe1abdebebdd2dd2d2d2a8fe202f1d1dd205f204fa7fe11e0f11bcfeb0e2eb2dd9a16a19a1fbd6a1188f98fe116ef16df1160f1148f6e23bd3b118fe13b1ddd111,0xfe5b35fe5b660dfe2a2f286f285f2a3f298f66b6b250f6dd6a6dd1d2f6dd1d7f66a69a69a66a6dd1e5b8cfe6ddd297f296f283f1a275f1b262f1b1a1b24af1a243f233f220f208f1a1e3f1ccf1a1b1abfeafe1b190f8b179f8b166f1a8b92fed5fe1a1b8b91fe8b13bf8bccfe8bda127fdac9fe1a0fdfda1ada0d8fb3fe19feda1bda53feda4dfeda21feda8bd297f296fd283f1a1b1b257f1add6a1adda5fe1addeffe1a8b8b9a1a9ad6a1add1eda0e1f1a297f284f296f298f287f6d6dd28af289f288fddcaca24df6caca274fca261fca25af66caddf4fe61cff6dd242f232f21ff44fef9fe661befca1aafe9fecadd9a6dbdb9a6fbd6a66db6db67fe6664fe0e6db6db6db6db0b0b0f4f60b0bdd0b126f0bc8fe0b66bdfe0b0d7f81fe59fe0bca0b52fe0b75fedb66db286f285f283f1adddddddd1a273f7b260f7b1a7b249f1aabfe1a7b7bdd7b7b241f231f21ef43fe1a1e2f1cbf1aa4fe1adddda2fe1a7ba0fee8fe7be5fe9b97fe9b1a9b63fe1a9a1afbd9b9bdd9ad9b9b7b9bcefe9b13af9bcbfe9b2b125f2bc7fe1a0fcf2b1a2b2bdd2b2b0def1a2b0d6f80fe7bfe2b7b2b51fe2b4cfe9b15fe2b9bdddd0eab25ff4eab240f23ff0219f218f01f5f01caf00eefe1eabe4fe6a68fe6a66fe6ad4fe2e6a06a131f6c6c08a08a08a000d5fab7ffe1eab1e01e2a1e6add250f0ddabfe0ab25ff0ddd09dfe0ddd0edfe0,0x2a6f2a5f2a4f298f6286f285f276f6b263f6b25bf666b244f234ffdfe209f1f7f66f0fe6b1acf19ef6b60dfe60dfe2e60dfe66b60dfe60dfe5b128f5b113f5b660edf5b0d9fb4fe5afe5b6b5b54]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 35 = stop_d_9.length := by decide +kernel
def stop_d_10 := dS 7 [0x5104326]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 35) (nx := stop_x_9) (dH stop_P 101 62 [0xdddddabdabdabdabddddddddabddabdfbdfbdfbdfbabfbdfbdfbdfb3bd3bd3bd3bd3bddd3bab3bd3bdfbd3bfb]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17318015638836342864
def wit : Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [11, 9]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [14, 12]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 10]⟩, ⟨.or, [17, 13]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 4) (p1 := 5) (p2 := 21) (p3 := 23) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129101__k13

theorem PEqualNP.Outside.V_meta_129101__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17318015638836342864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17318015638836342864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129101__k13.upper, PEqualNP.Outside.V_meta_129101__k13.lower⟩
