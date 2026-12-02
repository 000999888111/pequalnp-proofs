import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_128874__k13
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
def WT : Nat := 0xfffffffff0f0c0c0ffffffffa0a0a0a0ffffffff3c3c3c3cffffffff0000f0f0fffffcfcfffffcfcfffffcfcffff0000fffffcfcccccccccfffffafaffff0000fffff3f3ffff0000fffff0f000000000ffffcfcfffff0000ffffcfcfccccccccffffccccffff8888ffffccccf0f0c0c0ffffccccaaaa8888ffffcccc55554444ffffcccc33330000ffffcccc0f0f0c0cffffbbbbffff0000ffffafafffff0000ffffaaaacccc8888ffffaaaa33332222ffffaaaa0f0f0a0affff8888ffff8888ffff888888888888ffff3f3fffff0000ffff3333ffff2222ffff3333f0f03030ffff3333cccc0000ffff3333aaaa2222ffff2222ffff2222ffff222222222222ffff020affff020affff00ccffff00ccffff0000ffffccccffff0000aaaaaaaaffff000033330000fffcfffcfffcfffcfffaeeeafffaaaaafffaeeeaccc88888fff8fff8ff88ff88fff0fff00f000f00fff0ffc0fff0ff00fff0fcf0fff0f0f0fff00f00fff00f00ffccff00ffccff00ffccccccff444444ffaaf0a0ffaaf0a0ff888888ff888888ff33ff00ff33ff00ff30ff30fff0fff0ff30cc00fff00000ff22ff22ff22ff22ff0cff0cff0cff0cff007700ff007700ff000f00ff000f00fefefefeccccccccfefaaaaafefaaaaafefa020afefa020afec8fec8fec8fec8fdf0fdf0fdf0fdf0fcfcffffccccccccfcfcfcfcfcfc0000fcfcfcfcf0f00000fcfcfcfcdcdcdcdcfcfcfcfc54545454fcfcfcfc30303030fcfcfcfc0000a8a8fcfcf8f8cccc8888fcfcf4f4cccc4444fcfcdcdcfcfcdcdcfcfcdcdcf0f05050fcfcccccfcfcfcfcfcfcccccf4f44444fcfcccccf0f0f0f0fcfcccccf0f0c0c0fcfca8a8cccc8888fcfc0000fcfcfcfcfc00f000fc00f000fafafafafafaaaaafafafafafafa0000fafafafaf0f0f0f0fafafafa32323232fafac8c8fafac8c8fafababaf0f03030fafa3232fafa3232fafa0000fafafafafac8fac8fac8fac8f8f8c8c8f8f8c8c8f8f88888f8f8f8f8f8f80000f8f80000f5f5c4c4f5f5c4c4f4f4f4f444444444f4f4c4c4f4f4c4c4f4f44444f4f4f4f4f3f3f3f3f3f30000f3f3f3f3f0f00000f3f3f3f3d0d0d0d0f3f3f3f30000a2a2f3f37373f0f05050f3f33333f0f0f0f0f3f0f3f0f3f0f3f0f300f300f300f300f2faf2faf2faf2faf2f2f2f2f0f0f0f0f2f2e2e2f2f2e2e2f2f22222f2f2f2f2f0fff0ff00000000f0f0ffffc0c0ccccf0f0fcfc0000ccccf0f0f3f3f0f0f0f0f0f0f0f0fcfcfcfcf0f0f0f0ccccccccf0f0f0f050505050f0f0c0c0ffffccccf0f0c0c0fafaeaeaf0f00000fafaaaaaf000f0f0f000f0f0f000c000f000c000eeeeeeeeeeee0000eeeeeeee0e0e0e0eeeeeccccaaaa0000eeeeaaaacccc0000eeee2222eeee2222eeee0000eeeeeeeeeeccaa00eeccaa00ee00ee00ee00ee00ecececececececececececec00000000e0e0e0e0f0f0f0f0dddd0000dddd0000dcdcdcdcfcfcfcfcdcdcdcdcf0f0f0f0dcdcdcdcdcdc5050dcdcdcdcdcdc0000d5d5d5d5c0c0c0c0d1d1d1d1f0f0f0f0cfcfcfcf00008a8acfcfcccc4f4f4444cfcfcccc00000000cfcf8a8acfcf8a8acfcf4f4fcccc4444cf00cf00cf000000cf00cf003f003f00cececececececececececece0a0a0a0acececece00000000cdcdcdcdcdcd0000cdcdcdcd00000000cceecceecceecceeccccfcfc00000000cccceeeecccceeeecccceeee00000000cccccfcf00000000ccccccccfffffcfcccccccccfefefefeccccccccc0c0c0c0ccccc0c0fffff0f0ccccc0c0ccccc0c0cccc8888fcfcf8f8cccc8888fcfca8a8cccc0000eeeeaaaaccc0ccc0ccc0ccc0cc44cc44cc44cc44cc00ff00cc00ff00cc00cccccc00ccccc0c0ffffc0c0c0c0c0c0f0f0f0f0f0f0c0c0c0c00c0c0c0cc0c0c0c000000000bbbbbbbbbbbb0000bbbbaaaa33330000bbbb8888bbbb8888bbbb3333aaaa0000b8b8b8b888888888b3b3b3b3a0a0a0a0b3b3b3b300000000afaf8c8cafaf8c8caf00af00af00af00aeaeaeae0c0c0c0caaaa2222aaaa2222a8a8a8a888888888a8a88888a8a88888a8a0a8a0a8a0a8a0a2a2a2a2a2a2a2a2a0a0a0a0f0f0f0f08f8f8f8f888888888f8f8f8f000000008f8f88888f8f88888a8a8a8a888888888a8a88888a8a88888888aaaa8888aaaa88880000aaaaaaaa88880000888800007777000077770000770077007700770073737373f0f0f0f05f5f5f5f00000000550055005500550054545454fcfcfcfc54545454444444445050ffff505050505050dcdc5050dcdc4c4c4c4c4c4c4c4c44cc44cc44cc44cc4444ffff4444444444444444f4f4f4f4444444445454545440404040f0f0f0f03f3f3f3f3f3f00003f3f3f3f00002a2a3f3f3333000000003f3f2a2a3f3f2a2a3b3b3b3b0000000037373737000000003333f3f32222f2f23333f3f32222a2a23333f3f30000f0f03333f3f3000000003333bbbb0000aaaa3333bbbb0000000033333f3f0000000033333333303030303333333320202020333333330303000033333333020202023333333300003030333330303333303033330000bbbbaaaa33303330333033303300ff003300ff0032fa32fa32fa32fa32323232fafafafa323232323232fafa3232323232322222323232320000000031313131000000003030ffff303030303030f0f00000f0f0303033330000000030303030fcfcfcfc30303030202020202f2f2f2f000000002f2f22222f2f22222f222f220f000f002f002f000f000f002e2e2e2e2e2e2e2e2222aaaa2222aaaa2222aaaa0000000020202020aaaaaaaa151015103f303f30111133330000000011111111444444440f0fcfcf0a0a8a8a0f0fcfcf0000cccc0f0fcfcf000000000f0fafaf000000000f0f0f0fcccccccc0f0f0f0faaaaaaaa0f0f0f0f888888880f0f0f0f0a0a0a0a0f0f0c0cffffcccc0f0f0a0affffaaaa0f0f0000cfcfcccc0f0f0000afafaaaa0f003f330f000f000f003f000f000f000f000c000f0000000f0005000f0005000e0e0e0eeeeeeeee0c0cffff0c0c0c0c0c0c0c0cc0c0c0c00c0c0c0caeaeaeae0c000c000c000c000a0affff0a0a0a0a0a0acece0a0acece0a0a2a2a0a0a2a2a07070000070700000700070077007700070007000700070005005500370077000500550007007700030f0000030f0000030003000300030000ccfcfc00ccfcfc00cccccc00cccccc000c000c000c000c0000ffffcccccccc0000ccccf0f0fcfc0000ccccaaaaeeee00008888000088880000333300002222000030300000303000000000fffff0f000000000c0c0c0c000000000babababa000000003c3c3c3c000000003333cccc0000000030303030ffffffff8a8a8a8affffffff2a2a2a2affffffff0f0f0000ffffffff0c0c0c0cffffffff0a0a0a0affffeeeeccccccccffff0000cccc0000fff0fff0ffc0ffc0fff0fff0ff00ff00ffccccccffccccccff88ff88ff88ff88fdf50000fdf50000fcfcfcfc88888888fcfcf0f0fcfcf0f0fcfccccc00000000fafaeaeaf0f0c0c0faf8faf8faf8faf8f800f800f800f800f5f5f5f500000000f4f4f4f4f4f44444f3f3f3f3f0f0c0c0f3f3333300000000f2f2f2f2f2f2f2f2f2f22222f2f22222f0fcf0fcf0fcf0fcf0faf0faf0faf0faf0f0fafaf0f0fafaf0f0c0c0f0f0d0d0f0f0c0c0f0f08080f0f00000fcfcccccefefefefcccccccceeeeffffcccccccceeeecccc00000000eecceecceecceeccddddccccffff0000ddddcccc55550000ddddcccc00000000dddd0000ffff0000dd00dd00dd00dd00dcdcdcdc00000000d5d5d5d500000000cfcfffffcccccccccfcfcfcfcfcf0000cfcfcfcf8a8a8a8ace0ace0ace0ace0accffccccccffccccccccffffffff0000ccccdddd00000000ccccccccffffeeeeccccccccffffccccccccccccaaaaaaaacccccccc0000cccccccccc00cccccc00cccc8888ffffaaaacccc3333ffff0000c8c8c8c888888888c4c4c4c4c4c4c4c4c3c3c3c3f0f0f0f0c0c0c0c0eaeaeaeac0c0c0c0d0d0d0d0bbbb333300000000babababababababababababa30303030b0b0b0b0a0a0a0a0afafafafafaf0000afafafaf8c8c8c8cafafaaaa0f0f0000aaaaffff8888ccccaaaaeeee0000cccca0a0f0f0a0a0f0f099999999aaaaaaaa999999998888888890909090909090908f888f888f888f888888ffff8888888888888888cccccccc777733335555000077773333000000007770777077707770747474747474747473737373505050507373737300000000707070707070707055554444ffffcccc55550000ddddcccc554455445544554450505050dcdcdcdc3f3f3f3f2a2a2a2a3b3b3b3b0a0a0a0a33cc33cc33cc33cc3333ffff0000cccc33333333ffff000033333333aaaaaaaa3333333330300000333333332222000033333333111100003333333310101010333333330000222233332222ffffaaaa33332222ffff0000333322220000000033330000ffffcccc30f030f030f030f030303030c0c0c0c0303030307070707030300000fcfccccc30300000f0f000002f2f2f2f2222222223232323000000002222ffff22222222222233330000000011110000ffff000010101010f0f0f0f00f0f3f3f0c0c0c0c0f0f3f3f0a0a2a2a0f0f3f3f000000000f003f000f00ff000e0a0e0a0e0a0e0a0c0c0c0c0c0ccccc0303333300000000030303030c0c0c0c030303030000000002fa02fa02fa02fa020afefa020afefa020aaaaa020aaaaa00ff00cc00ff0000000a222a000aaaaa0000ffffffff00000000fff00000fff00000ff000000ff0000000000fcfcfcfcffff555500000000ffff333300000000ffff0f0f00000000ffff0000ccccccccfff0fff0fff0ff00fff0ffc0fff0ffc0ffcc0000ffcc0000ff00ffaaff00ffaaff00ff000f000f00fafafafaaaaaaaaafafaeaeafafaeaeafafaeaeafafaaaaafafaaaaaf8f88888fafaaaaaf0f00000fafaaaaac8c88888f8f88888f8f88888f0fff0fff0ff0000f0ffc0ccf0ff0000f0f0f0f030303030f0f0f0f00000f0f0eeeecccceeeecccceaeaeaeaeaeaeaeae0e0e0e0e0e0e0e0ddddddddcccccccccf00cf000f000f00c8c8c8c8fafafafac8c8c8c8c8c8c8c8c0ccc0ccc0ccc0ccc0c0f0f0c0c0f0f0aaa0aaa0aaa0aaa08a8a8a8a8a8a8a8a55555555aaaaaaaa4444cccc4444cccc3f3f33330f0f00003f303f303f303f3033337777000000000f0fffff0c0ccccc0f0f0f0f0f0f00000f0c0f0c0f0c0f0c0f00afaa0f00afaa0f000f000f00ff000a0a0a0aaaaaaaaa0000f0f0f0f0f0f00000ccccccccccccfffffffff0f00000ffffffffaaaa0000ffffffff55550000ffffffff50505050ffffffff44444444ffffffff33330000ffffff00ffffff00ffffeeeeffff0000ffff2222ffff0000ffaaffaaffaaffaaff330000ff330000ff00cc00ff00cc00ff005500ff005500fcfcfcfcfcfcccccfafafafac8c8c8c8faf0faf0faf0faf0f3f33333f0f00000f2f2f2f222222222eeeeeeeeaaaaaaaaeaeaeaeac0c0c0c0dcdcdcdc50505050ccccfcfcccccfcfcc0c0ccccc0c0ccccafaaafaa0f000f008c8c8c8c8c8c8c8c8888cccc8888cccc66666666666666665555ffff000000005050f0f05050f0f03f003f000f000f003c3c3c3c3c3c3c3c33ff000033ff00003333cccc3333cccc30303030babababa0f0f0f0ff0f0f0f00c0ccccc0c0ccccc00000000fafafafaffffffff0000ccccfff00000fff00000f3f3f3f3c0c0c0c0f0f0c0c0f0f0f0f0eeeeeeee22222222d0d0d0d0f0f0f0f0cfcccfcccfcccfccccccccccf0f0f0f0cccccccceeeeeeeecccc0c0ccccc0c0cc0c0c0c0cccccccc33333333f0f0f0f0333333333333000030303030000000002a2a2a2a2a2a2a2a0f00ff000f00ff000f000f003f003f000000ffff0000ccccffffffff0000aaaaffffccccccccccccffffaaaa00000000ffff3333ffff0000fefafefafefafefaf0ffc0ccf0ffc0ccf0f05050f0f05050f0f03030f0f03030ccccccccffff0000cccccccc0c0c0c0caaaaffff0000000055550000ffff000050505050f0f0f0f03f3f3f3f0c0c0c0c33330000000000000f003f000f003f000a0aaaaa0a0aaaaa00fc00fc00fc00fc000033330000000000000000ffffaaaa00000000eeeeeeeeffffffffc0c0c0c0ffffffff30303030f0f0f0f0a0a0a0a0eeaaeeaaeeaaeeaacccc4444cccc4444cccc0000ccccccccbbbbbbbb88888888bbbbbbbb00000000b0b0b0b0b0b0b0b03f003f003f003f00222222220000000011111111000000000f0fffff0000000000ff000000ff0000ffffffff22222222fc00fc00fc00fc00f8f8f8f888888888f0f0ffff00000000f0f0a0a0f0f0a0a0dcdcdcdcdcdcdcdccfcfcccc0f0f0000ccccffff00000000cccc8888cccc8888cccc0000ffff0000afafafaf00000000aa88aa88aa88aa8888888888aaaaaaaa33332222333322223030f0f03030f0f00f000f00ff00ff0000000000ffffccccffffffffcccc0000fff0ccc0fff00000fcfcccccf0f00000fafafafa00000000d0d0d0d0d0d0d0d0cf00cf00cf00cf00aaaa8888aaaa8888323232323232323222222222aaaaaaaafafaaaaafafaaaaaf8f8f8f8f8f8f8f8f3f3f3f300000000f000f000f000f000ddddccccddddccccbbbbbbbbaaaaaaaa0f0f0c0c0f0f000000aa00aa00aa00aa0000fcfc0000fcfcff00cc00ff000000cfcfcccccfcfccccccccffffccccccccaa00aa00aa00aa0022aa22aa22aa22aa0f0f0f0f0c0c0c0c0f0f0c0c0f0f0c0cf0f00000f0f0f0f0ccccccccfcfcfcfc33003300330033000c0c0c0ccccccccc0000fcf00000fcf0ffffffff88888888fcfc0000fcfc0000cccccccc44444444fffffffff0f0f0f0ffffcccc00000000fcfcfcfc000000005555000055550000020a020a020a020acccccccccccc000044444444cccccccc3333ffff00000000fffff0f0fffff0f0fcfcfcfcf0f0f0f0fcfcccccfcfccccccfcfcfcfcccccccc00000000ffff0000ffffaaaaffffaaaaff000000ff000000dddddddd00000000cfcfcfcf00000000a0a0a0a0a0a0a0a07777777700000000ffff000000000000aaaa0000aaaa0000fcf00000fcf00000eeeeeeeecccccccceeeeeeee000000003f3f3f3f00000000ffffaaaaffff0000ffccffccffccffccf3f3f3f3f0f0f0f0fcfcfcfccccccccccccc0000cccc0000cccccccc8888888850505050505050505555555500000000ffffffffaaaaaaaa0000aaaa0000aaaa333333332222222233330000ffff000000000000f0f0f0f00a0a0a0a0a0a0a0a4444444444444444f0f0c0c0f0f0000033330000333300000000f0f00000f0f05555555544444444eeeeeeeeeeeeeeeecc00cc00cc00cc000f0f0f0f00000000f0f0f0f0f0f00000f0f0f0f0c0c0c0c030303030f0f0f0f000cc00cc00cc00cc0000cccc0000cccc0c0c0c0c0c0c0c0c0f0f00000f0f0000f0f00000f0f0000033333333ccccccccfafafafafafafafa00000000aaaaaaaac0c0c0c0f0f0f0f0fcfcfcfcfcfcfcfc00000000ccccccccffffccccffffccccffffffffffff0000fff0fff0fff0fff0aaaaaaaa00000000fcf0fcf0fcf0fcf030303030303030300000ffff00000000c0c0c0c0c0c0c0c0f0f0c0c0f0f0c0c0f0f0f0f00000000022222222222222228888888888888888aaaaaaaa88888888ffffccccffff0000ffffffffcccccccccccccccc0000000033333333000000000f000f000f000f00ff00ff00ff00ff00ffffffff00000000ffff0000ffff0000f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa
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
def s0_T : Nat := 1880844493789993498
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,8,16]
def s0_QM : List Nat := [1,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_1 := dS 10 [0xf9d22043d2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s0_P 0 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := by decide +kernel
def s0_d_2 := dS 20 [0xa8023088235a02300a23]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (dH s0_P 0 2 [0xdd]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := by decide +kernel
def s0_d_3 := dS 4 [0x123]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (dH s0_P 0 4 [0xdddd]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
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
def s1_d_1 := dS 10 [0x6a58248bb2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s1_P 0 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := by decide +kernel
def s1_d_2 := dS 20 [0x6a013bb0135802348023]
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
def s2_d_2 := dS 4 [0x123]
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
def s3_d_1 := dS 10 [0xaae120ffd2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s3_P 0 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := by decide +kernel
def s3_d_2 := dS 20 [0x89013088136a013bb013]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (dH s3_P 0 2 [0xdd]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := by decide +kernel
def s3_d_3 := dS 4 [0x123]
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
def s4_d_2 := dS 4 [0x123]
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
def s5_d_3 := dS 4 [0x123]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s5_P 0 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 200413241481364168
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(12297829382473034410,4,[1,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,6,7,9],[0,1,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,64,128,512]
def s6_QM : List Nat := [1,2,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 2 2 4095 4 12 4096 68736258049 281474976710655 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[1,0,6]]
def s6_d_3 := dS 35 [0xa920d024e8d015432d125401b85470d1254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s6_P 2 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 5 = s6_d_3.length := by decide +kernel
def s6_d_4 := dS 29 [0x20d01255a90125501252b50f91255]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 5) (nx := s6_x_3) (dH s6_P 2 10 [0x2dd10d1dd0]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 4 = s6_d_4.length := by decide +kernel
def s6_d_5 := dS 5 [0x1254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 4) (nx := s6_x_4) (dH s6_P 2 14 [0x1e1dddd1e11e0115e0]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 642335698118641898
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s7_B s2_B s2_L (by decide +kernel)
def s7_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,5,6,7,11],[0,2,4,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,32,64,128,2048]
def s7_QM : List Nat := [1,4,16,256,512,1024,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_4 := dS 5 [0x1254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s7_P 1 1 [0xe]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 646276407923050744
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,16,32,64,128,2048]
def s8_QM : List Nat := [1,2,4,256,512,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3 := dS 5 [0x1254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s8_P 1 1 [0x0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 776882790012029640
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,3,[1,3,2],false) := mkSlice (w := 1) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s9_B s2_B s2_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,3,[1,3,2],false),(14757395258967641292,3,[0,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,64,128,512,2048]
def s9_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1]]
def s9_d_3 := dS 12 [0xa902546a1254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s9_P 2 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 2 = s9_d_3.length := by decide +kernel
def s9_d_4 := dS 5 [0x1254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 2) (nx := s9_x_3) (dH s9_P 2 4 [0xd1d0]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 786453085251308266
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,32,64,128,512,2048]
def s10_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 := dS 5 [0x1254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s10_P 0 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 792082670686178046
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,4,5,6,7,9,11],[0,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,16,32,64,128,512,2048]
def s11_QM : List Nat := [1,256,1024,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 := dS 5 [0x1254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s11_P 0 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 1080317444951510782
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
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
def s12_d_3 := dS 5 [0x1254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s12_P 1 1 [0x0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 1943895850660535034
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
def s13_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,16,32,64,128,512,2048,4096]
def s13_QM : List Nat := [1,4,256,1024,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 := dS 5 [0x1254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s13_P 1 1 [0x6e]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 1945021767747508990
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (6148914691236517205,3,[2,1,3],false) := mkSlice (w := 0) s14_B s2_B s2_L (by decide +kernel)
def s14_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(18374966859414961920,4,[0,1,2],false),(6148914691236517205,3,[2,1,3],false)]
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
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(1,0,1)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,4,5,6,7,9,11,12],[0,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,16,32,64,128,512,2048,4096]
def s14_QM : List Nat := [1,256,1024,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 4 4 63 10 6 64 18300341342965825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3,4]]
def s14_d_3 := dS 15 [0x4ee0a240a24954]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s14_P 4 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 2 = s14_d_3.length := by decide +kernel
def s14_d_4 := dS 20 [0xda01255012495500a254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 2) (nx := s14_x_3) (dH s14_P 4 8 [0x43d322d0e]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 3 = s14_d_4.length := by decide +kernel
def s14_d_5 := dS 5 [0x1254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 3) (nx := s14_x_4) (dH s14_P 4 14 [0x1e15e01e1d2d20e0d0e]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 2947650933697816808
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s15_B s2_B s2_L (by decide +kernel)
def s15_Z : List SliceD := [(71777214294589695,4,[0,1,2],false),(12297829382473034410,4,[1,2,3],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,3,[0,2,3],false),(17361641481138401520,3,[0,1,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_4
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,5,6,7,11,13],[0,1,2,4,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,32,64,128,2048,8192]
def s15_QM : List Nat := [1,2,4,16,256,512,1024,4096,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 5 5 1023 6 10 1024 1127000493261825 1152921504606846975 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[1,0,2,4,3]]
def s15_d_3 := dS 7 [0x55d1254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s15_P 5 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := by decide +kernel
def s15_d_4 := dS 7 [0x881255]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 1) (nx := s15_x_3) (dH s15_P 5 5 [0x321d0]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 1 = s15_d_4.length := by decide +kernel
def s15_d_5 := dS 5 [0x1254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 1) (nx := s15_x_4) (dH s15_P 5 14 [0x220e10e21e1433d9e0]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 9845019008500271264
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [32,128,2048,32768]
def s16_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 4095 4 12 4096 68736258049 281474976710655 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 := dS 5 [0x1254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s16_P 0 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 12172289627275438316
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s17_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_3 := dS 5 [0x1254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s17_P 0 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 12316407014408104684
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s18_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 := dS 5 [0x1254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s18_P 0 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 16764905425042204840
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s19_B s5_B s5_L (by decide +kernel)
def s19_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,5,7,11,13,14,15],[0,1,2,4,6,8,9,10,12])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,32,128,2048,8192,16384,32768]
def s19_QM : List Nat := [1,2,4,16,64,256,512,1024,4096]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 := dS 5 [0x1254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s19_P 1 1 [0x4e]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 18368774315436605162
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s20_B s5_B s5_L (by decide +kernel)
def s20_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,5,6,7,9,10,11,12,13,14,15],[0,2,4,8])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,32,64,128,512,1024,2048,4096,8192,16384,32768]
def s20_QM : List Nat := [1,4,16,256]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 15 12 4 16 18764998447377 281474976710655 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 := dS 5 [0x1254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s20_P 1 1 [0x4e]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 38527574641008800
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,1,5),(3,6,14),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s21_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s21_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (47851476196393130,3,[1,2,4],false) := mkSlice (w := 1) s21_B s4_B s4_L (by decide +kernel)
def s21_Z : List SliceD := [(14757395258967641292,5,[0,2,3,4],false),(17361641481138401520,5,[0,1,3,4],false),(47851476196393130,3,[1,2,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(2,1,3)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[5,7,13,14,15,19,23],[0,1,2,3,4,6,8,9,10,11,12,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [32,128,8192,16384,32768,524288,8388608]
def s21_QM : List Nat := [1,2,4,8,16,64,256,512,1024,2048,4096,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 4 4 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,1,2,3,5,4,6,8,9,10]]
def s21_d_3 := dS 24 [0x2a030e542a01dad42a083d54]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s21_P 4 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 3 = s21_d_3.length := by decide +kernel
def s21_d_4 := dS 74 [0x1dee535030e25352af2d01552a01528d5aa2a0155012dad35083d25352a8b0155c6d01535]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 3) (nx := s21_x_3) (dH s21_P 4 6 [0x6d45dd]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 9 = s21_d_4.length := by decide +kernel
def s21_d_5 := dS 41 [0xf2d0125360125328d62a01535aa0125368b012536]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 9) (nx := s21_x_4) (dH s21_P 4 22 [0x9d180ddd1e37411d2dd0dd1]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 5 = s21_d_5.length := by decide +kernel
def s21_d_6 := dS 6 [0x12535]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 5) (nx := s21_x_5) (dH s21_P 4 19 [0xd2d21d5e1be02d2d1e21e12e]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T : Nat := 48128836594498796
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s22_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s22_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s22_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (4222189076152335,3,[0,1,4],false) := mkSlice (w := 0) s22_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (723401728380766730,3,[1,4,3],false) := mkSlice (w := 1) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (2459565876494606882,3,[2,4,3],false) := mkSlice (w := 1) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s22_B s2_B s2_L (by decide +kernel)
def s22_Z : List SliceD := [(3689348814741910323,5,[0,2,3,4],false),(71777214294589695,4,[0,1,2,4],false),(17361641481138401520,4,[0,1,3,4],false),(4222189076152335,3,[0,1,4],false),(723401728380766730,3,[1,4,3],false),(2459565876494606882,3,[2,4,3],false),(3472328296227680304,3,[0,3,4],false)]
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
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(0,[(2,0,2)]),(0,[(2,1,3)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,5,6,7,10,11,12,13,14,15,17,19,21,23],[0,1,4,8,9,16,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,32,64,128,1024,2048,4096,8192,16384,32768,131072,524288,2097152,8388608]
def s22_QM : List Nat := [1,2,16,256,512,65536,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 9 9 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,4,3,6,5,7,2,8,1,9,10,11,12,13,14,17],[18]]
def s22_d_3 := dS 8 [0x15b82f34]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s22_P 9 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 1 = s22_d_3.length := by decide +kernel
def s22_d_4 := dS 115 [0xa0e2535e3e053f85053f86b2f52a053f85053f84c5012dad3500ad2535d0d12328d5d0d1534c5d0d253f85f2d12f7d3515f7d34c525f7d3f85]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 1) (nx := s22_x_3) (dH s22_P 9 3 [0x37d]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 13 = s22_d_4.length := by decide +kernel
def s22_d_5 := dS 80 [0xf2d0125360125328d62a0153501534c50253f85aa0125368b012536d0d12535d0d012536125f7d35]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 13) (nx := s22_x_4) (dH s22_P 9 60 [0x1a133d4a76a223377112e35a663a0a00dddd2a92d133d2d2d115d1e50e1d2122d0e4d44]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 10 = s22_d_5.length := by decide +kernel
def s22_d_6 := dS 6 [0x12535]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 10) (nx := s22_x_5) (dH s22_P 9 30 [0xd2d26d1d62e20e0d8e011d1d1ddd181e12e]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_l_6 (by decide +kernel)

def s23_T : Nat := 192186420602521736
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s23_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (12297829382473034410,5,[1,2,4,3],false) := mkSlice (w := 1) s23_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s23_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s23_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (723401728380766730,4,[4,1,3],false) := mkSlice (w := 1) s23_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_7 : SliceProp true s23_R s23_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s23_B s2_B s2_L (by decide +kernel)
def s23_Z : List SliceD := [(18374966859414961920,6,[0,1,2,4],false),(12297829382473034410,5,[1,2,4,3],false),(17361641481138401520,5,[0,1,3,4],false),(14757395258967641292,4,[0,2,3,4],false),(723401728380766730,4,[4,1,3],false),(1080880403494997760,4,[0,1,4],false),(12249977906276641280,4,[1,2,4],false),(13889313184910721216,3,[0,3,4],false)]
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
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(0,[(2,1,3)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(2,[(2,1,3)]),(0,[(3,1,3)]),(0,[(2,0,3),(1,2,4)]),(4,[(0,0,2)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[3,7,11,14,15,17,19,21,23,25],[0,1,2,4,5,6,8,9,10,12,13,16,18,20,22,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,128,2048,16384,32768,131072,524288,2097152,8388608,33554432]
def s23_QM : List Nat := [1,2,4,16,32,64,256,512,1024,4096,8192,65536,262144,1048576,4194304,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 15 15 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[4,3,6,7,2,0,10,8,9,11,12,16,17,18,26,37],[5,14,22,1,13,15,19,20,21,25,28,29,34,35,40,45]]
def s23_d_3 := dS 29 [0x71d111deb471df92eb471df911d34]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s23_P 15 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 3 = s23_d_3.length := by decide +kernel
def s23_d_4 := dS 122 [0x1ceed7d356bd71d125571d12eb5571d111d53571df9253586d025350fa1c62f3565e01c7d3501d1ec7d354802d7d3599488b255012482f35480162e35]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 3) (nx := s23_x_3) (dH s23_P 15 7 [0x2a1adbadd9]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 13 = s23_d_4.length := by decide +kernel
def s23_d_5 := dS 292 [0x3ae012536993a02536eae012536012d7d3571d1253571d0125360fa253f8602d0fa15360fa1a2e536990fa2536b6e012536aa9901256aa0fa1256012c7d35aa012c7d36aa01d1e536083d12536998b012568b0fa125649d012536aa8b12536995802536010ee253601253c92f6994802536480253f86488b125360ae01253604e012536012533a2f61ae012536480131d536]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 13) (nx := s23_x_4) (dH s23_P 15 55 [0x38a3d13add3d0e1dd34d00e900d7a27acadaa02a1e0332a90d003d10d6a6a4104d0]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 32 = s23_d_5.length := by decide +kernel
def s23_d_6 := dS 64 [0x3a0125369901253601253f860fa12536aa0125368b0125365801253648012536]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 32) (nx := s23_x_5) (dH s23_P 15 202 [0x1e0a5b0e1810a224e3d00177d115a77993b1bfa8a111e7044085ad003a172e6d10e641e3033661e14b1663301011d1d1ea8815ad0e11e800d0e4d07d2b0b0d01a220022dd0e04a00d2d2e20e00e4d0d113a04a220022dd04a0e0da3e21e0d111a0d22d1221e011d1d11e24e0122dd220e0d0100dddd1e20e00e4d0e011]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
theorem s23_n_6 : 8 = s23_d_6.length := by decide +kernel
def s23_d_7 := dS 6 [0x12535]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 8) (nx := s23_x_6) (dH s23_P 15 29 [0x1e540403e5dddd1e504400d0d1e52e0d9ad]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 200690524570058488
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s24_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s24_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s24_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (281470681808895,5,[2,0,1,3],false) := mkSlice (w := 0) s24_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (6148914691236517205,5,[2,1,3,4],false) := mkSlice (w := 0) s24_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (71777214294589695,4,[1,2,0,4],false) := mkSlice (w := 0) s24_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6 : SliceProp true s24_R s24_T (3689348814741910323,4,[3,0,2,4],false) := mkSlice (w := 0) s24_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_7 : SliceProp true s24_R s24_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s24_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_8 : SliceProp true s24_R s24_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_9 : SliceProp true s24_R s24_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_10 : SliceProp true s24_R s24_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_11 : SliceProp true s24_R s24_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_12 : SliceProp true s24_R s24_T (1080880403494997760,3,[0,1,4],false) := mkSlice (w := 8) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_13 : SliceProp true s24_R s24_T (2459565876494606882,3,[3,2,4],false) := mkSlice (w := 1) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_14 : SliceProp true s24_R s24_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_15 : SliceProp true s24_R s24_T (4919131752989213764,3,[2,3,4],false) := mkSlice (w := 2) s24_B s2_B s2_L (by decide +kernel)
def s24_Z : List SliceD := [(1085102592571150095,6,[0,1,3,4],false),(12297829382473034410,6,[1,2,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(281470681808895,5,[2,0,1,3],false),(6148914691236517205,5,[2,1,3,4],false),(71777214294589695,4,[1,2,0,4],false),(3689348814741910323,4,[3,0,2,4],false),(16557098929935,4,[0,1,3],false),(723401728380766730,4,[1,3,4],false),(1085086035472220160,4,[0,1,3],false),(12297641735351828480,4,[1,2,3],false),(868082074056920076,3,[0,3,4],false),(1080880403494997760,3,[0,1,4],false),(2459565876494606882,3,[3,2,4],false),(3674993371882992384,3,[0,2,4],false),(4919131752989213764,3,[2,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_15
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(1,[(1,0,1)]),(0,[(0,1,2)]),(2,[(0,1,3)]),(1,[(1,0,2)]),(2,[(1,1,3)]),(2,[(2,1,3)]),(1,[(3,0,2)]),(2,[(3,1,3)]),(10,[(1,0,1)]),(9,[(0,0,2)]),(10,[(3,1,2)]),(9,[(2,0,2)]),(8,[(0,0,2)]),(0,[(0,1,2),(2,0,4)]),(2,[(0,1,3),(2,0,4)]),(2,[(0,1,3),(1,2,4)]),(2,[(1,1,3),(0,0,4)]),(1,[(1,1,2),(0,3,4)]),(1,[(1,0,1),(1,0,2)]),(1,[(1,0,1),(0,3,4)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[3,4,5,6,7,9,10,11,12,13,14,15,19,22,23,25],[0,1,2,8,16,17,18,20,21,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,524288,4194304,8388608,33554432]
def s24_QM : List Nat := [1,2,4,256,65536,131072,262144,1048576,2097152,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 36 36 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[7,14,12,13,15,4,11,8,10,5,0,9,17,1,2,16],[19,31,21,22,18,20,24,41,29,30,23,32,35,72,80,47],[48,49,50,60,36,40,51,58,82,97,113,125,126,28,33,37],[42,46,52,53,54,57,59,61,65,66,70,71,76,78,93,106],[154,3,25,26,39,43,44,55,56,62,63,64,67,69,73,74],[77,79,81,83,84,85,86,87,90,99,118,119,120,121,122,129],[6,27,34,38,45,68,75,88,89,91,92,94,96,100,101,102],[105,107,112,114,116,117,123,127,128,130,131,133,138,139,140,141],[142,143,144,146]]
def s24_d_3 := dS 50 [0x1b8082f54cbd1b854b8f72f534cbd125464e0b854c0ddbd154]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s24_P 36 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 6 = s24_d_3.length := by decide +kernel
def s24_d_4 := dS 413 [0x79172e535bbd17bb85517bb8182f55bbd1b853500d0b852b507bb852b500d8c1b8558c17bb8558cb852b358c1b8c2e558c1b85a92f501b8c2e5500d1b8d4d5517bb8d4d55b8d4d52b3500d8c12558c127b55127bd4d5500da90b855a907bb855a98cb853500d70d1b85570d17bb85570d127b5500d193db855193d7bb855193d27b552cd1b8535017bb855c0da9019d85a90ec19d8501b8ec5500d6a1b8556a17bb8551b0eb853500d149b8551497bb8558c1b853504d149ec55c0d149d2d55dbd119535c0da9491955a949ec1955]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 6) (nx := s24_x_3) (dH s24_P 36 18 [0xbbdaddd29fe8dd00ab44d400]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 43 = s24_d_4.length := by decide +kernel
def s24_d_5 := dS 917 [0x7bd79d0125679d012526d6e8d01534c62ed125ead3632d12eb5367932d125361272e53532d125ead36a932d12350f9d5d235edd02535edd0123532df9123584e01b853600d01b855017bb855017bb85363a01b85360b852b358c1b85358c01b85361b8d4d535bae01b853600d012b8560127bb8567901b85368c12b853612b8d4d53600d0f91b8560f917bb85696d01b85368cf91b85360f9127b56a90b85357970d1253612bfe53570d96d1253670d1dd153570d1b853570d12b85362cdf91253696d193d2536193db8535193d2b8536c0d04d0125604d012ec56c0d012d2d56012d2dec56c0d01195d8601ec195d8601b853501d2d19d836c0da9021956a902ec1956a9019d835a9012ec5602d2d2b350f912ec5601b8195368b01b85360f912e1e3680d012526d6015ee253680d0125e7d6790197d536a901297d360f91297d360fa61e25366a1b85356af91b85368cf912536f91b0e25366a01b85361f1e4953512362f535b7e12535149b8535c0d1491955149ec195504d14919536149d2d19536a94919535491952b3558012526d60111e2d836012e72f5360125a82f36012ebd2e360131deb536d4e0131d53601062f31d536b4e0131d5360162e31d536790131d53660131d536]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 43) (nx := s24_x_4) (dH s24_P 36 347 [0x3fed0e242e61e21e199291e299221166114122e166118b9b15fe3bfc7a7a8b4e7acc14fe01feecdd7ad31911dd191100fe11fedddbddd0e3d7a1e3dd3da3d1e3da10fe87c0bfe080ffedc2afe6c1dd338d4cb1a9bbcac0cc0efe9ceadb0cfe08b0dfe8cdd9133d31e11e41eeadd11da3fad43da37cb47dd33da3118d43d3bb7a0e480afe5b0e42b7a7b5b6b7ad11da3147b5c06bab011dd11000e10e2a101a20e922992205b42b7ad34411e4dd227da3322da0cfeeada77d45e32e22e6eaea3340e3dd33d0e3221e340afecaca5c0e4caca00e1abb41a1a2b2bab41e02b2bd0e2dd3420dd4433002e22a0e300226e428fe805314145335144344335]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 95 = s24_d_5.length := by decide +kernel
def s24_d_6 := dS 1213 [0x79012537a9601236a9012d836a93a012537a920d02536a920d012360125e7d5a90125e7d6a90125e7d37a90125992f601252b36012f1e5360f9125360125ead2b37012eb52b377901252b37e8d01253620d0252b36a90122b362ed1252b3632d1253532d1252b36790f91253760f912360f912d8363a0f9125370f9252b360f9122b3696d0f91253720d01253620d0f912361dd0f9153601b8535012b85360f91b85360f912b8537a9012536a90f9253670d1253570df912536f9193d2536a98902536890252b36012cfe53644e0125360125582f3615e012536c0d0121956012ec55012ec195674e01253604d01253604d012195370125592f36012d2d536012d2d1953701195d836a90219536a901219537021952b360f91219537890119536a98b0125378b0f912537d0d012eb537d0d79012537d0da901236d0d0f91236012e1e5360fbe1253601dce2536f2d80d0125377980d01253780d0125d83780d0fa12537a980d01236a980d01253780d0f912368980d01253701297d53669e0125360161e25366a20d12536a96a125366a1252b366af912536a96a0125376a0f91253720d1249536a91249536124952b36f9124953614919535f2d5801253758012eb5377958012537658012537580125d8370111e25360125682f3601212e53648012eb5377948012537648012537f9e0125360125d2e360131d53501231d536,0xdbe1253601a0e253654e0125360125e2e36099d1253601d5d25367bd0125d86012526d5012526dd866015d836d7e01253600ce1253679d0125d8370ebe125360125982f36c7e0125360125d82f367920d012537012dfe536a9012eb537a9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 95) (nx := s24_x_5) (dH s24_P 36 1971 [0xd02e102fe1e11e7dd241e2d221144227b23002e22a2e28ad411440e301a2a1100220e4001e4d243e23e66b24aad41120d23470e411440e14e70808800d588080827fe101a1a00e27e30e25e473e142e3714400fe0e10e40882e209fe09fe2e2d4141441e20e70e50e7557144881e12a2a141e1551e30e52e308809a9a1e11e6113e44e9a880fc08fe08fe501a08d577110fe05d034430e4ec1e43e30e43311d8116a1e343e34411fe3e4730e433675516508801e7d71e9dd4141441e20e70e52e7541e14430e4881e177144e308800e30e6a3e6d4492e6110e61e53e420e408802a5e62e40e241e244330020e1a4e22a2a257750880223e60e20e671e45446a6a2a2a42240880441e2ad2ad0e2443375d57d754434408577557750d44375744995754420e69a9a440880330e9a4e633223222e37b230030e80e22e300e2d21e30880332e6ad26a1e240e60e20e66b66332a2a32a3222e3088066d33770e31e2ad2a1e301a1a00d1a1ad04d4dbe5a001a1a004d3d430e03e5a533034433530344330925753358d435331157c19d08800e63d3e31133553554e308805e29e32208803116e650e30e71e52e3140890bfe05d006c05c14401a00ab75592519110e59a08800e19100e12e9a08801d3e24e12e56a6a0e5220e1cacaddcacadd11d4caca2e175e5a4e55a5a1e51e5a08809119dcaca7d11753e714770e50e72e52e5a66,0xc71c1a1102d114e68801e24e67722554e200e18e624fe441e202e188d3e22e10e65442211b1bdd1b1b1e2661b1b1124fe1120fe11e68e5d3e511b1dd3e22e10e60e6a22036fe32fe7101a1e0990e22a2a9910e9d40e90e2a4411991e100e1002e1442a2a1141000c488a191e2d3e138fe211e2110e611e6d5e1d0e40e310033fe31fe2efe812e60e0b991e64e41e140e31e62a2a0e41e101a1a113e304fe3370e32a2a4b10e2a17a7a9dd7a7add9119d7a7a11fb1d112a13b337a7a01fe31193ddd3d1e3088d800d40e2ad7a7a2a9110e91e20e2a13b335d57d3530ffe2adbac2a32add92e1d7a7a0e10e2afb1e3d3330fe332dfe0e3aad41912a2a1129b3dc32ffe1dfe20e11e244220010e84e24e322e1d20e3223e100e1fafa9dfafaea91194fafa2e141418e5d3e592e1dfafa0e1dea11dd3e39b37339133d31e1d880e17711dd1151e3223322110e21007e20011005e21e144088994e62e103e6110e611220010e82e24e3088011be67171151522112a2a0880e14b2a0e1533770e341cfe41afe6eb6603fe3e64e49c64000e1a8e0662cfe414fe4e03c3c43c46e03e41bfe419fe1a1a0018fe6616fe41e00e64e48c040e92e60040e80e9664e4221e4220883e22e15775dd4114cb9112208811000e13e671e4544220883e91e2a4b92a0e915fe240e21e2a49959579752a2add44117fe03b424478b111e0dd11d13b0e1,0xe00e10e02e14e02e311e02e12e0112e61e42e02e10e00e32e03e10e04e31e010eba3e01e902e400441e20885e211222e30e28801e205e223fe24e671e45445e25e18113ffe22000e1ace02e15e04c1113fe3e015b4c11a1a2e03e25e14c1125fe0011001e12e00e15e611880110e02e64e4110e2a1088113e2a4b2a1e12a1e353370e3dd1771e0446e0220eaa440035350e8a0e00e16e03e10e23110e43e01e19e02e13359e03e100311500411008800e12e917e6110e60baba0801a1a03e240e244000e20e2a4e23e102fe2144220011002e22e10aaaa92e2113e222fe0e16e63e321fe1100ee02e17e031112fe3e01e320e11e233228a8a3e24e38a8a0820e11e2332208a3e24e31eba3e22e10e62e6a544220886e20e2a1e3530e2bc2392e10eaa0e11e2a4b2a3e32a3353370e30baba3dfe3cfe08a8a982]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_x_6 := toC16 s24_d_6
theorem s24_n_6 : 128 = s24_d_6.length := by decide +kernel
def s24_d_7 := dS 169 [0xf2d012536012eb5367901253660125360125d8363a0125360fa1253620d012536a901253601252b360f91253689012536012195368b012536d0d01253680d0125366a125356a01253612495355801253648012536]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 128) (nx := s24_x_6) (dH s24_P 36 1115 [0x8a2d22d22d8a8a1dd11c105fe1235fe11cfe1bfe338a8a18fe316fe112bfe12fe39bbcac321e3d0dd8a8a4a4ad8a01d1c1721ffe1d271d05fe153717351011eba0d1babad1c37fe1dbaba6d6711efe171e2661412c39fe1d1d13bfe3afe1434fe11afe666a46a43ad6a6a516a6add546a1146cc49c6a2e41aaaa9daaaa2ad91d12adaaaa10c105fe1dd12a119fe10d1eaa01dd10a0ad2afb1dddd2a2add33aa34b302fe11fc93db0efe8c32a1e371dd533ad735101a1a04e0a0e01a1a011d1d110e0aeb0a0e71a1a0711ec3e0a1e3001e1a00d1d1d1d10aeb1e0a561e75101a1a0e04a4ad0e1ad0d0d4ddd4dd4e0ad0a0aeb0a0a001a1a004ddd4d2e7d0e0a771a1a07474775477541e0acb0a5a72e4de04d4d6e05e59e855887e08855883e5188dd882e248811d11d171472e3a5e53a3a1e51e3a050e80e51e70e5d0e5d0e5d3e5d889d88797d7488d4dd4d97d474e53a3a1e52e3a2e5050e80e51e70e5d0e5d0e5d3e501a1a04e0a001a1a0dddd0e0a771a1a575753a3a7757508804e7008804d4d3e70e1a553a3a553a3a552e3a3e7553a3a550e70e855775577552e755773e508805e3a5e0a3a0a0a0880dddd1e3a0e0ad0a0ad88dd887d7d6688363631e63e53a3a1e52e3a3e507fe50e80e5d0e5d0e570e5d50e72e5188dd887d1174882e1726fe472e3a4e53a3a2e51e3a07fe50e80e5d0e5d0e50a0a1e5dd550e72e5,0x4a4a01ee02e11e02e8113b3e018b81004a4a7e0d0e0d0e0500e81e02e4a0e04a4a06ee02e4a948fe25fe900d0d4e02e817fe89005076e087b86c02ee049fe47fe3efe23fe1e02e803fe701fe1e00e76b7da1e1a001a1a002e1a001a1a000e1a0e72e01a1a004e0a06fe0a0e01a1a0946fe2222fe90e0a001a1a072291e0a0e75b7bb001e1a001e0a06fe0ad204fe9d2fb9521e759004a4ad0e1ad0d0e01a1a6e006fe0a0ad1e0a0e01a1a0d11ffe11efe1d1145fe1121fe10e0a1dfe0a001a1a07751775d71100fe1e0a0e77c714a4a9e04a4a2e0444fe420fe3e02e84842e02e40e0d0e0d6e02e1a500e801ee03e4a1e16e0d0e0d8e05e81113fe3e01e3005070e010b0b9d0b0b69116614143fe42fe12c10c11e69a49a491146dc40dfe9a2e40184810440fe0c17104fe4d17441fe2c15174715418a8add8a]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
def s24_x_7 := toC16 s24_d_7
theorem s24_n_7 : 21 = s24_d_7.length := by decide +kernel
def s24_d_8 := dS 6 [0x12535]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_8 : LevelN true s24_T 8 s24_d_8 := levelStep_fast (nl := 21) (nx := s24_x_7) (dH s24_P 36 42 [0xd4a4add4a4a0ad0ad0ad4a4addddd0add0a3a4a4ad3ad3ad3addd3a0a3ad3ad]) s24_cfg s24_l_7 s24_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 9 := lowSearch s24_B s24_l_8 (by decide +kernel)

def s25_T : Nat := 273875066503888876
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s25_B s14_B s14_L (by decide +kernel)
def s25_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,5,6,7,8,9,10,11,12,13,14,15,18,19,22,23,24,25],[0,1,4,16,17,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,8,32,64,128,256,512,1024,2048,4096,8192,16384,32768,262144,524288,4194304,8388608,16777216,33554432]
def s25_QM : List Nat := [1,2,16,65536,131072,1048576,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_6 := dS 6 [0x12535]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s25_P 1 1 [0x22ee]) s25_cfg (LevelN_nil true s25_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 7 := lowSearch s25_B s25_l_6 (by decide +kernel)

def s26_T : Nat := 765869909746969248
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,1,5),(3,1,9),(4,13,29)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s26_B s15_B s15_L (by decide +kernel)
def s26_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[5,7,9,11,13,14,15,21,23,25,27],[0,1,2,3,4,6,8,10,12,16,17,18,19,20,22,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [32,128,512,2048,8192,16384,32768,2097152,8388608,33554432,134217728]
def s26_QM : List Nat := [1,2,4,8,16,64,256,1024,4096,65536,131072,262144,524288,1048576,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_6 := dS 6 [0x12535]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s26_P 1 1 [0x24ee]) s26_cfg (LevelN_nil true s26_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 12153223769227848864
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (1085102592571150095,4,[1,0,3,4],false) := mkSlice (w := 0) s27_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (14757395258967641292,4,[0,3,2,4],false) := mkSlice (w := 2) s27_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s27_B s17_B s17_L (by decide +kernel)
def s27_Z : List SliceD := [(1085102592571150095,4,[1,0,3,4],false),(14757395258967641292,4,[0,3,2,4],false),(18374966859414961920,4,[0,1,2,4],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[5,7,10,11,13,14,15,19,21,23,27,29,31],[0,1,2,3,4,6,8,9,12,16,17,18,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [32,128,1024,2048,8192,16384,32768,524288,2097152,8388608,134217728,536870912,2147483648]
def s27_QM : List Nat := [1,2,4,8,16,64,256,512,4096,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 3 3 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[1,0,2]]
def s27_d_4 := dS 15 [0x6bd012356a01535]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s27_P 3 0 []) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 2 = s27_d_4.length := by decide +kernel
def s27_d_5 := dS 6 [0x12535]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 2) (nx := s27_x_4) (dH s27_P 3 6 [0xd21e0d1]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 17215830639940135616
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (1085102592571150095,5,[0,3,4,1],false) := mkSlice (w := 0) s28_B s19_B s19_L (by decide +kernel)
def s28_Z : List SliceD := [(1085102592571150095,5,[0,3,4,1],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[6,7,9,11,13,14,15,17,19,21,22,23,25,26,27,29,30,31],[0,1,2,3,4,5,8,10,12,16,18,20,24,28])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [64,128,512,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s28_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,65536,262144,1048576,16777216,268435456]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_5 := dS 6 [0x12535]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s28_P 1 1 [0xe]) s28_cfg (LevelN_nil true s28_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def stop_T : Nat := 4556004731214399624
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,19,23),(3,16,24),(4,7,23),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (18374966859414961920,9,[0,5,4,1,2],false) := mkSlice (w := 8) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (71777214294589695,8,[0,5,4,2,1],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (281470681808895,7,[0,3,1,5,2],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (6148914691236517205,7,[4,5,3,1,2],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (12297829382473034410,7,[3,5,4,1,2],false) := mkSlice (w := 1) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18446462603027742720,7,[5,3,0,1,2],false) := mkSlice (w := 16) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (1085102592571150095,6,[0,3,4,1,5],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (3689348814741910323,6,[5,4,0,3,2],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (280375465148160,6,[0,5,1,2],false) := mkSlice (w := 8) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (67555025218437360,6,[0,5,4,1],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (12249977906276641280,6,[5,4,1,2],false) := mkSlice (w := 9) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (17294086455919964160,6,[0,5,4,1],false) := mkSlice (w := 12) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (16557098929935,5,[0,5,1,3],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (71776119077928960,5,[5,0,1,2],false) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (1080880403494997760,5,[4,0,1,5],false) := mkSlice (w := 8) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (6124988953138320640,5,[4,5,1,2],false) := mkSlice (w := 8) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (6148914689804861440,5,[4,3,1,2],false) := mkSlice (w := 32) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (3435973836,4,[0,3,4,2],false) := mkSlice (w := 2) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (225176545447116,4,[0,3,5,2],false) := mkSlice (w := 2) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (281470681743360,4,[0,3,1,2],false) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (71777214277877760,4,[0,4,2,1],false) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (3674993371882992384,4,[5,4,0,2],false) := mkSlice (w := 8) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (3689292520605548544,4,[5,3,0,2],false) := mkSlice (w := 16) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (18446462598732840960,4,[3,0,2,1],false) := mkSlice (w := 48) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (730144440490,4,[5,1,2],false) := mkSlice (w := 1) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (1030792151280,4,[0,1,5],false) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (16492674420480,4,[0,1,5],false) := mkSlice (w := 8) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (186916976765440,4,[5,1,2],false) := mkSlice (w := 9) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (263882790727680,4,[0,1,5],false) := mkSlice (w := 12) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (45036683478958240,4,[5,4,1],false) := mkSlice (w := 5) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (11529390970613309440,4,[5,4,1],false) := mkSlice (w := 13) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (2852170240,3,[1,4,2],false) := mkSlice (w := 9) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (3422604288,3,[0,4,2],false) := mkSlice (w := 10) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (224300372118528,3,[0,5,2],false) := mkSlice (w := 10) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (280375465082880,3,[0,1,2],false) := mkSlice (w := 40) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (47850746051952640,3,[5,1,2],false) := mkSlice (w := 17) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (71776119061217280,3,[0,2,1],false) := mkSlice (w := 48) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (1229764173535182848,3,[5,3,2],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (6124988951712235520,3,[4,1,2],false) := mkSlice (w := 40) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (6148820866244280320,3,[3,2,1],false) := mkSlice (w := 48) stop_B s2_B s2_L (by decide +kernel)
def stop_Z : List SliceD := [(18374966859414961920,9,[0,5,4,1,2],false),(71777214294589695,8,[0,5,4,2,1],false),(281470681808895,7,[0,3,1,5,2],false),(6148914691236517205,7,[4,5,3,1,2],false),(12297829382473034410,7,[3,5,4,1,2],false),(18446462603027742720,7,[5,3,0,1,2],false),(1085102592571150095,6,[0,3,4,1,5],false),(3689348814741910323,6,[5,4,0,3,2],false),(280375465148160,6,[0,5,1,2],false),(67555025218437360,6,[0,5,4,1],false),(12249977906276641280,6,[5,4,1,2],false),(17294086455919964160,6,[0,5,4,1],false),(16557098929935,5,[0,5,1,3],false),(71776119077928960,5,[5,0,1,2],false),(1080880403494997760,5,[4,0,1,5],false),(6124988953138320640,5,[4,5,1,2],false),(6148914689804861440,5,[4,3,1,2],false),(3435973836,4,[0,3,4,2],false),(225176545447116,4,[0,3,5,2],false),(281470681743360,4,[0,3,1,2],false),(71777214277877760,4,[0,4,2,1],false),(3674993371882992384,4,[5,4,0,2],false),(3689292520605548544,4,[5,3,0,2],false),(18446462598732840960,4,[3,0,2,1],false),(730144440490,4,[5,1,2],false),(1030792151280,4,[0,1,5],false),(16492674420480,4,[0,1,5],false),(186916976765440,4,[5,1,2],false),(263882790727680,4,[0,1,5],false),(45036683478958240,4,[5,4,1],false),(11529390970613309440,4,[5,4,1],false),(2852170240,3,[1,4,2],false),(3422604288,3,[0,4,2],false),(224300372118528,3,[0,5,2],false),(280375465082880,3,[0,1,2],false),(47850746051952640,3,[5,1,2],false),(71776119061217280,3,[0,2,1],false),(1229764173535182848,3,[5,3,2],false),(6124988951712235520,3,[4,1,2],false),(6148820866244280320,3,[3,2,1],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(0,[(0,0,3)]),(0,[(2,0,3)]),(0,[(0,0,4)]),(0,[(2,0,2)]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(3,3,4)]),(0,[(0,3,4)]),(0,[(1,2,3)]),(0,[(3,2,3)]),(0,[(0,1,3)]),(0,[(3,1,3)]),(0,[(2,1,3)]),(0,[(1,1,3)]),(0,[(3,2,4)]),(0,[(3,1,4)]),(0,[(0,1,4)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(7,[(2,0,2)]),(5,[(1,3,4)]),(25,[(0,0,1)]),(0,[(0,0,3),(3,3,4)]),(1,[(0,0,4)]),(5,[(3,3,4)]),(0,[(0,0,3),(1,2,3)]),(0,[(0,0,3),(0,1,3)]),(9,[(2,1,3)]),(1,[(2,1,4)]),(5,[(2,0,3)]),(0,[(2,1,3),(0,0,3)]),(3,[(2,2,4)]),(7,[(2,3,4)]),(16,[(2,1,3)]),(3,[(0,0,4)]),(0,[(3,2,4),(0,0,3)]),(3,[(2,0,4)]),(5,[(0,0,4)]),(0,[(0,0,3),(0,1,4)]),(5,[(2,0,4)]),(0,[(2,1,2),(0,0,3)]),(9,[(1,1,3)]),(24,[(0,0,2)]),(1,[(2,0,4)]),(0,[(2,0,3),(0,3,4)]),(9,[(0,1,3)]),(0,[(2,0,3),(0,1,3)]),(0,[(2,0,3),(2,1,3)]),(0,[(3,2,4),(2,0,3)]),(0,[(3,0,3),(1,1,3)]),(1,[(0,1,4)]),(0,[(0,0,4),(0,1,3)]),(0,[(2,1,3),(0,0,4)]),(2,[(0,2,3)]),(4,[(1,1,3)]),(4,[(3,1,3)]),(0,[(3,1,3),(1,0,4)]),(9,[(3,1,3)]),(4,[(1,1,2)]),(1,[(1,1,4)]),(0,[(3,0,4),(1,1,3)]),(1,[(3,1,4)]),(0,[(3,1,3),(3,0,4)]),(0,[(0,0,2),(0,1,3)]),(0,[(1,0,2),(1,1,3)]),(0,[(3,1,3),(1,0,2)]),(0,[(2,0,2),(0,1,3)]),(0,[(2,0,2),(2,1,3)]),(1,[(0,0,1)]),(0,[(0,0,1),(0,3,4)]),(0,[(3,3,4),(2,0,1)]),(0,[(3,2,3),(0,0,1)]),(0,[(3,2,4),(0,0,1)]),(24,[(0,1,2)]),(1,[(2,0,1)]),(0,[(2,0,1),(0,3,4)]),(3,[(3,3,4)]),(0,[(2,0,1),(1,2,3)]),(0,[(2,0,1),(3,2,3)]),(0,[(2,0,1),(3,2,4)]),(0,[(0,3,4),(1,1,5)]),(0,[(0,3,4),(2,1,5)]),(0,[(0,3,4),(1,1,3)]),(0,[(2,1,3),(0,3,4)]),(3,[(1,3,4)]),(0,[(3,3,4),(1,1,5)]),(0,[(3,3,4),(2,1,5)]),(5,[(1,0,3)]),(0,[(3,1,3),(0,1,3)]),(0,[(0,1,3),(2,4,5)]),(0,[(0,1,3),(1,2,5)]),(0,[(0,1,3),(2,2,5)]),(0,[(2,1,3),(0,1,3)]),(0,[(0,1,3),(1,1,3)]),(0,[(0,1,3),(0,2,4)]),(0,[(3,2,4),(0,1,3)]),(0,[(3,1,4),(0,1,3)]),(0,[(0,1,3),(1,1,2)]),(0,[(3,1,2),(0,1,3)]),(0,[(1,1,3),(0,0,5)]),(0,[(1,1,3),(3,0,5)]),(0,[(3,1,3),(1,1,3)]),(0,[(2,1,3),(1,1,3)]),(0,[(3,2,4),(1,1,3)]),(0,[(1,1,3),(0,4,5)]),(0,[(1,1,3),(1,1,2)]),(0,[(2,1,2),(1,1,3)]),(0,[(3,1,3),(2,1,3)]),(0,[(3,1,3),(3,2,4)]),(0,[(2,1,3),(2,4,5)]),(0,[(2,1,3),(1,4,5)]),(0,[(3,2,4),(2,1,3)]),(0,[(3,1,4),(2,1,3)]),(0,[(2,1,3),(1,1,2)]),(0,[(2,1,2),(2,1,3)]),(0,[(0,1,4),(1,3,5)]),(0,[(0,1,4),(2,3,5)]),(0,[(3,1,4),(1,3,5)]),(0,[(3,1,4),(2,3,5)]),(1,[(2,1,4),(0,0,4)]),(1,[(0,0,4),(0,1,4)]),(10,[(1,0,2)]),(29,[(1,0,1)]),(27,[(0,0,2)]),(1,[(2,0,4),(2,1,4)]),(25,[(2,0,1)]),(1,[(2,0,4),(0,1,4)]),(29,[(3,1,2)]),(27,[(0,1,2)]),(1,[(0,1,4),(1,1,4)]),(1,[(3,1,4),(2,1,4)]),(1,[(2,1,4),(1,1,2)]),(8,[(0,1,2)]),(5,[(2,1,4),(2,0,3)]),(5,[(1,1,4)]),(25,[(0,0,2)]),(9,[(3,1,3),(2,1,3)]),(1,[(0,1,4),(1,2,5)]),(13,[(2,0,2)]),(9,[(0,1,3),(1,2,4)]),(0,[(0,1,3),(1,2,5),(0,4,6)]),(0,[(0,1,3),(1,2,5),(3,4,6)]),(1,[(0,1,4),(2,2,5)]),(1,[(2,1,4),(0,1,4)]),(5,[(1,2,4)]),(5,[(2,2,4)]),(9,[(1,1,3),(0,0,4)]),(3,[(2,2,4),(3,3,4)]),(5,[(1,0,3),(3,3,4)]),(11,[(0,1,3),(1,2,4)]),(5,[(2,0,3),(1,1,4)]),(1,[(0,1,4),(1,2,5),(0,3,6)]),(5,[(1,2,4),(2,0,3)]),(5,[(1,3,4),(2,0,3)]),(5,[(1,1,4),(1,0,3)]),(5,[(2,2,4),(2,1,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,7,11,15,19,24,25,26,27,33,35,37,41,42,43,45,49,51,52,53,56,57,58,59,60,61],[0,1,2,4,5,6,8,9,10,12,13,14,16,17,18,20,21,22,23,28,29,30,31,32,34,36,38,39,40,44,46,47,48,50,54,55,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,128,2048,32768,524288,16777216,33554432,67108864,134217728,8589934592,34359738368,137438953472,2199023255552,4398046511104,8796093022208,35184372088832,562949953421312,2251799813685248,4503599627370496,9007199254740992,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952]
def stop_QM : List Nat := [1,2,4,16,32,64,256,512,1024,4096,8192,16384,65536,131072,262144,1048576,2097152,4194304,8388608,268435456,536870912,1073741824,2147483648,4294967296,17179869184,68719476736,274877906944,549755813888,1099511627776,17592186044416,70368744177664,140737488355328,281474976710656,1125899906842624,18014398509481984,36028797018963968,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 196 196 274877906943 26 38 274877906944 (ofL [274877906945,18014398509547520,4294967296,281474976711680,67108864,4398046511120,288230376152760320,68719476736,4503599627386880,1073741824,70368744177920,16777216,1099511627780,72057594038190080,17179869184,1125899906846720,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,268435455]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[16,32,37,29,12,26,25,24,31,33,7,10,39,9,8,36],[34,3,5,67,13,35,85,71,73,81,69,30,27,72,97,15],[93,127,38,11,52,74,94,64,130,186,77,179,76,116,21,60],[95,121,157,28,172,50,79,126,155,53,68,51,173,162,90,1],[99,139,63,108,55,83,124,46,0,149,120,161,131,156,158,47],[101,178,153,165,125,174,48,57,114,180,56,59,140,144,176,177],[41,44,45,129,70,110,40,82,191,66,86,87,168,54,98,42],[43,49,58,113,133,147,14,61,62,132,219,163,2,18,142,175],[197,224,241,283,20,106,154,181,214,216,217,222,245,251,274,356],[578,579,620,668,65,117,137,141,203,209,223,232,234,246,249,256],[257,258,506,539,543,545,577,607,676,702,1082,78,122,169,188,190],[200,202,207,208,212,213,215,220,226,227,233,237,238,239,240,243],[247,248,250,252,263,272,282,331,332,344,351,361,362,363,387,391],[394,400,439,445,517,518,519,531,542,555,588,595,621,658,666,667],[690,694,728,816,23,89,100,194,196,201,205,210,229,231,242,244],[262,265,277,278,279,280,285,286,289,294,321,327,336,337,345,347],[353,355,364,366,383,384,388,390,392,395,397,402,406,407,416,418],[420,421,422,424,426,427,429,434,435,436,441,460,465,470,474,484],[497,503,505,511,520,523,530,533,547,557,566,571,574,575,581,591],[598,610,622,623,627,633,655,661,678,691]]
def stop_d_3 := dS 10 [0x12c1d392f4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (dH stop_P 196 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 1 = stop_d_3.length := by decide +kernel
def stop_d_4 := dS 53 [0x9bd12c1d18512c1d492f185ecd04ab0d459bd712c1d5382925285]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 1) (nx := stop_x_3) (dH stop_P 196 2 [0xd1]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 5 = stop_d_4.length := by decide +kernel
def stop_d_5 := dS 624 [0x670190e266010e124661fd1234659b6d01236a4e126ad3466126ad34694e128ad3466128ad3463812e82f346638086823659013de23635d5901236660d59013665901c9366591a1236638081c936659381236673808236382908253668a38124668a59024668a380824601c4a528467a012c1d46012192f2846012c1d185381c9252860084a2cb0d46ecd04a52846dcd014ab0d46014ab1db0d460814a9adb0d46e0d00813ad467012c1d5738252850292528186b9014ab0d46b9012c1d46b9382528460182d4a546b9012782f4665c3812366a8022818629d3812346017d12284686e01234660151e24664dd0124629d0123b4664b0123b629d06b234667001d2e865900be1236012a7d5286bb012c1d4665870228660191d28466015bc936670fd23469ed02913469ed017834667485b2366e6dfed1346]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 5) (nx := stop_x_4) (dH stop_P 196 53 [0x6a5a5a1aefe1c5aadfe0e14c14c11dd5a110c1f0c6fd5a1ffe22ba0c0f02fe17fe75fe4c1d0e81e12e5a11e2aefe11d5a115a4c]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 63 = stop_d_5.length := by decide +kernel
def stop_d_6_0 := dS 1587 [0x128fe5347790177d5347ccd01695347016977d53476acd012347601277d34798658702376587f0d2347679a023479a0292534758082d25347008202e53476588a0082476580082284758b902528476008f5d2347b90f5d253476587008237658012284758702528601212e5284724d58017834701789fe5347658017834758012c4d34745d01db23476701db23733d01db234765a1db2347670123e2d78970253e2d7670191d347012952f53476008191d3470191d2528477a8cd015b2577a015b2518d76015b218d477cd012518d47d3d670123767015b237d3d0291253702915b2537601f5d23476010ac9347015bc925376015b23187012162f5347c4e012c2d347012c2d292f347012c2dd8347f1d012c2d347012c2df2e3476ded0123476012c2d34739d480253477025ad53479867480237613d748234770fd2534667063d2347063d29253477eed012347480291d83476063d1234748082d2534700825ad534724d480178347480178fad34748178aad53470178262f5347480178d8347648017834748012c4d347a8063d2534704be12534764815b234767480a23477485b25366e6d12346e6dfed125347ab0140d253779ab0168537ab01696853745dab012347986ab012376ab01682376ab0127fe37f5e01682537f1d016823fc701682f2e3fc76016823fc701682d83fc701cb253fc7012b2e5347012ac53fc7,0x67012378d760bfd1234760171e234701dde25347707fd1253767ed01234761ed012347606fd1234759da012537da01252818760147d23470147d2531876a147d2534767042d12376042d12318760191e234767dd01234767012358d76707d0234766ed01234701cde2534707c92d253476bcd01234760101e234767092d2347600892d23476a601228476a012d828476ada125284797e012534707c12a1d5370b9d1253e87090b9d1253798012a7d53700812a7d537590124953746d0125286012a1d52860124952818761d01d9534761d07c2534701fce2534761d02528466bb0122847bb012d82847bb124952847012c52f534701d942e534701242e534765a01c93470178d52f534765a16b234767043d13476043d134187]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 63) (nx := stop_x_5) (dH stop_P 196 166 [0x40e5ad15a13435a5a4341c1c916b0fe1e2a1c1c11baba110eba1e1d121002eba0e18dba1c0eba4fa65a3430bbf376fe13100e5efe77fe1c1e2d1e80e11e1c2e356eaea477fed5a147102fe46fe3115a0ed5a3311eaea5a131315a5a546fe76fe99d0e15a8d1345a6539fe161d16577310ed12e21aefe0e3d310438b336a5a01]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 1553 [0x3476c80123bc76c80178347c8012c4d34764ed012347609fd1234764bc80123760157d23470157d2d83476c8ea2346fcdc8ea253476c8ea12347157d2534ba7659d1234659d881253476764d01247664d00812470151e25466016823b47670123b470291253b476008123b474dd012546b901253b476a80123b476088123b4708812d83b474b01253b6e9e012534754d0125284701ede2534745d6c01234766c0d5d2347676c023476c029253476a86c023476099d6b234760d5d6b23476706b23470296b2534760086b2347b906b253476a806b234760886b23470886b2d8347679c012e876bed01234763ed012347604fd1234760141e234767074d12376074d12318760181e234768dd01234767012368d767f6d023476aed01234760101d24e8769cd01234760131e23477001d25e8667001d2347600801d2347d8d7012347d8d00812347019de25347896dd025347012852f534701221d5315d7012772f534709e0125347012ffe5347012372f534701b4d21d5347083d1c25347015de25347012572f534702ce125347012e62f534760170e23476701a2d3476020e12347e3d600812376008123f4d760081a2d34765dd012347612d702347612d008234760180e234763dd012347062d30d2534703ce125347062d20b5347012672f534767062d23477a19d012537619d01234708825323e4767d6d0123769dd012347,0x390178d8347676d01234776d0181d23473964b0123760dfd123470dc25e2e3470125c82f347018de2534745d0dc123470dc22c5347012172f53476cadc12347a8e01253479ab8e0253479a0c1e53469a0c1e253479a0a5d253470ea2b2e53470eab1e53460eab1e253470ea20b53476701a3d347670ea23476050e12347029ea2534760081a3d34769a00823476bdd012347e5e0125284701a3d2528479a0252846b99a02534756e01253475cd017853475cd01253479a07853469a078253470ea7853460ea782534705fd1685347e9017ad534701687ad53477017d12347017d08123476c80122847012962f52847012662f5347603fd1234724dc80178347017882e534701282e5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 63) (nx := stop_x_5) (dH stop_P 207 205 [0x2133205a15a1315a32fe0e2aba5a32fe38b8b33838b8b345a75a30e5a12e5a880e1311e5a15a1315a32fe0e2aba5a32fe38b8b354efeda375a5ad0e1c31445a5a561311345a5a555a55a553355ffe3b5531d11eea1e3eaea312113147afed13e2da78b11710d3f7d171da7b1fe5ffe5a118bd22d15a10114c35a5a15a379fe1d78fe5a5a3435a78fe443355a1e278fe121d3455a030e5a45a402fe02fe5a45a4]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 1612 [0x9023c5347380823c5347abd0123c28470123cb0d2847012b1d52847e0d013c52847014a3c5284760123c28470123cd82847014a3c5347651d8a01247651d012284751d01c9d234763a7012e8763a01218e8763a381234763a0082318760172d24e87670172d23760172d2318767012338d763a012436d724d70178347017832e534701232e5347e1d6701237670123bc76701783477012c4d3476cd017853476cd01253471a17853461a17825347381253bc63812d7d34650d381534650d38125347381785346381782534724d0081783470178f62f5347600817834700812c4d34762dd0123476ddd012347638fa123473812a2e5347686d0124693e86d012547675c0123765c01231875c38125366012f8d1d6670123d1d702d38125347014ded0e23476a8381234738181d23466a8008231876a80122847a8025281866701cb237601cb23187670123b3d796e0181d234701cb25373e78963812347893812d834789a8382534789738253471a1216d5347381216d5347e1d89702537897078534701d921d534701d9ac534738012ac5373812ac5366381219347601219284744d1a1253476388812347388812d834720d3888253473888219534733d3812346738882534744d38125347088253bc18744d0253f847a3ea6d015347a6d015348b2f733d01f0e23474b0125363e7390178fad34739178aad53470178fee5347,0x812f82f284701c5d25284785d0125284775ee0d00812847e0d0182d5284700814ab0d463cd00814a28470084a2c52847dcd014a52847014ab1d528470814a9ad5284700814a2b0d47e0d00814a5476e0d00812847600814a2847008123ad28475902528463808252846670122867012d8286702912528770121b52877a701252877012528cc767012284770252818602912528470121b5284700814aeb5473cd00814a34700814a092f3470084a2c5347014ab1d53470814a9ad534700814ad83477900814a547600814a347008123ad34768a0122847b91a125347b938125347b959025347b9380825347abdb90122847b9012b0d2847e0db90152847b9014a528476b90122847b9012d82847b90252841870182d252847b9012882f2847b901c9d228475]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 63) (nx := stop_x_5) (dH stop_P 215 346 [0x175fe612a102fe62efe7efe64dfe5a40fe2efe1ffe22a2a22efe2efe2b3fe0b0b21e2efeb2fe20e4f0e22efe2efe27ffe3e202fe42efed0c1f4dd640fe5a1ffe22bad1c1cd0c0f42efe10b51fe1c1c261c0b61c2efe440fe02fe67efe02fe42efed02fe54e5a12e2a10e5a147fe10e27dfe0e202fe02fe5efe3b5a5a02fe02fe1e1d75fe175fe75fe17fe17fe882e117fe160fe117fe13e5a0e1d10e22a2a60fe11d15a0e11e1ffe45a1ffe1ffe4424ba1ffe1ffe440fe45a55a6556315a6a6a5a117dfe015a115a51fe265a0bdf65a4dfed40fe5a1ffe1ffe1d3b1d1d15a5ad5a110112e1c22e1c43b3b5a430e13b3b1e5a15a1310e5a0e10e90e25a1e10e21e2a7efb5a11e2a5a15a145a45a55a4450fe5a1164750fed10e20e10e5a1e50e65a1317cfe5b5b0e5a14ffe4c4ffe4c74fe74fe1174fe74fed2e174fe0e12234fb0fb0e10efb1fbfb1d1fbfb5a5a5b5b225a1201e2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 := dS 1541 [0x73812382f34645d3812346128ad53466381682347638169234763899d123476381d5d2347381251bd3698381c92537381c92d834735d381234635d381c92347381c9203e347660d3813466381c93466381c92347987382536673823467382d8346738292534773821b5347673812347382912534738121b5347012072f5347c8d0081d93470081d90bd347008d9b7d534701d9b72f53470081d9d834701c25328470182d685347e901b1d53470168b1d5347600890d234760194d234760081d93476cdd012347008124ad347600820b347600822c3476012b1d34714d608123476081241d34760086823187659023465902d8346fbd590253470dd5902534765900823473808259b36380868253663808234638082d8346660d0081318760081c931876590123665901253759012d836590111d253759c9e012537fbd590125370dd5901253766e5901253760d590125375901c92537659012318761a08123187591a1253638081c925376380812318759381253660081c934765901234761a0812347638081234738123c534767008231877380825360290825318768a01241878a38125468a01c5d25478a85d01254768a008241878a59025468a3808254668a70124701c2528467a012d82847601682284760d01252818701c92528187601228186012d8281861a12528186381252818601c92528471a1252846381252846,0x29efd153470106d1b53470efd1534667020b347b6d22d012347613d22d123476708fd1347e6e701234723db6d01234701ade25347623df0d123471fd125346670121e2476701208d4702912508d470121b508d47d6e701e5d3476701e5d34701e5d1b53470961241d347601a1e2347675902347590292534759021b53476759012375902912537590121b537590f0d1253707c2d8318638012b2d537380a0d2534709d01254c47126ad5346607c23186609d012347603d012318761241d341876701c93471a1c92d834735d1a1c923471a1c9203e34761a1c934661a1c92347671a123471a29125347f1d38123463812b2d5363827d2534638a0d253462a3812d834]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 63) (nx := stop_x_5) (dH stop_P 232 416 [0x9a11365fe45a43351165fed115a2e15a0e1d0e1995a5a90e4c1e91199d90fdf1e6a90e5a3b3b0e5a9933da43d340e5a15a5a1e130e15b5beaeafb0e1fb1fb990e2fb4e1fb188fe5b5b1e2a5a5a0efb9d953fe0e6a2264fe6adadd5a1002e5a5b5beaea5a15a5a1eea4e5a85fe11eaea15a101e90e10e5a48fe11eaea3e95a5a8b5e15a184fe148fe184fe5a2e145a4aa4aa326a20e5a45a455a45a5a40c3f4ba64fe6a1e15a5a105a182fe5a0e2a15a13e26a6a64fe190e104e1000e5ad5a48fe81fe0e5a11eaea4e6a15a5a1e11e8b63fe5a52fe5a85fe3e13b3b01d163fe152fed1ddb5feb4feb5fe5ad185fe1161fed48feb4fe5ad10045a75a48fe83fe5afbfb5a48fed0e147fe3e284fe1e160fed64783fed112e282fe81fed16a1d114e211e1cd1c0e1d62fed5a1215a5a0e1261fe2e5a3b5a5a4ffe3b1e5a10e5a11dadfe1adfeadfe5a5a0e14c0e14c112e5a0e12a2a121fe222e2ad0e5a147fe10e2121e2a0e5a12e5a115e2a10e5a147fe12e212e2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 := dS 542 [0x87e01d95347011cd9534707c1c2534766d0abe1534735e66d01534707c20b5347000e20b53470c60190d2478bd601246601e0e23476add012347601222e347601292e347012efe5347c8d701d9347701d90bd3471cd70d9534770d9b7d534701d9a52f5347701d9d8347e9701d953710d7970534739d016853477095d69534710d70695347e90187d5347016887d534767073d2347670194d2376701d934770124ad347670129be8710d6702347603d70123767012388d756d670234767022c34714d6712347671241d3470cd6012347601287d3479867052d12795e7012347f3d6052d124785e70106d347670106d34767090d234770190e256634d7012e87634d012e4d47010e12546702505de86]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 63) (nx := stop_x_5) (dH stop_P 257 42 [0x101133da5a49c09c4623b5a5a0e43467fe66fe02fe02fe67fe0e811d5a66fed12e5a12a1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ (stop_d_6_3 ++ stop_d_6_4)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 stop_l_6_4)))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 652 = stop_d_6.length := by decide +kernel
def stop_d_7_0 := dS 1684 [0x340801f5d25347010ac92534086010a2341808015b25318701e9d25341808600810a23408010a252847b9010a253408017ee25347010a785347010a782534080880a25341808c6e0125347480140d253408ded0125347012532a2f4748011c2534088ae0125347f1d48016823408480120b53408012c2d534701682c2d53408794801685340848012b2d53408480a0d253474801a0d2534086ae012534748037d25347e948016953408480169685340803d4801253408480122c534080125ad53479864801234086480168234082a6480123408eed0123469874802537797480253408748069253408674802347748052d253408748029253408748021b5340813d748253477063d2534767480123408480291253408063d1253477063d12534087948008253408480086925340864800823473a748025340806be12534750d4801534748017853474801782534086480123f84086a8480123408a87480253408a8480253f84084801cb25340865d4801253408a8480181d2340848012ac534087480219534088ed01253476ca481234764810a23474815b253477480a25347e6d12534698ab012537ab012eb53408ab0168253779ab01253408ab01692534086ab0123476ab01253408ab012d8347ab0111d2534089801253fc70168253fc7601234fc7012d834fc7a8012534fc0801219534fc0875ed012534087ae0125347,0x6580081234085870082537588a012547580125284758b90125340899658012340850d5801534758017853475801782534086580123f8408585c0125375802d01253408658a801234088958702534086580881234085870882534086585a1234701db2eb534087901db25340801db69253408601db2347601db25340801db2d834701db11d253408701db25370fa1db2534088901db2534080881db2534085a1db25347601234e2d7012d834e2d7701253e2d789012534e2d0808812534e2d0860191d34607e012534770191d253408008191d2534080191d195347010a40d253408016ee25347010ad95347010ad925340801bee2534701aee2534755e0125347d3d01682537d3d60123477a015b2537015b6825376015b23478cd015b2547015b2518d477cd015b25340867010a23408d3d70125377015b2537701e9d25340802910a253408096010a2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 652) (nx := stop_x_6) (dH stop_P 196 1670 [0x5ab0fe76fe344dad48b3545a5a50e3dfe4642b9e5b2feeaea3b5e5deda05ee562fe81e00e800803e808d8009ff8b8b80dd4eea3b3b380fe0eeab3fe88eaea88008809ff8b8b80e6f88099d100e1017bfe11d00e180d3e80e00e8d802e83bea4efe3da7ffe9add30e8b39a559a49a9a022d11fe00e0a50fe1e0a77226611343346e01ecb3e00e80e1221132d0a0f8b8b80d3ea0e3beaea0e3b4eea33b0eea88eaea1e27baba2b0e20016eba3342e74e22e2a1e26e2a0e30e1b3e25e3dd2e2ad0e26e2aaaaa20e5239fe39fe2d2e240fed35b5b365566446603d7d7750e3b3354cd8009ff8b8b33130e80c6fca110309a131ad311b1b8811aefe311046fe08033222e10014224de31eea3dada331eea0e3dada37cfe4efe3bdada7afe3da3e3dada2201d2e17bfe000ee2d0e1d110110e0a2e0110014e1a330013227d2e1ade0a1002e21e1ad332e20cef1003e2d3e21e010085331045ffe79feb0fe122110111e8330e10e0d101004d10d5b5b80104deaead3b3b2eea5a5a44334344fe44fe31edadea115eaea31355310100313e8b11da112e8baaaa42e8b331e12e8eaea1b1b40e5a6a886e6a2e2336a6a76fe0c7f0d22dd1e0221e05e5a35a35a5a45a45ad5a9a5a5a35a30e5a3b5a1eda3eea3e5a01ee6a36a6a46ad5a5a886a6a36a30e6a4c0e6a1e5b3e8b0a0a13004d5a5a6a300d0d31109a88434331e40e1ae51e12e8,0x3d1001103300115a5a19e4104feaea67fe5e4deda02ee50e003ee52e12e8d9a114331d3dca114d434334002e5110e42e312442340e72e16eba338e2ba41fe1e06eba2ba1e2ba3e2ba41fe3146644232230e74e2b8a8a5eba3302ee22e32e24e3ce22e32e24e36e26a6a337111b1b0e13e3773389fe5a2e34e71e3cadada5a7e365fe0fff0e30e070e0113311002dfe2dfe337111b1b1e13e31e11e80e1077332e70eaa0fef41e353fe52feeaeadaca5e37cfe6e3d174e146602ee28a3e2d122d11e72e10fdf03fe03fe00ee214d110e31b1b89fe53feea4efeda33dada3d0e988fe12e02e1d110b0b5e27bfe1e264fe0e11e02e89a143301dd1131200487fed1e11e22e14333e1ce286fe31063fe32343d35a5ada5a52fe3da0e9dd1e10e7b1e10e2cbcb2e230045a11fe11fe2ea7baea3b2eba2e16eba21ae23103307910016eba33ae2ba2e16e9216e2ba131166442342e2331e21002e200ee35b5b3b1fe6a6550d0e082fe01ee6a336e2ce5a332a2a472b001e73e030e1b1e36e044224de3177fe4ea84fe41a31fa180e066220e7d0e5d381fed1e01e8433e0113031dd05ffe6a350e8116a3116a6a033881b33211336a6a0e75e1b111a322131b1b1e32210011e7de33dfe3dfe7e2a42e24cc35079fe6a6a0c65886a7110016a022772b2b10014e71e2b772b22bbbb0ebf0e1f0e70e270ebb2e79962fe0cef5a5a5da5ad,0x54fe7111fea67feca87fed0e18bfe22e10e20e171e12212e26e1466ae2d1d12e21227e2a2e166fe1d2e238b8b4ca4caca046711e24e2a6228a8a3e92e25e3d1e13e2a6e941d2e210cf131466440303d3da2e75a46d371e9221221e15e74661e22e13124646603da342e3054f105f343310a4f131e3b8afedada0e37afe3da3353310308341003d1344104080eea5a5a44334b7feea3eaeaca3eda8afeda115eaea31355310030e1da0e9aaaa42e8b333e13e80e1eaea1b1b3d0e92e10e0882e02e810100410100310d11004d0e17e21fe2e5a665a5a435a30e5aca5ab6fe5eea1e5a112e6a5e16a6a45a5a35e17e8b22d2e1105f100221e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 1668 [0x2a1d53700812495318080124952847a7e012534799012a1d53408012562f5347012762f5347017849534761d012534e80861d702534761d008253479961d02534761d0253f84701ece2534777e012534770a9d253470a9d253f847c8e0125347aa7124953408aa0812495340867bb0123408703be12534086bb008123408bb0125284738e012534702be125347012ee253475a0140d25340859e01253475a01d953475a01d925340808be1253475a0130d25340849e01253475a0120b53408012e52f5347675a01234085a02912534085a01c925340865a0123418085a017853475a0178253408a85a025341808a88ed0125340865ac8123475a16b2534798053d12537053d1253e872a053d12534086053d12347053d12538a2f40829e053d1253408980125348d760123448d7a801253448d086043d13467043d1253408043d125341808580140d253408acd012534701253b92f47ccd012534701277d5347795801685340858027d25347580a0d25347f6e0125347580a5d2534758037d25347e958016953408580169685340801202e53479865801234086580168234082a65801234089858702537658702347587029253408587021b53408587f0d2534779a02534765870123408580291253408795800825340858008692534086580082347588a00825475800825284758b90082534085800823c53408008f5d25347,0xda012528470147d2534789e012534701be1253476042d123477042d12537042d125318799042d1253408042d12537a2f4080191e2534760123458d77dd012534770125358d7607d012347707d0253476ed01253470192d2534e80860192d2347bcd01253470101e253477092d2534700892d2534705e0125347fdd01253477fdd012534086a01252847011de25347f4e01253476a01785347012f52f53476a71253fb408701252e53718e012534770125333e7d8e012534767e0125347010de25347012462f5347073d1249534080190d24953408012a62f534701d949534775d012495340807c12495340846d98012537017ce2534798012a1d537012a1d53e87012a1d533b2f408012282f534770124953e8080b9d125347029149534709012a1d537097012495308012862f53479801249531808012a7d534746d008125370081]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 652) (nx := stop_x_6) (dH stop_P 275 1625 [0x20eeb2baba4e230e1332e02e9be3222e32e142215e39e01e34228a8a0e24e3ae235b5b343d37babade6a336e2ba41fe41fe1e21e06eba42d2e2ba41fe31a466443d372e2b6eba3349e011006e3772245e35e04ffe0e3662248e344012e81e1125f9aea3daea835b5b349a09a9a3128f31a4fa4fafa33d3da7ffe124ffaba32fe32fe22ba1e212a2a6eba42d2e2ba32fe35b5b3466446633c50fe0e31b2231edabffe5a5a330eda0e3dadad3e124e070e2b5e21e3114e70e20e733030eba2b1e27722775e01031146177333b3b3e71e3da9aeaeade30e242e10e31b1b0e7884e2a1e31e25e73e39a5a5a0e3b37eea6e3800885a5a1a1e4125f3b124f3b1e41eee3d9a143033134d30045a11fe11fe3c314640d0e011ff0e1ce6a336e23e06e92a2a170e15e7033befe334e044221de30e066224e1122f120fbdfe10e04e11e040c4d331e86a6a3e9c1e234e1331e14e96e31331002e9de31e19fe1e80e19fe2e20e19fe4e20e43e23d04d771005e90e0a7f7922099bbfe3e91e70e9bcfe46da5ad5ada3434dad48b41e19fe4649bcfe3e81e94e1deaea54fe0eea11cf7eea349fe30e10a4f18cfe1399d0e11e061fe80e099d113e06e9d3313e054feeaea3b7feb6fe104f9a35a3da131149a30301d0a6f8b8b80dea54febafeb9fe3eea114f0eea11d0e11e19fe1e2115e2d18bfe10e2b8fe2e81e2d0a6f1113f19fed4e1d4e2,0x8d2e1441144112e800662200ee66e29a9a7e042245e9a5e010e01e2dd1e2d8e2a5a11baba4e2caca0e02e24eca22ae00e64e2a8e66e2445e2a6e54e23e2abe64249e2040e29a0e12e83e9a1e09a9a1e2a9a9a2e02e95e9a3e0229a9a220022331e0229a0e13e842215e9a8e09a3e82e95e9a3e00eca0e14228a8a0e24eca11de000ee66a6a8823e76a141332133230be64e01baba27e71e07e500132f6623eba122331013bf0131f208d33203662e5a6a6a3e2a0e8999a9a3e02e95e9a1e15e041e19c9c0e1006e610e80eba6e71e9c00660d11991e00eba41779c9c0990e10efa2e97efa3e1fafa1ecb01092813af98d9a9a139f3e82245e9afafa9a9a1e8112e99a9a88442e8114b0e102e1331e8d1136f0e0772216e4b4e12e0138fd1e0772240efa1e11fe0efa4e0137f10efa0cbcb3e0fafaca0e8135f2a81e34e02e811ca4e1134fba1e11eca0e4b4e80d12d133f0ebad0e8d19eba8228d12ff81880a823eba12cf2ca3e82246eca0e4b1e8750112911001be67e71001be64ba49e712a2a17e52216623eba133d1d91d002e99a113e9330e81e11e80e9aca2e1dba13e33e1001e61e11e31e70e11eba4e60eba1e2b5e9caca0e92214eca3e12e8999a1e12e90e9a55119a9a10e00e12e8229a0e80a0e81e22efa2e871e24e622667e21e9a3e242214e9a1e12e8434baba734433480412ef43343481e2dd1e2d6e2aaaaa,0x2eba88d13df3e82ebaaa88ebeb0e80e2110e8d2e84222e803388d0e6c0d2e843e90019e55e7440eba0015e5770eba33ba0e27e71e48efe8dfe38e43b143f14af3bde3d10e22e80e43e1331e81e4d2e11e231e01012911e5334411d2e16e90021e11ecb010be4149f5a5a3b148f5abe3d5e86e923313e022d8003e81e41e0c1fe3b441e3146f5a5a3b1e401ee322d80a0a3e81e40ecb822d2e14222e10331e12e81334100d1d91143f5a5a142f1e40e31e4c0fe140f44334401ee3d116e9001330e12e8d10e9222e10333e14e899d0e13e80e4110e42e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 1658 [0x12ac53408aa4b0125340889012534bd40808812534bd4086dd0125347a801253415d088901253415d080121953415d080881253415d08e901b4d534726e0125347701b4d2534080081b4d2534088901b4d5347012472f5347e9083d1253408083d16825340868e012534701ace253470170e253470125323e47012534a2f470130d253fb408c5e01253470120b53fb408e3d601234760123f4d47601a2d346701a2d253408670123fb408020e1253470901253f4d70901a2d253408012535a2f47012536a2f4701a2d25341808e3d008125370081253f4d70081a2d2534086008123fb4085dd01253470c12d0125477a12d01253408612d01234712d702534712d008253470180e253473dd01253477a062d1253408062d1682534086062d123477062d2534719d0125347e3da801253408016de25347e3d08812534080881253f4d408e8e0125347678b012340805be12534768b008123408019ee253476d6d0123477d6d01253760123478d79dd012534770125378d77c6d01253408c6d0081253408649d0123470bfd1253476010ad234776e01253470171e25347da073d1253408da0190d25340899e012534775dda01253408da07c125340807fd1253477da01253e80867da01234087ed0125347096da0123408097da01253081ed012534798da0125318086da01234180806fd1253476da008123408da00812531808,0x121953b470881253b47e954d015347754d0125340854d00812534088954d01534701fde253476c012eb53408796c012534086c016925340866c01234766c012534086c012d83476c0111d25340876c025347a86c0253476016b23476016b253408016b2d8347016b11d253408706b253470086b25347a806b253470886b2534769c0124e8779c0125e87679c0123408bed01253470969c01234083ed012534769c01234180804fd12534769c0081234080141e253476074d123477074d12537074d12531870181e2534760123468d78dd012534770125368d772fd012534086f6d0123477f6d025347aed01253470101d254e8760101d23479cd01253470131e253477001d2534700801d25347aa011c253408aa0120b53408d8d012346aa670123408778e01253408aa6008123408aa01cb253408aa01221d53408aa]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 652) (nx := stop_x_6) (dH stop_P 337 1779 [0x45a11fe11febb993fe888a8a221e34e02e81192fe3e1330e18a8a221e33e291feca148a3443388ddcad166f3b168f333b45a88d2e822e81e2443e83345e270e11e19fe5e812e7312112207aa167f166f771e3165f5a5a55fe1e701ee3110e0bd112e93e31e11e80e0b11d1e18a8a221e30e84e211d0e141e23e14338e2110b0bd1e10e9004e9433112e815ef034c4cd20d22334c4cd1012d190fe3b773315df5a5a3b1e703ee322d2e81e21e30a0e822d1d13e20e0b2e14331e13e85a5a880803310011e47e3445e385a5a8b8b8808022d1012a2a131421e30e20011e2de3c5fec4fe4baba4ba91e06eba3349e04baba4ba4baac02e6b0a0a5eba33ce244c5fe0eea7e4eabaea2eba5e5d1e80e02e91e81e07e63e415af5a5a3bc4fe6eea5e5d11e2a2e06e943313e022d0e92e00e91e09a14346614baca114611e78ffe5a5aba5e43e75e522d1e16e943317e0ba5a5a157f5e47e75e5ba1e86e943313e0d0e10e6b0e0a3e1433ae24aa4c4c121139aaaa12112210e4886ade52112e8aa1213123008aa4c4c144f23d302e4155f04ba9e51e71e01e21125e0d00abf9298efe148fc1fec0fe433143f154f305cfd2e84222e803344002e88b35a153f30aaf4c4c101c3fed7e12241e11e014e6c95a5a116a343da152f5a5a38dfe5a8bd11fe2e0442241e11fe1e088cbcb0cbcb3e04ba3b140f3b314ff305bfdc2fe73fe1114ef,0x3e4eaea2e43b94fe189f3bbe3d17e20e9441e1331e81e4d1e14e231e011dbe6a33214e2022be4cefe5a5a3b95fe5abe3d5e86e923313e022d8003e81e41e09a12331cdfe3b441e3185f5a5a3b1e401ee322d80a0a3e80e40e89922d1e16e94331e12e83e2accfe13e2a181f2e14e24d94fe5a5a182f5e61e4cbfecafe4401ee311d0e102e27711550e14410e35e211d11e2a0e0a3e14333e14e811d2a2ad14e2a1e92e42e811d2e140e2444e230317110173f1fa171109e517ef5a5a17df5e57eda5e705ee575a75a9ad045a75a75acadca110701179f311070174f3311070229a559a10701010031007710e713e6a17bf12e06e943313e0d00176ad2d003d0300d10ad00275a5a8b8b7005e41e2a1e22e40e1ae51e12e8109a10a994341d1ca4c4c148a3441d221e41144d30e42e21e16e5113e4113e9441e7102d23d372b12d1220e1070e1be743315e00e73e2b0e8a3e1433ce2c9fe13e07e93341e15e00e17b7bae5a331145a5e115cf1e2a02a2ace5a6e412a2a23e0133d1c7fe5e39e521121e3133d1c6fe7735a5a93fe2e34e71e33b5ad5a5e35e5a2eaa3e35a92fe55fe5a5a3bbe39e416df5a5a91fe1e418ee316df9a8843433102fe9ad167f90fec8fe3355fe45a22d822e81e0b2e83342a2a0b0b1e80e5a112e2a1e31e25a5a6a6a431337e03e12215a116e2ce5a332a2a45a11fe0e0211ecb3e01e90cb345a300,0x1e11e5c5e03fe110e03fe11e0cfe22dd103fe03fe1d120e03e2aaaa20e5b2214e2000e42e11e019a14331d34d11ca113d31e40e12e21142e15e50e20e40e11e41e0cfe06c2332132212113d1226c121219cf3b19af3bdada35a5a775a5a443342eda0e5b3bd535313553b3b121130e1da2e14c5b5b2e1aaaa42e13343e5bda31b1b310d4e8d11e0d132e10e20e135a5a775a5a44334d3fe195f193fd1fedadabffe3edabffedada0e5b5353dd13555a5a211223e1da1e16e93342e1191f0e12e5b11fe11fe0e5bda31b1b5a5a22d3e10e00e8d1004e82201d4e1d1e13e0d136e12200e1000e122dd133110e214e21eea97feea1ebaea44ccfe0eaa2e61e097fe83e2181f2e22e9dcffe95fecdfecbfe4baba94fe18ff3d1e86e923345e235a18ef300d0e17e02e13345e2ea343dad0fe5a5a396fe5a00dde6a335e23e04aa3bcafe3b318cf388d83e2a0e0a3e823349e244ea0e4cffe96fe]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := dS 1639 [0x125340869a0123479a0cfd1253408980ea253470ea68253472a0ea2534760ea23460ea253ea2f47fcd0ea253470ea16825340860ea12347701a3d2534086701234ba0870ea25347050e12534702912534ba080081a3d25340860081234ba089a00825347bdd01253470125284ba7b9012534ba08999a02534701253d92f4701a4d2534ba0801253ca2f470178534ba701782534ba089a0253f8470ea253f847a89a025347a80ea2534701c0e25347a801c0e2534089a088253479a08812534080ed01253470ed0881253408a80881534ba0855d8812534ba08c80140d25340879c8016853408c8012b2d53705fd125347c8012532bd7e9c8016953408c8016968534080127ad5347986c801234086c80168234082a6c80123408017d1234667c80123408c802912534086c80081234088ac8012547c801252847b9c80125340807be125347996c80123408c801a4d25340803fd125347c801253bc750dc8015347c801785347c801782534086c80123f84084ed01253475cc801253702dc801253408018ee253476a8c8012340809fd1253470fae125347c8012ac537b9e01253476c80881234084bc80125370157d253476c81234ba7c8ea25346c8ea125347c88812534ba0859d125346664d01246764d01254764d00812547e901253b470168253b4760123b46012d83b46701253b470081253b47a801253b478901253b47,0x396008123408398a012547390125284739b901253408e7e01253473901a4d25340814e01253473901253bc73950d015347390178534739017825340801253ba2f47395c0125373902d0125340801ce125347396a8012340839a80181d2340876d0125347a876d0125340825e012534739012ac537012972f5347396088123408394b0125370dfd125347396ca1234739ca881253408012a72f53470dc12eb53408790dc12534080dc16925340860dc1234760dc12534080dc12d83470dc111d253408cadc125347601b5d2347601b5d25340801b5d2d834701b5d11d2534080125792f34706e012534710d012534ba080120b534ba080a5d12534ba080137d2534ba08601a3d346989a0253479a068253472a9a02534769a02346f3e9a0253479a02530a2f479a0cfd2534717e9a0253472a9a0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 652) (nx := stop_x_6) (dH stop_P 421 1983 [0xfe1d4e24d8feca50a194f311330117114e70e03e123315e245a5a5da5a1c0f5a35b5b34aaaa550d0d991e2a778e9338e2111bcf1e11e20e8a8e21e2a1e16228a8a0e20e30e1b5e23e3d11e2a1e14228a8a0e2aa11550e141d4e21bbf1314aaaa5566440d0ead3d3dae0fe5a5ada45ad77511d0e15e2a00e250e130e13345e2711e20b0b221e72e2b4665e27e74db7531146077e2b00222e7433ce24d7fe19af193fda3da41b8f43506dfd3e177227711550e12001e12e3c4e32e24e3ae232e82e15e1b11882e33e12244e30e3c3e0cfe98feea4d6fe433bd1fe4da1b6f413522d2e1d5fe1e240e10a0a7e83311dd3001e20e720e5220e3c3e21b1f3e23e5adffe3ddfe1b0f3eea1e3dada9e6a1e03227d2e1a0e02e21e1ad33206ee0d1e12e22e1332de02311aff0d9e6a1e032a2a7d2e1a2e12a2a72e133d03ee01e41aefeaeadcfe1e49e712ee5d0e11e8223e146612e02e9d8e14666e21e6bd0e20110e03fecccc03fe2e10ecc3e03fe1e12e810e00c0cdbfe0e11e0caa115b5b115a5a2e11e034fe0e81e5a03fe5a5ad3eaadafe5a5ad9fe1eaad7fe03fe03fed6fededa5e5a5b7eaa1e1bfe7e5b18b8b11e1bfe0eaa1e11e1bfe2e103fe03fe1a3f03ee5b220e10d0e15e80e0b2e1d03fe03fe13e022d4e1d220e8a3e1d03fe03fe6e2d103fe4e11edbaa115b5b0e120e10e3c0e34fe11220e03fe0e21001e23e03fe4e2,0x3e25e2a2e323defe800872270e32e1b224e31a8082d201246fe11d9f5a5a3b1e71e39a5a5aca1e74e3ddfe01ee3e4fe9a14323319ad49fe1d9f1d8f2008d8007e87222e81d7f3384e08d3e82e22e8332ce09a488cfed9a00235b5b3e3feca141d2f434331cad1d5f3b1d4f75ad0e17711e2fe2a3e11d0f333e82e11e0d9e82242e83348e09e5ad88d0e5a8d81880a8284e2aca4d0aca00431a793e2a4e9332a3e70e2a7e92a2a47be2b64d00431a90aae5a332a2a475e2b7e2a7e5ad2a2a45a32fee1fe2a12a2a1caf2a24e2aba62a2a45a32fed00431a1cbf1c9f034e10e2b2e7331311d1d73e2b7e94e2a0e2b2e7332322d2d70e2b5e2a311331e12e90e33e1b1ce311800872270e32e1b225e31004422400ee3114e30e1b9933100172a2a70e32e1b115e3130e1b39fe39fe1e30e2004422403ee32e1b1200e231b1b314aaaa5503040c35031c8f32e81141e18e1b11883d1e3223e72e2c3e30e21121e34e45fe1e2445e2a40e24cc3551c7f040c6551c6f5e71ebb1e72e2bdd03fe03fe72b22bbbb1210e21e6a3e7bb45a5a5da2e7eaea34dbfe42e38b3545a5a545feeaea4642b9e51c5feaea1c4f09ee503eedaea1aefdafe19cfd3feda3da33da9ad113141a9f9a559a19bfd2fe303071c3feaea3dcfed9fe3b195f3da3dacad71e10e22e72e2b4664e21e734fe0e22e2a122d112e2a1e17228a8a0e2aa11ebeb0e1d4,0x6a2e83345e2384640805a2e86e9336e20e5a1e84e21e2a37e5a4e21e35ad2e2ad7e5a42d4e25ad35b5b3466440806e2a3e82245a80e24e874e2b2e8662e21e838866079e2b2e8338e2073f45a1eef4815a1edf1d5e82242e81e3c332e3cd80224e32e24e36e25e31e10e3662246e3440cfe0cfe4e81ecfeaea32bfe4345a1ebf422d0e80e2880e21e822d1e82e21e80e3c6e25a2e3e5fe5a1b0feaea15a5a1101aff1e1be5111e41e0cfe2d48a2332d22848a0e23d3d4c4cd3442d2285a5a9a33ca45a5a44330e3be5fe3eda0e5b535383553b3b3530e8da2e8acacaaaa2e84334c4c6e8da31b1b3d19e09a33ca45a5a443345a5a2eda2e5b53531355321132e1da1e16e9334115e5bda31b1b3ce6a88476a6a8823e01e6a38804e82244e3221121e01281002310046fe11dbf1dff2d002801002129e4e4fe5a5ae3fe1e416ee32e5a880e16e6a331e82e130e06a6a1e372a2a10e32e1b2e02e11e32a2a331e2a2e38e2b12ad11e703ee31d5f5a5a49fe1e70aee30e5a0e95e2a0e72e2bdd10e3113e70e2a5e92a2a971e2b6e933100172a2a70e32e1b114e310e311331e12e90e33e1b14e31d112a126149fe5a5a1d5f1e75e3ca5a5a9a1e703ee31332e1b1132e5a889e6a336e230e06a6a1e372270e33e1b88082d6e81e30e5a2b2b4e2a2e33e1b6e21e75e31d9f5a5a3b1e75e3dffe0fee34e2a0e2b2e7332322d2d2772b,0x70e5a1d8f79e8668e22e2a80e5a888e2a2e8284e231e8caca08878e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 := dS 1671 [0x1253bc40889017853478970253f8408a8a6d0153479801221d53701221d53e8701221d534e80801221d532b2f408016921d5347980125343e7012d62f5347012c72f534701d9195347012ac534e808012ac535b2f4085bd70125377012ac5370130d2534702911953470970219537012872f53470120b5347012ac5318701c91953473812195347012195284727e012534799012ac5340801781953470cbe12534719e01253470881a0d534708812c53476708812340801216d5347701216d5340860881234180870882534180844d012534744d01253418081a881253471a8812534180838881253473888125341808e1d08812534080881253bc408088253f841808a6d015346984b0125374b01253e874b012534e808794b0153474b0169534764b0123474b012531a2f4089801253c3d7601234c3d74b012534c3d084b012534733d4b01234733d01234c3d755d4b0125340855d33d0123470881f0e2534080881253463e0801f9d2534c3d08ca0140d253408ca0a5d125340867ca0123408ca02912534086ca008123408ca01252847b9ca01253408ca01a4d253408ca01785347ca01782534080881bde2534086ced012347601d9d23470881d9d25340839011c253408390120b5340839012b2d5373901a0d253408a5e012534739012532bd7390122c5340801eee2534739601682340839670123408390291253408,0x2dd0125347670fa12340801253e92f4760fa12341808ddd012534738fa12534760fa12f84786d01254665c012365c2ae012537a6e5c01253765c01234775c0125375c0125318760123d1d60125f8d1d6601234d1d7701253d1d70125f84d1d702d70125340802d012534180857e012534701d0e253476a870123408096a801234086a8012341808a81a125347a8381253476a8008123408a8008253187a80125284701cb2534e808601cb234701cb2530b2f408701cb253701cb2531879901cb253408601234b3d7701253b3d701cb253470181dcb23470181d234b3d7a801253473e0869d01cb25340869d0181d2347b3ea8012534080afd12534b3d08890140d534745e01253478901d95347012b52f534789012c5347744d01253408897025341808891a1253418088938125347893812534180801216d5341808e1d890125340889]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 652) (nx := stop_x_6) (dH stop_P 499 1623 [0x2e51142e100e1d16e9d1223e11fcf23e0cfe5c5c1e11e5c1e15c5cd1222e10e0a8112caca0e0a5e12245eca2e13300e90421e17e5221e1ba1126a6a00ee56e21e422ae53322002448e21e14e50e9b2e25e42e634fa1220e0a662241efa993efa5e0a3030022343b9a3e9fe15a168fe1e2999a9a0e0ae7fe2e0a442245e9a0e0a223300a0a200fe8fe3099331331100172a2a70e32e1b113e321fed5a10e2dd68fe0e2d0e2d11002e2d5a20e5b221ae2d2d5a1315a5a1166021f8f412a12a2a25a14d2fafad224215e3a5e0a2e1232e20e32e21dd142244e3a223323e43e244e22e42e25e45e2442244000e19a9a44119e23e47e52244225e4223e43b3b1ecf98fe3e43e9afafada33da5e522119a9a44111e413e6a2e26e5a2e4fafa0e49a5a5a0e3b3eea5e50e211ee7c3e41e27e40e0a223325e5be43e0a35a5a0e25e522311f3f30302e230e40e21e31f4f5a5a2e25e33e510d110022323088d5a5a6a3000e232238b8b30312e2a3031eea33dada31311443037baeaea30eea3da32eba110e2a2e16eba2a12a1e10e831100335b5b30303ba12a2a2e16eba412a1e11eba1314664430331b1b5eea1e7de31eea1e72e3440eea0e32eea330eea4e30e1b811088331108832e2b3e31e18338110e6a36e6a3e30e21121e30e5a82e2a880e208281101e6f176e6a2e8006a6a882e6a2e736a5a5a35a5a1d4f8835b5b1e89a9a0,0xa5e2a2e7662e29e67e49a5a5aaa69fe5a5a3b45a5e77e522d904e90e06e946643e02be12a2a10e5a6e11e2a469a11461640a7d60045a141e1de51e1223301de533d1edb0e299112230edb4db3030439dfe211ffafa9a9a07bf4cca34216f3218ffafa9a9aecfe5a72fe0e33e12e90e32e1b21fe21fe3e3d0e11e920cf0e10e3c1e12e9d115b5b0e120e11e3c216f4edfe4b4c11d2e1214f915e920e11edbd0e1d10a0a1e10a1e11edbaa11ebeb0e120e128821cacabe49dfeecfeca44b4b0eca43da3da5e51caca4411d0e9111e841e1441e144d0e19e90623e45e4bcaca211f2eea5e522d2e124fe24fe001140e10beedcce5be1d3102ee55e15a5a1131308820ff5a5a6a031d303033111e42e15a5a11e49e31185a5a8113c3c0300100e11e41e10e40e26a6a00ee66e21e4229bfe0026e54e203ee60209e233116e40a00e2ebfe3220af22ddebfe2d4e21002e25a11214e2d3209f220ddeafe1066440212a12a2a31e49cfe23e612a2a26e54e2d2d4e7fe442e12e40e3a4e9b2331e2112e61e22e60e1335e23e6222e6221e67e20e1662669bfe0e24166d01ee61e2333e612e2a1e31e201ee65e13110de62e5c990e15c5c0e230306009afe6e59c9c0e422ba66010e69afe166266d1e9a2e02e1229a0e12e8330e133110e80fee8c114e5114338824fe1222e95e1662216e4b7e10300beeec11220efa4e1fafa11203f1d0,0x11d6e13e0a3e13345e26afe69fe5a2e0aae92a2a45a5e92e2a643b224f9efe5a7eefe22d96e0a8e6a3342e9330d992e221df6a6a006e6a21af2d8e262e421cf5a46bfeaa40eaa0e62e1461d2e4a9e0a12712e7663e2d212e96645e29e49e75e43b6afe9efe3b1e702ee572e6a2e8662e25e871e13e70b0b221e72e2b4661e12e85e46afe3b9efe3b1e77e4aa9a5a5a1e77e5d0e81e0b7e9466114e84e966114d2e971711d12e21e12e66e469fe5a5a3b0e421cf3e4de702ee55e5a2e7b662a2a43e7bd2e4a11e7b7e0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 := dS 1626 [0x2847b90125328408b90081c9d2340800823c53418080123c528470123c53284080960082347651d00812340851d8a01254751d0125284751db90125340851d0123c534086008167d234080167d252847b90167d25340863a0124e873a70125e8763a701234080963a01234083a012518e8763a0123418083a3812534763a0081234083a00825318760172d23470172d254e8770172d25370172d25318760123438d770125338d77089d1253408089d1253418089901c2534746e012534799030d2534724e012534701253f92f470125fe534799670123408991a12534799381253479963a01247601233bd47012d833bd4760123436d7012d83436d73a0125436d7e901a4d534736e0125347e1d012d8347012d83bc470c0125bc47010fe25347095d253f84701c253f847012539a2f47084d253f847030d253f84701253da2f47d5e01253474cd017853470178534ab2f724d01783460178fad34601782c5347e4e017853470178aad5347e9017853470178534cc70178d83464cd0125347e1d601234760123bc470c6012f84760178346012c4d346e1d7012537701253bc750d701534770178534770178253408670123f84080950d015347090178534709017825340801253aa2f4701253bc18750d0153418701785341870178253418081a1253f847381253f84750d0081534700817853470081782534086008123f8408,0x1a081253187380812531870081c92534086008123418085901253471a0812534738081253476700812377029081253087008121b53087a700812530870081253cc0867008123408700825318702908125340868a012468a012541877a8a0081254088a0081254cc0868a00812478a0082541878a701254768a008123408e9012528477a012528470125284cc7016825284760122846012528186012528418700812b0d28477a00812528408008125284cc08e0d008152847e0d0081252840800814a5284700814a2528408600812284700825284187701252867012528470c00812528408e0d0081534700814a534700814a253408790081252840800816925284086008123284088a01252847e9b9015347b901253418086b9008123408b900825341808b9701253408b90125]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 652) (nx := stop_x_6) (dH stop_P 550 2154 [0x11e65e21e10e93e6112e63e9333e2a6e531e5a32a8e42a4ae2a3e43e26e2a5e43e900de5a1e642a4e61e2a110e42e16e53111e0c443e1330441de51e122baba17e50e12e412a2a21e2a9e423af5a5a229f5e4ba5a5a1bff5e4ba10efba47fe1bee51e19e511f2f32fe19e532fe1160fe1e17e522113e644ba112442a2a0e41e22e2a6e54e212a2a17e5221baba2e6fe4eba4baba51fe00ce51e122baba17e50e10e416621e2a08ee51e19e511eff32fe19e532fe117dfe44103ee52e12e85a5a237f0eea13e5a44334ca441eeaae5a1eaa665a5a4f0fe5a45a5aca5a1bcf35a5ada1e5a111e5a0e75a5a664e5a3b3b9e4235f5a5a227f5e4ba5a5a1bbf5e4ba10cfba40fe1eee5234f5a5a226f9e575a5a1baf9e5710bf70daf237f1eafe2e95e2110e0bf0fe0e12e80e8a2e91e2a221e12a2a16e90e2a3313e9a22d2e19cfe12a2a16e941d10e2ababa1235f19a19cfe1466441d1dd02fe9ad45a5a445ad9a1e11e4b6e5a4e21e4b5a0e15e2a2e1214e25a15a1166446603e13e0a3e12215a19e23e2a0a0e5a3e11e91f8f1122ff2a2a112e7b61e97e131e2aeffe2a2a5efa9e5ad1145a4e1231f1e2a9ffe2a2a61145a1d0045a1230f22af4e10e2b2e7331311d1d72e13e7100e1d3e2a5b1e1d11d1d11d1d5a0e14e94e23e16220e8a2e16e23ecad1e1220e14220e8a3e141d6e2227f1ca12148a46644661cad225f45adca,0x254fd015a14ca19a10eca1dd11dddd0a0ad0e0ab8fe0a12a2a1d226baaaa251f0eebd5a2e0a228825caca4ca226b6b226b5aeb4d3b3b13011dddd12a2a16b22d5a115a11dddd7e0a82821b33226b6b226b3d5a0e3b10e5acaca0eea246ff4fe3b3b0eea3d2e8280e27e866ce2d882e2a112886e2a2e8284e2d5b5b1e8caca080833088ea3b7bada0e3b2eba2e86eba281e23e0a111eba285e20a3803300344aaaa3b3b57fe56feaa4f3fe0e41eba52e61e257fe14e20e13e21e1d4aaf2fe23cf5a5aaa43b3b225f10a0a3e6a56fe110a0a20e14e6a2e2aa4d64240f76cfeaa5a5a423df5a11d113e28e6a21213e2240f4aa5a11d1e10e7b2e10e20e144f3fe5e4f3fe2e4f2fe23df5a5aaaca1e75e53e6ad2e4a4e2d17e22e9441e122d3e6a4e19e4aa5a5aca23cf2eea5e522d12e22e99a12661260025a1721e61e13e63361e90ecc9e62e93301e43e2a0e41e2a0e41e2ace52e2abe5a7e61e2a10e0cbe52e9779903b3b224f70e93e2a4e9332a3e75a92a2a2e925e2a4e9294e25a44aaaaf1fe446bfe4aa4e5a665a5a43b3b9a5a5a775a5ada1e5a0e1de94315a5a2e12e85e5a35a5a49a5a5a0e3bf1fe5a1eea1e5a99de6a39945a5a5e91e8b22d8e1003e41e2a220e40e1ae51e12e81e6a5a5a10e8b3e6a2e13340e12e8b2e10eac1e1bfe5e14315a5a2e14e80e5a1e12e2a2e8a11e62e18e60ecc1e1331100e11e24e61,0xeb0e5a112112e2a8e5a0e1c0e2a1c2a2a1c1c12a2a2f8fe2e2a0c0c0e11c0c0cfcfe0e11e0caa11ebeb115a5a3e14e81e5a1c5a5ad3eaafafea2fe5a28cf5a3b1eaaedfe1c1c3bba5a5a1c3f2eba1c1c12efba111fba3b7eaaeb7eaa5e5a3e7bd11d3e7bd5a1d15a58fe0a0a7b6e0a214f2e0ad0e2ad2e25a112c2fe2133f2e203ee5a1c11d12a2a10e5a0e158fe2e12a2a10ad1e2ad3e2a1122280f227af25fed22a2a225fe25fe0b0b27221e25fe259f1c1c0e225fe25fe3e22af9fe425fe1ddf8fe40e22a2a20b0b26220e4dfe7e2fbfe4dfed21cd2fbfe278f4dfe0b6258f1c1c2125fe16ba1fe122d21ffe2fbfed1ffe22a2a22d0b0b24221e1ffed2d1e2d3e2dd277f1ffe25fe4c4c10b4257f224af26b1a0fe228dd3b5a5a3bfafea2fe3b46dfe3bf6fe1c1c0e3bb9fe3b3bf4feba3bd25fe12e25fe4e2a10e5a1d1158fe116a6a254f0e1d2a2a9e0bd17fe1d117fe8e0a2e22e828228bfe1e0a0e0b2e1d1d10a58fe11e80e0b2e10b0b1dd10b0bd0e1d116e80e0b2e1d1d112e82a990b22a2a29a26228a8a0e20eca6e25eca2df7fe2dd22a2a22d0b24228a8a0e25a55242d1e2d3e2f7fe261fd1ca4c4c148a42247f2666b228d990e26ba1fe1caca25fe4c4c199226b1a0fe228cad02fe46dfe3b3bdca15eac72662622424dac22a2a9e22a2a112eac26b26b5e2000e42e141ca4ddca00415a6a6a4f6fe3b3b311d,0xd3e921fed1e128af911e00e9dd1a5fe2e92d1e1289f223e02a1f0ca114288f4fa4fafa1cad59fe5a2a0f299f5a29ff29ef1003e1001d7e12a2a0a2e10a10a5e06e12242e13349e0d4e17711287f2a3e125ef3317e02201d1a5fe1e12e22e121211298f0e2286f23e125df1dce23b3bfafe02fe0e3b54fe3b3b59fe2e3ffe1271f0b7f1a4fe41270f3f9fe000b7f1f8fe003b59fea3fea2fe5a5ad2e158fe90e1d001e9a4fe1e1d426bf49a1ca10e9a11e4a3fe3b299f3b1e49e712ee52e166114d4e171711d125e96a2a0b6f1dd2a3b3bfdfe3ba3fe3b4660e3bbafe3b3b246f73bebeb6dfe1157570e6a1d1d3e1d12992a2ad0e17e8466111e84e93b6dfe45acccc10e1ccccc1c2e10ecc4e1c0a0e1d13e80e2a1c2e5adf9fe6e2aaa5a5aeb]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 := dS 1660 [0x126fe5347012b2d53187027d25341870a0d253418709d012534703d012531871241d53418798601231876012318e87660d0134187601c9346601c934187601c9234180860168234180860169234180898702531876702341877029253418087021b5341808701c9253408670123418080291253418080960123187981a1253471a168253472a1a12534761a1234625d1a125347981a12531871a1c92534761a123418771a1253479838125347381259b347e938125347381682534779381253472a381253473812534c4738169253476381234625d381253473812513e3479838125318760d38125347381c925347638123418773825346738125347008140d25340800890d2534700811ad2534080194d25347008194d253408f8d008153470081d953470081d9253408cdd0125347a8d008125340800825305d470081c2534701c5d253470081c5d25340885d012534785d008125340800820b534779008168534080182d25347008182d253408e900816953408008169685340800822c5347012b1d534700812b1d5340814d08125347081241d53479860081234080c600812340860081234e8086008129b34087a60081234086008168234082a6008123408600816923408008259b318700868253187600823418759025346590082534738082534660d008125318080081c925318086008123187590125365901253187,0x121b53e4d408665d7012340865d011b53477020b53476722d012340822d052d125340822d029125340822d0121b53408613d7012340813d029125340813d22d1253477011ee25340870f0d1253e808670f0d123408708fd12534080f0d291253408623d7012340823d029125340823d0121b5340823df0d12534770121e25477012508d47701e5d5347701e5d253408701afe5347090a0d25347b5e0125347091241d534701a1e2534709601682340809601692340809e9702537096702347097029253408097021b534087590253470967012370970291253080970121b53080970f0d12530875901253709670123408090291253408096012ad2340801251bd318701251bd34707c25318634e012534725d60d012534089860d01253180825d01c92534089801c9253180835d01c92341808012fe2534716e01253470]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 652) (nx := stop_x_6) (dH stop_P 679 1962 [0x26228a8a0e20eca6e23ecadd20022d024228a8a226655242d6e22c5fdca4c4c148a46644661002c4f900e94e02e943e923345e02a42aca114612e5a2e14411440e80eca6e1291fd12e4b2e8002e9a6b6b2245e9abe010297f284f1e0caca4e0992245eca5e0296f283f010e02c2f4e140e86a240c0eca2cafcad1eca12e6b0e0aa1fe2eac5eca0e296a6a9226a6acaca3030119f7efe11caca96ba1fe226a6a4cc42c9f0e206a240c2442c8f002c1f2e1442e144001c1c12e6b0e0aa0fe2eacdd1c1c2c0fac0e234265f4996a6a10e230300e2196ba0fe4222bffac2000e90e6b0b9f0b9f222eac4336e2886ffe1e891e80e6b0b8f0b8fba7e843346a6a4cfe45a3bd45a45a5a45adcadd18fe45adca0e5a45a45a5a45a45a9a12bdf3bd4fcfe49a9a0eca088f45a6464ac3bd4aa3443bd4dd087f2e2a15a6e12b7f006a6a2bdf0e190e108e1a7fe004e5ad2bcf5a2b8f5a59fefdfe0e5a2b5feaea5a5a119e6a1e06a2a2a6ad5a1d15ade02e12a2a6a2e1d1d2e0101d0e1294f6a11275f2a3e125cf1250f1e82e15e0d6e6a1e0d06a226ad5a1d15a0a5fe0293f22274f22e125bf1f5fe105ee0fffe12a9f28ef21a6fe73fe0e122a8f28df6efedd59fe3b240f3b216f3b2b1f2a7f0e3b28cf5a0e3bfefe2a3f10e73fe2e9229dd1d1d8e0a2e2d110c3fe0136f2e212292e1d1d2e1d105e9d00dd3e90a2a5f1e02a2f01e22e1,0x2d3f0e5a3b5a5a0e5dfe1e5a3b3b2e5a1e17e6a331e12e810e06a6a1e372a2a10e33e1b1e12e81e32a2a331e2a2e34e2b21fe112e2a1e75e32f0f5a5a29ff1e716ee32e6a5a5a990e2a8e6a332a0e92e2a0e5a0e12e2a0e11e6a2f2f5a2f1fd5a1e072a2a0e7d0e1ad32e13133e05e5a35a35a5ad5ad5a2f0f0e5afefedaeaea1e5a1199d0e12e86e9d3313e02e2a15a12d9f03e27e6afbfb6e2ae6a2a2a15a0e12b7f3e14e00efb6a6afbfb0e00e19223efb2e11e0100e10e06a6a2e6f0e19221d115b5b0e11e0a7fe3e15e00e6a1efb0e6a222c2cd6a6a001e6a4efbd0e9d0e91e2c0e5afb0e5ad9e2ad5a5a5b5b0e5a96e23e2a3efb0e20efb2a8e24e6afb2e5f4e6ad995b5b995a5a0e6a3e95ebbd9bbbb1e5afb5a5adfb5a5ada8fe2d4f5a5a2b5f29ef6cfe5a5aeefe218ffbfbe9fededa5e5a0e5bd5ad5a3eda2e6a5a5a993e29e6afbfb6e23e2a009e6a2a92a2a95a1e6a4e95e00e92e1f5a12d9f111e0d02e21e6a2dcf1efb00115e09224efb21121e0d01e6a2dbf5a2dafd5a1e09229d5ad0e5bd5a2e06efe0e12125e05e5ad5afb5a5ad5ada8fe5a2d4f0e5a2a3f3eaea1e5a11eaead0e07e6a1e092a2a9d5a1d15a02ee0a5fe05e9d1d11e022d1e1a5fe07e9ebfe168fe4e06e9d1d13e0ca148a1441d11e6a2c7f5e18a8a3e2ca1040c46466100e6b2c6fac993e6b1e0b2eac433491e011be011096b0b0021e0,0xe82e95e9a3e04b4e14e6a1e16a4b2e15e6a5e4b2e13306c6c308f6a6a99e6a1e6c433488307f6e6a2e10046e16a6a1106a5a5afaead094f4665ad46a6a24fe1124fe24fe2e81e124fe24fe3b3b111eea2bcf306f5a0e15a5a1305f24fe24fe11304f10d2e11e86a2a2a2e1d1d13e024fe24fe5a5a1102fe02fe3b3b2b1f303f3b110aaf4c4c0302f10e24fe301f300fd10a990e17e9d1d10e01d0e05a3b2a0f115a2e19a9a06a5a5a34e5a4e12e2f0002ee6a1145a6e13e09e91e01e7b2faf5a9d95a0de0a05ee00e5ade6a336e295a929944925a95a95a5a1e9fafa25a5a12e1f4fafa2f4f2def23fe23fe1e6afa3e12245efa3e13e01e6a4b5e12245e4b1e11e05e6a7efa0e9339905e6a0efa6e12edf1d3e6a2efa0e90e6a0e92ecf925e6a1efa11fa11339e12ebf1d0e9d2f9fde6a02a2a2e933990091e42f8f4e11e25e6a6e11fed9cb39942f7f0e90e6a92e5a4cfe1e5a12e5a3b3b5a5a4be5ad5a3b5a18fe56fe5a0eea2e5a996e5a9a0e5afffe31eea2dcfeaea23fe23fe4efa9e42f6f5a5a2a1f5e41eea5e4128fea86feea02ee55e5a0efa5a2f6f0e5aa6fe2f2f1eea2dbfeaea1e5a11fa4fafa2f1f2daf1344b2bdf32e6f6a34d5a5a4d5a32e5fead08ff5a0e12d9f000e11e2a0e15e5aa8feeaea0e44fe5a59fe0e15a12d6f4a4fe12d5f32f6f9a1141efa13b9ad5a59fe2f0f2d4f3b9a41a4fe0a1efa112eff,0x322921e949a9dfe318f30ffe11e91b1b11d9a110e8991e1d2e800e1440e10eea316fda3221e80b0b08d5b5b1e89a9a088083308880fe316f353feeaea13164fe11312fd4e1310f8819a1144330290e09a315f49feea11cfda3311fd9a14303318389a48cfe39a9a003eaea311fb7fe30ff30ef30af9ad3fe39ad1d1430df9a559ad2fe31630cf31bd309f3d11e07e1d88d110e07e84662e93e022d0e12e86e9d1d13e022d0e12e86e941309f13e0d19a141d44133229a0e12]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 := dS 1634 [0xc534086073d1234760190d23470c986012476040e1234760160e2347601d9346675d012347607c123470124ad34660129b4e8798d60123476012305d476084d1234760130d234710d601234760120b347603d01234760123488d756d601234760122c34714d61234661241d34670140d2534087073d253477011ad25340870194d2537f8d7015347701d95347701d925340870194d253408701259be87a8d70125340898d7025347e9701253e8087095d253477a9870125308785d0125340898701253cc08701c5d25340870168253e80810d70253477970168534087012b2d53770125353e737e012534739d0125347798e01253408705ce1253408e9701695340870169685340803d701253770125388d756d70253477022c534714d712534771241d53470cd012534701287d5347986701237986701234080c670123408670123e876701234e808670129b34087a670123408670168234082a67012340867016923408987052d125767052d12340847e701253408f3d670123408f3d052d1254770106d534770106d2534087014fe53477090d25347670123e4d40834d70125e87634d7012340834d0125e4d4770bbe12534087025305d47e90291534798702912530870291253e808670291234087b6d029123408f3d02912534080291253e4d408ebd02915347701c253479870121b530870121b53e808f3d0121b53408,0xc0190d2547c8d01d934601d90bd3461cd01d9534701d9b7d534701d9b62f534701d9d8346012b7d534775d012d834707c12d83478bd012546012505d4e87e90140d5347e901d95347e907c1253408011c2534e8085ae011c253408084d12cad34739e0130d2534080130d2cad347084d130d25340807c16825340866d01534666d0168534710df1d0123470120b534e808a9e0120b53408dae0120b53408f1d0120b347b8df1d012347b8d0120b53408000e16825340810d012bad53408012bad0b5340810d79015347012d72f534728e0125347f8e0125347017de253474ae01a0d25340801253fa2f4708e012534788e012534701cce25347018ce25347012534b2f47019ce2534758e0125347095d169534710d0169534701e0e25347add012534701222e534701292e5347cae0122]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 652) (nx := stop_x_6) (dH stop_P 794 1792 [0xe42e811d929a338f9a2e81e22efa0e8417fe11006a6a10e09a9a17fe9290e21e24fe33af337f32ff2e840e11e811dcaca03339f229a0e11e82e9330e133110e812e09a0e90e093e9c1e09a3e82e90e9a55119a9a10e30e12e89ad9a9a6a990ecf0eca2e94e9a1e9223302206a6a336fd240d266335f32ef0e80e44e92e10a0a0e10e032df900e90e090e40e92232cf9221e400e9001e91e132bf0e100110e40e1440e12232af90e0226e943345e099329f8892e81e96e84480e31e9328f115e90eaa1330e12e80e6b6e9dd327f99233e9030bcfe62fe4326f02fe02fe5a5a12e17fe3b2e02fe46afe402fe5a45ad321f45a45a5a402fe2c4f1e02fe3b3b57fe02fe97fe02feeaea02fed0e02fe31ff5a5a02fe02fe90e17fe02fea9fe9ad5a2c6f5a4d9ad02fe5a5a45a45a5a4ca1d318f4caca0e9a098f64649dddddd466dd4097f326f0e8111e0b320f90e1d6afe18fe324f45a469a110b0b102fe324f5af0fe322f9a321f49add11e0b5e131df90e822d0e12e86e94131af112e8d19a14131af44166229a0e12e82e94e9a112e8110e0bd0e14e81e0b1e10e02fe45a31ef1e0b31ff0e80b0e1d0b131cf12e8d431eff2fe5a5a11d0e1d0e90e819a1144664e1d0e5a2e804e90e4003e43e940e8117fe149917fe17fe99a431e19a4315a19a559a61e922995a5a99a114e9319fd0e8999a0e12e83e92e9a2e816299131b4d3,0x445e6223e5337f244663e4346fbe6a002111e931311010345f14e06e923313e00e26e9344f11433e12e8116b6b0e0a3e1343f11433e14e822772b2b334f0e3b5a5a443b5a5a3b3b0eaa44331e3bda3da12eaa348faa45a5a40eaa44334321f2c7f2ebada3da12eaa11e5ad1eea347f1e5a43b3b0e49a5a5aca2e43b2e45e75e5449a5a5aca5e45a5a1e45e75e59e4332f5a5a2c5f5e41eea5e4baeabaea02ee51e5aeaeaca449a0eaa443340eea33da12eaa3b3b2faf5a3b3b0eaa9a3b0e43b3b43b1eaa443340eea3b3bda3daac2eaa0bee5331f5a5a2c3f9e51eea9e57ea7ea44d3e5aa9fe5a45a0eea0e65a5a2e44e5a5e47e74e5a4e63e45a5a3e41e75e5ca45a5a1e49a0eca5e40eea3b3bda3da5e59a0eca5e45a5a3e43da30eea5e54432ff3b5e4bfafa7e4da33da1e54b4bfafa1e4fa3e4318f2c2f44fafa443da3dafa6e51e432ef2f8f6478e43b328fd3b1e75e56e62e4660e4d5a5a3b32df2eea5e56432cf3b5e5d5a5a3b5e47e7328f5a5ad2e63e432bf2c1f3e6442e76e52e66e432afeaea2bff00ee509ee71e405ee3329f308f2f7f6ffe1e43e306ee519a14661d12216a334f2e11e81e2a9a1462661333f991e0b1e988001e94e021e021e0221e0b1e9a3e05e9a1e17fe33bf0dd0e02dd1e0220e0b6655646d43e033bf332fd09a10a146644661199110110e011e0a9fe0e131cf112e04e19a114615a0e10,0x348f14e84e6a9e4341f5a5a2d0f5e41eea5e4baeabaea1bee5340f6a6a2cff9e51e8b9e541fe8b41fe8b1e433ff240e29bfe0026e54e26009afe7e52233ef2cef0e4244ba0ba2e07e500dbaba2002e41e0ba08ee533cf6a6a2ccf9e51e8b9e541fe8b41fe8b1e16e5113e43e144311011aaaa10e98b8b0e16e943310e8b331acacaaaa4c4c2fff6a4c4c0e1bfe994eac0e1bfe3e4c43340e8b4c4c5b35b5e0347f2e4a6e1664de06e6a6646a112e2aae5a12a2a31cf1e11e477006e40e12e62e433bf06e50e5a2634ef23e01234df2141133d100499d9100e31e1b00e4003e51e09e55e0111e0441e09e5003e58e0aaac0234af0116619e6a2e12a2a41e101ee00e62a2a41e3ad11d2e02e40e3a9b9b4e13e03e644110e44e15e40e133ea2e1fa10060fa41d911011fa131e15e4111e4311ea5e544110e4eaea6e35e4811ea3e53031108834c4c349f10311000e1203301121101d3033af222e4b3e45e6a7efa2e81109a9a1e2a2e02e95e9a3e0229a0e12e82e95e9a2e0a3e8ca0e16b6b0e0a114eca5e10eca4e81b330e10e31e1ce62e11e2a0e60e1663e09e63e06e6112e8ae61e12e82e62e25e6ae20e42e19e57e01e1ce50e11e41e2a2e42e25e58e25e41e2ae51e12e83e6338f23e6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 := dS 33 [0x12272f5347073d12d83470190d2d8347]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 652) (nx := stop_x_6) (dH stop_P 848 52 [0x1e16e5113e41e144311011aaaa113e6a47e6a2e1331e4c116a1e1aaaaae6a3343e6a0e8115b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8))))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 1203 = stop_d_7.length := by decide +kernel
def stop_d_8_0 := dS 1655 [0x901249534080124953f840861d01253470a9d125347aa1249534798bb012534086bb0123477bb01253408bb008125340899bb01253408bb01253f8408d9e01253470125349b2f779e0125347013ee25347985a012534085a012534e8087a5a012534085a01682534082a5a0125340865a01234775a012534085a01253418085a01253f8408a85a012534085ac8125347053d12534701253448d7043d1253479858012534085801259b3408e958012534085801682534087958012534082a580125340858012534c408580169253408658012347587025347587012534085800825347580081253408583a012534089958012534085801253f8408580fa125340858a801253408895801253408580121953408580881253408585a12534701db25347012534e2d70191d2534798010a253408010a2534e8087a010a253408010a682534082a010a2534086010a2347d3d0125347015b2534701e9d253477010a25340809010a253408010a2534180800810a25340899010a253408010a253f8408a8010a25340808810a2534089848012534084801259b3408e948012534084801682534087948012534082a480125340848012534c4084801692534086480123477480253477480125340848008253473a48012534084801253f8408a84801253408480121953408ca481253474810a25347ab0125347012534fc75ed0125347,0x1253415d701b4d25347083d12534701bce25347e3d012534701253f4d470c0125fb477a01253fb4080168253fb40801a2d2534760123fb47701253fb4080901253fb40801253fb418080081253fb40812d0125347062d125347a801253fb4080881253fb40868b01234778b012534088b0081253408d6d012534701253478d7c6d012534749d0125347010ad2534798da01253408da012534e8086da0123477da0125340809da01253408da0125341808da008125340899da01253408da01253f8408042d12534701253458d707d01253470192d25347986a012534086a7012534086a0081253408996a012534086a01253f84086a1253fb4701252e534701253433e70ffd125347012de2534798012495340801249534e80846d0125347012a1d5347701249534080901249534080124953418080081249534089]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1203) (nx := stop_x_7) (dH stop_P 196 6161 [0x333b50fe00eeda4ffe1a1a78fe0edaaffe0eda4a0edaaa0eda4da0e30eda1a2eda5e08fe1ade08fedda1e08fed2e05e2afe1e0d2a2add2e2afe18ee00e0ad2a2a2e8d8d800d3e0d022d2afe0e00e0a61fe2a2a0a2afe880a0e1f0a40fe0a3e04efe0a2e043fe0b0b000fe9a00eab0046fe9a9a0a0a000e0a722771a1a3d3351fe0e01a1a11e0d0d1e05e2ffe1e0d22dd2e2ffe0de0a01ee02e0a0cee01a0a3e07272bd2e21e3dfe72e216a6a0a4e72e2b4663e2004e723373e2d225e2a2e5afe08fe2a3d2a32a2ad2add5afe2a4e247fe0a15e22e2a73e2aaaaa0a0e4a0a0a4662e2d3efed0a0ad30e0a30a110e0a310a0c7f0a4dbdb43a3a0a2e3efe43a3a0e0a11d00d72a2a708fe3d1e3efe30a0a337a1a1a7a1e300d32a2a75e3d0a3dfe0a30a30e0a111e30a0a3310a0c6f0a45c5c40e32e1bd30a3e3111e05e1a1e032a2a7d2e1a2e0112a2a72e13321fe03ee01a0e7ade1a6e010074e1a330013016f016f7d6e1adae1ad00ee0a04ee7ad1a2e0ad1e03e12a2ad1e0d0d2a2addd5bd5bd1e00a112a2a0a2e10a011f0a0aee08a0e04a0e01e5b3a0e03a0e040e0ab0e01a6e00e7a8a2e04a0d2e01a2e03a6e6a3a2e042e0d0013faafeaafe013fd4afe5bd5b4afe0ab2e01a01a4e00a0a013faafeaafe0a4afe5b5b0ad0ad0a04e7a0aee009ee5d000a6e50a1e405ee7ad40e08e43a2e3cfe1a2e3cfe1e0a0e41e35e7a,0x1a1a0e8d1e12e22e12122e13e21e02e22e1330d5e2006e93300dd11a113e07a112e0d07e9fa1d4e154fe001a1e07a000e0a0e0d1e12e22e12121e101e170e2d23e1d33205e20a3e272b2b2a2a26e766ae210024e9332d5e24e10e2b2e7332322d2d72e10e78a8a1e77a0e28a0e74a4e7666e22e77a5e232e16e93a0e3440e132e1330e130e12e43fe0e32e1b223a113e301e17a7a12e3220e3232e24e322d0a330e21002e20e32e1b11dbe21e2a89fe050f87fe020e02e27afe0e05efe4e2aaaaa00e4a00466224e2a31a1a3d332e24e08a22d220e02e2a5e72a2a772b0072a2a74e0112e03e71e0d2a2a3e72e2b466071e01e366fe332e0112e04cccc00e37e1b1e037224e30a3d33e01e3d02e30e08afe65fe53fe71fe33722708fe08fed1e71fe31e051fe0ad0a4e0110b1fe0e077fe0e040c0c03a3a00e50043a3a0e41e0dd1e030e03d72e386fe0ebf2230e2c335ffe6a6a2c4e77e1b0e2cd00774e30a0a33dd333e2c1e3d2c3e3732288fe04bf0e2a1e22e2a4a228a8a220e620e4a2243a3a226e2a08fe08fe20e1a20e70a0e2d3e200228a226220223e2a3e30e20e32a2e235e22e2a4223e303e20e35e1b2e233dd0e7372bd000e708fe771a1a0e72263fe62fe2270ad772ebb1a71ebb7779fe6a6abb0e70e8abb1e72e2b43a3a0e41ebbd7bb2e743fe43fedeaea73eaead3d3752fe83feeaea80fe3b73b7ffe77efe,0x34e2111f221e11e95e3111e90e321a1e301e32e16e91a113e3011133f314e30a0a22d054fd0e23223311002e20bfe320e1a2218e213ef2138f1e266553a43a3a20e32e20074e1a330013227d2e1a12ee0a13df00ee7a0e1a7bfe1a7a7a0e03e12a2ad1e0d2a2addd1d1d2e08a0e04a0e01e5b3a0e03a0e040d0e00e12a2ad2e1d1d1a2e00a0aee0d5e08a2e04a2e01a2e03a6e6a3a2e042e06a2a2a6ad4afe1d14afe1a01a3e00a00d2e0112a2a6a2e1d1d0dee0ae50e05e4d5e5d40e08e43a2e51a5e5d00d8e5d441e31a0e40dee7a01eba2e16e7667e2774ebad332d223e78a7e2000e22e2b2e7330300d0d71e2b3e0d221e04a228a8a5e76606ee23300332e0129f0332a2a45e3000e32e072200e32e1b11d302e31e02112e011332dfe2dfe1e372270e33e1b1112bf0e1128f0e10c0c48e3d11e346e17a14e30e101e3220e32a2a2e24e36e210022e34e2b6223e38a7e21e77e312af0e1a127f5e76e3123fbdfe49febbfe1e71e3dada03ee1a4ffe0cee31e076e6a1e0d03227d2e1a122f1e02e22e133205ee1a1e70e08a0e05e1a400e30e00a0e07a8e02700774e1a33d00d13227d5e1a4a4ad28a28a8ad2775e1a4d1e342befe118cfe02e22e13321e07a20a20eee1a7cfe0004ee55e344338e43a339e1a120f2119f26e50e30e41e3440eee322d11d0e1d17e99a9ad1e10e01e84efe0a886e9d3317a111a115e07a88,0xe14330e41e0d1000e10e03d21e399c6fe0e90e2cc1fe6a6a90e78a8a4e94493e30e2c100774e3d0e9d0e93e2c1e3d93e3232292fe058f2a227e2a774a4a3433226e2a0bfe0bfe20e1a20e7d0e2d3e200228a226220223e2a3e30e20e32a7e24e2a4223e30224a228a8a0e24e32e233dd0e73791000e70bfe771a1a0e7299160f3e91ebb1a1e70ebb146f6a6a6e94490e3a90e41ebbd991e70ebbdeaea73eaead3d37168fc7feeaea90fec4fe7154fc2fe714df338dfe9eda149f3eda145f0eda13cf0eda4a0edaaa0eda137f41eda3a3a1eda1a2eda5e0bfe1a01ee0bfed2e05e31fe1e092a2a9d2e31fe00ee08ffe05e9d1d12e0d0cee01ad0e022d1e18ffe07e98efe114af13e06e9d3312e00e1a11c0fe0e013af07e9135f9a9a110e01a11e01a15e05e30fe1e0d22dd2e30fe08ffe0d22d22e1d2d217ee0d2e0d1d1e12e22e121211d0e2d23e1d331e29e01e22e1134fcaca0e2bcfe1e21170e12e9221222e14e72330e10220e1a3e10e78a8a4e94662e20e70221a220e7d92a2a2e9223e2a6e9466224e2a4e9334e20e75e2a1a1e10bfe11d2322d2dd0e14e921a1e200e24e2a1a220223e74a228a8a4e94662e279922e9229d120e05e7d338e2140f6a6a6e94660e2b8fe1e2d0e1990e31e132e12e90bfe111a1a0e120e10010e1a2e16e94410e3a1e10a0a3e31a110112233d0e234e213ff2139f2e24e32e21001e23e,0xe01e7185f022e04a228a8a4e74662e23300330e0332e042a2a6e302e372200e32e1b8820d07a004e31e0d31e088332dfe2dfe1e372270e33e1b882d4e814e840c0c5e30e41e3d81e304e3220e32e2ccfe2a2a1e25e32e280022e33e1b2e24e38a226220e31e75e397fe3bd0fe3b1e75e3cefe6e1a149f3e1a94fe0e1acafe8e717df2e33a2e3da0fee322d80a0a880e14e890b0b2e817cf9a9a0a002e87222e8d3380e01a0e87a880e00e2007220eabfe3300ddabfe0e80e0a96fe0a1a1e07a3e00a0a81fe00a1e092a2a0a4afe110a17bffafa0e0a1120087220e2b2e7332322d2d72b1e20e76e212a2a2b3fe7eba4662e2330ad0e320e10e31317ef34dbdb5e30a0a0e3800872270e32e1b223e30daf3d20014e1a330013227d2e1a0e12e22e13321a04ee7ad0e10e0be1a1e7a1a1ad10d016e1a0e303313d37d2e1a10a000a110a172e1330a2e78a18ad775e1a4d1e3410a0aab11e00fee1a0e08a2e077d2e000ee1a332e04032e032a2a7d2e1aab2e07a2e00a0a72a2a71e1ad330a1a11ee003ee5d5e3d0ad0a1e43e30e43344338e43a331e1a6e34433440eee31e2ac8fe191fe2e17e2a2e1466223e2a2e1d332e24e08a22d220e02e2a5e72a2a773e13e74e03e71e0d114e7466111e01e316ff31e14e04cccc08e30e17223e32e13e01e3d02e30e0175fc9fe93fe0e172210bfe111a1a0e104e11e01a10114e040c0c2,0xd0fa1e092a2a99efa880e0defe1cbcb0a2ecb7a0e0cbfa0fa0e01d0e8d0e8226b5eca0e8ddafe81880a82887788dba3e8d883eca0a881eca001a1f0e80eca1e87a8830e872a2adbe6baba1a9f79770a721e70e628004ebadbaba3e78ababa1e63e780087baba0e2b4e72a2a10e78a8a1e7dbabe6dba4e6baba77d9fe7177d6fe725e70e6217d705ee3ad0e1d11d9d999e3a05ee1ad10101d1778a18a977de3a8e1a272705ee3ad5e0ad229e3ad0e0a00e0a70e0a8a0e0a0e3a00ee9b10ee1a1cee6d00dde600ee76e7a0e00e4220e46e2aaa554a4a1e51e24e2a4e52e24e03223220e01e438e4d4feeaea19ef2e408ee344337e42e344334406ee31e1a22d05cf0e0209a9a4e090b0b000fe00fe00eab00880a110e022722771a1a343346e033133d0e0d05bf21e0240e2d22771a1a34331e2caca7e02e204feca00ebc0081e20e0a1e0323e0440e21e42e2a4a228a8a0e2aa554a4a1e51e26e2a4e54e20e43223220e44e2a3e5323325e47e20e42e2a321e48a8a5e4aa554a4a1e54e21e007ee32e12a2a45e309ee0330001ee30033008e30e08a2e072e017ee3d2e00a2e042a2a415ee3200405ee35e0a0fee3d30e00e370e38a02ee38e7a200107ee31e0d0e38a0e3700ee30e12e27e310ee7a01eba82272e2cdfe0e8cbfe07e7466221e74ebad332e24e78a22d220e7000e22e2b2e7330300d0d72b5e22e77a0e04e2d222,0xa0e0a5e1a440e30e0a8e1a17d74e1a33432e4d2e1ad10101d1778a98a1775e1a441e344d0e1d170e972e944334410ee1a0e00e6220e63e07e61e24e2a4e62e24e08a22d220e0229a9a0e020e2fe9a2e02272275e9a3e01d0f0e01cef0e090b0b4e9a0a110e0e1fe11e0dd1e0caca21e0260e2d0e24eca2e2ca6e0322e01e23eca1e20e0a1e0d23e0660e21e63e2a7e61e26e2a4e64e20e68a22d220e64e2a0e9c8e6d20e67e20e64e2ad21e68a8a1e64a228a8a5e64e22e2a0e066011ee6d006e2ae304ee64e07e68a0e0660fee3ad0e00e12a2a61e3ae1fe2e00a01e3a10ee08a2e072e017ee3ad2e00a0d2e062a2a65e3a0dee0200605ee3a0a0e03e0a7e3ad0a0e00e0a70e0a8a0e0ade3a10ee7a200105ee3ad11e0d2668a28a266de3a11e02e27e3a10ee7a01eba1c3f0e81c1f1ae6898fe17721e70e6774ebad883e78a881e6d8d2e8000e82e2b6e73e0dbaba2e01c0f0be6d02e6d00d99fe07ba1acf7723e034fe2e70e0d2e009ee3a1e01b5f072a2a75e3a05ee01e70e08a0e0de3a0a0e0d8e0d10d071e1a8e78a18ad770e3a0fee9b111baf00dffe111b0f171e1ad8fe10a1d10a11e3a0dee1a8d2e80b0b93e9a0e0e0fe88dbfe8188d7fe80ad5fe0e80e9a2e87baba2e8d883e9ad8fe88d482e9a02e82e0d06c6c226a2e4b060f0e0d0016c6c201e6c2e07baba771a1a0d6c1e0331e0433084e0ba007d04efa3e0,0x2e4a1e0a7ae0a05ee7ad0a0e00e0ade4a440e60e0a8e7a4e4a3e6002e4d2e4ad11e0d2de4a441e6441e12e4a3e966210ee7a01eba881f4f44e84a778a8a0e7aa774a4a0e70e2111e70eba5e5d8d84e78a88d880e7000e82e52e73305e4d00d68fe07ba4e00e7dbaba2e01e70e02e7aa774a4a0e70e271dff0e79e4e8fee7fe1f3fe6fe1e7330e403ee31ebf0e31e5fbe41e2f0e31def08ee335fe0e38dd881f6f889a2e81eaf0e81e3f0e890b0b800fe88abab0e8001e1f0a881dbf13e87baba2e84480e38802e83881ddf88d88388d066f0d0e06c6c2e06a226a16fe4afe6c0e01fe6c6c0e2110e6c007baba771a1a04330883e6c1e0d6c3e0ba007d00eacfe33004dacfe880e01f0f2ecb7a0e00ecbd0cb2e01ecb1e9f0cb2e092a2a906fefacb0efccbcb000a110ecbd1e8d887788dba3e8433400caae86b22804fe88bcbc0e8000a0a88e4fe180a0a88388d8831e81e4ba440e71e8f2a2a2e7aa774a4a0e70e2990e78000eba5e56e78ababadbaba0e780087baba0e52e733ba7e4baba3e740e712a2a7dba1e78a8a1e74a778a8a0e7aa774a4a0e70e2110e71700774e1a334003e4d2e1ad11d0e1d172e1333e48a18ad775e1a44331e00a11ddf1d10a10dee1a0e08a2e072e077ce1a332e07a2e03e4d2e1ad2e00a0d2e072a2a71e1a43340dee027274e1a33432e4d2e1ad2e0a76e0a42e0a05ee1ad0e0a00e0a70e0a8,0xe43a339e1a22ef22af227f224f1e43e32e41e34407ee39e1a33d0e3d0e73eaa2e33a4e3d4e3effe5a5aeefe6afe2e3218f2e71e39e718ee33e82e0b0e89a9a88dd882889efe8188217f80a880e0b0e8e2fe2e8d883e0b69fe887780e8a3e8433402e82e0d6e5a4b4b22d5a069f0ae26a6a06c00d222e6c007e5a4334e2000ecb3e0d8e2a009e5a3004fa2a2ad5a068f880e0212a2a0a2ecb7a5e2a990cb2d0e8d881e00e8caca22dd1e8221df1e20a2288d223223220a227220e8a3e84335e20e824e82d1e8a4e1a33d311e8ad2e1ad0e1d23e8a2e1a111e3205ee1ad20102d15e8a5e1a421e3418e1a1e8a4e1a33d3d1e8ad2e1ad2e0a2e8a773e0a0e30a0ad0e0a00e0a5e8a5e1a40a0e30e0a10ee1a3d314dbdb8e51330a33441e33e58004d342e31e47442edb0e31a1a2e5337a7a43e3d3d4221e53a3a37e42e20e38002d222e35e40e33e1b4e24e57a22e39e4210feaea20ef5e402ee720cf0e720afbe49afe0e7203f1e70cee622d903e90e0ebfe0e0eafe05e99cfe9a9a1e91e06e943346e0202f99d990e0d067f2000e90e6b8a8a22771a1a34333e27e00e2ca1109bfecaca1e20e0a1e0d23e0be4a0e02e4d2e4ad2e01e4a2e166405ee001ee4a0e01e640e0202f0e00a6e00bee4a3e62e041e02e4d2e4ad2e00a0d2e05e4a46640fee00bee6d00d9e605ee7a660e08e43a661e4a6e644660e45e7a4e4a3e6002e4d,0xeee732e042e02e72e2bd2e00a2e05e7dddd0fee09e7d00ee4d70e08e73a2e71a5e5d00d6e5d3e40a7d0e7be7a0e73e7a07ee7d00d2e72e2b1e0a1e77e0ad70e002ee740e730e710ee7a9e710012e74e2b1e0d02ee730e7421e11e74e921210ee7a3e8a6e1a332e01e8a231f2e1a1e0226f01e8a1e1aedfe339dfe05ee08e8a5e1a400e30e00a0e0d8e02e8a02e8a0e05e8a00ee1a0e303313342a33411e8a230f2e1a19ffe00225f169fe10a1d10a11e8a2e133ecfe0dee1a2e06e71e02e72e4a1e06bfe6e74664be70e64e006ee7ae5a6e4220f3321af2e2a4e3d2a2a2e35e40e31a1a2e520d07a002e34e84e5333a35e41e3d882e31e47442e0c0e31a1a2e5133219f42d2e84e57a42e31e46e38e422ff6e344338]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 1672 [0x8ca008125340899ca01253408ca01253f8408a8ca01253408ca08812534089ae0125347ced012534701d9d253473998012534083901259b340839e901253408390168253408397901253408392a0125340839012534c40839016925340839601234739701253408390081253408393a012534083999012534083901253f8408390fa125340839a80125340839890125340839012195340839088125340839ca125347011fe253470dc12534701b5d2534798012534ba0801a3d2534701682534ba082a012534ba08601234ba79a0253469a01253470ea253460ea1253477012534ba0800812534ba0899012534ba0801253f84ba08a8012534ba0808812534ba0898c801253408c801259b3408e9c801253408c8016825340879c8012534082ac801253408c8012534c408c801692534086c80123477c801253408c800812534083ac80125340899c801253408c801253f8408c80fa1253408a8c80125340889c801253408c80121953408c80881253408c812534ba764d01254601253b4654d01253476c0125347016b253479c01254e8769c01234779c01253408099c012534089c01253418089c0081253408074d12534701253468d72fd0125347f6d01253470101d25347aae901253408aa0168253408aa6012347aa701253408aa0081253408aaa801253408aa8901253408aa0121953408aa0881253408012534bd47,0xa870125340809a801253408a80125341808a8008125340899a801253408a801253f840801cb25347a801cb25340883e0125347012534b3d7a8012534b3d0865d0125347a80181d2347a869d01253408a80afd125340898890125340889012534e8088901695347897012534088901253418088901253f840889a801534701221d534701253443e798012195340801219534e8085bd0125347012ac5347701219534080901219534080121953418080081219534089901219534080121953f840898088125340808812534e80879088153470881695347608812347708812534080881253418080881253f840808811953474b01253474b0881253408c3e0125347012534c3d708812534c3d0809be12534733d08812347a80881534755d08812534080881f9d25340898ca01253408ca01682534082aca012534086ca0123477ca012534]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1203) (nx := stop_x_7) (dH stop_P 583 6426 [0xa1e6bd26b6b1e20e4a003e4a3e64003e4d2e1ad11d02e22e13326e4a008e4a441e3440a2f6fe2d20a20dee1a0bee4a3e62e042e03e4d2e1ad2e00a0d2e05e4a43320dee00bee6d2a2a2e20eee344338e43a331e1a6e34433446e34e4a3e62a2a2e4d2e1ad2e0a7e4a42e0a05ee1ad0e0a00e0ade4a440e30e0a8e1a0e4ad2e4a3e62a2a2e4d2e1ad20102d1de4a441e344d0e1d27e4a44334410ee1a02e62e32e608e623d35e02e32e1b6cfe302e3f1fe1101e61e0731e03002e401e477551a1a3e52d44002e51e01a42e00e83a3a05e50e3a00e41e0741e023af110e00e7665a5a2e4f5fe5a5a24df0e7443342e75edace74a4aae7dada77dada3e70e3dada77dada773eda3a2e7d2e722d06bf0e029000e90d5fe00220e0b771a1a343346e00e800fe00fe00eab00f3fe9a9a00a110e0711e07d1e0d4bfe21e027228a8a0e21e4bfe4334e24bfe4bfe01a1f6e00e204fe04fe00ebc00f2fecaca1e20e0a1e0723e00e420e4332e5d001e477551a1a2e5330040e1a441dbf4fe0edb3a3adb6e50a110a1e41edb741edb2e63e22e6d007e64e2248f2244f22e32e1b23df320e33e22e60227221e300d9e6440e32335c5c5e315c57fe12e32e1b7372e31e5c1e30a110a6e42d0027228a8a2277551a1a1e53e23e50221a0e2247f256fe0e23a3a25e50e3a3e20e40227222e400fee71e031e05e72e2b1e071e04e72e1d1d0dee0,0xe111a1a0e120e10010e1a10011411d11011220e32e230e23360e2286f0e20e32e1b280f320e35e21001e23e33e20e01e3d22e300e1d0e12275e3110e30e1331a1e30331e16611285f5c110e32e1bd113e30110e32e13122d06df2332d120e03e209fe320e1a2212e2a3fe4e23340e2284f0e23a3a20e5224420e3a220a0e2f8fe220a0a22022d2201e20004ee6a5e032a2a7d7e1ad0d02e12a2a72e133dd09ee00e4a66004d2e4ad00d1e4a4664de7a03ee4a1e8a5b002eaad00d1e8adaa5bd5baad00d1e8aaa5b5baadddd03ee7a9e5dce4d00d6e5d1e405ee7a1a40e08e43a2e51a5e50a0e4d0e45e7a2003e122d1001d22ddd1d1ddae0ad2e0a05ee7a1a10e00e0a70e0a8a0e0a310e5b0e0a40e0a30e0a8e7a2002e11e910019229dd1d1dcbcb1e01a2728a28a272311e5b3241323142d0e1d25e9d121d202ee7a95fe7e7a95fe4e7a06ee0a2fe2e4a1e058fe2e01e4a466206ee04a00de4a258f2e34fe0e7d7e426bf269f267f265f5e402ee7263f0e36dfebe425bf0e3257f10ee388d02d881e92e8f7fe0e825df05e925cf9a9a825af0e9254f13e87998a8a4e9433992e8388f6fe88d8838800d6a6a2e29e6a24b4b6a2e28e6a4330e23e6c1e0d21e04e2a002e6a33004d0e90e022ecb7a3e2ad2a2a2e01ecb261f2a2a006e6a2afafa1e90ecb00d1e80e90e6b0e8a3e84331e29e86b6b2e82caca80a0e2a1fe220e0,0xe14400e3a003e33a3a002e10e03d22e3222c2c0e32c2e70e8a2c1e76e1b27df990e2cd130e05e70e21133e2c1e3d2c3e32322a6fe070f0e2a220e2a4228a8a220e620e4a224334e2d2a2a002e2a09fe09fe20e1a2775e200224226220223e2a3e30e20e33e24e30e2a4223e30224228a8a0e20e35e1b4e233dd0e7372b1000e709fe771a1a0e71e2721776a6a2ebb1a1e7bb2e70e8abb1e72e2b4330e41ebbd71ebb27cf990ebbdeaea73eaead3d372b0feaea2aef72a9f2a2f729df33298f1edafdfe7edacefe2eda0e3290f71eda28bfaa1eda4da0e30eda27bf0eda275f3eda5e09fe1ade09fedda1e09fe220e10d0e14e83e0fcfe900289f0b0000fe11abab0e1282f9a9a0277f0e1271f13e87222e1d3312e01a1a881e03111a110e02201d4e1d0e2d23e1d33223e85e01a2e828ef0e2288f0e204fe11bcbc0e1281fcaca00a0e2270f220e0a1e01a23e01172b2b3e10e22e78a8a221e72e2b4663e21e14e72330e10221a1a220e01e7d21e7d06ff222e2a220e2a4a228a8a0e2aaaa20e4a224661e26e2a31a1a3d333e200228a22d2200e200e1d3e2a1a1e109fe11d2322d2dd13e21e2a1a1e20221e1d220228a220224a228a8a0e2aa114a4a0e14664e272b1e2d120e05e7d331e26a6a0e26e78a8a221e72e2b4662e20e7022d2201e2d133e131e14411287fdb113a11550e14334276f0e1f9fe0e12bfe2e1722709f,0xa8fe5a5a2d3f1e78e3fdfe18ee3d0074e1a3300d3d37d04ee1a2d2f0055fe7dd71e1ad33d1e1a10074e1a330013d37d2e1a55fe11e02d2f1772cef92c8f1775e1a2c6f11e32c2f2c1f07ee1a0a11e0ab1778a18a9775e1a4d1e3418e1ad0074e1a3300d3d37d2e1a2d7f000a70ad71e1ad330a1e1a294f00ee1a20074e1a3300d3227d2e1a2d7f0a0e00e0a70e0a2c7f0e0a5e1a2c5f0a0e30e0aab0a0e00e0a70e0a8a0e0a5e1a40a0e30e0a4e1a293f0cee1a000b009800e89a9a00d08d855fe0100d00a007e8d1e872a2a2e8d3383e00e2006b0e8caca00dd8d01000a0280e0d1e87788d2a3e8d338be06e5a6677472bd79770a72775e2ad2a2a3e78a9e5ad332a3e7228a2a2a3e7dae2a4e2b3e7677432a32a2ad2ad72bd7177d72772a2a777e2a32bfedb3347e3d3133d30a0e36ffe1e313d3d3e3434800872a2a70e33e1b6ffe3e30e23345e339fe39fe33d3d330a326ffe0e3d3d3e3432800872a2a70e33e1bd3e3a3fe330d2e32e2a12b4f112e01e14a228a8a0e2aa114a4a0e14661e23e2a2e1d332e20e01a1a0e23e71a220e04e2a5e1032a2a774e15e01a770e12e78a8a2a2a0e71e01a113e72e2b4661e11e0111e32b7f3112e01e1660028dfcc000e32e1b283f300e32e12e87223e32e10e01a1a330e01e31a1a1e3100e30e02bbfa7fefffe0e1722709fe111a1a0e104e15e01a882e1440028cf0c003a11550,0xae02e22e8caca2200e20e02d6f1e26a6a76a221e79e6a23372ce74664e20e7022d220e75a076f221e2a9e5ad333e28e5a4664e20a22022d2200e200e2ad3e2a2e5bfe1efe5a5ad2322d2d5a5bfe3e27e2ad220228a2207e5a4664e276a1e2d6a6a006e6ad3322770e2be74662e20e7022d2201e2d2bfe323210e3c800872271efe1efed2e2bfe22331e3c334dbdb41e2bfe43340a110e3c440e3c0dd8440220e320e30e28001e23e3223e32e24e34e20e3022d221e30033d8332276e32bfe0e320e313e345c5c41e3d383e30301e30a110a1122d073f2332d820e03e21efe320e1a222bfe0e2301f1e20221a0e231e2665534331e20a0a22022d2201e29e6a1e032a2a7d2e1a2e12a2a72e133d11ee02f8f2e0291f0e0ae50e09e41e30e08e43a2e51a5e58008be50a4d0e40dee7a2003e822d8008d22ddd8d8d0a0e0be0aab80e00e0a70e0a8a0e0a380e5b0e0a40e0a33e0ad0eee7a2002e11e910019229dd1d1dab11e00a2728a28a272311e5b324132314210e0116e921210ee7aae6a66004782ecf01002e1f0284e0d8e6a3386a86a2e8ae50e05e42edf7e30e08e43a339e1a2d9f002d4fae51e3440eee3000c0046e30e06a6a33d1e872a2a70e31e1b0e5a2ebf01002e0f02dbf808dd8e83e2a9e32a2a332eaf32e4f332dff323e2a62a2a3e343e2a2e34e2bd2ad2e2adadaae73a4e3d8e32e9f32e3f2e32def32daf3,0x4ebad332a6e702a2a02a2a0e74e10e2b2e7331311d1d70e10e2a115e702a2a1e1011e78a8a1e74a778a8a4e74661e10e70e31e133e14dbdb5e31e1332e172a2a70e33e1b0e10015e30110110e339fe39fe331331100172a2a70e32e1b1133301f0e321fe21fe1e3224226e323327f0e0a1e30d3e31e06e3ce41e09e50aee08e43a331e1a6e30033ce05e1a1e03227d2e1a000ee0a0dee070e08a0e05e1a400e30e08e1a1e05e1a1e032a2a7d2e1a7e08a0e0774e1a0e01e344e06e933d03ee1a5e00e1a4e02e2a85a880e08e6a331e28e2a2e8664e20e74e2a5e86a6a2a2a776a6a882a2a2be2a2f3f4e86608111e0880e36a6a38803e87224e323d5e8cccc05e38110e02f2f0e800e30e06a6a31ef0e872271efe881a1a0e80e0882d9e80c0c02e833030e8110e00e6a2e32230e2cd6a6a006e6a0e23dce7446a2e32fef990e2c331e2cd31e2c0e5a30e5a077f1e2ad2a2a002e2a1efe5a5a1a1a5a5a775e28e5a4334e24220226220223e2a3e30e20e31e27e2a4223e303e24e34e24e6a374e6a1efe771a1a0e71e272d774ebb1aae7446a0e3a6a0e41ebbd71ebb2fdf990ebb1e5a35a5ad35a5a731df5a5a31bf75a5a730cf33305f302f01eeda5e5a1a2e1efe6e70edaaa0eda4da0e30eda2fcf0eda2f7f3eda5e1efe220e80d8007e87222e8d33805e80b0b02e89a9a0800882e02d1f882208d880e088d0e2d23e8d332,0xad3a0a0a1e3232e24e36e2d14dd44e7c9a9a449a44d0e4d4d2e7c10a110a110a142e19a9a41304f88297f88249f842e89a9a48110a2e48a18ad445e7c441e9a440a0aab1010a0a083138015e4220e41e0a33df4e433bf557c7c1e50e0a224339f8ce51e0a10fe10fe33df233209ee5de0a04ee07e43a2e51a3e50e0aae08a2e044d2e0ce10fefafa2e042e03e4d2e10feab2e03a2e00a0a42a2a41e10fe4fafa40dee005ee53e0a0e40a33cf33df4d7e433af5510fe10fe1e50e0a3230e240335f00bee5de0ad444a2e48a2e43a2e51a3e52e0a1e89e53e0a7a4021a4300ee46e0a3e3ad0e4dbe41e32325e43e0a338f2302ee50e9b02ee50cee0a126ffe24e52e202ee42e3abe42d002e2d555b5b1e51e22bdf1e40e0a0e20e4d2d28e50e20e33e20e3232ce52e282d2e20e31a1a2e502e230e42e21e30e401eba0e12e83e08a8a4e70661e11e74ebad332e10e05e73e00e730e02dfe2dfe1e372a2a70e33e1b4e14e03e31e00c0c2e300e30e00e40e30e0332e14e32a2a332a1e33e2a6e3232a33e2a2e34e2bd112a4e302a2a02a2a0e31e75e3332feaeaa9fe1e71e3302f01ee350fedada4e78e3329f0e3328f10ee31001d0e14e84e00b0b2e109a9a100e1003e872a2a2e1d3312e0330e83113e0311d4e17711d2a3e1d33113e85e0312e0222e10caca100e100e10e0311e031e870e2b0e2a1e72a2a6e7466729922e2a,0x6f11360f0e135bf161e14101361f10a11e3a3307f88a4fe8824af363e30833012e3117dfe0e9d0e1d12e95e9a363f14e90e9a18110140fe16e9d113e9a411d410e31e10cfe333e1226a5e4bd4e10e0a6c1100e15c5c41e1d111e4b0e1330a113e94efa001efad0e100e1d12e96efad12efa5e10efa131311d10cfecb1102e1226b5eca0e10a0a0e10eca0e16611d5c3e1d110eca0e1811010a0a0cfe3162a2ad9e690a4e90e0a766210a913e90e41e60e9330a4e10e9c1e63e10e43e5c4a112e5c4a8e6d12e6115e90e623110cfe71124222e4220e42346f12233ff03e2aa554a4a1e53e2440e24e50e3a3e20e48a22d2243e2440e25e53a23a3a27e45e20e42d21e4001e4345f344f20e0224a228a8a0e2aa554a4a1e5ae25e52e92925e5343fde42e32324e52e201ee4d6e408ee50e9292ae5d44342f06ee48a0e41e639fe239fe2ae56e21e43a8e4355f3b352f3b2e43e3a341f0e433efbe41e3305f3298f2e40e3a0e38dfe33b33da4301ee50dfe4e52299d07bf0a0a351f0a0a9a9a1100190b0b0a00fe00fe0a0eab0a0a10e0a14af0a0a080e0a4226655343340a351fd0ad2331e2424220e72fe3343499d72fe351f0ad2e0a348ffa0a0afafa1dd0a100192a2a0a06fe06fe0a0efc0a0a10e0add323dd20a54fe0a0cb02d2d4223e53a23a3a27e42d1e24e5112a2a263e2aa554a4a1e5be2424de3a42e3a5e0a2e3ade,0x3138af0e17e4388f111afe1afe1e50e104383f009ee51e19e51e89e581151fed7e43a2e51a5e5361f4400e430e409ee51e11e43a3a2e42e130bf311e46e3110ddfd0e4dbe44e9b385f40e33e4244111e40e13cd18e50a0a110e3cd002e4d555b5b2e531e41e3c4e3443d311e46e3110a111e41e184d2e40e31a1a2e5331e3c3e46222e62240e2372f12236df08e63e2660e21e6d420e37e20e68a22d220e6440e22e9c8e6d22e65e246e2d21e6001e6371f370f20e0224a228a8a5e64e208ee60e92928e6d663232ae62e236ef01ee643e3a22999a9a0e0a37cf0a0a374f9a0e0a8efe0e0a42245e9a0a37cf2332100190b0b3e9a0e0a0880350fd0a0e2424225efa99fafa37cf0ad0e0afa0e0a3d323dd2354fd0a100192a2a3efa0e0a0cbcb02d2d6220e9c8e6d22e6d2e20e64e212a2a2447e65e24245e3a5e0a2e1232e20e32e21e160e4663a5e9b233202ee0a347fd3a3ad16dd11e3a8e68a18ad6601ee3adbe3a110a110a110a161e1ab10a0a010a0a1e3a38830e824bf363e30833012e3110a0e08a2e066d2e019ee3aab2e00a2e00a0a62a2a65e3a0dee0663e19e61e10e6271100e62e1d112e61e5c0e62e10cfe331440e12e9c6e63e5cd5c6600369fae6d5c2e615c5c0a9911440e6235c5c0cfe65c7662e007ee3a367f0e00e12a2a65e3a05ee01e60e08a0e0de3a0a0e0365f8e016d1e17e68a18ad660fee3a36,0x99d2e19a1e10e1f16e94410e3a1e13c33138ff0e138bf03e900fe11abab0e10a0e108800e9a0113a11411d111e0a10e4b110a0a2e16a22116fe1101fe01fe0e120e106c6c1e1dbdb42e13340e1330a35cf1e16e93a3a1311414d2e1394f10e90efa0e1d1311d13c96fe13a110110efa41138ef110e03e906fe11fcfc0e10a0e10cbcb0d0e1d10a0a2e14411ddb3e14331e10a0a3c32e16b22104fe11bcbc0e120e1362f110880440a1e91e51e90a38df2a2a2e4aa554a4a1e50e9277990a90e15e50e9330a0e64e13e53a13a3a14e44e12e50e13113c147fe1e14a4a1e43e64a442edbaa114a4a1e50e1277214d44edccaca44ca3e4d0edc4e58a18ad445edc441eca44d11d0e1d142e1caca4caca013a10a3e8a0fe842e8caca43108380881160fe00ee50e145e13c3140e14e4389f11dcdc2e501e1386f88409ee51e09e506ee04a2e48a2e43a2e51a5e5365f007a2e01a5e08a2e072e0ce1afe4b4b2e042e03e4d2e1afe3a2e00a0d0e00e12a2a42e14b4b40bee000ee54e141e13c]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 := dS 1633 [0x701259b34180860d012534180801c92534701c925341808e901253418080168253418087901253418082a0125341808012534c418080169253418086012341877025341877012534180809012531871a1253461a125341873812534638125341879800812534080c008125340800812534e8080081259b3408e900812534087a008125340800812534cc080081682534087900812534082a008125340800812534c40800816925340860081234700825341870081253187008125341808700812537700812534088a0125468a008125478a0081253408012528460081252847008125328408b90125347b90081253408008123c53408090082534751d0081253408008167d2534083a01254e8763a0123473a701253408093a012534083a01253418083a00812534080172d2534701253438d7089d12534799e9012534087a990125340899012534cc0899016825340899601234799701253408990125341808993a012547012533bd4701253436d701a4d25347e1d012534701253bc470c0125f847e901253f84087a01253f840801253f84cc080168253f840850d0153460178534601782534760123f847701253f84080901253f840801253f8418080081253f840860fa1234770fa12534080fa1253418080fa125f8475c0125365c012534701253d1d6012534d1d702d012534798a801253408a8012534e8086a8012347,0x60129b3477a60123476016823472a6012347601692347987012537987012534080c701253408701253e877012534e808701259b3408e97012534087a7012534087012534cc0870168253408797012534082a7012534087012534c40870169253408670123477052d1253408f3d701253408701253e4d40834d70125340802912534770291253408ebd70125340870121b5340865d701253408722d0125340813d70125340870f0d125340823d7012534080998012534080901259b340809e901253408090168253408097901253408092a0125340809012534c40809016925340809601234709702534709701253709701253408090125692f34080901253892f408012ad2534709012ad253408090123fe5340825d0125341808012513e34180898012531879801253418080125318e8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1203) (nx := stop_x_7) (dH stop_P 923 6810 [0xfe1e116fe11d24b22d2d5a115e21123e2ad0e20a0e24a4a3e1666e20e7b001e7b4a0e100e1d13e7b4a1e2a7b5e5afc1e106fe116114d1fa11d1d5a3e15e9348fd1e2ad3e2a2e10e2bc1e104fe11d2ca22d2dd1e13e20e120e1d224a220e8a3e1466ae29e43b0f3b3aef3b2e43abf2e43a9f3a6f1e43a3f3a1fce4aa06ee70dee522d90a4e93a5f10a0a3a0f05e939ef9a9a1e90a0a080a0a6e94660e9d9927728e6a66994d1e90e0a2e9d993a4f6a6a006e6a39dffafa0e0a79799d920a0cb05e12e8a114643e8ad2e4a1e14be0a3a2f39ff0e4ad8aae0a7272e22e7666e25e5dae4a46646e7664714ff70a5e4a46640a3a5f3a4f0ad77dbe4a5e644663e4d2e4ad10a0ad10a0a1e4a2e16647730ff8772a0f16e76647110a02ee4a441e6440a0aab1010a0a081e7014e4a3e6002e4d2e4a3a0f000a0e4ad3e4a46641e06e7660707010ee4a4e62e04462e03e4d2e4aab2e00a0ad2e00a0a0e4ad3e4a46640fee00bee5d0ad0a7e61e4730ef729ff9e5714ef70a644668e43a551e4a6e64466440e60e71e4dbdb440e144e14a442edbaa114a4a1e50e1077440edb4e52e13c331441edbd41edb440e15e53adb3a3adb5e41dbdb0a991142443dbdb3c4dbddb42edb1e4392f002e4aa554a4a2e56607709e439af399f398f395f1e43a3a2e4330cf329df1e43a3a0e43314df37efe391f0e438cfae41e3ada40e305ee515fe0e5,0x8e8a30e01a0e040e030e00a0e04a8e02e8a3def4e8a3def4e8a2e11a1aaaa1a13eaa12a2a13142a32a411e8a3c9f5a1d15a3c4f113bbf116b6b014a10a11e8a2e1376f1349f1314f88fefe131083802e2a2e82a82a8112a1e8ad2e12e8a112a2a43e8a3c8f2e4a1e1443e16641e2a72e8a2e76647112a1e8a7e4a0a6e4a4e10e9c1e60e15e63cef11e62e166311044d112ecc1e64a668a8a6e6d0e1d11227724e2a3e53a0e5a0e43a2a7e42a2a443e2ad2a1e48a8a5e4aa554a4a2e5d244d13e2a448a2a2a3e6dae2a4e9c5e60e2a3e63cdf2a0e61662442a2a665e2a4e13e53a2e143a16e40e1d112e0c1e44a442e0caa114a4a4e50e0c2e1311042721e8a5e3a3c3f3bff3baf3b5f1e8a0e3a33313f32a5f1e8a2e3153f30e6f05ee3a0e8a55aa52eaad4d2e4d55d553c2f3bef3b9f3b4f1e8aaa55aa4375fd432cf312f2caf6efe1e8aaa55aa4dd418cf152f114fb2fe9e5d0e4d8e43c7f2e5d2e5d0e408e43a2e51a5e53c1f3bdf3b8f3b3f7e5375f435af0e41e64a0e432bf311f2c9f2a3f7e51d3f4dcfe2e40430e4cffec3fe113f0e4faaaad0eaad5a5ad4eaa65a5a43aaa32eaadaa3e43c0f5a5a3b2f443eaa3abf4466475a5a2a2f32eaada3eba6647c2fe77ffe1e5ad4eaa3a3eaa4a4a9eaa1d0e1d1e12e0bab1e100fe11d19a11d1dd118e9374f181102a2a224a113e0b4114a998a8a4e946640e2a7725e2a01,0x21e4a3f8f3e4a3e66a6a2e4dce4ad8e4a441e644d11d12e22e16628a2028a20a2e86e766277027702e20bee4a3e62e041e02e4d2e4a8a2e00a0d1e02e22e16620bee00bee5d2d26e53e644668e43a551e4a6e644660e472728e52e231e60e42a5e611448e60a0a66d96227721000e11e63e2f4cc4e60330331eccd61ecc2a4e45e2a6e54e2a4a448a8a0e4aa554a4a2e50a0a44d93e2a0a0a1e4d2a3e47e60e2a0e69662663e2ad2a2a3e60a5e2a6e62e2a42a2a2e462e4aa554a4a3e5114429442721000e14e50e3a0c0e41e0cd492e403300e5a665a5a2e43ebf5a5a3b43e8f0eaa0e466475a5a2a9f2e76647154f73b4e5a4a4a9eaa3e7f0eaa3e5f3eaa441e62e4daaa0e78eaa22d90a6e90a990a0a6e946640e2a77990a0a990a0a5e99a9a0a0e98803adf998e5a662a2a45a0e90e2a3e90ad1e2ad2a2a3aff0e2a00e2a0a0a5e9fafa0a0a2e2a2e1464d2e4a9e0a12722e7662e29e4a0a3e4a0e0a3e3f00ee0a3aaf4a0a0ade8a2e11a1aaaa1a13eaa12a2a13142a32a411e8ad5a1d15a10a110a0aab10a0a0147e90a10a1e831083802e2a2e82a82a0a110a00ee8a1a2e036e6a32e042e01e8ad5a9d95aab2e04a2e00a0ad0e8a4e90a90a0bee09e5d00ee4d0e408e43a2e51a5e590a90a6e50a3e40a0a1e632df316f2ccf2a8fbe50430e40a990a1e8a7e6a1e01e8a3caf5a1d15a3c5f2e01e8a2e1377f134af05ee,0x1dd22ddd2eeb1e0adbe0add0a0a4a417f0a0a5eeb411f0e0a40df3e0a0e82e22e8282215df3e0a408f2404f0e0a20011d20e12eeb04fe22eebd2ca22d2dd22ddeb22a2a6e20b0b20e6bd24e0a0eeb2410f240cf00ee29e5dce4412f0ad0a6e50a1e432ef318f2cff2abf9e50a155fb9fe0adc0e408e43a556e29fe1e0a0e430e400e430e411d29fe0a0ad0e0ad0a440a0add0a0a0e29fe1e0aca2e0a15cf0a0a407f403f0a10016b226b04fe04fed1e29feca3e0a0eca08801001ca226b1eca11caca1e0ad4e0a9a0a660a0add0a0a1eca4ca0aca5e0a8caca0c5fe0a0a406f30a9e6a1e06a226ad0e080f15a0de0a12ee0bcbc5e0d880e088d0e2d23e8d2d222e800e82e0a5e02e22e8caca220e01e0a31e2d1e82e22e8caca20e82003e0a8870e2d23e8d3321e02e822e81e0a0e20e0a443e8a2e4a3e8a16a6a4402f2e4a1e8a0a2401f113fef4e1662e216a6a22e7662e28a4a4a3f8fce4a8a2e4a34fe220e4d7e4400f3fff3fdf3fbf43e8f6e4de73f9f0e43f5fbe4aa4e70dee511d12d115e961fe224998a8a4e94660e127723f7f0e13f4f05e93f3f9a9a0e108800e0b0118a1141e1d112e29e6a24b4b12e21e10a0e2443e1664e23b1f1e28a1e941e9d2e6a66114d2e13faf12e971711d128a110110e7b4113f6f11006e6a3f2ffafa10e2acbcb011d0e1d1222e10e6b0e8a3e14665e21e16b6b2e12caca0e13bcf3e,0x420e6b0a6b2d6bd0e6b6a6a8d6b0d6b80160f62fe3bb3bbddddcadcadcadcad440f43bf40bf3b450f44af444f3fbf3b3b2f3b395fcaca3bab440f43bf438f4434f431faa3b42cfaa422f418f43b4414f1eca43b01fe40bf3ba9fe31bf2d3f2aef265f24dfeefe20efe6fecaca19ef3b90fec4febbfe80fe3b33bda40af3405fda3b5e04feeb01ee04fe8e0dae6a5e0d06a2a2a6ad2e3afed0d0070fe0433f6a1421f2a2e1413f140ef12e0d06ee09e9d00d9229d2e3afe70fe0a0a3faf6e0a394f2e0add3e0a42bf7bbe0ad0e0d2e23afe1101f0f0defe9e2006b2006e1ca00d1001d0e170fe00a0a0e12a2a0a2e10a10ad1e1437f91142af2a3e1415ffafa0e1d1e0dbe02e9229d2e3ffede0a420f0bae0a2e22e828228ffe5e0a5e9d1d10a70fe1ebebab2e82923e1dd1d10e0ad11432f91141ff0b3e1412f9a9a1008e86b222e1dcaca1002e80e4a66464d2e4a432f0ad2e12fe4664731af72adf2e76647157f70a03ee4a2e1dd1d2e12fe1e0ad7e0ad0a0a5e12fe40e0a63e0a6e8282215ef3e0a409f270a0a226b211e12fe26b26b1e2ebeb417f3e26b210e12fe6b6b226bd12fe26a6a2e291e0a417f21e0a7552466be20010e211ca2caca6b1e28a3e21e8a1eeb3e8adddd3e8ad2eeb420f41ff0add0a1e8a1eeb393f0a35df0a32ff319f2d0f2acf1e8a1eeb1effe3feddfe19df0a156fbafe0a241ef215eebdeb1dd,0x7fe396f37af35ef34cf05ee7a0e0d2e0d0d2e0de07fed2e0d2e092a2a9d0e07fe15ad0d3e0446f06e9379f134bf1a09ee00e245af2e10b114a220e8a3e1466225e8222e1dcaca20a0e2d0e20e6b8a224a220a3e200e6b459f08af91e011990e6b0e8a41ef775574664ae00e6bca110dcaca02110dd4e0220e022e5cfe04fe0cad0ca00d0d458f5cfe2e2000e2d220b0b24a228a8a2277552466ce20e1226b6b3e1dca1457f0e1452f0e10a11d2e10e6b0e8a11e6b0a118a1143e146611ae801eca461fca4e16611430fcc3e1416f410e30e16e86b224eca0a0e1d110e0a1ecadc1caca3e80ca00456f088f43df2e043df44436f2a42ff2a428f6655343349e06b22004fe04fe00eeb00112110dd4e02006b3eca0e00eca100243cf0e0d0d043cf66435f2a42ef2a427f45eca9e00e1ca464f460f455f0e16b22104fe11ebeb0e100e1451f0e10a11d2e1441142df0c3e14410e3a144110eca3a1140e1ae8cad22eca96a6a922990e6b0e8a41af46eca4426a6ac6fe0ebf32c32c1006b6b2eca0e2110e0a1ecadd1eca0880caca2ca22454f087f22a2a20b24228a8a22775534336e21000e204fe04fe20eeb226b1e20a0a2242262244e2001223eca0e20eca22a2a2e29a24223eca4224228a8a0e24ecaae2cacadd0e6bca453f086f1000e6b04fe04fe6b0eeb6b6b2296a6a92210a6b2d6b12990e6b0e8a419f77553466234,0xe0484f1e0d1e192a2a3efa2e13e00c004100e11efa00410e06a6a499f1d1e192a2a106fe11fcfc115a5a2e1451f3e148ef1e0483f5e06a6a8a1e941e96efa4940e6a1efa0e90e6a0e939399482f92cd91efa001efad6a6a001e6a4efad0e9d0e90cbcb08e5a1efa2a2a42afa0e5a08ff2a0b0e2a248df1e2a481f2a2a62a1e7b007b7b5e2a06fe5a5afcfc0e5a990a112e2a220efa001efa43e2a2e7b43e2abefa0e2a0efa2a9a0e2a212a2a0a31e2a480f3e2abe6a693994942e6afa498f9d99099099499d6a6a002e6a06fe99fcfc995a5a0e90e6a4e97939947ff9bb9090d9cb0490f01fe5aaa5a45aaa5a45ad5a5ad5a5a3adfafa45afafadd4dfa5a5adfa5a5ad496fab492f496f492f490f5a450f44af444f3fdf5a5a3aef398ffafa352f48cf488f3eada5a35a47ef478fda2eea267f5a5aea1f3ffafaead0feea49feeade06fefc7e06fe4e0d0e0be6a5e092a2a9d0e44fe15a2e0477f02ee0fcfcab0070fe05e9d1d2e80e0a6e99a9a00dd10e070fe07e937cf1351f487f1e0476f3e00a0a6e9dfafa11e09e91e09229d0e5dfe15a0be0a05ee01a3e07b00ee0ad0074e1a3300d3d37d2e1a487f00442f73eaf3b7f71e1a397f3334ef03ee1a0e0d2e070d2e0de22fe32e0d2e092a2a9d0e22fe15a0d3e0447f06e937bf134df7a06ee0d00d5e07fed00dddddd2e07fe477f476f0044df441f3fcf3e9f3b6f3acf1e,0x1d1000a0a0e12a2a0a2e10a10a4e00e0a6a222e1d4b4b12e01e10b0b02e19a9a0a0a2e0443f11ae6a2215a8e14e00e20e08a4e1664e2ae6a226a5a11ae27b0040e22e03e1014e2ae50e09e41e4b0e08e43a2e51a5e51e16e50a3e40a0a30e41e0be50030e40a1101e6ad2e16a22116fe1101fe01fe115a5a8e10e01e10100e10e0110e030e12e02e1226a1e11e6a1e4b7e11e00e10101e140e14e0a6e03e7b005e6a4adf004abf95a5a0e90e00e948bf1e047df0042a2a2e07b6e6afafa2a0e95e2a1e00e2a0e04e7b00ce6a600492a92a2a95a0e90e04e971e047cf3e02e7b6e94acf004aaf1e7b49ff0e092f15a497f0b7e921248af0e047bf2e25a1101f4f098fe2e2dae7b0a6e7b3e2a0e08e6a600410015a0e1497f2e148ff1e0486f3e0d8e6afafa1e12e2a2e04a000e7b4e04e7b6e6a7e01e7b49ef0e091f95a2e0d00a000b03fef0e7b4e92920bee04e2a1e0d117b9e6a600412a2a15a2e1452f3e171e0485f5e0d006d01efa002efa1e6a49df1efa09a0e044cf1131e047af0023fe23fefa1e092a2a4efa0a110a1e0ae50e05e449cf4e50efa0e08e43a551e23fe5e5493f00445f8e535ff1e4fafa361f0e41e0be50030e418ef011cf0e0d004d00e23fefafa3e01e6a49bf5a49af23fe23fe0efa1e092a2a906fe06fed1e23fe5a0e0493f0e044bf0e10a10a489f1e0479f5e0cc004105efa00efa6a6afa4e131,0x22e8d8d8004d3f881e038899d4e148fe1886e9d330e1d8830e8befe16e9d9a9a1000e80e08dd884b6f4e80b0b92e89a9ad0a55fe180e00e8165f14e87baba2e8d3383e03884caf8822d3e12e06e9d1d13e0d88c0fe00d0e9d0e900fe11abab0e1dd00d9a00271f10e03112e5a0e18e6a4b4b6e27b3e2a2e1664e24aef22ae6a2a2a15a6e19e2a4b0f4e166013e00e4b6a6a4b4b4bef3e16a223e4b2e10e01e1cccc05e4b12e04a7f0e10e06a6a4c0f0e16a22116fe1101fe01fe115a5a6e12e01e10c0c02e13304a8f0e12e00e6a1e4b6a6a96a6a222e6a4e4b0a0a6a6ad16a226c6c8e6a446a2e4bca6a2c336a0e4b06a6ad6a6a0e4b0e5a4b0e5a094f2a25e2a16fe5a5a01fe01fe0e5a6a5e28e5a4334e24220226220223e2a3e4b0e20e4b2a4e23e2a4223e4b03e24e4b4e24e6a4b4bff4e6a16fe6a6a01fe01fe6a6a5a5a6a6a96a6a221216a6a06a0d6a6c8e6a446a0e66a446a6a06a6ad6a6a06a6a6b6abb336a1e5a4b5a5ad4b5a5ad4bdf4b9f4b4f490f5a40bf3b3fff5a5a3b399f4b4b3b1eea269f5a5aeae7fe4b4bea3beabdfeea5e5a01fe7e16fefc490f5a45aaa5aaa5a45a44b2f1e4b45abc40bf3bdaea35a3eada5a5e16fe9e6ad2e06a2a2a6ad2e3bfede00e0a6a2a2a2e1d1d108ee044ffd002e9229d2e3bfe8e0a363f12e23bfe1101f6f0e0fe2e25e9d1d11e01d00e0a0b00ee0a449fd0a0a2003e10,0xd9ad9ad9ad4bdf4b9f4b4f496f492f440f43bf400f3ebf3c0f3b0f39af9a9a355f332f31dfa8fe2b0f26bff5feeffe210fe8fe9a9ad4fe97fe168fc7fe123f52fe83febc440f43bf44f7faa4f5faa4eff44edf44e6f1e9a44dcffc496f492fda4d9f34d5f34d0fda4cdf5e00feab01ee00fed10e9d96a2e93a5f1990b0b5e9d9a9a2e9889b5fe80806b94f4f0e943e94660e90e0b4d8f779110e0bd0e13e8d998a4e94e4f14def112e83c4f10e900fe11abab0e1dd11d9a11d12e84110a0a990b0b990b0b7e90b0b9d92a7e90b0b0882a2a224991e0b4ecf3e94e3f94ddf90e2ababa211d19d0e13e840e9d3e9466112e83f7f14e9d9a9a1d12e80e0b9e5d9e46e0ffe4b3f491f439f8e5364f447c0e408e43a551e0ffe5e530e4365f0e4331f31cf2d5f2aff8e51bbf4418ff162f11ff82fe440430e4dd1199d1e0ffe4bcf4b8f495f43ff0e100190b0b900fe00fed2e0ffe110a110a88167f85fe8080439f43ff4dd41e0ffe4e2f9a19a441491f495f0e9a4d7f4d4f4cef4ccf999a0e12e86e9d9a1330e12e8366f11e94e9ad12e8411dd100190b0b91e9a11999a096f096f1e9a4bbf4b7f494f43ef19a9a0a1189a9a088166fb4feca43ef6dd61e9a49a0ffe1e9a4dbf9a1fa494f4d6f334cbf99d0e12e86e94411d9a112e838ff12e900fe11abab0e10ffe1d12e80e9a22d800881e05e80b0b02e89a9a00a0088002e8d2,0xb2e1d9a9a1d0e14f0f13e8411e0b4a11e0b00e9500f902e92e0998a0e943e946643e00b0b4e9d9a9a1e92e046df9906ee0b4fff2e18fe1e0b0a2401f0e0b4e9292e258fe2e0b1e18fe68fe099fe22022000bd4e0b4eef2e94e7f94dff91e094d1f0e03e0b51ef092e18fe00fe02e18fed09a00d0d51bf00515f4fef18fe1000a2e02119e0472f0d222e0b4a4a1755746643e011d00e0b5e9d9a14fdf3e1d114eaf116e84998a8a9944110e0b8a1143e1466112e81d01e9a50cf9a9a4bef115e84cccc2e14e9f410e30e14e890b0b4e9ad0e14e1f13e8411e9a7c11e9ad09a9a09a004fcf098f0e043df2e043df42a2a6655343345e090b0b000fe00fe00eab00110a112e0467fd0e00b009d03e9a0e00e9a1000a1e043cf5e0469f0d043cf42a2a45e9a3e01d2e19a513f50bf4fbf0e190b0b100fe11abab0e103e1d114daf118e840c0c2e14410e3a144110e9a3a1140e12e8999ad92e9a6a3e986feca6e94490e31e92c339d199d00e93e9a2e90880d11e9ad91e9a229a9a99a0b0b4faf097f2a22a22a2a220e0b7755343340e2a3321000e0b00fe00fe0b0eab0b0b990a110a0880611e0b6d1e0b10011e0b3e9a0e0b0e9a2a22a219a9a0a89a9a02a2a2244d3e9a4411e0b5e9a0e2a3321e9dd0e99a4f9f9d199d01e900fe99abab0e90b0b6a3e9d99d1e9d90d989963fe6b6e94490e694499d99d9941e9bb339dddddd9a,0x1e4d0eaa04ee44fdf5a5a457f3e4d4d4e407ee70aee51e43a7e44fcf5a5a456f5e41eea1e42e3ea3ea03ee3aae4d0e4d0e4da40e30e420fe0e54e43a3a4e466ae44fbf4c0f499f455f1e43a3a3e4d4d0e4331ef3fffe1e43a3a3e4da430e4393fe353fe8e50afe8e5ce44faf5a5a454f5e435a5aa6fe1e42e392fe388fe05ee64466445e64466440e60e30e41e4a2e69e4d0e4d6e44f9f4bff498f453f3e63e4d4d02ee7d0e7d6e7ae533fe8e75e0b502f2e4cfe6e9212e22e8282291fe2287fe244f8f2e0b2e14e8f14e0f17b497f11e88e0b0ace0b4a3a5f0e0b01e0b3e1519f517f1501f0e1497f116e84a4a10e8a3e1466113e80b0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 := dS 670 [0x140d25347073d1253470190d253470c98012547011ad25347040e1253470160e25347f8d01534601d9534601d92534775d012534707c12534701259b4e87a8d012534798d01253470125305d4798e901253408e9012534e808095d125347011c253477a98012534087ae90153477a012cad347084d1253477a084d12534080130d253477a0130d25340898012534cc0848e012534706ce12534798016825340801682534e8080168534cc7f1d016823477a0168534710d012534710d01682534080120b5347016820b53408b8d016825340801682bad534087901685347012b2d534701253453e7027d12534701a0d25347012532bd470125347b2f70a5d1253470137d25347d3e0125347012531b2f47f7e012534704ce125347e901695347016968534703d012534701253488d756d01253470122c534714d1253461241d53469860123470c6012347601234e87]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1203) (nx := stop_x_7) (dH stop_P 1332 2703 [0x267fe20dee51e09e504ee009ee50a0e0d8e0329ee51e1440a1dce51e8330434e46e3112a09ee51e1de532328e52e2d0e408e402ee3a020e30e40bee51e0ade5d0e400aee51e32329e53e0a0230e400ee608e650cf6a6a461f9e636a6a2b7fbe6316ff366fe4ce6d6e69e50e3a03ee40de48a1e450bf6a6a460f6e5d4e42dfe2dfe6a6aa7fede50e2dfec9fe2dfe65fe6e4a3e646a6a3e452cf2e4a50af114a1f111e4a2e16641e86e76647110fff02ee4a441e6440a1504f1d10a1081e70110ee4a032e08a044e03e452bf2e4ad2e00a0509f2e05e4a46640bee04e4a3e6462e452af2e4a508f2e0a7e4a42e0a72726e7662e2d0e0a00e0ade4a440e63e0a020e70e0a9e4a504f10101d1be4a0e6462e4529f2e4a37ef6644668a3d1f44507f0e145ff17e4a2e437ef664356f41320f717e701770d46647110fef4e4a3e6002e4528f2e4a506f0045cf5e4a466403ee7a1e4ade1a2e3432e4527f6e1a505f4c2f4a0f45bf1e4a5e1a433453af1eaa0e65a5a2e4502f501f5a49ff5a45af0eaa4466475a5a2b4f2e76647c8fe789fe6eaa4a4a2eaa3e72eaa440e60eaad0eaad0eaadaaa0e78eaadbe4500f5a5a459f0e43c8f3e401ee701ee5aaaaae4d0e4d02ee7445eaa533f443aaa32eaadaa4465a5a2e4d2eaadaa4fff4fef5a49ef5a458f402f1eaa4466432eaada2eeaa2fe0eaa0e76647ea7ead4eaa3a9eaa4a4a7eaa,0x1a05ee53a3a7e43e19e504ee0ae43a3a8e424244e13fe4b4b44b4551f0e4542f452ef2e13fe514fae0a42e0a122f1f2e21e13fe44b4b2e23a0e0a00e0a40e0a8a0e0a5e13fe440e4b3e0a00e0a30e0a0e11e4112e4d1113fe13fe1e50e10e40e11e42553f2e19e5ec2e133014d44eec0efa01013a1448a98a1443eec0efa4fa2e452df0eec1efa44fafa444daf0e1465f15e92e4fafa441325f2f0f14251f232f41eec3d01310d4fafa4d1fe1110af1e11e44e16e412e4d11ecec0e10a1440e12e40e10e431104555f552f40e81e4882e4d555b5b3e52d0e83e43e02e89e530e8110e01e81e44e80e44e32e40e32e1b2e0133d4dd0e846e30e4111e46e3abe4513f6a6a464f6e5d1e436a6a2bbf9e53175f38afe0e4003ee40aee4a0fee3a512f114a5f115e4a510f10a1d10a11e3a3324f882baf17e70833012e311b6fe02ee4a06ee3a3e01e3a2e08e3ad2e00a0511f2e01e4a5e3a0dee01e4a05ee3a0e0a4a4f0a0a3e4a9e3ad0e0a00e0a5e4ade3a1e3232e26e3174f3e0a0230e0a1e4a05ee3a510f10101d1ae4ade3a357f414c4f14a3f113e4a9e3a357f41e3323f311e77e301330d3173f11105f104f429ee61e1660a1dce61321f882b8f166063ce68112a0026ee6d2e00a2e09e60dee00bee61e0ade6d0e6007ee63e0a333f22eff28e622171f3e0a0230eee600e6d08ee61e1be61e41122eef29e632e6022170f2,0x9e3a7c0e0a00e0a40e0a8a0e0ade3a1e3232e25e30e0a31e0a0130e0a16d105ee3a410101dc1668a98a166de3a4e1f0e146af113f1f93dbf999e3a1e3326f313252f367e301330d3313310df4e6a2e4519f4e2a5e56a2a6a8e2aaa554a4a2e52112e00e69e6a2e12a2a41e100ee000ee3a2e602ee055df3a3e06e3ade41e09e504ee07e41a3e5562f0e0560f8e020044e14fecaca002e4530f2e14fe0a0e02e0a3d9f3e0a42e0aab0a0e00e0a40e0a8a0e0a5e14fe440eca0e0a3e02e21e14fe4caca2203e0a0030e0a02e4001e41e09e56e02e4d5514fe14fe5e555ff0e08c55ff2e010044e8c9a9a002e452ff2e8cab11e00a1448a98a1445e8c441e9a4410e00e13eff93d8f3e9449a9a444e040234f01e8c49a9a03d003100194f0110e02e41e09e5001e46e02e4d558c8c2e50a55ff0d7e06e2a4e60e00e61002517f2e043e2a5e66a2a6a2e2a100105ee3a10e0111e97e3a1e030306e3011000a11e0ab1668a18a966de3a2e01e300200605ee3a0a0e03e0a7e3aab0a0e00e0a40e0a8a0e0ade3a3e02e26e303e0a0030e0a444e11e40e14a442e0caa114a4a1e53e15e80e0c4e50e3a113e63a3a0c0c2e12e8000e15e53a00e53a04e4002e41e62e4aa554a4a2e5100d515f0114255af402ee0400ee6ad0d1e3a1e43a6e9b2e12a2a45e107ee04e43a3a4e466ae41e17e455bf4557f442e87e4556f4344881110bfbe5,0xa4e06e7662203e0a0030e0a6e4a3e6002e4538f2e4aab11e00a1de4a441e64410e0117e4a0e11e644e06e7660770077007011001e8a5e3a522f00470f1e8a1e3a1e01e8a2e303005ee3a0e8a55002eaa566f002e4d55d55521f0046ff1e8aaa55aa4dd41e01e8aaa55040d0d3fe0130f09e5566f40e08e4537f2e5d1e50e60e08e43a2e51a5e5520f0046ef7e5380f436af2e40a4d0e41e07e5001c6f2e40030e4d2fe012ff00e8a1e12eaa10011e8a536faa1d1aa10e0111e8a4e92120e02e2aa1101fdf01c5f22011000a11e0ab15e8aaaaa5151aaaa423132412e03132001e8a4c002eaa565f0055ef1e8a535faa4cd4caa1e0a4aff01e0a1e8a8e0aab1e0a4a4a1e0a40a6e8a30e0a50e0a40e0a30e0a3e02e2aa4c4c01fcf01c4f2203e0a0030e0a0e0d04a6e8a6e4a6e02e4533f2e4a1e051ef2e00e4a568f4e166409ee0ae600ee451df2a2a46cf9e51e2a9e572a72a644668e43a551e4a6e64466440e60e70e44e4a3e62a2a2e4532f2e4a51cf2e0a7e4a42e0a1e2a6e7662e28a0e0a00e0ade4a440e63e0a010e70e0a7b7b01018a11e4ad04ee4a4e62a2a46644663e4531f2e4a4eaf0e146bf1ae4a4466441e2a77017702a6e76647112a660e13e62e14a668a8a5e61e11e81e62e1d410e32e12e83e44a11ecc000e12e9c8e6d0404e6100d51bf0113e01e48e626564f21e01621de3a543f4e3a51af5e0a3dcf22,0x9e5567f00ee44a0e408e43a2e51a5e5526f6a6a475f6e5382f3e40a4d0e4334f6a6a2bcfbe50430e4199f17af132f8bfe9e6a16a6a11e8a53cfaa1d1aa525f4e0a1e8a7e0a4a4a1e0a01e0a5e8a30e0a50e0a40e0a32e0a116a6a2e2aa112200f21c9f23e0a0130e0a1573f8a8a7e6a16a6a11e8a53bfaa1d1aa4101014a15e8aaaaa5151aaaa413231424f0f0e1474f11e8a4e92128a8a116a6a2e2aa112e9fe21c8f232013102e25e053af2e4a6e166400ee0ae8ad1108ee0569f8a00be501ee60e08e43a559e4a524f00473fae51e60e41e0ae51e60e470704e4a3e6002e4539f2e4a0a0e00a0a41e0a4e4a0e0a0e60a0aab0a0e00e0a4e4a0a8e4a440e60e0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 515 = stop_d_8.length := by decide +kernel
def stop_d_9 := dS 366 [0x9801253470c0125347012534e8701259b347e901253477a0125347012534cc70168253477901253472a0125347012534c470169253476012346701253470901253470125341870081253473a012534799012534701253f8470fa125347a80125347890125347012195347088125347ca0125347390125347012534ba7c801253479c0125347aa012534701253fb478b0125347da01253476a0125347012495347bb01253475a0125347580125347010a25347480125347]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 515) (nx := stop_x_8) (dH stop_P 196 2650 [0x3e7ad0e7ad3e8a05fe05fe1e7a0efe0efe1e7ad0e7a3a0e7ad0e7ad3e7a1a1ad0e1ad8a8ad3e8ade1a33d3d3a2e1ad2e8ad2e1addddd2e1ad2e8a1e1ad33d3e1a3e8a6e1a12cf5e1a4e4a3e6002e4d2e4ad00d5e4a46641e7a2e4abe7ad0e7adbe4ad0e7a3a0e7ad0e7ad3e7ad4d44e1a3a3a43a2e4d2e1adddd7dd71e1a43a3a48e1a3a3a7e1ad0e1ad0e1a42fe0e1a8a0e1a05fe2e1a0efe2e1a0e7ad0e1ad3e1ad00605ee3ad00d6dd65e3a4e7ad7a7a2e3a7e7ad0e7ad0e7a42fe0e7a8abe3ad0e7ad3e7ad7d77e1ad0e1ad0e1a8a0e1a42fe09ee3adddd7dd71e1ad2e1ad2e3a2e1ad7e1a3e3a3e1ad0044e35fe33002e4d0e35fe33d00d4dd431a1a3006f33006fbe7a0e3a3e7ad0e7ad0e7a42fe0e7a8a0e7a05fe05fe1e7a0efe0efe1e7a0e1ad0e7ad3e7ad7d74e1a33d3d3d37d2e1ad0ad0a70ad0a1e1ad330a1e1adae1a81fe3e1ad0e1ad0e1a42fe0e1a8a8e1ad0e1a3a0e1a7a2e1ad00d5e26fed00dddddd2e26fedd00dddddd1e26feddddde7ad3e7ad0e7ad0e7a42fe0e7a8a0e7a3a7a0e1a0e7ad0e7a3a0e7a1a2e7ad7d74e1a33d3d7d37d4e1ad0e1ad0e1a8a0e1a42fe8e1a3a0e1ad1adddd7dd71e1ad33d7a7a07ee1a0c7f7a7ad00d5e2cfed00dddddd2e2cfedd00d0ad0ad0a2cfe1a1a0ad0ad0ad04ee7ad7a7ad0e7ad0e7a42fe0e7a8a0e7a05fe05fe1e7a0efe0efe1e7ad0e7a3a0e7a004f2e7a,0xef189f178f415ef148f41e0dfe43a3a48afe48fe0daf77feddd4ddd44a48a48a44a405fe05fed6e0dfe15fe99fe40e3a7ad1a41ad7a4d6d6de3ad4e3ad0ad0a60ad62e3ad2e3a319df3177f315df366e384fe30ad0e3ad0e3a4a0e3a8abe3a15fe3a3a7a0e3a1a0e3ad6d67e3ad0e3ad0e3a8a0e3a4a09ee3adddd6dd62e3a0dfe3e3a1c5f3a319cf3176f315cf361e3a1a2e3a7a3e383fe3affed4d44e15fe3a3a43a4d0e4d4d2e15fed0ad0a40ad41e15fe99fe40e3ad3addd4ddd44a48a48a44a405fe05fed3e15fe9b3a3a0dfed40e3a1b1f19bfcefe175f4c5fec1fe43a9b9b3a43a3a40a82fe50fe0a1a47ad1ad7a4d0074e1a3300d3d37d2e1ad00d7dd71e1ad33d19af05ee1a76fe1e7a4a0e1a8a8e1ad0e1a3a0e1ad0e1ad3e1ad00d5e28fed00dddddd2e28fed00ddddd1e28feddddd05ee7a0e1a4a0e7a8a0e7a3a7a0e1a0e7ad0e7a3a0e7ad0e7ad6e7a8a2e1a4a1ad007de1a3a2e1ad3300d3d37d2e1ad1ad2e1ad1ad1ad00d7dd71e1ad33d4e1a174f01ee1ad00d5e27fed00dddddd2e27fed00ddddd1e27fedddd1e7adbe7ab6fe2e7a0e1ad4a1e7ad8a1e7a05fe05fe1e7a0efe0efe1e7ad0e7a3a0e7ad0e7ad3e7a0e4ad2e4a3e6432e4d2e1adddd5e4a43341e1a4a01ee1ad0e1adbe4ad0e1a3a0e1ad0e1ad3e1a1e8a5e36fed00d1e8ad0e36fe1a7d00d0e8a771a1a7dddd1e7a4a4e7a0e4a2e7a49fe,0x4a05e01fedd3a03ad1c2f0bc6bfe0a7a01a01a07a06cfe01fe08ad4a08a04addd0d0ddefc3ad1e7f03a0ddd00dddddd2efc57feab56feddd022ff22efeffe21af20ff1fdfe8fe1efc1edf1dcfe2fe1c7fdd1a07a01a0dd7a2e092fe08efe00efc0139f0befe0b7fe051fe0dddd5ebcddddddddd2ebc22cf9ffe6bfe0addd219f0a1fcf0a1ebc1ecf0a1d0f0aabddd4add8a0ad8add4a0a5ebcdd3a0a3ad1bff0a01fed0a1b5f1a3f18cf17df91fe90fe8dfe144f1ebc138f12ff120fbafe0a86fe63fe0ddfb0fe0a1a0a7ad1ad7a0a0e4ad2e4a3e6462e4d2e4adddd4a20ef6e4a46647d5fe717cf6e7664752fe70ccfd0e4adbe4ad0e4a3a0e4a0e8a7a0e4a1a0e4a1e8a5e37fedddd1e8ad0e37fe4aaad0ad0a4ad2e8aaa4a4a0a1ebf0a1cff0adffe1a1fcffe17bf1e8aaa4a4aaa137f12ef11ffb9fe0ab5fe7dfe0ad0e8ad3e8a3a8a0e4a0e8ad0e8a3a0e8a0e4a7a0e8a1a2e8ad0e8ad8a8ad4e8a9e1cfe05fe8a3e1cfeddddd8a3a2e8ad8ad2e8ad0e1cfe4aaadddd4a4a3e8a1f8f4aaa4a4aaa1eaf1dbf1cef1c6fdefed4fe96fe17af1a2e8a7a2e8aaa4a4aaa136f12dfbdfeb8fe108f85fe40fe5efe4e4a3e6462e4d2e4ad0ad0a2e4ad2e4a4664dd1e4addce4ad0e4a3a0e4a0e8a719ff7179f6e76647b4fe70a4a4a7a4a1a0e4ad4d44e0dfe3a3a43a2e4d2e0dfedddd4dd40e0dfe3a3ae4fe0e3a99fe4ddfe19,0xfff0e6f7bfe1e4a9e3ad3a4a9e3a276f260f248f234f1e4a5e3a1cbf3a31a9f394fe1e4a6e30fef37afed0e3ad1e4aae3ad0e3ad0e3a7a0e3a1a0e3a1e8a5e33fe0e3a43a44a3a2e8a282f0e33fe3a3a275f6dfe247f233f0e8a664a4a3a43a3a41b8fd9fe193f182f0e8a664a4a3a43a3a410cf0fdfb2fe0d3fd0e8ad3e8a05fe05fe1e8abcbc1e8a0e4ad0e8ad0e8a7a0e8a1a0e8a3a3ad0e3ad4e8a06ee3a3e8a5e3a274f25ef246f232fd2e3ad2e8a5e3a31a7f3181f1a2e3a7a2e8a6e389fe3b1febe4ad3a43ad42e4a3a3a281f2e4ad0e4ad3e4a05fe2e4abc2e4a0e8afafe25dff4fe231f5e4a41def3a3a1caf44a4ad4ad4a4a77d8fe7cbfe6e73a3a44a4ad4a7a4ad4a1a4a4a7753fe75ffedddd3ad3ad3ad3ad272f25cf244f230f21df211f200f1fbf1f0f3a3a1c9f98fed7fed1fecafe16dfc6fe14ff146f13cf3a3a119f10bf88fe0e4f79fe5e05febc7e05fedddddd5eabddddddddd2eab25bf25af259f57fe56fe22cf9ffe21cf210fe9fe68fe1eab1eff1ddf1d3f1c8f1b6fd6fed0fe17efc8fe160f14ef145f1eab13bf130f123fbbfe10af64fe87fe47fe78fe0cefbc22cf9ffe4ad8ad8ad4ad5eabdd3ad3ade5fedfc57fe56fe7ad1ad1ad7add00d5e01fed00dddddd2e01feddd6cfe06bfe0a69fe0a1fef0a1e01fe1eef0a1d2f0a1e093fe014df01e01fe13af0122f00a060fe0fc6cfe04ad8a08ad,0x4a2e8a3a8a0e4a0e8ad0e8a3a0e8ad0e8ad0e8a7a0e8a1a0e8ad6e4a3e6002e4287f2e4a27ef00f1fe0e4aeafe3e4a46641e00e4a153f4e766470708aae4ad0e4a3a0e4ad0e4ad0e4a7a0e4a1a2e4a5e8a2baf4a4a5e1dfe05fe8a7e1dfed8a3a2e8ad8ad8a2b5f002a7f1e8a286f0e1dfe4aaad2e8ad8a27df27cf0f5fe023af9efe2e8aaa4a4aaae6fe1dffe3fee1fe1a2e8a7a2e0c9fe2e8aaa4a4a013df0bffe010ff061fe01e4ad0e8a03ee4a664643e4ad4a3a0e4a285f2e4a27bf263f24ef239f3e4ad4ad4e4a466471acf7cdfe3e4a7a4a1a4a4a3e7664766fe77cfed6d65e3a2b1f7e3a290f4e3a27aff7fe24af238f6edfe9cfe65e3a3dbfe3185f3c7fe366e365fe34efe20fe3a3a4a0e3a8abe3ad0e3ad0e3a7a0e3a1a0e3ad0045e0afed1e3a6efe2e4284f2e0afefbfe00237f4214f9bfe41e0afe43a3a41e040152f41e0afe43a3a410ef0b3fe00e3a4a48a48a44a405fe05fed6e0afe20fe6efe4dd1e7f4dd1c2f47a01a41a07a43a0afe3a8a2e3a4a3ad00606ee3afefe9e3ad2e3ad3a278f00f0fe69dfe9afe65e3a1a2e3a7a2e030306e3030d4d44e20fe0e3a6efe4d3a3a29df0e4fcfe4283f0e20fe2e3a4a48a48a44a405fe05fed3e20fe9b3a3a0afed4277f261f249f235f4ecfe204f43a9b9b3a43a3a4e5fe4dddd1bff4e0fedafe194fccfe4162fc3fe43a9b9b3a43a3a41a47ad1ad7a410df0,0x2c3f3e8a5e38fea7fea6fe2abf2a8f1e8a288f0e38fe4aaa280f27ff264f251f250f23cf1e8aaa4a4aaa1f2f1e0f1d7f1cdf1bafdcfed2fe95fe1e8aaa4a4aaa13ef131f127f8cfe8bfe67fe80fe4ffe]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 41 = stop_d_9.length := by decide +kernel
def stop_d_10 := dS 7 [0x125346]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 41) (nx := stop_x_9) (dH stop_P 196 49 [0xdddd5e0efeddddddddd2e0efedddddddd1e0efedddddddddddd1e0efedddddddd]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 4556004731214399624
def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [12, 6]⟩, ⟨.not, [9]⟩, ⟨.and, [13, 14]⟩, ⟨.not, [7]⟩, ⟨.and, [11, 16]⟩, ⟨.or, [17, 15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 24) (p1 := 28) (p2 := 60) (p3 := 62) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128874__k13

theorem PEqualNP.Outside.V_meta_128874__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4556004731214399624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4556004731214399624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128874__k13.upper, PEqualNP.Outside.V_meta_128874__k13.lower⟩
