import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_128674__k13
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
def WT : Nat := 0xfffffffffff0fff0fffffffff000f000ffffffffccccccccffffff00ffffff00fffff0f0fffff0f0fffff000fffff000ffffeeeeffffccccffffaaaaffff00aafffafffaf0f0f0f0fff5fff5f0f0f0f0fff0fff000000000ffeeffeeffeeffeeffdd0000ffdd0000ffccffccddccddccffcceeccffcccfccffccccccffcececeff55ff55fa50fa50ff33ff00ff33ff00ff303030ff303030ff300000ff300000ff0aff0aff0aff0aff00ff00aaaaaaaaff00ff000f000f00ff00ff0005000500ff00f0f0ff00f0f0ff00f000ff00f000ff00aa00ff000000ff000a00ff000f00fefefefefefefefefafffafff0f0f0f0faf0faf000000000fac80000fac80000fa00fa00fafafafaf5fff5ff00000000f5f0f5f0f5f0f5f0f5770544f5770544f5550000f5550000f500f500ff00ff00f0fff0ff00000000f0faf0faf0faf0faf0f0ff00f0f0ff00eeeeeeeececececeeeccffcceeccffcceecceecceecceecceecceecccfcccfccddccddccddccddccd0d0d0d0d0d0d0d0cfcc0000cfcc0000cececececcccccccccffccccccffccccccff0000ccff0000ccfcccfcccfcccfccccecccecececececcccffccccccffccc4c4c4c4c4c4c4c4c2c2c2c2c2c2c2c2c0f0c0f0c0f0c0f0aafaaafaaafaaafaaabbaaaaaabbaaaaaabaaabaaabaaabaaaaaffff0000f0f0aaaafafaaaaafafaaaaaaaaaffaaffaaaaaaaaaaff00ff00aaaaaaaaaaa0aaa0aaaaaaaa000a000aaa8aaa8aaa8aaa8aaa8a0a0aaa8a0a0aaa88ffccaa88ffccaa88aaaaaa88aaaaaa11bb110f303f30aa00aa00f0f0f0f0aa00aa00af00af00aa00aa000a0a0a0aaa00aa000a000a00a4a4a4a4a4a4a4a4a2a2a2a2a2a2a2a2a0aaa0aaa0aaa0aa98989898989898988c8c8c8c8c8c8c8c8080808080808080707070707070707055ff55fff0f0f0f055ff000055ff000055aa55aa55aa55aa55555555ff00ff00555555555550555055550000ff55000055550000fafa0a0a55505550fff0fff05544ffcc5544ffcc55005500f500f50055005500aa00aa004c4c4c4c4c4c4c4c40404040404040403333333333303330333333333232323233113311333033303300330030003000330000003300000030003000300030002a2a2a2a2a2a2a2a2020202020202020111111113a3a3a3a11110000303000000ff0ff000ff0ff000ff00f000ff00f000f0f0f0f0f000f000f0f0f0f0a0a0a0a0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0aff0aff0a0a0a0a0aff0aff000000000aaa0aaa00aa00aa0a000a000a0a0a0a08080808080808080504554405045544050405040504050400ff00ffaaaaaaaa00ff00ff00fa00fa00fa00fafafafafa00fa00fa00fa00fa00fa00fa00f000f000f500f500f000f000cccccc00cccccc00aa00aaaa00aa000055005500fa00fa003300330030003000323232003232320032003200320032000a000a0a0a0a0a0000fff00000fff00000fff00000f0f00000f5f50000f0f0ffffffff0f000f00ffffffff00aa00aaffff0fccffff0fccffcececeffcececeffccccccffcccfccffccccccfdccccccffaaffaafa00fa00ffaaffaa55005500ffaaffaa00000000ff55ff55f050f050ff55ff550a000a00ff55ff00ff55ff00ff550000ff550000ff550000f5550000ff30ff30ff30ff30ff30ff00ff30ff00ff0afafaff0afafaff00ff00ffaaffaaff00aa00ff000f00ff000f00ff000f00ff000000f5000000feccfeccfeccfeccfccc0000fccc0000fafafafa00000000faeafaeafaeafaeaf4f4f4f4f4f4f4f4f3f03300f3f03300f0fff0fff0f0f0f0f0fcffccf0fcffccf0f000f0f0f000f0eeeeffffc0c0f0f0cfcccfcccfcccfcccf00cf00cf00cf00c4c4c4c4c0c0c0c0b0b0b0b0b0b0b0b0afaaafaa0f000f00aeaeaeaeaeaeaeaeaabbbbbb00303030aaaaaaaaf0f0f0f0aaa0aaa0aaa0aaa0aa888888aa888888aa00aa00aa0aaa0aaa00aa00a0a0a0a055555555aaaaaaaa3131313130303030111111113232323210101010101010100a0afafa0a0afafa05ff05ff000000000404040404040404020202020202020200ff00ffff00ff0000ccffcc00ccffcc00aaaaaa00aaaaaa00aa00aa0a0a0a0a0055005500f000f000222222002222220022002200220022000055550000f0f000000000fff0fff000000000ffaaffaa00000000fafafafaffffffff55005500fff00000fff00000ffccccccfcccccccff55ff55aa00aa00ff55ff5500000000ff0cff0cff0cff0cff00ff000a000a00fdccccccfdccccccfcccccccfcccccccf8f8f8f8f8f8f8f8f500f500f000f000f300f300f300f300f2f2f2f2f2f2f2f2f0f0f0f0fff0fff0f0f0f0f0fafafafaf000ff00f000ff00f000f000ff00ff00eeeeeeeececcceccececececececececdcdcdcdcdcdcdcdccccccccccfcccfcccccccccccecececeaa00ff00aa00ff00a0a0a0a0aaaaaaaaa000a000f0f0f0f0557700005577000055555555550055005555555550505050555500005555000055444444ffcccccc55444444f0c0c0c00f000f00000000000ccc0ccc0ccc0ccc0a0a0a0a00000000054405440544054405370000053700000055555500f0f0f0000000000f000f00ffeeeeeef0c0c0c0ffcf0000ffcf0000ffaaffaaf500f500ffaaffaaf000f000ffaaffaaaaaaaaaaff55ff55fff0fff0ff0aff0a0a0a0a0af5f5f5f500000000f544f544f544f544f5000000f5000000f0ff0000f0ff0000eaeaeaeaeaeaeaeacecccecccecccecccc00cc00cc00cc00aaa0aaa0a0a0a0a00a880a880a880a8800ff00fff0f0f0f00011111100303030ffaaaaaaff000000f000f0f0f000f0f0cfccffcccfccffcc66666666666666665a5a5a5a5a5a5a5a55555555aa00aa0055550000f0f000003c3c3c3c3c3c3c3c303000003030000011110000333300000f0a0a0a0f0a0a0a0033000000330000fffffffffafafafaffffffff0a000a00fffc0fccfffc0fccffaaffaaffaaffaaff0f0000ff0f0000ff00ff00f0f0f0f0fa88fa88fa88fa88eecceeccccccccccbabababababababaaf0faf0faa00aa00aaaaaaaa0a000a008a8a8a8a8a8a8a8a55005500fa00fa0054545454545454540e0e0e0e0e0e0e0e00ffffff00f0f0f000000000faf0faf0ffffffffff00ff00ffffffffaaaaaaaafff0fff0fff0fff0fff0f0f0fff0f0f0ff00ff00aa00aa00ff000000ff000f00faf0faf0f0f0f0f0f0f0f000f0f0f000cfcf0000cfcf0000ccccccccc0c0c0c032323232323232320f0f0f0f0000000000ff00ff00f000f000fc00cc00fc00cc00f000f0f0f0f0f00033333300303030ffccccccf0c0c0c0ff000000f0000000f0c00000f0c00000f0330000f0330000aaffaaff0000000055555555fafafafa55550000ffff000000fafafa00fafafafa00fa00f000f000f0000000f0000000aaaaaaaa0a0a0a0aaa00aa00ff00ff0055ff55ffaa00aa00330033003300330000300030003000300000f0f00000f0f0ffffffff0a0a0a0af5f5f5f5f0f0f0f0aa00aa00a000a0000fff00000fff00000000ffff0000f0f0aa880000aa880000aa00aa00aaaaaaaa0f0f00000f0f00000a000a000a000a00ffffccccffffccccffaaaaaaffaaaaaaff00ff00fa00fa00c8c8c8c8c8c8c8c8a8a8a8a8a8a8a8a84444444444444444fafaaaaafafaaaaae0e0e0e0e0e0e0e055005500f000f00050505050f0f0f0f000f0000000f000000030f0f00030f0f0fcfcfcfcfcfcfcfcfaf0faf0faf0faf000ff00ff00000000f5fff5fff0f0f0f0f0c0f0c0f0c0f0c055555555000000003333000033330000ffeeeeeeffcccccc0c0c0c0c0c0c0c0c00cc00cc00cc00cc0000ff000000ff00fff0fff0f0f0f0f0fac8fac8fac8fac8cecececececececeaa00aa00000000000f0cffcc0f0cffccff00ff0055005500fcfcccccfcfcccccfa00fa00fa00fa00eeeeeeeeeeeeeeeeaaaaaaaa00aa00aaaaaa0000aaaa00000f000f000f000f0000ff000000ff0000000000000a0a0a0aff00ff00f500f5000fcc0fcc0fcc0fccaaaaaaaaa0a0a0a0505050505050505000000000ff00ff00aa00aa000f000f0000000000aa00aa00ff55ff55faf0faf0fcccfcccfcccfcccaaaaaaaaaa00aa00222222222222222200f0f0f000f0f0f0554455445544554400aa00aa00aa00aa550055005500550030303030303030300aaa0aaa0aaa0aaa888888888888888800f000f000f000f0fff0ff00fff0ff00faaafaaafaaafaaa1111111130303030c0c0c0c0c0c0c0c00f00ff000f00ff0055ff55ff50f050f0ff00ff0000000000f500f500f500f500a0a0a0a0a0a0a0a0ffaaffaaff00ff0000aa00aa0aaa0aaaffcc0000ffcc000055ff55ff0000000000000000aaaaaaaafafafafaf0f0f0f0ffffffffaa00aa0000aa00aaaaaaaaaa3333333330303030aa88aa88aa88aa880a0a0a0a0a0a0a0aff00ff00f000f00000000000f0f0f0f055005500ff00ff00fafafafafafafafaffccccccffcccccc55555555f0f0f0f0eeeeeeeeccccccccf000f000f000f000ff000000ff000000f0f00000f0f00000ffccffccffccffccaa00aa00aa00aa00aaaaaaaa00000000fffffffff0f0f0f0ffffffff00000000f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaaffff0000ffff0000ff00ff00ff00ff00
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
def s0_d_1 := dS 10 [0x45d4221ad2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s0_P 0 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := by decide +kernel
def s0_d_2 := dS 21 [0x3a2432c94320d24328b43]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (dH s0_P 0 2 [0xdd]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := by decide +kernel
def s0_d_3 := dS 4 [0x2343]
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
def s1_d_1 := dS 10 [0xc88a21a792]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s1_P 0 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := by decide +kernel
def s1_d_2 := dS 20 [0xc8233792338a2431a243]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (dH s1_P 0 4 [0x10dd]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := by decide +kernel
def s1_d_3 := dS 4 [0x2343]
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
def s2_d_1 := dS 10 [0x27d42300d2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s2_P 0 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := by decide +kernel
def s2_d_2 := dS 20 [0xfa343793438a34338b43]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (dH s2_P 0 2 [0xdd]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := by decide +kernel
def s2_d_3 := dS 4 [0x2343]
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
def s3_d_2 := dS 4 [0x2343]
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
def s4_d_1 := dS 9 [0xeb42397d2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s4_P 0 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := by decide +kernel
def s4_d_2 := dS 20 [0xc8343348838a34338b43]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (dH s4_P 0 2 [0xdd]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := by decide +kernel
def s4_d_3 := dS 4 [0x2343]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (dH s4_P 0 4 [0xdddd]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 7523377975159973992
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,5,6],[0,1,2,4,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,32,64]
def s5_QM : List Nat := [1,2,4,16,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3,5,24,16,25,32,49,4,6,22,23,27,45],[15,20,41,52,53,8,29,30,35,37,46,60,72,74,85,86],[7,9,12,13,14,18,21,26,31,33,34,40,42,47,48,50],[51,61,10,11,17,19,28,36,39,43,44,54,55,56,57,63],[64,65,66,67,73,75,76,77,78,89,90,91,92]]
def s5_d_1 := dS 54 [0x64d43d262d94d2efd32221e2bfd4233da4d230dc927940d21a00d2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s5_P 0 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 9 = s5_d_1.length := by decide +kernel
def s5_d_2 := dS 420 [0x3c30d333a30d4364d2bc364d2c9343dc9bc330dc9230dc9bc330d2c9364d24330dc94364d23330dc9332c9bc3c8f9d333c2eb3fa40d43c8240d379345d362d798837940d27940d8837940d3394d388394d79337940d4394d34379240d394d2332c937d379388320d27d4329d7933fa3aad38a93d4319d2c933a297d32300d362d24343d34333d23320d300d38a200d31a45d431a79c931a37d4359d1a4333d1a8b31a00d21a00d431a00d8b3a4d8b43a4d1a431a300d3a4d3431a200d3a4d243240d432c9c7d330d343793c7d31a8b432343]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 9) (nx := s5_x_1) (dH s5_P 0 38 [0x22bad221a40e16b1d210a11ad0a42d2e01200d30d12ddd]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 62 = s5_d_2.length := by decide +kernel
def s5_d_3 := dS 656 [0x63d2344293d3443c3a2443c3a234234bc42c9344dfd23442f9d3443a24bc43c23bc443d34343d34bc443d234430d34330d34bc430d23442c9bc32c94bc42c93bc43a23443a2c9343c23443c2c9444ed23442345d44afd23442327d44c83c234c82c934c8fa344c8fa234234884231e34423eb4479234462d24362d2488462d2344240d43240d4884240d344fa34884c8238843c79234792c93479388379348847923884fa2344fa79234ced23442337d44c82344c87934420dfa34420d7934421ad34429d2344234aad4bed23448a3a2448a2c9448a20d3448a20d24423b1e4419d234423497d43ed2344238b441a234459d234433d23333d234433d238b4234d2e42300d32300d442300d8b420d38b448a28b443a1a2441a2c944fa1a3441a793441a8b431a38b441a28b448fd23446dd2344234c7d49fd234420d234420d1a2448a23448a1a344]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 62) (nx := s5_x_2) (dH s5_P 0 177 [0x5ccaa6c93a392a4c1b097c0904fe31b7c03fe9a5cdd02fe3a01feddd4addddddd90d07400febc3aebd3c2a4adc0c5482ad8fc40b5a2cfaea5a50b8a1cd08d08dabbdfb7ddaddddddddd807d3acd0dca3adad43adddb54aba1ad35d2a711676ad2addcb7aab7b6b9bd7acb8bd01d016bbd0a46dd23ddddddddddddddd10dd]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 95 = s5_d_3.length := by decide +kernel
def s5_d_4 := dS 73 [0x3a23443c2344234bc42c9344fa2344c8234423488479234420d23448a2344238b441a2344]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 95) (nx := s5_x_3) (dH s5_P 0 186 [0x12fe11fe5b3b0cab0ffe3b10fe5bd5d4add4b2b09fe6cd4bd2bdfad1a4b0afe5b0bfedd0efe0dfe0cfedddca7addd3b2bddddddd08fe5cfb9beadd0a07fe06feaa5a1c8b1b5ad5dea05feaadddd9a8ad9adcad1ad8a9a2cdddfa7adddaa0bdd94c3cdd5a8adddec9cddd4ad0adddd8eb62dddd72db6dddd6a0ddddd6ad0dddddddd6a163dd8c7bbadddd20ddddddddddd]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
theorem s5_n_4 : 12 = s5_d_4.length := by decide +kernel
def s5_d_5 := dS 4 [0x2343]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 12) (nx := s5_x_4) (dH s5_P 0 12 [0xdddddddddddd]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 7668058320836127338
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,32,64]
def s6_QM : List Nat := [1,4,16,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_1 := dS 4 [0x2c92]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s6_P 0 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := by decide +kernel
def s6_d_2 := dS 24 [0x3a2433c2332c922c9432c933]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (dH s6_P 0 2 [0xd]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 5 = s6_d_2.length := by decide +kernel
def s6_d_3 := dS 4 [0x2343]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 5) (nx := s6_x_2) (dH s6_P 0 5 [0xddddd]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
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
def s7_d_2 := dS 4 [0x2343]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s7_P 0 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 772379121664133816
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s8_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(12297829382473034410,4,[1,2,3],false),(71777214294589695,3,[0,2,1],false)]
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
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(1,0,2)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,4,5,7,9,11],[0,1,2,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,16,32,128,512,2048]
def s8_QM : List Nat := [1,2,4,64,256,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[1,0,2,3,5]]
def s8_d_3 := dS 14 [0xa24184d840184]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s8_P 4 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 2 = s8_d_3.length := by decide +kernel
def s8_d_4 := dS 21 [0xa234052340e2d5240184]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (dH s8_P 4 9 [0x411d23d32]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 3 = s8_d_4.length := by decide +kernel
def s8_d_5 := dS 5 [0x23404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 3) (nx := s8_x_4) (dH s8_P 4 11 [0x2dd20e1d3e19e0]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 862452488622050296
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s9_B s3_B s3_L (by decide +kernel)
def s9_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false),(12297829382473034410,4,[1,2,3],false),(1085102592571150095,3,[0,3,1],false),(14757395258967641292,3,[0,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_3
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(3,0,1)]),(1,[(2,0,1)]),(0,[(0,1,2)]),(1,[(2,0,2)]),(1,[(2,0,1),(1,2,3)]),(0,[(3,0,1),(2,2,3)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,4,5,6,7,8,9,11],[0,1,2,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,16,32,64,128,256,512,2048]
def s9_QM : List Nat := [1,2,4,1024,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 10 10 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,2,3,1,4,5,8,9,6,7]]
def s9_d_2 := dS 15 [0x1a4a7d320d408d3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s9_P 10 2 [0x76]) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 2 = s9_d_2.length := by decide +kernel
def s9_d_3 := dS 30 [0x3c24a7d43c2408d4234a7d423408d4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 2) (nx := s9_x_2) (dH s9_P 10 4 [0x76dd]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 4 = s9_d_3.length := by decide +kernel
def s9_d_4 := dS 49 [0x5b234052340e2d52c23405225d34053c24043c2340524bc04]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 4) (nx := s9_x_3) (dH s9_P 10 23 [0x9811dd2254254dd30212211]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 7 = s9_d_4.length := by decide +kernel
def s9_d_5 := dS 5 [0x23404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 7) (nx := s9_x_4) (dH s9_P 10 19 [0xd1d12d2d1ddd213e02e33e]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 1079191527864536826
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s10_B s2_B s2_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,32,64,128,512,1024,2048]
def s10_QM : List Nat := [1,4,256,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 := dS 5 [0x23404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s10_P 1 1 [0x6e]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 3080509149960743616
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,4,[3,1,2],false) := mkSlice (w := 1) s11_B s6_B s6_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,4,[3,1,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [64,128,512,2048,8192]
def s11_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 := dS 5 [0x23404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s11_P 1 1 [0x5e]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 3224626537093409984
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,6,[1,2,3],false) := mkSlice (w := 1) s12_B s5_B s5_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,6,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[6,7,10,11,13],[0,1,2,3,4,5,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [64,128,1024,2048,8192]
def s12_QM : List Nat := [1,2,4,8,16,32,256,512,4096,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_6 := dS 5 [0x23404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s12_P 1 1 [0xeee]) s12_cfg (LevelN_nil true s12_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 3233633873789201632
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s13_B s3_B s3_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[2,1,3],false),(18374966859414961920,4,[0,1,2],false),(17361641481138401520,3,[0,1,3],false)]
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
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,0,1)]),(1,[(0,1,2)]),(0,[(0,0,2)]),(0,[(0,0,1),(0,0,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [32,64,128,1024,2048,8192]
def s13_QM : List Nat := [1,2,4,8,16,256,512,4096,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 8 8 1023 6 10 1024 1127000493261825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[2,1,0,5,6,3,4,7,8,10]]
def s13_d_3 := dS 23 [0x3a225d44233ad442c925d44]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s13_P 8 3 [0x373]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 3 = s13_d_3.length := by decide +kernel
def s13_d_4 := dS 21 [0x225d3443a234052c93405]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 3) (nx := s13_x_3) (dH s13_P 8 21 [0x980030e433443dd012d621]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 3 = s13_d_4.length := by decide +kernel
def s13_d_5 := dS 5 [0x23404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 3) (nx := s13_x_4) (dH s13_P 8 14 [0x5e0d0d55d2e14e21e1]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 4379817468328688840
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,6,[1,2,3],false) := mkSlice (w := 0) s14_B s5_B s5_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,6,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,6,7,10,11,12,13],[0,1,2,4,5,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,64,128,1024,2048,4096,8192]
def s14_QM : List Nat := [1,2,4,16,32,256,512,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_6 := dS 5 [0x23404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s14_P 1 1 [0xeee]) s14_cfg (LevelN_nil true s14_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 7 := lowSearch s14_B s14_l_6 (by decide +kernel)

def s15_T : Nat := 4534631067787607790
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s15_B s6_B s6_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,4096,8192]
def s15_QM : List Nat := [1,16,256,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 := dS 5 [0x23404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s15_P 1 1 [0x5e]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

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
def s16_d_3 := dS 5 [0x23404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s16_P 0 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 12304021926451391168
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s17_B s7_B s7_L (by decide +kernel)
def s17_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [64,128,512,2048,8192,32768]
def s17_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_3 := dS 5 [0x23404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s17_P 1 1 [0x0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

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
def s18_d_3 := dS 5 [0x23404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s18_P 0 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 16918593107414149834
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def s19_QM : List Nat := [1,4,16,32,256,1024,4096]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 := dS 5 [0x23404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s19_P 0 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 17213583384201326306
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (71777214294589695,3,[2,0,1],false) := mkSlice (w := 0) s20_B s7_B s7_L (by decide +kernel)
def s20_Z : List SliceD := [(71777214294589695,3,[2,0,1],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768]
def s20_QM : List Nat := [1,4,8,16,256,4096]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_3 := dS 5 [0x23404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s20_P 1 1 [0x0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 67254789824507872
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s21_B s8_B s8_L (by decide +kernel)
def s21_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[5,6,7,8,9,10,11,13,14,15,17,18,19,21,22,23],[0,1,2,3,4,12,16,20,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [32,64,128,256,512,1024,2048,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608]
def s21_QM : List Nat := [1,2,4,8,16,4096,65536,1048576,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_6 := dS 6 [0x234015]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s21_P 1 1 [0x1fee]) s21_cfg (LevelN_nil true s21_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T : Nat := 67553582109425568
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,20,22),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s22_B s9_B s9_L (by decide +kernel)
def s22_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[5,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23],[0,1,2,3,4,6,20,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [32,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,2097152,4194304,8388608]
def s22_QM : List Nat := [1,2,4,8,16,64,1048576,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_6 := dS 6 [0x234015]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s22_P 1 1 [0x26ee]) s22_cfg (LevelN_nil true s22_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_l_6 (by decide +kernel)

def s23_T : Nat := 772631219064598528
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,8,12),(3,4,12),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (12297829382473034410,7,[1,4,2,3],false) := mkSlice (w := 1) s23_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s23_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (2459565876494606882,6,[2,3,4],false) := mkSlice (w := 1) s23_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (71777214294589695,4,[4,0,2,1],false) := mkSlice (w := 0) s23_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_7 : SliceProp true s23_R s23_T (5787213827046133840,4,[3,1,4],false) := mkSlice (w := 4) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_8 : SliceProp true s23_R s23_T (9838263505978427528,4,[4,2,3],false) := mkSlice (w := 3) s23_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_9 : SliceProp true s23_R s23_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_10 : SliceProp true s23_R s23_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_11 : SliceProp true s23_R s23_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_12 : SliceProp true s23_R s23_T (71776119077928960,3,[0,2,1],false) := mkSlice (w := 16) s23_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_13 : SliceProp true s23_R s23_T (3689348814741910323,7,[0,2,3,4],false) := mkSlice (w := 0) s23_B s12_B s12_L (by decide +kernel)
def s23_Z : List SliceD := [(12297829382473034410,7,[1,4,2,3],false),(18446462603027742720,6,[0,1,2,3],false),(2459565876494606882,6,[2,3,4],false),(71777214294589695,4,[4,0,2,1],false),(1229782938247303441,4,[2,3,4],false),(3674993371882992384,4,[0,2,4],false),(3689292520605548544,4,[0,2,3],false),(5787213827046133840,4,[3,1,4],false),(9838263505978427528,4,[4,2,3],false),(12297641735351828480,4,[1,2,3],false),(13889313184910721216,4,[0,3,4],false),(14699973487531969536,4,[0,2,4],false),(71776119077928960,3,[0,2,1],false),(3689348814741910323,7,[0,2,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_13
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(1,[(1,1,3)]),(0,[(0,2,3)]),(13,[(0,1,2)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(1,[(2,2,3)]),(0,[(3,2,3)]),(13,[(3,1,2)]),(13,[(0,1,3)]),(13,[(3,1,3)]),(0,[(0,1,3)]),(13,[(0,2,3)]),(0,[(2,1,3)]),(7,[(1,0,1)]),(5,[(0,0,2)]),(9,[(1,0,2)]),(10,[(0,0,2)]),(13,[(0,0,3),(0,1,2)]),(13,[(0,0,3),(0,1,3)]),(0,[(1,0,3),(0,2,3)]),(0,[(2,2,3),(1,0,3)]),(0,[(1,0,3),(0,1,4)]),(2,[(1,1,2)]),(13,[(0,1,2),(2,0,4)]),(1,[(1,2,3)]),(0,[(0,1,3),(1,0,4)]),(13,[(0,2,3),(1,1,4)]),(13,[(0,2,3),(2,1,4)]),(1,[(2,2,3),(1,1,3)]),(10,[(2,0,1)]),(7,[(3,0,1)]),(2,[(0,0,1),(3,0,1)]),(2,[(0,0,1),(0,1,2)]),(2,[(2,0,1),(0,1,2)]),(2,[(0,0,2),(0,1,2)]),(1,[(1,1,3),(0,0,4)]),(7,[(0,1,2)]),(2,[(0,0,1),(0,0,2),(0,1,2)]),(8,[(0,1,2)]),(5,[(3,0,2)]),(10,[(3,0,2)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[12,13,14,15,19,20,21,23,25,27],[0,1,2,3,4,5,6,7,8,9,10,11,16,17,18,22,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4096,8192,16384,32768,524288,1048576,2097152,8388608,33554432,134217728]
def s23_QM : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,2048,65536,131072,262144,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 54 54 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[12,5,7,10,8,1,2,11,13,6,29,4,18,14,15,27],[34,32,9,23,24,26,0,35,20,25,37,36,54,21,22,28],[56,33,40,55,57,17,41,44,60,66,42,58,59,61,62,63],[73,82,3,30,31,38,48,53,64,69,78,79,83,84,16,19],[39,43,45,46,47,49,50,51,52,65,67,68,70,71,72,75],[76,77,85,86,87,88,89]]
def s23_d_3 := dS 28 [0xccb0d2804ccb0d4814b0d4828494]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s23_P 54 1 [0xdc]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 3 = s23_d_3.length := by decide +kernel
def s23_d_4 := dS 120 [0xed2341560e404915ccb0d4015b0de1d4015cc2280495b0d28404950ab0d44915cc2484915b0d484491524828494dcb96b3456b34828f956b4828184]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 3) (nx := s23_x_3) (dH s23_P 54 27 [0x46b9bdc6bd2b0efe9b12bd0dfe111e00cfed000a00a0a00]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 13 = s23_d_4.length := by decide +kernel
def s23_d_5 := dS 342 [0x7ac8230167a79230167a2407816dcb9234162371d4f9162a1e40150ab923416232840d3d6234828f916d0d232840624dad0153452e0152a4aa0152a5c4015cc24049162e1d404916b0d404915b0d404918167a2401816228404950a244915248449152482818151b2484152a48418152a401815d8404915b96b328406dc6b3284066b32840f966b371d284066b34828056b4aa0156b28401850a6b418156b4841815fed401815b0d401815]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 13) (nx := s23_x_4) (dH s23_P 54 244 [0x16bfbd3e31e040bfe309b022331e0227e01a1a1e04c2cec33d435c2e5acccc3cddeb1c4e45b5b01d0e3ab031e1000afed1e3cbcb09fed11001e3ab03d31e010e008fed1e0d02e30032e02b0ba331e014e0db10edb07fe1e00c0c000c0ba0e07aba7a7a1e01a1aba0e07a0e1a3e13e31e42e6a06b0990ad0059b2a90a28a0d0055002b00a001e28a020e00e0a44991e0a2b00a000a2ebacbcb1e0a7b7b1e0a3e0d01e0a05a5a7a7a0a0a005b5b1a1a3e0a441a1a46a1a1a3e0a445b5b]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 38 = s23_d_5.length := by decide +kernel
def s23_d_6 := dS 398 [0x23c4d40167a2340167a23438017234380d2d1724078152438078162367d4016b9234016b923284017dc23284017232840f9172371d2840175b232801623455d01624ad40150a23438160a232840172340d3d16234048d164b234841623484381690d23480162348280162348284017d0d2340162371d401624aa0152484aa0162a340152a34840165c248401624083e1524d2401524049152404918162438018162284018160a24181524841815248401816d84018156b3284050a6b340166b34840166b401815]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 38) (nx := s23_x_5) (dH s23_P 54 808 [0x240220018feae05110e900e301a1a44201bfe0ec20b0b93d15c03fe002502fe011afe4c0d7c2a2a933c28a222e00e301e21e00b0e25e05e20e03e310105e21e0be3d0e76e41e2ce4112270e10e72a2a220e0b100d13203fe5000e2a2e11e2ad2a2a000e74e12a2a62625e13e20e1337e10b5e21e00e70e14e0112e031e1224e022e0550012e0300e71e02ae00e30e0221e00e20e00e300220e0d4e00e52e0fc00e31e0eb0220e00e2017c1e2a0393228a0e0dae02211330011006600222e02a3e01013031e020260625e7d0e79e35e42cae42e01e4a0e02e73e01e10e070001fe0ba4042e05e200fe5e1afb3e1ad00ee23e0221e00e22e010fe04e1bd01b000e20e3a2e00e71e00e30e0700d01a60600337e790338e90e12e97e12e9aeda1e17e32e86e4802ee11e80eaa5e814fe83d3d313fe1112fe02e82e6ad6e6a0e101e1005e19e3886a1e40ffe4e42bd41e03e12e9100d30e01161a6033d8399303e3fc04e301101e81c8ba3361a61a1e1d8e31e7babba7e31e14e33e11e3d2e3d4e31e03d30e11e7a6b7a2e33e7ad0e7a4e010e00e33e11e0eaea00e30e01101100d01a60601e1d4e100ee31e42b9e41e2eb2dddd0e5acac91c0a92e0a90a903ee22a2a1e25a5a2a0e5aab5a5a2a0e21e2a0e22e5a1e21e0d0200221e00e22e06b09c9c20606d04004e28a0227e80e61e8d81e0a0d5a5ad00e6d5b44d1a05a5a1eba1a,0x5e04e75e11e71e020240402a2a002a8b8b6c2a2add2e2a110e00e8b1a1a4420e08b1cfe10b0b0e2a0e006fe32e83e702ee32e8ce47e02e9700d30e077bcbc40e0221e02e22e01e3101e3004e]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
theorem s23_n_6 : 45 = s23_d_6.length := by decide +kernel
def s23_d_7 := dS 87 [0x4b2340162343801690d234016232840165b2340160a2340162340e2d16234840165c2401524018156b34015]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 45) (nx := s23_x_6) (dH s23_P 54 393 [0x52e12e51e101fe77ce12e56efa1e152e1d0e122e1fb2e160e1210e8a1e11e51e15e5002fe1100fe020dd2d6c055eaa5c3eaa11dd771171712e500ee9a17712e57e217fe334e4b5e3500ee2522d0e218e38e21e523e519fe27c216fe15fe0e2dd1d1d6cd1e54e3b94c393e39933992e5ab528a8a28a2e28a8a228a8a2293321e01e2d214e34eea7e305fe00ee2d0e250e23a2e262e3d39e21e1d122a2d123e76e13c5e11ebb6b21e13e21e1d0e153e13a7e120e162e150e1d4e14e23e10e306ee104fe08ee2d0e0d0d300dd330e133d058c50d8c0e30e111fe6e4aeb2cae4a11dd33111e3a9bae3add3e3a2213325e5377d2e58e699fb3d91e32e4d388dd188d0e6383d2e3d11dd1e62b2e6d6e65e5d52d2d55e6d5e68a8a1a8a1e22e1a]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_x_7 := toC16 s23_d_7
theorem s23_n_7 : 11 = s23_d_7.length := by decide +kernel
def s23_d_8 := dS 6 [0x234015]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_8 : LevelN true s23_T 8 s23_d_8 := levelStep_fast (nl := 11) (nx := s23_x_7) (dH s23_P 54 20 [0xd55dd55dddddd5e6d7e6dbe]) s23_cfg s23_l_7 s23_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 9 := lowSearch s23_B s23_l_8 (by decide +kernel)

def s24_T : Nat := 772642798296431240
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s24_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s24_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s24_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (281470681808895,4,[3,0,1,2],false) := mkSlice (w := 0) s24_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (2459565876494606882,4,[3,2,4],false) := mkSlice (w := 1) s24_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6 : SliceProp true s24_R s24_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_7 : SliceProp true s24_R s24_T (5787213827046133840,4,[3,1,4],false) := mkSlice (w := 4) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_8 : SliceProp true s24_R s24_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_9 : SliceProp true s24_R s24_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_10 : SliceProp true s24_R s24_T (67555025218437360,3,[0,4,1],false) := mkSlice (w := 4) s24_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_11 : SliceProp true s24_R s24_T (71776119077928960,3,[0,2,1],false) := mkSlice (w := 16) s24_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_12 : SliceProp true s24_R s24_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_13 : SliceProp true s24_R s24_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_14 : SliceProp true s24_R s24_T (14699973487531969536,3,[0,2,4],false) := mkSlice (w := 10) s24_B s3_B s3_L (by decide +kernel)
def s24_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false),(17361641481138401520,6,[0,1,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(281470681808895,4,[3,0,1,2],false),(1229782938247303441,4,[2,3,4],false),(2459565876494606882,4,[3,2,4],false),(3689292520605548544,4,[0,2,3],false),(5787213827046133840,4,[3,1,4],false),(11574427654092267680,4,[1,3,4],false),(12297641735351828480,4,[1,2,3],false),(67555025218437360,3,[0,4,1],false),(71776119077928960,3,[0,2,1],false),(3674993371882992384,3,[0,2,4],false),(13889313184910721216,3,[0,3,4],false),(14699973487531969536,3,[0,2,4],false)]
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
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(1,[(1,1,2)]),(2,[(1,1,3)]),(1,[(2,1,2)]),(0,[(0,1,2)]),(0,[(0,1,3)]),(1,[(3,2,3)]),(8,[(1,0,1)]),(7,[(1,0,1)]),(9,[(1,0,2)]),(0,[(3,0,1),(0,1,3)]),(5,[(0,1,2)]),(2,[(3,1,2),(2,0,4)]),(7,[(0,1,2)]),(1,[(0,1,3)]),(2,[(1,1,3),(0,0,4)]),(2,[(2,2,3),(1,1,3)]),(4,[(0,0,1)]),(4,[(0,0,2)]),(5,[(2,1,2)]),(4,[(2,0,2)]),(0,[(0,1,2),(0,1,3)]),(2,[(1,2,3)]),(1,[(1,2,3)]),(2,[(2,2,3)]),(7,[(3,0,1)]),(6,[(0,0,2)]),(8,[(2,0,1)]),(6,[(3,0,2)]),(0,[(3,1,2)]),(0,[(3,1,2),(0,1,3)]),(0,[(3,1,2),(2,3,4)]),(0,[(0,0,2),(0,1,2),(0,1,3)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[3,7,9,11,12,13,14,15,19,20,21,23,25,27],[0,1,2,4,5,6,8,10,16,17,18,22,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [8,128,512,2048,4096,8192,16384,32768,524288,1048576,2097152,8388608,33554432,134217728]
def s24_QM : List Nat := [1,2,4,16,32,64,256,1024,65536,131072,262144,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 47 47 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[14,13,10,4,5,6,11,8,7,9,21,15,22,1,3,0],[23,2,16,25,12,18,19,17,20,37,29,35,39,41,36,32],[31,47,50,51,54,48,49,52,53,66,124,55,56,57,58,60],[61,62,67,77,82,83,84,89,101,26,27,59,63,64,65,68],[75,78,79,87,95,108,110,122,125,178,28,33,34,43,44,69],[70,73,74,80,86,90,94,107,109,111,112,114,115,116,117,118],[120,121,130,132,136,149,152,153,155,71,72,76,85,88,92,93],[96,97,98,99,100,102,103,104,105,106,113,119,126,127,131,133],[134,135,137,138,143,150,156,158,163,164,177,184,185,24,30,38],[40,42,45,46,81,91,123,128,139,144,145,146,154,159,160,161],[162,165,166,167,168,169,171,173,174,175,179,180,183,186,187,190],[194]]
def s24_d_1 := dS 7 [0x75df3d2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_1 : LevelN true s24_T 1 s24_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s24_P 47 0 []) s24_cfg (LevelN_nil true s24_T 0) rfl rfl (by decide +kernel)
def s24_x_1 := toC16 s24_d_1
theorem s24_n_1 : 1 = s24_d_1.length := by decide +kernel
def s24_d_2 := dS 40 [0x5d18f3d3462e1836a48f3d32a18f3d3d1d4b3d3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_2 : LevelN true s24_T 2 s24_d_2 := levelStep_fast (nl := 1) (nx := s24_x_1) (dH s24_P 47 4 [0x9a0ed9a]) s24_cfg s24_l_1 s24_n_1 rfl (by decide +kernel)
def s24_x_2 := toC16 s24_d_2
theorem s24_n_2 : 5 = s24_d_2.length := by decide +kernel
def s24_d_3 := dS 213 [0x1b218f3d436d1b2818436dd1d418405d1b2818405d4181cd424818f3d4d848d1d442a2892d1842a1b281841b28e9184d1d4e9184d8d1d404dc28e9184cb6a48284482875d184ccd82804ccd84814d848e1d284d84828494d848e5d144828b3d18421d48b3d1428b3d0184]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 5) (nx := s24_x_2) (dH s24_P 47 23 [0x9b9a2b9a7b8bd3bddbb59fe7bd3b2b9ad9a3b2b49a]) s24_cfg s24_l_2 s24_n_2 rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 23 = s24_d_3.length := by decide +kernel
def s24_d_4 := dS 752 [0x32db923452b4d48284fdd2328f95b954d234852348284bd5b92348ab556d24828f9524828aaf9522892daa052a34828f952a32892d05328e90f9534828e9f95dc328e90528e9aa04328e9aa052348289ad52c24828f95cc2280185cb27c2805cc2481815cb24828185248e1d281852482892d185248284918524818e5d151b2281841b22818151b2d1d41851b24181cd536d1b4181505d1b418151b2482818521d1b24815248d1d41852a482818421d2a4818152a1b418154828e918421d48e918151b4e91815dc248281852482818f951b22801852d1d4018528e90184cb6a28405cb6a40156a48281846a4828181548475d18156a48280185475d01815ccd84015d8e1d28405d82840495d840e5d15d87c2804d87c28015d8e1d40150ad8449150ad87c14d84844915d84828184d84828181521dd84814484b3d1815d8482801854b3d01815c6dd840495cb23482852a3482818534828e91852a3a4818153a48e91815282d481815f6dd841815fa2b4d2805fa228d7d05]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 23) (nx := s24_x_3) (dH s24_P 47 154 [0x1e2117c3c20e0aabeb2cdb7c09b8b112214fed05fefb14fe58fe8c14fe504fedd42bdd33b3b2b6c5c1bd0a2a2a1bd01fe6c22d1c2a0a0a2a3d633b0acb5c22a2a3c2bb42bdd43c3b2b0a0ad0e9a7b0a0ad22cd113b10a0a1c0d3b3b0aabebdbabd9b8b10e2a9bd1d12b12a2acb1d02abbd06b00a0add0e2b7b4d01889a6b6b8400fe]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 79 = s24_d_4.length := by decide +kernel
def s24_d_5 := dS 1398 [0x52cdc2284062c22840f962c4b2284062c248280540e401815f0e401815cc2401816cb228401862e1d2840186dc228401862284018f9622840491864b22840186cb240181624018e5d1670e401815e0e40181527c28018527c28018162e1d4018160a244918160a27c181524844918162482818424828181521d24818151b2418151b248418162a4841815484e918152482801850a24818151b24018162a4018154e9018156a404918166a4380181611d6a401856a28401856a284018160a6a418156a48418156a48401816a8d240491624018d3e1624dd84015d8404915d840491816d84380181611dd840185d82840185d82840181621dd84015d87c40150ad841815d84841815d848401816c6dd840181624dd824016d824049166ad840156ad8401816c6d2401816cc234016cb2328406cb234016237c2805237c2801623482818523482818162a348418163484e9181623482801866a4018156a3404916d834380165cd84015d8401815d83404916234073e162a3a3480163a348e90163a24818152382d48016282d401816234063e5245bd181563d343801663d40181563d382d401693d40181593d382d401696dd840181650e2401816f6d2418152f1e4015248bd18154ad84018162407bd18166a084018165fd34015b9fa232806dcfa232806fa23280f96fa2371d2806fa22801857a79230167924078168a2404916,0xb9d2407816e8d24078162b4d28405232892d0f962284d7d05b954d234062328404bd632d2328406b9234ab062371d4ab0623c4d28057a232805228407852b4d40152b4d284016b92348285234828f952348280f96dc2348280623482892d0654d23482806234828ab06234828f91624d7d01556d248280524dadaa01624828aa05234828aa062a34828052a4aa0152a34aa016328e90434828e9054e9aa01534e9aa0167a5c23406b95c234065c23482806232849ad0631d234828]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 79) (nx := s24_x_4) (dH s24_P 47 924 [0xe3dfe08fe153cfe1dfe2ffecc618abcdec016fe1e607fe13afe15fe003e1003e12a2a1b1bd2e10e1a50e105fe12a0a0a0e68cfb04fe1e103fe02a1e0ecd102fed11d39feda35fecc2d29c0a117c2a0a2a0a2a21bfe2a09fe0a2166d1e11e638fe0e60a662a31fe6c66034fe005c02adc1afed0e0baba0e011dd4e1dd220e13fe00dddd203b2b33fe32fed6ba0a0a2a22d62d266d0e206fe2a0e0a01fe22d62d266d22a0e21b22dd2daac0e28a8a18fe4c22a0a0e219fe20a02001e61e1d1e03b2bd660e436632e217fe0e3660e43c1e0ad60e20b57fe11fe11fe0e11e0a6a9a9a1e19c18fe1d16a6a10e0a6a31fed01e12a2a0e1011dd1e13b0011e0add003b4d0b001e10b000e16a6a2e00b0b16fedfb04fe02fe2c0b40b0056fe12fe12fe1e10a0a0b110b5b5b1105fe1e17c4c11d0b0b10e2a1d0b8c6c0fb1e15c01d000e10a0a11dd103fe01e1d02e11e2a0d1e1d110a0a1e0101d11dd1d2e12b0011e2ad6bd0e02b3dd04cb00e42e2a1e6a0e2a0032004a21c252e2551b11b0e1772a2a55d11da0e11b11b21b1218818abeb0a112a1661b008ddb26b6b8d9b24da21b1b789a001e1330030e01e11eaa11330b0b003e14400b0b4a4adb39b40da08808dd8b4e0baba0e08bd00fe550eaa1e0aa004e13300e130e03e1004e144cb00e400e0ad44e22e02e0a003300441e29ad228778879ad87780e9a2a2a0a2a0a0e60e2a2,0x110c226620e1bb0e1fafa0e21e67b10dfe51527fe4a4a210efe160e5d26fe554a4a1e766774a4a223e91e21e6a1e11e066220dfe26fe1e2fa2e2d128822dea1141fe25fe8823fe40fe2ea0bfebc21fe2cc20fe1efa0e23bfe524fe22fe9d19a2d558711d19a2e2d22552b0e29a29a221a1a0e1b21b220e1a2d111b22d2a0e21ffe20a1e11b0cfe2d0e2d221bfe2ab2281e71e22e72220fed24e9a19fe7e9a722d1e8d990e209fe2eb29a29a1ffe20cfe222e0ad62d531921efe2e2d0e1a118826250bfe21e62d22552b0e29a29a1a1a0e1b1a1a1b003e1004e141dfe3efe30fe13ff]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 149 = s24_d_5.length := by decide +kernel
def s24_d_6 := dS 1212 [0x16232840f917234ab01623284ab0172340d3d16dc2340162361e401623482805234828016d0d2340162371d40160a234801656d248401624aa0152484aa016234aa01623484aa0172a340152a348401634e90153484e90165c23438065c23284065c2348401711d31d2340631d232840631d232840170a31d2341631d23484162371e40166ed234016211e340162c4b240162c243801611d2c24052c2284052c22840162c0a240162c2484016240181524d24018162404918164b240181624380181611d2401852284018522840181621d240181627c4018160a2418150a2401816248418152484018166a4018156a2401816a8d240181624018e3e16d8401815d8240181624d234016234049162340491817234380181711d23401862328401862328401817237c40160a234181623484181623484018175c240181631d24018166a340156a3401816d834015d834018163a234380173a23480163a24018162382d40163a2382d401754d234016233ad401621d23401623405bd165ed23401663d340153a63d3401693d340153a93d3401696d2401816f6d23401623408bd166b24018164a24018162c1e40155a234380175a24018165a4a3401623407bd16240e3d181608240181608340e3d166fd2340162e1e4015fa232805fa24018164b7923401779234380177924018168a234380178a5c240168a240181628b401816,0x23c4d40162381e40164b23438067a234016dcd24380162407815243807816234078162343807817e8d23438017b92328406dc2328406232840f962371d2840654d232840623284ab064b2328406232843806b9234016b9232840172340f9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 149) (nx := s24_x_5) (dH s24_P 47 2671 [0xdd3e1da00166ba1117fe111a1a1e1baba116118818dd0a112ad1e0da1baba0e0303783494e03e108fe030e56e0553e13440e33e11e6334e234431e97e74e4d07ee4099d336e16a6a1eaa1e42e1332e400b0bd9e8d5e3d3307ee800b0d336e1301eaa1e32e1443e3004a4a0d005fe9770017fe0baba0e088dd8830fe4e0baba2e0335e1d01188032ffe55076e015fe01e18c30004fe4000e10fed0060064e5d0e5443400fe00fe5009fb03fe00114e0551e02e13300e4000e21e64e21e0dada0dada0044003111e01e2a4a99002e13300e40e09900d4a0e03eda3030e00eda4e0d002240030aa222e62e21a003300e40e0fcfcd7e84e3d05ee3880e01e10e3dfcfc1e00e12e71e97e74e4d07ee4770e01e10e4d991e00e12e8331e0a2e6ad33d0046c64401fe05e0a94e2d642e94e21e4d462e43e97e73e4d04e4331e2a2e6a30e6a0036004e2a66332e0ad04e6a1e34e0a1e97e74e45a07ee43096a0e01e2a0e02e2a3c553e04e2a5e23e41c730e02e93e84e3d3e31e6a1e06a6a1e35e0a00440e00e0a6632e2d30e631e61e44e2a1e81e0d74e2668866333e61e85e31e69e84e35a07ee3dddd0e9a8b2e9a53fe3e8774e84e78e8330a0ad6a1e0a3e2a5542a0046002e0a3773d73d7370e32e0a32e0a5530a003600340e30304343001130e00e11e499330e42e90d334e10e3455376e0442e12e32e15531e030e031e03e12e3,0x1dfe0e6a3430e57e1a25fe0a113ffe2a62a0a2e2a5e8a1a3e8a0eca1e1a49fe3e1a29fe0efe1a1ad11d2dd20e8a24fe0a113efe2a22a0a28b0e1a0e0a2a0a2a18a8add8a8a25518a8a1e1a48fe1a1a44fe60e1ad002afe6000e60a8a8a2a23fe3dfe0e6a343005e128fe00e13cfe02ad550e015fe00e1d300d400baba11dd2e146fe01e155d0e10eba0e1a2e13bfe12a4113054fe0d7e1ad10a2a0a2a22fe0a00ec2e2a20201e1a301a0c220a0a0020200e2000e20c220020022552e02e2443166d2e1add0e1ad1e1a1e6ddad1a0c20a662a21fe0a113afe2a2e0ad2ad0a2e6ba0e6d62022d01e1a1e6dad2e240fe39fe62a0a66d63d64306a6ad06a6ad0e41d6a6add2e1d00dd1e6a07fe0afe1cfe2c002e0a331e0a1e6a0440afe1cfe44002c1e0a1e6a0e3004e0a0d334e10e3d5531e42e107fe331e6a4e35e1ac440e03d00b0bdd00b0bd0e31d0b0bdd1d00d11d00ddd0b0b3ac0afe1cfe4c002e2add333e2a02fe0b0b3dd30034c002e2ad5530e4004e2a0014a4a1e055004e13300e42e03e54a4ad74a2e51e8a0e58a43437b50550e08a8a555afe9c0550050303919fe556e11e52e1717118185112e514e52e1adc1e109febc1d114a550e11eca3e1ca1ca717118189a9a0a112a1994a5733fe1afed004a18a8acaca03037811dd1011994a70eba00ba3e12e1a44110e2a4e1aa0aa4e188080a002a0e1a0e12e030011,0x6644fe61afe0066766880e696722eaea4e61eeaaaaa00334430e24a4a1e24a4a1e6323d204432342431e20c0eaa002e61e70e022d62e20e62e26b2232342431eba1a1a0eba1a1aba1e6066d0baba00ee1a0a662a20020a002e2a222e1ad62e2003e6baba0e22a2268fe22a66fe20a20554a1e04e166ba1e03e140030a002a11d0baba110e0baba67fe65fe1e67e84e30dfe05ee388d62e20e64e243fe232fe06fe22323d2d6b6b1e702ee9d93e78e427fe7e41e7d62e21e61e82e242fe2cc18fe22424d2d455d4a0051e053e01e50e014dfed4a0e515119a9a115515151e12e4a1eca0e5771d54a1303400505011555e21a11877112e5114cfe22552119a9a4e24a1d11a118771664a554a4a0aa01a110e1a0eaa112e011d60e21eba7e20eba1a11880e64a4e6117eaa663110e64e28a0034432e21e155aa2e23eaa1132e62dfe2e62203448e02e67e234356658a8a0e52e212fe11fe21eda1ade5ca9e51eda2cfe22dd20e525b9a29a2eda9a5b9a5b1a01eecad55222e5660e2000e69a555b0e9a3431e51a4e51e20e0225502e2440e01a5e066d62e20e62e26b663634643baba1a1a0eba1a1aba5e8a0e3de1a1e6aac40007fe34002e2a54e03e10cfe037fe8a01e52e1d300d40e0550e055000e51e8a5ffe1d12afe47fe45fe26fe20fe1efe0bfe36fe43430051e0664afe06006a6a62e00e6110344302e650e6558e241fe,0x1e652fe6ea00eea4e60eea0e60e0304434300115e52e13eaa0035e20e50e60e01e251fe4a0e264fe55fe0e2cb2552eaea5e200334432e67e23430e50e8a55e8a555e8a72fe4a1e11e22e6a00d20026a22bb06e6557e276fe6a25e53e11e53e01e1400350050550e0553d2242271fe0e24a22662275fe74feab1e270e2522fa2caca22d125b5b772ea50fe20e4aea4a2efe61feebeafa4a52feea0e4a5115b5b7784a4a2efa7ad0efa70fe0ffefa0e24a24a4b4b151562fe60fe7878dbfa2e24a662251fe24a4a0e24a73fe1ca25d2129b22828727216ffed4a55ca14a119a9a11ca21d11e50e18810e70e1d1216efe1e1dd1e5ca3e1caca9a9a1189a9aca10e64a4a0e62dfe4afe1e9dea60e71e4a2eea5115b5b7782e2d5e20e4aeaea0e4a550e2ca25d2120028729964e263fe0e671e64e20e522d02334434a4a660e4a20efa4b4b5d0e21efa0e4b0e01efa2e4b0e0fa3e040031550e4a4b756dfe24a4a0e02eca2e011006e52e140035010eca551e4a0ce20e0301e234300eaea1e020e061e0334432e255aa8e21eaa003d250fedd20e7d527ad24cfe22cfe1b29fe0efe09febc2d1bd1b26cfe1b6bfe6afe228878878787769fe84ffe4efe77278780e60e20e6d655e60e564dfe661b]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_x_6 := toC16 s24_d_6
theorem s24_n_6 : 134 = s24_d_6.length := by decide +kernel
def s24_d_7 := dS 184 [0x4b2340162343801611d234052328405232840160a234016234840165c23401631d2340162c240152401815234018163a23401696d2340166b2340164a2340165a2340162340e3d1608234016fa234016792340168a234016238b4016]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 134) (nx := s24_x_6) (dH s24_P 47 945 [0x4a55dd5572e7a89987890e3a1e7887788787802028e3a2bfe3a0aa0aa45fe05cfe01ffe0cfe35fe001e3a78787800882e7008d29092d01e3a2bfe3a309c0d030881e7881e62e3add1e3a2bfe1e3ad69696d61e3ad3a48fe66ba29fe60dfeba1efe0bfe34fe5bfe6bc2e3a06fe65adbabadddd3676687887883e7dd88dd778878781e5d2e5d5100d7e51bfe3e5a2e900341133cb6e5ec0e528fe0e570e508fe3e51e4330e622d55dd1d00d64e5adc3e5a4455340034112e3d61e5d00e3d1707106fe027fe5adc5a331e433d55ddad55dddaddad4553434343433e5ad9e5ad8a8add8a8ad0e5a1ad8a8add1ad1ad1add1add16fe8a8a8cddddddfb02fe5c01feab1a1a9bd01e5dd055d0e31ad55dd1a1a9c01a1ad11d00ddd5a0e8a0e5adc5a5ad5e5aac5a0e1a5a5a44553dd443344dd33400341135a5abb37b0e5a055d7e3ad3a4e5ad5a5a2e3a0e455340032e781e5add1e5d0d0d0d0d0331e3ad3d344d4d4331e97e74e4d3e405ee9d0e4d5e7be41e97e84e3d3e306ee933995e8be31e97e74e4d7e47cce46e937e75a2e4d5e4099d9e84e3d7e3dde8d30e90e374e8be39e93302ee7ce4d00ee44c9e71e69e84e3dbe3d9e3d30e90e377e85a2e3d5e36e9d93e74e4d44ae700ee98877881e7ae4d99d7e74e3d3308ee70e9337733771e8ae3099d7e8d5e3d33809ee40e9334433445e86e31e97e76e93377333e77e3d0eee3,0x2e7a0ffe2e7a4ffe7a60060e5aaaa5dfe525fe0e0eaea52e90069ea9eb90057a0ffe1e7ad670762efe055ec0d055361e9300ffe4e7ad5e7a4efe7a1e276d2724bfe65efe2e7a643fe524fe38fe528fe65ad55dddd55cc2252e903fe96993d9936922db98b951e3a2afe42fe523fe37fe51e3a78782e78781e7a3a7e7a1e3a2dfe3adddd0e7a47fe0efeca22fe36feca1e3adcadca78781c0e3a0e78787878d2e7ad7a70e7a6e3a2cfe1e3add2efe4add4bfe4a0e949fe2e7aca546fe0c521fe0afe51e3a08fe]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
def s24_x_7 := toC16 s24_d_7
theorem s24_n_7 : 23 = s24_d_7.length := by decide +kernel
def s24_d_8 := dS 6 [0x234015]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_8 : LevelN true s24_T 8 s24_d_8 := levelStep_fast (nl := 23) (nx := s24_x_7) (dH s24_P 47 44 [0xd7a7ad3ad7a7add3ad3add7a7a5add5add5ad3a3a5ad7a7adddddd3a3ad5add5a]) s24_cfg s24_l_7 s24_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 9 := lowSearch s24_B s24_l_8 (by decide +kernel)

def s25_T : Nat := 1076635189099166208
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,8,9),(1,24,26),(2,8,12),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (6148914691236517205,7,[1,2,3,4],false) := mkSlice (w := 0) s25_B s12_B s12_L (by decide +kernel)
def s25_Z : List SliceD := [(6148914691236517205,7,[1,2,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[9,11,12,13,14,15,20,21,22,23,25,26,27],[0,1,2,3,4,5,6,7,8,10,16,17,18,19,24,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [512,2048,4096,8192,16384,32768,1048576,2097152,4194304,8388608,33554432,67108864,134217728]
def s25_QM : List Nat := [1,2,4,8,16,32,64,128,256,1024,65536,131072,262144,524288,16777216,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_7 := dS 6 [0x234015]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 0) (nx := []) (dH s25_P 1 1 [0x24ee]) s25_cfg (LevelN_nil true s25_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 1150945441961540296
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,7,[1,2,3,4],false) := mkSlice (w := 0) s26_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (1229782938247303441,6,[2,3,4],false) := mkSlice (w := 0) s26_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (71777214294589695,4,[2,1,0,4],false) := mkSlice (w := 0) s26_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (1085102592571150095,4,[3,0,1,4],false) := mkSlice (w := 0) s26_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (2459565876494606882,4,[3,2,4],false) := mkSlice (w := 1) s26_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s26_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_8 : SliceProp true s26_R s26_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_9 : SliceProp true s26_R s26_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_10 : SliceProp true s26_R s26_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_11 : SliceProp true s26_R s26_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_12 : SliceProp true s26_R s26_T (3689348814741910323,7,[0,3,2,4],false) := mkSlice (w := 0) s26_B s14_B s14_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,7,[1,2,3,4],false),(1229782938247303441,6,[2,3,4],false),(71777214294589695,4,[2,1,0,4],false),(1085102592571150095,4,[3,0,1,4],false),(2459565876494606882,4,[3,2,4],false),(3674993371882992384,4,[0,2,4],false),(4919131752989213764,4,[2,3,4],false),(5787213827046133840,4,[1,3,4],false),(11574427654092267680,4,[1,3,4],false),(12297641735351828480,4,[1,2,3],false),(14699973487531969536,4,[0,2,4],false),(14757170082422194176,4,[0,2,3],false),(3689348814741910323,7,[0,3,2,4],false)]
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
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(0,[(0,1,2)]),(12,[(0,1,2)]),(0,[(2,1,2)]),(12,[(2,1,2)]),(0,[(0,1,3)]),(12,[(0,2,3)]),(12,[(1,2,3)]),(0,[(2,1,3)]),(12,[(2,2,3)]),(12,[(3,2,3)]),(0,[(0,2,3)]),(12,[(0,1,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(12,[(2,1,3)]),(0,[(3,2,3)]),(5,[(1,0,1)]),(7,[(1,0,1)]),(9,[(1,0,2)]),(11,[(1,0,1)]),(12,[(0,1,2),(1,0,2)]),(12,[(0,2,3),(1,0,2)]),(12,[(3,2,3),(1,0,2)]),(12,[(1,0,2),(0,1,4)]),(12,[(1,0,2),(0,1,3)]),(0,[(0,1,2),(1,0,2)]),(0,[(1,0,2),(0,1,4)]),(0,[(1,0,2),(0,1,3)]),(0,[(0,2,3),(1,0,2)]),(0,[(3,2,3),(1,0,2)]),(12,[(0,1,2),(1,0,4)]),(0,[(0,1,2),(1,0,4)]),(0,[(0,1,2),(1,3,4)]),(12,[(0,1,2),(1,3,4)]),(0,[(0,1,2),(2,3,4)]),(12,[(0,1,2),(2,3,4)]),(12,[(0,2,3),(1,0,4)]),(0,[(0,1,3),(1,0,4)]),(0,[(0,1,3),(1,2,4)]),(0,[(0,1,3),(2,2,4)]),(12,[(0,2,3),(2,1,4)]),(0,[(0,2,3),(0,1,3)]),(12,[(0,1,3),(0,2,3)]),(0,[(2,2,3),(0,1,3)]),(12,[(2,1,3),(0,2,3)]),(0,[(2,1,3),(0,2,3)]),(12,[(2,2,3),(0,1,3)]),(12,[(0,1,3),(1,0,4)]),(0,[(0,2,3),(1,0,4)]),(12,[(0,1,3),(1,2,4)]),(0,[(0,2,3),(2,1,4)]),(12,[(0,1,3),(2,2,4)]),(0,[(1,0,2),(2,1,2)]),(12,[(1,0,2),(2,1,2)]),(1,[(0,0,1)]),(0,[(1,0,2),(2,1,3)]),(11,[(2,0,1)]),(12,[(1,0,2),(2,1,3)]),(9,[(2,0,2)]),(7,[(1,0,2)]),(10,[(1,0,1)]),(9,[(1,0,1)]),(1,[(0,0,2),(2,0,2)]),(12,[(1,0,2),(0,1,3),(0,2,3)]),(1,[(0,1,2),(2,0,3)]),(1,[(0,0,2),(2,1,3)]),(8,[(1,0,1)]),(0,[(0,2,3),(1,0,2),(0,1,3)]),(11,[(1,0,2)]),(1,[(0,1,2),(2,1,2)]),(0,[(0,2,3),(0,1,3),(1,0,5)]),(8,[(1,0,2)]),(0,[(0,2,3),(0,1,3),(1,2,5)]),(10,[(1,0,2)]),(12,[(0,2,3),(0,1,3),(1,0,5)]),(12,[(0,2,3),(0,1,3),(1,2,5)]),(4,[(0,1,2)]),(6,[(0,1,2)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,6,7,9,11,12,13,14,15,19,20,21,22,23,24,25,26,27],[0,1,2,4,5,8,10,16,17,18,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,64,128,512,2048,4096,8192,16384,32768,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728]
def s26_QM : List Nat := [1,2,4,16,32,256,1024,65536,131072,262144,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 90 90 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[7,5,9,11,8,6,3,4,2,10,31,1,29,28,30,40],[33,22,16,12,13,17,24,23,27,35,18,19,38,59,68,70],[14,21,41,34,53,25,26,36,49,78,46,15,39,51,95,37],[57,60,71,80,0,20,47,54,56,63,66,75,79,91,92,93],[94,96,102,42,43,73,90,100,110,115,52,55,58,62,103,107],[109,131,132,72,74,76,77,81,85,97,98,101,104,105,106,108],[111,119,123,127,133,134,83,113,116,120,121,122,124,126,128,129],[130,135,136,140,142,32,44,45,48,50,61,64,65,67,69,82],[84,86,87,88,89,99,112,114,117,118,125,137,139,141,143,145],[146,147,148,149,151,152,153,154,155,156,157,158,162,163,164,165],[166,168,169]]
def s26_d_2 := dS 16 [0x7ad88383283bd183]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_2 : LevelN true s26_T 2 s26_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s26_P 90 2 [0x4afe49fe]) s26_cfg (LevelN_nil true s26_T 1) rfl rfl (by decide +kernel)
def s26_x_2 := toC16 s26_d_2
theorem s26_n_2 : 2 = s26_d_2.length := by decide +kernel
def s26_d_3 := dS 113 [0x7a34d1814247ad3847a2860d18432803bd4b988ab38432db9881426d4fb38491d283818428fb38328fb380426d28fb04cb2888384284fb384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 2) (nx := s26_x_2) (dH s26_P 90 10 [0xdd5b5b4a4b0a2a4b0a]) s26_cfg s26_l_2 s26_n_2 rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 13 = s26_d_3.length := by decide +kernel
def s26_d_4 := dS 422 [0x7a34d301534d407815228078d2d57a328060d5284060d785b924ab38532db924153410d38f95410dab380532d410d01534d43818157a460d1815f8d22843857a228381852283818d2d52843860d1855ddcb4015cb228438528410d38185cb410d0159cd91d401591d40781591d32838052888380785b9328883853288838f9549d32838052888ab380532d2888015b988ab01591d438181591d4018154b4fb144fb38144fb3801526d4fb0154a2efb01590dfb014288838184288838018528fb014cb28880152848838185284fb015cb488015]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 13) (nx := s26_x_3) (dH s26_P 90 106 [0x8fe4a0dfe04a20fe11ffe0a0a08fe5a0dfed5a5bd0dfe0e4ad9c03fe10a0a4c04a4a20fe0a0a4bd0a8c20fe1ffe6add6a4c5b5b0e0a0e3a07fe0a5b0e4a06fe0a0cfe3a3a5b705fed04fe0e0a2a0a5b0a0a06fe0a4ad4a03fe0a4a4b5b05fe2a0a0ad0add0a2a2a4b0ad4b0cfe3a4bd2a2a4b54b]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 45 = s26_d_4.length := by decide +kernel
def s26_d_5 := dS 772 [0x2c26ad40167a240781624078d2d1634d34380167a34060d164060d781590d23c4d0167a90d230164b2367d4162343813e06c8340bd0162328412e067a232838062328380d2d62284380786328438060d64bb923416b9232843862328438f962284ab380632d2284016b924ab016328410d3806b93410d0163410d0f916410dab0152c2455d016c8340d3d16d0d234016d0d24aa016d0d34e90164e9aa015f8d2438157a24381816243818d2d1643860d18157a24018164060d18152284381852284380186cb24015cb2284016410d0181528410d018164bad018157c4bad018162455d01816d0d24018164e90181591d3401591d3438016488078154883807816488ead01549b88ead016328883805b932888016328880f91649d3280152888ab0153284883806b93488016488ab01534880d3d16d0d3488016488aa0154b488181548838181548838018164dd4018154fb0144fb018154fb880154fb880181649b880181690d880181528880181528488018167c4880181648488018168cd488015]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 45) (nx := s26_x_4) (dH s26_P 90 519 [0x2afe5a5a17fed28fe6c6c074a4a36fed4a22334b75230fe17fe022ffe48fe18fe2043d0e136fe26fe2d41efe1efe27fe47fed1efe335fe0efe1331916fe46fe29fe38c35fe92cfe2cfe15fe45fe33fe34fe124fe550fe6a6add23feecec100229fe02efe33fe70a0d70a0add0a661e00fe11331fe881dfe5b1dfe0e15b1dfe30fe28fe315a4a312ffe85a4a2e9c89c85a5a4a27fed4ad835775a4a0e3b5efb3d33dd4efe1e3110e302fe02fed02fe02fe07fe04fe02fe02fe2efeec2a0e1fbfb4c331cfe0cfe11d1cfed05fe1cfe0ffe10a0a770a0a55d0ad0a50a0a0e70e2b0e4a552b2b81814a4a0e70e5c221bfe14fe00d1bfe4cfe22fe1bfe2dfe072e4a55dbdbd4a26fe0a0a1e7fafa0e4a55fafa2e2d0e20efe16fe00225fe01fe01fe07fe4c01fe01fed201fe01fe15fed23fe206a0a20d66a0a2d001afe4b661afe0e04b1afe0add0a1e0bfe8c8cd66a6a0bfe60e03a3a6c04fe19fe27519fe19fe3a3a8c8c0a0a8c61e5606070e2a0a0a551e3a08fe3a0e4a8b8b0a4e3a0a5b1e4a21fe0a4ad0e4a07fe0a04fe5a5a3a3a44fe0dfed74c0a0a770a0afafa0e2ad3a0a0addd0a0ad70efa1ffe2a0a0a06fe03fe2a3a3a00fe552b2b3e0a1e70a0a2a550e2b4e4a3a3afa1e3a4a4a55755fa70a0a9b9b1e2ad0a4a4a0e2a1e0ad0ad6a6a1e4ad0a4a2a2ad0a4a4bdd2a2ad543fe2b500fe2a42fe41fe1e0a5577fafa5,0x5b5754a118fe54a2bfe032fe7]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 81 = s26_d_5.length := by decide +kernel
def s26_d_6 := dS 583 [0x23c4d4016236ad4016241e40152392d40167a2340167a23438017234380d2d17240781524380781634060d153438060d164b90d23401790d234380172367d401611d23438062340bd016c0e3401523403e0164b232840171c23284062328438062328438017b9234016b923284017232840f91724ab0152284ab0163410d015328410d01623455d01624ad40152340d3d1601e340156cd23405234048d5234048d16d0d234016d0d23484017234840144e72371d401624aa0152484aa01634e90153484e90164b2418152438181524380181690d2401816228401816cdd240181627c4018165b24018162484018166a4018154b34880163488380160dd3488016349b8801690d388015328880153284880160a34880163484880164880181562d488015]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 81) (nx := s26_x_5) (dH s26_P 90 1227 [0xe47e15e04e14e94e04e48866cc28fe0c24fe0e811010011ecc1e0c66cc53fe0c39fe23afe663dfe33cfe2d88661e81613631e606026207e95e31e902ee523fe2a2a0e80e9d330e8112e61e0afe52fe60afe2a1e200ee49e731fe7e7661e4d2261e0660e81e09fed609fe3a02ee35e8b22fe8b8b3de13e31133d2e318fe2e38dd82e35e5ad2e5a14fe5a5a1e1884e1cbcb80e317fe81188d2a816e5ad80e5a08fe337b7b30e2a0e30e2a4c2a2a32a1e38114e2a1e3d3d6a6a2a2e32a2ad3d2e38118332c330e2c06fe05fe1e2c1add71a1e3110e30e2a0e10e2a2e32a0e11e2a21fe2a2a1e53311332a2e11e32a2a4e12b2b0e504fe1e5dd55180e10e2a10e2ad338aaaa884e2a181880e1d3381c1c0e80e11e5c03fe71a81ad871a6e30e12e35e19e521fe1e520e3a1e2eaea3a3a22fe3a3a0e23a3e26003e3a220e3a4e2dd4e20ffe20efe06067a7a1edb14fe08fe1edb1add0a1a5e23a3a221e03a3a6e23a0e03a3a0cfe3a3a1e70e23a5e23a3a225e0707fe0fafa3e7dd77be24e9b4c9b9b4e2de01e2d8e20e0d6d62d24e6a06fe6a6a25e6ad6a6a2d1e0661e06061e0d3a3a61b1b0e66a05fe00600661a61ad60a1a0600e6003a3a00d220e3a9a9a662e3a00e61e0d226006b6b0e63bfe03fe006061a61ad60a1a1e0ad3a4a4add0e1a1e4ad70cfe3a3adddd73a3add2a4a2add2a3a3ad2a3a3ad0e1a00ee24e03e7d8e7,0x1164fe6110c0068e11e6060262022880e23c3c000e6d1e30e61e206ce27e901ee5225e51122111e2ae11e30e61e2062e263fe688fc2bfe6610012000e61efc0e13fe0e26661fe8851fefc68fe13fe66fe2107a221660fe8838fe40fe67fe7a2046e96e35e9ce527fe5533880e90e33e10e35ffe8dd81e7c65fe80e7c4ffe5e203ee48e72afe3e781e280e7a0e25efed24d481e3b37fe82e3bd83b83262fe1d0010c02d037b3022ab816110d81e00c1162e01e818138313e0220012fe12fe3312fe12fe36c6c226c6c211d2ab2e33e20e688600e81e3182e31e2d7e22e43e71e307ee43e26e00e81e3182e32e04e425dfe13132ea2ab606000e122ec3ecec0e311fe11fe2211fe11fe2ab200d4e20d0d05cfe0e15bfe00e1022dcdc18fe17fedcdcddcdc95afe3abab4d0eab0ffe0efeabab58fe226081011636a3130227a2d860e83c16fe01100e60020e10fe0e3881e3cd6610fe59fe4dfe3c57fe2016a320d8666a3192dfe3ffe56fe9e95e31e902ee525fe553dd361e36d9966a6a0e61eeb26fe62eeb55fe6eb61e200ee49e734fe7e72d22660e4221e4d6d6000e63efe29fe6767d60a62e81163e0d32fe31315e05e3be9de05e55e16606065e12020d15fe5e2be107ee47e17e007ee21e11e03e17e93e001e]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 65 = s26_d_6.length := by decide +kernel
def s26_d_7 := dS 115 [0x4b2340161c2340162340164e62343801690d23401611d2340162340154e6232840165b2340160a2340162340e2d162348401624018153488015]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 65) (nx := s26_x_6) (dH s26_P 90 485 [0x23e154fe2238fe9e10efe5e18eea0dfeeaea1e17a2e1d0e108e1010e20e1216e237fe281185ecb5e37ebb8e27a22d0e200e21a2e3d3be20e13e21102e1d2e209ee101eeca5e2110e22e10e23afe39fe222bfe2afe811808dd0d0ffe87eda16fe25fe4eda11dd33113131be7add4e7a4bfe7a7a1331d22d27e04e7b15fe7b7bde007fe5e08a00d0e013e0100e38e01e2d2202e206063ebc5e39e1b8e2d0e210e28a7e31a2e2d5e212e0d2e2003e23e0be0b1e30dee0dd22dd000e20e06060e0dd161d0ffe60e24eba24fe9ebadd3316be8a4c06fe4e8a00dd2200233018181e013e03e1c114fe1105ee0d0e020e09a2e01a1a1e0d39e01e106061002ee17e6b005fe001e1d0e123e19a7e11a1a1e1d21e100d21e0dd5e14e03e1002ee10dee018180606000e100dd282dd80e00e14eaa08fe7eaa11dd99118e9a04fe3e9a00dd440019911e3d133dd0e1ad33dd11dd11d1e1ad9e1a03fe1a1ad22d2e2d0dd022dd0d0d7e1ad1a1ad6e1a]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_x_7 := toC16 s26_d_7
theorem s26_n_7 : 14 = s26_d_7.length := by decide +kernel
def s26_d_8 := dS 6 [0x234015]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_8 : LevelN true s26_T 8 s26_d_8 := levelStep_fast (nl := 14) (nx := s26_x_7) (dH s26_P 90 19 [0xdddddddddddd4e1ad00ee1ad4e]) s26_cfg s26_l_7 s26_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 9 := lowSearch s26_B s26_l_8 (by decide +kernel)

def s27_T : Nat := 16918021318417900224
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (281470681808895,4,[2,0,3,1],false) := mkSlice (w := 0) s27_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (18374966859414961920,4,[0,2,1,4],false) := mkSlice (w := 8) s27_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s27_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (723401728380766730,3,[4,3,1],false) := mkSlice (w := 1) s27_B s7_B s7_L (by decide +kernel)
def s27_Z : List SliceD := [(281470681808895,4,[2,0,3,1],false),(18374966859414961920,4,[0,2,1,4],false),(18446462603027742720,4,[0,1,2,3],false),(723401728380766730,3,[4,3,1],false)]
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
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[6,7,9,13,14,15,19,22,23,25,27,29,30,31],[0,1,2,3,4,5,8,10,11,12,16,17,18,20,21,24,26,28])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [64,128,512,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s27_QM : List Nat := [1,2,4,8,16,32,256,1024,2048,4096,65536,131072,262144,1048576,2097152,16777216,67108864,268435456]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 4 4 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[3,2,0,1]]
def s27_d_4 := dS 15 [0x31d234153c23015]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s27_P 4 0 []) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 2 = s27_d_4.length := by decide +kernel
def s27_d_5 := dS 6 [0x234015]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 2) (nx := s27_x_4) (dH s27_P 4 9 [0x112d3d2e0]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def stop_T : Nat := 6191962330880854720
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,12,28),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (281470681808895,9,[1,2,0,5,3],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3689348814741910323,9,[4,2,0,5,3],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (18446462603027742720,9,[1,2,3,5,0],false) := mkSlice (w := 16) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (1085102592571150095,8,[1,4,0,5,3],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (12297829382473034410,7,[1,4,2,5,3],false) := mkSlice (w := 1) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18374966859414961920,7,[1,4,2,0,5],false) := mkSlice (w := 8) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (217020518514230019,7,[4,0,3,5],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (1085086035472220160,7,[1,5,0,3],false) := mkSlice (w := 16) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (4294967295,6,[3,2,1,0,4],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (16557098929935,6,[1,0,5,3],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (187647121205930,6,[1,2,5,3],false) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (280375465148160,6,[1,2,0,5],false) := mkSlice (w := 8) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (3674993371882992384,6,[4,2,0,5],false) := mkSlice (w := 8) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (217017207094444032,6,[0,3,5],false) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (11574427654092267680,5,[1,4,5,3],false) := mkSlice (w := 5) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (14757170082422194176,5,[2,5,0,3],false) := mkSlice (w := 18) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (17361641477096079360,5,[1,4,0,3],false) := mkSlice (w := 36) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (2863311530,4,[3,1,2,4],false) := mkSlice (w := 1) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (4278255360,4,[0,2,1,4],false) := mkSlice (w := 8) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (4294901760,4,[2,3,0,1],false) := mkSlice (w := 16) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (1095216660735,4,[1,5,0,2],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (71776119077928960,4,[1,5,0,2],false) := mkSlice (w := 16) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (13245679143948,4,[5,0,3],false) := mkSlice (w := 2) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (16492674420480,4,[1,0,5],false) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (37529424241186,4,[5,2,3],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (150117696964744,4,[2,3,5],false) := mkSlice (w := 3) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (224300372118528,4,[2,0,5],false) := mkSlice (w := 10) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (216176080698999552,4,[4,0,5],false) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (217020518463700992,4,[4,0,3],false) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (868068828377776128,4,[5,0,3],false) := mkSlice (w := 18) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (1085086035219578880,4,[1,0,3],false) := mkSlice (w := 48) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (2314885530818453536,4,[4,5,3],false) := mkSlice (w := 5) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (3472275313511104512,4,[3,0,5],false) := mkSlice (w := 20) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (3472328295419215872,4,[4,0,3],false) := mkSlice (w := 36) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (3674937296789962752,4,[2,0,5],false) := mkSlice (w := 24) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (9838113388281462784,4,[2,3,5],false) := mkSlice (w := 19) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (11574251045037015040,4,[1,3,5],false) := mkSlice (w := 21) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (14699749187159851008,4,[2,0,5],false) := mkSlice (w := 26) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (17361376563513262080,4,[1,0,3],false) := mkSlice (w := 52) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (43690,3,[1,3,2],false) := mkSlice (w := 1) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (65280,3,[1,0,2],false) := mkSlice (w := 8) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (855651072,3,[4,0,2],false) := mkSlice (w := 8) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (16557098926080,3,[1,0,3],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (176609055252640,3,[1,5,3],false) := mkSlice (w := 5) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (264913582817280,3,[1,0,3],false) := mkSlice (w := 36) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (3689292520605548544,7,[2,3,0,5],false) := mkSlice (w := 16) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (3472328296227680304,5,[4,0,5,3],false) := mkSlice (w := 4) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (3311419785987,4,[0,3,5],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
def stop_Z : List SliceD := [(281470681808895,9,[1,2,0,5,3],false),(3689348814741910323,9,[4,2,0,5,3],false),(18446462603027742720,9,[1,2,3,5,0],false),(1085102592571150095,8,[1,4,0,5,3],false),(12297829382473034410,7,[1,4,2,5,3],false),(18374966859414961920,7,[1,4,2,0,5],false),(217020518514230019,7,[4,0,3,5],false),(1085086035472220160,7,[1,5,0,3],false),(4294967295,6,[3,2,1,0,4],false),(16557098929935,6,[1,0,5,3],false),(187647121205930,6,[1,2,5,3],false),(280375465148160,6,[1,2,0,5],false),(3674993371882992384,6,[4,2,0,5],false),(217017207094444032,6,[0,3,5],false),(11574427654092267680,5,[1,4,5,3],false),(14757170082422194176,5,[2,5,0,3],false),(17361641477096079360,5,[1,4,0,3],false),(2863311530,4,[3,1,2,4],false),(4278255360,4,[0,2,1,4],false),(4294901760,4,[2,3,0,1],false),(1095216660735,4,[1,5,0,2],false),(71776119077928960,4,[1,5,0,2],false),(13245679143948,4,[5,0,3],false),(16492674420480,4,[1,0,5],false),(37529424241186,4,[5,2,3],false),(150117696964744,4,[2,3,5],false),(224300372118528,4,[2,0,5],false),(216176080698999552,4,[4,0,5],false),(217020518463700992,4,[4,0,3],false),(868068828377776128,4,[5,0,3],false),(1085086035219578880,4,[1,0,3],false),(2314885530818453536,4,[4,5,3],false),(3472275313511104512,4,[3,0,5],false),(3472328295419215872,4,[4,0,3],false),(3674937296789962752,4,[2,0,5],false),(9838113388281462784,4,[2,3,5],false),(11574251045037015040,4,[1,3,5],false),(14699749187159851008,4,[2,0,5],false),(17361376563513262080,4,[1,0,3],false),(43690,3,[1,3,2],false),(65280,3,[1,0,2],false),(855651072,3,[4,0,2],false),(16557098926080,3,[1,0,3],false),(176609055252640,3,[1,5,3],false),(264913582817280,3,[1,0,3],false),(3689292520605548544,7,[2,3,0,5],false),(3472328296227680304,5,[4,0,5,3],false),(3311419785987,4,[0,3,5],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(0,[(3,1,2)]),(1,[(0,2,4)]),(3,[(0,2,4)]),(0,[(0,2,4)]),(2,[(0,2,4)]),(0,[(2,2,4)]),(1,[(3,2,4)]),(3,[(3,2,4)]),(2,[(2,2,4)]),(0,[(2,2,3)]),(1,[(0,2,3)]),(3,[(0,2,3)]),(0,[(0,2,3)]),(2,[(0,3,4)]),(1,[(1,2,3)]),(2,[(1,3,4)]),(1,[(2,2,3)]),(2,[(3,3,4)]),(1,[(3,2,3)]),(3,[(3,2,3)]),(2,[(2,3,4)]),(0,[(3,1,4)]),(0,[(1,1,3)]),(1,[(1,1,3)]),(2,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(1,[(0,3,4)]),(3,[(0,3,4)]),(0,[(0,3,4)]),(0,[(3,3,4)]),(2,[(0,2,3)]),(1,[(3,3,4)]),(2,[(2,2,3)]),(5,[(1,2,4)]),(0,[(1,1,2),(1,1,3)]),(6,[(0,1,2)]),(7,[(0,2,3)]),(0,[(3,1,2),(1,0,5)]),(1,[(3,1,2),(2,4,5)]),(2,[(3,1,4),(2,2,5)]),(0,[(3,1,2),(2,4,5)]),(8,[(3,1,3)]),(0,[(3,1,2),(0,2,3)]),(0,[(3,1,2),(1,1,3)]),(0,[(3,1,2),(0,3,4)]),(0,[(0,2,4),(1,1,5)]),(0,[(0,2,4),(3,1,5)]),(0,[(0,2,4),(2,3,5)]),(1,[(0,2,4),(0,3,5)]),(3,[(0,2,4),(0,3,5)]),(0,[(0,2,4),(0,3,5)]),(5,[(1,3,4)]),(1,[(0,2,4),(1,3,5)]),(4,[(1,3,4)]),(0,[(0,2,4),(1,3,5)]),(2,[(0,2,4),(1,3,5)]),(5,[(2,3,4)]),(1,[(0,2,4),(3,3,5)]),(4,[(3,3,4)]),(0,[(0,2,4),(3,3,5)]),(1,[(0,2,4),(2,3,5)]),(3,[(0,2,4),(2,3,5)]),(2,[(0,2,4),(2,3,5)]),(1,[(0,2,4),(0,2,3)]),(2,[(0,2,4),(0,3,4)]),(3,[(0,2,4),(0,2,3)]),(0,[(0,2,4),(0,2,3)]),(1,[(2,2,3),(0,2,4)]),(2,[(3,3,4),(0,2,4)]),(3,[(3,2,3),(0,2,4)]),(1,[(3,2,3),(0,2,4)]),(2,[(2,3,4),(0,2,4)]),(0,[(3,1,4),(0,2,4)]),(0,[(0,2,4),(1,1,3)]),(1,[(1,1,3),(0,2,4)]),(2,[(0,2,4),(1,1,3)]),(4,[(2,2,3)]),(0,[(2,1,3),(0,2,4)]),(0,[(3,1,3),(0,2,4)]),(0,[(0,2,4),(0,3,4)]),(0,[(3,3,4),(0,2,4)]),(1,[(2,2,3),(2,2,4)]),(0,[(2,2,4),(1,1,3)]),(1,[(1,1,3),(2,2,4)]),(2,[(3,2,4),(1,1,3)]),(0,[(2,1,3),(2,2,4)]),(0,[(2,2,4),(3,1,3)]),(1,[(3,2,4),(0,2,3)]),(3,[(3,2,4),(0,2,3)]),(2,[(2,2,4),(0,3,4)]),(0,[(3,2,4),(1,1,3)]),(1,[(2,1,3),(3,2,4)]),(0,[(2,1,3),(3,2,4)]),(2,[(2,1,3),(2,2,4)]),(0,[(2,2,3),(0,2,3)]),(2,[(0,3,4),(1,0,5)]),(0,[(0,2,3),(1,0,5)]),(3,[(0,2,3),(1,0,5)]),(0,[(0,2,3),(1,1,5)]),(1,[(0,2,3),(1,1,5)]),(2,[(0,3,4),(1,1,5)]),(0,[(0,2,3),(1,1,3)]),(1,[(0,2,3),(2,1,5)]),(0,[(0,2,3),(2,1,5)]),(2,[(0,3,4),(2,1,5)]),(1,[(0,2,3),(2,4,5)]),(3,[(0,2,3),(2,4,5)]),(2,[(0,3,4),(2,2,5)]),(0,[(0,2,3),(2,4,5)]),(0,[(3,1,4),(0,2,3)]),(1,[(1,1,3),(0,2,3)]),(2,[(0,3,4),(1,1,3)]),(0,[(1,1,3),(2,2,3)]),(1,[(2,1,3),(0,2,3)]),(0,[(2,1,3),(0,2,3)]),(2,[(2,1,3),(0,3,4)]),(0,[(3,1,3),(0,2,3)]),(0,[(1,2,3),(1,1,3)]),(0,[(2,1,3),(1,2,3)]),(1,[(2,2,3),(1,1,3)]),(2,[(3,3,4),(1,1,3)]),(0,[(2,2,3),(2,1,3)]),(0,[(2,2,3),(3,1,3)]),(0,[(3,2,3),(1,1,3)]),(1,[(2,1,3),(3,2,3)]),(0,[(2,1,3),(3,2,3)]),(2,[(2,1,3),(2,3,4)]),(0,[(3,1,4),(1,1,3)]),(0,[(3,1,4),(0,3,4)]),(0,[(1,1,3),(3,0,5)]),(0,[(3,1,3),(1,1,3)]),(0,[(0,3,4),(1,1,3)]),(1,[(1,1,3),(0,4,5)]),(0,[(1,1,3),(0,4,5)]),(2,[(1,1,3),(0,2,5)]),(0,[(1,1,3),(0,2,5)]),(0,[(1,1,3),(1,2,5)]),(0,[(1,1,3),(2,2,5)]),(0,[(1,1,3),(3,2,5)]),(2,[(1,1,3),(3,0,5)]),(1,[(0,3,4),(1,1,3)]),(2,[(0,2,3),(1,1,3)]),(0,[(3,3,4),(1,1,3)]),(1,[(1,1,3),(2,3,4)]),(0,[(2,3,4),(1,1,3)]),(2,[(3,2,3),(1,1,3)]),(1,[(1,1,3),(2,4,5)]),(0,[(1,1,3),(2,4,5)]),(1,[(1,1,3),(3,4,5)]),(0,[(1,1,3),(3,4,5)]),(2,[(1,1,3),(3,2,5)]),(1,[(2,1,3),(0,3,4)]),(0,[(2,1,3),(0,3,4)]),(2,[(2,1,3),(0,2,3)]),(0,[(2,1,3),(3,3,4)]),(1,[(0,3,4),(1,2,5)]),(3,[(0,3,4),(1,2,5)]),(2,[(0,2,3),(1,4,5)]),(1,[(0,3,4),(2,2,5)]),(3,[(0,3,4),(2,2,5)]),(2,[(0,2,3),(2,4,5)]),(0,[(0,3,4),(1,1,5)]),(1,[(0,3,4),(1,1,5)]),(2,[(0,2,3),(1,1,5)]),(1,[(0,3,4),(2,1,5)]),(0,[(0,3,4),(2,1,5)]),(2,[(0,2,3),(2,1,5)]),(0,[(3,3,4),(0,3,4)]),(0,[(1,1,2),(1,1,3),(0,2,3)]),(10,[(1,1,2)]),(3,[(1,0,2),(0,2,3)]),(3,[(1,0,2),(0,3,4)]),(3,[(0,2,4),(3,2,4)]),(10,[(0,1,3)]),(10,[(2,1,2)]),(6,[(1,1,3),(0,0,2)]),(2,[(3,1,4),(0,3,4),(1,0,6)]),(0,[(3,1,2),(0,2,3),(1,0,6)]),(0,[(3,1,2),(1,1,3),(0,2,3)]),(0,[(0,2,4),(0,2,3),(1,1,5)]),(0,[(0,2,4),(3,1,5),(0,2,3)]),(0,[(0,2,4),(0,2,3),(1,3,5)]),(1,[(0,2,3),(0,2,4),(1,3,6)]),(2,[(0,2,4),(1,3,5),(0,3,4)]),(0,[(2,2,3),(0,2,4),(1,3,6)]),(0,[(3,2,3),(0,2,4),(1,3,6)]),(0,[(0,2,4),(1,3,5),(0,2,6)]),(0,[(0,2,4),(1,3,5),(1,1,3)]),(0,[(2,1,3),(0,2,4),(1,3,6)]),(10,[(3,2,3)]),(0,[(0,2,4),(3,3,5),(0,2,3)]),(0,[(0,2,4),(3,3,5),(1,1,3)]),(0,[(2,1,3),(0,2,4),(3,3,6)]),(0,[(0,2,4),(2,3,5),(0,2,3)]),(6,[(0,1,2),(0,1,3)]),(1,[(0,2,4),(0,2,3),(2,4,6)]),(0,[(0,2,4),(0,2,3),(1,5,6)]),(0,[(0,2,4),(0,2,3),(1,0,6)]),(0,[(0,2,4),(0,2,3),(1,1,6)]),(0,[(0,2,4),(0,2,3),(1,1,3)]),(0,[(0,2,4),(0,2,3),(2,1,6)]),(0,[(3,1,4),(0,2,4),(0,2,3)]),(2,[(0,2,4),(0,3,4),(1,1,3)]),(1,[(0,2,3),(1,1,3),(0,2,4)]),(0,[(2,1,3),(0,2,4),(0,2,3)]),(0,[(3,1,3),(0,2,4),(0,2,3)]),(5,[(2,3,4),(1,2,4)]),(12,[(1,2,3)]),(8,[(2,1,2)]),(3,[(0,2,4),(0,3,4)]),(0,[(0,2,4),(1,1,3),(0,5,6)]),(0,[(0,2,4),(1,1,3),(3,5,6)]),(2,[(0,2,4),(1,1,3),(3,5,6)]),(0,[(0,2,4),(1,1,3),(0,2,6)]),(5,[(1,2,4),(3,0,5)]),(0,[(0,2,4),(1,1,3),(3,0,6)]),(0,[(3,3,4),(0,2,4),(1,1,3)]),(1,[(0,2,4),(1,1,3),(0,4,6)]),(0,[(0,2,4),(1,1,3),(0,4,6)]),(0,[(2,1,3),(3,3,4),(0,2,4)]),(12,[(2,2,3)]),(12,[(1,1,3)]),(11,[(1,1,3)]),(0,[(2,2,4),(1,1,3),(3,0,6)]),(3,[(3,2,4),(0,2,3),(1,0,6)]),(0,[(2,2,3),(0,2,3),(1,1,3)]),(7,[(0,1,2),(1,0,4)]),(0,[(0,2,3),(1,1,3),(1,0,5)]),(25,[(1,0,2)]),(2,[(0,3,4),(1,1,3),(1,0,5)]),(0,[(0,2,3),(1,1,5),(0,4,6)]),(2,[(0,3,4),(1,2,5),(1,1,3)]),(2,[(0,3,4),(2,2,5),(1,1,3)]),(3,[(0,2,3),(3,2,3)]),(6,[(3,1,3)]),(7,[(2,1,2)]),(0,[(0,2,3),(1,1,3),(3,0,6)]),(0,[(0,2,3),(1,1,3),(3,5,6)]),(1,[(0,2,3),(1,1,3),(3,5,6)]),(2,[(0,3,4),(1,1,3),(3,5,6)]),(0,[(1,1,3),(2,2,5),(0,2,3)]),(0,[(1,1,3),(0,4,5),(0,2,3)]),(1,[(0,2,3),(1,1,3),(0,4,6)]),(0,[(2,2,3),(1,1,3),(0,2,6)]),(0,[(2,2,3),(1,1,3),(3,0,6)]),(1,[(2,2,3),(1,1,3),(0,4,6)]),(0,[(2,2,3),(1,1,3),(0,4,6)]),(2,[(1,1,3),(3,0,5),(3,2,6)]),(0,[(0,3,4),(1,1,3),(3,0,6)]),(0,[(1,1,3),(3,0,5),(0,4,5)]),(7,[(2,1,3)]),(7,[(0,1,3)]),(1,[(1,1,3),(0,4,5),(0,2,6)]),(1,[(1,1,3),(0,4,5),(2,2,6)]),(0,[(1,1,3),(0,4,5),(2,2,6)]),(6,[(2,1,3),(0,0,2)]),(26,[(1,0,2)]),(28,[(0,0,2)]),(22,[(0,1,2)]),(31,[(0,0,2)]),(37,[(1,0,2)]),(7,[(2,1,2),(0,2,3)]),(30,[(1,0,1)]),(36,[(1,0,2)]),(4,[(2,2,3),(3,0,5)]),(10,[(2,1,2),(3,0,4)]),(7,[(2,1,2),(3,0,4)]),(25,[(2,0,2)]),(10,[(2,1,2),(2,3,4)]),(9,[(0,1,2)]),(9,[(3,1,2)]),(6,[(3,1,3),(0,1,3)]),(7,[(2,1,2),(0,1,2)]),(35,[(2,0,2)]),(3,[(3,2,3),(0,4,5)]),(3,[(3,2,3),(2,4,5)]),(10,[(0,0,1),(0,1,3)]),(23,[(1,0,1)]),(24,[(0,1,2)]),(6,[(0,1,3),(1,0,4)]),(10,[(2,1,2),(1,3,4)]),(3,[(0,2,3),(0,1,4),(0,2,4)]),(24,[(3,0,1)]),(45,[(0,2,3),(1,0,3)]),(45,[(0,2,3),(1,0,3),(2,2,5)]),(46,[(0,1,2),(2,0,4)]),(6,[(3,1,3),(3,0,4)]),(3,[(0,1,4),(3,2,3),(2,4,6)]),(9,[(0,1,2),(0,1,3)]),(24,[(1,0,1)]),(7,[(0,2,3),(2,1,2),(3,3,5)]),(6,[(0,0,2),(0,1,2),(3,1,3)]),(6,[(0,0,2),(3,1,3),(2,2,5)]),(9,[(0,1,2),(0,0,2),(0,1,3)]),(47,[(0,0,2),(0,0,1)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[6,7,9,11,14,15,22,23,25,27,28,29,30,31,33,34,35,37,38,39,42,46,49,50,51,53,54,55,56,58,60,62],[0,1,2,3,4,5,8,10,12,13,16,17,18,19,20,21,24,26,32,36,40,41,43,44,45,47,48,52,57,59,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [64,128,512,2048,16384,32768,4194304,8388608,33554432,134217728,268435456,536870912,1073741824,2147483648,8589934592,17179869184,34359738368,137438953472,274877906944,549755813888,4398046511104,70368744177664,562949953421312,1125899906842624,2251799813685248,9007199254740992,18014398509481984,36028797018963968,72057594037927936,288230376151711744,1152921504606846976,4611686018427387904]
def stop_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,8192,65536,131072,262144,524288,1048576,2097152,16777216,67108864,4294967296,68719476736,1099511627776,2199023255552,8796093022208,17592186044416,35184372088832,140737488355328,281474976710656,4503599627370496,144115188075855872,576460752303423488,2305843009213693952,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 341 341 4294967295 32 32 4294967296 (ofL [4294967297,68719476752,1099511628032,17592186048512,281474976776192,4503599628419072,72057594054705152,268435456,4294967297,68719476752,1099511628032,17592186048512,281474976776192,4503599628419072,72057594054705152,268435456,4294967297,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,15]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[31,33,38,41,23,39,8,36,18,12,40,4,20,11,10,28],[27,6,79,25,26,30,22,81,122,215,7,56,32,267,274,73],[268,17,208,145,102,305,16,220,42,13,147,52,204,44,151,178],[156,64,82,104,283,109,272,266,313,175,181,193,254,304,87,309],[92,183,67,179,94,106,280,152,207,245,284,24,43,120,205,35],[55,111,46,141,119,252,99,235,72,21,186,51,134,189,61,84],[93,34,77,110,249,273,95,97,129,259,68,302,63,194,197,206],[210,1,48,128,177,74,115,154,158,341,107,133,221,75,96,144],[202,58,86,98,143,306,59,137,148,159,180,270,228,54,165,240],[300,260,275,281,295,0,19,123,103,142,157,219,342,347,29,37],[100,153,182,227,248,257,285,297,321,328,343,83,85,209,348,358],[401,420,423,465,472,506,47,57,116,146,170,213,344,362,368,369],[377,409,425,448,505,112,113,253,278,307,317,319,346,349,390,410],[411,412,428,450,459,496,45,91,108,243,287,312,350,352,354,385],[419,437,445,460,476,479,480,493,76,105,135,185,192,224,282,286],[292,308,314,323,357,360,361,366,370,372,374,376,378,379,383,397],[398,399,400,402,406,407,408,421,422,427,430,436,438,444,446,449],[454,468,477,478,483,484,485,486,492,494,523,525,526,555,557,654],[3,71,88,121,155,190,195,214,242,264,318,324,334,345,356,364],[380,384,386,388,393,396,418,424,432,433]]
def stop_d_1 := dS 6 [0xe9dba2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_1 : LevelN true stop_T 1 stop_d_1 := levelStep_fast (nl := 0) (nx := []) (dH stop_P 341 0 []) stop_cfg (LevelN_nil true stop_T 0) rfl rfl (by decide +kernel)
def stop_x_1 := toC16 stop_d_1
theorem stop_n_1 : 1 = stop_d_1.length := by decide +kernel
def stop_d_2 := dS 55 [0x30e263da2f5d376dba637bab3e3e4d7ba37bafbd386dba6312d7ba3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 1) (nx := stop_x_1) (dH stop_P 341 7 [0x3fe3ffe03fe154f154f0ed]) stop_cfg stop_l_1 stop_n_1 rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
theorem stop_n_2 : 8 = stop_d_2.length := by decide +kernel
def stop_d_3 := dS 241 [0x597002d472b002d476d2a5d64e4dda264da7202d4da202d543b70f5d4da24c64590802d54087b802d4087e9d6476d680864e4d68086468ba7864731bdba4d9738ba486d68086473b2dba423d73ba47ba7864e8738ba4a9087fbd412da90874e0d08702d408f5d564087f5d6468084c6486d089a64ca084c64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 8) (nx := stop_x_2) (dH stop_P 341 28 [0x74fe03fe63fed63fe153fcad03feec92feec03fe6ffeddd62feecd3ffe3ffedd03fe6ffe6ffe03fe]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 29 = stop_d_3.length := by decide +kernel
def stop_d_4 := dS 1009 [0x22b002d5559707865597038d6559772df1d0572b0786572b0ebd6569d53d016568da2786516dda2365682a5d7865e4d682065d9da23865d96825ad053b68707853b6830d4d51fd687305da727865da23d4d652ed687015da2785655968369156832b69153b704c6553d5850d16568204c65682585ad05da258386598582b165985850d16553d580165590838d565590872df1d5512da9205512da908255a9080b785559087856508783d4785087b838d6508772df1db8523d0873b85087b87865e8087d4d6512d0876412d0870656808786416d6808365680807865d968083865d9fc0816568338ba656808731bd598d730ba5d970ba15680873b2d523d680873568087786568083d4d6516d0873656808d0e305c0d730ba57338ba65e870ba15a90873b2d523da908735a90877865e8a9087385e0d087786512d08756523d6808355680878565a9087478568083c5d15084c56408758b2d6523d08758650874c64680858386508744c65c0d98085865d99808165fc085816508194c54084194c550879a7865089a197855b8d088c78550878c784ca0877865ca083d4d65ca0844c55ca0858386584d08478095ec08778095087197809508744c095a8087780950877809650844c5095b8d08a2d785580d397478508747804d513d39247853974ac785c8704c6578907865789e7d0656830d5d1598589b165]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 29) (nx := stop_x_3) (dH stop_P 341 148 [0x84fe0ed784fed151fbdfe152f150fbdfe151fd4bafebdfeca6ffe03fe3dca14ff14bfd83fef2fe83fef2feddca6ffe70fe83feca3d03febcfebcfe63fedbbfe5bbfe2d54bbbec63febbbb4b4bd0ebb33bafed151ff4fe150f5bafe03fe3d3dec163fddeca3fe15ffec12feec6ffed70fe4b14fff2fea2fe570fef2fe4bdd93feddd0eddec4becec6ffe4b4b30e03fed4b4b3ffe30e4bd70fe34b33ffe33d03fe11fe03fe34b0e3dbbbb1e31ed11fecaf1fef1fe]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 108 = stop_d_4.length := by decide +kernel
def stop_d_5_0 := dS 1501 [0x8733866e868087016a1d68083066730ba166c0da9087306a90873b816a908733866e8a9087016e0d08733866e808738566fc68083156d9680801566830ba15668083b81566808338566e868080156a908734386c0d98087366e8980871669868083166fc0873166c0d087369660873c5d166e80876916668083691660858b8156608583856508584b8156c0d0875806608758b8166087583865d908701666808580166087584386698085816598085841660858193855085841938560879a3386698089a3166089a3193856980825816629085801665b3924785628c078550828c78550828c0785608738c385ca08733866ca085843856ca0858016641dd6d2301641d238c016087b4785584d083438096ec087338096087319380960875843809698085841096a80873380960873380966085843850962a2d0785541d9a34016a841d2301641d230166082a2d7855f8084785580d3924785680d39734386082478504d6087343804d613d082478563924ac785613d3923438639734ac386db24ac785624095d7856c8d9687016c875838066c844d758066c89858016624f7d7855207801d65234389bd56289078566289e7d05667489078567489e7d0567389380667365d89066687389016a1d7389066730d5d1667588901660858489156200cd565248900cd5698739b166739b691667589b0166985849b1569858880166,0x7582b016675850d16575850d0166b1d580165682583806644d6825806674d68258066da25801666861d580166c0d9825806698258b8166d998201663b98580166985801614d6fc258016621904c55241904c56082780c5508283d4785659083f1d566590872db8156e8a9238056e8a90823856a9080b33856590833856608783d343860873f1db86608772db815a1d0873b866087338b866e80873865e808738066e8a1d087066680833865680833806674d68083066c8d68083166fc68083166d9680801666830ba16698d68087306fc68087316d96808701668ffd7301668730ba16c0d68087306680873b81668]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 108) (nx := stop_x_4) (dH stop_P 341 428 [0xcdfe51fe0e05fe500505fe05fe0e5d50005fe577fe5a6fe0e05fe5004b4b0e5a6fe003dbffecefeca3cad149f6ffeca5cfed303fe90feccca00befe385fed51fedd384fe14b2e316ff35bdfe1e51e31fe97fe1a1fdddc4fedddd87fe95fed27d7e3002e355d53d20e7ec4bdc4fe0ebbd2e4bbb2d12fe12fe3ebbd12febb33d12fe76febb8ffec7fed94fe12fe86fe12fec8fe312fe12fedd03fe3d0c5fed94fe3586fe0ecfbfe0b8fe146f146fdd185fd94fe586fe110decec3d12fedbbbffed4b4b3147ff9feec183f0d12fedd0d00ddc4fedd0dec4bfed4b55ec146f0511decec3d34bfe4bfeecd3befe12fe4b85fe85fe312fe384fe5512fe5386fe4bd12fe5303fe03fe4bfe4b4b2e3d4b4b75fe35befe0d5384fe0d4b4b0e3d4b4bbffe2e375fe34b85fe0d384fe03fed03fed0ad1e3d3e3d4b4bddd55434ebb42ebb83fe55d0ebb1e31ebbd5bbbb4e3dd75fe75fedd5331e9a1e2addddddd6e5d533552a2a3eaa93fe4d4bbbb474fe2a2adbb63fe434463fe92fe4dd42a2a5a5adca145fca51fe0e3cebeb0e3c446eeb0e42fe0ebbb8fef1fe82fef1fe70fe82fe70fed2d62fed51fe52e3c2e4b3ffe0e50ed]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 := dS 609 [0xf8b9d407856f823b2d0c56a0d23b2d566f823b2d56622b07856622b0ebd56620a3e565f85b24785673d47d016559733806659a1d73066597306bd665973f1d06659772db801673382b06673fad2b066a1d732b06653d7350d1667350ddbd166bcdb1d3016653db1d3016669db1d016568da233866682d1e0166682338a5d668ed6820166d968238066d974d682066d9da20166d9fc201661edd9682066eed687301668761d02e016d968761d0165968730163b687338063b74d68730668732b016da72338663bd9687016d9a1d682066e868761d016d9761d0166596830156da233856659987316698732b166987350d16698b1d3016653d730166597369166732b69166730dbd1667350d69166b1d306916668230c5d166823b869163b683069165975801663b758380663b44d758066]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 108) (nx := stop_x_4) (dH stop_P 426 138 [0x35cfe5cfe89fed3fed1bbf2eeb2e4b41e06a6a00b9fe05feb9fe05fe1e6ada8fed7d0d2d88fe2525521baf250e05fe1e5d00e4b00d8ffe8ffeda7fe14dfcad8ffe4476fea7feca3dca91fe6ffed03fe3c8fe13ca6ffed14cf62fe2e098fedd14bf2dcffe62fe3ddcefe2147f0dca91fe30e0ca05fe003d2cdfe77fe2525a6fe98fecffe02525586fe1d62fed1dca14afca]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 211 = stop_d_5.length := by decide +kernel
def stop_d_6_0 := dS 1560 [0x17ca39238c0173941d234017caa83923017ca392301678a0834bb157087b343856725840109784d08340109784d087340179808734109708734691097ec0873010970873190109708758401097a8087301097087301096784d083401570858401509723a2d380560820e2301577fd08230157db234181097db9a34010978adb3401097db38b40109741d23401641d23401097a8db2301097db2301096741d2340157a898082315798082315678a9808341570823a2d3856a8082a3d0157082a3d015672a3d4015097f808343856a8f80830157f808301567f82340109780d08584015780d39234385780d397340170823438504d7087340104d708735d4015739235d4015713d08234385708584ac015739234ac385713d3923401739734ac017db234ac38572a3d4ac015723438095d57c86873016c898730167c873069167c87580166c8985840157c80858401572485d0785623438f7d5624078501d62338001d66725840101d723409bd15746d240785623893805672365d890567734893805773465d8905773890166a1d734890577340d5d15775848901572340d5d15725848901570873489157f82eb401572eb380566982eb40157087eb40157392eb40157db2eb401572eb489380572eb465d8905739d7349b017739b0166987349b15798738801677349b69157738806916775849b015775888016698584880157,0x6808730166808730167a908730167e0d087301670873b81567e80870156768083015668083015676808734017a90873401708734b8157e80874015798087316698087341670873691660873469167a808580156085801566085840156708758016608758401679808584156ec0858015608581901560858419015779a301660879a3016798089a34157089a319015798087231670872369167ec9808231579808231915708231969157a80825801570825801567087258016798082584157ec0825801570825819015729087301672908584015779a2301675b392343857291c39234072939234070d7238c3805608238c385608238c3805708738c016ca08730167ca085840157ca39d6d23]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 211) (nx := stop_x_5) (dH stop_P 341 750 [0x3d0a0ad33d0a0ad2e3d0e387fe1e33e01fafe33dccfe55fe0033d3d0e3a5fe339a0a0a1e9a334e03fe550e30e55fe33d52e31e4bd1e1331e11e014e311d03194f13d344dc9febe576fe301655c9fe76fe16d5e576fe15335d551d42024e3cd54ebb42e12fed52ebbfbfe0e51ebb0e533d1e3d0a0a6e06e3001e1dfafe15dd5188f187fdd5c3fec2fe1e3d0a32e0a0e31e2ad1dfe1a5fe69fe69fedddddd1dfed3e0ad50ebb5531ffef6fe0e2a1ffed5c3fe3c2fe5dd0e53554a1e5d5bb0e5bbbb0e53355331e5d5dc2a2a5e65fe2e503fe03fe15fe74fe6a6adc0fe45cfed047d54bffe2a2ad9a06a0e16a07d85fe434403fe85fed84fe4d0d0d8c8c2a2ad2db001e04fe2dbd2e0a3fe0e004fe04fe5583fe2fa0dfe22fe02fa22fe0400ccd00dcc00e04fe83fe04fe5e093fe2e00eccd51fe9a9a15fe74fe0eaa0e3c9a9a2e31e3cdbdb5dbdb3c3c6e51e21e2abcfe2a12ff22442b2b9aebeb11fe4eb4ebebdeb2adbdb4eebbbfe0e3cebdbdb2e42fe0eeb2edb1e25e2bdeb2b0e20e42fe0e70d43e511fe11fe30e9a3e3fa1e12fe22da4fe22d161fa4fed2161fd0e2d0e2d4e0d15ff222fea2fe093feddd51fe24cc574fe050d225e2bd3e4b29a9a06a0e15a09afbfb005a2292fe22d503e20efa8e0eafa2f3fe82fe5a5a070fef3fe62fe5d3ffe2555a582fe2555ad570fe62fe55fe00cc50e0d004b4b00e53ffe51e5add,0x33dbdb8e30033d0a0add300ddd0a0addd3d7fdfea6fe096fe1e170a0a78fe97fe55fe55feddddd0e0d0053d0fefcfe1e1d98fe0e131fe31fe33dbdb4e30eea8ffe8ffe0a0add33cfed8ffe0a0addd31e1031fedb1e0d0501a0f119a011aaaad0ad0e3d2e387fe0e3194f3d33fafa2e300ccfefad0a0ad33fa0a0ad2e3d4e355fa334e03fe5532e03fe4bfe0a0ad1e3d0e31fe4e3fafe30015fe0a0ad0e03fe]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 1523 [0x8230167d9682016668da723017fc68723017d9687201668761d301668723b8017e868720163b6873016da7230167d96872016768761d3016759730156768da230157fc68230157d968201566823b801576823380567e8682015674d68230567da2301567d968201567d96872401773c2d0166ded89d3401579823b81567e898201567fc2301567e89824015798723b8167e8987201673b98730167987301614d79868230167fc72301677230c5d167723b869167e8720691673b73069167730691614d768230691675973190157982381d191572381d196915759734015723481d69157258b801567ea2580166d92015662584b801577258b80167d97201663b758016675801614d668258016620ad584015798258016698258401671c25819056258193805625881d19015744d2581905625819034e5625841938057258481d015744d25841905773bb01662998230167292580166a84a5801564a58015664a7580166ec4a5801564a58190156730cbd1662c1d340184e72ac1d3401570823380c5608283d34385759083b81567083093e1567a923b80157e8a920156a90823b8157e8a90820157a9080b3015759e0d301567a9e0d2301575908301567080b343856080b3438057a923438057a9082343857a8083028d157083028d156708783d3401708d9d3015642d08731660873b81660873b80167e80870166680830166,0x1cf8230567f8272d01567f8230174e67f823070d567e82c3d0156e8a0d201567f4de820156f8e820156723382b056723fad2b0567207d3805660b23c3d0157a0d0b30156799d2301567f4d0b230157f80b30156759234380575923406bd5759234f1d057f8e8240157e82438b8057e824f1db8057a0d0b340157f80b340157f85b234385773d3016573d47d4015673d247d4015766d2407856a851d2333e157a851d61d30157a8da23015751d61d34015723f0de2e05622adb7d015624bb078562477d07856a9d730166597301665973b80167732b01667350d1657350d0166b1d30165b1d73016668da230167c8d6823016768230a5d167fc6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 211) (nx := stop_x_5) (dH stop_P 451 1038 [0xe1b8fe520ecec3cfe3fffe3322510a1feec11eecfefe02fe1ea1feec0cfe3eec0e10e25d0fed03302eeac2ec11e098fe2e7ec5e11e0cfeaeacd33442b2bcaa1fe137f0e11e05fecaca3316df136f0e03e20efa8e08e377ca3774429a3dacfe1188fe24b4b1abfed9fe2fad0dfe22fe0ddd8fe0d253fdfeabfe0dfe3212fe12fe11378feaafe251025310cdfe9bfe31d1eff24b4b177fe2fadffea2fe0d40d25ddd2acdd01a6fe0401000e14bfe4bfe53fcfe1e10e31fe2e3112e31e11e31fe0e4b4bfe4bfe04ecacc551a0fcc5319efd0acfeaafe30e05fe4b0e097fe00e02feabfe02fe1101e4b0e00e05fed00d05fe05fe0e04fed9fe04fe3e0d0e0cccc6e0d0d05fe51e04b4bd5500e5d8fe5000e05fed2e10fed3e05fe96fe3305feddaafe1e0cacad0e05a5ad0a0ad33d2e3dd3387fe3c9fe3d5e313ccfe83fe3ffe5a1e31e4b3e0ad1e4bcbfe352e30e4bcc0e30ecc2e3dcafe010e0a6e16e325330eb7fe5004b4b0e076fe1e1516e3552e51fe02e0a003e4b3000a0a4b4b0e302e31e030e52e31e50e51fe4e32e01e31e0ea01e52e304042ebbd53b335e4bfed79feddfa0e7d00111e0d2fedd1fe0d00d005ee2ffe5e6bfedbfad33fafa4e38e02e31e103fafa4e31e03377fafad00d4e0d3fed778fecdfe019efd2fe5e01137d70a30e03e7d7d01bafd788fe77fed1fe3e0113e097fe0e03e7d7d7e0337dddd03cfed,0x323033010e3b0e22e31fe02fe010e6a3e102fe022d219f22d218f225e2bd3e4b031e03002e56fe21e56fe5e5afe00d48e04e403ee042e24e6a21ff001e6ad1b9feb9feb7feb9feb7fe0e6a0e109a64fe64fe003e511fe9a9a0e33b3ebb06e6efe0e26e3c15fe15fe4ebb330e2142f9e03e511fe9a9a2a2a0e50e3c42bbe59a9aeb5332eeb7e500e0a2e04e3001e30e7d2e0205fd77bfe1f5f0adfe00d71e17dd002e2d0e2d4e0202fd28afe1f4f22fea2fe01eaf9e21efa00ee0ea0fa2e2d5d50e01e9f007e21efa0e2fa8e0eafa21f8f51f2f51f6f1f3f01e8f9e21efade03e20efa55d5d0d1e00e252e050efa2e21f7f51f1f51e01e7f05003e51f6f1e5dac20d03cfee0fe6efed6fe49bfeac2202acdd003cfe41c5f20af140f3213cf13cf00e05fed2e01c4f02fe02fe05feddd0e0cfe000e10fe05fed0cfe0e0b8feb8fe70ecec1bff3d5fe37590fe09bfe91feecec89fe02fe91fe91fe02fe91feec206fec001eec2e0f0fedb90fe90fedbf0fed1bff90fed1e04fe00f0fedbd90fe2e075d3fed01eff9bfe337ecec1baf02fe02fe117ec1fef4e06e10fe2d000e04fedffe04fe04fe2d200f2e0d0e0ea055d3dafe55204b4b17fe091feecdecd05fe105fe4b1fdf00e10fef0fedbd90fe0013cf201e2f2213bfd001fcf0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 291 [0x2487d078567b24078567b234f2e56ccd09d234157f82407856f8251e401571cf822d23057f822d23070d575cdf82300c571cf82300c57f82300c70d57f815d300c157f815d3401571c22d230b5d5722d230b5d70d57257d407856e6d2407856a81cf823057a8f823070d57217d380566d8d23c3d015799d23c3d0157d8d2301567c0da0d23056700e2301567c0df8230567]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 211) (nx := stop_x_5) (dH stop_P 548 130 [0x4e39a9aeb5e35ebb5e394fe31dfe3c3c0e311fe11fe9a9a31dfe1dfe2e342b2b0eeb1e50e22e51e21e5220fdc0e5d55c1fe2a3e59a9a11fe3edc552b2b433d002eeb3e39a9a0e2a2e42a2a332a1e50ebb3e59a9aeb5332a3ebb226e2bfbfb3e4b42131fe04fe04feebeb2b2bca5cfe0d04fe04feebeb2b2bca5cfe0d]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 326 = stop_d_6.length := by decide +kernel
def stop_d_7_0 := dS 1634 [0x97723401097a808230150908082301509608089a3401509086c08340150908290823401090808734010970873401509080872340109083923401509081cdb23405798234015723a2d01562a3d40156f82340157a8db082301508db0823015608db23401097db234015090898082341570823a2d0157082a3d40157f808340157f8082340150880d087340150880d39234015080823482e015080823401504d0808235d4015713d082340150808234b2e0150808734ac0150839234ac01508db234ac01508c8a0d23401508add2340157f8c823401508234095d15723499095d1508c8730166c89873401508c87340691508c875840157c89823401508c825840157c872584015085ac873401508c8234018d1508c80873401508c83923401508c8db2340150823485d380570823485d015083b234380572342b0157207d40156234f7d0157234380501d7230101d6672340101d75a23401501d080823401501d0846d2343805723442e0157291e401569dd23489015082389015676c34890157734890157723489015085a23489157082348915780d23438057235d401562eb49901572eb0156672eb40157082eb401572eb489015723492e01571dd234015723423e01579c2349b1572349b9915739d2349b015082319015668d23016623cad0166239b015677349b0157738801669873488015087348806915087584880157,0x834028d15729a8082301508290823016729082301560852d08734017a80873015708730166087301567087340167087340156085b087340150898087341570873469157ec087301570873190157087341901508085840156087584015779a3401570879a3401508a8087230150808723016708723015608980872341508087234691508ec08723015080823190157087231901508082584015708725840150829087340150879a23401508ea392340175b39234015082939234017238c0156a8390823015083908230156082939082340108390873401739087234010839d6d08230150808238c01573908238c01508234bb01577b2340157caa8082301508ca0823015608ca6c083401508ca0873401508ca39234017ca392340150808234bb157087b340157087b2340150823499010]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 326) (nx := stop_x_6) (dH stop_P 341 2113 [0x7fe04fe41159efe3161f615a14baba119a51ffe3a3fe14fe14fe2cfe2cfe5e0a5e3cdbdb2dbdb2e3cd51e37e5eaea0e811618ee07fe112a2a6e242a2a01ee13e07e23eca21ee01e2c0fe2a2a00eebabe104042242422d22a1edb20edb4e2bffe24e42feddb42fe1edb4240e22edb0bee2d20eee17a1be020edb3e0113e0dbbaba2e1d11dbdb04d114ebbaba1db403cfe3cfe81145a13e0ad53773e845527fe27fe5545fe45fe229330e9a1e71e86e242e0a02ee07e23eca21ee015cfe5cfe5422412e2dae20c0cdbe1f5fe14e0261fe0e261fe8e14e02d0e2d1e1d5e100d222fed22fe11d24a0075fe22fe22fe4222fe22fed4411d771e404e6a2e72a2a773a2a2a0daf3e0d2a2a4e00e2a0e0441aee06fe7e23eca21ee06a13eaa5e20e0d9f7e100d0a3fe08ee2d219ee029a113e010e0a4fe15e9a2e2d6a6aa3fe0e0d8f5e11e9a0e1770e9ada3e0d06a3e0d11d3e70eda2e03eaa2d6e29a9ad03ee15e044ce29e6a5e5251e11e5ce21e14fe1e11e5112a2aceba6e14e53e11e54a440e2441e11e9a2e55e11e53e13e52a2a93fe0e14131ee9b9e21efa0dee001ee12e04e19e20efa9e219ee07e20efa9e2de174fe14e01e20e4ad4e174fe7e10e4a263fef3fe5a5a17fe1170fe9e20eedfece2d05ee1ea1edfe2e292fe582fe55a5a1e162fe11dd0dfe3ffe24a4a5a24a4a5add415fe3e5d11d1e19a9a1e5d0e50e4afe1e1,0xcfe1cfe2a60e2a5882a2a5a113e8442a0e22a6a6a33aaaa0e3ab0e2a333dfe3dfe2a2a1e44fe13ee4c9e2d0e221ee0beaa1e67eca15ee9a0fee2c5595fe48ccbfe6a193fc7fe1d58887fed1afe7cafe0c9fec6fe10e2a1ffe1ffed8ddddd6e2ac5fe2a5dd88d3cbaba1176fedd2a1ffe88d9c62a2a880e2a3a2a2a9a9a2a002a2a1e9c77d2a2a42e0882a2a1e06112e2a6e00e32a2a0e9add1e9a8852eaa62ad4e2aca2ac4fe2a3eaa2a2ad2a2add2a1ffe1ffeab62e2a4450eab9a9a61eab1e5d0e5abab0e2f0d18af0e18188f4a29fe75fe3187f44dd41159efe394fe5a5400e82a2a40fe40fe5a5ad4004d6110e2a5a1770e9ada3e0d02eaad114e2a0eda2e03eaad0f8fe115a481e2cfe1540615a5a2cfe2cfe0e1f0e0da5fe0e1dd6d4114411d425a411d0e527fe27feaa3e43e142e10e41e25e40e16e6a535fe2cbafe0e50e14fe6e2d3e10e46fe7e10e04fe0e46fe55146fe46fe19e21eb3fe00ee1d1b3fe2e2f6fe04fec3fe04fe0e1c2fede1f5fece12e1bd86fe24a0dfe22fe124ad22fe140def0dff11d110dff0def1e04fed04fe4afe4afe7e1bcfe4e10e4afe23c3c2a67fe3163f488164fe9a119a9a110c1fe005e10e9a2e64fe167f880e10e5a4eca01e9a64fe64fe116173f519fe5a9a5a5a4afe4afe4a0404fe3c3c0e217fe17fe4104fe04fe45cfe5cfe15a33aa4a0d04fe0e10a0a29fe75fe33a4fe0e1,0xa0e5a5e1aaaa330e1eefed052fe08427fed44d9aa81abab81edb8ccbfe6a6a1c8f614116003e70efa3e08e784e0eafa71cdfa9fe0d6fe099fe5e72e01e3189fe6fafa99fe00ea1afe7cafe8a01c7f61166116d1dfe1dfe1ffe9afe1caf0f1f1c5f1e50e1cfe5d1cfe1cfe427fe2a41c9f9aa0e61edb8cd6a6a1c4f65a45a5a600770efa42e088083e061161e76e00e32efa7dd401c3f616116aaaa0e9add2e9ad5fe9a84e9a80e9ac1fe9a55fe0e9a331163e9a5a115a3eaa5d0e9a15fedaadd0d5fe61aff61aa65dd6115088d0e1cfe4baba11aa118e32a88d414141d55d60e10e52a2a1e59e2d0e227ee0581b3f0e811a1f581b2f6fcfe881501582a2a880eff5ae35518afa5fe1e81b9f08852fe52fe8550e2a00e1cfe58d2fe0e85a077d7d4ae0d80083e061161e76e00e358a7fe648810e26e5ae16e57e31e12e1dfe224e0a7e10eef1b3f15880edf1b8f1b2f15881dfe15cdfe0ecfdd81152fe540e2a1ffedd558897fed2a5dd85a11ccfe2e51ffe9a9a3e5d1e50e2a2eab2a2ad2a03ee30e2a112a2a0e9c1dfe9c9c479c9c8103e2a12a2e5a4e1c5fe2a269fe1e1880e21cfe1cfe52fe2e19c69fe22a2a5a11d110eaf8478fe6195fe0e9f08acefe6187fe0e8f052fe8119ff0e7f18452fe0e6f62a2a52fe2a2a0e5f0e5f0e69fe001e52fedd69fe0e5fdddd52fed88221cfe1cfe1152fe52fe1169fedddd81169fe1,0x1e2dfe2e4add8dfe8dfe1e9a881e0551055884413e70efa6e01bfe0e06e73e01bfe1bfe00550ffe0ffe99fe6151599fe6110e5888a8a1770fbf7ae3001e10ffe0ffe2e8d0880faf5ce31daf2e378fe5540e140ffe0ffe17fed80e17fe6afe2e0ffed800dd0e6afe3e0ffed00ee2afeddd0ffe2e6afed9fe88aafe880e2afe1d7f33d1e0d0e0ffe1efa0e2afe3311b8f79fe1d0f817fe17fe6afe3e0ad3e80e0ffed6e3dd8e81d9f33118111b8f11cefe80040e18a3e70e0ffe4e78817fe8e0d0ffe7d8fe1dbf17fe0055fe55fe1d6fd2e017fe3e017fe1129fe0a0ad0ffe017fe17fed33cfe7afe4e10f7f0aa10e41188d8d7e31d5f0e398fe81cff884a4a2e31a1a884a1e0ad8d4e327fe27fe4e0aaaaa0e3cffe5544880f6f5ce3d7fe2e31aaf5540e5a4880ffe0ffe17fe80e17fe880f4f1e0a0ffe809e317fe0e81d3f2e388fe1e080e11cef0f4f1e017fe1d2f2e18eaa2e9ffe0a0ad55fedd80aeeaa331b7f77fe80eaa1e9a55fefbfef9fe55fe1eaa889ffe1e0ad8d3e3aa0a0a65fe65fe0e0ad88aaaa0e8d55fe88dd4e3fdfe5511881b7faa8aa2e8d110e30e11a1a11880eeefe224e0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 1525 [0x157734c2d01577301f2d6689d340156a898230157982301567982340156089872301679872340160872306916772340691608ec98230157fcd231901572381d19015723481d015772381d190150898231901572319069157723481d01508982341901508234190691508ea25840157a82580156258015662584015675b25840157725801667258401675b72584015089825840157ec2580156258190156258419015729730166734bb015729723016729982340150829258401574a7b340157f84a340157a8ea4a2301508ea4a23015608a84a7301574a7301664a7301567ec4a7301574a731901574a58401564a758401577340cbd157ea2c1d340171c2c1d340572c1d301662c1d3484015082c1d34070d5723c2e0156234990158d7230158d665a23b815675ae8201567230abd15675a234b81572340abd15729a85a2301508295a230167295a230156085a234bb1575a72301675a982341575a2319015723004e15629234018d177234012cd723014e15678d230166230bbd166082300c15708283d3401508a8ea082301508a80823990150842d082315670823b815670823b8015608ea0823015608082399015608e808201567a6d08301567080b301567a92301567a90823015608e0d2301567e0d082301560808234b8157e808240157080b340157a92340157a90823401508e0d2340157a86c08301576c08301567,0x22adf0d0156234b7d015779d2401562942d2301672923b8016729e82016629a6d30166290b30166299c23016729239901671c234bb05723438bb057a823bb015723bb015675c234bb057234bb070d57234bb0c3e15086c34bb01578a234bb015082923bb0167292302bd16723477d380571c234c2d057234c2d070d5723443e01573dd2340157a823c2d015723c2d015672a0e3401574fd23401572d9d3015642d7230167723b80167e87201663b7301667301614d66823016668723016687230167723b8015608ea723016772301603d7e87201567682301566823015676872340177234b801508e87240157720ad3401508c9d73401570fd234]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 326) (nx := stop_x_6) (dH stop_P 500 2733 [0xe01bfe1bfe1e00efa2e74e01bfe0055886151586115520e51611e51edc1e5abab5ab2a2a3e70efa7e08804e8081e00efa0e74e30e2afe2e83e30e1dfe0e9a2e82a0e877fa0e0a4e03e80efa2e78e08de17e8a1dee0ab0e5060dcdc1e53e8000e30e17e801ee17e8a1fee07e8a0bee001ee100ee03e6be8a11ee02e8a2e042e7d2a2a3e0882a2a1e06112e2a6e00e3d1f1f1109f610e8eaea15c7feea6101168a447e01eff80e01e14408afafa0e8a2e04000fff0fff008a8a770eeffe0107f107f7e0dffeddfe00d1e01fdf0e0112e00e8a7effe7fa107fadfe8a8a1f8f01fff2e0106f8810e8001548c6fe0610116dada3e70e105f1e0defedcfe0057fe001fef01fcf2e002fe1102fe3e757fe57fe9e03cfe3cfe3e70efa3e01e11e00ffe0ffe2e040e0d017fe17fe3e70e2ffe7e00ffe0ffe0041e01fbf0e0110041e040fe40fe102f2e7d76bfed8e08afe61161e79e0102fd6bfedd1e8f08afe0e0412cfe2cfe0e7100f4e08afe61161e74e0d100f1e7fd00d1773a2a2a0fff02a5e0acfe2a2a1e0110e00e2a0e044770e9ada00abfe00eaa02fe1102fe3e70eda2e0beaa77d7d17fe2e01a1a043e0110017fe0e041e07d40fe1e740fe5e060e40fe5e740fe40feae0d1e1f040fe1e0412a2a2cfe0e00e40fe4e2a2cfe2cfe7e02a88dbdb4e3003e31f3f880e3cfedbfe80e3cfe3e70efa3e01e1009bfe000ffe3e31f2f0,0x5e31d5f81c5f86fe3ffe2e819fe0e0a9a2e0a005a2e39a9a88185e6cccc01eeca5e5208f588d7fe1c4f1eca2e604eeca6e0ad0a0ad51e60e1cccc5088d1e6d53dcc2e34afe0e9b5e5207f0881d3f1c3f1e0119b9bccd04ecc088d0e12ecc0884afe00dcc5a5a0e4afe00301d2f5e09e20e10ff200ee1de69e1e2fe5e11e01e83e1d1e1be30e250e07e78899fe1e0ea060efa2e2e1fe1bfe1bfe61e020cf062e02e5882e1d23c3c55449c9c15fe0e5d119a9a2e5d5fe114e5882e10e9a02ee32a2a1182a2a0e5dcdc60e2a2eaa0e54610e81608810e81609e3e0fe2e30e52e00e22fe9e71efa00ee0ea0fa0e73e0a0e0209f9e00ffe3e0206f0022fe22fe08e0a5e0ea06e820af333e0155880e59e3208f2e32e51e00e22fe1e80e05e300e5207f2e30e055aeaa55d51fed055eaa05ee9a2eaa7e9a1e8d504e9a15fe15fe4e0ad51fe55d04e3511555e8d50e0332e54e87e30e2a0e8001e80e73e84480e23e34e4a4e15fe40e0a9e71efa00ee09e60aee06d4baba04114d074e30e01e0a2e11fe0e23e35a5a3ce07e20efa0e221ee00e2a552e2a2e11e509ee21efa0fee1be04400e6b770e6b03b3b7e01e18a1e78a6a6a3e710df757fe1e057fe57fe7e002fe1157fefcfc57fe5e757fe1e044001e48a8a1e71e6b1e8a2e03b3bde08a8a771e48a8a6e01142e72a2a1e41e78e4004e8ace04400dbdb63c3c200e51613e70efa7,0x88d5e14e3cbfe2e820e0a445e300168e0dfe8efe0a0ad3e8d2e3e1fe88cafe800d03e82e8efefafa5e30011ffe0a0a2a0dfed33002a77440048efe0a0ad88d0e3dd88d9fe81cdfd6e8218f33e1fe8800d870e0afafa5e30088110e8d8fef6fe92fe0dfe217f2fa80022fe22fe1115f0a0a00d870e0afa0e0ad1e8d4e3dd0808879fe889fe88aafe8a9fed8e81bfe6212fe12fe8822fe22fe11dbfc3fe82fe44e39afe2e8ba0e0a445e30010e66e0dfe881e15e3fa0a0a5e285e02114f0e189e2889e02a2a9e20e2a0e2cfe01ee061d0114f2226f225f2cfe5a61b60214f4e8d0e31caf2e820e0afa2e0a005a2e30012e820e0afa7e0a0881b8d4e30881810e81c9f6100d02a1ffe1ffe223f445a2cfe2cfe00210f82a2fa8005a5a005a23c3c445a4d0885a5a5e8221f11aeaa2e12e30015e6cccc01eeca5e5e0fe5881daf1c8f1eca606eeca58fe1e2bfe3e0a00d6d1e658fe58fe1e2bfedca0e6c332e6c2bfe1e58fe2e32e020cf113e2bfe20af0881d9f1c7f1e4b1ecc2eca0a0a00d16ccca0e06eca0881eca1e6c6eca4e07afe1e0aaaa1180e03eaa1e13eca2eaa2e058fe1e2bfe0a0a00d58fe58fe1e2bfed4b1e6c2bfe0e58fecc2e30d0d001e5209f0881d7fd6fe4b4b6c6cd5e6218f2e60e020cf6600cc2bfe02ecc088cc002bfecccc0032e01d6f0c2fe0062fe1e00e6217f6caca2e61e10aacccc1e160d03e8d6d,0xe70eb4fece7defe00249f0b4fe2e7232f02fee3fe02fe1104ee021df1e09e21eb5fe00ee0248f0b5fe2e2231f04fe22af04fe0e021cf8e0d8e01b1b05ee0d0d4e21efa05ee0d0d00ea0fa2e2230f5229f50e021bf009e71eac0fee01ebf2e02e6cfe1eacdddd0d4e0cfe3e06cfe6cfe1edb7e10fe5eea1eaf2eeade6ea666cfe6cfe1edbd88d0d1e10fed2eea0e06cfe02eac0a0a00d7acd01e10fe2e0d00ea1e01e9f0eac2e722ff6228f61e021af061e11e71eacd8822ef021df0d1e01b1bd2e0116115cfe5cfe5311ddfed0240f09fe2237f8a235f8a8a60222f1e1883e18814e8221f337e24e30088110e81e171e2fa0e20e0a11885e10101179fe189fe111e814e8114e202fe02fe1102fe2b4fe0e0112e0dcfe23ef00e02fefcfc02fe2e2236f57fe57fe02feae1220f02fe2e05e659fe59fe1edbbe0cfe66beeadbfe4eea5e59fe1edbd88d0d2e0cfe2eea0e59fe1e2db3e2800d61162dd01e0cfe6e01e11e0113e0dafe66ae7fafadd44235f0220f0d8e17db2e788117f4e01e2f017df02eea0e61e01e6117db4e6d0117f2e022500acfe224f041ffe1ffe42a44640021ff29a110e002fe02fe0e0abfe03e9a2e2234f6a6a02fe0e5a4e18e9a3e061142400219f01e80e06e31e0aaaa0e30e1884e11e80e00e39e243e0a0e01e0dfe5e01e20e4a3e1239f3e1de307ee0d0e21efa04ee060001ee67e21e4a0fee16e5,0x7e20e11fe00ee2d17ee02a2a5e21e61fe1e12a2a008802ee07e23eca26ee02e1bfe6e01bfefafa1bfe2e27e01e102e1001bfe1e2b6fe1bfe1bfe1e21eb6fe0e0123f123fde05e1019e20e122fce70eee103e19e21efa0aee003ee1255f0119e20e121f20aee00dee11bfe1bfe4e16fa552e22e12e5111bfe1bfe1e50e2512e59e11e50e155110e5be20edc0e3ab2a0eab4e2adcdc2e51e2a4e50e24243edcd5dc5e50e26e54e16e58e1551e250e10e56e2de1e2fe5e500ee15e54e2a2210edc00ee24edc9a1ffe1e1dc1ffedcdc3300e1ffe1e85e17e3fffe0edc330e255e29e13e50e11e50e1e2fe558e2fafa0e1bfe9e13e511550e1bfe0e54e244aeebd52e2b7e5de22e15fe0e35e4a4e15fe1e20e11fe01ee21e11fe9a2e8dfe0e9a1e13e00e26e5de13e60e21e58e29e11e61e20edb5e29e13eea7e17e20efa9e2de0239f14e05e39e0a1e15e36e19e37e21dfe1dfe3e0ace15e6771efabe066de0669e09bfebe02e85e01eff8004e81108fa0a0a0e75e3d080e03e80081e7a0fe881e71ea0fe0e0120f120f9e0dffeadfe00dd3e024afa0fe7233f22cf22ef6e4fe6021ef119]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 996 [0x7dda0d2340150823487d380571c7b2340577b234380575c7b2340577b234070d578a7b234015082fd7b2340577b234024e5709d23415615d239900c150815d2349901508f823438057caf8234015087cdf823401508eaf823401508f822d230157f82300c157f823400c150822d230b5d1572357d4380578dd2340157e6d23438057a8a0d230157a87b230157a8b6d30156a89a30156a89a230157a8f8230157a9d2301567217d01566aed2015663fd30156690e3015665923015675923b8015608e0d23b801560823c3d015623c3d01567a0d23015677b2301567b6d3015669a3015669a23015672399b8015608f4d230156f4d2301567f8230156742de8201567e82b8015679ce8201567e829901567acde82015677ede820156710e2301567232b01567207d015662dd2315662350d15662350d015679ed2015669c0b230156080b239901560823b800c15759234015759234b801508a0d234015608f8234015608e824990157e824b801579c0b234015080b23499015080b23438057f85b2340150806d23438057217d4015623013cd6673d34015673d234015766d2343805780e23401572300c15688d2301666c9a3401571c51d234057a851d230157a851d2340150851d230156751d234070d571c23f0d0564cd23f0d056ecd23f0d015723b7df0d015723f0d070d5679d2f0d0156]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 326) (nx := stop_x_6) (dH stop_P 607 1342 [0x10e02fefcfc3b4e2d003b5e13b1e2126fd10e02fe4e202fe02fed002febe13b3b3e0125f2e2b0eca5c5cca1e1fccaca3e2b4e4b110e2b2e4b5c5c2eca000e3b1e12e2bfccaca04e4b0ea3e70efabe061161e77e06e2dae2fafadbe0258f14e008ee2d219ee0ae10dee009ee3b06ee21efa0eee0257f1be0de21efa9e21efa01ee0256f16e006ee21efa19ee0116dfa2d0d006d1d01664062e11e8a8e23e6bde07d14fe1e0224f2a2a6110e4d2e79e02a2a7d01e2a1e727fe44aa9526af65002cfe5a5a00435fe514fe26df2c5269f640045a5a00402fe02fe3eaa8eba1e102fe02fed002fe5e10e2d6e29a9ad2e157fe57fe0e5a04ee01fababa0d02cfe0065a0d0044661cee00fed04401cee01fe7e23eca23ee004ee18e40cee0267f1be001ee4d11ee140e24e45e1d111e405e15e49e00e41e25e44e00e9ad0e13e0ad43774e0a0efe0efe2e2b2e71e80e03e32e04a4a0a0a224e0a0e5a4e09a9a330e133ee8b8e04e8a0bee001ee17e01e83e1881e07e0a0e5a8e11e80e9a2e83e71e33e4a4e15fe1e8dbdb2e306e0a3e31eea00d8dead881db040042a8d02a881061e01e80efabe05e0a7e01e311fe11fe0e31e11fe1e9a1e32e1ffe6e06e9a3e2de2b0bee74a01ee2b05ee10bee7d01ee2b883e1885e01e14a0a0a5e285e0261fe2e187e21e61fe00881e025efbe07e20e11fe0e206ee2b9a9a0dee07e20e9a0e224ee0,0x355c5fe880e535fe2cde5fe4558800ababd55d662a2a6614fe7e54411caca0e31e14fe66d51bfe1bfed55d0e5d2a2a6e50041001131fe50e335fe55d14fe14fe0e46fe0045e5d54552a5dca550e31e2a003e46fe3e0a4e48eebd43e32a2a882a9e340a0a6e77e5a22e5d512df550e73e5442a6e12fe9a9a0e31e6a660e6a6e55e6a0e64e48e3dbdb0a0a224e0a01ee107ee6a9eea08ee1be401ee15e408ee1443e15e45e15e4de1d55d0e5c7fe6e54411caca00e64e14fe4400e6b5e025bf8044e061161e77e3b08ee2d21bee01e106ee6b19ee01e106ee6b19ee001ee18e8a19ee014fe14fe0e756fe5e025af244f001f8f0e0881160e56fe2e76e07bfe756fe12bf259f201f07bfe6b2e7100f12af7bfe01fff003e68e8a4e6dfe1e6b05ee3b1e65e6b5d5d1e3b0e6dfe17e6b15e8a2e5b1e25e6b27cf19e3b511275f160d0273f44d2e6b27bf0e3b5274f550e60e3b5500273f606e57e3b3e11e88e11e85e1088fa0a0a224e0a7e106ee6b19ee001ee1ae8a0bee179fe2e25e3b3e11e8aae179fe189fe5e6b9e10089fe1e27e3b8a8a22541133e607ee6a5e55e6a1e601ee40e128f17e4661e427af17e6a511272f11e65e46e6ad00414fe14fed51bfe1bfed5279fd6d5d5271f5560e5c6fe5004607e50011caca0e32e10e3b10e3bae03b1e1fcfc3b2e27e01e13b3e25afe3b3b5e21e5afe7e05c7e02e12e3b102fe1e1d,0xe527fe27feaa4402ee0a2eebd42e33e73e3225e30e21e3dcdc0e0a331e248e0ad0a2e3fefe31dfe22331e1dfe2e30e1dfe27fe27fe0a0a44222e3223e3115e36e11e32e1dfe2b0e0a330e24e32e10e11fe30e23e37e14a2b2b9a1e13e3225e34222e322e32e2d26e33e243e0a0e22e32202ee100ee25e19e22e355d2cfe28ff005b5b62cfe0e5fe0044665abab0e5268f0edcd5dc1e5c8fe2a1e54eab3e52240edc0e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 395 = stop_d_7.length := by decide +kernel
def stop_d_8_0 := dS 1537 [0x477d0157234c2d01579c234015f2d0823499015f2d08ddd2340157a823015f2d723015f2d67ea723401508723401503d0852d7234017a872301577230166723015677234016772340156085b72340150872340e2d1508734015f2d79823401579872340150872340691508ec723015723190156234190157723190157723419015082584015672584015729734015729723401508ea4a234015084a2349901508a84a2301574a23015674a73401572c1d34015723401558d723472e01575a52d23401508a85a2301575a23015675a234015608295a234015085a723401508234018d1572340152cd723422e015778d23401572340bbd157a8230e3d157230e3d1567bdd2340157ea082340150808234990150852d0823401508a808230157082301567082340156085b08234015086c0834015729082340150808734015708723401508392340157390823401508ca2340157ca0823401508234015097082340150908db2340157db082340150880d0823401508234ac015708234ac015089cc823401508c82349901508c82301567c86c340157c87340157c87234015085ac823401508c8082340150823485d01573b234015723401501d746d2340157234890157c82348901508c8234053e150880d23401572eb40156c82eb401579c234880150823488990150868d2340157234cad01572349b0157238801567734880157,0x42d230156706d230156723015694e723b8015679c2301567ea230156723015603d7239901567e8201566a6d23015673b230156723015614d70b230156742d234015608234b80157234b80156089c2340156082349901560852d2301567e8240156e824015670b23401575b23499015085b230156723432e015706d23401572340153cd766d2340157cfd234015788d23401572340f3e157230e2d1567c9d2340157ea6c234015086c23401503d08a86c2301576c230156751d234015723f0d0156234f0d0157299c234015082923499015082952d23401729a823015729230166292301567292340167296c340157234bb015729234bb015082923402bd150823]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 395) (nx := stop_x_7) (dH stop_P 341 5909 [0x7a1e4770e4ada3e0d1a45e0d22d3e4a0eda5e00e6a17ef0175f00e4a2e8c16bf2a00e91e01edabafe006e6a3eda9e2dae266115e600ee7c1a10ee10e63e588d1e7c0e5a6e19e2d214ee17e09e14a2e20b2e2d0e293e27a2e1d5e0ce292e2d6e2d0e27a9e2d16ee11a2e27a27a4e2d22e7d0d5a6e19e2d0e219ee08e14a2e20b2e2d0e290e293fe0e27a2e1d5e00e244222a72fe72fe1e48fe6d1e262a2e72fe4e48fe0e20e1cd03ee1c09ee25fed022dd2e7d44d2a1e1c1e45e0248fe5e21e48fe01ee15e03e248fe2272fe72fe3e240e2440e225fe0e1f4fe2e06e24a1e401ee15e03e20e427fe27fe0e21c4245e20e6aaaaa2e09e2d214ee16e0de14a226e8c1c1e24edad5e00e2aaaa22dfbfb0e71fe1efbd7e7a1e171fe0efb2eaa3e022d2e7aaaad5e7a7e21e71fe14ee18e000ee171fe226efbd0e2aa2e25e7a21e42e56e4a3fe48e11e7b0e20e7b4a444e2d7b7b2e21e47a445e12e7b41e20e5ce2992215ff2a1e2d7b1e261e7b0e5b00ee17e7b5b5b7e20e4a2e274fe0dee11a1a2e20dee4ad0e297e27a8e11a26e1a7e20e4aae266224e663fe200ee1b93fe0eee10dee1a1e4ad422d2a0e8c3e4a6d1e262a8e4a0eda92fe0beeda0e9a6a6a9a6a6a9a9a009a9a3e01e1af3fe0aee1a06ee20e050f5e2d2ecbd2ecbdae28a0ecbd19ee082fecb00ee77e20e4a00ee2d2ecbd14ee11e4a2e2d7bd7b0e5a0e1b6e1d11,0xad0fe0909d9ddddd1cfe2dfe2dfe1cfe49fe49fe688fe26fed112a1a1f1a0f2aeb22eb1cfe1cfe5a115a0e49fe12dfe2dfe6e0ad1e44fe3e60e44fe2a2a882a01ee0afe6e5882a7bf7fe7b2cfe1e0afe0e63e44fe0b0b1e6d667a7a1e6d11e63e0afedaa1e6d662a2a44fe2a2add1e0afe880e2a7b0afe0afe662a2add4e2a2cfe2a76fe2a0e0afe0e326fe2a4a2a2a8c8c0e2ad2a2adada2a2ad02a0eda2a2adaa2a2add2a12a2a7706fe2a2ada3e0d2a2a1e0d114e2a0eda4e00e6ad0d04a772e8c16bf2a0e01edad004e6a7e20e9dfe02ee22edabe21eda14ee10aee0770e9dfe0d0d2e71eda01e1ffeae0d047e0d11d3e70e41e03eda0e6a12e43e1443e10e427fe27fe221e40e10e6aaaaa115a5a1144a444e27a446e1d004111e4d12e41e205af445e20e5bae10d0f7fe5b5b3e13a22aefeaefe222a2a991661e1dd3e190e1bbfe110e5a06ee20e059f210ee018bf1be01ace1c1fe2e108fe226e0b84fe0e18a0e13e7a167f5e07e21e4a10ee17e1a0e7c05ee116ff00ee07e20ee8fe2e2d08ee15e0e8fe2e2d04fed04fe1b1b6e1dde1bdfe01ee22e1b24a225e025e4af9fe1af8fe1a1a5e12e4a2e2d44f7fe0e1b6e1d1d0e160e2177f0e20e4a47fe47fe0e216df880e216fe0e175fe116e5a3e1b444a0e43e0d1a1a441e080c0fe00e4a27fe27fe0e7f5fe400e91e00e6aaaaa2e0d2240e4a4e77a447e04221e47a,0x1baf1d0fe84e4a3cfe1e03cfe09a9a0bc6e1a98e1aaa00d1a1a072f072f0e4a0ddd01e8cfe0e1aa9fe0ab1a1a8cfe1a1c8f61c4f0e11adf63e4a5a115a5a9a9a1abab3e4ad2fe2a7b0e97b2a400dadaaaaa0ebca9fe0afe0afe60eab997b5efe5efe15e0a0e29fe3e8bfed8d17fedddd81e29fed8817fe03eebc0e1a8bfe2e29fed8989d88d17fe8dd81ebcdaadbcbc1c3f811b9f198fecffe80e29fe1e4a17fe195fe1193f17fe1ebc9811b9f9d9d829fe29fe0e4a0ddd01ebc0e1aa9fe6e4a80e1af8fe1a17fe1ebc2e4a1e29fe4a19ff2ad0e9d2adadad0d0d40ebcaadaad01ad6699fe11b2f11aaf63e4a5a115a5a9a9a0e3669112a9d9662a2e6d1e69efe9efe1e26fe3e61e26fed8840fe00ee0bfe33d0e63e5880bfe7ba5fe7b40fe1e0bfe0e65e26fe1a0e610e67a7a1e6d11e65e0bfe90e610e62a2a9efe9efe0e26fedd1e0bfe8dd8d7b887b0bfe0bfe1b8f1b7f2a88fe662a0e26fe0e540fe87fec9fe40fe0e0bfe0e32a2a0e26fe4a4a990dadad0d0ddadaaaaa991a1a8099849fe49fe88fe7e21eaffe0bee1ae22a2aabab2a5e18e2d01ee1d112a2aaffe2a2add1e5efedd0e2a9c5efe5efedd2a115e2a5a112a0e5efe1ab2a49fe2e2ad2a2a400dadaaaaa0dd2a62a2ace292e11a2e1d0e21e66fe20ee102e19194e1d2e21cfe2dfe2dfe49fe5e12a2a0e66fe3a3a090e2a065f065f0e66fe0404dd5e49fe1,0x3a1fee102e1a8fe2e1d15e3a5e1ae43e201ee42e15e430ee0ce3a2e2204f0fee105ee1ade3a02ee15e1a0fee3a4e6203f60663e77a644d610e60fee901ee1a2e96e1a3e410e460e40b2e45dfe5dfe14ee6a7eea3e4eaea2e00dee404ee7d11e0d61e00b2e708fe08fe01ee8a1cee03e8a3e0ae42e25e414ee0de1be405ee092e2a07ef2a2a200f1fbf1e9882a2e91caf62a0e15e2a4112a4e94e2ada00da1e9a7fed1fe2a0e1a2a2a62a2a0e9c1a2a2a11e2a1e907df0e3a4e2a1fff7bfe92a2ada2adad2a0da5e9882a0e9097fe2a96fe1a2a02a99662a2a1b3f15e2a02a2a12a2a1a2a2a62a2a41143e9770e07cfda6e0ddfe80041e061161e76e00e6a2e8c2a2a99013fe7e05a2a1e05ad1e00e8c44d4d0e8c2e5dfe4dedadefeea1e9feadcfe1d6f1e8ceaea0e4eaea3eda6d6fe1d3fe1fffe6a6fe5e8c0eea3eda2e6a13fe0eeedae9fe6e1afed8a00dd8ad8ad0ee9fe3e1afed04ee13fed0e0d01ebf01e8f1e7f0dbfedafe1d5fd7fe3e70e8a003e13fedd1e0dd61c5f11bbf1fefe6fcfe5e1afe0e03e13fe000e8a1e8c2e1afe3a3a0900d02a770e1afe0e01eda3e78a8adad0beda1a1e0d1e01e2f1e1f0045e0d0d3e0d02a61163e70eda3e03eda0e6a99076f0e4097e0acfe02e91c9f114e2a0e41e05e6a042e2a6e6a0e00e40eda1e03eda5e0a0e075f2e4a0a0ad3cfed082e7883cfe5e7efe0e9a339a9a1e0331,0xeadaeaea10eeaca2eea000dee1cce78ad8a7b770e088f70eee0223f222f3e08a03ee021af61e0215f19e713feae05e0ab0feb0fe1e4a00d22fedd0082e78822fe01ee41fe1e4a0eb0fe0e0a98988d22fe0d0841fe09a9adaad330e1a13e1abc2e1a13e0d1a1a2e6d0e688d1e4a1e6d60662e788d1e60e4ad4a1e32e06e4a0b0b1e678fe0e610e67a7a1e6d11e6000e9a0e60dee1ace292e1d4fe2e1d0e20e4aae2d15ee10e1a3e11e1a2e100ee1a7e20e4a8e20b221e4a2e22e1c9e11e1c12ee10aee044084f0e48e09e48a6e02e8e7fe442e78e04111e45a5ace40e083f4de6a0e320ffea82e4ea6e6a60e410e45dfe2e40b0bce6ada448a0eee4082f6e39fe1e8ad5e8a3e39fed03ee2efe3e0e2fee1fe0e0fe81e78a02e8a1e0d8a0e00e8a60e8a10e8a3e39fe0b0b4e8a2e2efe0e8a13fe8a8a4427fe08e4d00e439fe440e0ae4aa01e6a01ee0441e0d042e01e4611408fe444e77a442e01e8a2e04abab0e4a0ddd007ff07ff9a9a0e1a81a1aabab207f6ab0e1abab0e4a0e21eab5a115a5a9a9a8cfe8cfeab3e4adab7b2eab4006a6aaaaa0e30eab1ab177feab7b0eab884a1e0ad803e31e1a88f9fe3e4a27fe27fe0e0ad88990e84488d086a6a33aaaa0e31a860e8206f0e80e4a29fe29fe2e0a5a111e30ebc8688188a8fe889880fee3a5e62e4667a644d610e60cee933d0e62e56677fe610e63e94183f7b41e912ee,0x96f096f0e095f5be4efe2e6ea2e5221f7b88d8fe79fe4efe4efe7b5a0e6009f009f1e60b0b1e6d0e640e67a7a1e6230fca660e5a3e60c0c04ee1b9b9b1b1b0e2661167ffe7ffe1e45fe11b1b7a4e2d1dae9b3e01162e7209f01d0f5e07e20e45fe02ee290e1d01ee21b1b111b1b31ee05e67ffe7ffe1e45fe1e60c604e288d01ee9b2e63e7220f088aafe1cff00e16e00e45fe1e7ffe21e6d0e6d0e61e1b3e9b22ff9b662e1245fe0e01b1b5e288d1e605e2881b9e1660e01dbf1e5a2e1b1e12e045fe262e2d6d62e1b4e61e122ef160e10e19fe66daa619fe19fe1e5ffe6dcadd2ecadaaaacaca0e16fe5ffe0e19fe3eaa1eca6229f9a2e19fe21ff9aaaaa1daf1cef9a94fe9aca1e9a5e619fe19fe1e5ffe1e6d6d661e19fed884afe1e65ffe1e19fe2e39a39a32e63e9a21ef7b881d9f1cdf7b188f185f3ffe7b4afe4e9a5ffeaa61e19fe00ff1e6d0e6aa0e6dca1e6dd1e61ebc229f667e20e08cf2e2d0dee106ee66e1dce11e1a20e5d1e18e4a88a9fe5e13e4a2e2dabab60e5a6e1d16004e5886e192e2a226f225f990e80e9c9921cf62a0e15e2a41144e94e2a40041e9d9c2a5e9c12a2a78fe2a2a0e9c2a2a8e3a1e7b1c2a402a043e90e81e7bd7b7b00e7b9960e7b216f15e2a62a2a12a2ad4fe2a2a02a2a41143e92e5d47b08bf08bf0e08af4be4dfe1eea224f1eea443eea4dfe4dfe1eea60eea10eea40eea20e,0x2e0cd00d60fe60fe1e0cdbe6c00d0d3e7223f0e0fe0dbfe1d5f1e0ddd0c2e60fe247f6245f60e6c234f6c6c3efee4fee3fe0e1b60fe9e0c8811d66d1d0e660fe60fe1e0cd05ee6c000e11e0e4fe1e3fe124cf13e7222f088dafed7fe1e0dd2e63e0c0b0b1e6249f0e68a0e63e6c237f6c662e19e70e0cae71b1b001b1b18ee01e2f0e018bf0e082fe7e0d00c2e7246f6244f60e1b1e00e1b1e0233f03e119fe17e0c811d611620c1e02e1b4e2881bd1e1bcae01e11e0112e01e1f01e10e07c7c0e60e0c2e2248f4460e1b3e14e5a236f160e12eafe11001b1b5e010e0acfe1e00eeafe1e22a2a992a0e1b6e1235f1232f17e21b5e010e00e1661e14d6e119fe0e24a5e0a2e00e85e00e11a1e0d00881e040a0a2e2d883e163e80e1b5e1aaaa3301ee1d4e20e4a8e2d11ee1d10aee60e0a660e86667fe67fe0e3dfe0a0ad0dfedd60e3dfe2a2a882a00ee4c3322af9c1e3dfe2a2a20af8819ff2a9c187f9c0dfe1e4c6612a18662e67fe4e3dfe0e60dfe0dfe12a180dfe0dfe5e4ca8fe81e9c12a3e8d6d2e39c88abfe81d3f18af70fe663dfe0a0a67fe67fe0a0e60e80e6243f0dfe6623ef23bf664c0e3231f0e322af3e819fe0e0a4a2e0a111b2e31a1a8811894e819fe0e0a4a7e0ad6d1881b6e31cfe1a80887afe89afe88d9fe81d2ffafe62fe6640a0a27fe27fe0e0a78fe0e83e6446623df23af66a6a33aaaa0e3ab6e6,0x4fee3fe04ee2d2e1d0e21e3efe0eee11e0e4fe1e3fe3e5e1fe01e7f1e102ee2273f0e18a8e10e69e20e3efeae25a5a115a5a24ee01a06ee17a113e0117e21e4a10ee10aee4a26ffce124bf6112e51e12a2ad22d2aabab1e162a42a1e242a1e1d1d4e2abab2a115a5a113e5ad2a1d22a2aabab19a2a119ad3e1d0e7b22cf3e520cfababd2fe2a02a77fe7babab67b7b115a5ad7b10e259e2d8e18e7b5e27b7b0e1abab6e122cf7b7b6e24a0e50eab1e1d9e1de5d4fe0e7bae10e39e2d01ee25a5a1122ee5a0aee01e22dfe1e12a4a4ad3e4a2dfe2dfe1e162a5e4a1e1266f1265f4e25a2dfe2dfe5a5a115a5a113e5a0e4ad1e9a19a9a19a9a119a9a3e11e1a24df0aee1a3e21e2dfe12e2dfe9e13e7bd1e7b4a557eba5e12e7b2e244112a61e25d1e7bcebabe18e7b7e21e4a15ee103ee000eeba115a5a05ee0ce242e1d4e20e0a4f205ee1663e17eea1bee13efe08ee28a2e1d4e20e0a3f218ee024cf1be05e8258f112e30e18811663a0a0a224e0a0e5a6e1239f33115e0a2e12e311880e1d881119fe1e24a7e0a3e1257f5e11a10117afe19afe60e18811d1e840a0a224e0a0e5a5e1aaaa330e1770e0a2f70dee0ddfe8e07e608e60e07e60c02ee02e1b5e60a1f0a1f0e0a0f0abe4ffe2e6ea2e5224f7b88dcfe1d6f4ffe4ffe7b10e65dfe5dfe1e60b0b1e624af0e640e67a7a1e6238fca662e10c0c03ee1bd61b1b60fe,0xee402ee17a0e1912ee16e41e18e6a9e2daeba13ee08e14a2e20b2e25b2e192e1dae01112ee47a9e1d118ee6a1a102e1d1d6e29e6a9e2d0e221ee08e20e5ae5fe02ee0de411ee06e4ae00e101ee403ee0ce3a2e228df6e10aee5a5e3a5e1de3a7e17a8e1d10e00e10fee3a5e6ae5be5fe16ee12e71e10e61e90bee1d2e1d5e15e0b0c6e2be8a2aee0ae3a0e8c11ee024ff03e3a01ee01e160ce3a03ee03e83e11e8117e0a0e5a7e15e0a6e12e9c0e1263f881171e24a7e0a9e12e1cfed11cfe111e811264f9e0a0e5a8e15e60acf0acf0e0abf55e80fe21e311beeadefe2eea0e6460e20e628af0e640e610e6ca1eea0e603ee7c255f61e7cce71e6770e0a9f709ee01be01ebf2e0262f0e00c0c7e7288f0e08abe00e4a660e8664a4ad2e4a0a0addd062e7882a1e30e4ad0e9a339a9a2e005ee1a6612a18668e4a481e042a001e9a005e1a0e2661164ad1e4a17c7c7a0e1d0e4a22d1d1e10e4ad0e9a19a1d0e1d105ee1a7e20e4a8e20b221e4a2e290e1d01ee27c7c117c7c01ee1d4e191cee011eab0e5278f1e13e54a557eba5e18e50eab5e10e3267f5561e20e55e2277f2e5a9e1de5991268f65e10e3220e0a8f21dee03efe6e19e5a8e02e17e20e0a7f2ce1ea1e13e520ff7b1e9f1e13efe0fee2274f0e148e167e10a6f2e3efed11d0a6f0a6f1e3efedbe54fe1d0e0d3e7e2fe01e8f1e07a0e17a2e226df126cf2e10ce,0xf2e7213f08afe7a7a2e1b1feb1fe0efc2b2bd1d1e07c7cce75115770e0b8f70bee027af1be01f8f5e00c0c1e07a7a9e7d0e08abe006ee20e07fe20fee025ef100ee0c1fe0e10c2e20b2e2d0e18a0e17a2e1d5e00e174fe3e10b14e68feae2d18a2e1d1d8e20e68fe2d4e17a15ee025df1be01b1bce7d11d770e00fe70bee0279f1be01f7f7e07a7a1e00c0c9e78a0e01f4f9e01127fe11e41e22e410e40e148e22e8aaa11e6a03ee05b5b41e10c447eba2e11e8a5e00e2441e12a50fe50fe0e09fe0e43e5b2e50fe4e09fe0e10e5b5c5e20e8a5e5be5fed1e5b0aee5c0011252f2e7211f441f2f2a00dd00adfe2a5e01150fe12e09fe446e209fe0e45e21e09fe2e15b7e25a5a115a5a110e5a0e11e5a29af11e5c0bee01127fe17e412e40e1ae4aa19e6a511299f1641145b5b0e60c447eba3e14e5ad00611aefe12e3afe44112a61e23afe2e46e25b6e2885a110e5a0e11e5a29bf1e19be1511298f166d065a115a06ee20e0b0f215ee02e7aceba115a5a02ee00e2aaaa11dfbfb0efc1efb30fe7e7a011251f2e7aaaa1f1f7efb0efc2eaa0e7a30fe3e02efbbefcaa2e1d4e20efc2e27a7ace27a7a117a7a0bee01e7a0cee11e2d11d1e7d71b1b0eee019e09bfece02e1b8e740e0adfe3e09bde042e20aef1e45e24e4ce10d02a60e144e25e5a2e5b5e6a55ce149e20e0adf222e7a16ee09ce1293f2e16e0b01ee0ce42200,0xe40c4f1eecfe3e24e8a17e8a2aff01ee33fe3e027df11261f81e71e8a1fef8a1e05c8a8a680e10e8a0c0c1e8a0b0b4e8a2e33fe0e8ad8a0e00e8abe18a8e20e01fe222eb2fe19ee0293f0e10c2e20b2e25c117a2e1dae00e128df3e10b4e20cae28a8a3e19e8ad4e17a06ee1d4e0d08ee00e5b50fe6e09fe8a8a0e10e8a1e12b3f50fe50fe1e09fe2e8a1e162b3f2e50fe4e09fe0e12aef0bee5c4e027cf11260f259f2e7214f8a8a1fdf1fcf00dd001f4fd1e00e40bff1eebfe2e21e8a19e8a2adf02ee23fe5112a2f6278f0e62e51e8a1e23fedd2e60c0c1e60b0b4e8a2e23fe0e6d0e600e603ee18a4e20e0bcf20dee1258f2e2225f881fbf1e102ee267e1d0e1000ee10b4e20c9e20e69e15e8a0bee1d102e1d1d6e1257f2e21e8a1e10e5b0bbf1e3afe3e0a11d2e68a8a0bbf0bbf1e3afedd2e65e3afe0e12acf0bee20fe55112a1f6277f0e63e5887bfe66d600e620fe20fe510e7ab1fe6efcd11dd11db1feb1fe1efc2e027bf1125ff256]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 297 [0x238ad01562348ad0157a0d2340157ea9c23415723487d01577b2340157ea7b23401508ea2b0e3401508edd2340157b6d3401569a3401569a2340157234991503d7ea23499157ea234990150822d239901572300c156239900c15723400c1572349900c1508f82340157f82349901508234990b5d15082357d40157e6d2340157a89c230157a8ea230157a82301503d7a823990157]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 395) (nx := stop_x_7) (dH stop_P 707 889 [0xbe10e64e281fe81fe2e3aaebabe12a2a992a2a2d0f9c647e22e35516e6440d4f0d4f0e0d3f3e40eba0e60e5a04ee36fe7e5442a662cff62ccf0e636fe36fe55a1e67e5b8b8b7e5b2e25b5b7a1173fe73fe1e0efe6110e73fe1e0efe8a112a0f00ee8b001166e78a8a202f1e07e673fe73fe1e0efe2e68a8a73fe73fe0e0efe0a0a112a0e65e0efe1e5b0e108ee8b7e511d2a882a662cef600e68b8b5ce10b221e0efe6e21e0efe1e5a0e5b05ee20e8a5b5b2eee02e135fe221e0efe61e20efe5a5a5b5b660e21e4ae2882a113e5bce1511d02cdf065115b2e52d0fab2e35fed552c3f14fe2b0f29cf61e35fe296fabab14fe01ee2c60e562e5227f5abab97fe96fe5c6fe514fe1e2c661515665e35fed4fe51eab1d14fe14fe1d1514fe14fe5e2c3e6ab35fe4e5d1e6d614fed6d62e2c0e62a2a60e568e544100e5115a5aaaaa0e38e52dfe0cbf54552a3e577fe559c0e615540d646fe06060c9f0c9faa551609a0e61e2a00e50e6bebad10eeba117ee5a2e7442a3e0d5a04e5a9ebad714ee5a6e000ee5a7e75a5a005a5a03ee02e209ee6a5e55e6a0e65dfe2e40b0bce6ad0e6ea1e603ee42b2f0e42e144e20e0c8f2be15e2226f44200f1e18e267e1d0e1ea14ee10b4e25dfe6e43e10dee6ad1ea2e1d1d2e15e412ee16e6440c7f0c7f0e0c6f3e40e20e60e104ee34fe7e5441fff66d6ea0e634fe34fe5167e5b2baf69e5b,0xbe3a17a17a3e200ee93e01165e3a5e0ae43e201ee43e101ee431ee0ae3a552c8f42b8f29df2e405ee960e5667e3a4c8fe543e966151566de3a441d15448e902ee100ee25e106ee602ee12d6f6119e2d02ee20e45a5a9e11e5a29ee06e0ad22d0a0a2c7f12b7f4e2882e5ad0a1d21e31e1331e10a0a220a228f9c88a7fed1fe5a1e15a5ad9c19c9c1e1683a3ad0a220b0bd2484c8489c9c685a5a1e11e5a9a89a32e1be33e13a0a0a224e0a6e15e0a8e1880e10e9c7e39e0a1e15e31e14e0a6e1a8fe0e83e1ae4aeba13ee0ce1be405ee0be3a12c6f12b6f3e205ee903ee1abe3a12c5f12b5f3e205ee928cf117afe5e3a41141e9be3a12c4f12b4f3e205ee928cf1cfe1e17afe9afede3a441e1445e91cfe1cfe1e169afede3a441e1448e9ae1d11e604eeba0fee19e55e13e600eeba05ee19e58e13e81fe]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 179 = stop_d_8.length := by decide +kernel
def stop_d_9 := dS 180 [0x9c2340157ea234015723401503d723499015752d2340157a82301562301566234015675b23401572340e2d1576c2340157292340157234015f2d7723401574a23401575a23401572340e3d157082340157c82340157234880157]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 179) (nx := stop_x_8) (dH stop_P 341 1059 [0xdcbcbd03ef03ef1e53fedcbdcbddd4e25acb5a01ee24fed1e1a96fe95fe2e4ac5fe1ac3fe1acbcb5a1e24fe0e1a5e53fedd9cb9dc0fecb7acbf4fecbdcb7acb2e24fe5a9cb16fe96fe95fe1a53feae4a92e1ad1adcbcbd03cf03cf1e4ad2e1a7acbcbdcbd4e25acb5ade4cfe0e9a5a9a2e5a4e1acefe01ee1a0e47fe66dd647fe47fe1e7dfed6d1bdddd61e47fed1bd1b01ee16fe1a1a96fe95fed3e4a195f1afbfe1ac2fe86fe1abcfebbfe3ffe1a1b1e16fe0e1a0e7dfe3e47fe7dfe4a4add969dbefe67a7ad1ba4fe6dddd7a63e16fed16fed16fe9653fedd0e4a3a3ad9d035f035f1e4a7d1cd71c2e7991c01ee21fe1e1ad1e1a3a3a7e1a3e21fed0e1ad8e4a18fe1a1a7a0e1ad0e1a2e21fe3e1a8e3a0e032f0e3add4dd2e407ee91ad1ad2e3a1a2e91a167f1a41e9d0e9d0e938fe2e3a0b5e3a7a0e9d8e918fe993e4ad0e1ad0e1a0b2e4a38fede3a00efd4d00ef2e4d2e1a7a0eee97e1a3e97e1a0e38fe3a3ad9d0e031f3e38fedd7cfedd7cfe1e38fed997cfe03ee18fed1ad1add3e4a0e90e1a75fe1a7cfe3e18fedddddddd3e38fe2e4a7cfe7cfea2feddd7cfe7cfe3e18fe2e91e0bdcbcbd0b0b0e9cfe1e0bd0bee7ad1acbcbdd2e4ad1ad7a0e1a4e7adcbdcbdcbdcb0e9cfe6e0bdd005fcb005fddcb1a1a4e7ad7ad3e7a1e4adcbcbd0b0b3e4ad0e1ad8e4a005f0e1ad1a0e7ad7e7a1a0bee7a1e1adce1a5e7a,0x7bfe8afe7acb79fecbdcb7acb2e28fe5a99dd1acb1adc0fecb943fe90b4e3a08febe3a1fbf5e9d2e97acbcbdefecbdbfe3e20dee9d91a2e9d9d91c8fcbcb1aff5e3a5acbcb5a1e90e3bfe0e3a7bfe8afed99aefeaefe0e3bfe1e3a5e3bfe43fedd61ebf5bdafe1d9f61e3bfed7fe995b1cff67ad5b5bdddd5b5b09ee1efe6d5fed1fe60e3bfe3accfe99f8fe1a6dd1adbefe65bf5fe92fe5b0e1efe90e0b66cbcb60b0b0ee7fe1e0b7afe07ee7a3e089fecbcbd0fe62e776fe7a5fe02eefbd5a9cb95a1cffcb08fe08fe7afe6e7ad71acb1a7a4fecb1e0bdddd0b0b0e046fcefb1c7f1bff1b2f1adf1e0bcbfec8fe94fef7fe1e7a08fe06ee7a045f6e08fedddddddd045f045f1e08fed02ee30feddddd6fed4fea8fefffe98fecffe1e08fecafec7fe185fc4fe0e30fe7a2e0bbe08fe9d79fecb9cbdddcbcbd0b0b0e08fe0b7afe7a7adde0b1d3f0e7a9afe0e7add0fee7a1a7f4fecb1acbd77d3fecbcb1aaf88fe2e7c6fe717ef7a7a16bf7a62fe4e7a0e0b3a3acbcbd0b0b0e042f1e0bd5e7a9905ee7a00cbcbfdfe2e79917df5e7adcbdcbdcbdcb8e0b996e7ad71acb1a7a2fecb3e3ad0e9d95e0b38fe9e3a4e0bd7a7a2e3a7a990aee7a3e0cbcb78fe1e3a1a2e9d2e95e7a0e4a66dd6041f041f1e4a7d7cd762e77c77c01ee32fe1bbfbe1af6fe1a1a83fe5e1a16fe7e4ad0e1a90e1a7a7a1e1add1e1a2e32fe3e1a1e2,0x1e3a204f9e96dffe4ddfe1daf2e405ee9699fea7fe65e3a416df63fe41e91efe9908fe2e3a0b5e3a7a7a1e9dd9e9d0e91a0e91e2d1e97bfe8afe04ef04ef1e43fecbadfecbdcfe4e2995a01ee28fe1c9fcbcbfefe1e43fe87fe99183f5acbcb5a0e28fe1e95e43fe1efe]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 20 = stop_d_9.length := by decide +kernel
def stop_d_10 := dS 7 [0x2340156]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 20) (nx := stop_x_9) (dH stop_P 341 39 [0x1e5bfedddd002f002f1e5bfedd0bdd2e0bde6fede6fe01ee37fedddd1e5bfedddde6fedde6fe1e37fe]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 6191962330880854720
def wit : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [10, 1]⟩, ⟨.not, [9]⟩, ⟨.and, [12, 8]⟩, ⟨.not, [2]⟩, ⟨.or, [5, 14]⟩, ⟨.and, [15, 0]⟩, ⟨.or, [16, 11]⟩, ⟨.and, [17, 13]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 9) (p1 := 13) (p2 := 15) (p3 := 47) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128674__k13

theorem PEqualNP.Outside.V_meta_128674__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6191962330880854720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6191962330880854720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128674__k13.upper, PEqualNP.Outside.V_meta_128674__k13.lower⟩
