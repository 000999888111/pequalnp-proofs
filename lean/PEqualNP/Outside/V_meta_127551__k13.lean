import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127551__k13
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
def WT : Nat := 0xffffffffccccccccffffffffaaaaaaaaffffff0000000000fffffcfcfffffcfcfffffafafffffafafffffafa00000000fffff0f0f0f0f0f0ffffeeeeffffeeeeffffdcdcffffdcdcffffcc00ffffcc00ffffa0a000000000ffff5f5f00000000ffff5a5a00000000ffff3030ffff3030ffff1313ffff0000ffff131300000000ffff0a0affff0000ffff0a0a0a0a0a0affff0a0a00000000ffff030300000000fffeffccfffeffccfffcffccffffffccfffcff00fffcff00ffeeffccffffffccffeeffccffccffccffecffccffffffccffaaffaaffaaffaaffaaff00ff00ff00ff57ff00ff57ff00ff55ff5500000000ff55ff00ffffff00ff00ffccff00ffccff00ffaaff00ffaaff003300ff003300fefefeccccccccccfefefe00fefefe00fefefcfc00000000fefeeeeefefeeeeefefeeeee00000000fefeccccfcfcccccfefecccceeeeccccfefe0000fefe0000fdfdfdfdccccccccfdfddddd00000000fcfcfcfcf0f0f0f0fcfcececfcfcececfcfcccccfcfcfcfcfcfcccccccccccccfcfca8a8a8a8a8a8fcfc0000cccc0000fafaffff00000000fafafff0fafafff0fafaffaafafaffaafafafa00aaaaaa00fafafa0000000000fafaf0f0fffff0f0fafaf0f0f0f0f0f0fafad8d8fafad8d8fafad0d0fafad0d0fafac8fafafac8fafafaa0a0fafaa0a0fafa5050fafaf0f0fafa5050f0f0f0f0fafa5050f0f05050fafa0a0afafa0a0afafa0032aaaa0022fafa0000f0f00000fafa0000aaaa0000faeafac8faeafac8fac8fac8fac8fac8f5f5fff0f5f5fff0f5f5ff5500000000f5f5ff00f0f0f000f5f5fafa00000000f5f5f500ffffff00f5f5f500f0f0f000f5f5f50000000000f5f5f0f0fffff0f0f5f5a0a0ffffa0a0f5f5a0a0ffff0000f5f5a0a0f5f50000f5f55050f5f55050f5f52020f5f52020f5f50000f0f00000f5f5000000000000f4f4f4f4f4f4f4f4f3f3f3f3f0f0f0f0f3f3f0f000000000f2f2f20022222200f2f2d0d0f2f2d0d0f2f25050f2f25050f2f22222f2f22222f2f200f2f2f200f2f2f20000f2f2f2f2f1f11111f0f00000f0f0fff0f0f0fff0f0f0fcfcf0f0fcfcf0f0fafa0000aaaaf0f0fafa00000000f0f0f5f500000000f0f0f3f300000000f0f0f2f2f0f0f2f2f0f0aaaaf0f0aaaaf0f0a0a0ffffaaaaf0f0a0a0f0f00000f0f05050f0f00000f0f02020f0f02020f0f00f0f00000000f0f0000000000000f0c0ffccf0c0ffccf0c0f0c0f0c0f0c0f050f050f050f050efefefefccccccccefefefef00000000efefcfcf00000000efefccccefefcccceeeeffff00000000eeeeffeeeeeeffeeeeeeff00eeeeff00eeeeeeeeaaaaaaaaeeeee0e0eeeee0e0eeeecccceeeeeeeeeeee0e0eeeee0e0eeeee0e0e0e0e0e0eeeee0000eeeeeeeeeeee0000cccc0000eeeceeeceeeceeecececffffa0a0a0a0ececfcfcececfcfcececececeeeeeeeeececccccececccccecec0000ffff0000eafac8faeafac8fae0e0ffffe0e0e0e0e0e0f0e0e0e0f0e0e0e0eeeec0c0ccccdfdfdfdf88888888dfdfccccccccccccddddffdd00000000ddddeeeeddddeeeedddddfdf00000000dddddcdcdddddcdcddddd0d0ddddd0d0dddd2222dddd2222dcdcdcdcfcfcfcfcdcdcdcdcccccccccdcdcccccdcdcccccd8d8fafad8d8fafad2d2d2d2d2d2d2d2d0d0ffffd0d0d0d0d0d0fafad0d0fafad0d0f2f2d0d0f2f2d0d0f0f0d0d0f0f0d0d0f0f0c0c0c0c0d0d0f0d0d0d0f0d0cfcfffff00000000cfcccfcccfcccfccceceffff0a0a0a0acecececeeeeeeeeecececccccececccccdcdcfcfccccccccccfcccfcccfcccfccceecceecceecceeccccfcfcfcfcfcfccccceeeeeeeeeeeecccceeeecccccccccccccccc00000000cccccc00cccccc00ccccc0c0ccccc0c0cccc44cccccc44cccccc00cccccc00cccccc0000cccc0000ccc0ccc0ccc0ccc0c4c4c4c4c4c4c4c4c0c0c0c0c0c0c0c0bbbbbbbbaaaaaaaabbbbbb00bbbbbb00bbbbaaaabbbbaaaabbbbaaaa00000000bababa00bababa00baba00bababa00bab3b3b300ffffff00b3b3a0a0a0a0a0a0afafffff00000000afafaf00aaaaaa00afafa0a0afafa0a0afaf8c8cafaf8c8cafaf0f0fffff0000afaf0a0aafaf0a0aafaf0000aaaa0000afaf00000f0f0000ababbbbbaaaaaaaaabab0303aaaa0000aaaafafaaaaaaaaaaaaafafa0000f0f0aaaafafa00000000aaaaf0f0aaaaf0f0aaaaeeeeaaaaeeeeaaaabbbb00000000aaaaafaf00000000aaaaa8a8aaaaa8a8aaaaa0a0aaaaaaaaaaaaa0a0a0a0a0a0aaaaa0a000000000aaaa8a8aaaaa8a8aaaaa8888aaaaaaaaaaaa2222aaaa2222aaaa2020aaaa2020aaaa0a0a00000000aa0aaa0aaa0aaa0aa8a8ffffa8a8a8a8a8a8fcfca8a8a8a8a8a8fcfc8888cccca8a8aaaaa8a8aaaaa8a8aaa8a8a8aaa8a8a88888aaaaaaaaa888a888a888a888a5a5a5a500000000a5a50f0ff0f0f0f0a2a2a2a2aaaaaaaaa2a2a2a2a2a2a2a2a2a2a0a0a2a2a0a0a0aaa0aaa0aaa0aaa0a0fffff0f0f0f0a0a0fafaa0a0fafaa0a0f5f5a0a0a0a0a0a0f0f00000f0f0a0a0b3b3a0a0a0a0a0a0aaaaaaaaaaaaa0a0aa00a0a0aa00a0a0a2a2a0a0a2a2a0a0a000aaaaaa00a0a05f5fffff0000a0a000f0a0a000f0a0a00000a0a0a0a0a0a00000a0a00000a080ffccffccffcc8a8affff8a8a8a8a8a8aaaaa8a8aaaaa8a8a8a8aaaaaaaaa88aa88aa88aa88aa8888aaaaaaaaaaaa80808080cccccccc7f7f7f00333333007f5f33007f5f3300777777007777770077775555000000007575202075752020737350507373505072725050727250505f5fdfdf0000cccc5f5f5f00555555005f5f55005f5f55005f5f5050fffff0f05f5f50505f5f50505f5f1313000000005f5f0f0f000000005f5f0a0affff0a0a5f5f0a0affff00005f5f0a0a5f5f00005f5f02025f5f02025f4cffcc0000ffcc5d5d5f5f000000005a5a5a5a0000000057570202575702025555f5f5000000005555f0f05555f0f05555dfdf000000005555aaaaffff0000555557570000000055555050fffff0f0555544445555444455550000000000005454ccfc5454ccfc54545554545455545050ffff000000005050ffdc5050ffdc5050fafaf0f0fafa5050fafaf0f0f0f05050fafa5050f0f05050fafa0000aaaa5050f2f25050f2f25050f0f0f0f0f0f05050f0f00000f0f050507272505072725050555450505554505000f0505000f050500000505000005000ff005000ff005000fa005000fa004c4ccccc0000cccc4c4c4c4c000000003f3f0f0f000000003b3b0a0a0a0a0a0a3333ff003333ff0033333300ffffff0033333232333332323333303000000000333322222222222233332222000000003333131333330000333311113333000033331111000000003333101033331010333303030000000032323232222222223232323200000000323222223232222231313333303030303131323231313232313131313030303031313131000000003030ffff0000000030303333000000002f2f2f2f000000002f2f22222f2f22222a2a0a0a2a2a0a0a2323323223233232232323230000000023230000232300002222ffff222222222222ffff000000002222f2f22222f2f222223333222222222222333300000000222232322222323222222222aaaaaaaa22222020222220202222020222220202222200222222002222220000aaaaaaaa22220000222222222020aaaa2020aaaa202022222020222220202020222222221f1f1f1f000000001f1f11110f0f00001111ffff0000000011110000111100000f0fff000f0fff000f0ff0f0000000000f0fafaf0000aaaa0f0fafaf000000000f0faaaa0f0faaaa0f0f5f5f000000000f0f3f3f000000000f0f0f000f0f0f000f0f0a0affffaaaa0f0f0a0a0f0f00000f0f05050f0f00000f0f0000000000000e0effff0e0e0e0e0e0eeeee0e0e0e0e0e0eccee0e0eccee0d0d0f0f0c0c0c0c0ccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0a2a0a2a0a2a0a2a0a0afafa0a0afafa0a0afafa0000f0f00a0aaaaaaaaaaaaa0a0a3b3b0a0a0a0a0a0a2a2a0a0a2a2a0a0a0a00ffffff000a0a00aa0a0a00aa0a0a00000a0a0a0a0a0a00000a0a00000505ffff00000000050505ff0000000005050000050500000303ffff000000000202aaaa0202aaaa020202022222222200a000ff00a000a0005000fa005000fa0000fefe0000fefe0000fcfcfcfcfcfc0000fcf00000fcf00000faf00000faf00000f5f5000000000000f0f0000000000000cc000000cc000000a0a00000a0a000005555000000000000505000005050000030300000303000000a0a00000a0a000000cc000000cc000000aa000000aa00000000fafafafa00000000f0f0f0f000000000aaaaaaaafffff0f0ffff0000ffffececffffececffffaa00ffffaa00ffffa8a8ffffa8a8ffffa0a0a0a0a0a0ffff5a5affff5a5affff00ccffff00ccffff00aaffff00aafff5ff00fff5ff00ff00f000ff00f000ff005500ff005500fefefefeccccccccfdfdfdfd00000000fcfcffff00000000fcfcfffcfcfcfffcfcfcfffc00000000fcfcdcdcfcfcdcdcfcfcccfcfcfcccfcfcccfcccfcccfcccfafafac8fafafac8fafafa00ffffff00fafa3200fafa3200fafa0032fafa0032f5f5ffffa0a0a0a0f5f5ffff00000000f5f5fafaf5f5fafaf5f5f0f055550000f5f5f0f000000000f5f55f5f00000000f2f2f2f200000000f1f1f3f3f0f0f0f0f0f0d0d0f0f0d0d0f0f01010f0f01010f0f000f0f0f000f0eeeeffffcccccccceeeececeeeeececeececeeeeececeeeeececccccfcfcfcfce0e0eeeee0e0eeeee0e0e0e0eeeeeeeee0e0c0c0f0f0f0f0dfdf0000cccc0000dedededededededededeccccdedeccccddddffffccccccccdcdcfcfcdcdcfcfcdcdcfcfccccccccccfcfffffccccccccceceeeeececeeeeecececececcccccccccccdfdfccccccccbabababa00000000afaffafaafaffafaafafaa00afafaa00af00af00af00af00aaaaa0a0fffff0f0aaaaa0a0aaaa0000aaaa0a0aaaaa0000aaaa0a0a0a0a0a0aaaaa00aaaaaa00aaaaa0aaa0aaa0aaa0aa00ff00aa00ff00a8a8a8a8aaaaaaaaa5a50000a5a50000a0f0a0f0a0f0a0f0a0a0ffff00000000a0a0ffeca0a0ffeca0a0f0f0a0a0a0a0a0a0aaaa0000aaaaa0a0aaa8a0a0aaa8a0a05050a0a05050a0a00a0aa0a00a0aa000ff00a000ff0075757575000000005f5fffff000000005f5f00000f0f00005a5a00005a5a000055ff50f055ff50f05555f5f50000f0f0555577770000000055555500555555005454fcfc4444cccc545454544444444454545454000000005050a0a05050a0a0505055550000000033ff30f033ff30f0333320203333202033303330333033303232320032323200323200323232003230300030303000302f2f2f2f222222222323232322222222232322222323222220202020aaaaaaaa1212121212121212111122221111222210101010101010100f0f0000ffff00000e0eeeee0c0ccccc0a0affff000000000a0affee0a0affee0a0aaaaa0000aaaa0a0aa0a00a0aa0a00a0a0f0f0a0a0a0a0a0a00220a0a00220a0a0000aaaaaaaa050550500505505005050a0a05050a0a0300ffcc0300ffcc030033000300330002020202aaaaaaaa00ff00ff0000000000ff00f000ff00f000cc0ccc00cc0ccc0000dfdf0000cccc0000aa000000aa0000005a5a00005a5a00000f0f00000000ffffffffaaaaa0a0ffffff00ff00ff00ffffcccc00000000fffcffccfffcffccfffaff00fffaff00ff55ff00ff55ff00ff00ff0000000000ff000000ff000000fefefefefefefefefcf0fcf0fcf0fcf0fafafafa0a0a0a0afafa0000fafafafafaf0faf0faf0faf0f5f50000ffff0000f3f3f0f0f3f3f0f0f2f2f2f222222222f2f2f200f2f2f200f1f1f1f100000000f0f0c0c0f0f0c0c0f000ff00f000ff00eecceecceecceeccececececfcfcfcfcececececcccccccce0e0e0e0c0c0c0c0dcdcdcdc00000000cfcf0000cfcf0000c0c0f0f0c0c0f0f0babababababababab3b3a0a0b3b3a0a0afafafafa0a0a0a0aaaaff00aaaaff00aaaa0a0aaaaaaaaaaa88aa88aa88aa88a0a00000aaaaaaaa88888888888888885f5f4c4c5f5f4c4c5a5a5a5af0f0f0f0575700005757000055005500550055005454fcdc5454fcdc50505050000000004444444444444444333300000000000030303030000000003030000030300000131300001313000011003300110033000aaa0aaa0aaa0aaa0505555500000000050505050000000003033333000000000303000003030000020222220202222200ff000000ff00000000f0f0f0f0f0f00000aaaaaaaaaaaa000000fa000000faffffaaaaaaaaaaaaffff0f0fffff0000fefefeccfefefeccfcfcffffccccccccfcfca8a8fcfca8a8fcfc5454fcfc5454fcfc0000fcfcfcfcf0f0ff00f0f0ff00f0f0f000f0f0f000f0f00000ffff0000eeeecceeeeeecceedfdfdfdfccccccccdfdfdfdf00000000dfdfccccdfdfccccccccfcfcccccfcfcafafaaaa0f0f0000afafaaaa00000000afaf0f0f00000000aaaaffffaaaa0000aaaaaa00aaaaaa00a8a8fcfca8a8fcfca8a8a8a800000000a0a0aaaaa0a0a0a05f5f0f0f555500005f5f0000ffff00005050ffff50505050333330303333303010103030101030300f0f0c0c0f0f0c0c0e0eeeee0e0eeeee0e0e0e0eeeeeeeee0e0e0e0e0c0c0c0c0a0aaaaa0a0a0a0a00aaaaaa00aaaaaa0000333300000000ffffffffa8a8a8a8fffff0f000000000ffff5f5fffff0000ffff5555ffff0000fefefeccfcfcfcccfcfcccccffffccccfafafa00f0f0f000fafaf0f000000000fafaaaaaf0f00000fafaaaaa00000000fa00fa00fa00fa00ddddffff00000000abababab00000000aaaafefeaaaafefea8a8a8a8fcfcfcfca8a8a8a888888888a0a0aaaa000000008888aaaa8888aaaa5f5f5555000000005555ff005555ff00111133330000000011111111000000000f0cffcc0f0cffcc0f00ff000f00ff000f000f000f000f000000ecec0000ececfffffa00fffffa00ffff0f0f00000000fefefefe00000000fefefcfcfefefcfcfafaf0f0aaaa0000f0f05050f0f0f0f0ecececec00000000ececccccffffccccecec0000ecec0000ccccffff00000000cc00ff00cc00ff00aa88ffccaa88ffcca0a00000ffff00005c5c5c5c5c5c5c5c2020202020202020020202020202020200fa00fa00fa00fa00f000f000f000f00000cccc0000cccc00005f5f00000000fff0fff0fff0fff0f5f5fffff0f0f0f0f5f5555500000000f0f0fffcf0f0fffcf0f0fafaf0f0f0f0f000f000f000f000eeeeececeeeeececcfcfcccccfcfcccccc00cc00cc00cc00a0a00000f0f0f0f044cc44cc44cc44cc13131313000000000a0aaaaa000000000000aaaa00000000ffffaaaa00000000ffff555500000000ffff5050ffff5050fafa00fafafa00faeeeecccccccccccccfcfcfcf00000000aaaa8888aaaa88885f5f55550f0f00005f5f0000000000005544ffcc5544ffcc0000ffccffccffccdddd0000dddd0000aaaa0000000000008a8a8a8a8a8a8a8a222200002222000000cc00cc00cc00cc0000222200002222ffff2222ffff2222f0f00030f0f00030ddddddddccccccccddddccccddddccccaaaaffeeaaaaffee55550000ffff00000f0f0a0a0f0f0a0a0a0affff0a0a0a0a03030303000000000000fafa0000fafa0000330000003300ffffcccccccccccccfcfcfcfcccccccccccceeeecccceeeeaaaa0202aaaa020255555050555550505050f0f000000000222222220000000005050f0f00000000ffffaaaaffff0000f5f5f5f5f0f0f0f0f5f5a0a0f5f5a0a0f5f55555f0f00000eeeeccccffffccccafaf0f0faaaa0000aaaafafaaaaafafaaaaa0022aaaa0022aaaa0000ffff00005f5f0a0a5f5f0a0affeeffccffeeffccff0fff00ff0fff00f5f5f0f0f5f5f0f0f0f0ffff00000000cecececececececea0a0a0a0000000005555ffdd000000000c0ccccc0c0cccccffff0a0affff0a0aff33ff00ff33ff00fafa5050fafa5050f0f0a0a0f0f0a0a0aaaaffff000000003333222233332222ffffffffaaaa0000afafaaaaafafaaaaaa00aa00aa00aa00a0a0ffffa0a0a0a000aa00aa00aa00aaccccffffccccccccafaf0000afaf0000a0a0f0f0a0a0f0f05500ff005500ff0054545454fcfcfcfc5050fafa5050fafaffff3300ffff3300dddddddd00000000afafafafaaaaaaaa55555f5f000000000a0a0a0a00000000f0f0fafaf0f0fafad0d0d0d0d0d0d0d032323232323232320f0ff0f00f0ff0f00f0fffff000000000a0a0a0aaaaaaaaa0000eeee0000eeeeffffffccffffffccf0f0fffff0f0f0f0f0f00000f0f0f0f0afafafaf00000000a0a0a0a0f0f0f0f05454fcfc5454fcfcfefeccccfefeccccf2f2f2f2f2f2f2f2e0e0e0e0e0e0e0e0aaaa0a0aaaaa0a0afafafa00fafafa00fafaaaaafafaaaaaf0f05050f0f05050fff0ff00fff0ff00fafa0000fafa0000a0a0a0a0aaaaaaaa50505050f0f0f0f0f5f50000f5f50000ffffa0a0ffffa0a0fcfcfcfccccccccceeee0000eeee0000ffffffffa0a0a0a0fafaf0f0fafaf0f0eeeeeeee00000000aaaaffffaaaaaaaaaaaaa0a0aaaaa0a05050f0f05050f0f04444cccc4444cccc0000fcfc0000fcfcfafafafaaaaaaaaafcfc0000fcfc0000a0a0aaaaa0a0aaaa0e0e0e0e0e0e0e0efafafafa00000000f5f5f5f500000000dcdcdcdcdcdcdcdcaaaa0000aaaaaaaa3333330033333300fcfcfcfc00000000ffaaff00ffaaff00fafafafaf0f0f0f054545454545454545555aaaa5555aaaa0000f0f00000f0f05a5a5a5a5a5a5a5aeeeeeeeecccccccc5757575700000000ececececececececccccffccccccffcca8a8a8a8a8a8a8a85f5f00005f5f00003300330033003300fffff0f0fffff0f0ffff0000000000000a0aaaaa0a0aaaaaffffaaaaffffaaaa33330000333300000f0f00000f0f00003333333300000000fcfcccccfcfccccc30303030303030305555000055550000f0f0f0f000000000eeeeeeeeeeeeeeee0000aaaa0000aaaaf0f00000f0f0000022222222222222220f0f0f0f000000000000ffff00000000fafafafafafafafa50505050505050500000ff000000ff00eeeecccceeeecccc5555ffff000000000000ffcc0000ffccffffccccffffccccaaaaaaaa000000005f5f5f5f00000000aaaa0000aaaa00000a0a0a0a0a0a0a0a5555555500000000ffccffccffccffccfcfcfcfcfcfcfcfca0a0a0a0a0a0a0a0ffffff00ffffff00ff00ff00ff00ff00ffffffff00000000ccccccccccccccccf0f0f0f0f0f0f0f0ffff0000ffff0000aaaaaaaaaaaaaaaa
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
def s0_P : List (List Nat) := [[0,1]]
def s0_d_1 := dS 10 [0x38092bcd72]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s0_P 0 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := by decide +kernel
def s0_d_2 := dS 20 [0x38033703309023bcd023]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (dH s0_P 0 4 [0x10dd]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := by decide +kernel
def s0_d_3 := dS 4 [0x323]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (dH s0_P 0 4 [0xdddd]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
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
def s1_P : List (List Nat) := []
def s1_d_1 := dS 8 [0xfa223ac2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s1_P 0 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := by decide +kernel
def s1_d_2 := dS 19 [0xc832373230932333923]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (dH s1_P 0 2 [0xdd]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := by decide +kernel
def s1_d_3 := dS 4 [0x323]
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
def s2_d_2 := dS 4 [0x323]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s2_P 0 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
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
def s3_P : List (List Nat) := []
def s3_d_1 := dS 9 [0x32d223bc2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s3_P 0 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := by decide +kernel
def s3_d_2 := dS 20 [0x3832332d830932333923]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (dH s3_P 0 2 [0xdd]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := by decide +kernel
def s3_d_3 := dS 4 [0x323]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (dH s3_P 0 4 [0xdddd]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 7957419012188434030
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32,64]
def s4_QM : List Nat := [1,16,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 5 3 8 4681 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_1 := dS 12 [0x962f320892f2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s4_P 0 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := by decide +kernel
def s4_d_2 := dS 22 [0x98e0330792f33380337033]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (dH s4_P 0 2 [0xdd]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := by decide +kernel
def s4_d_3 := dS 4 [0x323]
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
def s5_d_2 := dS 4 [0x323]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s5_P 0 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 209983536720642794
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,5,6,7,9],[0,2,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,32,64,128,512]
def s6_QM : List Nat := [1,4,16,256,1024,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 1023 6 10 1024 1127000493261825 1152921504606846975 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_4 := dS 5 [0x3254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s6_P 0 0 []) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 255020220199601034
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s7_B s5_B s5_L (by decide +kernel)
def s7_Z : List SliceD := [(1085102592571150095,3,[0,3,1],false),(12297829382473034410,3,[3,2,1],true)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,128,256,512]
def s7_QM : List Nat := [1,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1]]
def s7_d_3 := dS 13 [0x3085451d3254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s7_P 2 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 2 = s7_d_3.length := by decide +kernel
def s7_d_4 := dS 5 [0x3254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 2) (nx := s7_x_3) (dH s7_P 2 4 [0xdd1]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 623758066183571624
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,32,128,2048]
def s8_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 4095 4 12 4096 68736258049 281474976710655 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 := dS 5 [0x3254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s8_P 0 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 626009900357519536
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[4,5,7,11],[0,1,2,3,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [16,32,128,2048]
def s9_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 4095 4 12 4096 68736258049 281474976710655 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[1,0,6]]
def s9_d_3 := dS 38 [0x66d97d0340992f25492e3254a8e0254ebd3254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s9_P 2 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 5 = s9_d_3.length := by decide +kernel
def s9_d_4 := dS 32 [0x97d0325566d03255032536d503e5d255]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 5) (nx := s9_x_3) (dH s9_P 2 10 [0x2d0d1dd0d1]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 4 = s9_d_4.length := by decide +kernel
def s9_d_5 := dS 5 [0x3254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 4) (nx := s9_x_4) (dH s9_P 2 10 [0xdddd5e05e13e0]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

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
def s10_d_4 := dS 5 [0x3254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s10_P 1 1 [0x6e]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 1995125078117850032
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,4,[2,3,0],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s11_B s5_B s5_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,4,[2,3,0],false),(14757395258967641292,4,[0,2,3],false),(17361641481138401520,3,[3,1,0],true),(18374966859414961920,3,[2,1,0],true)]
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
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[4,5,7,8,9,11,12],[0,1,2,3,6,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [16,32,128,256,512,2048,4096]
def s11_QM : List Nat := [1,2,4,8,64,1024,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 8 8 511 7 9 512 18049651735527937 9223372036854775807 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[1,3,2,0,4,5,6,7]]
def s11_d_2 := dS 16 [0x4cd52e534cdf2e23]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s11_P 8 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 2 = s11_d_2.length := by decide +kernel
def s11_d_3 := dS 14 [0x52e03540f2e324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 2) (nx := s11_x_2) (dH s11_P 8 2 [0xdd]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 2 = s11_d_3.length := by decide +kernel
def s11_d_4 := dS 37 [0x3e5d2557cd0325571d03255c803255703255]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 2) (nx := s11_x_3) (dH s11_P 8 13 [0x17d26305d1430]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 5 = s11_d_4.length := by decide +kernel
def s11_d_5 := dS 5 [0x3254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 5) (nx := s11_x_4) (dH s11_P 8 17 [0x211d5e0d11dd22d32e0]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 1997376912291797944
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,4,[2,3,0],false) := mkSlice (w := 0) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s12_B s5_B s5_L (by decide +kernel)
def s12_Z : List SliceD := [(3689348814741910323,4,[2,3,0],false),(12297829382473034410,4,[1,2,3],false),(71777214294589695,3,[0,2,1],false),(1085102592571150095,3,[0,3,1],false),(17361641481138401520,3,[3,1,0],true),(18374966859414961920,3,[2,1,0],true)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_5
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(0,0,2)]),(0,[(0,1,2)]),(1,[(1,0,1)]),(1,[(1,0,2)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,4,5,7,8,9,11,12],[0,1,2,6,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,16,32,128,256,512,2048,4096]
def s12_QM : List Nat := [1,2,4,64,1024,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 10 10 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[3,4,1,5,0,2,6,7,8,9,12,10,11,13,14,15],[16,19,20,22,23,26,28,31,33,36]]
def s12_d_3 := dS 50 [0x7c2f254d0e03e5d4d62f3254ebd0336d4dcd9dd2541a3a254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s12_P 10 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 6 = s12_d_3.length := by decide +kernel
def s12_d_4 := dS 272 [0x39a2f255762f03255034a2f255472f03255d0e0325592e0325503e5d36d403235e55ebd0325566df90325dfe0325503e5d2185dcd3254dcd0325597d69035584d0325503e5d08551a32541a0325551d97d032551df90325033a2f25571d03236d571d03218509dd254039dd25566d380355386903550332d255703536d5703085503a254033a255]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 6) (nx := s12_x_3) (dH s12_P 10 36 [0x4a4d10d10a02dd172a99161a88020e7d77020e6d66]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 33 = s12_d_4.length := by decide +kernel
def s12_d_5 := dS 96 [0x97d0325566d03255032536d503e5d255f90325503251856903255032085551d0325571d0325538032557032550903255]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 33) (nx := s12_x_4) (dH s12_P 10 261 [0x30e1ca1aa550e141d1d22130e0ea36a010e040d0d220e01e1fa30d114211d38a13a00d3110055da0ba04d00d20d544559a0e5011033d2253313303d0e50e423233d3d37a99d044005a05330e011d22013351d110e00e421211d1d10a88d3d3221e3011043d40e5d5d5522772201104455dd5533d1d122115330e141d40e0d0d0022665330e04400dd00110e2453350110220e]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 13 = s12_d_5.length := by decide +kernel
def s12_d_6 := dS 5 [0x3254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 13) (nx := s12_x_5) (dH s12_P 10 24 [0xddddd4d4d4d42d2d2d2d4d24]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 9845019008500271264
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [32,128,2048,32768]
def s13_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 4095 4 12 4096 68736258049 281474976710655 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 := dS 5 [0x3254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s13_P 0 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 12145267617188063372
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,7,11,13,15],[0,1,4,5,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,128,2048,8192,32768]
def s14_QM : List Nat := [1,2,16,32,64,256,512,1024,4096,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 1023 6 10 1024 1127000493261825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_4 := dS 5 [0x3254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s14_P 0 0 []) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 12154274953883855020
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,32,128,2048,8192,32768]
def s15_QM : List Nat := [1,2,16,64,256,512,1024,4096,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 := dS 5 [0x3254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s15_P 0 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 12163282290579646668
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,64,128,2048,8192,32768]
def s16_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 := dS 5 [0x3254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s16_P 0 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 12306273760625339080
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,64,128,512,2048,8192,32768]
def s17_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_3 := dS 5 [0x3254]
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
def s18_d_3 := dS 5 [0x3254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s18_P 0 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 12320910682756000508
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s19_B s5_B s5_L (by decide +kernel)
def s19_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,8,16,32,64,128,512,2048,8192,32768]
def s19_QM : List Nat := [1,2,256,1024,4096,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 := dS 5 [0x3254]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s19_P 1 1 [0x0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 3204045603562
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,3,11),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s20_B s6_B s6_L (by decide +kernel)
def s20_Z : List SliceD := [(281470681808895,5,[0,1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,5,6,7,9],[0,2,4,8,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,32,64,128,512]
def s20_QM : List Nat := [1,4,16,256,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 67108863 6 26 67108864 (ofL [4503599694479361,17592186306560,1024]) (ofL [1152921504606846975,1152921504606846975,68719476735]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_5 := dS 6 [0x32515]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s20_P 1 1 [0x6e]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 994551217227914
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s21_B s7_B s7_L (by decide +kernel)
def s21_Z : List SliceD := [(71777214294589695,5,[0,1,2,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,7,11,15,16,17],[0,2,4,5,6,8,9,10,12,13,14,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,8,128,2048,32768,65536,131072]
def s21_QM : List Nat := [1,4,16,32,64,256,512,1024,4096,8192,16384,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_5 := dS 6 [0x32515]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s21_P 1 1 [0x9e]) s21_cfg (LevelN_nil true s21_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 38469163085769600
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s22_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (281470681808895,5,[0,3,1,2],false) := mkSlice (w := 0) s22_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (11574427654092267680,3,[1,3,4],false) := mkSlice (w := 5) s22_B s2_B s2_L (by decide +kernel)
def s22_Z : List SliceD := [(1085102592571150095,6,[0,1,3,4],false),(281470681808895,5,[0,3,1,2],false),(723401728380766730,4,[1,3,4],false),(868082074056920076,4,[0,3,4],false),(9838263505978427528,4,[2,3,4],false),(11574427654092267680,3,[1,3,4],false)]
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
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(4,[(1,0,2)]),(0,[(2,2,3)]),(0,[(0,0,2),(2,1,4)]),(4,[(1,0,1)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[7,8,9,11,13,15,19,23],[0,1,2,3,4,5,6,10,12,14,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [128,256,512,2048,8192,32768,524288,8388608]
def s22_QM : List Nat := [1,2,4,8,16,32,64,1024,4096,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 10 10 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[4,1,2,3,5,0,6,10,16,30,9,21,18,22,24,29],[53,8,11,12,13,19,20,23,27,28,34,39,7,17,25,31],[32,33,35,36,37,40,41,42,43,46,48]]
def s22_d_3 := dS 34 [0xb82fd0e94b8f0e034b881e034b895d0e94]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s22_P 10 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 4 = s22_d_3.length := by decide +kernel
def s22_d_4 := dS 232 [0x2fd051e95b83fd03e95b803c5ee95a2e035e95b864d03e9556db864d025035f5ee95b80b5d3e95f0e0351547e0351564d04ed51503b5e5e95b851d03e9529b851d3252951d35e95035e5ee95b871d03e9581e035150fd035e950c92f251537e03515b895d021595d0216595d051e9595d01ed515]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 4) (nx := s22_x_3) (dH s22_P 10 13 [0xaad9ad118a7d227d]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 25 = s22_d_4.length := by decide +kernel
def s22_d_5 := dS 440 [0xb92f32516a2e032516b80325660e92f325161ad0325163fd0351e9603c5e51e96b8035e950d92f351e9656db803256032423f5160325623f16b864d0321664d03216664d0351e9656d64d02516a6e03251603251f5e6b80b5d32160b5d321660b5d351e9607e03251603251c33f6034ed5150b5d34ed51664d0b5d251629b80325629035e95032b5e5160325523f16b851d0321651d03216651d0351e962951d3251696e03251603251e5e6b871d0321671d03216671d0351e960fd0325160325136e6031ed51571d031ed51695d0251595d71d0251651d71d32516]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 25) (nx := s22_x_4) (dH s22_P 10 123 [0x5b024247b126b21d3dd9ea3a2a2211d835a0104295a11d1fad1dea0dd42424d44a0e0a24ad01a044ca0e622da811d14423a1a0dca1badd1d2aaa09add4818a3d24d024d4270add7ad007ad00]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 46 = s22_d_5.length := by decide +kernel
def s22_d_6 := dS 75 [0xb803251603251660351e9556d03251664d0325160b5d325162903251651d03251671d032516]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 46) (nx := s22_x_5) (dH s22_P 10 218 [0x116a0e10c12bfb1ebab5a14bba16a112442d000bd0086a1e1d1142421101b0ddb9b01a0d4a2a0e2d44d1d1e1344d1e13cb38b2e4fa1e12da23b1e6d0e10e01bb2e0d1bd0b1e3111e0dd3dd1e0930e01dd14e391e0dd3d09001dd13e3d3d33d3e0d0e1d122e013a2e0d1ad81e21e011dd2d2200d1e071dd13e22e07dd2d220e071e01dd13e2d2d5d0d3e0d]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 9 = s22_d_6.length := by decide +kernel
def s22_d_7 := dS 6 [0x32515]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 9) (nx := s22_x_6) (dH s22_P 10 33 [0x1dd10e5d2e533d010d0d0e522d010d0d1e51e0]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)

def s23_T : Nat := 120378415687379848
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (1085102592571150095,7,[0,1,3,4],false) := mkSlice (w := 0) s23_B s12_B s12_L (by decide +kernel)
def s23_Z : List SliceD := [(1085102592571150095,7,[0,1,3,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[3,7,8,9,11,13,15,16,17,19,21,23,24],[0,1,2,4,5,6,10,12,14,18,20,22,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,128,256,512,2048,8192,32768,65536,131072,524288,2097152,8388608,16777216]
def s23_QM : List Nat := [1,2,4,16,32,64,1024,4096,16384,262144,1048576,4194304,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_7 := dS 6 [0x32515]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 0) (nx := []) (dH s23_P 1 1 [0x1cee]) s23_cfg (LevelN_nil true s23_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 255244477622046592
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s24_B s12_B s12_L (by decide +kernel)
def s24_Z : List SliceD := [(12297829382473034410,7,[1,2,3,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[7,8,9,10,11,14,15,17,19,23,24,25],[0,1,2,3,4,5,6,12,13,16,18,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [128,256,512,1024,2048,16384,32768,131072,524288,8388608,16777216,33554432]
def s24_QM : List Nat := [1,2,4,8,16,32,64,4096,8192,65536,262144,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_7 := dS 6 [0x32515]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 0) (nx := []) (dH s24_P 1 1 [0x1aee]) s24_cfg (LevelN_nil true s24_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 8 := lowSearch s24_B s24_l_7 (by decide +kernel)

def s25_T : Nat := 255261520052281088
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,12,13),(1,13,15),(2,9,13),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s25_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (17361641481138401520,6,[1,0,3,4],false) := mkSlice (w := 4) s25_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (3689348814741910323,5,[3,0,4,2],false) := mkSlice (w := 0) s25_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s25_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (18374966859414961920,4,[4,2,0,1],true) := mkSlice (w := 8) s25_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (723401728380766730,4,[3,4,1],false) := mkSlice (w := 1) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (1085086035472220160,3,[0,3,1],false) := mkSlice (w := 16) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (12249977906276641280,3,[4,2,1],true) := mkSlice (w := 9) s25_B s5_B s5_L (by decide +kernel)
def s25_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false),(17361641481138401520,6,[1,0,3,4],false),(3689348814741910323,5,[3,0,4,2],false),(18446462603027742720,5,[0,1,2,3],false),(18374966859414961920,4,[4,2,0,1],true),(723401728380766730,4,[3,4,1],false),(868082074056920076,4,[0,3,4],false),(1085086035472220160,3,[0,3,1],false),(12249977906276641280,3,[4,2,1],true)]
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
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(0,[(0,2,3)]),(1,[(0,2,3)]),(1,[(3,2,3)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[8,9,10,11,12,14,15,17,19,23,24,25],[0,1,2,3,4,5,6,7,13,16,18,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [256,512,1024,2048,4096,16384,32768,131072,524288,8388608,16777216,33554432]
def s25_QM : List Nat := [1,2,4,8,16,32,64,128,8192,65536,262144,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 12 12 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[6,0,2,1,3,5,8,9,7,4,10,12,11,13]]
def s25_d_4 := dS 18 [0x39d30851539d693515]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s25_P 12 0 []) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 2 = s25_d_4.length := by decide +kernel
def s25_d_5 := dS 39 [0x39d3251539d326ed5168bd690351669036ed516]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 2) (nx := s25_x_4) (dH s25_P 12 9 [0x1ad12002d5]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 4 = s25_d_5.length := by decide +kernel
def s25_d_6 := dS 25 [0x8bd0325160326ed5166903515]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 4) (nx := s25_x_5) (dH s25_P 12 54 [0x40e63a2a460e83302002e69440e9440e0a002021a0a0e7dd2e7d88d01e2002e25e502ee0]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 3 = s25_d_6.length := by decide +kernel
def s25_d_7 := dS 6 [0x32515]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 3) (nx := s25_x_6) (dH s25_P 12 19 [0xd44d4e3004420202d2e300ee]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 9836011809243433120
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := fun _ h => by cases h
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[5,7,11,15,23,27,31],[0,1,2,3,4,6,8,9,10,12,13,14,16,17,18,19,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [32,128,2048,32768,8388608,134217728,2147483648]
def s26_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := []
def s26_d_4 := dS 6 [0x32515]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s26_P 0 0 []) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 12145267892065970380
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s27_B s14_B s14_L (by decide +kernel)
def s27_Z : List SliceD := [(18446462603027742720,5,[0,1,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,3,6,7,11,13,15,18,19,23,27,29,31],[0,1,4,5,8,9,10,12,14,16,17,20,21,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,8,64,128,2048,8192,32768,262144,524288,8388608,134217728,536870912,2147483648]
def s27_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384,65536,131072,1048576,2097152,4194304,16777216,33554432,67108864,268435456,1073741824]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_5 := dS 6 [0x32515]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s27_P 1 1 [0x6e]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 12297919825894374636
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s28_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s28_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s28_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (4222189076152335,3,[0,1,4],false) := mkSlice (w := 0) s28_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (1080880403494997760,3,[0,1,4],false) := mkSlice (w := 8) s28_B s5_B s5_L (by decide +kernel)
def s28_Z : List SliceD := [(71777214294589695,4,[0,1,2,4],false),(3689348814741910323,4,[0,2,3,4],false),(18374966859414961920,4,[0,1,2,4],false),(4222189076152335,3,[0,1,4],false),(1080880403494997760,3,[0,1,4],false)]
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
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[2,3,5,6,7,10,11,12,13,14,15,17,19,21,23,25,27,29,31],[0,1,4,8,9,16,18,20,22,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [4,8,32,64,128,1024,2048,4096,8192,16384,32768,131072,524288,2097152,8388608,33554432,134217728,536870912,2147483648]
def s28_QM : List Nat := [1,2,16,256,512,65536,262144,1048576,4194304,16777216,67108864,268435456,1073741824]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 5 5 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[1,3,4,0,2]]
def s28_d_4 := dS 14 [0x351e950251785]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s28_P 5 0 []) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 2 = s28_d_4.length := by decide +kernel
def s28_d_5 := dS 6 [0x32515]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 2) (nx := s28_x_4) (dH s28_P 5 12 [0x122d110d1e034]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def stop_T : Nat := 6799872702292820514
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,9,13),(3,5,13),(4,3,19),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (71777214294589695,8,[5,4,1,0,2],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3689348814741910323,8,[5,4,3,0,2],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (18374966859414961920,8,[4,5,1,0,2],false) := mkSlice (w := 8) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446744069414584320,8,[4,1,3,0,2],false) := mkSlice (w := 32) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (71777214277877760,7,[4,1,0,2],false) := mkSlice (w := 32) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (281470681808895,6,[0,2,5,3,1],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (1085102592571150095,6,[4,0,5,1,3],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (12297829382473034410,6,[2,1,3,5,4],true) := mkSlice (w := 1) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (3674993371882992384,6,[4,5,0,2],false) := mkSlice (w := 8) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (3689348813882916864,6,[4,3,0,2],false) := mkSlice (w := 32) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (6148914691236517205,5,[5,4,2,1,3],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (56294136361779,5,[0,5,2,3],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (67555025218437360,5,[5,4,1,0],false) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (1080880403494997760,5,[4,0,1,5],false) := mkSlice (w := 8) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (3472328296227680304,5,[5,4,3,0],false) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (18374686483949813760,5,[5,1,0,2],false) := mkSlice (w := 24) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (2863311530,4,[2,1,3,4],true) := mkSlice (w := 1) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (4222189076152335,4,[4,0,5,1],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (23925738098196565,4,[5,4,2,1],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (1085102592318504960,4,[4,0,1,3],false) := mkSlice (w := 32) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (2459565876494606882,4,[2,3,5,4],true) := mkSlice (w := 1) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (6148914689804861440,4,[4,2,1,3],false) := mkSlice (w := 32) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (14699973487531969536,4,[4,5,0,2],false) := mkSlice (w := 10) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (17361641477096079360,4,[0,1,3,4],true) := mkSlice (w := 36) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (14355223815585792,4,[5,0,2],false) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (14355442855575552,4,[0,2,4],false) := mkSlice (w := 32) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (71776119061217280,4,[1,0,2],false) := mkSlice (w := 48) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (3674937296789962752,4,[5,0,2],false) := mkSlice (w := 24) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (3674993371027341312,4,[4,0,2],false) := mkSlice (w := 40) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (18374686479671623680,4,[1,0,2],false) := mkSlice (w := 56) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (11141290,3,[2,1,4],true) := mkSlice (w := 1) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (4222189075169280,3,[4,0,1],false) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (13511005043687472,3,[5,0,4],false) := mkSlice (w := 4) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (23925738092625920,3,[4,2,1],false) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (47851476185251840,3,[2,1,4],true) := mkSlice (w := 33) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (57420895262343168,3,[5,0,2],false) := mkSlice (w := 18) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (67555025202708480,3,[0,1,4],true) := mkSlice (w := 36) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (2459565875921944576,3,[2,3,4],true) := mkSlice (w := 33) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (3472328295419215872,3,[0,3,4],true) := mkSlice (w := 36) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (14699749187159851008,3,[5,0,2],false) := mkSlice (w := 26) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (17361641481138401520,6,[5,4,1,3,0],false) := mkSlice (w := 4) stop_B s21_B s21_L (by decide +kernel)
def stop_Z : List SliceD := [(71777214294589695,8,[5,4,1,0,2],false),(3689348814741910323,8,[5,4,3,0,2],false),(18374966859414961920,8,[4,5,1,0,2],false),(18446744069414584320,8,[4,1,3,0,2],false),(71777214277877760,7,[4,1,0,2],false),(281470681808895,6,[0,2,5,3,1],false),(1085102592571150095,6,[4,0,5,1,3],false),(12297829382473034410,6,[2,1,3,5,4],true),(3674993371882992384,6,[4,5,0,2],false),(3689348813882916864,6,[4,3,0,2],false),(6148914691236517205,5,[5,4,2,1,3],false),(56294136361779,5,[0,5,2,3],false),(67555025218437360,5,[5,4,1,0],false),(1080880403494997760,5,[4,0,1,5],false),(3472328296227680304,5,[5,4,3,0],false),(18374686483949813760,5,[5,1,0,2],false),(2863311530,4,[2,1,3,4],true),(4222189076152335,4,[4,0,5,1],false),(23925738098196565,4,[5,4,2,1],false),(1085102592318504960,4,[4,0,1,3],false),(2459565876494606882,4,[2,3,5,4],true),(6148914689804861440,4,[4,2,1,3],false),(14699973487531969536,4,[4,5,0,2],false),(17361641477096079360,4,[0,1,3,4],true),(14355223815585792,4,[5,0,2],false),(14355442855575552,4,[0,2,4],false),(71776119061217280,4,[1,0,2],false),(3674937296789962752,4,[5,0,2],false),(3674993371027341312,4,[4,0,2],false),(18374686479671623680,4,[1,0,2],false),(11141290,3,[2,1,4],true),(4222189075169280,3,[4,0,1],false),(13511005043687472,3,[5,0,4],false),(23925738092625920,3,[4,2,1],false),(47851476185251840,3,[2,1,4],true),(57420895262343168,3,[5,0,2],false),(67555025202708480,3,[0,1,4],true),(2459565875921944576,3,[2,3,4],true),(3472328295419215872,3,[0,3,4],true),(14699749187159851008,3,[5,0,2],false),(17361641481138401520,6,[5,4,1,3,0],false)]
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
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(0,[(1,2,3)]),(0,[(3,2,3)]),(1,[(0,3,4)]),(3,[(0,3,4)]),(0,[(0,3,4)]),(2,[(1,3,4)]),(3,[(1,3,4)]),(3,[(2,3,4)]),(2,[(2,3,4)]),(1,[(3,3,4)]),(3,[(3,3,4)]),(0,[(3,3,4)]),(2,[(0,0,3)]),(0,[(0,1,3)]),(3,[(0,0,3)]),(2,[(2,0,3)]),(0,[(2,1,3)]),(3,[(2,0,3)]),(2,[(1,2,4)]),(0,[(3,2,4)]),(0,[(0,1,4)]),(3,[(0,0,4)]),(3,[(2,0,4)]),(2,[(2,0,4)]),(1,[(3,1,2)]),(3,[(0,3,4),(1,1,3)]),(3,[(0,0,3),(1,1,3)]),(7,[(1,1,4)]),(2,[(1,2,3),(3,4,5)]),(3,[(1,1,3),(0,0,5)]),(4,[(1,1,2)]),(7,[(1,2,4)]),(2,[(3,2,3),(1,4,5)]),(4,[(3,1,2)]),(3,[(0,3,4),(1,1,5)]),(3,[(0,3,4),(2,0,5)]),(4,[(0,2,3)]),(9,[(0,2,3)]),(1,[(0,3,4),(2,0,5)]),(3,[(0,3,4),(1,3,4)]),(1,[(0,3,4),(1,1,2)]),(1,[(3,1,2),(0,3,4)]),(2,[(0,0,3),(1,3,4)]),(3,[(0,0,3),(1,3,4)]),(2,[(0,1,3)]),(4,[(1,2,3)]),(3,[(1,3,4),(0,0,5)]),(1,[(1,3,4),(1,1,2)]),(14,[(1,1,2)]),(3,[(2,3,4),(2,0,5)]),(4,[(2,2,3)]),(2,[(2,3,4),(2,0,3)]),(3,[(2,3,4),(2,0,3)]),(40,[(2,0,4)]),(3,[(3,3,4),(2,0,5)]),(4,[(3,2,3)]),(1,[(3,3,4),(1,1,2)]),(1,[(3,1,2),(3,3,4)]),(2,[(0,0,3),(1,2,5)]),(0,[(0,1,3),(1,2,5)]),(3,[(0,0,3),(1,1,5)]),(2,[(0,0,3),(1,4,5)]),(4,[(0,0,2)]),(2,[(2,0,3),(0,0,3)]),(2,[(0,0,3),(2,1,5)]),(2,[(2,1,3)]),(2,[(0,0,3),(1,2,4)]),(9,[(0,0,2)]),(2,[(2,1,4)]),(9,[(3,0,2)]),(2,[(2,0,3),(1,4,5)]),(4,[(2,0,2)]),(2,[(2,0,3),(1,2,4)]),(2,[(0,1,3),(1,2,4)]),(4,[(1,1,3)]),(4,[(3,1,3)]),(4,[(2,0,1)]),(4,[(0,0,3)]),(4,[(2,0,3)]),(14,[(2,0,3)]),(24,[(2,0,1)]),(8,[(0,2,3)]),(8,[(3,2,3)]),(3,[(0,0,4),(1,1,4)]),(3,[(1,1,4),(0,0,5)]),(24,[(0,0,2)]),(9,[(0,0,3)]),(9,[(3,0,3)]),(3,[(0,0,4),(1,1,5)]),(12,[(1,1,2)]),(26,[(1,0,1)]),(4,[(3,1,2),(3,2,3)]),(4,[(0,2,3),(1,1,4)]),(4,[(0,2,3),(2,0,4)]),(4,[(0,2,3),(1,1,3)]),(1,[(3,1,2),(0,3,4),(2,0,6)]),(12,[(2,0,3)]),(3,[(0,3,4),(1,3,4),(1,0,2)]),(4,[(0,2,3),(1,2,3)]),(2,[(1,3,4),(2,3,4)]),(8,[(1,2,3)]),(2,[(1,3,4),(0,0,5)]),(2,[(1,3,4),(0,1,5)]),(4,[(1,2,3),(0,0,4)]),(2,[(2,3,4),(1,2,4)]),(8,[(2,2,3)]),(2,[(2,1,4),(2,3,4)]),(4,[(2,2,3),(2,0,2)]),(29,[(1,0,1)]),(4,[(0,0,2),(1,1,4)]),(27,[(2,0,1)]),(2,[(2,1,4),(2,1,3)]),(4,[(1,2,3),(0,0,2)]),(29,[(1,0,2)]),(2,[(0,1,3),(1,2,5)]),(3,[(0,0,4),(1,3,4)]),(4,[(3,2,3),(2,0,3)]),(2,[(2,1,3),(0,1,3)]),(4,[(0,0,3),(1,1,4)]),(2,[(2,1,3),(1,2,4)]),(2,[(1,2,4),(0,3,5)]),(2,[(1,2,4),(3,3,5)]),(2,[(1,2,4),(0,1,5)]),(2,[(2,0,4),(2,0,3)]),(2,[(1,2,4),(2,0,4)]),(2,[(2,0,4),(1,2,4),(2,0,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,5,9,17,19,25,27,33,36,37,49,50,51,52,54,57,58,59,60,62],[0,2,3,4,6,7,8,10,11,12,13,14,15,16,18,20,21,22,23,24,26,28,29,30,31,32,34,35,38,39,40,41,42,43,44,45,46,47,48,53,55,56,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,32,512,131072,524288,33554432,134217728,8589934592,68719476736,137438953472,562949953421312,1125899906842624,2251799813685248,4503599627370496,18014398509481984,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,4611686018427387904]
def stop_QM : List Nat := [1,4,8,16,64,128,256,1024,2048,4096,8192,16384,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,67108864,268435456,536870912,1073741824,2147483648,4294967296,17179869184,34359738368,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,140737488355328,281474976710656,9007199254740992,36028797018963968,72057594037927936,2305843009213693952,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 166 166 17592186044415 20 44 17592186044416 (ofL [17592186044417,268435456,72057594037932032,1099511627776,16777216,4503599627370752,68719476736,1048576,281474976710672,4294967296,65536,17592186044417,268435456,72057594037932032,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[11,24,14,26,13,30,35,37,21,7,12,9,29,33,38,4],[76,31,102,8,32,28,77,42,119,85,158,117,95,90,88,27],[111,118,1,153,25,49,73,19,78,120,36,70,71,130,34,64],[114,47,115,67,116,45,133,17,107,126,52,100,136,80,149,48],[98,105,122,99,81,84,55,2,129,97,50,104,108,121,148,62],[89,140,128,61,109,22,58,57,41,63,141,53,94,127,75,143],[154,86,46,56,144,138,145,54,125,43,93,51,3,6,167,0],[15,40,74,87,106,134,151,10,72,135,142,166,180,225,271,69],[92,101,132,150,168,169,177,186,342,18,83,96,110,112,124,170],[172,178,545,59,171,179,281,340,391,394,726,5,23,44,60,68],[113,157,173,174,183,185,192,209,221,288,289,295,314,328,329,331],[352,364,372,373,375,392,396,517,533,572,39,66,79,160,161,182],[184,189,190,191,193,195,243,245,285,305,307,313,315,317,332,360],[365,368,376,378,380,395,456,463,496,515,580,634,638,721,980,981],[1223,1286,1384,123,152,176,187,188,194,205,213,218,244,249,250,253],[256,257,276,284,290,292,296,299,303,306,312,320,323,333,337,346],[347,349,353,356,361,362,367,374,381,382,386,397,421,441,460,461],[462,492,493,494,495,507,546,547,555,568,581,656,661,667,685,701],[717,743,750,751,793,890,931,977,1106,1174,1365,159,196,198,199,219],[228,235,236,239,252,254,255,258,261,262]]
def stop_d_3 := dS 37 [0x88c912d08488c96cd4488c94a08488c901d44]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (dH stop_P 166 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 4 = stop_d_3.length := by decide +kernel
def stop_d_4 := dS 330 [0x8812d0d2d2588c8e02458812d0279588c912d32512d034d08158812d019085886cd0194588c9a2d084588c904d084588bfd0084588ffd00845889a63d24588c99a084588c91a0845884a019085b7d4a00815c94a08181588e4a08181588c9280845880e2d084588c96808458801d01945c901d1814502d8d1443f52802d8d1588cde024588dc034d4588dc006d458838dc04588763d084588dc704588580a8258858007d25]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 4) (nx := stop_x_3) (dH stop_P 166 11 [0x4bfe4bfe4afe1dd10ed0ed]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 33 = stop_d_4.length := by decide +kernel
def stop_d_5_0 := dS 1533 [0x32e0081466b88700846763d0818146748d081814688704b08467fd7008146a6d702a1467c6d0081460f2d0818146298870084682d008181468874800846c4d7008146dc70181469870081816032e4e1667047d72d1468870a82466a3251933f66aa3e25146703f4e14670d702a146b0e70314670dda701466a032a146da6a031466a031e0d46886a031466a0a3e514602cc51db6986a325166aa82514656dda58021658035e2f16658772f3216658082f32166eee0321663fe032166580592f321658030f2f166588fe032164a03216603db2f216658afe03216580092f321658a62f321667ce58032165802a21786da58021786a958032e0d658032e0d78658c6d032162988580326a1d580218167b58021668858480326c4d58032168a5832516580a82166580a8272d16580a8218165802cc516bce58021668858b6d03268ee580321658007d216658007d2c23f1658007d2181658033e218168858032f8d658952f03216d52f0325161fd58032665803c3e2666ce58032165803913f1667ae5832166583ec2f216658041d21816b4d58032165803aa1665805a2181658702a08160a03aa6460a58032e0d6589fe032160a5800857860a008578db658032e0d0c6702afa146b4d03a2146c6d03a2146884803a246c4d03a21469803a218165802a3a21687db8580326b85803f6d26b803f6d2db6032de2f14602ddd2bd146,0x40d9832181698325b18169805a2181698325bba167b9825b516880a834d246880a8206d4688004da824688f80a8246880a84924688280a824688680a824698a825b51688c80a8246b4d0fa214688480fa246c4d0fa2146980fa2181688380fb14638ea081814638ab0818146d3d00818146298838008468838480084638dc0181463898008181638047d72d14688380a82463802afa14688380fa146041d20b181605a20b1816028c323f1460225ecc146028ccc146024ccc77d460205e2bd14688032d1d46980328c1688f0d032460a8225d1460a828c14601c2fa821460a82103f146880a82d84676d980a82167032a65e1661d00818146b4d700814688]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 33) (nx := stop_x_4) (dH stop_P 166 32 [0x66055fe0d6444bfe0d004afe0d04a034fe3c34fe334fed0ed441]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 := dS 1144 [0x168812d031926880aad1924688a2d02794688004d2794688c9a2d324688c904d324688bfd0324688ffd032468802e0081468812d020816886cd02146a2d034d081468863d02084688a2d019084688004d19084688019ca084688c9008456b889a02469a63d218146889a0190846b7d9a008146c99a0818146da4a032164a032120d64a0325c164a032923f16881a024b46881a0190846b7d1a008146c91a08181464a032f23f16c94a3085164a0279516884a0208164a0208120d64a0235e18164a0190818164a07d2f0818164aec008181628021bd1816882802794688c928324688032e2d46e4d0081814688280190846c92808181460e2d081814688280d2d246886802794688c968324688680190846c9680818146c901d351468801d0214601d02120d469901d01814601d0191814602d8d14502b8dd8d1466802d8d14628032b8d169cd031646c9d03aa6468805a1924610e0218146882805a2162805a2120d688480245e46880c2d3246884802fb4641e02181468840d4832468848325b464802ead18468848034d08468848006d0846e8dc02184688dc024588dc02184688dc0254688dc020846884805a2468a32cf2f51648020bd18468a020818468be8a0254640e8a0218466b98020818698a5d008181698004e2181698032df2f1698026d081816b62f03251698073e2181640d983216698325b1669802fb1816,0x32dadef2f1660d0394e51660d0be0254660d03294e56b0d02795168812d92d03268812d0aad21612d0334d2164a02fb1816032403f146b0d0d5d218]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 33) (nx := stop_x_4) (dH stop_P 171 112 [0xdaefe8afef2fe8bfe6dd9b89fed88fe87fe1adfe08afeaefe6cfe0dacfe4bfe0089fed9bd687fe0adfe088fe0a5f642fe57fe4dfe6bfe1100ddddaaaaacfe0d4dfe01d9b6bfe86fe9b106afeabd85fe85fe86fedddd42fe5bfe42fe05bfedd57fe57fe4cfe6dabfeabfe4cfedd6669fed69fed6d056fe05afe00a5f55fe4afe00dd0]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 258 = stop_d_5.length := by decide +kernel
def stop_d_6_0 := dS 1605 [0x82544d46030b2f2514703fa2f25147980380d2517032b03f51470902a80d21470380d68d2517080da8251475ee032514703295e16470328e2f51470300dbc5147ea32bc5147032ddd14603284e1647032be2f514798032bc5174de0325147703bc1647090329e2f1470902a2bc14709032ddd147032ce2f51470368d2bc51703ea2f251470a82bc51476fe0325147b8038ad216031b2f5146d8e032514703ac2f25147b2e3392514703e3e216473c3392164769d0321647b0d9b33925179b339251ded79bd79d025147d9e03251470327e2f514703bb4921670c5dbb251470bb279514730d027954603eb00d2547b803eb44e247b803eb26e2f47b803fc2f24603eb44e25472bea325147e8e03251472b025193d472b03491647032cdd164730db82b032472b0354e5147b82b03eb247032223f14603257d16603257d1647030c2f2514730db803ac247b803aceb2473c39251784769d025178470bb492517870ebbb2578472b0217820d472b021786472b04951784702cdd51784730d2b02578470257d517860257d5178470aceb2578472b036c5147c2d3392514769d483251472b980325179803ac25172b8b0351470a8bb251472b0a8251470aca82514730db83803247b83803eb2473898339251730db8703247b8703eb247580339216730d580325175803eb2517580392517875848339251779d09025147090bb21647,0x702a3a214787db8703247703251633f7b8703f6d24750e703514770d703a51476a033a5147b858033a2170cd5803251787d58032517580325146e75803f6d25175803a251787b8033a21db70cd03251db703f6d251db703a25178db787d0a0325470a03a2578473861d32514738583251b97580321c5170321c50c475803251f1d70a0325f1d47093c32164709c0d32164790e0321647032edd1647039b2f25160989280216709d9d32514709c2d3251474832edd514709c802a21470903225d1470902a2d8147090328c147099832d8517095803216709595832517f803d0d21670d0d27951476803d0d216733d280321675803a4d25171de0325147032c03f51470323f2f5147580325144d79ee03251474fe0325147032b2f25147036b2f25460a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 258) (nx := stop_x_5) (dH stop_P 166 118 [0xa5afe48fe055fe3caca4bfe4afe455fe4bfed54d0eca8d51e40e48fe34d31e4140050e401d1e6baaa0ffe640054418413e041060a42a10e4bd0e62a3411e61bfe5415b15e610064e0de62c2c412aa03e69c9c05354c1e5488ca0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 1619 [0xd580325175803c3e2517d4d039ad2517583c032167583c0321817a0d58032167580320ed5175803251533f7580341d2517580325193d7e85803216758032d9167580f92f32167da58032147895803216789580251787e85803218175803218d9178858032147285803216728580321817586803216758680321817f3d58032517580325113d75803aa51658035a2517587032a2175801dd32517acd580325175870321e0d7b858703081758700851787a6d58030851758032f2d51782d5803251770d587035176a58035165861d032517580325116e75800dd351601dd3251db7acd03251db770085178db7032f2d51db782d03251db76a0351db6280a0326470a680326470a03aa5147b3d0a032547562f03251470a00dd351470a7032e0d470a7008578476a0a035147b80a5803217a90a58032570a580325787f90a58032170a580308517a90a0325db70a032578db70a030851db70a03d851db70a58d1e03217707ad08514758037ad2517037ad251db7b0d0325160a8250c46032903f51470324c50c477032e0d0c47700850c78476a03510c47b85803210c7e0e58032517a95803250c75803250c787f95803210c7c87032a147c87031e0d47b8703fa14770fa51784702a3a21460317d21647017d251784703a218d91478803a2146017d3a2181472803a2181476803a2181475903a2181474803a21814798033a2517,0xace58032167b8a95803217a958032167a9580d6d3217a958032e1d17a3d5803217875803217820d7b85803217875803217867a9580251787580321e0d68858032166b58032517580324b51758020851787595803216759580321817580314d251729580321672958032181729595832517580373d2517580321b967a1d5803251758032181b9758480321675848032181758483251b97580a825165803a82517b3d58032517580324c517295832d851758b6d03216758b6d032181758007d2516580307d251746d5803216746d58032181746db6d032517580333e2517580321f8d671ce5803251758032181f8d7d4d58032167d4d580321817d4d03251f8d75803cb2f251785d5803216785d58025178785db6d03251758032c2f25175803251733f758039ad21671f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 258) (nx := stop_x_5) (dH stop_P 172 289 [0xd4489fed87fed3ffe4540d8ff5fe3ffe3ffeb1fe54d54d45544dd55443ffe3ffe440d6f0d3f0cbf0c5f446a6a1e02fe1e43ad454d6dfeb0fedca5d0d0f33dd4ca0cef2a2ad3ad3ad543ad4554cad45d0c9fdd4caf4fe3ad3ad543adcaf3fe8bfedd3ad4d548ca554855aefe8afed8d544dfe54adfe5403a1d4ddd408cad0d44014dfe0eaea6bfe0545d1e755d86fe3ffe5afe35485fe57fe3d442fe454545543a3a354773445bfe0e3a41e746afed441485fecc1442fe5bfe453e442fed5d4d1e45bfe4d2e454341efb6680fe80fe57fe30402e4d4cfe00d432e600e61e0ad0e46606669fe1e677d4d56fecad411d]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 1573 [0x4b08181479a700818147b8a6d703147a6d705178472861d032517f8287031672870383d517f828703181728700818147768008181470327f2f5147aee0325147703aa1647705a2181477c6d032147597008181477014d085147b8032f2d147032f2d1647f9032f2d147032f2d181476903f2d514703f2d085147298870324729700818147703fad514770390d1647a1d7021814769a1d7051477008181b947b882d03214782d0321647f982d03214782d032181476982d03514782d03085147e7d70321478874803247c4d703214774800818147dc70351478a7325147987032167987032181769987035179870308517032e4e516703cb164770a82164770a8272d14799d70a8514770a847d514770a82181476970a8514770a808514761d32d85147e86a3251476a325d91476ac62f3251476ee6a3251476a62e325147fed6a3251476a325106e4791e6a32514770325d1467032ad8147da703d81477031b1647703d81e0d4788703d8147b870d70314770d703164770da9705147b86a031466a031646a96a0351476a03517847f96a031466a03181466a62e035147fed6a0351476a035106e4791e6a03514750e6a0351476a03b3e5147703b3e5147702cc514798732d85177a82d851476a68325147296a3251476a4832514758032a216da580321656d58032167580a92f321674cd5803216758bcd03216758bfe032167,0xa82d818147980a82d85170a82d85191d711d0a82d81470a82d8ba147f0d0a825147299832d851738031b1647d4d61d03251787e61d03214761d0325d917a0e7032a1477032a75e14761d0321647f8da70314770383d1647a9735b5147036c2f251470f82f325147262f0325147702a217847da7021784770fb517847735b5178477041d21814761d03218147b4d70321478870306d1478832e03214788f87031476961d03514761d0308514770085193d47702a08146c3d7031647703ca1647763d3085147748d3085147a3d700817847700817820d47b87008178477008178647c3d7051784770ca5178476b700857847704b0857847e8700818147700818d914788700814670ca08181476b70081814770]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 258) (nx := stop_x_5) (dH stop_P 223 369 [0xd61d3a14fe3a06fe15b3a5b13cccc30a1d7a333a0353a3a0e413441f5fe30101b1fe301454adfe31610cf4411610bfacfebabaabfe36610af0e43510cf40a0a4486fe3bfe000a104f1eaa2c108f107f003fe03fe0afe1e04409c004dd4109ffffeb7fefcfe4401e40ffe4aa1e4d24a4ad0dd00dd40e022d43a3a3b0e4a774dfe6afe26bfe722103f0d7f770affd4fdfe41fdfedb7fe0d6f3060e4d0e033b0fe3600b6fe0b6fe60d53fcfe4b3fe0d3f3069fe44fbfe0d2fabab68fedfafecad4b5fe20e0d06dfe30330fbffafe056fe2a4a4a0d4a3ad5e4a5500d0f3c01b3feb4fe0cff04fe060600d0d20cefec012200400a4420a44ad0a42db2fe53e3ab2fe8dfe0f2f8cfe0f1f40f0ff9fedddd455d55d454545d44d40e5475542d70e5affed06f8fef7fe2d7a7a42d443ffef5fe02fe02fe3e3a0eafb1fe6a6a44d6a44ddddd0dcfd44dd4ddd4]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 := dS 1613 [0x8c1470328cd9147d7e0328c147032f03f8c147c0e0328c1470322bd1460328c2bd147cbd03cad164703215e14603215e16470321bd9167da0321b1470328c1b147b3d0328c14776e02cc514766e02cc51470321b9ed14702d8cc164702d8cc133f14786e02cc5147021bcc514702d8cc9ed1475bd0321b14776d02cc14676d024ccc1475bd0324c1470324c8c1470278dcc1460278d4ccc1470328c177d470324c77d460324c177d4703cadd8177d470492cc51470321b5c147021b7951470278d79146890328c147a903225d147a90328c1470321be1d147032a03f1784703225e1784703225d1784702a2d8178470328c17847da02d81784703205e1460322ed18147041d2d818147ea32d818147032f4e1460321b18d917880321b1470321b120d4702a5e1814670d02a2146b0e03214670dda02146c0e032146680328c1476802cc51472903225d147290328c1472988032d847b8032d1d147032d1d1647f9032d1d147032d1d181474803225d147480328c1470321bba1478848032d84798032d816798032d8181770d9803251798032d8ba17032d8ba191d7b8f0d032147f0d0321647f9f0d032147f0d0321814777ef0d032147ccef0d032147f0d98032517f0d0325191d7f0d11d032147f0d032ba1477b9802d85177bf0d025147b80a82d81470a82d816470a821b5147fbd0a82d81470a82d872d147f90a82d8147,0x380a821647380a8272d1473899d0a85147380a847d5147380a821814738690a85147380a808514738b9d32514738c8032a14738dac80314738c8031e0d478838c803147380fc31647b83803fa1473803fa1647380fa517847380fa18146386a03164738c8983251738c8a8251470341d20b5170320b1343f67e80320b16728e03216470329f2f1647da0320b1470320b5c147020b795147890320b1670320be1d14789020b51787e80320b1817880320b1470320b120d47680320b167680320b18170320b5113d7035a20b517032bf2f1647a0d280321672c031c51470321c5823f17036d2f1c51470321c535d470324f2f5147031c3ed51476a031c51470320bd5e1470982f325147031d325f1d476a0351f1d47980332d25170322ed1647ea32d81647e8032]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 258) (nx := stop_x_5) (dH stop_P 272 220 [0x6ffe70fed0d24011ff0f2f0f1f0f0f11eff9fed44d0e4f8fef7fe8efe10e0d00b9fed434541334bd0e60e4b1e64b4b664baa0a611e6fa1e10665cfeaa6d65cfe20e9c1e620efe60efe1e20fe0a0a4b5cfe3e61118f6d0a0a554bd516111e61e16e6100e6100e50e4bd661615eaa0f6faa660640fe40fe5e60e0a2e70a8dfe0e30eaa1e10e0ab2fe1e64b8cfe1e11e62c116fd065fa4aa113f115f25fe54b112fb8fe44fe3d2afb2a32a3a2a341159a1d41142a32a3414149fe3a9a1d11dd144fe6d5b1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 := dS 1646 [0x77bc898025177bc811d02147b8c80a82147c80a821647fbdc80a82147c80a8272d147f9c80a82147c80a8218147c8980a82517c80a825191d7c811d0a82147c80a82ba14798032d1d517032d1d5191d711d032d1d147032d1dba1477b02d1d51470a82d1d5147da0fc32147880fc321470fca825147031d32536e47003e32514702afa2146035dd2164705dd25178470fa218d9147880fa2146480fa2181479803fa2517c802afa214738462f325147b8d3d032147d3df903214738ea32164738ab321647d3d032164738da03491473803fb164738033ed1647038a2f251478ce032514748e03251473802a21784738da0217847380fb51784738041d21814738ea321814738ab3218147d3d0321814788380349147380fb181463869ea351473869ab35147d3d6903514738ea308514738ab3085147d3d03085147380085193d473803ca16473800817820d4738008178647380ca517847e838008181473800818d9147883800814638f82803167382800818147386800818147cee03251470325f2f51473805a21814738590081814738014d085147298838032472938008181473803fad514729385932647380355e514738a1d02181473869a1d0514738008181b94738e7d0321478838480324738480081814738dc035147388a325147389803216738980321817386998035173898030851738983251b97380383e5147,0xa82aa5147e3d0a8251470a8c1d251470a864e251470a820e2f5147880a8245f80a82181470a849218147005da8251470a82ca51476b0a8254689280a82517280a8218147680a8218147e802ada825470c2da82514748a825b51470a8237d51478a0a8254666d980a82517980a82536d1723d980a8251743d980a82517f8980a82517980a8492517f811d0a8214711d0a8492147f80a82ba1470a8492ba14703ada82514743d0a825147e80a82cb54723d0a8251470a82a8d51470a82cb5b94798036c2517036ccb51470a86c251479803290d5178b0390d51470a8290d5147c80310d1647b9d0321647c802a217847dac80217847c8041d218147b9d03218147b4dc8032147889de032147c863d3251472988c80324788c84803247c8c4d032147c898032167c8980321817c898032ba17c8032ba191d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 258) (nx := stop_x_5) (dH stop_P 290 212 [0x5b115b190fe3c3cbffe5e08ffe3c3c130f12ef6ffe44feb3fe1e01e3cd1d2e606fe1d1dd4a4a2e0dd7700befe0e08befe08d0102a35b17a01160601112df4406b8fe12ef012cf116f0bdfe012af12ef06d0610330e12e611ff4cfe00d0e46606612cf11ef0e4d12af7d08fe08fe6d4cfe011440a0a48efe3bcfe171fe126f129f44d0e45bcfe71fe126f40aa0e02cfe2cfedd2daa4aaaa125fbbfeaaaa002eaa0e42eaa6aca772b9fe7aa4b6fe40125f0e4d0e04fdfebbfe46ffe44dbafe4aaa4123f20e0dbafed04]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 := dS 1620 [0xe9803251769980326d517980326d0851743d9803216743d98032181743d03226d517980373e251798ecd325169803d3e25179803274e517b8e980325179803ca2f251798ea03216798ea0321817980327d516980327d25179803f5d51698032f5d517980300d25179803210d517f898032167980383d2517980349216798032fb51740d983251698325b516f8980321817980349218179802081814728980321672898032181798680321679868032181798032513d62c9803251798032aa51798035a25178a98032569802ad3256980c2d325179848325b5179803237d5178a032591d611d8a032460c2d32ba14748325bba14703237dba1478a032ba4623d98032ba1743d98032ba17f898032ba179803492ba178b0310d5147e3d8b0351478b8a0325470300dcb5147e8032cb647032a8d1647032cbb964703c1dcb51478a032cb547e8032cbba4723d032ba147032a8dba147032cbbab9477b0c2d251477b4825b51477b8a0254623d7b98025177b43d9802517f87b98025177b980492517e87b8b025477b03ad251477b43d0251470a800d251470a8210d5147f80a8216470a84921647f80a84925170d3ea8251470a8274e5147f80a8272d1470a849272d1470a83d2f251470a82123f51470247d72d146e8280a82517280a821647f8280a82517d7d280a82517280a8272d147680a821647680a8272d1472c0a825147,0xe8480208184788480208466b4802081847c4d0208146e8dc032547dc0218146dc0251814799ddc025147dc02081814769dc025147e8284803267280c2d32517e828480321878828480324788486803247032803f5147032aaba1476de03251474805a2181478af1e3251478fd8a3251478a32c4e514711e8a325147480320bd54748020818b947f98a032468a0321846698a0325478a032085478af1e0325478fd8a0325478a032c4e54711e8a03254740e8a0325478a03ab2f2547b88a032468a0326466b98032566b98032085798020818169802085181769980208517e3d980325179803c1d251798a5d03216798a5d03218176998a5d0351798a5d0308517980304e251723d9803216723d98032181723da5d03251798035a2f25179803226d1679803226d18179b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 258) (nx := stop_x_5) (dH stop_P 311 254 [0x1a150fd00bbfefcfe0014ff94fe0e041e011dd053fe145f0eaa10e00eaafbfe3e1150f3d0d0d1e0123fb5fe112e0d0e100d1e0ba0e38ffe3075fe130f143411d91feabab6113d2a66074fed73fe2e173fe146f0d352a1d0d9e11e0145f0e0d08a8a001efbbafefafe144f141f330e03144f0c2fe0ddc1fe3d2afb141f2a30d5393fe013ff2a72fedd1efb2a3851efb0e2a333e2a32a3013ef93fe013cf5d592fe5d2e572fe5500ddd04233fbfb91fe0772a3d4e05c0fe137fbefe50fe50fe1e70e0c0fe0e08c0fe08d00137f1e08137f08d0115b105b190febffe0ae60070feb4fe0808ffe130fbaba]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 := dS 1651 [0x470319aa16470319aa5c14768e03195147019aa79514768032b8d1476802e13f514728032aa167280319aa517032703f51470327daa5147032aaa23f1477de0325147015d2aa51470326f2f5147bee032514722d03aa16479cd0351469cd0325147c9d68032647c9d03aa51476807dd21814703eb2f2514710e03251478805a21469905a21814705a1921814759d05a21814706dd5a218147886805a214759d68021814728035a21672805a2517872805a2181694d05a218147a0d05a21814722d05a218147d9d0321647172f032514740d59321647032b4e1647599b032647d9d032181475902fb1814740d593218147c6d02081460ad0208181470b1d20818147034e21814621d0310d51470300d52d5147032a4e1647034952d16472988020846032fad5d9478de0325147032603f5147295902081847290ad0325470324b545d47032aa5145d72803f5d516036cfe2f5147036caa5147036c52d51478a036c25472c0390d51475903290d64721d0390d51478a03290d5473b032b9647020bd18146fce0fcd321470fcd32213f147e7dc52f032147e7d032ff2f1470c2d32164741e032514740d4832164748325b16475de48325147f848325b51703237d164788480334d247884803206d478848004d324788f848032470c2d3218147884803492474802fb1814740d48321814748325b1814748032ead5470582f325147,0x6802795c147f9680279147c968321647c968325c147c902d6825147c968279514768327c164768327c5c1476827c79514775d032164775d0325c14775d02d02514775d0279514703298d164703298d5c1470298d79514718d032181478868031924768027918147c968321814775d03218147c969683514768032ca167b8680324b47c96830851476802ca51787886802081476802ca08181799680081814768019081814701d03216479901d03514701d0319514701d0251784701d021814601d020818147f9d0321647f9d020818147da28680321728680279517882868032172868020818171ee03254668015d2164768015d2d23f14768015d218147990fe03514789d2c0351472c03f5d51472c015d25147a0d032723f147a0d2c0316472c030ed514768043e218147032b8d146032b8d164703cadaa16]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 258) (nx := stop_x_5) (dH stop_P 340 268 [0x4403e16cbfe77fe16bf4aaaac7fed77dcafe01166cafe95fe2cbfe167f622165f2dabdc9fe2166f165fc9fed166fdddd771e143feea700c6fe0eaea77baba7715ffea771e25fe4b4bdd676fe25fe0610ad76fed81414341114fe54dfe15ef15ff5d77415efd77115cf116c7feaaaac6fe3c3c75fe1e62ab6dab66d622c6fe0ea1e7c5fec5fedd5a5aea0e791feab61b9fecaca6bfe2113a1ab4422e10aa103f1e100771e00e0a0e700125fb7fe3e6440e100e141173fe1330eea0e2a112a104e174fe3504efe0e113ef5193fe57a0152f0d0e4136fc4fe0e4135f0a3f134f1190fe0158fd00157f155f5dfebffed13cfabab4d6d92fe1d72fe153f00]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 := dS 1677 [0x280325c1702d50d2802517e82802795172802791647bbd280279517280279aed147f828027951750d2802795172802795c147e8c92832517c928321647c9f82832517c950d2832517c928325c147c902d2825147c928279514728327c5c1472827c795147dbd0325c147dbd02795147032e2d1647032e2d5c14702d02e2d514702e2d79514789280c5d25178971e03251789e2e03251789280279517c989283251728041d2181628ea032181788f82803217283c03218172803242d1817e4d032181478828031924750d28032181728027918147c9283218147032e2d1814769e4d035147c96928351476903e2d5147280305d2167c3d28032167e8280324b57b8280324b47e4d03085147c928308514703e2d085147c3d280251787e8280208181788280208147992800818147280190818147e838d03251738d032164738d02081814721e020818147e82892d03267280a82f32517e82892d032187882892d03247e8280d2d2517280d2d21647f8280d2d2517d7d280d2d2517280d2d2e23f14789280d2d2517280d2d218147ec03e6d2517ec00851784728662f032517f828ec0316728ec0383d517f828ec03181728ec0081814728a1e0326472808dd218147032af2f1647f8280303d16728003d08181478928024d216718d032164718d03262d14705ad32164705ad3262d14760d680325476802791647680279aed147,0x9a027951476b9a0257847889a02081476b9a02181479a0190818147058d20818147372f03251471a02a21461ab2d3251471a327c51478bd4a032517b84a032164a0321664a03251677a4a0325174a031925174a03216474a1a0321671a0321619d78cd4a0325178cd0325119d74a0325126e71a48d325147c91a30851471a027951471a024b57847881a02081471a02ca181471a024b181471a01908181474a032081676b4a0325174a0324b5174a0319085174a0208517874a020818164aec03085174a0208181474a1a020818171a020818119d79a1a021814728ab3210d5172803210d16728ea032167f8da2803217f82802c8d517280383d2167283c032167f8283c32167f828c0d32167e89928032672803242d167280321bd5172803242d62d1701e03262d147e4d0321647e4d03262d14760d2803254750d28032167280363e251750d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 258) (nx := stop_x_5) (dH stop_P 365 215 [0x229bfe189faa010afe0afed0e2d0ddd0170e2a10a0a3a333a3a113eaa3543fe43fe53ffe3ffe55dd55dca9afe85343fe5d32a317ffcefe9afe7ad0fe181faa17bf9b9b00afe0afe1e4ad9b9bddd98fe9b1099fe1e02fed9afe98fecad99feddd5deadead0eeaebcdfecadcacaeaebeb1a4aea7caca272231b347a3b079fe4e078fe40041e01e2aeaea1e2a3344ad0171f97fe78fe173f0172f0ddccfed16ef443fe0171fccfe16efeaea097fe014aa0ddabd0d43feeacaca7cacaba96fe1080096fe00d4032401177fe06]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 := dS 1627 [0x9a13f51470279f13f5147c9ab325147c953d32514703216d164703216d5c14702d0216d51470216d79514703288d16479b327c514703288d5c1470288d7951479c692f3251473c032e1d1470c0d32e1d1477ee032516f4d325b5147f9b0d03216880245e146880de0321478802e0321478812d032168812da2d03217880aad214688a2d0aad2147a2d0334d2147a2d004d32147883c0321473c032120d47880c0d321470c0d32120d4780e02181468802fb14631e02fb1814728d02fb181478840d032147880325b147021bd18146f7d0321814770e0218146889c03246b0d0321816b0d9b03218170d5d2181469b0d5d21814788a2d031924788004d319247ccd032181478802794588c90324603216d1814760e03216472ee03251684dab325147852f0325147c1e03216470192f321460292f32146023e32164749d03085147272f0325147032513f514772e03216475fd03216470ee032516ea0324b5470279ca514702ead18146ea0208181470ab20818147b4d020814688034d0814688006d0814688a2d020814788004d2081478802ca081476b8802084663d020818147048d2081814788024b08467fd02081463b00818146880190845019ca0818147b7d008145c9008181469a9c325147c99a325147a3d9a02178479a0217820d47b89a02178479a02178647058d321647058d25178479a63d325147c99a3085147,0xe52f032164739e0c0d316470c0d3cad1647da0c0d321470d82f32164728d03216474a032fb51740dda032147032013f146da0325b1470492d13f5147990ab32647afd03216473bab325147e83b03264751e3b3216473b1ad3216471fe0321647062f032164751e3b325147f7d0321647f7d03262d147003e3216471ad81d3216471ad81d32514704ad32164704ad3262d1479c81d3251473bb2d325147b8b0d03216b0d032166b0d9b032167b0d03d5d251703d5d251ded718e032dad147032dad113f14760de1e0351479fd60d03514760d013e35147dfd60d03514760d03ad2f254799e60d03254760de1e0325479fd60d03254760d013e32547dfd60d032547b0d03192517ccd0321647ea027951470ab2795147e62f027951470682f279514753d027951479b02795147027]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 258) (nx := stop_x_5) (dH stop_P 396 477 [0x43343fe019ff1e6360416cc0cc0e05efb3319df14fed330a4660d341d0d3349fe49fe1a3f85005b5b0efe0efe4041fcfc40d7a7a547a7a431efb51e2a1eaa0e1159faa0e400e16194f10319cf0eab193f311fed2e31a0f0eab311fe11feab1a1f3119bf66aa660e06fe1dab06fe06fe0191faadaa0e141041036036066771e0a0e466157f129f0e4cacad2155f1035dfe4d15e61e179fe4a1e01e144334411007e1331e02feea19df3111e0ad14fe018ff19af198fd34aa196f00d18ef199f195f0197f0a3f2e05e478fe9b9b77fe1e01e40e9b1e62eaad1d1007cfe40173f16bf1e41e0dddd41efb0e60e55e641339b9b43fe1efb04e1153fbcfe02466aaaa471feaaaa2e10aa10bf000e61e40e1152faa40e9b2eaa191f11e60e40e1c4feaad12eaa18ff1aadab3afe3afedaaaa4d18ef3afe3afeaa41aa9b9bd1fe9b9b009bfeaaaa109f1e11e00e1190f0e1d5ffe108f02066aaaa0107f9b9b3e100aaaad0fe60aafffe3e62e10aafefe1e10022e0111e269b9bd1fe1e00e197fe9b9bcbfe189f66181f07cfe1e00e9b2e600a4f0d1d1d26eab1e01eab1e07bfe66180fde1d00e4ccfecafe005efe17ff001e10e008fe0ffe1e05ffe5efe]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 := dS 169 [0xcfd0300d514749dab32514722e0310d5147e9dab325147032a265e16bde032a2147f62f032a2147032abb2f216032aba2f2147032afb2f2147e9d0321647f802c8d1647f802c8d033f147da3c0321472fe0321647]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 258) (nx := stop_x_5) (dH stop_P 424 37 [0x110e60e2efe0c0c2e0a10df6aa61160e3a0e61efb63e3a606606441aa4]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ (stop_d_6_3 ++ stop_d_6_4))) ++ ((stop_d_6_5 ++ stop_d_6_6) ++ (stop_d_6_7 ++ (stop_d_6_8 ++ stop_d_6_9))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 stop_l_6_4))) (LevelN_append (LevelN_append stop_l_6_5 stop_l_6_6) (LevelN_append stop_l_6_7 (LevelN_append stop_l_6_8 stop_l_6_9))))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 1365 = stop_d_6.length := by decide +kernel
def stop_d_7_0 := dS 1719 [0x4082b03216472b03495147032cdd5147b82b0339214082b03392164082b03bb25140830d2b032514082b03eb2514080325ed164703257d51603257d514767e032546032c13f546e803ac25140803ac25d91408b803ac2147f803ac5147e9e0325147b803ac392140803ac3921640803acbb25140830d03ac25140803aceb251408a3d039217847039217820d47b80392178470392178647f8039251784080394925178408c7d025178470bb25178470bb39251784080a82514630d0392578470eb392578472b025178472b03925178408025ed5178470ac3925178408f4d039251476803392164086803eb2514082b68032514086803ac25140868039251784082903bb251408292b032514082903ac25140803396c251408e8483392547f8483392514084833949251408483bb392514082b48339251408483ac392514084803bb2514082b48032514084803ac251408486833925140898033925178b03392514080a83925147b8380339214083803392164083803bb25140830d38032514083803eb251408380392517840838683392514083848339251408b8703392140870339216408703bb25140830d703251408703eb251408703925178408748339251408580339251758703392510870339251db08b8090392147090392164799090392514080903919251408090bb251470948392514754d0392514703925144d47,0x96d0325d91408b896d03214796d5903251408038ad2516038ad2514796d03bc514709038ad25170903a25147033900d251408039c2f25147ea339251477bd033925140803925193d47f8033921640803e3e251473c3392514703394921640869d032514703f3e2514703f3e392514080c5d39251473b033925140803bc2f251479c339251479c033925140803dc2f251479b339251479b033925140879d032514779d03392514080392795147c90339251408c7d032164799c7d03251408c7d031925140803bb2164703bb4925179903bb2514087a03bb25140803bb251e940803bb1925140803bb39216408031d2f2514730db80324630d0319254730db8033924730d0339192540830d03bb251408033954e251408e803eb2547b803eb246b803eb2547f803eb25140803eb492514087a03eb2547c9e0325147b803eb3924703ebbb251408b830e032147034d2f25147e82b032514082b0325d91]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1365) (nx := stop_x_6) (dH stop_P 166 1516 [0x5e07e0a07ee003ee941d1dc45303303e7a0110e43e0afe55aaaa0444edc0afe0afe541eca0e51e40e299db550e41eca51edb1105e40eca2e50c8ff4fe550a660a57751a20ecad014202212ddc466010110acfe57fe3e3c03e60efe0e61e02e9a3e10e3c5c5c11e04e3c03e6aefe2e63e03e3c03e60efe0e6009e19e3c03e68afe2e63e001fe0e2d9cf2fe01fe6cfed4e6881a605e6221a1a4e3cd661e0229c9c88006842fe3c8bfe5e01fe3e01e01fe1e01e06fe01ee01e80e02e3a9c89c81e01e3c0088fe61e06e6d0e6acfe2e64e0220efed0efed2d9c9cd21e01e9c5bfed25e6dd0e201e6002e21e9c57fed6200887e02e1ba552a8771afe1afeecec770eca20e74a4acaca81a51eec0e84dfe22101420221d4402001e61e05b5b2e07720dd9281a220851c1cba11eec42fe6afe0c0c65fe0b5f225bfe00110085fe7a7a4421220257fe0e73e02e5d5d1e050e00aff2e504e5d4122110e688d6e6d6d5e61e1004cfeabfe550afe2c2c03fe57751eca2d0140e2101d0a442801011082da1a1ad20169fe68fe0e51caa2c2c56fe1c014b542251a20ecad5afe3014220221d0a442855fe45fe01011089c4bfe1a012caca4afeec015d5d5d2e530fe30feebebdebeb885dea2e5ca6e5eaea1a7754a551e65e17e641fe1e66e1051bfe1bfe759ad66705d1a3e53e82e750e0883e0115e61a8811883e12e01e14e71a1a770e10e7,0x3f645d4a0c5f4a4a586fe2e5111e0c6e4a1e5002253350e0dcdc4411e2ce0800e60dcf0023e65e0660e0880e63356e6220be11e31e42e64e180e12253355e11e29e162e124e6dd3e1851a17e034fe053350e00a0a441126600d5e034fe0804e6dbdbf5fe0b1fe9e6000e62241e62e0886e6baba6e640a0a660e2c5baba660d05baba60109d00e1c6efe661eba011040a0a41eba3c3c1eba2c2eba41feba5d0e7225522551af2fe1e1a3e54251c1cba57701ad57711a571155ba4205701ad61c1c41fe1e0753e02e4c2241e09e71e35e12e54cfe569fe1fee12e37e5bd00992200e12e50cff50c8f661e57e109e604c4c3c3c51eec3c3c1a1a0cef440200604e65e5d2e69954c4c505ee02e5abfe568fe5e01e5d1d10d3e07e55b5b110e5b6e65e5d2e69955401fe0106601e5444a4a001fe0e02e61e502e6997e00e55e6dcdc221e67e5affe5f4fe10e62e01e6007e64c4c661c1cba10eec8bfe1a42fe3e50660e10e466556e6542edb1105e4de7d921d10a65fe2d03300e0a6dfe0e4b8afe662c2c0d0f330a1e65fe0113e4b1e03fe45d0e26cfe1e294e4a445d0e4a112e54e289fe2e22e50cffaffe55466457751eca2d88fe01d1e2101d0a65fe6225bfe0101100e0a330a0a0cbf0caf0a0a10e6d0e610e601e60a0a3e61e2c0e0ad0a4c4c662e5ce287fede205ee95773e5d0e7112e5ae2adfede71e105ee29e909ee11e5,0x645303300eaf3a3a0e32e644663a3a9e6453d4d4e43e7a6655e400eeeb556684e42e81eeb5883e544edb1105e46eca6e50e80fe2e6d2660e81e65566ebeb6e6dcdceaea1e8550e8665566221e60e4775eda10d9f0e5d94111e56e62245e13e511551e10d4f4e6553e130d993d97e3c03e60d2f0e53e00a40e5f660af6fe2c5d23e5112e7a7e24e5d550e2f3fe228855001e236efe6dfe440e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 1761 [0xb809c8032140809c80321640809c84832514083809032164083809593251408b809032d8140809032d816408094832d851408097032164080959732514080958032517e803d0d251703d0d21647f803d0d25179903d0d2514087a03d0d25140803d0d251e940803d0d192514086803d0d25170903d0d216408f80903d0d2510809890d0d251733d03216479933d0325140833d031925140833d2803251733d05a2514733d03d0d25170905a25147f803a4d25140803a4d49251408cae03251472903a4d25473803a4d251408703a4d25140854dc80325140854d032d85140854d03a4d2547090364e25140809073d2514748032544d47380325144d40870325144d4080903bd2f251408094832544d47f874d0325140874d034925140874dc80325140874d032d8514080368d25160368d2514774d032544d47090368d25170903da2f251408090a825147e80380d2514080380d25d91408b80380d21473be0325147290380d251408480380d251408380380d5147b8090380d21408090380d2164080948380d25140854d0380d25140874d0380d25140886d0325d9140886d032164786d590325140803295e514786d0380d514709032d25147e8032bc51408032bc5d91408032bc164703284e514729032bc5140848032bc51408703bc5147b809032bc140809032bc16408094832bc5140854d032bc5140874d032bc51408,0x33a251db70a033a251408e83873251408387325d914083859732514083873251b94083858032517380a0325140838032510c40870321c51408703251f1d408090300d25140809ea32514709ab3251472ae0325147dae03251477bd09032514080902a2146f80903216408093c32514709c0d325147f9e032514790e032514709034921640897e0325147032edd51470903242d514080ae03251472be0325147090325167d408099c32514709b2d3251475ae0325147bae0325147090325109d40809a9d0251470953d325147099b325147037b2f251476ae032514750d090325140809027951479bd0325147032ae2f51470989025d917098902164799098902514080989019251408e809280325108092803216408f80928032510809892802517096803216408f8095932514080959349251408098959251470921d0325140809036c2514080903c1d251408e8094832547f8094832514080948349251408098948251470998032517098b03251408]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1365) (nx := stop_x_6) (dH stop_P 236 1466 [0xe651e6553ecbeaea55050e61e5baba60ecb112fba661eba011040a0a46eba110f1eba5d451eea1e50e62eea450eea2e53a3aba588057788158811553a3aba05877d5d3e1a1e6eaea0e1a5e766066331e82e60e82e64e71e644fecbcb6e640a0a0e6baba4251bfe1bfe7705baba64205705d1e1a330e50e72e1a660e50e64eba661e1a1e6eaea03e7661e7662e1a4e64e1a3406603444a4a2e04e75e6dcdc224ce70e61e00a406600a4d77660d2a1d1e0fffe0e61e8440200e61e11e82e12e8ae788332e0fefe00e82d002062d3d00206060e72020e71e0775e00e8533401fe02db0533444a4a001fe52b2b49cd5b15fafa4d9c7e051bfe1bfe51e02e3a58505ee02e5852e84e02e50058853e02e3a2246e06e53e0d1e6fefe00e82e62e07e6fcfe80eef1e8551e8441210e63e03e81e6d4e6fbfe8f8fe82e01e8014241d1dc40103301e7a0110e43e0ffe3a3a0ffe0ffe5442edc0ffe0ffe50e46e71105e45e720d00d7a7a440d22fbfe3a46e70e244660ad660a20edfd7a7a4f9fed0a1bfe0103301e6fafe335e62e4b03fe0a0a1bfed51e3ad0e8112e5ae24e51e60e9f7220e8665566222e62e22e82a1d221d2d70a3efe3553302a10e0a330f7f2e3efed3efe0a0a1103efe3efe7e4b40e39fe0a8cfe755d0e71107e0ade72a1d2202a11d0c0c3efed2202f8fe0ad5e72e87781e2466d1d1d4665b122a1d5b1d0c0c3efedd,0xd11904d39100d1064b4fe4674111eec880e01e85e6b3fe552e10e63e13e73e62e7111eec8801e86e6dcdc22660e8117e75e5b0e1772245e18967735ecb01101ecb2e61611e3a0011005cfe3a117f3a1166112ecb660e166b6fe0a60a0f1f610e62e1112f3bafe70fe60a6ffe0a3ad1eca880e04e822552e2083fd1e7003e722e7661eca8841e87e62e20e87ad8e71101e7a9e24611ff466550e61e85e63e4a0e80cd2e7110140e0c15e0c6e711af3e755354a4a50e61e03e86e62e20e80074e03e71e014419e255353350e63e10e81e30e40e62e10e62e11e71e31e41e71e10e85e6dcdc22660e8113e75e5b0e1772205e10e53553354e10e61e10e2661e10e61e12e70e62e70e60e1881e11e622664e11e75e1be21e1d880e37e62e20e853558987750e64e066111fdbdb6e602e644224000e61e03e85e61122660e8001e70e00a0a440a0a77172e00e73e03e71e01e5000e56e60e371e1a3e68efeba1e60eba2c2c660eba0e1661eba351bfe1bfe751bfe1bfe787381a1e88efe6baba44feba81a0e85d588504e5334e1a06110f2eba0d678e03e66e7212844020060e720255e02e61e01e720d8d2500ee05e6331e82e088115f04e80e02e3afdfe88dfe804e812121aad4b7740a060e03fe0a0600ffed1d1d51fe5b1d2b8fecb011648cfe4b4b03fe03fe113f7603adebebd80eea4e810ef810af1e3adcdceaeaebeb4e80,0xcacad43ecad33d2e43ecadca5e44a4a70e84d00d44613fe13fe6622604d0a4046fe0a4071fe03a41eea8d1e41eea1e8126f8bbfe1e3a3eea4e840a420123f1190429100125f10a44d16fe]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 1649 [0x108f858703517895870325108587030851408a9703251db0870325178db087030851db759703251db08703251b9db08703d851db7a922d0325140822d032517840858032516037dd251470a0327ed514080a032646f80a03251408280a032514080a6803251408290a0325477cd0a032514080a71d032514080a032d85140842e03251473b0325147b80a70321408f80a70351408a90a703254080a7032578408f90a703214080a70308514080a703d8514080a580325170a58032514080a03251db7742e03251408d4d7032514080ad1e703214087037ad25140803251a33f69c03251470320c6469b03251474803250c47032d8510c40846d703251408703251b33f408b8703210c408f8703510c408e0e703251408a9703250c408703250c78408f9703210c40870308510c408703d8510c40858032510c758032510c4080a032510c408b1e032516b1e032514703c2f25146c90325147b8c8703147a9c870351408c87035178408f9c870314770fc35147703fa5147033a25d91408b8033a2147033a2164785d03251470317d251470317d3a25140803a251784703a21814628033a25140868033a25140859033a25140848033a251408b87033a21408f87033a5140885d70325140870317d2514080cd70325140887d70325140870325146e408703f6d251408703a251784087033ad85140858033a251758033a251408,0x70d70351476a0351466a703514770321b51408b3d70325140870324c5140876832d85140829732d85140874832d8514086a0325147b858032165803216699580325175803251e97a9580325175803251787f958032165803218165803208517595803251729580325175803251b97584803251758032d851758b6d03251746d580325175803251f8d7d4d5803251785d5803251758039ad2517583c032517a0d58032517e858032517580325d917580321647f8580325179958032514085803251e94088958032517a95803251408580325178408580321814758032085140828580325175868032517039ad25147b858703217a95870325108587032517808f958703217587030851759587032510858703251b90858703d851746d5870325108d4d587032510885d5870325108e858703251085870325d9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1365) (nx := stop_x_6) (dH stop_P 303 2136 [0x5fe6e4ca90fe158fca8558588548858855410e24fe3ecc44cccc0e4ddcc44d880e4d1e24fe440ecc5e47712df157f78338524fe10e24fe5cccc43dcc0e4140a4ddd06600601ee309ee15e35e44e12e2a1e4115e35e43e101ee309ee19e31e47e11e2d88ae37e233110e833881e2a40e8d10e84011d1d41425324fe53033414ff301e4314ef3160012c3fe302e4c4fe94fe34401675fe3044d4d404d4e4d6e4dca8ffecaddd45850e844858588588548124fe24fe881e414009e401ee05e45e05e40e02e50e03e52e43e01e53e05e40e02e51e01e400de401ee01e81e05e47e0880042e81e05e43e00e3a1e7a73fe0e0a0e455d5505454147f01e3a1e70e20edcd44543e77e8d42e7d70e44e73e422680fe80fe330033026c2fe1e48fe010e600e60e0afe660e40afe0afe660e3a7e6d2e633145f6e61e03fe441e61e44b4b03fe03fe603fe7e62e56e60eca663e5d550111e54c4c3eca144f2eca5e5caca141f1e641e6446d0443e60088006cacad2e4dde46cacad1e69e4c1fecaca13ff13ef6693fe5e422dada53dcaca4a4a88d4a4acacad0e613fe13fe66226d66d48fe48fe412202672fec0fe40a4134f48fe044d4cacadbdb5caca77428252eca90fe12df0a41dbffe312af1ddbdb28202218ffe30d0a4424130f12cf06066044dabefebdfe44129f60d24ddd4dddd2e41eebdeb5e41eea5880eebcaca88588541eca88,0x1fe6a6add47bfe6a6a186f3e401101e406606a0e3b540eea441e5dbdb5db1e53eea5e5885545880588581155dca7cfecaca550e0551eca5ca1e57a7aeaeadbdb5e51eeb5885541880588554deb011060d6a6ad1e4d2e41eca55445efe6a6a185f4401105e42eca0e3b5885ca4caca7745d5d331e5a53e85852e6aeaea48583e5d5dd5d1e57a7a55dea55ca5d57e6a0e52e62eeb2e68e7a2e63e849afe0e45163f414ff0e43ffe4134f2e3a0e6a41e6ad1e6a162fc3fe36a4490fed46a417bfd48ffe4c8fe94feebbefe3ebeb0e4576fe475fe0e40eeb2e3a1e6ad42e6ad4ebdeb3e45515ff4d41eea55caca36a4dd71fe3540e54d0e5d56e8379fecc6a478feca55ca345d446a454d4435454881e6a55db55d1edb35445ca44554ca55eb15ef36a4412dfd46a497feebd334c7fe31abdfe0e3bfe42ecadca3e477ca415cf4771e4a546fe6a4d5d0e3a48e70e8c6fe4d70e8eb0154401054eb011001166a6a9e4beeb58584e41eeb885855e40eeb2e5661eca6e62eca0e63e40e5660e86ecc9e4de077fecccc16bf5e45e04be04341edb1db0d5332a0e8180d4d32a5332e050e0111e42e0801eecc4d04cc54d220423e00e53e01e54c4c1140e02e55e0221e80e02e3a7e2163fcc4410e4cccc4d162f15ef12e4165fc8fec7fe400129f176fecc441d0a13fe4d415ff15cf440a13fe13fe159f4c6fed544d2e4ddd44d3e86a6ac,0x2e7a53a2e546e6ad9e6a6e4d2e49dfed1c9fd5e41c2f1bff1bbf1b8f1e4db8fe56fed1e41b0f1acf1a8fd2fe1e4d1a1f19cfd198f7bfe6a196f02fe444eea446a02fe02fe0e45eea85585885442e02fe40eea444eea5eaea88eaea5ddebeb9cfe2eeb6a6ad0e4d7a7aeaea4eb9cfe85585885caca46ad54d45ddea4ea49cfeebd3eeb1c3f5858eb4bfe85851a0febea4ea45eeb53a53a4eaea1eeb3a3a53a51e7a0eeb2e50e6ad2e6a447e6a4d9e41eeb6a6a4e41c1f1befd3fe1b7f4e42eeb1aff1abf1a6f1a4f5e41eeb197f5efe6aea02fe4eadead1e4ea40eeadea0e44eea5eaea8ea48eaea54ca5d5d1bdf0e5113f5886a5544557a7aeaea4ca5d4e53ad3add1e81b1f0e51e3a7a7aeaea4ca8d6e82e5dea554d55ca5d1e51b6f571fe2e53ad3ad88d884afe556a3a3a443a3a7a7aeaea4ebeb88dd4e84efe8830e8545d5d2e46a6a6eead4e544ea6e53ad3ad556a3a3a444e7aebeb88dd3e81aaf0e819ff0e85d5d55d2e581e57a7aeaea4ca5d6e52e3ad1edbd88ca3ad5e81a3f0e85d5d1e5d55199f886a5544557a7aeaea4ca5d5e5debdebeb55d5ca2e5d5d1e57a7aeaeadbdb4e53ad8d8d5e7aebeb552e8d1e8ca0e85d5ddbdb855855e7aebeb856e85deaea1e5d5d2e5d0fe2eea3e5191f59bfe5500e54e6a7a7aeaea4ca5d4e5440e50e6a190f1e6a41e54ea55cad555ffe4e5111e510e5661e4d6a6ad551e4d,0xdd55d4e77afe77136f225e7137f25772e54d5d451e7d2d2d52d42de95775dddd54452dd21e93a43a488cdfe0e896fe0e8c9fe4150f2e424135f2e8137fd442e2884a4a5750e82fe1b3f3cafe140a0a44195fe10a422d41b2f27fe0153f015dfe0771dbf21b1f1daf42d7a7a442d50fe1d9f20a427742422e43e294a4ad9d9d3e41e2441e2533501101e45e99e202fe402fe41d0f3ffe1caf3ffe402fe02fe453a53a402fe02fe453a53a3a53a5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := dS 1707 [0x178408a97025178408acd70325140870321e0d47e87032181408703218d91408887032147f870318147e86970351408697035d91408b86970314770305d5147e87030851408703085d91408b870308147703081647c3d7035147703ca5147703ca08514086b70308514087034b085140870085178477008181469a7030851408a6d7035147a6d70308514087032ca514086b70325140870324b51408702085178408e8287032510828703216408f828703517f8287032510889287032510828703218140869287035140828703085140876803216408768032181408697680351408768030851408f3d70325140870325113d408703aa51477035a251408b8597032140859703216408f9597032140859703218140869597035140859703085140870b1d325140870314d251408032f2d51477032f2d514082970321640829703218140829697035140829703085140829597325140870390d514770373d25140870325155d408b870321b940870321b96408a1d703251408f970321b94087032181b94086970351b94087030851b940882d032514782d703251408748032164087480321814086974803514087480308514087483251b9408987032517703cb514770a825147703a8251408e8732d851408732d85d914086a325146b8703d8147703d816477031b5147a9703d851408703d85178408f9703d8147703d818147,0xf948032d8140848032d818140870d480325140898032d85179848032d8510848032d85191d0811d48032d8140848032d8ba1408f0d0325147f0d48032514087b4802d8514080a82d8514703a82d851408480a82d851408294832d8514083803d8164738031b514770341d251408e8b52f0325140861d0325147761d03251408e861d03251408e870325d91087032d91ced40870325193d40870325116e4087032a2147e87032164087032d916408da7032147f8703164770383d5147700dd35147703fb5147735b5146703242d514080c82f32514770325109d408fee03251478970325d910889703216408b8a970321408a9703216408f8a970351408a97034951408703e6d2514083cd703251408a970d6d321408a97032e1d1408701dd325140829d703251408703251bed408a3d7032178408703217820d408b8703217840870321786408f87035178408703495178408897025]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1365) (nx := stop_x_6) (dH stop_P 495 1715 [0x377fe32c2c3b5d522df1e83b855d5570e5844a744a55cacad22cf5efe77c1fe774a4a2e5d554a4228f186f316bf30a0e6adefe422227f185f7713ff20e6a0e75d77184f30a440d0183f3d1140adde7d0fe1e8cbfe820e877d181f720eca53ddfe210f1c2f3013adcfe5358fe0a13fe225f1c1f7713efd4220f7a421ff0d0a13fe13fe224f21ef5353340a4d1c0f7766006dd53350110a0a440e51e9dd6060dd5e92179fccfe551bff301421af0101d21cf1bef301164202211e042d0d2001bdf33020bf0ad553e20e83388110e0a81e2421bcf3011001553533453216f1bbf37efe01219f218f1baf776060253214fd2217fd3fe3213f06d2212f0d211fdd55dddd990e5335011cccc441990e76601e998fe16ef52020af6ad47dfe03fe204f1b8f3010110d20df209f6ad4422200f1b7f2a01193fe0110208f7a7a13fe13fe1fff004420d207f3bfe3bfe4d221fef0e0d1b6f3013ad3addd881ddf50331e3a0e50813cf3e84efe88d0e80ad551e21e80020e83ad0e3addd881dcf81b5f8801fe01fe0e80088155f13e3a9c9c0660e80a4423addd1b4f01fe01011006601fcf424d0a442dbfed4a4ad3e0a1e40dee2d4a4addddd1e45e255d9fe1e50e3a1ebf50e3a44d2e5d552c1f1f2c2cd4d8fe2c089f2c5e41eaf2c40a0a755dae70e82fe4e8d7fe1e9f54549c1e8f4e70e3a1e7f21e3ad2244d41e742e71e41e6f20e422,0x1e0fe446ba41d0f301101003fe9dfe3010afe1010354d356a6a455314d1530a440d0d6fe30141010d5fe2a010a101017ff172f05341d10a4530330241fd4fe30110011603fe03fe253f0afe0afe252f240f1cbf30110011623ff1caf3011001160a4d0a4d23ef1c9f30110011654323df54dd37cfe301823df61a9cfe301201cffe171f0a413e6a3e03fe74fe0a0a9efe1c7f6acefe2e6a1e13fe00166f0e1152f02b74fe0e03fe0e4b239f9bfe1a1a62d41d1d4dffe5ffe303300c2fe24af0e41e0afe237f40afe21df20ff0e4dafe1c6f189f40e34400e412e41e0afe142f64aaaa1e4d6a6a41d1d45522df6a40e1a0e42440e21e704d7a40440e044aaaa0e7a0a44550e401e40afe0afe1e7a5444e20e52edb225239f4d0a13fe13feddffe550a0a0afe23ff44559afe3bfe000a232f1eaa42e0ad0afe2e0ae0fea0fe03fe440e13fe23ef442c2c1e4000e451fe41e4b5d223df220e5ca2250e21e751e3bfed220eca7ffe1eca1e590e5ca5ca1e2236f4a4a0a23bf235f042dd000a0a423af234f240e00e13fed4d4dddd44dd9c9c17bf97fe1e0165fc4fe0bb231f22dcacad2e4d1e42cacad2d2d1e422cfcacadefe225f21cf217f20df1e4233f22da3e408e4bb440e2d1e2d47d72e40e7222e70e24499fe7220eca0e4a51a50eca0a1c5f30128901010a0a13fe13fe41c4ffc0101100e421c3f1a01bb3b3d822ff7bfe,0x57277f2268f5b1517fed2a127df7aa4276f2267f927cf7617fe17fe62a0e16205d0330311fe0e58a55885dd550261f4e51ddf5115f6e511fe3a527bf273f26ff266f261f72a35faa1fe272f7265f5fa271faa264f00fe142a3add5270f17fe263f55dddd1e95335990e544d411d011006601e9dd5dd26ef262f2a1125b1d7aa17fed9cdd9c88d0110106fe06fe9c9c09fe09fe9c88dd69c9c01e9c1dcf85b1546220dd69c9c006fe3addddd22a1d20e0a260f2e4b0e2c08bf0a2e4755d5e27e824ff193f3166100ecc25dfcc25af0ecc24ef249f248f230fcc885bcfe1fdf55d4ecc0e3a44d1ecc411406622112440a79fecc5bcfe102a2a125df40321d0a5303300a4247f192f3033006478fe306a6a44dd6a6a0afe253f0afe0afe246f0a0afe0a0a14af0a0a1f3f3a3a1d8f6a180f2e6a01102b14af16611e0afe146f692fe0eaa191f30141d16a190f3010330259f403fe252f03fe03fe0e41f2f1d7f18ef40eba440040e11e40e03fe0e4b0a4e13fe55d422ff6a40e32e40a0e4e0fe258f2c2c42b7ad0e52e222efca24edb223a49e7173f1e8167f41e23bfe42eca251fca1e41e51e4227e2bfe1e47e95e2bfe257f7250f72bfe1e42e7be493e40e5353340a41e253355e4be20e5353340a45e253355e49e203251ad1fe3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 := dS 1762 [0x332d2514080322ed51470300dd851470341d2d851408ea32d85147032d85193d40803225d146032a2d8147e8032d816408032d8d9164080328c1460328cd8147da032d8147cbd03216470321b5d9170321b1647032a5e51470321bd816408032313f5147b3d032d816408b3d0321b514085bdb3d032d8140803251043f65ce025146e80324c5474fd0324c51408e7e032514702cc514651d0324c514080324cd8164080324c1b514080324cd89ed1408b3d0324c5140802d8cc5147024cd8cc5140876d0321b14776d0324c14703278d4c147032d8177d47034924c514087a0321b51408032503f51479c032d851408031921b5140878e032514702d8795147c9032d85140889032d816408b8a9032d81408a9032d816408a90321b51408a90d6d32d81408a9032d8e1d140808d032d851408a3d032d8178408032d817820d408b8032d8178408032d817864080321b51784088902d85178408a902d85178408f4d032d851408032d81e0d47e8032d8181408032d818d9140888032d81470321b18147032003f14670d0325d91408b870d03214770d032164770d8902514770da9025147bbe032514768032d816408680324c5140829b8032d8140829032d816408290321b5140829f9032d8140829032d8181408296832d851408032d1d514729032d1d514080373d2d851408b848032d8140848032d816408480321b51408,0x38c803517840838f9c80314738c80318147380fc351473803fa5147386a03514738c86832514082938c8325140838c8483251408380fc325140838031d3251408380325135d408e80320b5170320b16477a0320b51408031920b51408890320b517a90320b514080320b51784080320b18147032b13f5147680320b517e8380320b5108380320b16408a0d0321647a0d280325174fd0321c5140800e0325147034921c51408280321c51408680321c51408290321c54751d0321c514080321c5b23f1408c80321c51408380321c164083800e03251408380321f2f51408380321cd5e14083803491c5140838c8031c514080321c0b51408480325f1d47c803251f1d40827e38032514083803251333f408380321f1d640838034951f1d40838c80351f1d4080320b51f1d4080321c51f1d408032d4e516032d4e514706a2f251460332d25d91408b80332d21470332d216476be0325147032d2517847280332d251408680332d251408590332d25140848]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1365) (nx := stop_x_6) (dH stop_P 640 1781 [0x66022b0f0e0efe2acf0e0efe660229c9c0e29c222aff2abf0efed26750e72a2a58e28e5d2e5220e5775be2dd225e952aef1e0a1d2e0a220e53351e0a2a9f2a8f2e0abcd0a0a9e2dd1e23e93efa0a110a0abcd0a0a110a0add0a0ad5e4b2c2c0e0a2c53340e4a14afcfcd5757710a453355e0a9e24e410e40e25fafad577022a4f0a45e253351e21e41e0a5e21e40efe40efe42dbdbd01102e4d0e0efe66020e4220e43a0e421d6baba0a0a6611550d14b1d60aa10a0a05fafad1770601bfe1155041660514b4b05b1108f01100efe0efe4b4bd1e3feaaaa1d0110299f0601100e0efe4d1d517fe17fed0110d06755291f0110226102a1722102a10e22a15fafa410df9c5efa2e17fed17fe0a0a110a0a000a17fe17fe8e4b2b0e0a9efe1061d221422dd7aa43293f1003302a1aa33292f011aaaa00aeaa287f27ff440eaadafe44d1eaa13eaa7daaaadd0e711014415e252e2d2e4a5e7be10dee23eab5e15e261bfe0e53553302a15561eaad9fe0e5332e64eaa552e6d1e6d63e0a2e64bd2e61e4bd8fe2c2c4b3362e17fed3e63e4b51fe51fe39fe39fe1e62e51e63e7664e70e2662d7fe52e622555e60e21e66e76e61e23e73d2b3babad1e7170d1286f1d2c285f55757715b1284fd61283f7755dd53350e90a0a440e3a01dd60605e90552a66220605fa279faa26dfd12c1da2fefa5278f4b26cf595fafad50e50fe226bf,0x4a61bfe16622627fe552c9f2e53e25fe0a0a5515297f65504e54550e2a2e545462e5442a66221296f6052c8f550e2a1e5885e2fe64e5455403302a1550efa3e51ae0a4efa2a1faa29cfaa28ef6e0a2e5289f5282f5e0a1f4f0a5118f5aa1efa01100a0abcbc28ef1eaa1aaaafafaaae3fe28ff1eaa04eaa2b0e0a1f3f117faa12c7f10d0a0a140ad2cfafae5fe12c6f100330d25fe25fedd25fe25fed0e0a12aafe4fe0a25fe25fe40a40a40a0ebc2a2f25fe25fe4b2a0f4b29af4b28cfd4bdd2e4b2c25fe25fe28bf2c288f2c281f40ebc40a0a44b116f2c4b0a25fe0a2bbf0a2baf0ae4fe0a0a0e40e0abc3e4b440e0a2c4b332bcf01100e4b299f28df4b3e17fe440e4b1f2f53e17fe28cf4b0e17fe0e0ad4b4b2c2cfa0add0a0e10a0a0113e4b0e2c0efae5fe0e511550e11e255293f663e540fe40fefad1e0a1e40fe01100a0a40fe40fe0a0efa4b4bd40fe60600e2c0efa260f1f1f1e63e22e68e0c2e6e1fe68e70a0a40fed3260f7e07e0abe712baf1e0a0577572b1f50e27fe10a0a20fe5d5be10dee203ee915ee309ee2333e03e51e4a1e75e20fe1e027fe500552e01e5112210e02e51e01bfe61bfe604ee00efe0efed22a6f1e01e0efe1e09cd9c28af1e061bfe1bfe61e09c221defae20fee4fe0e0a14b2b6f5775fafad10e27fe22b3f0a0a20fee4fe52a4b2b2f0a0a5b5b622aef0a0a0efed20efe0efed2d2d,0x54e8fe1e8f1e70e5d22e3a1e7f52d442e72edf0e70e41e6f425d3e77e8dd2e7d22d44e71e2440ad22553e21e82cff22cbf1e0a2e21e4771dbf1daf24d7a7a422d41d9f488dbdb5757720a44202ccf01e6fe042a3fe1102d2f15e7fe01e52def550e3b1e52255225d1e53bdd3b1e0ad11d01100e0a0e3b2e1f3bd2dcf60603b2dbf3b3b6a6a58588153a3ad58802d5d0022dff1e24e54a554e21e853a3ad188053a3a2dcf0110d60d4aaaaadd0e4a11014414e23b3b5e4a2daf3b3b6a6a661e25e67e4a1e85d5d2e5d2e3b0e52255d5531e80a0a40a0a3554b4b60fe3b3b0ad110a0114e4b6a0a5deaea550e32eea55455140434e00e53e01e5112210e02e5341e4a14a05332a1e818032a80530d254e01108220014d16fe0410d20e3a113a3a454240d01d00e0a189516fe10e16fe0a430e0a2a54d54d8853a3ad10e16fe33110e8330e8221e824d110d14916fe553033200a0a85d858116fe16fe881e0a2a7e0de0a04ee06e3a5e20e02e54e02e500ee26e51e01e0a3e00dee21e80e02e3a5e261bfe1bfe3322653350e62eaa661e0a0e0afe0e3ace6334b4e62e4b1e61e0a0e03fe464b3e60e56e62e22e53e626620220e62e288000eea0eca880eca20e61bfe266220e6d]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 := dS 1839 [0xcd0325140838a90d6d32140838a9032e1d140829d38032514083803251bed408a3d380321784083803217820d408b8380321784083803217864083803495178408388902517840838a9025178408380321e0d47e8380321814083803218d91408883803214738034918147e8386903514083869035d91408b83869031473869031647382cd035147e8380308514083803085d9140838030816473803ca5147380085178473800818146e83828032510838280321640838f82803517388928032510838280321814083869280351408382803085140838680321640838680321814083869680351408386803085140838f3d03251408380325113d408382c03514738035a251408b83859032140838590321640838f9590321408385903218140838695903514083859030851408380b1d3251408380314d2514083882d03251408293803216408293803218140829386903514082938030851408293859325140838036c5147380373d251408380325155d408b8380321b9408380321b9640838a1d0325140838f90321b940838032181b940838690351b940838030851b940838683251b940838032f2d5140838480321640838480321814083869480351408384803085140838483251b94083898032517388b035147380a8251473803a8251408e838c8325140838c8325d91408b838c80314738c803164738a9c80351408,0x290fc3251408480fc3251408a95cd032514085cd0325178408034b2f25147e8031d32547031d327ed51408f8031d3251408ade032514768031d325140871d031d3251408b8c8031d321408f9c8031d321408dcec8031d321408c8032d2f251408031dfc3251408b8c8032135d408ebec803251408f9c8032135d4080fc325135d408031d325135d4080e82f32514703b2f2514603fa25d91408b803fa214703fa21647fae0325147035dd25147890fa251470fa25178470fa2181464803fa251408b8c803fa21408eaec803251408c803251d33f408c80fa25178408031d3fa251408380341d25140838ea325147e838ea325140838ab325147e838ab3251408e808e03251408d3d032514738d3d03251408e8d3d03251408e8380325d910838032d91ced408380325193d4083803251433f40838032a2147e8380321640838032d91640838da03214738f803164738034916473803fb514738033ed5147380325167d4083850d03251408380279514738890325d9108388903216408b838a9032140838a90321640838a90349514083803e6d251408383]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1365) (nx := stop_x_6) (dH stop_P 756 1442 [0xaa0e48eaa44d40e0a0e2d4a4a3e744dd2d0a4550a0a55000e0afe0eaa46eaa0a0a0e4b40a0a2c2c44000e03fe0e4b542e21e50e4a531bf0dd2d0a2cfe2cfed31af00e0a31ff4b2afe2afe0e2cfe31df0e4b2c0a0a2afe2afe0e05e4b4451e0cd2e231cf1e20e52e4a50e20efe0efe2afed0efe0efed2d2e29c220221e00e2dada2d4a4ad2e2afed1e2afe9e2317f4a4a316f312f30ff309f306f1e2afe7e202e218e20e486a0e8318f2c2c360fe6a5deaea850e3a0e52eea0e86a6a0eea8eaea6a88ea317f77eaea6a0e5ca5d55caca40a2dbf6a6a0e3b316f422313f2daf6a6a0e3b775d0e70a40e46fed02d9f3d1123a47e72d5f0e85577d2d8f1eca2216f308f30df3a107efe0a2cfe214f312faa4213f0a4212fd0a2afe2311f0211f95350e46fe0a4d06600625530df0140a0a441d30ff0142244104200d900d200d1304f03a40e3a44d221e30e48660e4210015535332ddfedcfe1030bf30af06600258fed2309f220fd221ffd521ef046fe3255303f3bd44b4b2fdf010110d306f302f4aaa44222f9f010110301f4a0a422f8f420e0d300f0c0c2afed222f7f1e02fffd013ad3addd8d3a3a2ebf1e80aff1e80331e3a0e5082caf4e83a43a4544d22000e483ad0e3addd2eaf4e80112e3a9c9c0660e80a4423addd011006601fcf4d0a4dbfe0e52f0f55441ebf50a455d3e5d42f1f44e9fe0a2e41eaf42ecf54851e9f,0xe9fe42c0e17fe2c2c1e64e75e67a7a0eca3e7660e5d50e70112e50eca1e7341fbe71e632e64e50e62e43e7551e641e6446d0443e60055e8fe147f9c9c677d2e4dde41e71e68e43e76633ef2e42edf1e43e7d66d7608fe08fe6622673fe044d52b2b4101e4147f0774608fe08fe6622632cf2e9f316613a338f0e3a32bf326f323f8844e81e2a55664118855911093f337f0e093f32af325f322f1e944551e2a55669d58110332a16fed336f55d329f324f321f88553e16fe0e3a44112211660411449550320320a03300a4320f03300603b3b05fe05feaaaa3a3aaa32ffaa4e0a2f5f0a0a3a3a1e3b0115eaa0a0eaa0e0a6a0ae7fe330dd0a1d13a1003304b335f4b32ef0e4b2f4f4b4b0a0e2cfe2e4f334b0114e4b441e2cfe554b4b318f3b3b1e4b2c2c0a0a0e3b092f0a40a0a1e3b441e0ad44334f2c2c330e4333f440cd2e4a32df22327f420e52e4a440ad7e72d0f22e40e53533255dbdb5353320efe40efe424420e4244222e2fdbdb20112e0efe0660e2442030a42e1f36baba601104baa011053a3a455312d10a402d0401100a0110538921d10a403300efe0110064b4b32ffaaaa32ef31ef0110060efe0110060a4d0a4d31df01100654d822dff361a2013e3b4e4b2f3f0a0a1e3b1e2cfe0113e4b03fe03fe0a31bf2def32ddd21d1aa431af0330aa328f3eaaeafeaaaa310f307f42f2faaaa2ddf33aa00aa0e15e,0x57577152b2b47d577052b2b4401054011000e61e71e64e40e70e62e48e70033003e5441e71412a2a053340edb1db2e0522fe1e0552e01e53a3a1140e02e532a0e7170140d01d04410e41508fe4414540660067752b2b410e22fe044160012044757122fe22fe770e4140e00e45e05e47e70e02e500de401ee003ee961bfe1bfe335526340f53352e60e0ffe55661e42f0f73fe5660ffe0ffe6e6d4e633342f5e61e4651fe51fe441e61e4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 := dS 1725 [0x7f90a821460a8218146690a8251470a820851472803a82514086803a8251408e8480a82547f8480a8251408480a849251408480a825b947980a82516980a8251470a825191d611d0a821460a82ba1468b0a8251470a82cb51472998032517298b0325140829032cb51408290a82514748036c2514084803290d51408c80310d5147c80341d251408b9d0325147c80325193d408c8032a2147e8c803216408c8032d916408dac8032147c83b03251408c89b0325140889c803216408b8a9c80321408a9c803216408a9c80d6d321408a9c8032e1d1408c808d03251408c85fe03251408a3dc8032178408c803217820d408b8c8032178408c8032178640889c8025178408a9c8025178408c8f4d03251408c80b82f3251408c80321e0d47e8c8032181408c803218d9140888c80321476bc803251408c80324b51408c802085178408c81a03251408c8680321640829b8c8032140829c80321640829f9c8032140829c8032181408c80373d25140829f0d03251408b8c8480321408c84803216408f9c8480321408c848032181408c898032517c898480325108c8480325191d08c811d480321408c848032ba14087bc8480251408c80a825147c803a8251408c8480a825140829c848325140848032d1d514080fc321647990fc32514080fc3251e9408a90fc32514080fc3251784080fc32181470fc320851408035d2f25147,0x48032bab94798032ba1698032ba147032ba191d6e88b03251408b88b032147898b03251408f98b0321478b28032514088b68032514088b03251b940803ad3251470383e25147e88b4803254088b480325b94088b980325178b98032514088b0325191d78b11d0321474803ad325140843d4803251408e8032cb51408032cb1647032a8d514728032cb5140868032cb51408032cb51b9408e848032cb540823d480325140848032a8d5140848032cb5b940898032cb51798032cb51408032cb5191d7032cbba1478b032cb51408e87b4802547f87b4802514087b480492514087b48025b9477b98025167b980251477b11d021467b8b025147e80a825147b80a821460a821646f80a8251470a849251477a0a8251470a8251e947d7d0a825147fbd0a821460a8272d14699d0a8251470a8247d5147280a825147680a8251470a8251b94754d0a825147f803a825140803a849251408d7d0325147890a82514]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1365) (nx := stop_x_6) (dH stop_P 839 1916 [0xe82e01e8261f555e3370f336df1efb4e81436cf22911914436ff214e00e18e3c36ef136bf14e0d3344d22901d2a3a3ad332a9044d22d536af1e23e5110e0a51e2366f16615369f5365f552f6f54e22fe1e53a3a1140663e54033006442b2b0ffe368f2e0a2f5f0a14af5cfe0ffe1e2b01106a14af16611e0ffe343f633cf0eaa014d41d12b01033008fe367f42f4f44348f3340110e40e08fe0e4b54e08fe880e2577220646ba4101008fe0ffe101041010510108107f001100608fe08fe368f0ffe0ffe367f01100601100654d54d01100601761a20152b2b49c10cf5411e53e08fe0a2f3f0a74fe1e2b1e08fe01106a74fe0e08fe0e4b0116422d41d1d40103300340f440ffe0ffe44361f360f42f2f44347f3340040e11e41e0ffe33ff64aaaa0e42b2b41d10a012d551010a0a4401011044dada257722fa279f278f277fd06276f0660062a110e52b0ffe358f286f2c35ef2b508fe357f285f577354f284f508fed35df7d08fe08fe353f033ef283f5d5d2ebf2e50331e50e3a0533df5e535cf35af352f734ef52b35bf7351f34df52b359f350f434cfdd508fe34ff34bfd7d08fe34af9cdddd2eaf0e9c346f889c011015b5b0e3a0660e9c54dd06600660dddd2349f20dd5dd2dd551e4d4e401101e406602c2c2f1f40a0e2b452b2b4577075711554177054011060d0e455440e71105e4ae75470eca661e71e65e7abe7,0xe02e3a1e03e09fe03e09fe6e14fe38ef03e06fed04fe04fed1e01e06fe5e006fe2e039cf00397f04fe04fe395f0e02e06fe355f2fcf269f9ffe8e00e62fbf202fd886e600e689c9c10e688d0389f66003e65e0d2e60e09c6682faf201fd1e3add8d3a3ad4e81102e3a9c89c0660e9c3ad3ad3e80112e3ad8d80660e89e3cd11d06e61e9c1e00e63e04e8fefe3e1d1d660e83404fe38df066006603444a4a004fe38cf6063e04e62e55e67a7a22662e52e04e6388f01fe1006e6ec6ec61e01e89c9c65e04fede01e3a1e0354f3a268f3a0e02e3a1e03e09fe2e04e09fe6e14fed03e06fedececd1e01e06fe5e017e0200387fecec386f0e02e06fe353f2f9f267f200f8e00e62f8f1fffd886e60e02e6889c9c1e688d0d6e64e0440e61e00e60e09c6682f7f1fef5332ad3a3ad0660066032a3ad1afe1afe0eec660e0880e001fe01fe2e8374f0e10e00e8d37cf04fe04fe378f20373fd08d37bf04fe04fe377f375f0d02883e0d9c1e0371f1e17e03add3a00ee02e3a352f8266f85e02e3ad8d1e01e81e01e3a00d88d3e01e83e02e3a373f8375f1e01e87e01fe3e01e01fe1e03a14fe14fe3a01ee01e80e02e3a351f8265f85e0d88dde01e81e0350f8264f80e02e3a1e03e09fe1e03e09fe1e01e3a3e0d88d1e01e06fe01ee01e80e02e3a34ff8263f89e088d88d1e015b5b13e089c9c1d0e0d88d1e015b5b1ae0d9c19c0,0x1106e7a666e52e63355e64e05e42fef42661db3aafd3e01e80e0552a2a33e0855358858853355334db0e0dbdb1e088001edb0e02e7a3e037730088007a7a001e7a6e011552e7a57a7a43a9f376f2dbdb057a7a43a8f375f194a3baf27fe27fe221d2d00e0a333b9f1e47fe1e047fe47fe8e03b8f40a0a10a7dfe5d0e4a112e58e25e533224887223d2115dfe02d14a3b5f374f50c0c3b4f2373fdb3950c0c3b3f44a4a02372fd3b2f371f3e032a2a39e05350e800853588533532dbdb884a0e01e4a1e03e0c6e0774a4a0e8d0e0d33d1e01e47fe003a3a6e0d4140e80e00e81a1a0e81e5b3aaf888e01e73acfababba01fe02d08d3abfababba3a8f4a4a001fe771e0d11e800ee03a49fe49fe3a0e02e3a35af826ff81e02e3ad8d1e80dee01e3a00d88d1e83e02e3a223a8f1e8be05eab1e01e81e0359faaaa81bee1d2e088d77d1e019a9a1e3a2217e00e3c1e02e639bf3c885e3cd1d2e689c9c15e04fe01ee01e3a1e0358f3a26df3a0e02e3a03e09fe1e03e09fe5e3c0e09fe3a5f3c3c3a4f1e06fe05ee039af3c3c396f1e06fe1e0357f2fdf26cf204f1e004fed0e01feecfe04fe3a0f399f01fe8801feecfe01103e04fe066089c9c804fedecfe1e01fed01104e04fe39ff6060889c89c81e02e68e14fe3e089c9c19e3c1e0115e09c118012e04e6398f01fe6006e6d6d60e89c9c15e04fede01e3a1e0356f3a26af3a,0x883e0d2a1e3a3b2f1e87e01e11fe00ee02e3a35cf827bf85e02e3ad8d1e01e87e2ad88d3e01e83e02e3a3b4f841e01e807ee2a05eeba9e2a35bf8a1fe82e04d4122fe11e03a2e7a6e01155440e7a001e7a4574003a2e7a6e0112210e02e7a885773343771d4e6fe11401540e7a40edb]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 := dS 1705 [0x34925140848325b51474834925b5140803237d51474803237d514080182f3251473ee0325147e8480321847884803246f8480321814084803492181408c4d032146e869480325408480305d2514082cd4803251408e848032085408c3d480325140848032ca514086b480325476b48032085408480208181476948020851408dc0325147dc0320851408e8284803257e828480325108284803216408f82848032510889284803251082848032181408486803216408486803218140848032513d472c480325140848032aa5140848035a2514088a32514648032555d47f948032b9474803218b94769480325b940848032085b94088a0325468a48032547b848032b94748032b9647e3d48032514084803c1d2514088a0325147b89803216980321667a980325179803251e97f99803216980321816699803251798032085179803251b9798a5d03251723d980325179803226d51743d98032517d7d98032517980393e251798ea03251765d98032517e898032517980321647f898032517980349251789980325179803218147699803251408980320851408289803251798680325170393e2514798480325b9723d9848032510843d98480325108e8984803257f8984803251089848034925108480325b991d798032516015d25146480b1d3254711d48032b94711d9803216e848032ba47f848032ba14084803492ba1408,0x36c290d51408f80373d2514080373d49251408fbe0325147280373d251408680373d25140803ed2f25147034925155d729e0325147e3d0321647e3d034951470322e2f5147b803c1d2147f803c1d514759e0325147032813f5147e3d03c1d25140899032b964703fd2f251473b03251b940869e0325147027951b947c903251b9408890325155d78903c1d251408f8a1d03251408a1d0349251408a1d890251472ce0325147f903c1d2147a1d0218146690325155d40869a1d02514784d03251b9408032085155d4080320bd514703c1d0851470208181b9471a03251b9408e3d68032514086803c1d251408e8480300d25408e84803210d54084802ad32547e84802ad325408480300d2514084803210d514080fcd32146e848032647e7d032146f84803216408480383d2514080c2d325147480c2d3251408480349216408f84803492510848032fb5140840d4832514740d48]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 1365) (nx := stop_x_6) (dH stop_P 964 2113 [0x7f3f3f3eef1e03e5fa4fe2a2a5e0400f0301f208f3fbf3f1f1e032a2a30e0400f855858850e0d0d1e032a2a35e0dd0400f0d0e05858300f207f85853faf3f0f5e3d33d3e01e5002fff6e53ad3addd550331e3a0e508d2e83f6f2e85d5d55d2e50331e50e3a05d4e53ad0330311fe0e3a8a3a3a553add880dd7e83edf0e85d5d1e5d50331e50e3a05d0d0e53d9f2e53e051e02e50e02e5d5d504e53e02e3ad8d00551e8001e800e85d5d330e3a58550e8a2e58580856e80e32e2aedfe3e3dd33dd2efb2e52efb0e07e3d3d1efb4e57e33def333dcf3e0a5fe333d3f005e340a0a41e01e35d53d8f5542e50332e50eec5d4e5001e5d03304e8a3d7f50d1e5d55d1e5221e500e53e051e02e50e02e5ec5ec502e54e07e2ad2a2ad1e03003d6fa4fe2a2a3d2f005e2a42241e01e2a4253355884533530d8225425d5d331e02fe53e83302e3a5850583e5d5d055d33e5d5d505d7e51e37e07e62240e82e63e81e0d58e853c2f3aef37ef4a3cbf53c1f3adf37df7a83caf3c9f1e03e80e8a1e8d01e53c0f3acf37cf305d008d53bff50d03abf37bf032e70e8d34e87e01e8a01ee02e58585e02e3a5850e02e55e3c1e03e04fe1e01e04fe01ee01e51e02e58581e05e79e8331e0d10e01e13a3ade058585e085850e02e51e03e8a1e07e8a00880e02a2a2e3a3b5f5b1e01e2a0e82a3c0f8a8aba378f03b4fd08d3bff8a8a40d0ba377f,0xe0a00389f003e35501427f403f1e0a60d0d00e3afed01100112e0411f306f20df402f3d6f00e1a1e0d102e3afe424f421f00e20040e020e011400f7a7a4420f20e042d6e0dd0420f0305f20cf0053350e0554416e0d1e01266dd0e040541df851e83e30e571e541ff3349fe49fe39bf0370da5fe6b6bba39af2c2c353cfe1a399f35d885baba388f035ececdda4feababbaba387f773013d3f6b6bba396f1e3d011417f3d2fababbaba386f1e2a5e7edfe880e34e83d0f2b2b4887394f04d02a13cfffafadd220e82393fd663cef1c1cba11eec601ee309ee19e3dddd1e02e351e7be8331e0410f10e00e10e3a774e1411f1e040ff12e01140ef1dd40df2e533552a2a11e7d11d11d0d0de9533552a2a1dddd0dd01e9003cdf0e83c8f0e83c7f0e3a3c3f0e3a3bcf03b6f03aff0e0381f03e8001e1333e0406f10e03e11e3a333e11e055405f1003b8f00113fff332a3bdf22392f1002e6fe0103fef33443b7f405dfe01391f2e3d11d1100113e02e2a001e1001e19304f920bf1e01e35e90e17a7a2240bee053a53a5e03a53a50e02e503e8a1e09e8a2e11fe01ee01e11fe1e035ef303fa2fe20af1e01e11fe1e03fdf3f8f3f4f3eff1e03e6fa5fe331e09efb3e085535884e31e0335e053388335de053a53a5e03a53a50e02e51e03e8a07e8a7e00e11fe2efb8a2e0402f2e02e11fe35df302f27df209f5e01e11fe3fcf3f,0xaf218f661152e61e721e1f7fe3553359b0e6335de1440f4e611412f066211558e13e41e7221e9b5e121e6d1e6212114141e11e00e1411f309f217f53b5fe7747721e727432a339e73ccf5e81e1005335b5b385f1013e0f33443bbf4027fe013a7f2a2a13dff332a22fe2203bef223a6f5e8ade01e3a3e0d3ad3a2e02e3a3e02c3a2c3a2e02e3a1e141ff30e02e3003baf11e03e32c2c015e6bde01e53e05308f5210f3e01e53e0d5d52e02e53def6b6bba3a5f00a43bf03ddf7a7aba2662260e7ad0e7a430f7a7a001e7a1106e7a66041ef7a8811bf6bfe27a7a103cbf7a7a3c6f3b1f384f2439f438f3dcf6b6b40435f0ba3a4f436f5444a4aecfe027a1042ef663dbf0c0c4d660260e3ad3a42df3daf0e8550e841e811566411880e5930eaafed10e9436f50fe9aafeaafe42cf663d9f53caf50fe0e5aafe3c5f9d443b0f383fd80e50e0cd4a4a001e4a1101e0c8e4a774a4a0e83393c9f0c0c3c4f44a382f2e0ae2a1e09e17e09e31e08e1429f41df2a0e00e1a2e05e2a1e7431f3342ff4e0428f0041cf3341bf360f307f27ff20ff9e046e038ef1e04e3d1d2e100fe1d100cfe0d3d8fababbaba38df02d0d0ddd3d7fabab444a4a0238cf5eabce0426f3eab1e035ffaaaa20ef0fee11a57a7a427a7a2238bf57a7ababa689044a035429f1a425f0d150c0cbaba60102d00e58950c0cba54a4a0238af1e0404f301e3000,0x42e16613554a4a14e67e17a7a22662e50efb0eec88ecec1afe1afe337a7a00ee32a65503e5330e5228e32a663e50e3be2a6e4a1e51e35e12c2c1e3ae103fe03fe00433220e32e4a54e4a4433225e38e22e55e39e10e50a047e12e343e53e366551e30e7a41e51e36e7a662e50e6335ce15e4066261e11e3443e100101011441f003ee3be0d0e015e001ee35e01e9bbe621140100112e03e12e64e76e17751e75445742a0661122a0e54a4a41e1554e1771e51e30e72e31e11e76e17a7a2243e75e38e11e72027e117ee2a730bf7219fce125e13553343e13]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 := dS 1780 [0x1476959020851408591a032514080ad03251470ad03208514085968032164080b1d3216470b1d3218147690b1d32514080b1d3208514080334e251470b1d328ed147e821d03251408b821d032147f821d0351478921d03251408f921d03214721d0308514721d6803251408dee0325147035c2f2514721d0b1d325140821d82e032147e803252d5140803252d1647032a4e5147034952d51476803252d514080b1d3252d5140803252d8ed14721d03252d51408f80314d2514080314d492514089ae032514789014d25147014d208514789e032514729f80349251080324e2f5147290279514729890325d9729880324629690325d9408290305d25140829032085d940829032ca51408290324b54729020818147032fad514729e8280325729f8280325108298928032510829f3d032547292c0325140829032aa5140829f959032472959032184729695903254082959032085408290b1d32547298a03254729b8590324729590326472921d032514082903252d51408f80325145d7890325145d7690325145d408032085145d408680325145d765d280325170327d514603f5d5146b8036c214779e032514789036c251408f9036c2147036c08514703255e514728036c25140868036c25140859036c2514082959036c2540803290d16470323e2f51472803290d514086803290d514085903290d51408295903290d5408,0x2c94d03251408680782f3251408a0d6803216408a0d68032181408a0df3d03251408a0d0325113d408a0d2c035147a0d2c03251408680320ed51408680343e251408032aa16470319aa514768032aa1640868032303f51408996803aa51408680319aa5140828032aa51765d032aa5140894d032aa5140822d680321640822d68032181408f3d22d0325140822d0325113d40822d03aa514722d032aa51408c9d680325140868037dd25140833d6803216408035a2164799035a251408035a1925140859d035a251408036dd5a25140805a251784705a21814668035a21640868038c2f25140859d680325140868036dd2514086805a251784086805a21814728035a251794d035a251408a0d035a25140822d035a251408590300d2514085903210d51408f85903216408590383d251408d9d032514759034921640859032fb5140840d59325147032b4e5147599c0325140859032e9647599b03251408f8590321814085903492181408c6d0321465984d0325140859020818]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 1365) (nx := stop_x_6) (dH stop_P 1090 1583 [0xa33454f1e52fe1e00a453f52fe52fe9e010a0a42c2c51e0cd0e4a112e5ae25e5d1e5003e4a1e53532247735327a7a770053351e00e52fe0e500557e03e90e0340660e53444a4a0061e02e75e67a7a2243e72e02e64e71e6703e700556e0440e6000e6000e7311f224f4e32a885e36e7a6600220044ade2a0e3ce4a3344a4a0e816e02e9b8e642215e01e54e3000e61e34e1eefe111e3361f310f287f21df09ee147e1005e154a4a7a7a1309b451f10e56554a4a154e05544cf2e6221e09b9bd3e66e144ef1130ff21cf0e9b8e64410e211001d0e633502ee12266030ef21bffbfb83e50e88a8a0e3888a33088ecec333e73e85534445f41d12a144bf7d221448f2331e11e0410f01e144ef77111e70e040ff0140efdd040df1e77e81ce2a446f1442f1e12e0333e10e50e3a406f04e130df2c333a3a2e1444f00405f01014443f4195fe101a3fe221447f21e30e52a2e57e366552e14e60e52e13e61afe1e85323340e63351d9b0e32a2e5110e5111e5d662e36e2a44afea0efb5505501ee309ee15e35e401ee10fee2dae35e25e3be13a440507e1332e7a43e56e34e7a662e5064d45745e39e13a440209e1338e1443e688000e63359e161e15e4266030cf416352e828484d457010144d40a3fe0dae31b1b0a3e3be1444f140a0a00a21af1e3221e37e0c9e26e5352a0e3a224882a2b2b225d2d2a2a1012a95fe220d22a1d,0xba6646ef6bad770766ba100e6d7046df767746cf477246bf3e3c26fe5e3c03e622467f1a88006e14fed1e26fe1e1ad66d1e26fe1e71e62e26fe662d27d466f0e1a0e766417f1e26fe7313f7227f1e726fe468f06ba32a57711ecec469fea770eca280e722caca26fe5467f550d26fe5a5ad2e7466f0e766465f766ab7464f7463f2e1a1cd330e02fe77d77d1cae7d3cef6ba1afe1afe6d2d8fcacad181f2144455f4016fe02a112acc220456f28a40a00a462f06ba7a226605d545df55b9fe52e7a1106e7a662e501460f2c8a4453f4045ff045cf0e64d66042265d545bf5580e5440e61e5d2e4a112e56e4a2e50e3a0e2a1e1000e145ef000e30104411d1533a3a0e2aaa44202d00dd7ab44244a4a05eabce045af3eab111e07aaaa226f0dee13a4600e53fe002e144ef00312f225f458f1a1a0e0d102e53fe459f2204400e200116442042530a13fe63e044df0e053350e03a3a4414e022112d004403a3e30031e05e340a0a41e02c3301e32e2a00458f005e2a42241e0457f8e7277435d72255e06e622452e0d66e71e2a7e02e4c5749e7534d41cc1551e0551e7a6e0aaaa11440e7a001e7a54542e51e7a557a1e753544574551e0551e7a6e0221120e02e7a00552e03e4552e00e42277233451e7a44557a7a451e7a1106e7a662e52e63355e64e05e4166277532334551e055007a7a001e7a7e00e92e7a3516fe221d20e,0x3d0f7a4557d47ef32a0e717060fe48cf0a2dbf6a6aea722464f2daf748af6a6a5d478f2d9f479f5d775548bf0e5476f75475f32a500510d2dea0eca0e53efa0a110a0add0a0a110fafa0ad0a486f5e4b480ffa40efa0a228f0ad10e2550e0ad2d2e2d47ff09bf883d480f40a477f3babad31e7170ea40e5847ff455fad30e75a0e02fed55be72a144bfdd250fe2a33cff0add552d4477f186f474f33b3b77ca463f185f7472f4a4a184f46fe54d183fd5d3e7d0fe55473f5d70e545eadd554d32a5330d0660e544feba6110fbaba3e1c6e60a0a40eba26fe26fe3e6468f2eba6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 := dS 1864 [0xfde0325147a72f032514768031921640868031925e9408996803192540868031925c140802d6801925140868027951476801927951408680327951408c968325147c96831925140868327c51476831927c5140875d032514775d031925140803298d51470319298d51408a96803216408a968032e1d14086803dd325140868032fdd5140889d68032514086803bdd2514088868032147996803218140868031921814086968032164089969680351408696803195140868034dd2514081cd680325140868032081640868032ca51768032ca085108abd6803251408680324b5140899680308514086803190851408680208517840868020818147696802085140801d032514701d0320851408f9d0325147f9d0320851408286803216799286803251087a28680325108286803251e9082868031925108a92868032510828680325178082868032181769286803251082868032085108f3d6803216408362f6803251408680328f2f5140865df3d032547680327d5147680327d2514086803f5d514768032f5d5140868030a2f25140819e68032514086803dd2f251408280325113d794d680321640894d6803218140894d032513d473de680325140868032d03f5140868015d25147680315d251408992c035147a92c032514082c0325178408035b2f251472c6803216408992c6803514082c6803195140865d2c03251408,0x28020818147692802085140838d032514738d032085140821e03208514080d2d25146e82892d03257e82892d03251082892d03216408f82892d0325108892892d03251082892d0321814082de280325140828032e03f51408280d2d251472803d2d251408e8280325e8d7f82803251e8d0809e28032514082803cd2f251408892803251e8d080ce2803251408a9ec03251408ec0325178408ec03085147038dd25147e828ec032510828ec03216408f828ec03517f828ec03251088928ec032510828ec0321814086928ec035140828ec03085140828a1e0325140828038dd25140803203d1647e82803203d51082803203d16408280322f2f51408f8280303d517892803203d51082803203d1814087be280325140869280303d51408280303d08514080324d21647990324d2514080324d19251408e8280324d25108280324d216408f8280324d251088928024d2517da68032147996803216408996803262d14086803c5d25140818d03251479918d0325140805ad3251479905ad32514087a9968032540868036ad251408572f03251470382f325147680325109d7a9d6803251408]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 1365) (nx := stop_x_6) (dH stop_P 1167 1399 [0x3ad3a4acf4aaf4a7f880045e833883addd0e4505d3e7001e7a5d87d0e45d54abf1e50111e50e1522511661e5ddd1274cd2e71100e4c557719e7124cd57dab10103101015717115490f232a577032a18fe8542057034aef0eab4a5f497f1e341bf3497f1e34aaaa41eab46ff646af02e34eab4a3f42246efab2ad770dab2a4a2f7dd7420d70046df4b44b442d34232a066032a18fe85577034a9f66fe4a1f6649bf5d1a4a6f1a1a3e5660e52255221e1a34a4f0e25332a5770d32a18fe1006604a3f4a0f234a2f7d49ff266fed18fe49ef2d66fe1ad5a5add1eabeffe0e1a316fdefe1aeffe01101e66fe49df49cf70e2749af42241a1a34cddd7d77d4c4e70112e4c0eca6e7d55dcacaeb550111e57a7a3eca0e5dea755d0e67fe3360fe480f44fe468f4e3ea7b7b67fe5705733850567fe7d8547ff570acac67fefbfb567fe33467f0d67fe577effe1efbea0e7466f774e1a0eeadeaea85030517723343532243e73e5495f71e32a3e54e37a7a547df41660e54547df445200e2a332a1e544af555e348ff2251660e52a3ea422548ff2252afb0eec0e5ea77477281e72743e3eace7033d3f6bba494f33770465f3d2fabbaba492f3377edfe55d37e57714221e5d5d3e50662e548ef547af50660e532a5d110eec66009cf409cf41e6554409cf4884d7a440107a4d4011002e61e71e65e40e62e46e748cf40a2551e824d47bf,0x54dcf6e80e571e54def349fe49fe4daf3070da5fe6b6bba4d9f2c2c153cfe1a4d8f5d85baba4d5f0885ececdda4feababbaba4d4f7718857733453322488d1e3add8d3a3ad4e86602e3a9c89c0660e9c5332ad3a3ad06600660fbfb0e86e53e85332a4882358850e828433052e850eec1afe1afeeb01d3a3a440103a44d2feb011001163bfe40ecadca3e4554400771e2661eca1e65e40e64e4caca660e83d84d0f7bfe34ccf32c2c0a5d54cef2e855d5570e5847455cacad4cdf5efe774cbf77222e5d552d5332a0e818053dcaca22883e3b0a11d01103b3b7e4b3b3b6a6a2c2c0e860fe34c9f42c2c5332a830e81805deaea3e8ceea4c8f477880eea88542e5d554663ecb6e60a0a4baba0e62eba2c2c6ba766061bfe1bfe767760e844fe3a6fe02c2c0e85d31e88e733499f1eba499f011044b4b40eba1eab4eba0140a1b4c6f04c4f04234c5f04c3f032a0660065d54aff1e50111e57a7a50e15caca660e5415d74cd4e71102e4c1147e7414cd54c2f2a16610e32a3e54e37a7a2200660e52e3ae2a330e4c2209e70e32a2e53e31e0a663317752e39e2a55006e70e32a4efe554e37a7a00caca660e57bba4c1f4bdf4b9f4486f04b6f4b2f0d4233ba4bff4bcf4b8f4485f04b5f4b1f0abba4bbf74204b4f7018fe0bd0bd498f1e18fe498f01101e0b06604220e7a0bd74baf4b7f4483f04b3f4b0f032ad4adf06600660,0xd1af1fef1fedf1feea0e6ceaeaddabab2e1aeffe317f22cf1aeffe011014414e0f224dff444cdf0e24c8f41a1a423d1e3adea2eca88eb3e80111e3a553eca2e8eaeadea5cacaeaead0eca5e3c1e03e04fe1e01e04fe01ee01e80e02e3a9c89c81e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 := dS 1774 [0x251728ea032517e828ea32517e828ab32517e828032167da28032147f828032167f82803bad2510828032513bd7f828032513bd08280383d2517283c032517f8283c32517f828c0d32517e8992803251089928032164082803242d517992803242d5108992803262d14082803c5d2514089901e03251408e4d032514799e4d032514087af82803251087a99280325408280325167d728036ad25140871e0325147eed28032517a9d2803251408e2e0325147e828031925108280319216408f82803192510828031925e940850d2803251750d28031925108992803192540828031925c140802d2801925140828027951472801927951408280327951408c928325147c9283192514082831927c51408dbd0319251408032e2d514703192e2d51408892803216799892803251087a89280325108892803251e9088928031925108a92803216408f8a92803251082803e6d2517a928032e1d14082803dd325140828032fdd5140829d28032517f82803251780889d28032514082803bdd25140889280251787e82803218178828032147f828032181799280321814082803192181408e86928032510869280321640899692803514086928031951408280305d251728034dd2514081cd2803251408e828032085108280320816408c3d28032517abd2803251408280324b51408992803085140828031908514082802085178408,0x50d0320851408c903208514080327c0851408a3d020817847020817820d47b80208178470208178647c3d0251784702ca51784702ca0851784080279514602790851476b020857847024b08578470492085178408e8020818147020818d914788020814602ca08181476b020818147024b0818147990081814601908181466902085d91408b89a0321479a03216477a9a032514089a03192514089a02517847058d3251479a03208164086b9a032514089a0324b514089a031908514089a020851784089a020818147058d320851408e81a032514081a0325d91408b81a0321471a03216471a03492514087a1a032514081a03192514084a0325164a03251474a1a0325171a0325119d78cd1a032514081a0325126e4081a03208164081a032ca514086b1a032514081a0324b514081a031908514081a020851784081a0208181474a032085174a03208514084a1a0320851081a032085119d089a1a03251408e8280300d251082803210d517e82803210d5108280341d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 1365) (nx := stop_x_6) (dH stop_P 1255 2015 [0xcaca662e8349fe49fe517f510f57b051bf7b7bba516f50ff2c02c505f053cfe1a513f50ef534d5d54f5f00445e1b5d3e500e5519f518f512f50df500303d1b1bba511f50cf509f0507f504f0dababba50bf707503f018fed1e0bdd0b0bdd1e18fe498f18fe498f01101e0b06604220e7ad0b0bd750af508f0a7fe502f05332a4fef0b0b4f4f06600660d1e3add84fdf3a3a4f3f4f0f4e9f8800443e8d3a3addd00554c4cd87d0e05d7d83ad2e81100e3a558813a4f2f68804eff4e8f1e83ad5dd55baba338efe0eba00babaa6fe2eba334edf3eba44fe044fe0eba05babad5705d57d50eea5babadd55fcfcfbfbab101053cfeeb3efb1e02fe3efb551efb4d3f5500551e1afbacac10105885815881150e34e2a1e02fe1a4e500e53cfe334e7feb5332a58805332a18fe8505803e3880081e33e1a4e7f2e1a2efb4e6f2a41df04dcf5e2aeaea1a1adfbfbd2e2a0a4fe0334faf334f6f2eab4e5f0e3497f341cf3497f004dbf2e34aaaa41eab2e34eabd3cfe3cfe1eea22df44cefeaea1a1a0efb2eead2eea45efe44e4fdabab2a70d0ddabab2a4e3f7dd707d0ea0eaea44b4eef34b44b40dd0d35d0e34eea1e50eea1e544551e1a5332a06605332a18fe85588034ecf4e6f4e2f50eea04edf3f1fe4e1f662c40a5d1a4e7f1a1a3e50e31eea4e5eb0e5332a5880dd5332a18fe0106604e4f30d4e3f7d0df1fed18fe9c9c4d2f2,0xe8dd0e3a13fe1d308883fe0e0a537fba2c03fe03fe53af0e4a51a51eca0a536f30128d01010a0a13fe53cf539f53df66535ffc010110538f2d534ffc1083fedd2533f1abbdadad83fe2d2d83fe83fe2d83fe83fe2252df4e2da532f530f52ff0e1a52ef49af01101441252df24eda2202fedeadead2e02fed0eeadeaead02fe4eea5eaea8eaeb8eaea5dca5885dcaca77cacad0eea5ebeb1ad0e4aea7cacad25771e2ea3e0f7b52bf30eea0e7b0e2a6eea88558855332a0e352cf3dff1efb1e02fe1efb4fcf1efb80efb8833552af54fbf330e3a5331e02fe854e31efb3e53efb1e51efb2e55e3dfbfb1e533523f3efb41ff0e34def6e3dfbfbd2e30a5fe0fbfb529f0eba330eba499fba499f011044b4b45eba34eba553cfe3cfed3cfe318f22ff44d0f4c9f4333cfe3cfe1e34edf527f526f525f524f60fe460fe47bfe453cfe1ad37a3e30eea2efb0e81e37a7a8cd0e37eea22ef884cffea881a1a5d54f9feaea331e5a82e53b0e5deaea3e583e5deaea4e57a7a2eea1e5523f32a01bd10522f1b1b2c051ef05d2e37b7b4f8f5d1e505500553e4a05520f300d7b7b51ff051df05332a501f0660605d83adea3a3a4f7f4f1f4eaf2e81102e3a11776601e83ad541b51cf3e31a1a5332a2e53e31e4663352a2a16611e3500f338e2a2e3a22006604e33e2a2eea3e54efe55060eea8853e3eaea4fff332a884efe888e35500,0xaa237f41eab442e6daaaadaaaad1d166aaaad0a2f21e1a9b9babab0e4a110146c6c2e4a562fabab4e1a4a4f253af4dff4a4a49af2236f9b9bd3e9b3e60e24e1427f552f22235f7e9b2e02e2d1d160d1e69b5e61a1a0e0d66441e61e01e64e20e0602539f06602234f5e9b3e0be24e4f4a4a4a3f1e014411e24e01ae2d2e06e9bd02e466fcfcd5e64e0d3e42e14e3ffcfc4a2f1e01e4551f22538f0d1e0640e9b0ffe55bf0a0e562e50110455e0ffe0e508fe08fe0ffe0ffe3e52e08fe55af0a0e2c66559f332c1e08fe011042c5e08fe0e4b22d55101508fe08fef0fed50011022dddd20e9c558f9c0e09c9c0e00e9c5d7d2e71102e4c0eca9e784fe0e0a0e03fe0a554f552f2010e2d551010a0a08fe08fef0fe660101100551f2d0184fedd22dadad84fe77d284fe84fe2d84fe84fe2e252df1e2233f550f1a1a4dff01101441252df44233f4e275d70eca530e81d10a13fe533003300a0a6654af3a3a330e3a011043e0afe0e3a03fe2e0ad0afe4e0a03fe03fe0a0a66549f545f544f0e3543f49bf1e13fe011043e03fe0e4b0e4a50e7a0eca547f38d01010a13fe13fe53df8d546f300110dd5dd02fe02fedead1e02febeeb58582e5eaea1eeb885852e3aeaea50eeb3e5883e5d58853eca4e8112e5caca770eca2e53adebebeaeaebeb542f8540f1e3a553eeb0e80eca2e3ad3eca4a4acacaeb88541f331e3a7a7a3eca,0x3540efc114455ef841221121221244554cf3e9b05e63e055df0efe0efe241f1e9a3e12e9b5c5c3e9b3e605e60e0115e011055cf631ef240f3e9b05e63e055bf0efe0efe23ff0045e10448e9b447e63e055af631df23ef3e64e7f1a223df1a202e62e29c9c9e9b221e021e1a4a6f9c9c31cf7ffe0a2f22573f6e9bce004ee41e18fe1e01e41e01e40e67a7ad8e62e43e00e4f0fe2253df241e9b3e0554f2223bfce62e00e653cf223af441a1a6e65e14e6f9b9b429f31bf239f5e9bd66220e64410e211d1d18e9bd9b9b41e9b009b9b0110e09b9b01e19b009b9b031afdffe1e9b6abab56af0569f11566f0aaabab400411563f041e04e5fabab4a5f0eefe11428f0553f6653bf4eafeaa]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 := dS 1637 [0xf90327c147041d218146ea032181470ab3218147b4d032146880334d21478803206d14788a2d03214788004d3214788f80321473c032181470c0d3218147880349214702fb1814640d032181470325b1814703242d18147038d2f21463b03218147081d32181477a880324606ad2181469c032181470b2d321814753d032181479b0321814788031924650d03218147b7d032146027918146c9032181470327c1814769ea03251408690ab32514086bd690325140869032514bd408693b035147c9690351470305d2164760e0325147efe03251475be03251471ae0325147972f0325147672f032514703aa2f25147ffe0325147e884d0325140884d0325d91408b884d03214784d0321647c1e0325147b802dd3214702dd321647023e325147032ead51470300d085147ea03208514080ab32085140857e032085140802085193d476bd032085140803208514bd40802a208146c3d032164772e0325147e8032ca517032ca16475fd0325147032ca081640803285e51603285e5147072f03251476bb80324663d03251476b032085d94086b032ca514080320851233f40863d0320851408048d320851408d72f0325147e80324b547b80324b46b7e0325147a7e03251470324bca51408034924b514083b030851477a032ca51408032085167d4089c03208514080b2d3208514080319ca0851408c90308514703192ca51408,0x890325167d7899c03251408dbe0325147890325109d7899b032514084ce03251478902795147c98903251408bbd0325147f8a903216408a93c03251408a90c0d3251408a9034921640840da903251408a90325b5140803e6d4925173ae0325147cfe0325147f8a9032e1d1408a903492e1d14089ce03251471be0325147032ee2f5147862f0325147f808d0325140808d03492514087fe03251470392f325147872f032514702a217846da02178463c03251784080c0d32517840802fb5178470492fb517840840d03251784080325b51784080321e2f5147f52f032514749e032514738e03251470f72f325147f8f4d03251408f4d034925140889f4d02514761e03251661e0325147f93b032147f9081d32147f99c032147f90b2d32147f953d032147f99b032147f90279146c9f9032147]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 1365) (nx := stop_x_6) (dH stop_P 1396 2175 [0xaa3a3a3e4b57ef334b1e40116e4b4451e3ad3e22e8112e54e27e51101eaa06eaa5660e40eaad1e513e5440e4b3357bf2e4d44b4b1100e4b445e4b441e6755d4e7112e51e29e7111efcde1572f4e142bf566811558e1443e655d4351574f571f66323f0522824570fbaba1522d246066322f9b09b9b1e044e9b445e63e055320f247f309b52234a4a33d249b3e6c2e0a1be0a004eab0e5c40e61e6c2e0a111e6c01101e0a54ef2e0a246f0a16615e64edfba0ae0feba5e62e4b577f2c2c65d221e51e2eb4e5112e3a7e20e653e63e52e6220e50e20e655baba661e0a1eba01100a8eba9b9b2eba4a9f2c576f2c49bf31ffa0fe5d4a4a0e584a4a2e5111e3a5e4a0e86baba0a2f7e0de0a07ee05e55e20e02e55e09e0a8e06e53e01e21e80e02e3a7e21e35e11e31e0a21ee12e34e2a362f8118e37a7a2202e11e8660e9b060c0c0e9b5fcfc2e23fe3523fe23fefcfc0e9ba8fe557f8243f02202006567f5b5b102202060553ff242f3e11e2d88ae37e206e64ecffc60e03e0c00d11e01e0a01ee04ebf0c0c4a8f1e01e0a1e01e0a03e0a1e03e0a5e02e56e60efc1e62e563e01e85e6112213e060c0c66ababba11efc573f0a0a44a4a0e23fe440022e0564f0a222e03e25fcfc0e23fe3523fe23fefcfc0e9b455ff840220200644102202060554df42562f23e0560f40444e9f4a7f00556f53ef00111e0225ababba11efc573f,0x1e244197f1e6a011014417e2dd1e0a2e711014413e277d77221e724e74330e4aaaa1e31eab441eab595f4abab342ff328f44592f591f444eab1e1a4e4d1e41e1a1e601ee47e1a45cf6642ef1e4d66d4327f1e4d442e4a45bf42df3e4a01100e46e4a1e4d42e71102e4111e4a4e44e4a0e742cf1e70e41e2a1e05e2a5e232e0d2e4a4f8f2a74a4a4aff1e06e28e100ee2aeab1e01e25e1000a0e0564f20e022d334aff1e014417e2001e0a1e71e014412e2d773e01e25e33e41e31e405ee12e47e158df8e115ee2a9e45e2a5e41e1d3e1441e31e4115e2a5e47e1449e2a1e11e41e11e31e43e11e0a111e29e2a7e2111e0a111e2d2adae2a5e2d1d0e16e47e0563f44e0585f1e04f6f334aef2e4584f5e01e32e41ffe2e0d1d10e00e433444f5f2a009e2a1e0d774abf5eabde0561f44eab1e01e40dee16e9bd04ae00b0b07ee44f4f9b9b4adf1e01e41e01e4d01e40e0560f404f3f4acf0044d334abf1e05e45e01e71e06e42e04477001e4326f024852554baba0a0a4325f2554580f542234a4a46223345e07e21e04f0f4aaf0e041e01e4557e4011ae4b4eefba4b44b582f2c4b5d221e544e5112e3a7e2544a4a0e580e4a3e5111e3a5e4a0e85e00e56e64e22e52e01e86e67e20e12e2a1e4115e35e49e11e2d88ae36e21e80e00e43e05e44e04e51e0880044001e81e05e43e0538d21d13a403301eaa1e3a0116eaa0e48e,0x110555e32e52243e100ee300cee13e35e0368f32ffe3fe253f1e112ee3367f32ef299f252f07ee15599ff3feeb0110065597f01102609c3e9b44e9b443e644009c9c32df251f1e4054580110065401102a330e9c5a5f250f3e05e3ae24e55e0221e80e02e3a7e20e00e4001e59e30e02e53e0880042e81e05e401ee02e4c2247e7533401fe027a08d533444a4a001fe1e0880e00e32e01e11e8ecec7e032a2a301ee02e58585e02e3a5850e02e57e353353e01e53e02e3a2240e02e51e0221e3a1e01e26e02e0a1e51e01e23e0222e02e51e344114e300220de14e3002201e11e3447e5b7e11e25e31e2de11e2d3a3a6e31e2be19e01e7a5e01e0b5e04222e7a8e08e0b003a3a00440e02e3a1e012210e04e3a1e50e0225513e7001e4001e54403ee2a08ee12114fcfae2a366f32cf296f24ff6e1571f2a4fbf3e2a32bfe2fe11003e5f9e2a42248e1570f7e2a71e2a0e1772241e10e2a0e71132af2e75e300ee056ff003e31e0364faaaa24df0bee11e30eaa6e3004eaa56ef42e1d40e1434faa44aaaa40e36eaa59cf15e31e41e3aeaa56dfaa11433fdaaaadaa24cf16eaa1588f0e156cf3e300feaaaa11d3d3e34e00fe4aaaa41e1d1d03e3d2e159bf159bf11587f0e156bf5e30e00fe432f4aaaa41e13e3432faaaa5e159bf1d0e136eaa4faf33431faa24af4400aa0e15eaa59afaa598faa0e34eaadd1e0a6a4f9f6a6a,0x2e14e60e57e10e7a0e536538d75753e1557e10e23fe662e52e14e60e55e12e0c0e565775754e68e12e22e52e04e64feffc64e05e0b1e7a224fc6fc64fdf538857752e02e62e56e60efc662e5aa0110eb5d155025d15502efe2efeab10105401102a3360257f5fafa415501e2efe35522550e24e2efe1e51e11e503e51e12e52243e1001e1afe003e1afe1e02e52243e0301102efeacac101010e411553e15e40e12e53e142e81e15e4be17e0a4e12e5113e2d88330e85e17e257a7a27a144a4a4e152e1afe553e12e3a2240e12e59e12e4c2247e71e1551e30e3a5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 := dS 1645 [0xc0321647f89c03251408999c032514084ee03251470324e251479c0324e251408b80b2d321470b2d321647990b2d32514080282f3251478ae03251479c0b2d3251408c72f0325147b853d03214753d03216470e72f325147038b2f25147b89b0321479b03216479b0349251408b0d032516b0d0325147b0d9b0325179b03251ded703d5d251479b03d5d251408b0d03251e97b0d9b03251e90853d9b03251408ea03192514080ab319251408032dad146a9e03214660d03514660d03254660d032514753d03192514089b031925140850d03216470363e25147ccd032514702613f514658e032514750d0325c14702d50d02514702da7d02146e80279514702797ed5147b80279146b80279514702791646bbd027951476fd02791466fd027951470279aed146f802795147027951e9477cd0279514771d027951479bd027951470279023f514750d02795147a7d027914602795c1460279514543f7f902795147e8c903251408b8c9032147c90321647c9f803251408c903251e940803216d51470353e25147c90353e251408c950d03251408c9a7d032147c90325c147c902d025147c9027951470319216d51408b80327c1470327c164703288d51470327c51e9408abe03251470319288d51408a7d0327c1470327c5c14702d027c5147027c795147c90327c5140889032514bd7890c5d25147893b032514084be0325147,0xf80882f3251408da0349214712e032514712e0349251408d2e0325147d2e0349251408032fb164731e032fb5140828d032514728d032fb5140803492413f5140828d034925140840d0321647037a2f251470325b1647cbe032514703492203f51408f80325b51799ea03251408990ab3251408e89903264703242d16470321bd5147afd0325147162f032514703242d62d147e83b03251408b83b0321473b03216473b0325164083b03492514083b0325181408f7d03251470314e251473b0314e25140899f7d032514083b03242d514083b03add21473b03262d147b8081d32147081d321647081d32516408081d32518140804ad32514770e03251479904ad3251408081d3add2147081d3262d1473b081d32514087a3b032514087a081d3251408ecd325146ecd0325147482f325146b89c0321479]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 1365) (nx := stop_x_6) (dH stop_P 1450 2166 [0x2e025ee0b5e9b4de0de4516f0b0b4c1f1e45e01e42e04e6515f0b6005e61e7a221d6d69e01e7a5e01e0b5e040efe0efe2e7a4e023ee0b6e9b585f04ae00b0b02ee4514f9b9b4c0f1e01e41e01e47a47a41e7a513f7a21e7a1102e7a6600e7a27a23e9bde61e21e0d11d01242fee0b0e64e066d7a7a8e64221000e67a7ad0b1fe66009e626641e0666e02e4512f7a3e01e41e02e7aa7fe7a4b3f9e09e41e0b5e05e45e09e45e9bce004ee4511f7a7a4bff1e01e41e01e448ee0b510f05388d8116fe11e03a3a0042e3a1e010a0a11e01e4003e3a42e050ff4bdf4400445b1f334b6f1e41e01e43e050ef0e7a50e4a332d8a3fe1180151e3ad0e8113e58288553a3a583f5884e50e63356e62212e63e00e808850df7a7a535335003a3a00441e03e3a1e01e40e04e3a3e050cf4bcf001e45b0f334b5f1e05e45e050bf4bbf00443e05aff774b4f1e05e4be050af4baf1e0445aef7a7a4b3f1e01e41e03e453a3ad5880dd1e50e00a0a5511e055002e42e5001e52c335adf1e41e03e43e02c4b9f44001e45d0e7113e57739e745115dfe015d0e62e02e75e6112213e73254c4c5abf577075aaf1e51e01e41e055001e4002e50e400507f33d1e07e43e0509f4b8f003e4001e71e05e477001e4be0a7fe7a7ad1e01e41e03e4508f4b7f1e01e40e03002e37e00e31e52e32e04e6501f4a62e00e22e64a530e85755e00e56e62e22e5,0x75e5b0e1772203e745e1553e31e24efe559e37e2110a0a115e31e0a05ee10a0a119e340043e1331e71e32e4c2247e7111e75e10e2ae7110a0a115cef3a3a6e31e0ade1331e145ef0e10a0a115cdf35ccf7e345ef2e140043e10e4a50e7a4a4a43d3d302fe02fe335bdf0e02fe2efb5a4ffbfb58cf2a2eea53382e5eaea8585883352e3aeaea58582e57e35335533552a3e51e32e3a2277662e53ad3a58bf33eaea80e2f5331e3a55eaea8ea85cbf8be30e2a4a4a843fe4efe884e37a7a4a4acaca85caf0e80e63355e11e21e158af10e261e10e8589f0e6dd0885e3eaea0e34eea53388335335351e315b5b5bbf850085015b5b5baf2a2a0a0a4416fe505b3f55e1b06e1b2e02e7a03ee01e1b1e07add7a7a0a0a41e05e7b03ee01e7b1e01e41e01e41e05e0a5e406ee16e2a9e11e39e1dddd1e305ee251cf334c2f1e45e2d33d1e45e2dddd1e30e0a444e3000e14e48e011042241e35e2de1855815b5b5b7f5b2f51005a3fe015b5b5b6f85acfd330085dfe03e31e40051bf3009e31e05bcf2c2c4b6f9e07e7a1e651af7a56685d5586f551e7a8503e50ecc6e7a0660e85e0bce004ee41e51e01e41e01e41e0550042e81e05e43e02e2a2e400519f0e7a9e2a1e07a507f7a4b5f0e00e4518f7a3e06e7a774b4fbe05e41eab1e01e419ee10e0b7e01517f9b9b008e64221d1d111ee0bbe01e7a5e01e0b5e040efe0efe2e7a44,0x3e753340e4a14afcfcd540e5441e4a5436f1e5443e4a012a8585505e0f2a2a0a0a412acc5505def53e1523f1e301e15ddf01e3411d011e31e0a5e30a2e35e0522f32c5dff2c4c6fce06e0c4e0590f1e6521f4a56685d4a4a1e503e50e16fe1e3a5e4a0e81e055000e22e50e02e3a7e21e2a1e05e2abe2520f2a51ff4a4a4c5f5ddf05388d81cc11e00a0a1e3a1e01e0a4e00a003e0ad00a2e0dd00441f00a0a5d7f334c6fd11d2e0441f441143e00ad8cc118cccc4410e4a443340a0a1441144151e3adeaea53a3a58ff2e81102e3a2277662e50e63355e61e22e63e00e808853a3a5d6f58804a4a5353355e0223e3a1e05e0abe01e0ad334c5f1e01e0a7e21e51e01e0a3e00a0a0e05004e50e02c335d2f2c11d0e0441141e02cd001e0a5511344f14415d554411446605d752e71102e4c2247e70e62e058ef0e60e02e76e61e23e74254c4c5d1f5772e01e51e05e0a3e03e0a1e051ff33d1e05e0a3e03e0a1e0185cff8195fe101e6fe5515d0f501ee309ee15e35e44e16e2a5e41e15e35e43e101ee309ee105ee9111e344114e3000a0a004ee14e344119e31e43e17a7a54a4a0e7a27a210148d80e6fe03e3535332a3e51e32e3a22406604e30e63356e62202e1661e10e80e60884e3000a0a01e11e3445e100fe57e10e4117e38a8a2c1e11e41e13e3441e142a2a101495fe550d51e31e71e32e4c2242e77e30e63e163e,0x53340e7a17a04330e4b01101e31eba335f445e4f5e2f434eba54e04a4a1e80e01e3a7a7a1143e00e4a4334335e14efe889e37a7a0043e14a4a57a7a4a4a0e43e6c5e66eba441e61e42c665e6f334f4594f660eca3ad3ecaeb882eca0111e3a7a7a3eca0e8593f66d25344a4a0e23fe444a4a57a7a0eca55d43b3b44460f439f441e3b1e401100e4baba66044661e54e62e4a5e63e5443efa2e4d42c2c1101e42c3e4d462c2c0fafa442c438f1e2c0e4665561e70e64e73e640e6112e4a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 := dS 460 [0x32713f514749d0325147e849d03251408e9d0325147e8e9d032514080300d210d5140803cc2f25147ea0300d251408ea03210d51408aae0325147e8cfd03251408e822e032514080ab300d2514080ab3210d51408032a2f25147b2e0325147b72f0325147031a2f251473ce0325147a0e032a2147032a275e1474ae032a2147032a0d2f214703210d1647ea03216470ab321647f8da03214702c8d5146efd0325147f803bad216408f802c8d5147efdf803251408c2e0325147f8c2e032514080383d216473c0321647034c2f25147f83c032164080c0d32164780e0325147f80c0d3216408]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 1365) (nx := stop_x_6) (dH stop_P 1511 682 [0x5f0f551e20e8220e8330e80111e3a0e58e253385f7f41cc143e11e56e622414e66e5853e0f0e52542a55853dff35224550e63e163e75e5b0e1772243e7535faf22116fe153345f8f41cc12a2a1d4416fe245d52a10e2a1422cc2d52cf5d5de34e05e456682e32e2a0e4880e6f5e34e400660e81e31e24efe88ae37e23e36e62245e63e54e32a2a0e60e0558e37a7a2243e760e12eaa0e62eaa25cf6162eab3e10e0a0eaa6aa62eabdab62e10661e14eaa0e68c3eaad66d0a25bf61abab0e60eab0e161e1663a3adcb60e5a3e6d0a0a0e61c66111eab2e100e60a0ad0e60eab0e16cb62e16611617e30e1b0a3e3be152bf32c0a0ad36af0a0e13352af3e3338f2c8f11003e6f9e340a0a47e15e0f116e30e8a2c3e12c2c0a0a41e12e30e2c337f2c1e130e4b33529fba4b259f331e40114e4b5edf4b5e8f4b1eba5e0b01ee03e0b0e02e7a1e01e0b1e01e0b1e07a227a53e02e80e01e3a112213e05ba5eff0a0a17ad7ad1e7a528f7a21e7a6602e7a6600e7a27a27a7a54a4a332331e11e81e1889e37a7a2203e1351e7a27a2663eba5e62eba4e4b527fba4b258f4b664b55d599f6a526f6a6a0a0abafef6fe44198f1e6ad11d01100e2b03fe03fe660e4b661e55e61e23e65e5525f0a40e6a0a0a2b55ddd597f1e2b2c11d01101e2b6a6a2c2c6602b2b0a0e2c70fe0e2c66551e6596f0e65e76e61e23e740e6a524f0a6a0a0a,0x111e0bae11e65e45668613a40e3a4457af44e801105e45511660e853385f9f2116fe10a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ ((stop_d_7_3 ++ stop_d_7_4) ++ (stop_d_7_5 ++ stop_d_7_6))) ++ ((stop_d_7_7 ++ (stop_d_7_8 ++ stop_d_7_9)) ++ ((stop_d_7_10 ++ stop_d_7_11) ++ (stop_d_7_12 ++ stop_d_7_13))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append (LevelN_append stop_l_7_3 stop_l_7_4) (LevelN_append stop_l_7_5 stop_l_7_6))) (LevelN_append (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 stop_l_7_9)) (LevelN_append (LevelN_append stop_l_7_10 stop_l_7_11) (LevelN_append stop_l_7_12 stop_l_7_13))))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 1991 = stop_d_7.length := by decide +kernel
def stop_d_8_0 := dS 1620 [0x1758703251408703251db722d03251470a03251470a703251408f6e0325147032510c477032510c408a52f0325147c80325147c87035147033a251477033a25140838032514738732514738703251408e80903251408090325d91408b809032147090321647f809032514080903492514089909032514087a09032514080903251e9408090319251408098902514709280325140809680325140809593251470959032514082909032514080903251b9408094832514709480325140809c80325140838090325140809032d8514080970325140803d0d251470903d0d25140833d032514733d090325140803a4d251470903a4d25140854d032514754d09032514080325144d47090325144d40874d032514774d09032514080380d25147090380d25140886d032514786d0903251408032bc514709032bc5140896d032514796d0903251408e80339251408033925d91408b803392147033921647f803392514080339492514089903392514087a03392514080339251e9408033919251408c7d032514703bb2514703bb39251408b9e032514730d032514730d033925140803251e33f4703eb2514703eb3925140830e03251472b03251472b03392514080325ed514703ac2514703ac39251408039251784768033925140859339251472903392514084833925147480339251408380339251408703392514080903925147,0x32d85d91408b8032d8147032d81647cbd03251470321b51470321bd851408c7e0325147b3d0325147b3d032d85140803251143f470324c51470324cd85140876d032d814703278dd814703492d8514087a032d85140803192d85140889032d851408a9032d851408032d85178408f9032d8147032d81814770d032514768032d85140829032d85140848032d851408c832d851473803d85147e870325140870325d91408b8703214770321647f87035147f870325140870349514799703251408703251e940889703251408a970325140870325178408f970321477032181476970351477030851477032085140828703251408768032514085970325140829703251408703251b940874803251408732d85147703d851477032d851408580325165803251475870325]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1991) (nx := stop_x_7) (dH stop_P 166 7247 [0xe2dd55962fe62fed9d9d965fe90a0e92e20d9f1e29290c8f3e92251a1a2011019a9a0e2dada2e21e967754e0ad1e0a5a5a1e9dd1e9d11e9d01e99a2e0a5a5a07ee20d8fce208ee9ddbdbd2e4d1e4dae4d0e45a0e400e41be40beeda9dbdb0d2f90cef9f2fe4e49441e25edadd559dbdbd9d9d944dc0e9299551a1a5011019a9a0e60e2da0d7f1eda92eda9f4fe7e9dada11a1a011a1a01e9a1a1a11d1d0e1d1d11d1a1ad0110011019a9a1d61a1add0034fe11d06cfe0e0d110d3e6ddd6d9c1a1a6dfe0034fe110d0e0110019a9a19c4dfe9c57fe0e05d2e533d2e5d9d1ad6e78bfe6bfe7e71102e4c2256e1a0e02e52e0557751e015b5b2e500be903ee0902ee08b8bce0550e633d6e6d9d3e699111e91151a1a4e1d2211e034fe0e18b110e0d2e05b81fe81fe13e0d81fe81fed1e015b5b6681fe81fed1e04e6d9d03ee04afe04ee00e18b5e050e0933d1e0136fe36fe19d9d1e03dfe3dfe981fe9d1e00e95b5b1986fe94cfe0e14afe0900d500e1a1e037fe37fe00e9a00d2200e18b0e0d000e1dd5597c7cd9d9d9440a0e93e2d1e23dfe3dfe9d9d99221e92251a1a2011019a9a0e2dada1e2dada2dd5592ffe2ffed9d9d9440a0e920e9dadad1eda3dfe3dfe041f99d923e9dadad5d0e1ad5011019a9a0e50e20eda0e261a1a1e566d6d9a551a1a010fd66d69a9a61e9d04ee9d8e93e7d6d3e6014f3dfe014f3dfe4e8b,0x3115f2e1fefe4e62242e62e1661151a1a4e100d61e1995e1dd10e90e11a1a55e1000e12633b8fe9663e1d7e61e27e691911d1d1e066112e0251a1a0e01c1c00e9a00e15cfe33113f044fe010df1e0144dcdc2240e0d0d9097e01a00d0e055fe1e0d91e055fe008e1cd3e1cd66d1e1c4e1a0e0f9e1a01ee92e1a9900e910e95e1c40e920e91a2e97e1c5dba51e1ad1adddd5baba50e907151705abab1ebaabab472527456e1a0dff03ee1a90e1a0e50d0f9f3fe2e587fe90b5f6e1a4bfe1e1a5d1a590e51e910cf9fdfe2e50f8f90e9f0e71102e4c2253e1a0def1a1a4bfe6e70c9f7e70e02e52e0557751e015b5b103ee003ee9d0e05a3e05a5a1e09a9a1e040e021e02e98e3dce3d08ee12e397e19adfe942fe1e102ee340e126e14e08b8b1e155d2e1d933d1e95e60f7f90e8f110dcf3e60e9111e91151a1a4e1d2211e034fe0e18b110e02e914ee322e940dee13e93e1ae9d2e05b45fe45fe11d0d2e0d45fe45fed0d1e015b5b1d00e45fe3e05a5a1e09a9a1e040e020dee06efe2e0945fe45fe0d4f0e090095b5b19acfe95bfe1e194e055d2e60945fe9d1e094e60f6f90e7f61a1a0e037fe669a9a1e622011e6f5fe4e68b006cfe3e0664e9000e90057752e4dde401eebb05ee9d0e95a0e900e91be4bb2e9d62fe62fed4e0ad3e0adde2b1febe2962fe62fe0d3f90cff90c5f1e0a96e2d0e25a0e200e215e0abe2420e9,0x9a669e7dce7d7d744dc74fe27744623e7688d4e0ad660dee21e8d662e4ffe5e2d0e25a0e200e215e0a6e2da2266882e63e86e6d262e23e85e60e2d22da88466d77d4e0ad1e0a5a0e2d0e210e200e29a2e0a5a5a1bee23e7d7d1e0a92e21a2e2d2e2dd2e711019a9a221efe1efe0e28e7dce7d7d0a3efe70a4771e2136f22e7688d2e4dde401eeda1e8d663dfe4e42edadd1e45a5a1e400e41be4da440e266882e63e86e64466d2660e3dfed880e1a7e677d663e21a2e11e1a2e110af4e6fcfe50f0f3e61e50ccf02e50e1a4e1d221d51e1995e1d55990e501e1a2e01e1c9a1e5d23e53354e035595504e5fbfe5f9fe1e01e1ad2e05055006e5005e1c01105e1c00110f110ef0e1109f0103f0b7fe50ab4fe0a50eeff7fe4e5cf6fe3e5c68fe5c5c1e5001100589fe56afe2e068fe0e5c2eab9abe1c1e5c5e1c1e9a11c1c00e1c12ef1c1cbdfe1e9a011011bf61e1c118f112f5e9a001e10046b5feb3fe8dfe640eafae9a0e3f3e9a56fe9a9a2c1c1cb0fe3e9a0011002c88fe2c85fe2e056fe1e9a5d1a1a4e533107f1e52e20edf251a0e2f1a1a51a0e50cbf3e51a0e501103e1cd51e2995e2d55991e5d0e50e201108e1c117f0e533fffe2e5fafe255445955d559554551a43fe2e1a551a50caf7e51a1a0e00e211af33116f1e014411e23e05afe3e05afe0051a1a0e01c1c00e9a1e2dd1e0991e01a0e0d0e0d9900e120e63,0x4e8ccfe8167f2e3a153f273e24e80111e3a0e21a0e273fe21e8dada1e21a1a1e2dd2e711019a9a22cbcb0e28e7d990e27e777fe776fe7445bb771e21e73ad0e82eda88d8822920e8d881a1a0e80112e3a991eda134f65e816ef8166f2e3a4488141f288995e23edadbecbdcbcbd2e1adddd2ecb79fe1a081718075ecb482728470fee1ad778782e58789e1a61e3add1e81102e3a227d3e1a971e1a2e784e72e1a79fe0e7872e3a78785a3e77ecb6d661e1ad66d6baba601ee1ad0e1a0e76682e58782e1a79fe1a06161606abab1ebaabab472627461ad1e1a663e7661e7d770e1a6e676762e76e67226d663e1a1e05b7713e0d77d1e015b5b1d0e05a3e05a5a1e09a9a1e040e020dee03e7d1e015b5b17d7d001a016e00e70e01efe669a9a1e622ae71e00e7117e716bf66003e6767613e70aee302ee1be3d8d80e134fe1102ee340e123e10e00e63e14e8d665e114ff693fe634fe13e84e1d221d113e014ee322e147e30bee12e7002e11a11a4e1d2e17d7d0e141fe111e75e1211d7e701e71a1e7d06e70e01e1c7fe3e6767641fe1e71e01e3a3e0d88d1e015b5b101ee01e80e02e4ffed8d81e0dd1e05a5a4e05a5a1e09a9a1e040e020e06efe0e00e10e63e04e81e0d3e614ef613cf660e8d880e1a1e01efe669a9a0e6d220d003e1d77d2e4dde4d0e45a0e400e41be40aeebb3e7d7d2e4d1e41ebb223ebbdd1e7011019a,0x52e1a172f33162f0ecbdcdc220e47d62fe6d62fe744655220e00e21a3f6e05afe0d0fe33179f1e014412e25afe00d1a1a0e0cbcb00e9a5e28990d61e0d71e00e120e64e166181f335e6dcdc220e600d1a1a4e102e1d811d911d61e1d72e11a1ad5e1000e1261d1e11a1e1d1911d181e166180f336d663e1d7e60e20e64e02d1a1a0e0cbcb00e9a00e11a2f3e01a00d3e0890e055fe017ff3398fe1e0144dcdc2240e0d06d071e055fe001e1ad5ecbd3ecbd66d1ecb19ef2e1a19af766193f82e587800ee1a92e1a17bf2e1a0e73633e676760e1a95e1ad1e3add1ad8e788993e81102e3a22770e98e1a7afe0e7332e3a7878992e1a3ad6e7885e7112e3a72281e1a78fe2e7cffe775a5a1e7332e3a787899be1a1e05b7713e0d77d1e015b5b1d18ee02e71e03e676760e90e1005e7090e0995b5b197cfe95efe0e93e70e0cbcb00e9a00d228e71e015b5b1775fe791fe992e1880e61e190e14e897fe666e1155f6c2fe663e84e1d2211a0e1cafe117e01a1a1e11e75e1211d5e70e00e16e707e676761e7d2e01e3a3e0d88d1e015b5b1d1cee02e82e0c9fe3e6150f613ef604afe2e01a01a0080e080e01e82e02e3a18ef8189f8004afe088d880e1a1e0cb3a3a9a9a0e3ad2201a0e0c5fe05e81e095fe03e3a5dfe8142f8995e11a880e0dd4e7d28e7011019a9a3a3a9e796fe7c8fe744dcdc224992e23ad0e82e288d8290e2,0x5a2e49a5e41a2e0d2e0d001e10fe3e31fede401eebb5e92e47e95e10fe00e91be42ebb3e957752e4d1e41e7d7d7d2e4de901ee4944dde9d2e91a0e4638fe38fed438fe38fe66d6d66238fe38fe42662e4d61e38fedd06161606161e41644aedad3edad40eda40e22e4d38fe38fedd66d644642241e22eda134f1edad4d4d88ddddd4e43edadda3e4dada3e4d2290e8dd44d38fe44d664e41e23e4221e7c3e0a1e05fe2e7c0cee21e898982e0a96e25e7c00e215e0abe20e4d88d3e0a440e0a1e40aee201ee407ee2dada220a4881e21e8d8d84e44e2d887c7c0e8d4d2e40e90e22e8d2d2e0a93e21a2e11e1a1a1f1a11196f081166185f1a60e1a7e6159f6147f0e60e04e1d222e1d811d911d61e1d71e101e1a2e01ecb9a09a00d20d2fe1a7e081e08900552e1a4e03363370e01ecb158fc3fe146f92fe55005ecb0110cbae5c1ecb001100190f3a9bfe3a0e5c68fe0e5c5ecb001e100157f152f0a60ac1fe72fe61c68fe64eab9a7ecbd5c00eecb1e9a1cbcb00ecb1bffcbcb1baf1e9a01101a4f02ee9a1a0fcbcb19df3e9a00110018ffd1fe5ffe7bfe0e9a56fe0e9a184fcefe1ecb99fe65e9a001e1004c4fe94fe6145f13ff469a56fe1e9acbd1a0e21e1a19ff1a19cf195f882552183f1a9afe2e1a173f33163f1ecb1e2550e1a201100ecb4e2d822d922d61e2d71e2cbd21a1a0e201101ecb7e1a19bf194f88989825,0x9241d4f1e20a4288d2d2d2e46a0e0a7742422e49e29dbdbd9d9d6e44e2250f540e28fe44217f4201f2e4d20e43e24d6ad46ad4d2e4debdebd6a4d46a4ebd4dddd6a446a41cbfd4eb186fabfeebdddd6a446a4a0fe6a4ebddebd7ffe6add2e6ad9e6ad6a6ad2e6a44d4d2e4d2e6aebebdcadca0e6ad47a7acad4d2e6ad558582e585458580e408151805be6a44caca1e6f5d8caca3e6a284d9e4debdebd5e4d44d8d86e4d4eb80aff820df0e41f6fbe4eb0e41d3f0e41cbf488d8d2e422cf0e4dbdbd8eb1e81e6ad88d2e3a4d83e4d88eb3a44d1e80e482e6a1e420cf41f5f4e4ca41d2f3e8200f8209f5e6a440edb1dbf821e8ce6a440e6a6e45e6adcadca6a5e4d441e8d8d86e4d4ca869fe858fe6a4420bf0e43be41a0e41d1f0e47c447e6a9e45e6adcadca6a6e42e58585e45858d2ffe4400e41be400e4d0e47c441e0424fe24fed1e0d0400d24fe24fe404003e405ee0d24fe24fed0d1e0d44d41cafd41e0d00e24fe3e05a5a1e09a9a1e040e018e0d0e010e04d0e4d0e4ddd44d880e4ddd44d24fe2e41f4f6e4041d0f01caf4d88d4463fe63fed6e421d9fd28992141f4f01ee309ee15e35e41e1d2e31a3e38e47e1d110eee3d5e302e142e1410ee11e302e1d2e1d2e141c9fd41e1d88d4e4d0e4d4e4d21d7f2ddd44d9290e80e4ddd40e34401f4f4d9e416611c9f41e01e400de403ee01e81e05e41e0dd1e01a1a4e0,0x27ff279f6e4268f41eda256f23ef1e41a1a1e400e41be43eda1e2fda442e2dcacad2e4d1e4beda29ffcacae3fe291f289fa2fe278f1e41eda3e406e402e42e2dae4da3e494e42edadcacad4caca0a4d0ad40ad2cacadd2d2d1e0a4edad3edad40eda0e429efcaca29afe1fe288f27df277f0a440a9d2922eda235f22af4227fca4020ff41f8f02e4bbdd1eda2e20a4288d2d2d2e0acaca42422e40e2d24e42e2922842e2255f23df40e1a440112e4bbbb0e43e2d1e6add8d88d6a6addd3e8997ffe882e6a21cf332e3a0e781e1f3e89892e6a99884488980e97c886ad0e6addd3e8261f0e9d8d2e3a4488d28828d0e823bf882e6a21bf332e3a0e781e0f0e82886e6add55dddd287f1e9d5fe995efe9254f5234f0e1dfe226f5011015b5b10e791fe1dff09d5fed889886a6a90e49dcdc22429d0e9dd90e3ad0e3adddd2e8260f9253f88330e821af080e13e3a990664e892e3a4488d28828d0e80881887efe88188988d884990add552994d992dddd1e9276f99d4fe99252f5233f0e3225f5d9d011015b5b10e76609d4fe0e3ad0e3addd88d0e825ff884cfed886a6a0e8996a3a3a440e3a4488d288dada88dd1e8251f882dfe2dfe0e80088202f13e3a99081def0e80881889ffe88088ddbdbd3e0a44ce0a0e410ee201ee4d26e45772e54d5d451e9d8e91e7d2d2d54d42d3e982fe02ee9232f88224f8820ef41f7f2e4d9d,0xe2e426df403fe7bfe85fe03fe25cfe0fe1e45a5a9e421ef01e4204f14e400e41e7f0e405fe448e6ad3e6a2d2f22c5f20e6a2bcf6a6a2a3f0e6a0e58582e585222cf5e6a213f41fdf2e4241dcf1e244dbdb2db22e7a2b3f2d25592955d10fedb6a40e6a4422422e43e22a2fdbdb2e2a0fedbdb2e6a21df334e42e21edb2db1e0a4e2899210fedbdb7e6a440e6a3e45e6aa3feca2c4fca6a5e4d43e58585e4d490e585841e6aae40e6a5e47c440a42441e0a2e240e225bf243f40e15fe440114e43e2d882446a0a0a0e45e28992d42288d442e0a4240e2446e2922840e225af242f40e344d240114e43e26ad6ad4eca2c3f1eda2a1f6a722788241f5defe2e6a01100e6a0e50eda0e20eca2cbfca2cff0e6adcdc2b3f2caca441eca9980eca1e6f1dbf1eca446dddddada2c2f2edad9fe2226bf259f240fdffe0e1a229fddfe00212f0e1dbfe019a9a1bbd9fe0eda0e2d88d226a6ad0e4ddcdc224da2c2f899844101d9f01d1440d88d2246ad6a4d46adddd2424dda2c2fdad4eda2aef2a6fda9898d8fe2226afda57fe258f23ff237f0e1a228fdcfe00d114111d7f00400211f0e11faf019a9a1bbd8fe1eda1e3f61d5f0e27e6a2424beda1e6a293f3a280f3ad7fe40e2269f21eda257f6a236f6e6a0210f1411f9f04bbd7fe43eda2e24e6ad2e6a44be6ad6a6ad2e4d1e4dae45eda43edae4fe40eda2a0f6a6a29cf292f28af,0x4e0ad0a0a9a4e0a5a0a0a3e23e0ad77d2ebcd1ebc221a0e2d0e210e2025ebcd108ee20ace23e7305f72fcf1ebc443e2268f2e2677d1bfe7766d6d669e2d2e2dde23e7662fbf91bfe1bfe61e2267f1e291e21a0e2d0e210e200e29a9a1e25a5ace21e91a25d2e733d90bfe0e55a55887e7304f4e5261f3e7572e510fe0e72243e755dd988d011015b5b9911988dd69909d0e9e9fe1e9260f95771e5445d9d4224277fed29e9fe55dd988d0110100fe00fe9921fe21fe988ddd99050fe99e9fe99052f2e925ff9189f9d5d0e28fed0e50a0ad0ebcd5d9d422422d76feddd29d57753e0a1e41eee2de428fe28fe6e457754e0ad3e0ad09ee202ee900ee21a4e29220e6ae7fe6a2e2f0e6a2bff2bbf2b7f2a5f6a8859dfe271f5247f6a22ef2e6a01100e6a0e506607c9dfe6ae7fe2e6adcdc22422cbfd2899844d1200f1ddd441e7fe1e6ad0e6a2e1f1e6a4d1e6a242460fe6a2cff2d26a2bef2baf2b6f8898985d6fe270f5246f6a22df2e6a0110e0209f33433d0040e6a0e5092fe1e9f07cd6fe7e6a0a40a41e6a2d4f0afe2c7f0afe2b9f40a2b5f0a41e6ae2fe3a283f3adafe40e0a26ef0a0afe3a6afe3a25df6a239f6e6a0214f1411fef0431fedafe40afe0afe72fe41e8f1ddf040a0a2e3a48e6adbe6a1e4d6a6ad0e6a2dffae42d5f6a6a03fed2e42d3f03fe2c6f03fe0e42b4f442a4f6a6a29df1e4294f28bf282fa1f,0x64f2e755d20e71e2341f2337f2332f55fafa2e4c5752efa1e4a2edf3e203ee70e290e02e53e00dee203ee9d0e21a3e05a2e0a9a9a9e23e903ee320cee11e396e1922263f1e1ae39a2e15a0e1010e28e1010e90e1550ad233d3e2335f25b0e0a11ae21e90e295771e5bcbcd1e0a02335f5e21e9221a2e3dbe39a4e15a6e102ee2d4e21a00ee206ee9d2e0d27fe27fe0a3e0d00e27fe3e05a5a1e09a9a000e0a27fe27fe32ef0e02003e0a40204ee01a0e0d6e0927fe27fe30af0e09009d90a001090e0922262f1e0550ad227fe2d0e2335f1e2331f0e0a330f0a0a57752e0a0ebcd512d03ee2dd225e90e295775221efad0e25b0e2d0fee27e93e23e93ebc1e0afafa5ebc5e0a8efa0e210e2d5e0ad0a0a0ebc19ee27e97e0a3e9542e533d1e4fafa3e0c7c2e4a44a2e47cae4a0e40e22e50a4233d21102e410e0a0e45e244224457743e0ad20e41e2d9940a4233d21102e464fe0a0a42443e0a57742e0abcbc0e4d20e49e2d420e4220e4d94755d2e711029a550efa5e4a31af2230ef1e21a3e70e23e7572e51a773e230cf3e4a3e7dd21a1ad211029a9a22112e2eafe0e230df1e200e2bb0e226bf5775220a0ad0ebcd51213e20202e2eafed9976fe57752240ad5bcd45dd21a1ad0e2111e2002211029a9a22114e2d2eafe2d3e20220d8f2e2977fe9d2bb0e226af9c9c8efa0e210e200eee23e7306f72fdf2bb3e2269f2e2,0x50efa550efa34cf1efabc54efa347f0e5335500525535525500e52a55fafa0e542557c5fa52d55315f311f5507e5270f58efa0e0a10e0a09e0a1efa325faa31dfaa310f2e0a02e0a2e5309f5300f0a31fe3e0a26ef0a59bfe5aa1e50ebcd0a00eefad5e0a1ebcdfafad0e0a348f0a1efa346f344f5ebcdbcdbc00a1342f10a0338f0afafa43ebc0a40a4e8fe05fe0a326ffafa39fed2ebc324f39fe31cf39fe30ff4b39fe39fe8dfe0a39fe39fe40a0a42cfafa30bf1ebc2c308f2c2fff2e4e8fe0a426df42c5ffe2c39fe8efad0a0a0dee205ee9fa2200e210e23efa9a9a9e23e91efad5efadfa1e0a071517053efa0e0a0efa0e4a32df232af3e0a7efa22323f231bf20efa313ffafa30cf722d73e290efa0e7307f92fef1e5992efa772edf2226cf2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 1627 [0xf9480321474803218147694803251408480320851408284803251408486803251408483251b947480325b9474803251b9408980325169803251479848032517984803251408480325191d794d0325147590325147594803254711d4803214748032ba1478b03251478b4803251408032cb514748032cb514087b480251470a82514603a825147480a8251472903251472948325147294803251408e8c803251408c80325d91408b8c8032147c80321647f8c80325140899c803251408c803251e940889c803251408a9c803251408c80325178408f9c8032147c803218147c80320851408c8680325140829c803251408c848032514080fc325147c80fc32514085cd0325147031d325147c8031d3251408d6e03251470325135d47c80325135d408ece032514703fa25147c803fa251408e83803251408380325d91408b83803214738032164738f803514738034951473803492514087a380325140838031925140838890325140838a90325140838032517840838f90321473803218147386903514738030851473828032514083868032514083859032514082938032514083803251b940838480325140838c832514738c803514738c8032514080320b5147380320b51408a0d03251470321c5147380321c51408b6e032514703251f1d473803251f1d408f7e0325147032d851470332d2514770325147e8032d851408,0x29032164729f80325140829034925140829990325140829031925140829890325140829f90321472903218147296903251408290320851408292803251408296803251408295932514729590325472959032514080325145d4765d032514703251b947036c2514729036c25140803290d51472903290d514080373d25147480325147e6e03251470325155d47b80321b9470321b9647f803251b94080349251b9408e3d0325147e3d03251b940803c1d2514703c1d251b94089903251b94080319251b94088903251b9408a1d0325147f90321b947032181b9476903251b94080320851b94086803251b9408593251b947290325b947e848032547e84803251408480325d947b848032147480321647f848032514084803492514087a48032514084803251e9408894803251408]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1991) (nx := stop_x_7) (dH stop_P 849 6812 [0xd40a1e7d2d2d0a2d42de9dde9d2e91e836bf2363f1e0a2e20e4266f9d90a427742422e43e294a4ad9d9d4e0a0e41e2d884d4d4e43e25772371f2368f1e0a4e24425ef42dbe3bd3b1e0a081518053e3b0e0a0e7c0e4ad2d3e0a3e7cd2e7cd2d20e3bd3b235af522d83e21e7cd55852e3a3e7c4552282852d1e3ad0e8367f836ef2e0a1e4a0e20e7c9e4a3e820e81e7c0e236af2362f2e0a1a4e4a0e81e7c4e0ad0a0a0dee2d0e7c0e5852e3a5e27c2200e215e0abe26a221e0d16fe16fe0a3e0d00e16fe3e05a5a1e09a9a000e0a16fe16fed0e02003e0a4020eee0d16fe16fed0d1e00add0a009efe010e0d229cfe1e00add88d2e0a0e05fed0a0adbe28898942d22d16fe16fe1e2361f4e0a1361f4e29cfe2be10dee29e35e2de3be29ffe2214ee322e101212ee11e302e17dfe2e1d2e1d221c7f1e1d88d4e0ad2dbe29490e82d22d3320361f2d6e0a4e21c7f21e01e0a3e00fee21e80e02e3a5e2dd1e21a1a4e05a2e0a9a5e0a1a2e2d2e27efe227efabcbc6efa0e210e2022ebc2efa1aee2be93e23e964a4ad1bfe4a4a66d6d669e2d0e21a0e200e210e210e2401ee2d00ee2d4a4add66d61bfe1bfe63e24291e273fe1e27e6a440e6aae403eeda1e898986e4991eda58fe6a46e6a00e41be43eda2e2fafa0e534df2e5115533df0555b55fafa0e57c5316f65505e5271f0e53efad55255255155d450e25525d2d55990e5,0xfed40add2d1e2d23dbf2d4e23ccf2298982393f0e24dfe381f1a1a2001e2111e2011219a9a0e200e2359f22dada26e3b02ee21e3a3b9f3a3a7f3a2392f6e24e0ad0a0a2e2be3b00e21be26a7e0ad4a4ad2e05fed1e05fe1e2d00ee20a3e23cbf1e23c6f4a4a3c2f3b8f3b1f3a6f3a0f1e05fe2391f6e2380f20e3b0e200e210e22e05febe20e4d4a4ad44a4a0a4d0ad40abe23c5f4a4a3c1f3b7f3b0f3a5f39ff0a440a5e2dae295e20ce242e2d4a4ad4e0ad3e0adde2d3e2d0a3e23c4f4a4a3c0f3b6f3aff3a4f39ef2e0a9be206e21ade2da22d1e3add830fe88d3a3addd2e898991e890e89892e3a228899889824e7cebfe88376f332e3a0e78358f0e86a883ad0e3addd2e8ecfe3a3a38df1e86bfe99d8d2e3ad470e28828d0e837ef882e7c375f332e3a0e78357f0e84886e7cdd55dddd46fe93aef0e905bf1e9d5fe7cfe9d889880a0a90e05fe99422429d0e95775011015b5b10e775fe356f09d5fe27cf9d0e3ad0e3addd88d0e838cf4e8374f080e13e3a990664e892e3ad480e28828d0e82884889efe88288988d884990add552994d992dddd9d1e939df1e9d4fe577528df9d011015b5b10e76609d4fe0e3ad0e3addd1e8d0e3a38bf1e886fed887c7c0e8990a3a3a05fe05fe0e3ad480e2882288dd5e80088369f13e3a9908355f0e80882887dfe88288d4a4ad3e0a1e404ee206ee407ee226ff4225772e54d0a,0xe3fd2d8d9d9d822d1367f1ddd2213fbf1e3bd0e3b3f5f1e3b05fed1e3b24243ecf7c3e6f2d23b3d8fa4fe3cff889898397f55d6fe1e7c0110e036ef33233d0020e3b0e50c3fe35df06ad6fe6e3b2e0a1e3b3eafaa3dffaa3d3f2e0a1e3a3bbf3a3aaf3a0a396f2e0aaa3a89fe3a5e3b00e0a13e0a00e0a35cf0e0a6a3e0a05fe8e0adde0a1e05fed3b3bd0e0a3f3f0a3b3b3f2f2e40a40a43ebf3b3b4bd2e05fe3e9f4b3def4b3d2f4b4b3cef4b4b3c9f3b3b3c3f1e05fe3baf3b2f3a9f3a1f4395f4e8fe0a444bd1fe88fe4b386f37cf1e3b37bf0a5e05fe0370f10a1365f00abce8fe0a04b94fe0a35bf4b00a0e48e3bd0a0abe23c8f0e7c0e5852e3a1e27c03ee291e21e7cce26a1e24e7c8e3bd40e0a4a4a44a45e3b3e8f23ddf20e3b3d6f3b3bedfe4a4ad4a3e5852e3a95590e58523e7c36cf2364f2e0afad2e4a0e40a423e4a4244e0c44a2e4ae4a551e44a4a41e4a377f334e0afa3e4a440a42420e41e24422385f3320111e0a4e244d88424e41e28994329f240a420e41e0ad8842e0a05fe05fe2e45e2d420e4244894384f3320114e0a32cf42e2447cd3bd4e4a3dcf1e23c7f4a4a72281e4a3e3f4a3e6f1e3b2e2edfe2e4a998383f4a4a2e7c01120e3b3e2dada235af51e21a1a1e2dd2d223dbf3e2394f22d88d220a0ad0e05fed0a2e23dbf8998382f1a1a2011219a9a3e2dada2001e2111e2d88d2240ad0a05,0x75752e2b2247e7420f331e56a6a4e7fa7755dddd0e9433f38cf0e9429f889011015b5b0e3a0660e95771e544dcdc224296fed29433f2f5f9d55dddd9433f9938bf0e918ef9d5d0e2bd0e52b2bd0e4ddcdc224bbbbdc8feddd29d428f889011015b5b0e3a0940af0e9303fd98e2bd3e2b44d4d45e2bd7d70e2bd47a7a7d1e407151705be2b442740ff7d72790e10fe0e7d9d2e5390f38af91ebf41e7993e10fe50e42e75755e42e7dbdb1e94e10fe0e441af4416f2e41ebf42e71a1e77e2bbe45e2bd7d72b6e405ee910fe4400e41be420e4d3e9d2e0422fe22fed3e0d22fe22fe404003e401ee0d00e22fe3e05a5a1e09a9a1e040e028e0922fe22fed0e0900944d4389f943e01090e055d0e4d45770e531fe31fed6e42408fd0e744e9d22fe22fe1e4415f6e404405f41415f0e901ee309ee103ee96e38e44e13e916ee322e142e140eee11e392e10196e14388f941e15770e53e4d4e4d2407f2d43e940e9d3340415f4d9e41660e90e02e500de401ee003ee9d0e41a3e05a2e49a5e41a2e0d04e9677d47766d6d6627742662e4d71a71a7d706171607161e417443ebbd5ebbd3ebbd40ebb40e21e43e766d9446438ff221eaf41ebb222ebb977d41e7d7d74e41e7d76e4ae7d662e41eaf441e25e90e3b3fbf3b3f6f0e3b3d9fa5fe3d0f3caf3b88398f559dfe387f537df2e3b01100e3b0e506606a9dfe3b3fbf3e3b422423,0x5397f4e50050e35005545535542e56a6a505412f0e55e2b0a40a41e2b45df0ffe455f0ffe40a0a42e5446f5440f0a396f0e0adafe45190f50ffe5e2b041ef141419f046adafe40ffe0ffeb7fe4411f409f040a0a2e546e2bdbe2b1e4d2b2bd2b2bce445ef2b2b51fed2e445cf51fe454f51fe1e42c2b2b447f1e42c445f2c43ff4395f2e42c18ff2c51fe431f40e2b8e400e413e400e4410f0e4bc440a442e25dbdb0e52e2b0e4422f331e46a6a442e21edb2db1e0a3e22e56a550a44242e0a3e244430f3340114e43e25772442b0a0a0e45e2d9922d7f422775442e0a40e2444e2922d224442ff3342d9f240114e43e2755d2e7453f1e726e70111e56a6a71ebb40df5e7571e5dcdc2243e747740ff771a77477ddbbbbeefe0ebb2394f2d9fe42ef1a1a427f011019a9a1dad9fe0ebb0e25775222b2bd0e4ddcdc224bbeefed99c8fe4410408f01d144057752242bd0a4d40add2424dbbeefebbd3ebb449f996fe9d2393f2d8fe9c9c42df1a1a426f00d11411407f004011019a9a1dad8fe1ebb40cf6406f0e25e2b24248ebb3e7444f743ef2392f0e2d7fe41e75e2b041df141417f046ad7fe43ebb2e24e2bd2e2b44be2bd77d2e4dde45ebb2b2b3e43e7443f743df2e4391f2e41e742cf40e2b0e400e41be43ebb40bfbb442e20a427752d2d2e0a40e2d24e41ebb22d224442bf1a1a40112e4dada4da443e25d3e738df3e,0x430e400e428e41e00e4d0e47dfe0e420e4d7e0d8800dd00ddb1e0ddc00e42e049cf0e0494f0e0470f0e046df0d88d1e015b5b13e089912049cfd4a4a04e0ad1e0a30e2d0e240e2000ee0a011ee2d4a4ad046cfd01e0a42e29ffe2e2274f2e2d0e0d88d1e015b5b1ae0d9190e800dd00d4a1e00a0a00d47fe00449cf0d3e020e046ff0e046cf0d2e01e3a3e0d88d1e015b5b2e3a2e0d01e3a437f82f3f8dd1e01a1a4e0d11e09a9a1e0d0e020e010bee06efe0e0d01fe01fe006fe01fe01fe09fe0d09fed06fe0d01fe01fed0dd009fe06fe06fe09fed01fe01fe2e0d09fe0d06fe0d0d0d01fe01fed046bfd009fe06fe06fe09fe436f39af2f2f273f0d6cfe2e05b01fe01fe13e0d01fe01fed1e015b5b1d00e01fe8e05a5a1e09a9a1e040e020e0d00e01fe8e0d09fe1e0d06fe1e0d0e0d3e0d01fe01fed1e015b5b1435f399f2f1f272f1e192e0c5fe06cfe0e0d2e01e3a3e0d88d1e03a06fe06fe3a01ee01e82e0d01e3a434f82f0f83e0dd1e0d01fe4e0d09fe1e0d06fe1e0d0e0d0e01a0e046bf0003ee309ee12e396e198981e102ee340e126e12e00bee318ee006ee12dfe2dfe112e32e2a0e04e1433f8e9fe81e0d882e30e90e12e5bd0d01e1d03e893e1d1d2e12b2b0e5463f544ef1e5398f4e5424f050e12e56a6a50662e53e2b4455d25525d2e5455155d5540e50e2b550e2b462f1e2b41e542552b52d5544df3e,0xf502e3d10e00e12e5b4b5f04a5f01e1485f000e10d8ad11fe00dd08a11fe11fe8a1e0d8a0d11fe0d0d0046efd08a11fe11fe8a43cf39cf2faf275f0192faefe004d9f8a08a11fe11fe8adddd0dd0d4d1f8add2e8a09e8ad33d2e8ad503301e8ad2e8a3e00e8ad8a8ad0d0d2e8ad553302e58580850e04e8a005e8a4825284500481f5d8001e8a1e37e03a11fe11fe3a02ee0d01e3a43bf82f9f86e04c3f8a1e04bef11fe1e04b0f0e04a0f0e0497f2e0475f2e046ef0e04cbf1e02e3ad8d1e01e81e8ad83e01e3a00d88d3e01e80e05002e8a3e01e8a4bdf0e3a4aff049ff0effe0e0474f03e81e8a0e03e3a4a3f84abf1e0882e37e8a1e03e8a1e01e8a01ee01e82e0d01e3a43af82f8f83e0a6fe8a2e03e8a4bcf8a1e04aef0e049ef0e01a2e0473f2e08e31e03e8a1e01e8a01ee01e51e02e58581e0d2dfe2e03e8a9a9a1e040e020e01a2e0d2e08e33e01e1dfe1e01e0cfe00ee02e70be93e02e1dfe3e00e29fe6e0cfe40e025e03e92e57755067f067f5be09e90bee0900d05ee91a0e07e8ade01e82e0d0439f82f7f83e0d8a1e05a5a4e04adf0e00a0e0495f2e0472f2e04e31e03e21fe1e03e21fe1e00fed1e02e2a3e0d88d1e01e00fe01ee01e82e0d01e3a438f82f6f83e0dd1e0dba4e01e21fe40e049df0e09a2e0471f0e02e5bddbdb02e4d5e406e4ddbdb2e0d6e4ddbdbd046dfd02e439bf1e40191f8afe0d0e,0x11e5bdcdc2201e148ef0e09e33e08991d019e31e0115e0911802e14e7f302e3d10e00e12e5b42201e148df000e153e00e8a2e04fff8a0e07193f08004d5f500e1a1e00e8a0e9a004b9f2201eec480f00114e01e8aec50bfec50df0e89980e0481f051a070e07e8ade01e3a2e04f5f043ef3a2fdf3a3e04e6f8a02e8a4e04b8f0e020e01a2e047ff2e04e31e03e8a09e8a9a01e8ad1e03e2ad03e00fed8a8ad1e01e00fe5e08a2e0507f004fef8a8a4fcf2e04f4f01e00fe43df3a0f2fcf279f3e04e5f4d4f1e01a1a4e0d106e00fe40e020e01a2e047ef0e02e1d6e0a7fe1e04f3f39ff278f004e4f4d3f00e1a1e059fe59fe00e40dcdc0e020e020e047df000e1d33d1e015b5b10e0a7fe89980e04042020e0d0e0d33d0d0d1e015b5b15e0d3afe0a7fe0d3e04f2f989839ef277f004e3f4d2f00e1a1e00a0a00e9a00dd1e0221e040e020e020e047cf000e1d8d2e3add8d3a3ad2e8338894d1f881e8a0e50e8a07fe07fe0e3a4b7f84a7f81a1a88487f47bf4e89988003e3a98909802e30e3ad3ad2e833888bfe990088d13e3ad8d808d0e84d0f881e8a0e50e8a0bfe0bfe0e3a4b6f84a6f81a1a88486f47af882e36e8a18ee30dee0d104ee01e9d7e57751e915b5b15e7d11d11d0d002ee94cef884c8f88d9d94c4f3a3a4bff3a3a4b1f04a1f0498f00476f01e1ce3d11d0e1d11d0117e02e2a2e04e1939df9276f1e04e2,0x14f4f2e173a6f727ff2e11a1ad5e12121141400d1e122e1660e00e14f3f3a5fa2fe53352663e14666e10e6d99611a1ad6e63352663e1d7e621211d149e1d2e6110e00e14f2f966d3a4f27df9e3d99d9e70e39ecfe0e91dfe771e32e4c5753e718ee30bee01a102ee001ee309ee1ce95e11ace191102ee8a514f1150ff050cf0503f0e8a4e58580196f80ccf504cbf8e8a4c2f3a3a4b2f04a4f049bf00479f01e1002e3d1d1e15591955d1dfed0e30e01e8a525f1100114e0502f304e14d9f300e31e00e12e5b4bbf04aaf01e1493f0e07e3d1d2e189911dfe018a02e31e03e8a1e01e8a03ee01e82e094e58584e01e8a2e00e8a03ee00e37e8a01ee01e3a2e04eff0440f3a300f3a3e04eaf8a02e8a4e04baf0e00a0e05c2e0492f2e04e303e8a1e03e8ad08a8a1e3d2e00e8a523f3351ff1e00fe05ee0501f334fdf1e00fe2e04eef043ff3a1f2fffa1fe3e04e9f4d8f1e05a5a1e0d00fe2e040e04a9f0e09a2e0491f0e02e10e8ad0e8a51ef8a512f500f8a533588195f0cbf4d7f54caf1e8a0e50e8a12fe12fe44c1f7a7a2242249af163f490f483f478f2338a51ef01101e8a0eec50bfd0899800db24a3f2dddb0020e8ad51ef1e8ad01104e8a511f50df0d05335889dd8dd98194f0caf4d6f54c9f1e8a0e50e8a0e44c0fdcdc220e44abf04a0d4ad4401a1a499f162f48ff482f477f23312e013e02e14e8f300e31e00e,0x19090e87e34f0fe1d7e1469fce1d33d5e1d10e302ee140e1209ee1d33d7e1442f3acf301f285f1e091e1cafe1e17e8a1e03e8a1e01e8a01ee01e82e0991e3a98983e0a6fe8a02e8a4e00e8a6e00fe40e020e01a2e06efe0e02e101ee309ee105ee9be340e125e13e918ee354ef322e346e353ef2e3539f2e303e32e2a536f1533f192e302e31a2e34f6f32e53abf9284f1e702ee30a2e1549f08ee11e3003e14eff053aaf5283f12ee115ee354cf2e141544f0eee17e3003e14eef02c3a9f2c282f1e1be35523233548f3453cf33232a1e50e32e5d553e32555e30e7662e531a0e3d7e350e354bf323343455d553e34557e353bf33232a5060e50e34e51e34e0ad3e0ad2213e0a07ee293352ef9114edf1e0a96e2d20e30e2020e15e0abe2420e90e203ee3545f9e1990e10e91e341545fbe11e96e3d1e4d3e40e15e4d40e30e4040e1be453df332e1538f5e4531f1e411d0e493352df9114ecf4e491e42490e41197f91be3545fbe321d05ee1990e14e99e3d11211411be011001e3d10e00e18e5bd9909e3211404e3d10e00e102ee5bd2e0110e0d9011a0e3d9e3211d1e753af1e11a1e13e70e12e71a773e1539f7e675753e7be1d33d5e1dce1537f1e1535f1e12e77e193a8f9281f0e191e11e3d02ee120e143e11e91a102ee322e1d07ee12e7003e14f5f073a7f7280f10ee114ee2a22e14ae1d4e11aae1530f12e7003e,0x11d2e34e657bf3370e68e11afe61afe60e899856cf331a1a6e3563f221130e10e300552f51e11a1a1e17e3de12e3577f2e1444f3a306f3a02ee100ee3562f0e126e10e07e18e2ad8e2a05ee157ff112e2a576f6e1443f3b1f305f28af1e102ee2a40e126e12e01d4e11e6575f113b0f289fd3366e10e6899856bf1a1a4e14410e22e10e0441e1222e1d0e633d2e1d669e1d2e61e1574f1196683aff288f56af1a1a4e1d61e1221e1561f410e22e10e0d5e3d3d332a2a1e91e89882e3993e3a98906600e31a0e3a8fe5e355ff3559f373551f0e88a882e32a91e31e8304f99d076e3d8d80660e8569f331a1a6e355ef3558f373550f0e88a8a1e31a1a0dee312ee008ee14f7f0112e533555b5b11e7d11d11d0d0de9d02ee98e355cf1556f1e11e04f1f9d92e3d11d1100113e05e2a0e01e193aef9287f1e00e30e00e12e5bd0d2e09e355df1557f13e04ebf0114ee3d2e322e346e3d2e3552f2e303e32e2ad1d11e3d392e302e32e5858185101ee309ee1d6e32e58581e1be3d41e1d29e18a1114ee322e1412ee13e93e1be96e3d2e40e30e40e15e4d40e30e4040e1be4d332e1d5e4d1e411d0e4d33dd1146af2e43adf3e49efe420e41198faffe1be302ee1d11889890ae3f0fe0e12f0fe2e146af11e34e0ad1e0a1e3d0e21e100e29a2e0a5a1e0a32e216e0a0fee2d33dd11469f1e0a42e27efe2e2286f2e2de2a3e3ce1d1,0xee309ee18e3570f2e1445f3b2f308f28bf1e102ee340e155bf6e12e04e3589f32a57cf33533883589f5e30e1afe660899856df331a1a5e37a7a22423554f28a3221e3ddb5e3589f1e3d8e32a606035338898986e3dcdc220e41e3d4a1e323553f28a4e35e02e30e00e18e5b89907e342213e0541f0111e03e30e00e100ee5bd2e01008906e3dcdc221543f013e0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 := dS 1618 [0xb03251476b032085140803251243f470324b51470324b085140803492085140899030851477a03208514080319085147031920851408020851784702081814669020851479a03251479a03208514081a03251471a0320851408e828032517280321647f8280325179928032514087a28032514082803251e94082803192514088928032517a92803251408280325178408280321814769280325140828032085140892d03251472892d0325140803251e8d472803251e8d408ec032514728ec0325140803203d51472803203d514080324d25147280324d2514086803216479968032514087a68032514086803251e9408680319251408a9680325140868032517840868032181476968032514086803208514082868032517f3d0325147f3d680325140865d68032514080325113d47680325113d40894d68032514082c03251472c6803251408a0d6803251408032aa514768032aa5140822d680325140833d6803251408035a2514768035a251408e85903251408b859032147590321647f859032514085903492514087a59032514085903251e9408895903251408f95903214759032181476959032514085903208514085968032514080b1d325147590b1d3251408dde03251475982e032147590328ed14721d03251475921d0325140803252d51475903252d514080314d2514729e8032547290325d94729b8032147,0x3e6d251473cd0325147a90d6d32147a9032e1d14703dd325147032fdd514708d03251470492f32514729d032514703251bed47a3d0321784703217820d47b803217847032178647f8032517840803492517840889d032514703bdd251478902517847a902517847ede0325147f4d032514799f90321477af9032147f90321e947f9031921470321e0d46e80321814703218d914788032146f803218147034921814799032181477a03218147032181e9470319218147e86903251408690325d91408b869032147690321647996903514769031951470305d251472cd0325147034dd25147c6e032514703251833f471cd032514784d032514702dd325147e80320851408032085d91408b803208147032081647c3d0325147032ca5147032ca0851408abd03251476]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1991) (nx := stop_x_7) (dH stop_P 1419 6823 [0x574f00975fe9d3b6fe1fe005a5f1a1a0e00a0a00e9a00dd1e0221e059df400e20020e058bf000e15d3e735e71102e4c5757e7880e6b0bfe0bfe0e559cf9593f2e72e31e6b05e6bd3e6b03304e6b2e00e6bd6b6bd0d0e04e6b005e6b472527450058df7d70093e6b573f334c5f02e53b5f928ff1e7333e6b9e02e4c5753e703e74e6b0e04c5f001e6b5a3f0e5599f0592f2e02e306e6b1e03e6b1e01e6b03ee005ee91dfe2e03e6b9a9a1e040e025e03e95e6bce02e707e93e01e31e03e29fe1e04e6b00e33e0598f0e00a5e03e91e0cfe5e2a2e0557751e01e0cfe00ee02e70be93e0d00e2a3e01e29fe40e0591f5e03e9ddbdb02e4d1e4d2e406e4ddbdb2e0d5e4d449dbdbd056ff904e49440199f90d0e430e400e428e41e00e4d0e4240e90e400554e02e90053351e015b5b13e01e9ddbdb0e0ddc00e42e0590f3e00e92590f0d4a4a04e0ad1e0a30e2d0e210e20ae0ad2e2013ee294a4ad056ef901e0a92e24296e20053351e015b5b0e5ae06e900d4a4a0e00a0a00d52fe004590f0d6e00e91e05b7713e0d77d1e015b5b1d0e038e05a5a1e09a9a1e040e020e0d03ee0d1e02e71e015b5b193b4f928ef001a013e09005e301ee157df0e34e58581e102ee3906ee38a3e11a1e108ee3586f7e32e2a584f0582f01e390e34e5858085003ee31e07e301ee12e3571f2e1446f3a309f3a02ee102ee3565f0e10a6e10e07e1,0x72d274d6e1ad3e1ad1c4e1acdfe1a1a5c2f0e1a0e7664f8f2e4c3bcf7296f6e1a78fe1e1a1cd2e733d2e4cd7d0e7d77d1cae7d0e766d2e4cd7d1e1acdfe772e1a04e150e31e02e30e08a000e12e2a5a2f0597f2e07e3d1d1e12e58a555e6bde01e50571f2e053bbf5e2fe3e02e6b3e05a1f0e00a8e04e303e6b1e03e6b524f06b6b5e30e6b5bcf335b9f1e0cfe0e05b4f03ee02c335a9f1e0cfe0570f2e02c3baf2c294f3e05a8f00e30e0526f0cfe2e040e0596f6e02e15d6b6b0e55b2f5532e519cf2e58a50e6b12fe12fe0e55a0f450e2552558ff2e50112e50e75d2e5055255d5500e5d50e6b5501104e6b5b1f50d033e5d5590e519bf2e58a50e6b440e54455594f254455055d550552558ef0e51e03e11e00e30e00e11e2adcdc222e09e33e0d991515f019e3d1100117e0911d111e01e3516f10e00e12e2a42203e11e00e70e01e700e719af1e72e6b2e00e6b9a9a0e559ff2201a0e058cf1e73e02e575753e70e058df771a770e05e6bce02e70577f2e073b9f7293f3e02e6b3e059ef0e028e04e31e03e6b09e6b9a01e6b5e2a3e0d77d1e01e0cfe5e06b2e05aef02e70576f2e01e0cfe73b8f7292f3e05a7f00e2a3e0d106e0cfe40e026e02e15e05adf00575f003b7f291f005a6f1a1a0e059fe59fe00e4004400e22e00e153351e015b5b10e05adfd9991fe0e04042022e053351e015b5b15e0d53fe05adf0d1e,0xad5dd33d32a2a3dd0e1ad1a1ad66fe1a615f1ad0e1a607f0e1a98983c0f29af1a607f01101441dd7225227dd542243e1a0e5ad5a5adddd1e5ad7d70e5ad5a5ad7d79e92e7a8fe55fbf752e5a4c4cebfe55dbf7577afe75c2f70e1ade95e1a7e6b1e03e6b1e01e6b00ee03e757af1e02e4c3bff7299f1e02e6b3e03e6b9a9a1e040e028e01e6b1e30e6bd7e7603f377003e4c5e7f75d6f6e70e50e6b0bfe0bfe0e4cd7d4e75e32a1e5a8fe55d375e35ecf55daf51660e5569f5e3dd33dd3373d38a5505516ee322e1412ee15fbf2e302e11a2e14fbf12e4c3bef7298f1e1be3d33dde7d770771e35f8f33e4c5e6f75d5f3e75d5d3e50055d32e55ebf55d9f5055c1f0e54d0f55770e8a0bfe0bfe0e5d5d51a1a55dd553e37e2b445e2bd2e45e2bd7d72b5e43e7579f74faf2e43bdf1e41e75e2b00e41be400e4d0e41e2b20e42bd77dd8e7d7d1e2b5e5f5e4f77448e7d331e4c554e70efa775d5d1e5ebfe55d5d2e5dd72255255c0f0e537ef55d332e50e75d76a554558efad6efa0e210e200e29a0a0a9efa2e2d11ee25dbf0efa0e7578f74f9f1e0a422efa2e2297f2e2fad2e733d30bfe4c4c3efadd55de7d0e7d7d1efa40e72275d4f5d3f4e75d5d3e5d5d2e54455dd7ca55bff0e523bf55d332e50e75d73b5520e5d3e77afe0e7662e575750e1acdfe2e7cffe0e7332e57575773e1a8e1cd3e1cd66d9e1c071617065e1c4,0xe771a1a1e83372e3a787d5e7ae86692e3a9891e1a5e9ce5a1e0bfe64bf3363cf1e5ad2e0bfe62cf33ba623fba61efba610f3e5a1e0bfe5a9f334fdf447f3c3f30bf29dfba19dfb0feba5a610f5a5e0bfe0606f1e305faf45eff37bf5e9f5e1f5dff45d8fbaba99fe5d0f5cff5c8f2eba7bd3644f363af7b625f622f619f60ff1e15fe60ff01101e7b5f3f45eef0e25ddf40179f5cef03e15fe19fe63af0e7b0e0bfed0e3761bfd78998d5d070d7d0500e3d0e32a60ef1e360ef4e3dcdc22406608e31b1b373d38993d51e3d72e31a0e3d8e315fe0e363bfd33732a60df0e39338360dfd373e3d355e342240660e4a1bd63af33d1e19fe15fed0e1b0e0bfed0e31b624f621f618f61ff1ad7ddd760cf0e19fe9dd8dd9819fe60cf01101441445edf25e0f25dcf0e47dd5dd7005098fe5cdf033acd1a1a30e1a60bf1e1a60bf01101eac5f2f22ddfe9e1a0eac0e0bfed3d61bfd61ff3389981510701710504e35a330bfe2e3d33d0e31a33e1a617f60af0e393381a6dfe360af0073e30055e35f1f22dcfe1e1a5caf1a5c4f0e1a6e2ad1e0bfe1e1ad2a2ad1e0bfe5e1a5a2e1a616f1a1a609f2e1a772a2a4fcf1e0bfe73c2f729cf2e1a609f7071e2a05f9f5e0bfe4725e8f2745d7f3e1a5c9f1a5c3f3e1a8cddd1e1a615f7608f0e1a3c1fe3fe1a608f0110144dcdc2247e1ad33d32a2a30e1a615f89982524742724546cd2e1,0xf0e360af93389c9c360af0083e30095e366af22426f00e0f1a9c3e1ad2e1a4e07fed1e07fed2e1ad2a2ad1e07fe7e1a5a2e1a681f4e1a609f772a2a4fef1e07fe73c6f72a0f2e1a609f70676f1e2a075e07fe4662f272657f478e1ad1e8cdeaeadd3e1a680f1e1a608f3c5f29ff1a608f01101e8c44661f0e2655f43e1ad5ea2e1ad33d1e8c0e1a680f8998992484282994d1e6cdd530fe2e1ad33d1e6c30fe30fedd2e1ad1a1ad6c1a680f1ad3e1a607f98983c4f29ef1a607f01101e6cdd82292289d9669f4660f0e2654f43e1a8a07e8a1e03e8a1e01e8a03ee01e80e0992e3a98981e0a6fe8a01e8a4e03e8a9a9a1e040e020e01a2e0d2e0333e8ad5d2e3add8d3a3ad3e84d1f881e8a0e50e8a07fe07fe0e3ad8d81a1a88dd4e80e988003e3a98909801bee322e1412ee11e392e10196e198981e1a8fe331a1a0e3dbe3d3d33dd3d33732a9e800e82e93e3a9891660e97e6a440e6a8e45e6adcadca6a5e4d441e898984e4944989858fe6a45e6a00e41be400e4d0e4243e6ad1e6add5d88d6a6addd3e87ffe882e6ad332e3a0e78d5e89890e6a0e9884488980e92888e3bd6e3b0e210e202ae3b17ee21e898987e3b4296e2d1e3adebfe881a1a1e833d1e3ad530fe30fe0e5d3a3add887ddae89891e3a40e82e988980e98ecbd3ecbd66d9ecb081718075ecb4827284703ee1a993e7662e3a98988e1a977d1e3add77af,0xf5a1e07fe2c33501f2c3c9f2c2a4fba1a0f2cba5a610f5a5e07fe0679f1e302c4666f348f2c65df65bf42cbaba11bf2c653f64ff2eba0e5ad5a5a30fe6bff30fe6b5f1e5a69ff1a699f1a0e5a693f5a2eea557cf5500f2e53c8f30fe30fe2a3f2a2f519ff51a678f5670f2e54665f664f5659f30fe451a564ef1e1ad6baf5dd53e5a1e1a687f5deaeadd55d5ebfe545ebfe558fe7ffea0fe55d1e7bd30fe30fe36bef36b1f6a4f7b7b692f68ef684f0e15fe60ff15fe60ff01101e7b4224011af652f0e4ad5d2e15fe19fe6b1f0e7b0e07fed0e37686fd7899899d080d8d9903e3d33d336a3f331e2a60ef360ef4e3dcdc224066033d331a1a5e31b1b373d38993991e3d81e3d331a1ace330fe3315fe0e36b4f6a2f3d33731e2a60df9338360dfd383e39395e342240660e4ad1e1bdd19fe6b1f33dd5d2e19fe15fed0e1b0e07fed0e36a1f1b1b691f68df683f68af1ad7ddd70e19fe60cf9dd89d9819fe60cf01100e1bdcdc220e489d9dd800905cfe651f0330e5ad5a5adddd1e5a0e1a696f8e1a7757bf74fff2e53c7f72a1f719ef1e1a0677f766df02e5663f7658f71e1a64df4e1a69af1e1a2e5a1a1a687fae1a7afe0e1a7afe3e1afb1eacdd2e1a33e1a60bf1a60bf01101eac66bf22427f3e1ad5fb4e1a0eac0e07fed3d686fd68af338998991080181990d331a1a7e35a3307fe2e3d3d33dd1a1a0e31a33e1a682,0xd7e0233d1e02e0a4241e05e0ad1a1a02e0a9a9a442e11e04e46e270cf0e06fcf226ecf42244dd011a1a011a1a01e9a1a1a19a9ad11cfed40e1d1d11d21a1add00411d0d0e0d110d2e621a1ad00411040e0110029a9a1e1682f1a1a617f0110011019a9a16fbf6f5f20d8f26e0f449f3ccf222aef2a6fd1a1ad2e1cfed1e1cfe21a1ad2d2d3e1cfe21a1a4d242d43e1cfe0e1a681f1a1a616f5aef57ff530f507f1e1cfe6f4f226dff43cbf22e4fe461a1ad3e0a4402ee0a1e45e2680f1a1a615f5adf66a7fe7e0a7e4225e41a7e25772e508fed5d08fe557752d2d1e0a4ebbd9ebbae923e93ebbd0e930e900e910e910e940e9499aebb3e90ad27752d2d2e0ad0e2d22d0aae26daf1e22acf22d1a1a67df01101e0adada6dafdada2acf8e2d88d1e3a13fed0ad13fe0a0a88d2d2d1e0a01eeda1e85acf852ff2e3a448f1e24edaddd8caca1a1ad8612f80d181d080a0a4843a0a0a4448f9eda2e20ad288d2d2d2e0ad0e2d22d0a4e26daf7e20edaddd0e1ad611f01101e0abbbbd24eda3e20e5a6d2f336c8f336b7f0e5a2efb0e5a695f5a5a690f1a689f1a557df33503f502f2e53caf52a5f51a1f51a067bf67af3671f302e5667f565cf51a5650f59e5ad6baf3ddfbfb69af3dfbfbdd55d5a8fe305a8fe3a6fe4d1f4d9f553e07fed5e5a6d0f2e5a1e07fe6c7f336b6f6a5f2e5ad2e07fe6a0f33ba68ffba688fba2e5a61,0x41e9a8e6cd0a0a02ee2710f9e2687f0e1a0e56650bf5e0a2b3f22e1a2200e215e0a6e2d0e290e2dbe6cdba1e0a04a1514a053e6c0e0a0e1a0e4a71ef2718f1e0a00ee1a70ff07ee1a61df55581f550af1e595d595612f553cdf222b2f2a9f1e1a61e0cd20e4a1e272af2721f4e0c1102e6c2e4a71af6e270ef22705f0a9e4a61cf5226e4f67df4a4a611f22b1f1e01e0a1e0be0a03ee0686f4a4a61bf1e01e0a5e2dd1e01a1a4e05a2e0a9a9a7e2d0e090e08e3d9e320dee15e3509f2e144bf222a8f1e102ee32e01a1a9e1d0e191e1d0a2e633d0e21e14e0a3e170bf1e1704f2e61e1508f6f8f226e3f22b0fd1a1a4e13e03e24111e2d1d10eee35e0a0fee11e392e2d6e15e2d2e05b54fe54fe11d00a2e0d00e54fe3e05a5a1e09a9a000e0a54fe54fe720f0e02000e0a2e1209ee070df6e0685f54fe54fe61af0580f1e015b5b100d090e044af222a7f1e0600a2e654fe2d1e024e61a1a02e0a9a9a660e11e0664e22e070af1e0703f0a4e270cf02e26606f7f226e2f066022aff0a42e4a33d6e0c42e4a112e43e1a709f20e48e25226eef2444a4a41e01e0a1e03e0a007e2be0702f0a3e2684f4a4a619f1e05e0a00ee01ade2d2e00e633d1e13e0a4e10e44e26fdf226edf24d1a1a4e14e00e41e2d1d11e04a9fea9fe11e00e6a9fea9fed1e03e69e011de0701f40e01e41a4e0683fa9fea9fe618f1e014416f6f226e1f,0x41f0e41e044a4a103ee068ef4a4a622f1e014415e200ce202ee0d5e21e01e418ee068dfdbdb621f1e02e4d5e01e42e08e41a440e03e48e8cd8c8c6e25e400e210e22e8c16ee268cf0e1a0e5583f550ef1e51e22b8f0e2d294e27e8cde401ee1a2e56650df2e4edfe1e40e1a1e200e418e41e1a44d0e490e41e044a4a13e0be2d0e033e05a5a1e09a9a17ee268bf4a4a620f1e014413e2d094e014ee38e45e35e41e16e38e42e1d0e190e110ee38e21a224e113ee21e392e2d6e15e21e01e400de401ee068afdbdb61ff1e05e41e0d0e033e05a2e49a5e470df0e0d0e090e0d88d1e3a4d3ad43a0dee21e85aff8534f2e3a9e2d0e230e200e210e2120e402ee20e45772e54d5d450fee230e2d0e210e200e29a9a1e25a5a6e21a7e2ae93e290e24e91a2e12e1a734f562e1725f669e1708f2e60e1689f1a150cf5666f2f3d0f2b7f04e1d61e1221e1d410e23e1d1d101e1a2e01e6c9a03e6c03372bf4e033d3320e01e6c0e0424e01e1ad2e0707f6c0700f0700f0e0582f00dd05c3fe56f1f3cff2b6f8e6c0e0a72df11e0a724f07e0a007e5c712f000a5c0a0a3e5c1e6c01106fff2e0a6f0f2e0a2b5f0a0e5c2eab9a03ee0ad5c4e0a1e9a16c6c00e0a736f0a1e6c733f731f5e9a001e1000a6c6c43e9a0011005e9a1e1cfe4e9a711f001e43e9a688f6c6c61ef1e9a01106fef6f9f94fe0a8dfe0a6eff6e5f43cef0a0a2b4f,0xe1708f11695f6e2a514f2e144ef3d9f316f2bff1e1be2a40e120e13e1ad2e1d0e1d0e108ee2ad0e2a9a6e2a2e01e2a002e2a00ee02a2a2e0707f003e2a2e01e2a002e2a44df3d8f315f2bef1e01e376df3376af0762f1175cf0ae5c706f5c5c694f33626f0585f11513f044cf3d7f314fe5fe0e5c2eab0e9ad1d13e5cd1d16e2ad12fe12fe0e2a05ee20a5e2693f2e1a5b2f2a2a512f1e12fe1e22bcf2e20e4020e2a0e22e12febe2d0e2d0e21e1a4e4d2e41e1a7e40e2040e2a8e48e1a5a5a2e45e1ad45e1a5b1f2a2a511f2e43d6f3e4d4d0e41e1a5e2a3e01e2001ee20a3e0702f1e2692f2a2a625f1e01e1ffe5e2d00e2a3e0d102e1ffece2d0e0d0e06e1d9e2a202ee14e45e2a5e41e16e2aae41a2e1d2e1d0e1d0e110ee2a3e23e1205ee15e21e2ad2e2d6e15e26e2ad07e42e03e4d00e2a3e0d2e49a3e47e043e0701f42e01a0e0d2e0691f2a2a624f1e07e4d0d4e01a7e10e6690f1a150ffa5fe2bbf1e1a6e10e6747f55604e14410e23e1d1d1441e1221e101e1a2e01e8c4041e0428e0700f0584f00dd0a4fe2baf1e1a4e03343320e01e8c0e0700f746f5592fe5e8c0011007e5c0a0a0e5c1e8c011043d3f0a0a2b9f41e5c5e8c001e12e00e0a745faab7fe4742faa72fe2e7a45e8c1e5cbe8c1e418c8c08c8c8e402e4de9a2e468ff8c8c623f1e4011043d2f1e41e9a750f40e8c8e4000e10e41e9a44744f0e47,0xde1713f005e301e14e0456f3e0f31ef2c8f0e00e5f0002ee301e1003e301ee0712f001e301e14e0455f3dff31df2c7f0e0f6fe3e13e5c9ade1d5e19e35a111e9a06ee301e1008e3d04ee1711f005e301e14e0454f3def31cf2c6f0e00e3f004e30a3312fe3e34e20e3234e2699f3533783f22c5f20e2f320022e31e24e31e2710f221e1ad2d24e35a3342e32332233422004a3e3004ae31a33e1a709f1e1add1a1a533782f3ddf2c4f426fdddcfe1a43fe5e31e03e0a000bee2698f33628f1e01e0a5e2d00e38e05a2e0a9a9ace2d0e090e05e3005e41e03e4d00e38e05a2e49a3e48e07e45e070df2e0697f33627f1e07e4d094e020ee3696f6e3781f6e3453f3dcf31af2c3f3e1a2e30e1a2e33e1a710f2e1a0e0f1e1a2aee3eefe3dbfeafe2c2f3e31abe0111e01e15e32e0553351e012a2a100ee02e7009e93e0d00e38e05a5a1e09a9a1e040e025e03e95e33e0d33d1e012a2a1d02ee01e82e02e3a451f8318f82e00d6f00dd1e01a1a9e05a5a1e09a9a1e040e025e06efe0e02e15e7b003ee21e7b1e05e21e33e02e28e7b1e0ae2d0e0d0e03e7b9a2e0a6e3200ee15e3422402ee100ee307e1d0e1d8e1be34e23e105ee21e3d2e2d2e11e210ee15e1b2e0222e1b3e0101ee01a0e0d2e01e1b1e0422400d0d4e01e31e09e1b9a09a1e03e1b00ee5a1e9a011003ee9a1e5a1e9a011044ff3daf317f2c0f1e9a04ee2a05e,0xbe13eacd1a1e12eac01ee140e1210ee169ef2e1a1e12e53e7f52d0f11d194e15e31e03eac1e01eac5e0de1a1e02e53e6f52cff2e1a2e03eac9a9a1e040e023e0d0e090e05eac14ee13eac1e045bf3e5f322f2cef1e08eac2e100113e09a1e100110e0be1d2a2ad0cee169df2a2a62bf5e145af3e4f321fe6fe3e10e2a3e05a1e10011002e100110e07e15e40dee1d0e135e19e47e169cfdbdb62af1e15e43e1d1902ee130e2d5e1ae0a2e14e20eee169bf4a4a629f5e192e2d6e2be1d88d09ee11e87e1459f8320f83e1d10e1afe02ee140e126e12e0ae1557750dee130e1d02ee120e145e12e92e16e9114e903ee309ee169af6e32e53e3f52cbf1e1be340e123e1d0e190e106ee35a0e39ace301e3006e30fee1a01e34e02e53e2f52caf1e002ee301e1003e301ee0714f001e301e14e0457f3e1f31ff2c9f0e00e6f3e12e9a4e1790f4e19e35a4e15cbe301e1008e378ff]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 := dS 1233 [0x164703bad25147f803bad251408032513bd47f8032513bd4080383d251473c0325147f83c032514080c0d325147f80c0d3251408034921647f80349251720e032514720e03492514080325156e47034925156e408032fb514703492fb5140840d032514740d03492514080325b5147034925b51408e89903251408b89903214799032164799034925140803242d51479903242d51408f8e03251479903add21479903262d14703c5d251473b0325147993b03251408081d32514799081d32514087ab80321477a03216477af8032514087a990351477a990325477a99032514080325167d4717e032514703251e947031925147036ad251479c03251477a9c032514080b2d3251477a0b2d3251408eed03251470325109d47b80321e9470321e96470349251e9408990351e9477a0325e947a9d032514753d032514753d03251e94089b03251479b03251e9408e80319251408b803192147031921647f80319251408031951e947031925e9470319251e940850d032514750d0319251408039d2f251479903251479903192547a7d03192147031925c1477a03251477a0319514702d01925147027951460192795147032795147c90325147c903192514080327c5147031927c51408890325d9178903216479989032514087a89032514088903251e9408890319251408b8a9032147a90321647f8a903251408a90349251408,0x300d25147e80300d25140803210d5147e803210d514080341d25147ea0325147e8ea032514080ab325147e80ab3251408e80325d917032d91ced477bd032514703251f33f470325193d476bd0325147032514bd47032a2146e80321647032d91647da032146f8032]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1991) (nx := stop_x_7) (dH stop_P 1951 4692 [0x8dd7e04d880e0d0e4d1e43e0d00d0e06aaf633f002e47b2f0e0d3362ff1e05e4907b2f3e05772e50d5d409930e9d0e910e900e91e415577404d2e422e9440e72e0776f50757f40d2e90040715f01e9632f2e909e942e9006a8f33d1e01e40e02e45770e0d0e4d0e49efe7b2f447e0d00d0e06a9f631f004e4d09ee01e5a08ee0586f4e0d4e53ecf560fe0d2fe4e00e1a2e004ee1a7eba00e5a6eba0110beba0e33e9a6a5f6eba011045ef3ebf326f2d5f01a4f00eeba1e100eba736f0eba43eba11bf0eba99fe62e03e4a4e06a4f4a1a3f4e01e7b4e4a11af4a179f0e4a0e00e7b0e9a1e21a0e0d0e0d770d51e01a1a1e02e120e14e66a3f367e1dcdc2240e23fe623fe6d331a1a5e31b1b2e1d771d51e11a1a2e11a0e3d9e3000e1228e66a2f3711d60e11a663e1d7e64e4a64a64e020e1b0e00e1b0e9a00e10e1b0e05efcd0e06a1f1b0d701a2f4e00e1bdcdc2240e0d01efc001efc5cfefc98fe5eac02ee01eac1e045df3eaf325f2d4f1e04eac2e10011002e100110005ee11e9a8e17a4f337a1f0cee16a0f3362cf5e145cf3e9f324f2d3f3e10e30e05c4e10011002e100110e0acd32e230e269ff1a22d2f3e1a0eac0e12fe79bf31e233795f55163f1a201100eac4e2d2d2001e2111e2acd2330e201101eac1e1a34e1a3e8fa3fe427fddddfe79ef1a2efe4e1a0eac0e479afdcdc220e4104a014a144033794f55162f,0x7a5f5ddb00d59595630f50e00e40e041e1b2e01e1b7e1f1e43e07e0f007cff0e06b2fdbdb7c2f54e03e42e31e0db6a8fdb62ff7e1b8e43e1b2e03e1b9a3e405ee01a0e0d1e02e51e07e4d094e05e31e03e0a00dee21e7b1e01e0a5e22e7b3e00e7b2e1ffece27efe0e090e006ee407ee06b1f4a4a63af9e400ee21a8e05e1b2e0442e1b1e00e401ee07dff0e07cef2e01e1b1e03e47c1f07b6f4e03e1b5e49a01e1b5e45e2a005e42e03e4d00e2a3e05a1e407ee09a0e07cdf2e06b0f2a2a639f1e07e47c0f07b5f4e002ee320aee15e35e41e16e38e47e17dfe0e198e116ee05e35e4ce11b1b9e11e01e4005e42e03e4d00efc3e0d2e49a5e46affdbdb638f1e07e47bff07b4f06ee070df4e0d18fe18fe0418fe18fed0ddd40d18fe18fe2e0dd0d40d18fe18fe404d2e40470cf06aef18fe18fe637f0587f540f0d44d0dd043edf328f41e01e4ce06e42e03e43e0d00e18fe3e0d2e4d2e41a02e46adfdbdb636f1e01e41e03e47bef07b3f4e04fcfc13e07a5f00efc8e05a5a1e09a9a1e02fcfc40e01e42e120e07a7f0e0d8e0778fd1e0759f41e01e40e070cf0e06acffcfc635f1e01441001a7f090e04224001a8f08efe0e0d8801e3a0d3ad40d88404d2e47a6f882e0777f3a0758f40751f40719f716f06abf0e8634f800853ff02e3a448327f4408b9fe0d83838630f80018153ff0013a1e41844282327f44001a7f,0x12ee119ee3003e140aee15e37fef2e17faf15b4f2e140a0a41e19e33e4a0e30e27b4a4a5e39e4a5227f9f2444a4a417ee104ee2a5e01a102ee05e110ee21e39e0a5e11a100ee4be11e201ee1be26b9f3363ff5e12e21aef3e11e37a8fde1be290e11aaf16e3d1d1553352117e8f1e0a0e72e177af1175ef11e23e716e922e91adf1e9d90e30e9090e10e9110e2a0e9490e20e900e9d3e99e3220e1ae27f0f111e21e39ffe17f0f5e17e26e3d1d10a0a33d2117e7f1e0a7a9f332e1779f1175df12e21e85b3f1e12e3a45ff1e2811acf870fe6ffe1ddd8331a1ad363df805b3f1e108111e2a11445ff1e248111aaf8dd2e19e3220e14e27f0f5e11e2d3d2e391d5e17e20e31e03e30e00e100ee5b7def0e06b7f33007caf50e04e1b2217b02e1d1d15e1b2e00a0a2e1b3e0103ee05c0e07dcf2e01e1b1e040a0a4007c9f07bcf4e01e303e1bd01b2e03e1b5e31b1b6e42e0447e6f00e30e0d40e00e407ee09a0e07daf2e06b6f3363cf1e41e03e47c8f07bbf4e00a42edb334e7a2e0a12fe12fe2e45e27d5f4226b5f1b2447c7f51edb111e0a2e32e2db2db20cee3d114ee0de35e000ee0a7e4d27e47e2ce46b4f3363bf1e29e41e27e34e0a444e32e08e3d102e0a08ee5b7d4f0e0d11d0110422447c6f7b9f01e1b05e1bd3e1b440335e1b2e00e1b75bf47a7a0717f06b3f0e1b0e53302e53eef5401a9f50e04e1b009e1b1e3,0xe1806f8e105ee3406ee19e31e41e100ee30e47e180cf0e1805f0e10e31e20e4226bff320e44e34e2db2db22e34e41e280bf5531bdbdb06ee100ee2a08ee004ee17ebf0111e305ee26bef33644f1e40cee202ee47eaf2441e30e0a446e35e48e011042240e30e00e18e5bd0d07e33e080af1804f17e9f0118ee34422e306e37adf2e37abf2e303e31e2a7a7a171df16bdf2e392e3642f2e32e53eff5411b4f5101ee309ee15e35e41e11e38e47e1dd1e1d91e10eee35e0a3e10fee21e392e19ffe6e15e27e1b5e42e0226e1b3e03e1b9a3e407ee01a0e070df2e01e1b1e07e49efe094e0be123347e17abf10e302ee1000e200ee1761f1e145e16bcf33643f5e14224111b1f194e16e3d1d11d334d112e47acf332e177cf11760f114171cf180e3885b5f1e13a3a0e43a3a44832bf4411b3f8bbfe123f1d81e3642f805b5f1e108111e4114428232bf44111b1f8dd5e140e12e2a1e4115e35e41e14e33e45e1801f0e19801f16e3d1d155334d112e40e72e177bf1175ff114171bf1991e3d0e91e100e99a9a1e95a5a1e920e940e9d0e909932e912e945e94991b2f4e90e140e1ae2a1e11e41e11e31e4114e33e42e17dfe801f1d03ee10dee26bafae35e28e3be2d0e190e113ee30a0a2e302e346e37aaf2e37a8f2e303e31e2a2e21e3640f392e363df2e32e5222d8f11aff51be34e0a3e10a04ee11e37fff2e17fbf2e11e0a,0x81cf4e0a03e0a1e03e0a7ecf0e0a1e3d2e01e0a332e40408ee06c7f3364bf1e1ffe0e0544f0040a0a41e082ef00e30e07edf1ffe2e017e0827f0e081bf0e00a440e7b445e0c112e48e4a444a4a41e4a440e7b1e41e33e4a825f5521e7b05e7bd30e04e7b003e7b0e0a3e7b3303e0a7e7b3e00e7b766f7b7b7aef500d4a3e26c6f0e7b0e53301e595d595648f55222daf01b7f58e03e0a000ee26c5f4a6c2f4a4a647f1e7b2e01e7b82af0a0a335e4a81ff5505e33e00dee21e51e01e55e27b2e03e7b9a9ace2d0e090e05e7b07e0a3e005ee23e7b1e05e0a1e02e7b1e02e21ffe1ffe7e081ef0e0815f0e05e2a1e03e0a00dee26c4f2a2a64af1e01e0a5e2d00e2a3e07b7bae281df0e0814f4e05b4a4a13e09e27aef0e038e05a5a1e09a9a9e27b0f3e003ee26c3f4a4a649f1e015b5b13e21b6f093e071fe00d8801e3a0d0add0a0a88d0812f201e0a7aff882e077ef0a0764fd0752f2271ff221e8008542f02e3a460f1e2808126f0d83838648f800181542f000a0a4843a0a0a4460f1e248001b6f8dd5e025e022d33647f1e01e0a7e2d880e0d0e0ad0a8e2813f0e09813f05772e50d5dd557750811f201e0a0e72e077df50763fd2e29930e9d0e910e900e940e910e91e240e9d0e906e903e928e90e04e26c2f33d1e05e0a3e01e25770e0d0e0ad0a5e27efe813f0d3e06e30a02ee15e340a0a404ee100ee307e180df0,0x924e91bdf4e95d52e24551a1a1e533d5e0a6a6adbdb1e26c9f1e5220e51e20edb2db1e54e26a0e53e22e44e5a441e5a9e45a7e4040e30e44e5ad2e47a1f33ba3e4baba83df0e41e5a1e45b9f3351ff43f2f3e4837f4835f0e4ba1bafbdfeba0a0a05ee401ee255589f551ef3e0a4e4832f445e26e5a7e27e7b1e04e7b4003e401ee01e7b1e01e7b44a4a41e02e7b3e03e7b9a9a04e7b18e0d0e090e00e7b44e4a0e44a4a4e46e4a444a4a40e4a0e50e7b4e40e33e4ad554a16ee302e142e140eee11e392e1d6e144a4a41e1be39e4a00e4a7e49e4a533d4a444a4a48e6cd7e6c061616064e6c3e0c662e400ee1a78cf3e1a769f40e1a1e46e1a5b8f6651df1e6c9dd3fe696dd43f1f222dcf41e1a6c42e4a33dce0c662e45e1a78bf1a7e42e1a54a4ad4a444a4a48e3bd43e0c44a45e3b7a0f4a78af4a0e3b768f42e4a3e3b5b7f58551cf2e3a444a4a4458585e3b051815089e3b254405d3fe8d5080e4544e4a44a2e44e4a1e551bf551e40e544e5334a5e3b1e493e4a448efad6efa0e910e900e99a9a94efa832f0efa0e4a44a2e49299efa79ff7789f70efa767ffafad2e902e4a2efa2e951afae92dbf43e9542e533d1e4fafa3e0c3b53e4d0e4a44a2e43bae4a1e5519f1e51e40e50e43e382ff1e15e06c8f3300e30e00e18e5b829f5505e34222e1d1d11b015e7b00a02ee01e7b1e01e0a1e02e7b1e00e0a7e0828f0e0,0xf02e30e94e3be95e5a01101e5a0e5c0e9ad1d11e5a2e5c790f2e5c737f5c5c4e5a0110464f3f7f34ef2e3f1dd111c0f1e5c07ee382ff08ee16d2fae3525f0463f3f6f34df2e2f1e1be340e1d8e1d0e1d0e1de35a5abe300e30e01e310ee07e32e01e30e0462f3f5f34cf2e1f1e01baba0852fbaba842f01104e9a78ff3e9a6d1fbaba64cf0110461f3f4f349f2e0f6e9a5ace9ade5a443e12fe0a3341e5ad2e12fe7a4f332e4b6d0f2e5a1e12fe5bcf33523f43f3f0a0a2dff4ba1bff12efba0e45e12fe084ff1e300a2eba736f0a84af4bbaba849f847f348f0a846f844f37bf0a7e1b1e03e1b0e0227e1b3e03e1b9a9a001e30e206ee01a0e0d2e01e1b1e00e1b7a7a22db00d094e00e1bd7edb2e0a12fe12fe0e7a7e2ddb226cff1b2dbdbd5dbdb0e2dbdb3e0a2e32e2db2db216ee322e101212ee16cef2e392e1d5e17a7a22db1e1ce3ce26cdf3533d20edb00edb6e0a4e2db2db28e8cd665e29e8c00e210e25e8c6e1a07ee26ccf2e1a5bbf66522f1e8c1e22def0e21bcf294e28e6ad3e6a2db2db5e6a7a3f278ef20e6a76cf6a2e26a6cbf2e6a558582e51e2821bef812cf5258fe6a249f5e6a051815085e6a453e6a221bcf8d52e25d52e26caf1e5220e522a0fe551a1a1e5333e7a4e6a2e21edb2db1e55e20e50e29558e2bd3e2b2db2db5e2b7a2f278df20e2b76bf2b2e24e2b0e910e909de2b41e9d0e9222e2b7e,0x73ef1e411d0e41e1b5bef11528f4e4353f1e4d490e411c6f90fe1de301ee16d9f3352cf0e5d52ebf8e3867f0e12867f2e1865f1860f18e7b855fde7b00e29a0a0abe7b13e0a12ee26d8f2e7b5bdf11527f1e0a92e2d2468f6e201ee2a3e3be16d7f3352bf53fff5d555e34867f1d7e1864f185ffce13eac1e16eac02ee140e120e11ace1775f8e16d6f2e1a5e1467f404f352f2ecf111c3f194e18e8a854f3e8a831f117eff4e8a2e10e8a774f11756f173df18a6d5f2e8a551e12e8a0e5403f8351f5811c5f88ffe51a6fe8a4dbf5e8a05be8a45282548111c3f8d52e134e16d4f551e32e5402f5114d9f553e33e8a3e53fff52ebf1e17e3d1d3e10e50e19558e6b853f3e6b830f117eef4e6b2e10e6b773f11755f173cf1de6b01e99a9a92e6b1e920e940e9d0e9114e6b13e96b6b2e9401f2e91c4f4e934e10556e30e8a51e2a110e5d5d1e16d3f551e32e5400f5117e3d1d2e18a0e53e106ee007ee12e00e34e53fbf5e7fe0e03e1a03ee102ee35a5abe32e01e30eee07e32e01e300553faf52e6f1e016ee36e45e35e401c1f130f007ee31e00e3d0e3d0e391dee30e23e30eee21e392e2d6e35e209ee35a0e39ace301e3007e306ee073af3e1a01e3006e3465f3f9f350f2e5f0e0befe0012ee32e2a754f0739f09e32e5858085007ee340e320e300e3d32e004ee31a08ee322e346e37b1f2e3d2e303e32e2a753f0738,0x7e1b440e1b3e41e1ce1b040e1be40e1b2e11b5e4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 567 = stop_d_8.length := by decide +kernel
def stop_d_9 := dS 255 [0xe803251470325d9147b80321460321646f803251470349251479903251477a032514703251e947031925147890325147a90325147032517847f90321460321814669032514703208514728032514768032514759032514729032514703251b947480325147c80325147380325147032d8514770325147090325147033925147]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 567) (nx := stop_x_8) (dH stop_P 166 2403 [0x75fe14af74fe70fe90f8f490dff9bbdd1e10fed9ddd9ddd91efe49a99a41efe993fe0f8f33febbbb42fe9dd8b913ff70fe9d7c7cd05fe7c7c0a05fed0ad05fe0ad27c7cdd2d2d1e0ad7c7c2d2d2d0a2d05fe2d22d22d7c7cddddd0a05fe05fe0addd6ffe2b2fe8cfe20def4afe2dd1e7cd2ddd2ddd21efe0a9a29a0a1efe2d6ffe28b2affe2d28b2db2fe8cfed28fe28fedbc28fe28fe0abcd0adbc0ad91e28feddd9ddd9dd1efe90dfe0dfed0ebc35fe35fed0a0a28fe28fed2d2d1e0a6ffe8dfe2d28fe28fe2d2d2d0a2dbc2d28b94cfe98b2e2928fe9d9d9d9bc90a70feb3fe9d9d2108f107ffffe96efe92d2ffe2ffed42ffe2ffe63fe4d63fed463fedd2ffe2ffed33fed33fed2e4d2ffe2ffedaddaddad63fedad4dad33fedadd33fed2ffe2ffeddddd63fe4463fe0f8f33feb2fe8cfedddda0dcf34fedadddd2ffe2ffe32fe32fed2ffed33feddd33feddd33fe1efe49a33fe9a41efe33fedd33fedada0c9f33fedd8b33fedddd1a1ad9a1a1a1efe9ad1efed9a1efed1a1addddd1efe9a9a1efed02ee8bd1a1addddddd1efe9a9a1efedddd0e8b41fe0e8bdd1e1adddddddddd1efe1efe1e9a1efe1efedddddddd8b41fe1e8bd1a1ad9a1a1a37fe9ad37fed9a37fed1a1addddd37fe9a9a37fed91e1addd9ddd9dd37fe37fe1e9a37fe37fed9ddd9dd4e8bd9e8b41fe8b8b91a1add9d9dd99a9a37fe9d9d2e8bd1e8b,0xddb6fed1a1a0d9fddd2e1ad1dfe1dfe00cfe1dfe1dfe29fe0d29fed0cfe0d1dfe1dfed0dd029fe0cfe0cfe29fed1dfe1dfe2e0d29fe0d0cfe0d0d091dfe1dfed1c5f1c4f1c3f1a6f95ffe090cfe0cfe29fe914ff910cf90e5ff6fe56fe90dd1e1dfed91baf5ffe035fe35fed29fe0cfe0cfe0dfe0dfed0cfe1efe9dd135f9ddc9fe98b04dfe9d08b91c0f1a6f9d0e3d3e3d1d11d33dd11d136fe36fe1d332e1d11d11d1d1d33ddddd2fe1cffecefe136fe36fe116ef14ef123f10bf10e3f5afe1d31a11a3d1dd2fe11efe19a19a11efe1ddc2fe1ddb5fe18b1b0fe1d18b1dcffecefed91a31a9d2e3d2fe17ff2e39a11efe99a91efe11d1d11d33ddd167f9bffe9ddd11d136fe36fe1d331d18b96afe98b2e1d11d11d1d1933d1a6f9bfe9d9d36fe194f193f192f936fe36fe19c3fe910af90e2f91dd2dfe2dfed000fe2dfe2dfe21fe0d21fed00fe0d2dfe2dfed0dd021fe00fe00fe21fed2dfe2dfe2e0d21fe0d00fe0d0d0d2dfe2dfed5ffe61fecffecefeddd21fe00fe00fe21fe96fe94febafe109f043fe0e0f55fe4bfe0dddd2dfe2dfe32fe32fed2dfed61fedd61fe35fe35fed21fe00fe00fe0dfe0dfed00fe1efe61feddc1fe61feddb4fe61fe8b8bd06dfe61feddd08b61fedddd10fe10fed410fe10fe31fe4d31fed431fed10fe10fe4d4d2e4d10fe10febbdbbdbbd31fe4d4bb4bbd4910fe10fed9d9d94431fe,0xf1e8bd11e1ad00e8b5a5ad19a9a0dfe0dfed15a1d122ef0d1dffe08b254f8bd14dfe0d16dfe0d11e1ad2e38b8b2e39a9a5ad5a10dfed9a9a5a11d1d11d1a1add023af1defe1d0011019a9a1d2e8b254f8b8bdce8bddfe8b8b213f1a1a1fffd0b0fe16afe1d0011019a9a1173f4efebcfeb8fe0e8b69fe8b8b5e5adddd9e8b1e5a1e3f1cbf1abf19af172f155f71fe113f1e8b4e5ad3e5a8b3e5ad5a5ad2e0dfed1e0dfed5a5addddd1e0dfe5e8b5a2e8bdcfe8b8b212f5a5a1fef1e2f1caf1aaf199f1e0dfe171f5dfe126f112f1e8bd1a1ad9a1a1a59fe9ad59fed9a59fe21a1a4d242d2e400ee8b58fe0e8b211f1a1a1fdf1e1f1c9f1a9f198f59fe9a9a59fe4153f22111f41e8bd21e1ad4d2d4d2d45a21e9a5a41e8b58fe8bd242fe4d20c9f4d1a1ad9a1a1a0a9ad0ad9a0ad21e1addd2ddd2dd5a21e9a5a0a0a1a1add2d2dd1e0a7e8bd3e8bd1cfe0e8b58fe8b8bd3e8b210f1a1a1fcf1e0f9cfe1a8f197f0a9a9a0addaffe24cfe2dd97fe152f22110f44fe1e8bdbe5ad5a5ad2e5adddd1e5ad2e5ad1ad1a0e5ad5a5ad1ad1a2e5adbfe5a91c7f9196f1e5a9c4fe910ef90e7f91a5adbfe5addd3fe9dd1dcf95e5addc0fe9ddcbfe91a1a87fe9dd2e1a8e5ad3e5adddd5e5ad1ad1a0e5ad5a5ad1ad1adbfe3e5a1dff1c6f1a7f195f1e5accfe150fbbfe10df1a0e6f68fe1a32fed32fedd1c1fddd7cfed5e5add146fd,0xa0d0ad1ffe0a0a15fe15fed2a1f2a0f29ffe1fe2a2fe01e0a26ff15fe15fe2e0251f0a0247f1ffe023ff22227f22219f15fe15fe204f0d6fe1aff00a1ffe1ffe0a7afe22118f0f8fe8afe0dd1e15fed0e3fea2fe05a5ad0a9a00dfe0dfed0a5a029cfe1fe28b022ef0d08b0dd135f0ddc1fe06e3d1d11d334ddd28ff1a1fe2e426ef332e1250f11246f1141226f1218f339ffe1e6f1119df14414c5fe12cf41f7fe6cfe1d35a15a3d1d28ff15a19a19a15a1da1fe48b123af1d18b1dd167f1ddb5fe1d15a35a1d2e328ff27bf2e39a15a19a15a11d1d10a0a33de1fe27ff2d2d1285f284f283f1e0a26df331d18b1defe18b2e124ff11e0fe12e2217f33202fddc2fe1bffe1dd1e5f1119cf136fe36fe1cdfe22117f10eaf89fe1d19fe19fe0419fe19fe64fe0d64fed40d19fe19fe4a2fe0a1fe4ddd1e4dd1e19fed0dd05a5ad49a00dfe0dfed464fe64fedd426cf19fe19fe2e024ef64fe0a0fe4023ef40225f224f0dffe08bd8b0ddd08b0216f19fe19fe201f0d5fe1aef064fe4464fe4159fbdfe4c9fe0ddddb4fe000e9f88fe01e5ad5e5ad3e5adddd1e5a7e1a255f9e8b7efe2e5a1e4fd4fe1adf19bf1e5a79fe158f12af116f8b0e8f6e1a25ff0e1a266f1a4e5a0e1a231f0e1a7ffe3e1a87fe0e1a0d9f1a11a1a09a1a1a11d1d11d1a1ad011019a9a14e8b254fae8b214f1a1a200f011019a9a178fe157f129f115,0x2e5a2d3f5e5a2cbf3e5a2b2f11289f4e5a2e10e5a24cf5a5a243f1235f121cf2e5a1ebf1d4f111a4f1a3f1e5a9afec8fe13cf11ff10f2ff4fe15a2d3f9e5adde2fe1dd29df11a1a25ff1d11a1addd3fe1dd1c1f12d3f4e5ad8e5a2caf5e5a0dfed5e5a03302acf0d3d3280f01e5a271f1e5a2e0266f01a1ad01a1a0e5a24bf5a5a242f1a234f1a1e5a01d3f331a2f01dcf0d3d37cfe01e5a17bf76fe92fe11ef1a0f1ff3fe1a5e5a2b1f2a4f293f288f1e5a26bf5c25bf5c241f5c233f5c1e5a1eaf1d2f1b7f1a1f99fe15ff72fe8efe5c0f0f0c5f5c1e5a0dfe6e5ad3e5a1e0dfed5a5ad0e5a2c8f5a5a2bef1e0dfe2b0f2a3f292f287f270f5a5a9ad2e0dfe26af9a25af9a240f9a232f9a21bf5a5a7dfe1e0dfe1e9f1d1f1b6f1a0f179f15ef91feb9fe9af9fef2fe9a8e5ad4e5ae5fe5a22a2f2286f5e5a269f1a259f1a0e5a249f5a2e221af2e5a1e8f1d0f1b5f19ff1e5a98fec7fe2211bf11af1a0eef8bfe1a5ae5fe5adde2fe2dd2acf25e5a2e1a231f2d21a1addc0fe2dd146f28e5ad5a5ae5fe3e5a2aff4291f42e5ad5add29df4dd280f4ce5a268f1a258f1a0e5a248f5a5a41a228f1a7ffe41a1add1a1a1e5a1e7f9dfe1b4f19ef1e5a415cfc6fe12df5cfe4cbfe4ddddb6fe41a0edfaefe1ad15fe15fe01ffe15fe15fe]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 29 = stop_d_9.length := by decide +kernel
def stop_d_10 := dS 7 [0x325146]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 29) (nx := stop_x_9) (dH stop_P 166 62 [0xd32fe32fed1e5a0dfed35fed0dfe35fed32fe32feddddd35fe0dfe0dfe35fed32fe32fe8bd8bd8bd35fe8bd0dfe8bd8bd8bd32fe32feddddd35fe0dfe0dfe35fedddd8bdd8b]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 6799872702292820514
def wit : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [13, 3]⟩, ⟨.or, [14, 1]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 4]⟩, ⟨.and, [17, 12]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 3) (p2 := 19) (p3 := 23) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127551__k13

theorem PEqualNP.Outside.V_meta_127551__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6799872702292820514 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6799872702292820514 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127551__k13.upper, PEqualNP.Outside.V_meta_127551__k13.lower⟩
