import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_130696__k13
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
def WT : Nat := 0xffffffffcf00cf00fffff0f0fffff0f0ffffcfcc0f000f00ffffcece0a0a0a0affffccccffffffccffffc0c0c0c0c0c0ffffaa00ffffa000ffffaa00f0f0a000ffffaa000f0f0a00ffffa0f0ffffa0f0ffffa000a000a000ffff5500ffff5500ffff3030f0f0f0f0ffff220022002200ffff2020ffff2020ffff0c0c0c0c0c0cffff0a000a000a00ffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0a0a0ffa0a0a0ffa00000ffa00000ff88ff88ff88ff88ff55ff00ff55ff00ff0aff0aff0aff0aff0aff0a0a0a0a0aff00ff22ff00ff22ff00ff0030003000ff00ee00aa00aa00ff00dd00ff00dd00ff00aa00ff00aa00ff00a0a0ff00a0a0fdffccccfdffccccfcf0fcf0fcf0fcf0fcccfccc00000000f8f0f8f0faf0faf0f5ffa000f0f0f0f0f5ff0000f5ff0000f555f55500000000f533f53300000000f500f50055005500f4f4f4f4f4f4f4f4f3f3f3f300000000f300f300f300f300f300f300f000f000f1f3f1f3f0f0f0f0f0f0f0f030303030f0f0a0a0f0f0a0a0f0a0f0a0f0a0f0a0f050f05050505050f000f000faaafaaaf000f000c000c000f000f00050005000eeeeeeeeaaaaaaaaeeccffffccccccccee00ff33ff00ff00ee00ee0000000000ececececececececec00ec00fcf0fcf0ec00ec00fc00fc00eaeaeaeaeaeaeaeae0e0e0e0e0e0e0e0e0c0e0c0e0c0e0c0e000e000a000a000dfffccccdfffccccdfffcccc00000000dfdfdfdf00000000ddffddffccccccccddffccccffffccccddff0000ffff0000ddddccccddddccccdd33cc00dd33cc00dcfcdcfcdcfcdcfcdcdcdcdcdcdcdcdcd0f0d0f0d0f0d0f0d0d0f0f0d0d0f0f0d0d0d0d0d0d0d0d0cfffcfff00000000cfcccfcc00000000cf0fcf0fcc00cc00cf0fcf0f00000000cecccecc0a000a00cecccecc00000000ccccffccffccffcccccceecceecceeccccccccccfcccfcccccccccccc0c0c0c0cccccccc44444444cccccccc00cc00cccc00cc00dd00dd00c8c8c8c8c8c8c8c8c4c4c4c4c4c4c4c4c0c0c0c000000000c000c000f0f0f0f0bbffaa00aa00aa00bb33aa00bb33aa00b0b0b0b0b0b0b0b0af00af000f000f00aaaaaaaaa000a000aaaaaaaa88888888aaaaaa00aaaaaa00aaaaa888a000a000aaaa8a8a0a0a0a0aaaa0aaa0a0a0a0a0aa22aa22aa20aa20aa22aa22aa02aa02aa22aa22a222a222aa0aaa0aaa0aaa0aaa00ffffa000f0f0aa00ffff8800ccccaa00aaaaaa00aaaaa8a8a8a8a8a8a8a8a2a2a2a2a0a0a0a0a222a222a000a000a200a200a000a000a0ffa0a0a0ffa0a0a0f0a0f0a0f0a0f0a0a0f0f0a0a0f0f0a000ffffa000a000a000f5fff0f0f0f08f8f8f8f0000000088aa88aa88aa88aa80808080f0f0f0f080808080a0a0a0a0777777770000000077007722770077225fff00005fff00005f5f00005f5f00005f335f330000000055ff550055ff550055ff0000ffff000055ff0000f5fff0f055ff00005fff000055ff000055ff50f055ff000050f0000055f055f050f050f05500ff005500ff0051f351f350f050f04c4c4c4c4c4c4c4c44cc55ff40c050f044cc44cc44cc44cc3f3f3f3f000000003b333b330a000a0033ff22cc33ff22cc33ff22cc230f220c33ff22cc22cc22cc33ff20cc2000200033333333f0f0f0f0333333333000300033333030333330303333203033332030333320003333303033330000ffff00003333000022000000333300001133000033330000003300003320332033203320332020203320202032303230323032303133313300000000313300003133000030303030ff30ff3030303030babababa30003000ff00ff002a2a2a2aaaaaaaaa22cc22cc0000000022aa22aa22aa22aa22aa22aa00aa00aa2222020222220202220033ff0000000022002222220022221fff00000000000011ff00cc0000000011ff00000000000010f010f050f050f010301030103010300fff0ffff000f0000fff0fff0ccc0ccc0ff00ff0f0f0f0f00f0f3f3ff0f0f0f00f0f0c0c000000000a00ffff0a000a0000f0a0f000f0a0f000f000f0a0f0a0f000f000f030f030f000cc00cceecceecc00aaaaaa00aaaaaa00220022002200220000ffa00000ffa00000f0a00000f0a00000aa000000aa00000055ff000050f00000333300002200000030f030f030f000003030fcfcfcfc00003030f000f030000022220000222200002020a0a0a0a0000020200000202000001fff0000000000000000ccccccccfffffcccf000f000ffffeeccffffeeccffffcecc0a000a00ffffccccffffeeccffffccccccffccccffffcccc55ff44ccffffcccc00ff00ccffffcc00ffffff00ffffa000fffff0f0ffff00aaffff00aaff33ff33ff30ff30ff33ff33ff00ff00ff33ff33cc00cc00ff33cc00cc00cc00ff00cc00cc00cc00fdffeccca000a000fcfcfcfcccccccccfc00fc00ff00ff00fc00fc00cc00cc00fc00fc0000000000f5ffe4cca000a000f500f50000000000f2f2f2f2f2f2f2f2f0fff0ff00000000f0f0f0f0c0c0c0c0f0f0f0f000f000f0f030f030f030f030f000f0f0f000f0f0eeeeeeeeccccccccee00ee00ee00ee00ee00ee00cc00cc00e0c0e0c0f0f0f0f0dfffcccccfcfccccdf00df00df00df00ddccddccddccddcccf00cf00cc00cc00cececece00000000ce00ce000f000f00ccccffffccccccccccccddffcccccccccc00ff33ff00ff00cc00fc30fcf0fcf0cc00cf00cf00cf00c000c000f000f000ba30ba30ba30ba30aaaaaaaa0a0a0a0aaaaaaaaa00aa00aaaa22aa22aa22aa22aa00ff00aa00ff00a0aaa0aaa0aaa0aaa0a0a0a0000000008a8a8a8a8a8a8a8a88008800aa00aa0070f070f050f050f05f005f005f005f0055ff55ff44cc44cc55ff44cc50f040c0555500005555000054fc54fc54fc54fc545454545454545450507070f0f0f0f044444444444444443f003f003f003f0033ff30fc30f030f033ff00cc00ff00cc33333030303030303333222233332222333322000000000033330000303000003333000003030000332233223322332232323232323232322a2a2a2a2a2a2a2a222200002222000020002000f0f0f0f01133113350f050f00f000f00ff00ff000aff0aff000000000a0a0a0aaaaaaaaa03ff03ff00000000030303030000000000fc00fcfcfcfcfc00f0f0f000f0f0f000cc00cc0ccc0ccc00cc00cc00fc00fc00cc00cc00ee00ee00aaffaa00aaffaa00003000f000f00000000000f000f000fffffffff000f000ffffffff30303030ffffeeccaf0fae0cffffeccca000a000ffffcecc00000000ffffccccffff0000ffffccccaa008800ffffcccc55554444ffffaaaaffffaaaaffccffccccccccccff30ff3030303030fafafafafafafafaf8f8f8f8f8f8f8f8f5ffc4ccf5ffc4ccf3f3f3f3f0f0f0f0f333f333f000f000f1fff1fff0f0f0f0f0f0c0c000000000eecceeccccccccccee00ee00ff00ff00ecccecccfcfcfcfcdd33dd3300000000dd00dd00ff00ff00cfcccfcccfcccfcccccccccc0c0c0c0caaaaa8a8a0a0a0a0aaaa0a0aaaaa0a0aaaaa00aaaaaa00aa70707070707070705fff4ccc0f0f0c0c5f005f000f000f0055ff54fc50f050f05050f0f05050f0f033ff22cc22002200333320203333202031333133f0f0f0f0300030003000300022cc22cc22cc22cc0f0f00000f0f00000f00ff000f00ff000f000f00000000000a0a2a2aaaaaaaaa00f030f0f0f0f0f0ffffeecceecceeccffffccccfffffcfcffffccccffffeeeeffffccccf0f0c0c0ffffcc00cc00cc00fff0fff0f0f0f0f0ffccffccffccffccff00cf000f000f00fcccfcccfcccfcccf5f5f5f500000000f0f00000f0f00000ddffddff00000000cfcfcfcfccccccccccffccccccffccccaaaa88880000000088888888aaaaaaaa5fff4ccc5fff4ccc5fff00000f0f000055005500ff00ff0033ff000000ff0000222222220000000000f000f000f000f00000333300003030ffffceccffffceccff00ff00cc00cc00ff00ff00aa00aa00fcfcfcfc00000000eeeeeeeeeeeeeeeeecccecccecccecccccccffff00000000bb33aa00aa00aa00aa00a800a000a000a2a2a2a2a2a2a2a250505050505050503333220033332200220022000000000020202020202020201fff1fff0000000000ff00ff0000000000ff000000ff00000000ffaa0000ffaa00002200aa00aa0000000000ff00ff00ffffff00ffffff00ffaaffaaffaaffaafaf0faf000000000f0f0f0f0faf0faf0eeccffff00000000e000e000f0f0f0f0ddffcccccccccccccf00cf00ff00ff00ccccccccffccffcccc00cc00c000c000bb33bb33aa00aa00aaaaaaaaa0a0a0a0aaaa0000aaaa0000770077007700770055ff44ccffffcccc55ff44cc44cc44cc33ff33ff22002200333322002200220030f030f030f030f011ff11ff0000000011330000113300000a000a00faf0faf0030f030f0000000000000000aa00aa00fffffcfcf0f0f0f0ff00fc00f000f000fcfcfcfcf0f0f0f0f5fff5ff00000000f0f0f0f0a000a000cf00cf0000000000aa00bb330000000033ff33ff30f030f031ff31ff0000000000aa00aaaaaaaaaa0000a0a00000a0a0ffffaa0000000000ff00ff0055005500cc00cc00fcf0fcf0cc00cc00fc00fc00cc00cc00cf00cf0033ff00000000000030ff30ff0000000000aa00aa00aa00aa00003300ff00ff0000002222aaaaaaaaffffffffccccccccff00ffaaff00ffaaf0f0f0f050505050f000f000ff00ff00cccccccceecceeccaf0faf0faa00aa00aa00aa00faf0faf055ff00000000000050505050f0f0f0f033003300000000002200333300000000ffffcccc0f0f0c0cffffa0a0ffffa0a0cc00cc00ee00ee0050f050f0f0f0f0f050f050f00000000030f030f00000000030303030000000000c0c0c0c0c0c0c0c0000aaaa0000aaaa00000000aaaaaaaaff00ff000f000f00ff005500ff005500aa00ffffaa00aa005fff5fff50f050f022222222aaaaaaaa2200220022002200ff000000ff000000fc00fc00fc00fc00ee00ee00aa00aa0033ff00cc000000000aaa0aaa0aaa0aaa000055ff00000000f0f0f0f050f050f0eecceecc00000000c0c0c0c0f0f0f0f0c0c0c0c0c0c0c0c03333333322002200cececececececececccccccceeeeeeeeaf0faf0f00000000aa00bb33aa00aa0030f030f000f000f01133113300000000aa00aa00a000a0000000ff000000ff00ddffcccc00000000ce00ce00ce00ce00aa00ffff00000000ff00cc0000000000faf0faf0aa00aa005fff5fff0000000000f000f0f0f0f0f00f000f000f000f008888888888888888ff33ff33000000003333000000000000ffffaa00aa00aa00f500f500f500f5000a000a000a000a00ff00ff00f000f000f000f00000000000fcfcfcfcfcfcfcfc0fff0fff0000000055ff44cc0000000030303030f0f0f0f00000f0f00000f0f0cf00cf00cf00cf00cecccecccecccecc3333333330303030faf0faf0faf0faf0ccccccccfcfcfcfcaaaaaaaa00000000330033003300330055ff55ff50f050f00a0a0a0a0a0a0a0aaa00aa00000000005500550055005500ddffccccddffcccccfcfcfcf00000000ffffccccccccccccffffffffaa00aa0000003030f0f0f0f0ffffeeccaa00aa00ffffaa00ffffaa00f5fff5fff0f0f0f0fffffffff0f0f0f0000033330000000000cc00cc00cc00cc22222222222222220000ffff00000000303030303030303055ff44cc55ff44cca0a0a0a0a0a0a0a0eecceecceecceecc55ff000055ff00000f0f0f0f00000000a000a000a000a000f000f000f000f000ffff000000000000cc00cc00ff00ff003333000033330000cccccccc0000000000000000f0f0f0f0f0f0f0f00000000033ff33ff0000000050f050f050f050f055ff55ff00000000a000a000f0f0f0f0ff00ff0000000000cc00cc00cc00cc00ffffcccc00000000ffffccccffffcccc3333333300000000ffff0000ffff0000aa00aa00aa00aa00aaaaaaaaaaaaaaaaccccccccccccccccff00ff00ff00ff00ffffffff00000000f0f0f0f0f0f0f0f0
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
def s0_d_2 := dS 93 [0xe0d59431cd30365e3034bd303398e035a75d335bd4034b6e03b3e4034c8e03456e3343c9e34397e3436ed3abd5d03]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s0_P 0 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 15 = s0_d_2.length := by decide +kernel
def s0_d_3 := dS 77 [0x594304e0d43044302b44cc30475d43045a430443089d4394304fbd430479430443d5d04ab4304]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 15) (nx := s0_x_2) (dH s0_P 0 18 [0x2ddddd1ddddddddd0d]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 12 = s0_d_3.length := by decide +kernel
def s0_d_4 := dS 4 [0x4303]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 12) (nx := s0_x_3) (dH s0_P 0 12 [0xdddddddddddd]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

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
def s1_d_1 := dS 10 [0xc7e02388e2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s1_P 0 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := by decide +kernel
def s1_d_2 := dS 22 [0x75d30339303793033d5d03]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (dH s1_P 0 2 [0xdd]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := by decide +kernel
def s1_d_3 := dS 4 [0x4303]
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
def s2_d_2 := dS 4 [0x4303]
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
def s3_d_1 := dS 9 [0xac0236ed2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s3_P 0 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := by decide +kernel
def s3_d_2 := dS 22 [0x5a3033089d3793033d5d03]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (dH s3_P 0 2 [0xdd]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := by decide +kernel
def s3_d_3 := dS 4 [0x4303]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (dH s3_P 0 4 [0xdddd]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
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
def s4_P : List (List Nat) := [[0]]
def s4_d_1 := dS 4 [0x4cc2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s4_P 0 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := by decide +kernel
def s4_d_2 := dS 25 [0x59403e0d4334cc24cc034cc33]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (dH s4_P 0 2 [0xd]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 5 = s4_d_2.length := by decide +kernel
def s4_d_3 := dS 4 [0x4303]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 5) (nx := s4_x_2) (dH s4_P 0 5 [0xddddd]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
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
def s5_P : List (List Nat) := []
def s5_d_1 := dS 10 [0x85d324a6e2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s5_P 0 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := by decide +kernel
def s5_d_2 := dS 21 [0xe0d4334cc335a43339433]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (dH s5_P 0 2 [0xdd]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := by decide +kernel
def s5_d_3 := dS 4 [0x4303]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (dH s5_P 0 4 [0xdddd]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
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
def s6_P : List (List Nat) := []
def s6_d_1 := dS 10 [0x1cd325bd42]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s6_P 0 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := by decide +kernel
def s6_d_2 := dS 22 [0x59433432b375d4334389d3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (dH s6_P 0 2 [0xdd]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := by decide +kernel
def s6_d_3 := dS 4 [0x4303]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (dH s6_P 0 4 [0xdddd]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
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
def s7_d_2 := dS 4 [0x4303]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s7_P 0 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 264027556895392682
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List SliceD := [(1085102592571150095,3,[0,3,1],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,32,128,256,512]
def s8_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3 := dS 5 [0x43024]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s8_P 1 1 [0x0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 540440201747498880
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[7,8,9,10],[0,1,2,3,4,5,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [128,256,512,1024]
def s9_QM : List Nat := [1,2,4,8,16,32,64,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 4095 4 12 4096 68736258049 281474976710655 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_5 := dS 5 [0x43024]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s9_P 1 1 [0xdee]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 550010496986777506
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(14757395258967641292,5,[0,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,5,7,8,9,10],[0,2,3,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,32,128,256,512,1024]
def s10_QM : List Nat := [1,4,8,16,64,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_5 := dS 5 [0x43024]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s10_P 1 1 [0xcee]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 786453085251308266
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,32,64,128,512,2048]
def s11_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 := dS 5 [0x43024]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s11_P 0 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 3237011625050123500
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s12_B s5_B s5_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,32,64,128,1024,2048,8192]
def s12_QM : List Nat := [1,2,16,256,512,4096,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 := dS 5 [0x43024]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s12_P 1 1 [0x6e]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 3381691970726276846
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s13_QM : List Nat := [1,16,256,4096,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 := dS 5 [0x43024]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s13_P 1 1 [0x0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 4389950722111454444
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s14_B s3_B s3_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(17361641481138401520,4,[0,1,3],false)]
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
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(0,0,2)]),(1,[(2,0,2)]),(0,[(0,1,2)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,32,64,128,1024,2048,4096,8192]
def s14_QM : List Nat := [1,2,16,256,512,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 6 6 127 9 7 128 72624976668147841 9223372036854775807 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3,4,5]]
def s14_d_2 := dS 8 [0x32edc4d3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s14_P 6 1 [0x5]) s14_cfg (LevelN_nil true s14_T 1) rfl rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 1 = s14_d_2.length := by decide +kernel
def s14_d_3 := dS 7 [0x432ed24]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 1) (nx := s14_x_2) (dH s14_P 6 1 [0xd]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 1 = s14_d_3.length := by decide +kernel
def s14_d_4 := dS 29 [0x7a430258943025430227d54283025]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 1) (nx := s14_x_3) (dH s14_P 6 12 [0x14d20101301]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 4 = s14_d_4.length := by decide +kernel
def s14_d_5 := dS 5 [0x43024]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 4) (nx := s14_x_4) (dH s14_P 6 16 [0x3e2dddd1e2002e14e01e1]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 9493732877364396992
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,14,15),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[6,7,8,9,15],[0,1,2,3,4,5,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [64,128,256,512,32768]
def s15_QM : List Nat := [1,2,4,8,16,32,1024,2048,4096,8192,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_5 := dS 5 [0x43024]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s15_P 1 1 [0xeee]) s15_cfg (LevelN_nil true s15_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 9773523273477425058
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (12297829382473034410,4,[3,1,2],true) := mkSlice (w := 1) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (18374966859414961920,4,[2,0,1],true) := mkSlice (w := 8) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
def s16_Z : List SliceD := [(12297829382473034410,4,[3,1,2],true),(14757395258967641292,4,[0,2,3],false),(18374966859414961920,4,[2,0,1],true),(1085102592571150095,3,[3,0,1],false),(3689348814741910323,3,[0,3,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_4
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(2,[(0,1,2)]),(2,[(2,1,2)]),(0,[(0,0,2)]),(1,[(3,1,2)]),(1,[(3,0,2)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,5,7,8,9,10,15],[0,2,3,4,6,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,32,128,256,512,1024,32768]
def s16_QM : List Nat := [1,4,8,16,64,2048,4096,8192,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 10 10 511 7 9 512 18049651735527937 9223372036854775807 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[4,0,1,2,3,5,7,9,8,6,24,10,12,13,18,19],[20,21,23,29,30,32,36,39,40]]
def s16_d_3 := dS 35 [0xabbcd02410dab02404dabc4e0404d4079d4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s16_P 10 1 [0x5]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 4 = s16_d_3.length := by decide +kernel
def s16_d_4 := dS 278 [0xbcd4302510d430254304ae25f1e43025e0dbb4325e0d43e825430a9e2585d43025bb4cc325ebd4304ebd430254bd43025bb54305430aa255abb43255a43e8254306b44306b255a4306b55a430dae55b43025bb3943256cd43025bb794025794e8025bbab4025ab4e802504dab40404dab4025ab40fae478dab4025ab4079d2504d430404d4302543079d25]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 4) (nx := s16_x_3) (dH s16_P 10 51 [0x3a2a60188013088000e13663665d15d101a77dae50900d07700772e50]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 35 = s16_d_4.length := by decide +kernel
def s16_d_5 := dS 75 [0xbb4302543e80254283025e0d430254cc30255430255a430253943025794024ab4024ab43025]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 35) (nx := s16_x_4) (dH s16_P 10 215 [0xe3483eaca3baaa8a7a5a44330220d110a41e30e4da44020639a44d146a4a033000e240d0e0200d10dd2020e020d33020e0d110d0e422dd00e30e40e0200d10d3133e140ad4022033dd0e1411ddd0e3dd11022044d0e41e1d330e4022014d99d5e15e2122d55d155e1dd0d50d0d01e255020205112e2dd00e30040d0e022]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 11 = s16_d_5.length := by decide +kernel
def s16_d_6 := dS 5 [0x43024]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 11) (nx := s16_x_5) (dH s16_P 10 26 [0xd33d233d2d2d133d1d1d1d22dd]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)

def s17_T : Nat := 9867537350239750384
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s17_B s7_B s7_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [16,32,64,128,2048,32768]
def s17_QM : List Nat := [1,2,4,8,256,512,1024,4096,8192,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_3 := dS 5 [0x43024]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s17_P 1 1 [0x0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 10004899234850573016
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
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
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,4,6,7,9,11,15],[0,1,2,5,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,16,64,128,512,2048,32768]
def s18_QM : List Nat := [1,2,4,32,256,1024,4096,8192,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_5 := dS 5 [0x43024]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s18_P 1 1 [0xaee]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 10014469530089851642
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,16,32,64,128,512,2048,32768]
def s19_QM : List Nat := [1,4,256,1024,4096,8192,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 := dS 5 [0x43024]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s19_P 0 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 11004713608083445944
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (17361641481138401520,4,[3,1,0],true) := mkSlice (w := 4) s20_B s1_B s1_L (by decide +kernel)
def s20_Z : List SliceD := [(17361641481138401520,4,[3,1,0],true)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,4,5,7,11,12,15],[0,1,2,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,16,32,128,2048,4096,32768]
def s20_QM : List Nat := [1,2,4,64,256,512,1024,8192,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 := dS 5 [0x43024]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s20_P 1 1 [0x6e]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 12465028069888666876
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s21_B s2_B s2_L (by decide +kernel)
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
def s21_d_3 := dS 5 [0x43024]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s21_P 1 1 [0x0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 48694947643981772
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,20,21),(1,0,2),(2,17,21),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (67555025218437360,3,[0,1,4],false) := mkSlice (w := 4) s22_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (71776119077928960,3,[0,1,2],false) := mkSlice (w := 16) s22_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (723401728380766730,3,[1,3,4],false) := mkSlice (w := 1) s22_B s2_B s2_L (by decide +kernel)
def s22_Z : List SliceD := [(2459565876494606882,4,[2,3,4],false),(3472328296227680304,4,[0,3,4],false),(11574427654092267680,4,[1,3,4],false),(67555025218437360,3,[0,1,4],false),(71776119077928960,3,[0,1,2],false),(723401728380766730,3,[1,3,4],false)]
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
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,6,7,8,9,10,11,12,13,14,15,18,19,21,23],[0,1,4,5,16,17,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,64,128,256,512,1024,2048,4096,8192,16384,32768,262144,524288,2097152,8388608]
def s22_QM : List Nat := [1,2,16,32,65536,131072,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 6 6 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[4,2,1,3,0,5]]
def s22_d_5 := dS 40 [0x43e6d26536d4326540227d6514d3026532d30265]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s22_P 6 33 [0x1e31e0550e00e55e01e30024e01e33e01100115e01e1]) s22_cfg (LevelN_nil true s22_T 4) rfl rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 5 = s22_d_5.length := by decide +kernel
def s22_d_6 := dS 6 [0x430265]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 5) (nx := s22_x_5) (dH s22_P 6 19 [0x1e01e1d11d8e2d7e4d11dbe1]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_l_6 (by decide +kernel)

def s23_T : Nat := 9477755891077333188
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (71777214294589695,7,[1,0,2,4],false) := mkSlice (w := 0) s23_B s16_B s16_L (by decide +kernel)
def s23_Z : List SliceD := [(71777214294589695,7,[1,0,2,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,6,7,14,15,16,17,18,23,24,25,31],[0,1,3,4,5,8,9,10,11,12,13,19,20,21,22,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,64,128,16384,32768,65536,131072,262144,8388608,16777216,33554432,2147483648]
def s23_QM : List Nat := [1,2,8,16,32,256,512,1024,2048,4096,8192,524288,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_7 := dS 6 [0x430265]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 0) (nx := []) (dH s23_P 1 1 [0x20ee]) s23_cfg (LevelN_nil true s23_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 9480007398833766528
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s24_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (12297829382473034410,5,[1,2,4,3],false) := mkSlice (w := 1) s24_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (18446462603027742720,5,[3,2,1,0],true) := mkSlice (w := 16) s24_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (4919131752989213764,5,[2,3,4],false) := mkSlice (w := 2) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (6124988953138320640,5,[1,2,4],false) := mkSlice (w := 8) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (12297641735351828480,4,[3,2,1],true) := mkSlice (w := 17) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6 : SliceProp true s24_R s24_T (18374686483949813760,4,[1,2,0],true) := mkSlice (w := 24) s24_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_7 : SliceProp true s24_R s24_T (47851476196393130,3,[1,4,2],false) := mkSlice (w := 1) s24_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_8 : SliceProp true s24_R s24_T (57421771435671756,3,[0,4,2],false) := mkSlice (w := 2) s24_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_9 : SliceProp true s24_R s24_T (6148914691236517205,6,[3,1,2,4],false) := mkSlice (w := 0) s24_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_10 : SliceProp true s24_R s24_T (14757395258967641292,6,[2,0,4,3],false) := mkSlice (w := 2) s24_B s18_B s18_L (by decide +kernel)
def s24_Z : List SliceD := [(18374966859414961920,6,[0,1,2,4],false),(12297829382473034410,5,[1,2,4,3],false),(18446462603027742720,5,[3,2,1,0],true),(4919131752989213764,5,[2,3,4],false),(6124988953138320640,5,[1,2,4],false),(12297641735351828480,4,[3,2,1],true),(18374686483949813760,4,[1,2,0],true),(47851476196393130,3,[1,4,2],false),(57421771435671756,3,[0,4,2],false),(6148914691236517205,6,[3,1,2,4],false),(14757395258967641292,6,[2,0,4,3],false)]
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
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[(0,2,3)]),(10,[(0,0,2)]),(9,[(3,2,3)]),(10,[(3,0,2)]),(4,[(0,1,2)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[7,14,15,16,17,18,19,23,24,25,31],[0,1,2,3,4,5,6,8,9,10,11,12,13,20,21,22,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [128,16384,32768,65536,131072,262144,524288,8388608,16777216,33554432,2147483648]
def s24_QM : List Nat := [1,2,4,8,16,32,64,256,512,1024,2048,4096,8192,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 14 14 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[3,5,6,12,0,1,10,8,4,11,16,2,9,14,7,13]]
def s24_d_4 := dS 10 [0xc7dd7d4305]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s24_P 14 0 []) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 1 = s24_d_4.length := by decide +kernel
def s24_d_5 := dS 30 [0xd7d43e6d026c7d43065c7d43e6d066]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 1) (nx := s24_x_4) (dH s24_P 14 10 [0x3a03a24a5a3e7d2]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 3 = s24_d_5.length := by decide +kernel
def s24_d_6 := dS 26 [0xd7d43026643e6d026675d30265]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 3) (nx := s24_x_5) (dH s24_P 14 46 [0x2e20a3e30e193310a3e21e30e92e10a1e1dd2d4e25e612a2e12a5e11e8be05e56e0]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_x_6 := toC16 s24_d_6
theorem s24_n_6 : 3 = s24_d_6.length := by decide +kernel
def s24_d_7 := dS 6 [0x430265]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 3) (nx := s24_x_6) (dH s24_P 14 13 [0x1e4d1a1ad1e405ee0d8e0]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 8 := lowSearch s24_B s24_l_7 (by decide +kernel)

def s25_T : Nat := 9773646418779764642
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (18446462603027742720,7,[0,1,2,3],false) := mkSlice (w := 16) s25_B s16_B s16_L (by decide +kernel)
def s25_Z : List SliceD := [(18446462603027742720,7,[0,1,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,5,7,8,9,10,12,13,14,15,17,21,23,24,25,26,31],[0,2,3,4,6,11,16,18,19,20,22,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,32,128,256,512,1024,4096,8192,16384,32768,131072,2097152,8388608,16777216,33554432,67108864,2147483648]
def s25_QM : List Nat := [1,4,8,16,64,2048,65536,262144,524288,1048576,4194304,134217728,268435456,536870912,1073741824]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_7 := dS 6 [0x430265]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 0) (nx := []) (dH s25_P 1 1 [0x1eee]) s25_cfg (LevelN_nil true s25_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 9847929321290391434
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (3689348814741910323,6,[0,2,4,3],false) := mkSlice (w := 0) s26_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (3472328296227680304,5,[4,0,3],false) := mkSlice (w := 4) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (281470681808895,4,[1,3,0,2],false) := mkSlice (w := 0) s26_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s26_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (18374966859414961920,4,[4,2,0,1],true) := mkSlice (w := 8) s26_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (56294136361779,3,[3,0,2],false) := mkSlice (w := 0) s26_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (264913582878960,3,[1,3,0],false) := mkSlice (w := 4) s26_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s26_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_8 : SliceProp true s26_R s26_T (2459565876494606882,3,[3,2,4],true) := mkSlice (w := 1) s26_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_9 : SliceProp true s26_R s26_T (17294086455919964160,3,[4,0,1],true) := mkSlice (w := 12) s26_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_10 : SliceProp true s26_R s26_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s26_B s18_B s18_L (by decide +kernel)
def s26_Z : List SliceD := [(3689348814741910323,6,[0,2,4,3],false),(3472328296227680304,5,[4,0,3],false),(281470681808895,4,[1,3,0,2],false),(1085102592571150095,4,[0,1,3,4],false),(18374966859414961920,4,[4,2,0,1],true),(56294136361779,3,[3,0,2],false),(264913582878960,3,[1,3,0],false),(217020518514230019,3,[0,3,4],false),(2459565876494606882,3,[3,2,4],true),(17294086455919964160,3,[4,0,1],true),(17361641481138401520,6,[0,1,3,4],false)]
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
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(0,[(0,0,3)]),(10,[(0,0,2)]),(0,[(2,0,3)]),(10,[(3,0,2)]),(0,[(2,0,2)]),(10,[(1,0,3)]),(10,[(2,0,3)]),(0,[(3,2,3)]),(0,[(1,2,3)]),(10,[(2,2,3)]),(1,[(1,0,1)]),(0,[(2,0,3),(0,0,1)]),(1,[(3,1,2)]),(10,[(2,0,3),(2,2,4)]),(1,[(0,0,1)]),(0,[(3,2,3),(2,1,2)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,7,8,9,10,11,12,14,15,17,19,21,23,27,31],[0,2,4,5,6,13,16,18,20,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,8,128,256,512,1024,2048,4096,16384,32768,131072,524288,2097152,8388608,134217728,2147483648]
def s26_QM : List Nat := [1,4,16,32,64,8192,65536,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 26 26 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[8,1,5,9,6,3,16,17,4,20,7,10,14,18,23,2],[12,15,19,24,25,56,0,34,57,27,31,40,45,51,65,69],[75,78,11,21,26,28,33,35,36,37,39,41,44,50,54,58],[59,63,66,68,72,74,80,90,91,13,22,29,32,38,42,43],[47,48,49,52,53,55,61,62,67,70,71,73,76,79,81,82],[83,86,89,98,99,100,101]]
def s26_d_3 := dS 62 [0x84e4064f2e4264ea6ad43403e42c9482e4264436ae244b6d241d443f1d41d4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s26_P 26 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 8 = s26_d_3.length := by decide +kernel
def s26_d_4 := dS 602 [0x3c98d4325ea43a0d65f0e43a0d655943a0d65ab40a0d65ea43f1d655943f1d65ab40f1d65b2d43a0d65b2d43f1d65eaabd42653c38d43253a4b6d065ea3a4350d54326bbe5ea4add265ea3c32d435ea4323fd580e05d432505d43050d56ad43065ea05d4325ea4350dc4d5ea6bd426544e43065ea3c5435430a0d65432c93ce5394b6d26525e432653988d32654321be653943a0d653943f1d65b2d3c4325b2d4350d2515d43241d543241dd4d518d426418d42641d5d0d43241d514d43241d518d39426590e394325394320be592e3942657941ed265b1e402657988d0265aad794265ea3c79425ea79450d257998d4265d1e7942657940a0d657940f1d657938d4265b2d7942657942641d579408ae657940bae65794a7e26545d3bd426545d60d4265ffd794265794266be5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 8) (nx := s26_x_3) (dH s26_P 26 24 [0xd3ab4ad0eddfadabbbdd11d10a119b9a1]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 66 = s26_d_4.length := by decide +kernel
def s26_d_5 := dS 758 [0x431ed2654b6d026575e43026688d43026616e430266aad43265b0e430266ea3c4325ea3c43266ea4326d4d6ea4350d2598d43265ccd43065ccd430266430eae6505e432654f7e0265d0d3c43026d0d43050d26d0dea43266430a0d65430a0d266d0d430a0d66430f1d65d0d430f1d66b2dd0d432664307ae2664369e265ea4326b9d6abd402653c14d43026d3e43026638d4326515d3a430663a43050d66ea3a43266430269be615e432654add02653c32d43066ea32d43266430263fd605d4302505d43026643023be543050dc4d66ea432c4d664359e2656bd402653c54306654306d4d6ea54326670e43026643026c9615d39432663c3943266394326d4d6394350d266d0d39432663914d4326632d39432663954326664e3943266b2d43265432641d539432641d66cd3943266394322be6615d79402663c7940266794026d4d6794050d266ea794265d0d79402667914d4026632d7940266795402667939426510e79402663bd7940266a0e794026660d794026645d794265]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 66) (nx := s26_x_4) (dH s26_P 26 320 [0x31e23352b2233e213fe337c2c23352c00cfe05fe04fe1e244524a4a5aaaa6b8c1caa1e4aaaaecea1128a8a27b5b1b233244bad0e40c2e9a55227e0224e00e21e0223e0ea03ba4dc17fe66d4ad4ad4a4a6cfbd5134a16fe33d2e3d335cebd4b315fedd3b44593e014fe1664d93e0ccd2db1e2445d0efe7b4bd112fe544b5100a0ad1e0d00fe3e06b10fed2bcd7e0ac33d3ac0ffe0e35223e0dd5bd2d9c145533e0d33e08c0dddd0bfe1d5dead04cba5d3bdd663c669b9ddda0a92e0a4455dddd4e9ddcb9d0a0addd1d1d01cd01bd1dd1e1ddadfadd1dad1dd3e1dd1fa201fed12a1abb6a0d0d11dd2e1]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 83 = s26_d_5.length := by decide +kernel
def s26_d_6 := dS 125 [0x15d4302663c43026643026d4d643050d266ea432653cd430266d0d43026643026b9d614d4302663a43026632d4302664302c4d66543026639432657940265]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 83) (nx := s26_x_5) (dH s26_P 26 426 [0x233e26b334c1b220e3d33110e310e2d0e2d00223321cfe1bfe0e8a3e7ec7b5b6c8a0afe0c7332251151e7d00ba371e322e31afe35e3a033d35c309fe03fe3a0e20e37219fe2e4d441446e2dc2bc7c0d0443bfb22dddd24e12218fecc211fe9c0dfeea1eb3e1445453e1d4542b54e23e00e2dd00d300d44110e410e0d2e0ddd62a2a200263cdb2a00ddd3d3dba1e612b5d0e2a0e202a300d2e7ad05d7ad1e017e022e0d5e20408feda0e2d335ad440e12e22a2a5adddfc1e034e05a0d01a0d500e10010e0d2e0d3d36a3300e307fecb6a5a3d4e30e6a1a1a80dd00d5a88d88d311e3d33d1e015e00e82e0ddd8b1a1a08808b06fe02fe1a5add5a0051150e1a188dddd4e100d0d0d0d10b1e1dd5dd5d5d56e1dddd1d5e10d0d0d0d1e1d10d0d0d0d1e1d1e1]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 15 = s26_d_6.length := by decide +kernel
def s26_d_7 := dS 6 [0x430265]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 15) (nx := s26_x_6) (dH s26_P 26 23 [0xdddd1d05ee1dddddddd1e1d11d2e]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T : Nat := 9852733525679927536
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,18,19),(1,16,18),(2,0,4),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (1085086035472220160,3,[3,1,0],true) := mkSlice (w := 16) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (1229782938247303441,3,[2,4,3],false) := mkSlice (w := 0) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (2459565876494606882,3,[2,4,3],false) := mkSlice (w := 1) s27_B s2_B s2_L (by decide +kernel)
def s27_Z : List SliceD := [(1085086035472220160,3,[3,1,0],true),(1229782938247303441,3,[2,4,3],false),(2459565876494606882,3,[2,4,3],false)]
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
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[4,5,6,7,12,13,14,15,16,17,19,20,21,23,27,31],[0,1,2,3,8,9,10,11,18,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [16,32,64,128,4096,8192,16384,32768,65536,131072,524288,1048576,2097152,8388608,134217728,2147483648]
def s27_QM : List Nat := [1,2,4,8,256,512,1024,2048,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 3 3 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,2,1]]
def s27_d_5 := dS 6 [0x430265]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s27_P 3 6 [0x2e01e10e2]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def stop_T : Nat := 14844109783307407600
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,12,13),(1,32,34),(2,0,4),(3,5,13),(4,32,48),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (12297829382473034410,8,[1,5,3,4,2],false) := mkSlice (w := 1) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18374966859414961920,8,[5,1,4,2,0],false) := mkSlice (w := 8) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (18446462603027742720,8,[1,3,5,0,2],false) := mkSlice (w := 16) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446744069414584320,7,[2,4,0,1,3],true) := mkSlice (w := 32) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (187647121205930,7,[5,1,3,2],false) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (6148914691236517205,6,[3,1,2,4,5],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (2459565876494606882,6,[5,4,3,2],false) := mkSlice (w := 1) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (11574427654092267680,6,[4,3,5,1],true) := mkSlice (w := 5) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (17361376567555522560,5,[0,5,3,1],true) := mkSlice (w := 20) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (2459528347070365696,5,[3,5,2],false) := mkSlice (w := 17) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (3674937296789962752,5,[5,0,2],false) := mkSlice (w := 24) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (56294136361779,4,[5,2,0,3],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (23925738098196565,4,[2,1,4,5],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (6124988953138320640,4,[1,2,5,4],false) := mkSlice (w := 8) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (6148820867675914240,4,[3,1,2,5],false) := mkSlice (w := 16) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (150117696964744,4,[3,5,2],false) := mkSlice (w := 3) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (176609055252640,4,[3,1,5],true) := mkSlice (w := 5) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (187647121162240,4,[2,1,3],true) := mkSlice (w := 33) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (211930866303168,4,[0,5,3],true) := mkSlice (w := 6) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (264913582817280,4,[0,1,3],true) := mkSlice (w := 36) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (9838113388281462784,4,[3,5,2],false) := mkSlice (w := 19) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (11574251045037015040,4,[3,5,1],true) := mkSlice (w := 21) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (11574427651397386240,4,[4,1,3],true) := mkSlice (w := 37) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (13889101254044418048,4,[0,5,3],true) := mkSlice (w := 22) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (365072220245,3,[2,5,1],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (730144440490,3,[2,5,1],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (37529424241186,3,[5,2,3],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (56075093029632,3,[5,2,0],false) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (75058848482372,3,[3,2,5],false) := mkSlice (w := 2) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (4785147619639313,3,[2,5,4],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (9570295239278626,3,[2,5,4],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (361700864106168320,3,[4,1,3],true) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (1224997790627664128,3,[2,5,4],false) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (2459565875921944576,3,[2,4,3],true) := mkSlice (w := 33) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (3674993371027341312,3,[2,4,0],true) := mkSlice (w := 40) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (4919056694140731392,3,[3,2,5],false) := mkSlice (w := 18) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (5787213825698693120,3,[4,1,3],true) := mkSlice (w := 36) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (6124895494649937920,3,[1,2,5],false) := mkSlice (w := 24) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (17293822573129236480,3,[0,5,1],true) := mkSlice (w := 28) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (281470681808895,8,[5,1,3,2,0],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (3674993371882992384,6,[5,4,0,2],false) := mkSlice (w := 8) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (3689292520605548544,6,[0,3,5,2],false) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (18374686483949813760,6,[5,1,2,0],false) := mkSlice (w := 24) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (12297641735351828480,6,[1,3,5,2],false) := mkSlice (w := 17) stop_B s15_B s15_L (by decide +kernel)
def stop_Z : List SliceD := [(12297829382473034410,8,[1,5,3,4,2],false),(18374966859414961920,8,[5,1,4,2,0],false),(18446462603027742720,8,[1,3,5,0,2],false),(18446744069414584320,7,[2,4,0,1,3],true),(187647121205930,7,[5,1,3,2],false),(6148914691236517205,6,[3,1,2,4,5],false),(2459565876494606882,6,[5,4,3,2],false),(11574427654092267680,6,[4,3,5,1],true),(17361376567555522560,5,[0,5,3,1],true),(2459528347070365696,5,[3,5,2],false),(3674937296789962752,5,[5,0,2],false),(56294136361779,4,[5,2,0,3],false),(23925738098196565,4,[2,1,4,5],false),(6124988953138320640,4,[1,2,5,4],false),(6148820867675914240,4,[3,1,2,5],false),(150117696964744,4,[3,5,2],false),(176609055252640,4,[3,1,5],true),(187647121162240,4,[2,1,3],true),(211930866303168,4,[0,5,3],true),(264913582817280,4,[0,1,3],true),(9838113388281462784,4,[3,5,2],false),(11574251045037015040,4,[3,5,1],true),(11574427651397386240,4,[4,1,3],true),(13889101254044418048,4,[0,5,3],true),(365072220245,3,[2,5,1],false),(730144440490,3,[2,5,1],false),(37529424241186,3,[5,2,3],false),(56075093029632,3,[5,2,0],false),(75058848482372,3,[3,2,5],false),(4785147619639313,3,[2,5,4],false),(9570295239278626,3,[2,5,4],false),(361700864106168320,3,[4,1,3],true),(1224997790627664128,3,[2,5,4],false),(2459565875921944576,3,[2,4,3],true),(3674993371027341312,3,[2,4,0],true),(4919056694140731392,3,[3,2,5],false),(5787213825698693120,3,[4,1,3],true),(6124895494649937920,3,[1,2,5],false),(17293822573129236480,3,[0,5,1],true),(281470681808895,8,[5,1,3,2,0],false),(3674993371882992384,6,[5,4,0,2],false),(3689292520605548544,6,[0,3,5,2],false),(18374686483949813760,6,[5,1,2,0],false),(12297641735351828480,6,[1,3,5,2],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(1,[(0,3,4)]),(1,[(3,3,4)]),(1,[(0,0,4)]),(1,[(3,0,4)]),(39,[(0,0,1)]),(0,[(3,0,1)]),(1,[(2,0,1)]),(39,[(2,0,1)]),(2,[(3,0,2)]),(39,[(0,2,3)]),(1,[(0,0,3)]),(2,[(0,2,4)]),(1,[(1,0,3)]),(1,[(3,0,3)]),(2,[(3,2,4)]),(1,[(2,0,3)]),(0,[(0,1,2)]),(39,[(0,0,2)]),(1,[(0,0,2)]),(40,[(0,0,3)]),(3,[(2,2,3)]),(6,[(0,0,3)]),(4,[(0,2,3)]),(4,[(0,0,3)]),(7,[(2,1,3)]),(3,[(1,1,3)]),(4,[(2,0,1)]),(1,[(0,3,4),(2,0,1)]),(1,[(3,0,3),(0,3,4)]),(3,[(0,2,4)]),(6,[(3,2,3)]),(4,[(3,2,3)]),(1,[(2,3,4)]),(0,[(2,1,2)]),(4,[(0,0,2)]),(6,[(2,0,2)]),(2,[(0,1,3),(2,2,5)]),(4,[(2,0,2)]),(1,[(2,0,4)]),(4,[(0,0,1)]),(18,[(0,0,2)]),(40,[(1,2,3)]),(1,[(1,3,4)]),(40,[(3,2,3)]),(2,[(0,1,3),(2,4,5)]),(1,[(2,2,4)]),(2,[(0,1,3),(1,2,5)]),(1,[(1,0,4)]),(40,[(2,0,2)]),(2,[(0,2,4),(0,1,3)]),(2,[(3,2,4),(0,1,3)]),(40,[(2,0,3)]),(22,[(1,0,1)]),(3,[(2,0,3)]),(2,[(0,0,1),(0,2,4)]),(41,[(0,2,3)]),(39,[(0,1,2)]),(2,[(3,2,4),(0,0,1)]),(6,[(2,0,3)]),(3,[(0,0,4)]),(1,[(2,0,1),(0,2,5)]),(1,[(2,0,1),(0,0,3)]),(1,[(2,0,1),(0,0,2)]),(1,[(2,0,1),(0,4,5)]),(1,[(2,0,1),(0,3,5)]),(42,[(0,0,2)]),(2,[(3,2,4),(0,1,4)]),(1,[(0,0,3),(0,0,2)]),(42,[(3,0,2)]),(4,[(3,0,3),(0,2,3)]),(7,[(2,1,3),(1,0,3)]),(1,[(2,0,1),(3,3,4)]),(1,[(3,0,3),(3,3,4)]),(18,[(2,0,1)]),(9,[(3,0,2)]),(4,[(2,0,1),(3,2,3)]),(4,[(3,2,3),(0,0,3)]),(4,[(3,2,3),(0,0,2)]),(9,[(1,0,1)]),(9,[(3,0,1)]),(17,[(0,0,2)]),(1,[(2,0,4),(1,3,5)]),(6,[(2,0,2),(1,3,4)]),(4,[(2,0,2),(1,3,4)]),(1,[(2,0,4),(2,3,5)]),(6,[(2,0,2),(2,3,4)]),(4,[(2,0,2),(2,3,4)]),(1,[(2,0,4),(3,2,5)]),(1,[(2,0,1),(2,0,4)]),(1,[(2,0,2),(2,0,4)]),(10,[(3,1,2)]),(10,[(1,0,1)]),(10,[(0,0,1)]),(1,[(2,2,4),(0,3,4)]),(1,[(2,0,4),(0,3,4)]),(39,[(0,2,4),(0,1,2)]),(10,[(0,1,2)]),(1,[(0,3,4),(1,0,3)]),(41,[(0,0,1),(1,3,4)]),(10,[(1,1,2)]),(19,[(0,0,2)]),(1,[(0,0,3),(1,3,4)]),(1,[(2,3,4),(2,2,4)]),(1,[(2,3,4),(0,0,4)]),(1,[(2,3,4),(2,0,4)]),(1,[(2,0,1),(2,3,4)]),(1,[(2,3,4),(0,0,3)]),(1,[(2,0,3),(2,3,4)]),(1,[(2,3,4),(0,0,2)]),(10,[(2,0,1)]),(41,[(0,0,1),(0,2,3)]),(10,[(0,0,2)]),(41,[(0,0,1),(1,2,3)]),(41,[(3,2,3),(0,0,1)]),(10,[(3,0,2)]),(41,[(2,2,3),(0,0,1)]),(1,[(2,2,4),(1,0,4)]),(1,[(2,2,4),(2,0,4)]),(1,[(2,0,1),(2,2,4)]),(1,[(2,2,4),(0,0,3)]),(1,[(3,0,3),(2,2,4)]),(40,[(2,0,2),(1,3,4)]),(40,[(2,0,2),(2,3,4)]),(2,[(0,1,3),(2,2,5),(2,4,6)]),(1,[(2,0,4),(0,2,5)]),(1,[(2,0,4),(0,0,2)]),(10,[(1,0,2)]),(10,[(2,0,2)]),(1,[(2,0,1),(3,4,5)]),(1,[(2,0,1),(3,3,5)]),(15,[(3,1,2)]),(39,[(2,1,2)]),(39,[(0,0,1),(2,3,5)]),(1,[(2,0,3),(2,0,1)]),(21,[(2,0,2)]),(43,[(0,1,2)]),(1,[(2,0,1),(2,2,4),(0,3,4)]),(1,[(3,0,3),(2,2,4),(0,3,4)]),(1,[(2,3,4),(2,2,4),(0,0,3)]),(23,[(0,0,2)]),(39,[(0,2,4),(2,1,2)]),(10,[(2,0,1),(1,2,3)]),(41,[(0,0,1),(2,2,4),(2,3,5)]),(10,[(2,0,1),(2,2,3)]),(7,[(1,1,3)]),(6,[(2,0,3),(0,0,1)]),(4,[(3,2,3),(0,0,1)]),(39,[(0,0,1),(2,3,5),(2,0,6)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,5,6,7,12,14,20,21,22,23,28,30,32,33,36,37,40,41,42,43,44,46,47,57,58,59,62,63],[0,1,2,3,8,9,10,11,13,15,16,17,18,19,24,25,26,27,29,31,34,35,38,39,45,48,49,50,51,52,53,54,55,56,60,61])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16,32,64,128,4096,16384,1048576,2097152,4194304,8388608,268435456,1073741824,4294967296,8589934592,68719476736,137438953472,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,70368744177664,140737488355328,144115188075855872,288230376151711744,576460752303423488,4611686018427387904,9223372036854775808]
def stop_QM : List Nat := [1,2,4,8,256,512,1024,2048,8192,32768,65536,131072,262144,524288,16777216,33554432,67108864,134217728,536870912,2147483648,17179869184,34359738368,274877906944,549755813888,35184372088832,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,1152921504606846976,2305843009213693952]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 187 187 68719476735 28 36 68719476736 (ofL [68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[10,22,31,18,34,29,19,15,6,7,28,9,17,79,5,24],[21,36,33,4,3,68,139,27,58,65,23,38,150,90,166,64],[153,35,73,130,45,91,16,129,148,37,87,165,131,30,49,92],[76,61,78,125,20,98,52,1,82,60,26,54,47,182,70,41],[32,123,80,55,62,50,77,97,42,161,51,2,40,178,71,75],[39,57,117,162,99,59,72,107,69,118,53,119,138,135,160,134],[86,112,101,113,124,81,104,120,25,141,157,44,103,151,74,100],[180,95,203,207,305,194,195,204,221,222,14,192,200,205,208,304],[84,114,197,199,256,46,106,132,187,193,224,288,320,323,342,88],[102,155,167,189,198,201,216,235,239,246,252,281,290,293,306,336],[340,357,687,48,56,85,169,171,190,196,202,206,209,213,219,220],[226,241,245,270,271,280,282,284,291,292,302,307,326,335,341,348],[349,350,492,0,109,116,127,188,191,212,215,217,218,225,228,240],[242,248,249,267,268,269,273,275,276,297,303,308,318,319,321,328],[329,330,333,338,344,345,347,351,356,382,529,540,574,627,649,879],[11,66,83,111,211,214,223,234,236,237,243,244,247,250,274,279],[283,287,289,294,295,301,309,313,317,325,327,332,334,343,346,354],[355,359,361,378,379,380,386,391,406,410,412,414,461,463,464,477],[479,495,496,504,512,515,518,524,530,538,541,549,561,562,599,658],[691,749,860,877,924,953,115,144,210,227]]
def stop_d_3 := dS 210 [0x35d48e30d0453e50147848d01847895d018478584d18478539d1847487c384487cc814784851841bd7dd614785b91843b938d9428b9d91465d0eb9b478682c04d2d50f9d433e501480d5281844980d28142808ed14280ded1478f82c0463e0eb145e8d94d041c0d914]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (dH stop_P 187 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 25 = stop_d_3.length := by decide +kernel
def stop_d_4_0 := dS 1373 [0xb7b548539bd859974853857487c2158b748538599485c81574859b65b8748538574852185748538085485c80815485280a1548528181549485281568d485281578485081576d48539b548528cdd150b485281591d48539b54852874d1508d57dd6151bd08d261553b938185528b9181549528b915785b908150b53b93853b92d9150b528b915d3d4950154a280d915784a5018578f3d501578518e0155c8e8e01578574d0151948539b5752c03855c82c015582d2a0157852c047852c01561d78501591e785015485282a15d3d52a0158965d0eb1530eb9bc95687cc80156849c801568e3d2801509685281850968492815684928881568f2d28015786850185786849015680b2801568f3d2801568282a881568282c01578682a01558c2801857858c00855b280d9155280afd155b7850185785069d1578505ae1551c0f9d159851c16d15d2d5016d15ca02d915985ca9b6583d539b65280aad91583d52808157850aa18580d5321854980d321552800ad15f852818a956af828081580d52808159849f8281549f8281a9578f8501857849f80157886d501578558e015308ed2150bf82801530ded21598f8282a15f8282c01578f82a015db528018543e5014280ebbfd15785ec0d857852994d0552d785ec0502e52d5015785087d15e7d594d01593d5e8d01574038d9574842185ac02d91551c018159851c0815d2d500815,0xe9095281850920d5018552801ad1520d5018a95e2d501844cd6a2801549b1d2801549582d015e2d495015496a28015e9785018578501853d5f4d7850185785018d957850d915097850185785880185785f2d01578e3d501573d785018501d785018501d20d5015a3d785018578584d081578539d081555d785018555d20d50157587c0385758a5d0385587cc8015585c8018570b503850b5c8015583038d9558280d915785850185780b501558309]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 25) (nx := stop_x_3) (dH stop_P 187 95 [0xd6b1c1cdd004b39fe71feddebeb043fe3dfe3a42fe49fe38fe5bfe43fed3dfed38fed3a170fed142fe5bfe49fed03fe42fed49fe03fed02eda48fe6efe0eda2c5afe59fed3bfe4ffe3a48fed41fe4efeda3a6ffe4efed4efe3bfe4ffed3bfed4ffedda41fed8efe3a6efedd00d2e08dfe0d04efed]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 := dS 240 [0xefd35da830d05a1e35da830d0535da884d30d6595d44d01815784043d18578a8d02185c3d509b156c54dd0157cc809d01552dd01815ba50fb18575017d185750fbd9575038d955c80d9156ccbd501553dd01815dbd50181548d280181595d2801815e920d5015f4d20d501528d501428d50d91528d501815]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 25) (nx := stop_x_3) (dH stop_P 211 12 [0xd0e44fe2e03a72fe44fe09b00]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ stop_d_4_1)
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 stop_l_4_1)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 175 = stop_d_4.length := by decide +kernel
def stop_d_5_0 := dS 1452 [0x816495280aa167850aa0816896af836168980d53616b86af83216b880d5321653020ad16f853218a966af832081680d53208169849f8321649f8321a966af828361680d5283616f85280181698f85280816f8528081a9649f82801586d52801578f85008167874e530160bf83021658f828008161980d32159819f8283167819f8301698f832a216f832c0216f8282a015db53b5d026db5302186db5309b6654e530616db5280081698528c5d616785c5d06165303887d163290387b1630eb2bfd163ec027b16528087d15582d29061628290eb616528ec0d8165282994d0165e7e29015785290d816785ec065785ec061693d7852901652d7852901693de7d50155e8d290616485282961632994d02f96d3d5290616781952901652c2902162a29021f9668da2961577c403816c3d402d91643038d91643021ad16740218d967402d916754038186531d067d15531d008158a302d91675840218670b40216694843382674843826699748421648432181674842081668d4843216e2e48432160b484321600d4843382648435dd2160b43b921649484321665d484321676840218648c3021865a302d9165306b181698536b0816e94ac2181612dac02181641c0218169841c20816d2d402081698531c616d2d5306165ac021816985ac2081651c00815e97394218698493932160b393021643020ad16db43b5d026db4302186,0x78681930166819340d1589680c3016680c2830166832a038166832a882166832c021668282a015685282a01658c30218658c28008167858c306611d5309b6611d528008165b302d9165302afd165b52801816985b5280816528069d155b78500816785300ae1653023d9b66530e9e616528023d0816ca027b155ca02f9d16985ca216d169851cca61651c016d15d2d5ca06165ca021816985ca2081698895ca6165ca09b61698528ca616785ca0616530b4d9b668983d5361630aa2d91683d532081683d52836165280aa18165280b4d081652888aa0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 175) (nx := stop_x_4) (dH stop_P 187 346 [0xdbbffe2e7a0e0a3adb5efe3a3a0eef3ad3ad0a0addbdb3a3adb0e5db3abefed5dfed07fe0ffebdfe44fe76fe0e9f3a0e8fddad059fe8dfe3ffe0ada0e7f3eda0e3add04efe45d00da3a4efe02e20e7a773a3a0e5f76fe94fe94fe7dd3afffe57553a3a1e5d59fed8dfe93fed550dbcfe3ffe3ffe3a3efedddbd0b7f3a6a3a92fe91fe75fe6a5cfe6ad90fe74febbfe73fed5cfe3a3a90fe3a3a91fe8ffe39fe70fe4dadbbfe0ffedd73fedddbafe5db0e50a39fe50e0afefe0e50ada1e5ddd05d39fedd3a1e23a3a0e20e3a2243fe538fe43fe3a3a3dfedd3a3add50a53a2e570fe07fe5d50da0ffe505a2a42fe2a7003cfe5ad75a0a0a6bd049fe775afefb3bfe75fb5a0049fe3cfe0e52c2c48fe2cd055d00fbdd0d4ffe5d72e05d03fe2a59b502a0e52a0e20e520e52241fe70041fe7d2e470e50e4dada2e58efe30220ed3219fe06efe3a3a059fe8dfe4efe8dfe4efe59fed8dfe7dd3ad571e53a3a0e52a2a]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 := dS 1469 [0x53380860b48532165848528081600d485338500d4853382600d8948531600d4852831648535dd2164890d32158991d48531691d48528316485374d21608d5261553b92181653b93808164953b9216528b908157853b9616583b938f5d66b85853b93865853b9380860b53b921658528b90816531ae215e4e532153b927b155c485338665c4852861652807fd15528fc0815528fc00816528a4d0815531d09fd155313d09b665280d9d1552813d008164952801f96d3d5008154a302d9164a52801816f3d528015784a5008167834e5301621d5280081678519d061625d61d7501661d750381661d5c801561d5c8021619582d30167891d53016781952a016c1e785301681e785301689194853161948528316d3d195301650c309b167850c301661d5303816532c03816752a03816752c025752c02165c82a015985282a0165282a8801661d5280155282c0157852a015585282a01648532a2165282a01f9665d30eb2168930ebc9162830ebc9169bd750381665d4853216894853c916485283c91668e3d302167687c021699685c80160968532186768502186685c80081668493038160968493216684938821676849021668f2d302166852800a166852801816096852808166852888081668492801568495280167868500816b868583038668583038086680b302166858280081668f3d30216684a280081668192838816,0xb5280150b58528016785850081600d583038f5d65890d30385585374d03865852874d0165830387b58958307b165828307b16485320a16894853d816694853385748538657485382669974852168b74852167485c861674851fd616748533866897485616485c83616b848533816b87485216485321816485338081674852081649485321668d4853216485283d8167485286164852808157848536164853b8e6168976d48531676d485283164853cdd21604e483215b858d48531658d485308164853a8e61648528f8d61648528008165848338f5d66b85848533865848]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 175) (nx := stop_x_4) (dH stop_P 240 420 [0x12cfda77fe39fe0a2eda9bda61fe79fe0ad0d0d7dfe9cfe22c5fe3aebeb2a2a223ad3a2a51fed03fe03fe0e2ca3e29ffecafe03fe63fedc9fe7efedd03fe03fed63fe7ffe62fe0e03fedc8fe7ffe03fed03fe7efec7fe03fe62fe03feddd11ef11dfd0e03fed7dfe0e03fed03fed03fe03fedd7cfed0e20e03fe2203fe03feda003fe03fe61fe3a03fed3a03fe03fe203fe28e03fe0e203fe20e03fe221bdc5fe13fed3e21136fecad24fed29efe3a9dfe7afed24fec4fe3ad3a3a9cfe0e36fe3a3ad0e3a24fed110fd79fe03fed3ad0ffe0e20e36fe221e6a0e20e03fecbcb5e21e3a0e03fe24fe0e4dada4e51e40a442e51e40a0e51e470e50e43eda0e9b9bfe0eeb0a44d3e9b49afe99fedebeb10af595fe0a0ada1e5dd05d2c2cda4afe2c105f4afe2c3a0e0a104f7d0e0a103fda107fda2c5a4afeda2cdd0fef0fdf2c2c4afe2c105fda105f01eda773a3adada77dad104f7d0e1a50e3a2e543feda70d5efe4afe2c3a0e0adada2c0e0a0e3a0eda102f101f4eda0eef3dfe0eda9b2a2a4afedadddabffe38fe000edaddad2a2a0fef3aebeb2a2adebebd02a60fedd42fe001e03fe97fec3fedc2fe75fe98fedb5ffe74fe78fedc1fedc2fec0fe77febefe4d5ffe90fe78fe4dd96fe0edbd77fe0a0adbdb551edb5dd5dfe477fed495fed5efe]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 := dS 1452 [0xc5c8016995c809d01657cc80155c808fd155c800a15a3e6a302166a66e3021653017d181653043d1816bbd502181648d302181695d3021816517e0218165309aed916c3d502d916530fbd916c3d502181653038d91609530fb186e909532186095303818653021ad16572d00815530fb18a96ba502185562d008154cd6a30216750fb185e97502186750218d96750fb18167502d9167503818575880218675880380865c8018155c888008166c5c80081675c8018549b1d30216496a30216749503816495c80155f2d303816e3d5280155288800a16750fed15e95280181652801853d1620d501815f4d528018165280d915528018d91609528018509528018165b1d2800816528051d15582d008155a1d2800816528057d15528018a95e2d5008156a28008156a528008164c280081552888018165280eb0816094952801698495280164952801a9649528880165f2d280157850d80a16785307b16785018478501815097850081678588008167849501578500a1552d78500a1678576e301673d7850081601d78500816a3d78500816785384d616785339d61655d78500816785308e0166a3da61558530380a699758503867587c02168b75850386758a5d021699585c8016b87585038658530381867585021867585038086585c8008160b530381670b502160b5853038658302d9165852800a1658528018164958528016,0xa7d702181622d74038186e97488218674e80fb186e974e821865ad7402186740218cfd674e80381861b7402186743b021866ccbd40216e9094a8218643dd021816428043d1816dbd4021816a8d28021816e920d40216e90942821860920d40218620d40218a96e2d402185e978402186784021853d60978402186784880218673d7840218601d7840218601d20d40216e9431a2186e973a0218689c3d50155309b7b16e3d5303816572d077d155a1d309b6626d562d015530eb9b669975880386757c0381625d75a5d01675a5d03816995c888016996]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 175) (nx := stop_x_4) (dH stop_P 303 530 [0x40e6b40a0a03fe0e470e40e0a0fbf3afeccfe00a1fed0108f161f0045fe0a0a108f81fe0ac3fe0a0ad4e02e52e02e5a87fe003a00d3a3ad3fe0a54fe2a9bda9b18fe86fe9b9b1a85fe9ba0fe4b65fe4bd2fe440e6b2e56b6badfe44d1e7440e1c2e514bf0eda86fe1e1ad0e1c07d0e085feacfe003afed1e1a1e3a6e064fe445fedd1e1a007440e0aa7fed0fe3afe0e098fe0a0a45fe50e72ca2fe5a97fe0e5a0adada0e700770065fe82fe84fe0e1cd0e3acffed0dd0083fea8fedda66feda2e0144fd9b9b2a00142f9bdd0e9b80fe9afedadabdfebcfe9b9b53fed9b9bdad3ad4bc2fe3a00444b4b4a4fe4ba7fe003a445edad440e6b0e4a6fe6bda03fe03fe0e45eda3a46b3a3ad1fe1e4d441e3a91fe44d43aa5fe3e1c4e43a443a3ad5cfe3ad0fe3a3a5cfe0da3a1e40a0e53a52fe42fe5ffe5dbbfe0dda0ad0d573fe0ada78fea3fe2cdada2c2c0a0ac1fe0e0a09b3cfe2adadddadadddac0fe0e8f3efe8ffe1e04cefe413cf413af4137f00a4fe4452fecbfe4499fe12cfd3e0dd96febafed12cf1e04afe0fff2e0d3cfe5e09b3cfe2adeadd3bd2c2c0fffcdfe138f03fed24fedddeb109f05109f5e41e29ffeccfe3afed128f81fecafea1fe0d3ac9fe3a64fed45fe07ffe0a0fe9efe077efe3a64fe3afe62fed045fec8fe3a3afedadd110fa0fed80fe7afeebeb51fe3acbfe80feebebc7fe9dfe11efc4fe0aebeb,0x3441c1cbbbb0a30d4fe30abfe67fe54feaafe0aefe54fe84fe065fe83fe0a8fe6b1e4d1fe40e8a82fe1c1c0d1adcffea4fe52fecefe13cf13bf4b1c1c00d6fe9b775bfe79b9bd12bf5a4]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 := dS 237 [0x994c88803866c44dd0216a884d30d615a3da884d30d61635da830d065444d043d181695d3043d181642dd02181697d09432186e9094b8d2186e921e4321864c44d0081522dba402186ba40fb218606e302181643e8fb18a96e91b43218697d740218674017d2186e923e402186a7d70218570cd402186]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 175) (nx := stop_x_4) (dH stop_P 358 43 [0xd5fe0e21fe03fed7fe21fe21fe03fe13e03fe21fe15e5ddd15567fe166f1b3ad160f31e43a2e5adfe0a6b6b1c1c87fe01eda]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := ((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ stop_d_5_3))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 stop_l_5_3))
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 472 = stop_d_5.length := by decide +kernel
def stop_d_6_0 := dS 1498 [0x1753edd06169975840217584302181775840208170b4302160b5843021769484321674842616748432617484a82616484320816484324fd164843f8d261748430208175848432081700d48432165843b9208175c4843261749584302170b5430217b8485432174854320817894854361748542836173cd48532617485326b9d173a48536163a4853261748532c4d617fbd485326174853d5d2617194843216484326c91793e4843261754302d9d174943021f974a43021817f3d430216b821d43021721d43020817584302a2d648432c9164302a2df9643038c9f969976840217684302181768430380817684388208177684020817688a3020817b848c3021748c3020817b811d43021711d4302081768494302174843292617e95a432181712d5a30218174302181ce175a53021817985a5320817530f6d208174306b2181798436b20817695306b16fad5306165307ed61698536b6167506b6165a806b6165306b081698f836b26177f806b261798431c2617d2d43026174ac021816984ac2081648dd02081641c0208169853ac2617531c06165ac02081699394c80217e939432181739a6d302181700e430218177394021867a394021817987a3942081739530218179839532081749393021658393020817f84302181798f8432081786d430216db4a80266b8db430217db43020817484326162bd4326169843bdd2617,0x329fc2616329fc026173290386f9632913d0261793d329021f973fdd29061f9752829061f97195282901619329021f9752a2902166832903861768329882617683ec0261759682926166852829061798f83292617997540381777c402169954c801675d8d061677cd4261612d53021817f4d430218174302d916430218d91754302d91754303818175430251d17a1d4302081775402186754021817754038081754c8008169849430217494388021774940216f2d4302165302c9d1653092d081653e1d02081759c0267d167ad59c0616531d9c0616531d3061659c02081658a302181766d530081681d530208]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 472) (nx := stop_x_5) (dH stop_P 187 848 [0x1a3e7d3e50a8a8ad01e2a3e0a773e0a8a2e2a7b7b0e51e4551e192fe308a3ffe3efe03ffeebeb91fe30d03efe5cfe308ad2eda00fe6efe0a4eda73fefefeda0a0a1d0e12219fe19fe0e21fe220e1d10e20ffe0ffed21fe0ffe21fe5cfe19fe9c0e14e0ffe1e22afe2afe19fedd2afe9c2e0ffed19fe1e2d0e19fe9c20e9c19feda019fed0ffe32d229c2219fe19fed19fe19fe3219fe3d9c1b19fe9c9c224fe72fe6a0a0aebeb00fe00fe9b0e9c2afe2afed19fe07fe07fe0e2afe1dee9c0e2afe0e00fe9b771eeb0a0aebeb0a3e3c0a0a0eda2e2efe0a0a6e2d0e19fe9c0e27b7b2e20e5a22fbfb21e3c3e5a0e3c039fe6a39fe71fe4406d0d1e0ffe29fe29fe5dbdb9c19fe12370fe327fe27fe5bfeda3663a3a1ad3dfe03cfe08a38fe3bfe5fcfc700e303dfe0338fe3e1002e24e7b2e10e06fe2e24e06fe111b1b0e2118e54eca38fe08ee24e0a4e1ae50ad1b50a0ad3a3a50e0a005e50e149fe148fe5afe6ffe02e31e6d2e6342fed773cfe331e6349fe6a3bfe6e61e34e530e53dd0e3d534e54ffe553348fe3bfe7b7d3ad557b7b0e54ffe74e53a4e57d1b577d3a3a51e7d0e51e6a0e50a41fe1e6a0a6a6a0a0663dbbbb0a70a2ebb0abb0abb000a38e0a0adf0adf476a0a1a6efe1e6a8a8efe6a6ad6a0a0e50e3c1e0a6efe1e0ad36a0a4efe6dad9c0a1e51e0a0eda5e51e23359cd03d50da9c7e07fe0e21e2afe5e2,0x2e42e51555e41e210e22e42e53e41e210e52a0dbdfe1e52a9b55077559bd075d0e50e7b76e00e52a0bdfe0570e59a9a77d2e0ad553a2e0a8bfe8bfe20fcfefcfe0a0a8bfe8bfe3a4e21e0a2202e2d51e0a4e2db521fe21fe1e8a76fe0e8f0d70a0070a3efe0a2e02e74e8a3a3a0a5e8a008a08a4e0a6e24e0abe40a0e00fe8c8c00a9b9b30e9b0e6f9b18fefffe9bd1e9b18fe18febcfeda0e9b43fe0e18fe00fe00fe94fe39b9bdada18fe18feda76fe1a1ad60e00fedda00ffe0ffe00fe00fe70a70a770a0a0e73a3a0ada0ad0e00fe39fe33ae0a076fe7440a73ffe660a3efed8ad3e8a0e04e8a2e73a3a52e8a4e58efe07da0a0070a0a3efe2e00e70a2e2c0aef0ada0e0a1e40e0a3eda1a1a5e51e40a0a440e0a005e5fc1e41e1a1e793fe3e50e42e544e53e4d7448e53e450fe744ae51e41e]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 1494 [0x532081753069d216985b52836175b528008165b7853061753023d386653023d208178953023d6175283023d617695ca02165ca02d81625d5ca06165ca038616985ca261662e502616537e0261652e5ca02165ca0216d1651cca06169853ca2617b85ca02165ca020816895ca0616528ca061630aa27b1689530b4d61783d532616530aa21817530aa380817530b4d208175388aa2081749530aa21752830b4d617528388aa6175280aa081678530aa61753daaa616f890d30216f4e5302165302abe166af83261680d53261698b8f853217b8f85321a97f85302181798f85320817f8532081a9749f83021686d53021698f85283617f8528361a97f85280081678f853061758f8303866b858f83021758f8302081758f8283061719f83038169819f8321619f8321a96719f8021619f8a8021619f8283016f80c30216f832a0216db5303866db5a80266b8db530217db5302081789db530617db528306179853c5d2617528c5d061660d3027b1653027be1660d30386f9653d6d038662bd53261675d6d0266530287d16329027b165329038d817c0e5306163290eb26175c5303861753ddd261653ec02d817532994d0217a3d53290617752903861775ec026675ec026175c8290616528290d81698528290617528298806175c5280616528ec061693d52829016785290616e7d52906165da290616585282906174853292617,0x968532081768538820817768502081768493021668495302176852830d81709685283617685283886177685280617685280081678685306176853da616685340d6166858303866b86858302176858302081768582830617b8684a30217684a3020817684a28306176819303816096819321668193882167681902166819a8021668192830165968193216681932b216680c302166832a02166819528301768532a0217b858c3021758c30208178958c3061758c2830617b811d53021711d530208178911d53061711d5283061701e5302165b3027b1653024be1673e502616547e026165b53021817985b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 472) (nx := stop_x_5) (dH stop_P 239 1310 [0xecb3a3a3e2cbca9cddcbcb11df0a116f7afe106f4dad6a115f7cfe6a0ffed9efed61fed6afb5dd0a0e59dfe1e5db1e0a7afe3e0ada50a0e5c4fe0e51e0ada3e0a115f9afe1102f107fe9efed3a3ad3a3a0addd9cfe0e23fe79fe5d2e0a3a3a0e5103f445d0a0a2e23feec5e5d99fed00101f0e15e55e253a3a579fed3ad3a3a1fbfb0e27a7a0e55e2555a5a1e20b0f9afe22cbcb0eca10af2ca03ee23a3ad226a1e20e3a6a6a1e20aff3e2caca4e0a2e25e5220e5220e5cad3a3a5d0e53a3e7b0e0a108f52e5a3e27b7b22e7b0efb2e2fb5d3a3ad0e0a0e5d551ecb3a8e52e25a5a2e2be53e20e506fe06fe59cd07d55103f0dada50ffe50707fedd05d50707fe700e1102f7b7d3a3a551e23fed8e50e20e9b21e5a2e3a2e21e9b2e5a6e42e525a5a0e25522e5ae22e0ffe220ffe01ee2acac2e25e70e9b4afe0e79b1e760fe5a0e0a779b0fff70fdf1e0a9a9a1e3a9b71e9b2e3a2ad45a5a4d1e44e506e5d10c3fe0c0c4402a2c2c215e22e70eac0eeb1798fe0d0772c2a0e797fe70eef0552a1eeb52a041447e53a0e55e77b72c570010e455077552e08e507798fe77d775ffe0e0701e0a6b70570d2b5d7b758fe0c0c0e7b5503e70c0e0a2cd7551e2c78fec1fece575c0fe077fe1e5d70e0d5a5a1e0d58fe5dd5d1e0befe3e0d558fe556fe0775d5e0ad2e52e20e520e51e20e9f23e5ebeb75efe3a0c0c9c19fe07fe9cd,0xe22e7a22eca0e20eca4e3a2e7a221edb2ecadbdb1e51edb3ad3a0edbd2edba8fe2e3aa6fe3a3adbdb1e7b1e20e7b0e0a1e254e0a223e7ad50e7a2e7b2e0a552e7a0e2dd22eca3acaca0e2dbd3ad553ad2e3a0edbddb2e3a2e5db3aa5fed5db3ad82fedd9c53fe0ffe07fedd07fe1e17b7b2e12e7b2e20e7a0a0a227c0e5a2e2138f0a0a3e10e0a2e5a3e2113e44e16e50e12e53a3a52feddad3dfe064fea3fe38fe3afe9ffe1b50ada0e0a0e5a2fe0eda3e50e3aa3fe80fe48fe128f0add3acefe50a553a3a0e5cdfe445d0a0a002e3a00e54ffe3e5dd00cbfe6ffe411e5a0e1557e250dada53acdfe7000e3a0dd003a3ad706ffe03e10eac3e24e7b7eca3e7d0e5a2e22e10e06fe4e24e06fe111b1b0e2112e57e24eca136f45feccfe22101ee2acac3e24e74e18e50e12e52eca0e50ecb50eca4e0a7d1b577d3a3a51e7a1fe0e51e6a0e57b7d3a3a0e5d77d4e53a4e548feca3afe45fe80fe2eca0e50ecb50eca6e0a7d1b577d3a3a53e74ffe0e51e6a0e51b7d3a3a1e51b1b0e5d4e57b7d3a3a550077dae51e20e5a0e20e5a2e23e3ad4eca9ffed128f225e13a3acafed08fec9fed63fe7ffedbc9fed63fe3ad3a44d2e3ad557efe6e22fed3a3aec0e3a508fed4e20e58e20e23fe21e7bcacafbfb222e7b0e20e23fe0e2a0e7b22e7b3e21e0a24e5a1e3a3e251fe7dfed7bfe1e20e13a3a9e2c7fec6fedc5fe229bfe3a22,0xd85fed5fec6feacfe161f5d160fddbddd55d0edbd4fe1edbd84fedb6a0a0a1edb3e0aabfe6a5d3a3a85fe3a3ac5feacfe151f153a3adbdbdddaafe2edb66fea9feddbddbdb3a53a5dbdb82fe4453fe1edb551edb3a3adbd65fecffe412e20e53e20e9f52e22e7a0e57a7a83fe0a4e51e155d3fe54fe27a2e22e7ad3a3ad66fed4d3a143aa9fedd3a3adbdb0e7a0e2dbdb23ecad1fe22001e23a3a20e3a0e22e3a9bfe222e7a0e20b1f151f23eca14bf1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 1456 [0xc50216bc5c6e0616bc501fd61689bc50616b853038f96b8bc502165302d9d165303808f965313d020817bc50208164953021f97528313d0617bc52806165280081f96d3d5306164a90d302164a3027b164a53021817f3d5302164a52800816784a530617b821d53021721d530208178921d53061721d5283061752819d061619b1d3021619530b0d161959a021624e530216195304b16ba1950216196a30216595e302167195038167195c801661d7502167195303817195c830161953006d16585e30216195a80381698195283017195283880177195280167819530161953da0161953040d162cd19302161958530386195852830171948532161953b92161953038f96bc195021619528301f9725d50c301650c30381650c3038217750c021650ca802168950c301650c28301653f8e02165850c302650c302f96532a0381698532a0217532a88021761d530216532c0216752a02165282a01558532a0217532a021f9753038a2d165302cbe16530b0dc91659a02c9165302dbe165304bc916ba502c9166a302c91630eb2c9167502a2d1675038c9169bd75021675c80c916585302a2d65853038c9648532c91653b92c9165302a2df9653038c9f96bc502c9166890d302166853020a1799768502178b768502177685c80617685c830617b868530381709b86853217b8685388217b876850217685302181768530380817,0x584853208175848528361700d485321691d48532166953b921653b92d81653b93861675b926165a8b92616b853b921653b9208165283b96165853b93866b85853b92175853b920817585283b961700d53b921691d53b92165c5853038675c5852806175c4853261753027fd1663d52800816b853fc21653fc208168953fc6165283fc61653fc0208178953fc06175283fc0617b853a4d21653a4d208168953a4d6165283a4d616b2e5c1d02165c1d029fd16531dc1d0616b85c1d02165c1d020816895c1d0616528c1d0616895313d061750ebc50216c2eb]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 472) (nx := stop_x_5) (dH stop_P 359 1409 [0xe2e7a2e0a0e7a0edb0e7a0e75ecb552552e2555a5a22dcfe3a3a02a2a7b173febeb1e2dd0e21fe3e29c9c172f19fe19fe5e23a3a0ecb4e21e13fefbfb0e20e522555a5a0e2a2e20e9b3e70d02aebeb7b171f1e2a2c2c4e21e2c2efb1e22c2c2a2aaffe2a5e2fb0e27b7b2a2a3e22e7b2e21e2c0eca2c2c22a2a0e21e2c7b2c72e7bd2fe0e7bd2c2c2efb7b2cd0e2c77176f7b7b1e2c7b7ba8fe4e7b5e2a3e73a0e0a7b7b2a220e7b1e21e2a1e27b7b0e2a0efb00affe17df1a1adbfe551e02a2e5d1fe2e5178f10af5dada707177f14bffbd70e2c176ffb0e73a0e0ada4e0adad0e3a2edadafed9fe2eda175fdada3e8ca7fe109f0eda9bda5dfe0d77dd2e73a3a1e0d06e0a3ad3add7da7dda1e3ad6e00b3f00173f5171f5a6fea5fe3a3a108f56e09a005d6c6cd3aebeb70055ebeb70dbdfe1e021e04e5a2e21e6b2e5a2e21e52e5a3e21e0a1e72e21e1c4e5a2e21e54e5a1e20e7222e0a3e20e6a0e25e13fe2a2a0e6a4e20e5a0e2d0fefdd003e20e1a2e0a22001e200e20e016df0e0d0e1a770e00e0a004e0a00a0072e7b0e01e0a01e0a1e5a220a0a4e2551e5a0e25a5a8e2d19fedd0e9cce21e13fe221eca1e6a7b7b0e20e9b20e5a22fbfb20e521e5a0e2551e2770e18fe2e0a2e7a221edb2eca3a0eca1a1a3e7b87fedd7fe67feddb0e3adaefe3a3ad3feca3ac7fecacadb3a166f67fe86fe84fed0fe4db54fed6fe,0xa441e0ae0fe0e44e54e40e50e44e53e4d0a5e46e515519bfd13e40e2a4e0a1e40a0a441e0adffe3e50e42e544e53e4d0a448e53e40e2a4e0a1e477001e7199f3e53e4d7448e53e40e2a6e0a1e477003e750fe3e50e42e544e52e40e0448e5d44770e1a2e44e0a1e2a2e44e0a2e42e7b1e1a1e40e0a2e4770eac4e40e0a4e47b7b5e452e40e5a1e2a2e46e0a1e4dada44eda197f0eda9b2a2a4e49b9b1e42e5defe1e41e0a0e18fe2e781e40550a0195febeb0adefe12e42e7b1e01e40e0a552e9bd4da443a44d194f41e9b0e49b9b440c0e45d0e9b3e4d9b9b181f9b9bbffe5e4110e20e2c2fbfb222e7b1e20a0a22e5a1e3a0a192fdebeb2ada50a0e5191f1e5153f0a0ada4e0ad190f2c2c55440e5a9fe50c5d0a0a2e2c18ef3a3a5e5dd0018df0e118efd7b77551e2cd6e51e23a3a21e7a2e3a0e20e53e2555a5a1e20e71e22e0a1e27b7b2a2e21e7b0e21e54e21e13fe0e2a2e20e1c2e72e7a0e20e3a1ecb0e23eca0e13fe0e2a1e20e3a7b7b1ecb2e7b007e22e030fe18bf2a30fe03a1e7b777b2e00e0a18af1e7dd773a3a2c2cdd2e0adafed9fe4e0a0e02adbfe00affe2a72e00e3a3e7b0e7179f02e5a0e20e02e22e0a1e20e71e2c2e20021e03e7a0e5221e09afe178f070d77b151f177f30fe03a1e7b74e00e0a176f1e730fe1e065fe99fe0befe17ffd00174f0d1e01e30fe2a2add2e20e06e22e0a2e7a4e583f,0xd1b7f19fed0ffe9c3ad0b5f1affe1fe0ffe9c9c3a22d2d22dd9c1e219fe19fedd219fe1a1f219fe1e2dd0e21fe3e29c9cd29c1a2f29c2e10e36fe4e12e13fe227eca5e3a1a0f3a23e11b1b6eca1abf24fe24fe03ee22e14e3a6e12e24fed124fe1e21e124fe24fe2eca0e24fe1ecb0eca5e3a36fe3ad1bd4e3a2e36fe1a9f1b0e3ad2e6a13fe1e3a0e24fed1e3ad24fe24fe13fe13fe0e24fe3a0e13fe24fe3a11221a6f1a5f2e2d1e21b2e2d07af07af9c36fe3ad1a3f3ad1b6a0ffed13fe3a07fe3a24fe113e213fe13fe1e26a1e26ad1e13fecaca3e23a3a1ecb1ecad1e3ad23a19ff4eb5a5a0c27a47b7e1fe3a5eb44dd19fe9c9c07fe24fe1e40e0a4eda19df5e51e40a442e51e4d0a0a000e0ae0fe19bf55dffe3a5500e550fe2e53e41e2a0e44e0a1e40a]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 := dS 1443 [0x8495302174953021a974953880217749502165f2d3021652800a15528307b165b1d28306175289a0616582d306165a1d2830617ba5280616e2d5306166a28306166a528306174c28306165283880d81752830eb61775280d81675288806178b75280167500fd616534d28061652801815095280081698528008165280081a9652888008164952801578530d816097853061778538806177850081552d785301673d7853061701d78530617a3d7853061755d7853061753099d616596a32616531a02d86751a02665364d061653da0d8169853da61653da61a9642d53061642d53da06175303d061675da0616bad53061653040dd816dad5306165309ed616985340d616750e5d26675040d6165853020a17583038f5d6669585303865853038d8675850386699758502178b758502177585c806177585303867585c830617585a803866b858530386b8585303817b8758502175853021817585303808658530380817758502081749585302170b5302160b585302175852830d81775852806175852800816785853061700d585303865890d3021691d5853038691d585283017585374d0217583027b1669485321648532d81648533861674852616748532617485a82616b8485321648532081648528361676d4853216485324fd1658d48536164853f8d2617b848530217485302081748528306175848533866b8584853217,0xb8530b0d16b859a0216b85a1d30217b85304b16b8ba50216b86a30216b86a530217b84c30216b87503816b875c8016530fb1816e95302181753021853d17f4d530218175302d916530218d91753038181671d503808160953021860953021817095303808175b1d3020817530251d16530b0d081659a0208165a1d3020817530257d16530218a965304b0816ba50208166a30208166a530208174c3020816538802181753880380817530eb2081775021857502181675038081675880208175c80081575c80081649530381609495302179]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 472) (nx := stop_x_5) (dH stop_P 442 1754 [0xae3fe3aebeb71f1fe8fe1e8f1eaf0eeb71cef1acf5a4e554fe5eb1ebf001b9f1a5f44ebde7fe0c0c0e401edf0c0ce2fe1abfdd088fe071ccf3ad51e7f051cbf1aaf0aebebdadd0eda1e6fda0e00fe84fe7afe0a4eda9bdad1e5fda00fe1b8f1a4f0ad0de5feebeb1c9f3a3a011ebeb71c8f3a1ebeb40c0cebd1e4f0eeb4545deb66fe79fe552eebddad1c7f1bcf1b7f3a1a9f3a1a3f53fe0e0c0e40cd0ddfe1c6f1a8f58fe00e12d22001b6f3e21eeb1e2f2eb5a5a22d2eb20eeb1e7b1e2a1b1f1e21e7b5a5a25a5a2e20e5a1e1fe6fe5a5aebeb1aff3a3ada2a2a7b1e0fe5fe0dd6c6c1aef3aebeb7da0a0a22d25a22dd222e6c0e21a0f2277221daf203fe21e03fe1e22e03fe1b1f2ca2219fe19fe1e29cdd1c9f2212e2d203fe2207fe07fe1d9f21d3f22e4fee2fe0ffe0ffede2d2d2212e20ffe0ffeddddd0ffee3fe1ccfd1c8f19fe9cd07fe2e22e0ffe22110ffe0ffe2e20e0ffe9cdd0ffe1e2afe1c0f03fe03fe9c0e03fe9c9c03fe9c03fe19fed0ffed19fe19fed2e03fe1c7f0ffe0ffed19fe9c9cd19fe1bff0ffe03fedd0e0ffed03fe03fed2e0ffedcfe03fe03fe5efe9c9c1c3f03fe03fe1bdf1d1e2dd9c1e29c9cd2219fe19fe2e22e03fed19fe0e20e9c0e21e1dd7e20ffe0ffe2207fe07fe9c03fe03fedd52a2a01bcfda6a6a0d7007111baf1b9f0e2d1e21b6f03fe0e207fe07fe19ff2e2d9c9c3a03fe9c,0x6f4b0fedaddda208f207f4e0d8e01e8f44192f1e6fdadddda86fe52fecafe116f1e03a3add3a40e3aecfe0e4b20ff3a85fe3aea4e3a0e3b553ad50e43a0e42e6b20ef6ba3fe115f44d6b42e6bea41e6bd44554d0e42e1cd1e3ad40e3a0e43ad41e1c0e42e1cd4d44d4520df3a3a9efe2bd3a440e3a1e2b44205f4e2bedfe2bacfe63fe53fe5d5dddd204f6e01e7f5195f5d4feabfe57ffe9dfe53e0d0ada0a1e6fda0ada0ada8e043e0ebfed0ddfed05ffe5e4113becfeea205f2e0dd00d44d1e01e4f44190fd2e0aafecefe7efe9cfe6e01afe04eafe41fff41fef41fbf42e096fe3e42a2a2e0d0d184fd003bdeaead3b0cdeb2a2a442c2c184fdd58fe58fe5d0cd018df17e43e27e45e21f9f40e21e7a0e71e22e3a3e217e24b4bae0a4e2ae50020e3a1e29e0a5e4be2de4dae20eea3e25520eea1156b6b2e20e52ce5ae26e0a3e47a2e6b117eca7e0a2e10e3b2e7a1b1b0e41e11b1b0e4118e55e400ee7a2b2b8e0aae7a4e7e9fe1e9febeb6c6c1dcf3a0e20e51e3f5a1e21bbf1a7f4422001daf3e21eeb1e2f22a20eeb5ad22e6fe1e5a22ebeb0e5a4e2441e2001d9f3e21f7f1f5f0c8cfe1e4d071d7f3a1f3fe8fed88fe0d2a2a1d6f3aebd070c071d5f3a10c0cd4471f2fe7fe0c1d3febeb5a0c0e451eef071d1f3a3a0e0c5e520e52200e250e255d3fe0e51baf1a6f4455a5aebeb5a1f2f52e2ae4fecaeb5a02ad2a2,0xa444edaeffe2edad2a2a441e6b440e5a003e51e41e6b3e7d40a0a0e7218fda770ffe0ffe1e40e3a4eda217f2eda0e6a46b0e4d1e1b23af2e3a0e4216f0e43e6a11df441e1c440e3a005e544d47440e0a0e702e7d5e43a3a3e41e3a214f41e3ad1e6a7dfe3a213f22af0e6a7dfe0da0e6a1e40a0a441e0aeefe3e53af2feb0fe2b230fea210f0fef1e0ddadad3ada1e0da0ad0a0e767fe3a3a0a1e022cf1e01e3a2e0a4e0f3fe0e4d3a44f2fee8fe440a88fed773e022ff1e400d42e04230fe7fe4229f072e42a2a2e0dd22ef1e0d03a44d8e01afe3e0d3a3a41eef445228f2e0aefe3a3a2e500d40e01afe043e0a1e06e3a02e0a00229f55003e5d6fe0e5227f1edf1a1a1e020ffd5fe5d20ef7cfe5000ada0a050a020dfd561fe0adaedfe161f0d77160f0a0a88fe02e1ad02e0afbd0a0e2c20bf2c2cda2e0a1efbadfe0e0a3e03a44f1fe1e3aebfe2e00b3f3e01e9f440ad0a0a60fe0a0a87fe3a3a2e5a00a0a0e9b60fe0a0a209f2e9be5fe0a1e3a3e0a9a5a5a21bf3a3a2e40e04e43e0a3e4219f6b6e4188f6b6b0fbf11218f70e03fe7112e42e7b1e01e40e0a3e4215f0e3a1c1c3a5e4115e4214f3a8e413fe3a7bfe3a3a411213f3a13fe13fe7bfe43a113fe13fe0e3a0113e4eefe0a448e5d210f16efc3fe1001e41e0a5e00e0a2b2b44770e00e0a0e0d00e0a0e02e41e0a7e44e9b3e40a0a0e9b770e0f0feb1fe421,0x3e41e2a0e6b0e5a3e40e2a6e0a2a2a9c9c03e42e2a1e3a0e5a1e2a2e46e0a8e42ecb51fecaca2e3ad2acbcb51fe1ecbd073e40e2a4e0a00caca1f2f0e2a2e04e2a000e2a1e80e00e0a002e70077001e74e0240f23bf237f234f5eda000eda243f1a1a23ff236f223f1c1cd00ca0e1cd3a3ad0222fdd0a220f9b00fe0d0e9b241f9bd233f9bd2e9b21ff9b9b1eaf193fdada18fe18fe142f12af9b9b01a9bd235fd9b9b21efda3e0b2fe4f3fe1e42a1e41e01f1f41edfd1a1a2e44e55e01bdd3a3a0e4bf0fe4b4b6a6a166f3a001e3a1bb2fe3a3a4bb1fed3b21bf22bf1e4dada3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 := dS 1496 [0x52d430217b3d434b616e95943218175943251d16431a0382d874303d1a02d87fa431a2d867403d1a0267fa741a266741a038267431a02186431a0218174a81a02d8642d4302d8177403d0261742d431a026742d430262ad730e43021817e9432b21817432b251d167a402c9d167a4e1d020817431d0267d16431d02081612d8a302181778a4021867a8a40218177a81d4020817e93a30218173a30251d1673a0218573a021816530eed0a16e3d53021625d5307b16c3d530216895307b16590d303816530380a16530387b16e3e3038616539dd0616895b1d306177bd59a021659a0277d168ad59a0616572d9a0616572d306168959a0616895a1d3061726dba502168bdba50216ba562d0616ba502fd61689ba50616562d306166a3e82616896a3061660e6a30216f3e6a30216896a530617894c306165388020a176953880386530aed61689530eb6177590d021675027b167588038669975038169975880217757c02168b750381675a5d02166975c801675c80d81675c8880617756d5c801675c805fd166c75c8061775c809d0617995c80159975c80168b75c8016750bed6167c3e02616735e026167564d061677cd52616752ae26165c750386175c5c8061675ddd26167589e2616534dc80616753880386775020a165c830d8165c8388061756d5c830166c5c8306178b5c830165a8027b16095a802d86b85b1d30217,0x7488038208774e80218674e802181774e803808171b74020817743b0208174c80218164c803808164c8880208176c4c802081774c802186e94a8021817094a802186e97a402181712d7a40218177a40251d167a48802181771d402181640e430247d1742888020a1743880247d17740247d167402fed16e9428021817428021853d1720d40218160942802186094280218174280251d16482d0208164280257d164280218a9642804b0816e2d402081624d280208164288802181778402d80a17784021857840218160978402081778488020817784020a1652d784020a1773d78402081701d78402081701d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 472) (nx := stop_x_5) (dH stop_P 590 1124 [0x3e20fffae40e7a4e2ae53a3e40e2a4e0a1e41e6b1e725bf40a0a0e71e41e0a3e4773e4d74e43e0a3e423cf0e6bae51e41e0a3e40e703fe03fed07447700259f1e423af46e0a1e2a2e44e0a2e42e7b44d71e40e0a2e4770eac4e40e0a4e47b7b6e4239f0e1cae53e2115e43e23e42e13fe3a62fe3a5e40b7f0e42e7a0e20e13fe1e6a1e20e6a1e3a2e7a0e20e3a1ecb0e23eca1e13fe3a1b1b62fe03a3a0b7f700e42e544e5f1fe0e44e7a3e2b224e18e516ffd4e2a0e20e04e7b3e20e71e24e0a0e46e7af4fecaea35fe4e4f4fe1f7f4774e0f3fe41e0256f2a2ad253ff2fe0d88fe0e0a1f6f0a77168f0a1e0250f04e0a00caca1f5f2a2a2e402e2a254f00dd00e0a1f4f0a771e3a9b4e0a1e1a0e00e7b77440e7b3e01e41e0a1e01e40e0aea253f44770e40e0a0e00e0a01e71e4771e7b1e01e40e7b252f7070eac251f7443a44d3e0d3a3a41f3f440ad7fe3a3a0a77d422ff3e01afe2e0d001e1a02e3a02e0a22cf401afe1afe2e0a44770e00e0a2e00e0a0e0ae7a4e75e47a7a110e7a6e3a3e2113e4ae26e0a5e24226e0a3e2115e40c0c502a2a0217b758fe0c70e7b5503e756fe0e0a4e2acac222e75e7a2e14e3a3e41e03e40e0a4477ca230f2e2b2e0440e0a0e73e024ef1e4001e424ef73e06e5a22ef0e46e51e0d02e5a22df2e44e5a00d7701e5a4e23e9b0e7a0e2a0e29b9b3a3a2e4b0e7a10e24b4b1e3a4b4b3a,0x230f0dd330e0daddda331e070a70a3e30275f44274f44b3fed44d0d001e4333e04e422ff08a0e46e522efd22df1e02e30e422cf02e72e0330e4271f3033d338e4b334b4b0e3662a2a0e32e41eda31e0333e044f1fe9e0224f02e1a26bf267f26cf223f0e1cd0e1cd3266fd1a1ad222f1e026af269fd2e00fe221f01a4e0d3d2e4bf0fe1b0b8f00334b4b3265f4bb1fe003448edaeffe48a442e6b4e4219f48a0e48eda217f48a36b3e1b268f1e4d6e4216f40e8a0e41c1c6e4eefe5533d42e1b215f48a2e1c6e432e4eefe553264fb0fe020af02edaddda1e06e1a208f07e1a2e4263f4262f1e1a3e0265f44264f3e1a207f01a5e0decfed205f6e0ebfe01a6e0202f00deafeead1fffd3b5e43260f1e41e310e2122e30e4b331e23b3b121e3b5e31e42d30e4b1e32e4b0e32e4b774434b4b0e32e20e4b2e12e4b2042e2330e6330e632eda36e43eda3e432e493fe552e4dada4e450fe550a00a770abbbb1e72a000a0ebb6e0a6a25ff0e1c72ebb7eda2a2edadbbda1e01e7005ee73e05ebb07be071eda0e02e0ada25cf0a0eda226f5a0e00fed8fe1e0ada3e0a0e20e9b221eca9b9b22e9b2a2a9b5a79b25ef9b9b3e5a04e0a00a0a9bd1e0a1def0a3e3ad2e9b77000e20e01e2a001e2f220e2a2e27e0440e5a1e0e9fe4d4afe7700e5a9b9b225a4afe9b9be6fe23e5a]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 := dS 1034 [0x5e9a02616c5e9a02616472d0277d16dcd9a02616b5e304b6169ad4c306164c44d3061614e4c304b164c304bebe1626d462d0216bad5e02616badcd0261643e80380a171b43020a17433b020a1751e430266745e02616997488038279974e803817991b74021799743b021774c88803867994c803816994c8880217996c4c802177464d0386174c8028fd164c8020a161b4a802d86fa4a81a2d8609fa4a82d860970da802d86a3da830d0616a8d8e30d061671ea830d0616a868e30d0616fa432d88be17fa8b7421670d8b70216b84c304b16981bb843e827427e02181697d4302181743017d21817e94b8d021817f5e4302181743043d181643043d21817bbd4021816a8d3021816a7d30218160cd4302181720e43026fd1722d43038181722d09430218709430fb2187e909432186e90943218170943038218743d1d021817472d02081622d430218a97430fb218a97444d04b08164c304b0816ba402185462d020816e9438821817e9bb43218174302182ce1743e80fb1817e943e82181743e821853d175ad43021817430218cfd1743e8038181743e80251d1743e8218a961b43021861b43021817433b02181710d430218179810d432081722d7402186740fb2186e974021867429d0218612d74021867a6d40218622d74021817740fb21817e9740218177429d02181712d740218177a6d4021817740382186748802186,0x31e432616a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 472) (nx := stop_x_5) (dH stop_P 634 619 [0xf5fe4e8a040d253f252fd3e40e04e424ff551e40e04e424ef5a5a666e4b2e2331e4b12e4b0baf0baf2e13e4b4e30e227fe27fe3e4b111e27fe4b4b4e152aeb0e14e0c551eeb1e2ad1d4e11e0c115110e50e150e2a2e2c4e18e53e10b9fdb0e1511edb2e11edb55111edb2e11e50e1d152e12a2a52e23fe150e16e52e6dfe7e01e30e61e05e1a0e0a3e40e2a1e3a0e5a1e35e028af281f0e1c3280f3024bfb4fe30330a1e1b2e33e63d6ad1b1b3326ff306a24af7247f2e6a249f0e1c1e6d5e33e6326df0e6a247f1e6adada27ef27cf8eda00fe00fe6a27df6a6a00e627bf063d334b240f003271f326bf6a23ff1e3d33d3271f0e34bb2fe01b1b31e40e6b4e423cf556b286f436b6b283f285f3423bf0e41c1c4e4287f551e43a3a441e3ad3e54d4dde6a23af04ee7440e1c4e4239f55327af00e30e60283f3279f282f278f1e41b3277f0e1c3066276f31a1ad44275f0e1b36b0e4d1b1b2e36e46a6ad1b64e4b1e1b334274f4b4b1bb3fe6a0a0338eda33277f0a770a1e06eda279f3d30eda237f02e00fe1e00e3da3278f25ff236f341fe1e3d00277fdada0a770a0e30e5bd0dada333eda31edad00fe00fe70e00fe1e32e00fe0a1e27fe0e00fe000a00fe334e0a1e00fedada70a3edad334e0a027bf4e0234f00327af1e3663d770a3e1a7d2e00e4275f344b3fe00f3fe076fe7440a3e4d2e3600b3fe0ebbf2fe1ebb3e3,0xfee40e6b2e425bf4702ee42e544e53e4287f3a44ae50e21e52e21e13fe2e21e52e5a3e4259f48a8a30e43de434b4b1e57e40f4fef5fe44275f0274fb3fef5fe0e4]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5)))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 848 = stop_d_6.length := by decide +kernel
def stop_d_7_0 := dS 1503 [0x84854326175430386f97bc540261754302081f908694a43021774a4026174a4a8026174a4302081721d430261754302a2d17543038c91775402c917584302c9174302c91f9769684302176843038617684388261776840261776843026108684a80261768430208175968432617688a30261748c30261711d4302617685430208108684302c91743ec02617c0d3290261758432902610843290261f908684329026108cb5a4326174302cae6175a43021817985a4320817695a5302175a53038617985a5326175a75026175a5a8026175a53020817430f6d20817530f6d2617694306b2174306b38617fad43026174307ed261798436b26177406b26174a806b26174306b208175306b616f8306b26179843ac2617438dd02617431c026174ac02081653ac02617cb3943261799739402177394c80261087394dc26177a4e402617394dc326173943021817983943208177394020817987a3943261087a394020817398a3020817693953021739530386179839532617739502617395a80261739530208175839302617acd4302081769f8430217f84303861798f84326177f8402617f84a802617f843020817db4302617797403826108793092d2617793e1d02617795303861779750261779683026179879393261743d8d0261743d6d026179845d4326174338e0261743bdd02617b4e43026179878d432617d4e4302617,0x697540217754038617997540217754c80617796d50261746d750261778cd4026177434d026177543038610854c830617434d302617543006d6175cd430261754a8038617543021817543038081798543020810854388020810875402081749430216495430217543da061740dd302617c0d5302081753092d61653e1d0261759c02616539c026176958a3021758a3038617758a0261758aa80261758a302081766d53061681d5302617530ed02617695843021775840261775843026108584a802617584302081700d584302174843261648430261758484326175843b926175c584302610858543038675854302081]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 848) (nx := stop_x_6) (dH stop_P 187 3343 [0xfe445efb3c3c1e06fe336e53ebb0e5a882efb0ebb551ebb0e51ebb0e6a2e10e1a0e11e20e7b2e11efb0e24e7b001e24e1a63efb1116fe16fe0e2112e58e22e5a11e50e26e54e2a5afe8a8a1e2a220e2a333e11e2100ee21e95e130e0a775e22e0a0e1003e2001e2ae0a4e13e80e1661e51e20e51e11e1a11e50e24e5000e21ad06fe51a1ad6a0a80e5a1e86ffe5d4efb330e56a4452e6a2e53c3c4e5000e511551e16cd0e14e22e6c21e132e23ebb62e56a6efb2a4e56e11e25e11e7b1e22e7b3e6a60e40fe1116fe16fe0e2111e3c3e5a0e3c3e21e12e23e106cf3bfe0e1212213e21133be259fe224e10e0a14e230a0a000e0a13e28e0a4e11e51e11e50e3c41fe222e16620e0220e14e56ad06fe56a6ad6a0a55a1e3c2efb1e3a6efe665d0a0a5e6a4e511553e1d15dd0e11e200223321e1d4e23301e12443c84431447e27e403e52e21e11e21efc0e2fc21efc220022e04e20e1bfe5e22e5a80e5842e24e54e2001e26e0a83e24e1a0e03e21e03e0a1efa4e7a221e1efe0e7a1e50e1efe0e3a1efe3e3a2e23e8a0e10e21e2a8a33ce25e8a6e3be8a1e4a3303e522555e0b1e31e0cd224e30e34fe0e32e34fe441e7220e4a2e24e8a2e24efe337e2882211e306fe115e35a5a0050e0dfe3e32e0dfe7e12e20b3d0e306fe1158e37e50e4a773e5ae44e20e70e02e40e28e17e4221e41e13e44e8a00224e12e3b3e74e3b9e1,0x3e2004e0a4e16e50e12e51e11e1a74fe1e50e14e5000e21ad1b51a1ad3a3a80e5a880e51e6a0e5fffe442e6a92fe3e53e839fe2e5000e5663e360053e6332e60e3fc336efcfffe3e6a3e10e0afe5a5a0113ffe54e1992e10afedfcfc71102216e201ee11e0b1150fe1b112efb1e16e0b110e1b7e1552e15e52e1550e12e06febcfe1b1e16e1b01e1b5e06fe4e11b1b5e6553e16e53ffe54e18e693fe33113efeb9fe0e191fe8e19e69e175fe06ef3e15cfe1e16e306ee68e574fe5114e3c0e53d1b50e1b6653e3d5e351e5a2e301e592fe56a6a2e50e6ad2e7cd1b11d52e1bd9e9d0a11d50e7cd0e0a055051e909ee4a1b5a1b51b2e5ad2e9d4e54e94a1e1390fe1e68ffe38a8a30e172fece13e32e50e0dfe3e32e5bafe30e54e11e510e54e10b3d0e3d1150e39e0b0e5fefe34e54e744fe0e3c2e51e3d31b6652e3dde3d8e3d00ee739fe8e6a1a706fe5d3a3a1152e700e5d53e3a0e8d73e52e0a0e96e4a0e10e513e5a112e56e21e12ebb0a6ebb000a1ebb1a1a71fe6e370febb9e30e7b11212d5e20e70e22e1223e32e8a4e0a7e40e30e02e42208ee8a0e72e0a2e13e0a5e3bbbb0e6ad6a70febb332e8c5bfe1a0ebbd1a49fe6a6a0e1a1e6a5b5b1ebbd6ab6fe6a003cfe3e1a333e2a42fe0e8a0e6a5afe33ebb3bfe3bebb1e6a33dbb31ebb0e70a4ebb2e0abb000a2ebb2e356e342fe1e383d33d8afe8afe2efb2e8a,0x5fe6c2e22e15fe2e6c2a2ad226a6a1e277005e22e18fe9a20e18fed25a202e18fe22d251e20b23e18fe218fe18fe6bfe21e4a3e26bfe6bfe2a1e22a2e11e21e13e25e10e20e29fe004e26e29fe1114fe14fe0e10e28bfe96fe21e1213e21e10e7a01e24e10e2fcfe77fe21e1213e212e2111e24e10e20e47fe6e21e47fe0e10e202e20eecd47fe0a0a1227a7a31efe47fe95fe0a0a3a3a033006acb0a0a1227a7a34e1221e1efe0e10e29fe3e22e11e29fe0e10e22eec3e26adecd0e6ad55d29fe29feecec1e1efe5efe6a6aecec6a2e1efebffe665dfe4e6a0e54eec1e6a2e21e1efe0e0a1eec0e44e258e0a0e1efe4e10e204fed0a0a1ecb13e21e14e23e1dd0e20031e12e233012e21e1dd11e7a0031e159fe0e7a33003e21efe1efe55d6a55ecec0e1b3e20e5a2229fe29fe6a20e7a0e6a4a4a2e26a1e24e6a1e577003e20b3e30e03e53e34e53e300e51e3c0e54e70e4553e1a4e41e27fe4e427fe2e503e52a15fe1203d3033000a0a803553110e566bfe138804422cb6a6a550e0a1220eec0e08fe0e3a0e11e5222e55e202ee6ce533660e3d1e33e631ad1a1a0e5f5ebbb6fe3d376fe0033e1a73fe31e6a1e60e38a8a94fe6693fe0e38ffe3aebb2e11e1a6e250fe4e1b4e7b001e28e7b111b1b0e2112e5ae22e5a3ffe1e50e14e52e12fe4e2a94fe8a8a221e13efeb9fe1e172fe07ee213e23e0a1e12e0a75fe06ef1,0xe0cd2a8a8a0e42230c2a11df037bfe10330015fe2a8a8a44550c0c11550e11e0c3e10e20c0c221e1ffe5e2ac5fe222e12e0c3e215fed55d1ffe1ffe0e0c40e6c0c0c6c6ffe552e15fed15fed1e0c116f9dfec4fe0e3110f5dfe4e0c1e6c07ef07ef0e21e6c2e26c6c2a2a9cfe226a6a0e20e1ffe003e297fe23e1ffe1e6cd2e9c5e07fedd11d2afe0e9cd9c9c1e07fe5e9c2e07fe1e9c2e20e9cd9c9c1e07fe2afe2d2e23e11e9c0e07fe0e29cd211216e20e9c0e0220e10e20334e207fe07fe229cd21e9c5e2d9c29c9c21fe20e07fe2afe2afe7afe22afe07fe3e22e12dfe2dfe3e107afd4e13e26a6a223321e159fe0e233079f2dfe3e20b3d320a0a7515fe2a2a8a27a7a44554e5a1e26e52e25a5a6e2534fe556c55d15fe15fed6c6c99fe6a0c0c0e43e2dddd1e2d2d2dd22d1d2d2e2d21fe22c2fed2211d20e9fce211fbfb10e50e15e5a1e21e52e278fe2a4e5be2a223e14e2a3eac5e2ae70d05570e18fe440e52a6c55d18fe2e12e22e11e7b1e22e7b6c6c22e2a2e12e20e2a000a0a2a2a5e28e0a0e13e51e3c0e5220e2a0e0222e14e50ad0a52a1e51e3c56c5d0a0a002efb98fe334e52e10e2dd2115e7a0030e11e5332e2000e22e00e22e5a1a1e5a1e22e0a97fe0e25ffe0e21e2a2e8b1e24e0a220022e00e22e5a1a1e52e24e578fe22e5a8b8bae24e1a006e21e75e2ae0a22d20e5a21ffe1ffe15fe1e215fe1,0xfe333cfe4e0d1e03afe00e5a000e3c4451e084e3c58b3e5662e50e8b96fe0e58a8a94fe5afea0fe333bfed05000a0a88556d60efc58580fe377fe35dfe66500dd00d0e7440a3e70a0a0e83a3a0a11df660acbfe0a0a4e795fe330a0e02e7d08e71e06ad6ad1e0d3e0ae1a2e02e1a48fe4e1ad0ab6fe0a7dfeb6fe2efb6a6ab6feae050a002e1a51a51a3e3c51a2e579fe50fdf0e5bdfe6a6a5e0a9bfe1a1a6e04e22e00e21e5a2e216e54e20e75e50e20e08fe1e24e70e24e08fe222e0a2e08fe1e41a1a440e5a880e41e54e1ad0a0a2e1a12af55000e59ffe6a6a51e87ffe2e5000e55eba5e8b1e10e8b5a5a4423eba0e8bd0e0a05505211209ee4a4e2113e0afe5a5a002e20afedfcfc2112e214e227fe27fe8eba2e5a1e12e3a4423eba0efad0e7d55d51e3a5e4a0efa7e4a5e40efa001e700e5d51e3a2e41efad1e780e5881e3ace50e10e1a0e11efb2e23e7b1e11e24eba6e1a0e2a1105fe05fe12e54e2a1e52e21e54e21e11e23ebaae2a009e211e24eba8e0a2e14e84e2a1e52e21e54e20e11e53eba1adfb50e0a80e5a7e1a62fe3e5c8fe6a6a3e5662e55efe1e500e506ee2ad2a2a1e103ee4abe102e13e4a3e1550e2ad8a8a20e7a10e24e2a5a5a001e5772e2ae2a00e5d53e14e511550e12e5080f080f4e12e21e17cfe222e10e1ffe004e215fe15fe2e2a3e15fe118cfe8cfe2e13e20025e2a61fe222e13eba0,0x5e1228e15e27eac225e02a2a2e7b1100118e2a444e2111e24e11e052fe2a882112440d7440a770a0a0e73a3a0ac7fe660a77c1fe330a1e0a2fe08e781fe64fe8e0d2e0a7e8a2e73a3a0a14e8a0a0a3eac1e0d01e8a6e0a4e2acac2e20efa001e71e45e2001e28e0a4e2acac1e26e0a882e7d56fe20e05e2002e0a9e40e74eacd220e19e8a5e41eac0e73e41120e42e0a00a0a4e44e0a02a3afe0011210e402a002112443e8a45fe0ae8a2e73a3a52e74e8a1e53e71e57e420e43e18fe0e73e4112775e46e0a00a0a2e12e06e2a1e52e21e52e23e12e50e10e0c0e1221e0a4e1ffe1e75e12e0c3e2110014e06e2a1e52e21e54e23e12e50e0136f00fe00fe6a6a81fe64fe008c8c1e02e1a447efe1ad1ada0e1a00e1a0e5f1a49fe1e011ef6660fe7dfeb6fe9bfedddd0e00fec]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 1482 [0xc9175302c91a97538802c9177502c916585302c9175302c91f976968530217685302d81768530386170968532617685388261776850261776853026108685a802617b86853021768530208176852830617596853261768532b26176858302617684a3026176819302166819530217685302c91758c30261711d530261753d7e02617695b5302175b5302d8175b53038617985b5326175b75026175b5a8026175bb85302175b530208175b5283061753023d26175ca0261653ca0261769530aa217530aa2d817530aa38617530b4d26175388aa2617750aa26175a80aa2617b8530aa217530aa2081752830aa61772e53026175953aa261719530aa217530aa2c91769f8530217f85302d817f85303861798f8532617f853261a977f8502617f85a802617b8f8530217f853020817f85283061758f830261719f830216db530261753c5d0261760d5302d81760d5303861760d750261760d30261f9760d6830261753d6d0261753b7e02617532902d81753290386179853290261085329880261085c530261753ec0261793d5329021753fdd29061761e53026175378e02617752902617528290616595290261758532902610863d329026173290261f9753290261f90819532902176832902617685329026108f83290261790d430216590d4302176954303817c2d530386174a530386175430b0d617549a02617a1d4302617,0x53b926165853b926175c58530261085328e0261763db853021763d5302081763d5283061753fc261653fc0261753a4d26165c1d0261653c1d02617530386f965313d02617bc502616bc5302617b853021f975302081f975283061f97694a5302174a5302d81774a5026174a5a802617b84a5302174a530208174a5283061721d53026175319d02617195303816091953021798195302171953021a97195388021771950216719530217195302102d7195a802161952830165919530217195302b21719585302171953021f9750c30216532a02165302a2d1653038c916095302c917985302]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 848) (nx := stop_x_6) (dH stop_P 321 4477 [0xc70cd72e0caafe0c0e3a4470eac3a0e0a57700e79a778872e0cd3a3a0e93e0a2cd06fe5779a9a50e00e500e58b55211287fe86fe4e5d3fe5522e500e5442e5144f1e502e50572a2a52e09a9a3e3a0e054fe0771e5d1fe773a4e5d771e0d0fe771e0771159a77004e3ad551e0704e3a000e514bf553a3a05e53e22e7acac1e21e70e9a20e00e22e0a7e29a3a3a0e02e51e204ee5070d7177dd7fa777e0fafa2e3a4470eac3a3a0e00e7d02e3a4a7e0a1e0d3a3ad3ad1e0d757d5d3e03e3adce0d00a9fe5a7fe5a6fe2e0142f3a3a54e05e23e3a2e20eac53fe21e0a0e2d02e295e0a0e56c15fe0cfe6cd0708d3a0c0c44223e42e51555e40e24e4dd2e501e54e4881e4d0e4d41e9b0e45d0e9b11d9e41e2070557110e52a9b9b170d5a5fe9b20572252e09a9a3e3a0e0d0771e5d773a5e7b77e0d1e0adb3aecd3ad553ad04fe3e3a993e3a4eecd3e3a441e500990eec3a3a04fedbdb955d23adb0e4a0eec08fe08fe7a7a7b0a06fe5d3a3a57c3e0a991e3a3e52e3a441e53a4e5ce66e07e63e02e60e1a01ee2a9e00e20e02e2a1efb1e21e7b22fbfb7e2a2e28e00e10e04e1443e20e0225e13e26e00e2a7e46e23e5a1e26e52205fe05fe22e54e20eba0e20cfe220e8b005a5a0e2a1e24e52e12e56e2a1e52e21e52e21e12e23e11e77e2a222e12e0a4e2a2eac2e14e0a2e120e2aa1fe21e11e25e2a0e0225e19c22033003eba,0xa5e2dbfe1e0a16e2fa0a0a000e0a113e2ae0a4e23e50e7adafe23fe1e51e20e5176f22baba0e28c8c22e23fe11224e506fe5dd0a0e5dcfe1e53a3a0e5175f2a2a50ecbec4e523fe1e0a7c7c0e5a2e7c00e5a0adfb50a0add0a51e0a185f55181f5d4efb6a6a0e5174f445d0a0a000e0a0e6aec4e57b5add0a0e5d0a0ad2e5180f5d9fe2e5a3a3a4e5955172f44525fe5a5a000e5a14fe500e5170f55000e592e51e2d251e2dd085fd1e214e27c7c0e212299220a0e21e4dfed52d2d221e4dfed0a22d54dfe4dfe55d50e3a2e20ecb04fe3e4adde7cd0a0a4a7c7c1e2d253e2d25dddd1e213e200229a9a220021e107fe4e27701e2ac706fe5d3a3a1159a77001e700e5993e3a2e5d577ce5000e22e01e2d1e5a0e3a4e29a0e7d0e71a1a1e22e0a220024e516df3e285222e516cf22baba0e28b5a5a2e08550eba2e22e54e2001e26e0a16af3e2fa772e0881e22e0ababa0e74e2881e4d440e2005e43e28a8a424e7a223eec0e7a2e50e204fe3a3a0edb3e3a4e2d252e200229a9a22e0c0e1ffed22990e2d24e0c23e0c3e27220e4a4e24e7a2e24edb2e28e3adbdb6e20e0d7fe711d5fe9a0e7d0e72e09a9a3e3a2e0acfe02e3a4477d0a0a773a4e0a0d00aefe1158b8b50e00e5d0e58b552112adfe1e51e022e5d2fe42e585582fe4e52a1dfe1dfe112d4fe2a4fe70506fe06fe77557440afe2cfe2cfe12112abfe22cffe5da,0x2e3a00e51a1f55000e544fe2e51e1d11e5a00eca9a0eca00113ffe54e1993ecaddd1aaf17110101e216e2d0ecad7d1b11d52e1bd9e9d711d5d77d0e71a2f55d51e97e4a1e98e4aac706fe5d3a3a1159a77001e700e544fe53e3a115d0e7d1e7d0e5d51e3a2e50e98e53e11e1b0e11e27e22fe5e24e22fe22aeca0020e12e29e3ad3a214e2111b1b6eca440e2552ecae0fe08fe08fe21122ae7a8eca0026eca19bfd198f2112e214e25e155d2ecadffe08cf197f20e7a12e2aeca0020e12e215e28e3a5e15e22fe0e11e27e08fe7a7a22fe22fe4e208fe08fe3eca1e08fecaca550e3a5e08fe1ecbec0e3a522fe7e3a22fe6ad1bd0e6a44d6e1bd550e3a08fe1e3adefe5e08fed1e6aec0e6a5089f3a3a44d2e3ad0e3a0e08fed5e3ad8e08fe3a089f3a14fe0e3a508fe3a113e24e3aacac5e22e78820e02e24e0a4e23e08fe2e0a14e2d51e22e0a4e7a0020e7a2e24e3a0ecb04fe4e26e3a6a6a5e24e1b0e20e5a2e23a3a089f089f26a6a220e7a0ecb9e20e23fe2fbfb1e20e7b1e211221e7b1e24e7bd22e23fed2efb2e20e7a1e0a227c2e5a1e20e0a1e21e7cd5a5a0ecb224e0a22fbfb0e27a7a2e5183f1e217ff2e5a3e20e5177f22baba0e28b5a5a000e5a0e10eba0e24e53e218ef18bf043fddfe22affe21fe2221fe21fe22a4fe3e21122171fde207fede218df18af088f186fd3e217df3a220ecb3a3ad3e20e11e3,0x6f1d3fe2fe3a1c8fdb3a3a53a50eec142fecec9ec91c3f441bff0edb0e0a5eec3a3a2e22eec221ccf0a0a0edb0e253fe0a0a0e44e2d58e0a0eec5e7ad50e7a3e0a7a7a1cbf0a0a0edb4e0a111e5111e2d208ff0e7a0e2dd08ffd22e7a04fe04fe0e212e23a3e7a1e2baba224e7a0e2dd08efd20e7a04fe04fe0e212e23a3a0e7a2e21e2ffed2ffed0e2d23e2ffed3a22ddb1e2ffeddbd3a3ad3a3ad01ee04fed3a3a1e23e2ffe4a4a7a7a3a3a23e04fe2e7a0e22ffed22e7acb1e20e4adb3a3a221e04feddbdb2e7a001e5770e21e04fe3e20e5a223edb0e7a1e04fe4a4a1e2dbdb1e24edb0e20edb8e2dddd0e2002a2a0052e2772e7a18e2dddd2211e7a009a9a01107fe0e7a770e25e7a6edb884e7a6e3aacac4e0a3e17b7b16e250fe1e1b00e7b1affac2e25e7b06a6ad0e6a7eca3e0ad0e5a6e29a0e0ad0a0a0e7c0e100e0a1aef2e0a111b1b0e2112e57e21b3f11baba0e18b5a5a000e5a3ffe550eba1e100e51acf2e54eca1b8fb9fe1b6f223e13efeb9fe0e11abf1a5fae2e1fe115e213e23e0a2e1fa0a0a000e0a75fe06ef2e21aaf0e0ad0e0a4e16e50e12e51e18ccaca000eca74fe50e100e5d2e52eca0e50ecb50eca4e0a1eca7c7c0e3a00e51a4f2e59a0a0a001e0ad1b50a0ad3a3a51e0a1b5f0e51e6a0e51b2f445d0a0a000e0a92fe1e1b00e51a3f2e57b5ad3a3a0e5d0a0ad4e53a4e51b0f44525fe5a5a0,0xe1b0e20a0a2e7a5e20e1dfe226b6b1dfe098f098f27a0e2a2e2d0a22e1dfed520e01e20022d0a4e21dfe1dfe1e6ad6a6a2201e1bd1b1b4e22e1bd20a22020223a3a33fe33fe26ad1e24a220e2aae24e2cfe1e22b2b2cfe095f095f27a7a00e0afe1e24a22d0e21e0d2e0d2e01e24e02e23efa1e24e0d0d2e027a7a2e0a22d20eebd252ebeb15fe1ffe1ffe1e20e6c2e22e15fe9a9a2200220e6cd0e2d1e20a0a01e22e9b9a20e9bd23e9b1a20e9bd251e2d23e9b22e9b3e20e2a0e29b9b2e7a221edb0e7a12e2dbdb1e20edb0e20edb1e22edbd24edb2e7a0e204fed093f1e1f20e7a04fe04fe22cbcb2e23a3a1e23e04fe110e7a772e2ecec0e7a0e288fe1e7fecec27a1d9f1e21d2fca228bfe8bfe5e282fe2e7a005a5a441e527a6e21ebf1e6f092f1e0f221d1f3a220ecb3a3a4e2992e218ff224e7a0e21eaf1e5f091fe6fe20e7ae4feca22fcfefcfe3e2cffe2e2baba1e24e7a0e2e3fe3a2247fe47fe7e7a0020efdfe2e2ececdddfdfe0a0a3a227a7a2ec1e9f1e4ffdfe1def0a0a0e3a077dbdb04fedec0a0a3a227a7a24e7a223eec0e7a1cefca20edb2e2ecec1e24edb0e20eec0e2ecddd55d2eec1d8f1d5f0ecb53a53a3a1c6f2a2a1c2f0eec0e51eec3a3adb04fe0edb0e04fe5edbdecddbdbdd55d2edbe5fe1eec1d7f1d4fddbddbdb0e6a56a53a3a1c5f441c1f4edb0e51eec6a6adbdddd0eecd1edbd4eec1d,0x7f27a2a0e2affe222e2a20ef20e2ad520e01e20022d73e29a0e2ad0e2a2202022d256e7a2d1e3a03a3a221e3ad1e24a221ecb17df22d1e2a9a0e2a2e3a6a6a5e20e09ef2e209ef226f27a7a02a2ae4fe5e24eca20df2cfe2cfe1e30fed30fe1e20e30fe2e20e7e3fe0e2dbfe2216faefa3e0d1e30fe1e3a3e0ad1efa0d0770e030fe30fe0e0f1fe02e3a773a3e7b2efa20af772e0d070e02e3a5e0aedfe771efa4e0d203e2fa770e24e0a00e2d1e79a0e2a2e0a1e0d01e21e0faae02e20e1a1cef0e2dafe23e0215fae8c6e03ad3add6e0d9e021ff5effe5e2fe1c8f3a3ad9fe50e0a6fe2e09a00213fae25fe209f025fe8e02e21e02e71ccf4e22e0a1e2d023e08e0a3e7a2e0d04e7a4e3a0e7d1e0a4a0a0a1cbf2e7a6e0a22d252209cfd1e22a2e21e6c1e2ad0e2d1e277022b0fe21e6c208f1e15fe3e6c222e57fe9a20e57fed251e2d27220202257fed3e22a1e2a5fe01e2a9a2a2a210f2e2a207f9b9bdfb22dd2e7afbfb2d7b22d2c2cdfbfbd2c27a7a20e9a1efb2ecaedfe7bd7b7bd22d220e2a1caf0e2179f1e7b2c2c7b7b07b7b1e0d03ad3ad1e0d7da7dda0e00e1a1e3ad7e0d4e00e9ad5d50e71c9f1c7f3a3a178f56e0d0fe6e0ecfe2e02e7a27a21e01fdf04ee01f9f221f5f229a0a0a9a0a0a0e1a0e22e0a1e0d5e01e20e05a5a27a21fcf04ee0e9fe221f4f221e8b551a51e22e57e23a3a09af09af0ecb1e26,0x7d0e5d51e3ace54eba0efe40e5a7eca4423eba24df9b9b24af9b2e52112ba0cfe2b1fe5a5a1f4f2e5a1e25516df2d2fe55ceca0022eca249fd246f2112e215e2a8fe9eba0e9b7eca442e221bf0a0a1f3f0a1e71e22eba77d77d7d44d41e3a2e0a5e424cf0e7248f1e7d0e4245f43e3a9b9b1e0a0e44e9b9a770e18fe0e02e3a4e0a552e9b81e4d441ecad2a1e9b4e46c0e2a52a2a4e9b9a1e2a0e9b2a2a9b552e9bd49b442e9b81e4d40e9b3a44dd41e9b0e42e9b244f0e40c0e45d9b2a2a44552e9b25fe47443a44dd41e9b3e4d9b9bd41e9b6e40c0e45effe1e9ba7fe441410e20e2c0e2fbfb2e2111e21e7b1e22e7bd22e2c9a2e7b1e21e0a3e2d0e5a2e20e8b000a0a0e2a1e24e0a7e212e2fa0a0a000a0a0e2a5e28e0a2e23e51e7a1e5220e5228c8c21e2c0e2a1e24e506fe50a1e52a2a0e51d5f56c50e2a23cf3a3a4e52c4e0a0e8b2e2c0adfb50e0a2e2cb2fe0e5442e51d4f50c5d0a0a2e2c62fe5523bf3a3a4e57b0a0a0e5d0a0ad3e5440e51d3f2e50c525fe0a0a2e2c239f3a3a51e2c238f552e2c51fe2e54e7a0e2dddd20e7a15e7a005a5a001e5772e27b706fe570e2c9a777e2c51fe53e3a2e5d52e3a441e53a4e50e02e7a27a222ff22cf22228f550550027a7a0220f22b1fe220e2a0e8b1d2f0e217ff2e5218fde8b20ff8b1e05e23a3a2a2a1d1f2e20e3a6a6a0e2004e3a4a0e2d23e3a4e7a0e209ff22,0xd0ecad3a1e2dfed2e2dfede9d3a11d24fed3a3ad3a3a1e2dfed2dfe3e91e2f0fe3a21f6f6a26e924fe3a3a2e2d22dfe3e2dd2dfed5e213e2d6a22d3a21e2dfe1e107fe0e23a3a24fe11dd7b70c7d3a224515fe6c6c0c27a442e25eeb9a772e0c884e23e70e2acac6e24e42e50e44e0a2a2a8b55265f0eca25ef0eca00e5f4fe2e59a2a2a000e2a1e40a0a441e0a266f0e44e51e4d0a0a000e0a12af55264f261f5525df3a5500e5256f2e53e4d0a5e48e51554425fe0a0a000e0a262f25ff5525bf3a5500e5254f55000e563fe2e58eba1e5a7eca4423ebad0a0ad0e0ad55d52112ba7e4a2a2a6e4a65fe55aeca4426eca0022ecaddd21122112e217e283fe8eba2e5a9e93ebad0a0ad0e0ad55d51e96e4a2a2a7e4a8eba1e5a7eca4423ebad77d0e7255f55d51e3a6e4a777e4a4e48c8c77001e700e563fe51e3a2e4d0e7d1e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 1453 [0x3861771d5303861753038a9d61753038f5d6176909530217095302d817095303861753c6d026175b1d302617530b0d61659a02616539a026175a1d3026175304b616ba502616ba53026176a3026166a53026174c3026166953880217538802d8175388038617530ced2617530eb2617697502167502d81675038616097502617758802617997502168b75021675c8061675dc02617cad750261775059d2617f0d750261778cd5026175c75026177534d0261755d750261775302d817753038617753880261088b75302175c83061675c8306175dc302617534d30261753006d616534ed026175cd53026175a802d8165a8038616095a8026175a88802617b8530381609b853021798b8530217b853021a97b853880217b875021653021816530380816095302081798530208175302081a975388020817750208164953021652830d816095283061798528306175283061a975283880617752806165280081578530616595302d817595303861798595326175953261a97597502617531a02617f0d530261753da06165953da061750dd3026175302b2d8175302b38617530e5d261753040d61698532b26177502b26172cd53026176958530217585302d817585303866585303861775850261775853026108585a802617b8585302175853020817585283061700d5853021791d58530217485326164853026175848532617,0x7a43e1d02610843e1d0227d610836d49c0261749ce80261749c0267d167ad49c02617431d9c02617431d30261749c0208169978a40217796d8a026178a4302181778a40208177a8a402081766d4302081781d43e8261781d430208177a81d4302610881d430227d61085981d432617446e30261743edd026173a9a026166973a02169973a021673adc026173adc3026173a3021816983a30208173a38802081773a02081698593a326173a31a02617590d3021653020a1653027b1669530381653038d816b7d53038617cb530386175303837d617533b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 848) (nx := stop_x_6) (dH stop_P 633 4132 [0xbebf5fe5a5a2e0cfe27ef22270f0e226af250ebad2eb22d25a0c0c1e22a9f22a5f222a3f252a1f29df0c0c1eba3e20eba3e200228b8b223e0cfe28cf0e2276f1e2aefe20e41e2d28cfe3e213e20022fafa21eba1e128bf0e2275f2e20c0cddd8cfe0e4227d0c2a0f29cf8cfe297f070128af3a077ebeb6cd0c44550c0c1e2d250e23e0c3e7aebeb0e20c0c222eeb8c8c21eba1e1b4fe0e2274f0e20e0c0e40c0cdd5d0e0c2a52a52a2a1d8fdcfe551e6c1e2a288f281f27df3ab3fe3a26ff1c2f0e0c0e4eb6c0eeb6c6c0eeb3e6c15fed0c0cdd0eebd2eeb296f0c0c4545d15fe6c6c1d7f181f552e15fed15fed2e0c0e6c287f280f27cf3a272f3a26ef1c1f0e0c0e41ffedd0e0cd1ffe1ffed2e0c454521ff1ffe1d6f180f0ca9fe6c6c552e1ffe25fe25fe291f286f27ff27bf3a271f3a26df1bff0aafe7269f2e0c6c0c6c1e0c4422d2eb20eeb1e26c2e22eeb0e6c27af0e226cf0e21eeb221f9f22eebd215fe0e6c22d25a220a3fd1e22a2e21e6c1e2a279f0e226bf1e277eb22b0fe21e6cdd26c0e15fed19fe22d9c1e07fed2e07fedd22d0ffed9c19fed19fe9c1e07fed07fe1e221ef9c21f7f19fe1e9c0ffe2151f2e2d9c2d19fe2d2e07fe0ffe2d2e26e7a19fe19fe20e07fe0e2dd07fed27a7a0e216e29a9a20e0220e10e01e20776e2d207fe22dd07fed3e29c7e2d19fe22d9c22e07fe9c9c22268f20ffe22922,0xd44aafe7d0a0a1e0d0dddd1e02c6f9e0296f266f244fb2fed2e0e5fe1b5fdefe185f5e0d0d44d1e0ab9e0d5e0295f4423df224f2e01dcf1b4f195f184f0e084fe6e0d04d4d0eab1e0446cd14d000e21e3a3e02e0a02e22bef220eba3e72bbf023e04e0a22001e424e0de21e02b6f522d4220e02e27e426b6b4e22baf40e21e7a4e43e21e6b8e2005e4d3e214e22b9f40e21e7a4e2001e25e3a0e0a2bdf1e23e72b5f023e04e0ababa0e722d276e20072e3b2b6f5203e2d24e3b0e13e3b1e2100ee24e3aacac3e22e7d520e00e24e0a1e0d3a3ad2d221e0dd22d55e0d04ee01e2223f2e01dbf22194f220e78550e0153f005e25e3a9e25e04e0a2e22e08fe0e21e0a1e70e02e23e0a22fe22fe222e0a9eca2e0f6fe06eca6e3a0e0a04e0a11006ecad4112b1f510e41e12e00e20e09e7a3e16e2b2b1f54e12e968fe14eea13eea0e7a2b2b4e7a1e0d0d1b11d52e1b2b0f9e92aef04ee01e7a222f2e03e91daf1e92e55e1d413e4227a6b6b8e7a002e7a5e1d116e0d03e7a005e7a2e7ba7e3a2e7a2eec1e7a221f0e0a0e71e3a1e7a1e0a9e93e0a222abf2eb20eeb1e212e21eba1e128ef0e2278f0e21eeb0e22eeb293f22a6c6c5eeb222aaf25a226cd0a4f298f3e228ff6c213e20eeb5e6c1e128df0e2277f1e2770e42e5aebeb5a5a27a22a2febeb29efeb2e527a7a2220f5a5ae9fe0e5ababad551d9f0e2183f1e522294fe,0xf7fe4e08c9e02cff4e029ff44240f29afdadddda0e1a1e8f1b9f19df18cf5e0d7e02fef442f0f1e054452ecf5e0d9e029ef29df524af452e8f2e08558551e7f5e0fe2e53a3add1b1bd3a3a41e3a3b1e3a2cef3b3b2e7f0e6a1e6f3aea5e1b3e3a553ad51e41dfe1dfe43a2e42e6b2cdf1e42e6f1dfe2a2a1b8f18bf44d1dfe42e1dfed442e1dfeea41e6bd44554d541dfe1dfe1e3ad1e3ad43a01e4d1e41e3a0e40e1bd1e401e41e3a2ccf1e4d4d44d452e5f1e6a18af2bdead2b2b3a440e3a5e2b442ebf2e2b2cbf3eea2e4f2b6a6a1e5fdffe1c1f5d52e0dd3e0d4e03a44d5e029cf440a2e3f2e00e81e4f3a3a0a5e00efad0d2e01e3a2e0a1e0d0dddd1e0d7e02caf4e029bf5247f50e1a1e3f1e2f5199f189f53e0d0ada0a29afda0e01a1afbfbda0ada9e03a442d6f1e3a2d4f6e0d25fe4e02c9f01ee0298f440a0e25fed0a0a1e1f3a3a0a0e0acfe2e09a0009af3a41e3a0e3b2cef3a3a2c8f2e3b3a09af1e0f3a3b3a11ea4e3a4e3b553ad50e43a3e42cdf1dfe8e4227f6b1b6fddfe4d4fe114425fe25fe42e6bea41e6bd442e6bd44554d5442e33fe25fe433fe33fe0e3a0e43ad41e33fe3e42ccf1e3ad41e33fe7e4d4d44d453a33fe3a186f43a112bd3a440e3a1e2b442d3f0eea2cbf3e2b2c7f6eea226f2be6fe197f1bff5d5eaabfe111e0d3a3a44d1e0abce0297f440af1fe2e01def3a3a0a0e0fa9e0d2e3a0,0x22cf01442adfe5e08b8b42e01e4111e2aefe42deaca2ebf35fe2d3f2112b2bca319fea443b3beaea2e40e02e1afe2d2f01e3a001e0a0e0316f440e02e3a4e0a000e7d1e0a4e0d3a3a44d1e0ab6e02eafbe0d2e0d3a3a51e01eab2a4f44522bf2e01edf3a3a50e085fe000e78552e40e0309f0e02e9f3e3a1e4000e41eab5e0a4e0d5e3a002e0a7e44e3a2e49a3a3a6e6b1e3ababa1e3a6b6b6e27e42d0f40a0a0e44e9b9a0a0a0e7001e4110a0aba3e40a0a9b9b4e0a2eba7e07eca442ba03ee02e222af1e00e70eba1e22e54e17e2b2e28e3a2b2b9e22e0c0e2ebeb221e0a5eeb9a0a0a1eba0e12e23e0a003eba2e0314f0eba3eca1e0ba02ee02e20e8cd2e8c1e23e02eba4e07eca442ba03ee02a3f2eba228f1e00e2a0eba2e23e011d6eca3e3b1e7a4b4b0e23b3b114e4b0e10e3b2e7a7e14e2b1e27eea222b2b4e2eaea0e02eca44530afce02a2f2a1f524df450e2a0e8b88fecaca52e01e8b9e01e8b1e05eca1e0dfe1ebfcaca3e3a4bcaca0e3b3e3a553ad2e3a1eca7e42a2aca18ef440e6b2a2a6b44d440e01eca1e6bd44554d59a2a2a2e6b442e1cd445eca44d41e1c5e4d4d44d450ecb18df2e1c9a0e2a3e3a1c5eca1eea0eca3eea0efc1eafca1c2fcaca5caca4e2bcaca2b1e0d01eca1e02a0f440a0e81e9f3a3a0a0e0d1e01e3a2e0a0002eefa2e04efa4e0302f2e0d0300f2fff42f7f42f1fdaddda1e02eef,0xaeca0024eca2effd2d5f2112e21fefca213e267fe7eba0e02e20e11e20e0331f0e00e4112e7bbaae0d00fa4e03eba1e28fe6eca0e28fe2e20efad2efa1e22e01efa330f1e28fe1e3a2e0a3eba0044002a1eba337f3eca4422a9f2eba22ff2a01fcf00e2a0eba2e20044336f00333f2a00abab0e41122321f48e211e23e3a4eca2003e7a2e3a1e1d135fe7eca0e35fe2e214e2eaea335fca32ff35fe0e41121e0d03a44d1e02a8f440a0e7e8fe3a3a0a0e032af0329f2e01e3a2e0a2eeff7fece0d000efa1e1afed41eca1e1afe2a7f440a0e7e7fe3a3a0a0e0328f1e1afe1e3a2e0a00cefad0a0a0e0d044d3a3a44d1e3a0eab0e0d70d07d3a3a42a6f440a22ef0a0a1faf0a0a1eef3a3a0a0e7fad40044d0d0e0d2e3a0044320f731df0a0a9e4fa3a3a0e02e42e215e28e3a224e7aacac1e7a6e3a68fe3ecad0a8f10e00e14e0a6e100e3afafa6e41e7a11d1e7ad2e7a8e3a4e2acac1e25e3a0e0a2bdf22e7d32fe20e00e24e0a5e272e2fa0a0a000a0a1e7d0e2d3e28e0a7b758fed4470eac3a3a0c0e7d58fe1e3a2e0a87fe86fe7700e7fa77fafa70e077d0e3ad13e0a6e400e0afa0a0a0e7001e411240e0a1e71e4d2e44e0a4e2acac1e26e0a16af22fa77000e7cefe56fe1e22e0a002e40e01efa31bf0e72e28fe2d4f02e3a0a0a01e0a8e031af440e02e3a4e0a2e431cf0e40e030af0e02ecf00e400e40e021102a5f4,0xeba2e5a45e5a44554429e42acf42e52e1baba1e54e11e4b1e24e1b0e4b3e7a3e4b00eeca314f12e3a221223eca5a5a003e3a2e7a111b1b2e21eca2fef3b3b4e23eca5a5a0e01fe0e2122e7a4e29e4bd54e26e3aacacce2313f2fdfd2dff2e20071e92e2770e7a237f3a220ecb3e3a8eba1e5a6eca0ecc23eba312f6b6b2fbf6b550556b6b2112e2236f5a5a204f5a0e2a0eba1e22e59eba0e6b7eca4423ebad77d0e7d44d40e3a2e2235f0a0aebfe0a1e70e22e0a4e48c8c777e6bd51e3a2e4311f0e72faf1e7d0e42def45e3aacac6e0a4e7a0e2310f2f9fd2dcf21e7a0e8b20e021e2a0e03e207fe220772e214e28eba2e5a9e93eba30ff3a3a2f6f0e3a0551c1c0e92e2233f5a5a201f5a5a8e92e59eba1e1b8e92e2f3fe0a0aeafe0a0a4e92eba77d77d7d44d41e3a2e0a5e430ef0e72f5f1e7d0e42dbf43e3aacac1e0a0e44e1c9a77d440e02e3a4e0a9eba1e1b2eba6e9d23eba30df3a3a2f4f0e3ad442d9f42bff1e93e2d6a6ad2a5e9190f0e90e23a3a44e7a0e230cf2f3fd2d8f22e7af2fe2a221fff6a225e9190f2243a3a3e200229a9a24e90e2991e2770e48eba2e5a9e93eba30bf0a0a2f2f0e0ad552d7f51e96e4a2a2a7e4a1133cf12b3e10e2b1e25e2b5e26e2b22deca1e4cfe2ecad4cfe2d6f2110e214e2d1ecaeaea2e24eca0e01fe0e2337f131cf0eca2f0feaea211ae22e19e2bd56e16e3aacac4e0a,0x62fe54ebb2efb2ebb3e2c2e56e13e52e20e51100221e2a551e2a360f1e8ac8fe7e6a500556e8ad1227a7a15517a7a0014e8a25e8a53e0a4a4a222e10e55e2a2e18e53e14e2a9e0b6e51e151fe54e1be2a00ee106ee7ba09ee103e14e06e103eeac1e01ebb1e01e703e71e0ae735dff8fe00ee77e40e70e03e41445e11e7de44e10e76e6b771e11e44e18e06abbbb6a0ebbd6ada1e035dff8fe2e00e8c5e000ee1a07e1a1ebb2e45e6b2e2ad6a45e6b0ebb0e6b774e8a5ebb5e2b0ebb7e2b2e6a2e0dd7e01ebb5e01e82e04e86e700ae74e4116cfe1e4118e8a1e6b11e71e1778e4b1e1772e3b0e14e3b2e11e0356f01e21e0339fce09a0e2a9a2efb1eca3e0293f0e2242f20e1a1f2f0e2193f202ee0355f2e0d03a4433df1e3a1e031bf2e09a4e02e1f4e02adf440ad0a0ad8fe0a0a0e71f1f3a3a2e0a9b9b2200ad9b22354f2e5a2e7a27a5a5a9b9b2338f0a22315f9bd0a0ad8fe0e0ad9b9b2e0f5a27a7a228ff0e2241f23e9a21bdf21a0f20a0a16ff2168f0a0a002eba33cf11442bace02abf2eba110eba2e21e0ba02ee0d5e00e5a7eca4423eba0e8bd8b440440021102aaf1eba1e8bd1e8b0eba2e202d7fe0111b1b0e41e1ae54c4c3e5a116e54e417e49e22a0044221e42e27eca1e41e10e418e42e7ad1e7aba3e7a22eaea220e5101fe01fe3e5a1e204ee55e4301f0ae55e00e4114e5448e00e5442402ee5440e9b,0xd0e4110e27fe1002123e15e48e62e44a222e15e28e61e2ae57e5bde32e1a5e3365f00ee7128f6e7be4cafe52e8a0e37e0b0e54a552e75e4d36e40e37e0b2e5c9fe3e55e4364f36e40e37e0b0e54e763fe3e57e5bde32e8ae3d00ee77ffe6e82e2a0a2ebb000a1ebb2e8a4e7362f2a6e71e16e40e20efa9e8a1e6a362f8a8a3e2a361f2e8ad1a1a7efebbbb3e1a2a0060fe1ebb3e8a77d2a72e2a0abbbb3e72a000a3ebb2e1a8a8a5e7d0e7440e58586efb360f331e06fe55e2c2e2a1e2c2e8a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := dS 1588 [0x1742802081a9742888020817784302d81709784302610878438802610878402081652d78430217486e30261773d784302610801d7843026108b3d4302d81798b3d432617b3d43261a97b3d74026174357e0261701d430261742e430261759430382d8108cb59432617430299d61759430299d610859430b0d26108597403826108594a802d8179859b84321759430218179859432081769431a0217431a02d86431a02d817431a0382610898431a0267431a88026722e43026174303d1a026108fa431a2617741a0266741a02617b8431a0217431a0208174a81a026179859431a26759430aae26108f0d4303826108f0d4a8026174364d0261743da02d8179843da26179843da02610843da261a9743da8802610843dae8061742d430261742d43da02610843da02614ce084303d0261774da02617985943da261085942d43026108594303d02610843da1a02610843da02612ad0898f7d4326174387e02617989cd43261743025be1685d302d816785d02616bad4302617cb432b261743040d2d81743040d38617dad43026174309ed2617984340d2617740e5d26674040d2617fa42b26164302b21817430e5d2081798432b208174302fbe16431a026174339e026174302c9d16c0d7a402081732e430261743e8092d617e0e430261743092d208175943092d261084a3092d261736d43e1d26174319e0261743e1d020817,0x4304b20817ba402081624d3020816438802181743880382081080bd43020817433b880208108ead43020817bb4302181798bb43208174305ed2081743e802181743e803808179843e8208179843e8020810843e82081a9743e88802081081b43020817433b02081710d430208177402185740218167403820817748802081774e80208174c802081674c80208177430218674302181743021802d64a8021816094a80208174a8880208177a4020a167a4021816987a40208177a48802081771d4020816428020a16430247d164367e026174289a02617482d302617428304b617ba42802617e2d430261724d2830261742838802d8108742802d8177428880261088b7428021774020fd61742802181609428020817984280208]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 848) (nx := stop_x_6) (dH stop_P 871 2473 [0xbcf3e500e342e336ef115a8e38e02bbf3e5a1e4227e42baf40e25e43244230e6b0eea39e422be42b9f40e242118e26e36e52bd55442232fe2eea2b8fea2555e2b445eea55112552b7f0e6b03ea553024b5a4422ea4e5a1e3b0e4f9fe6e52b6f3e50340e332fe11d3e33e02b5f02e706e3242026b6b36cf36bf44eaea1c1c24320e1cd1443b3b30203305441c1c3b3bd13024e40e20e4337e21e6b20e30e5a3e28e4b3e30e3b0e32e3b1e72e24e8a21e8a6cfe2117e20aee60cee1a2e06e107ee60aee1a2e06e10dee66e03e103ee35e42b4f41ae64e6b1e17e410e41e11e50aee68e0f6fe3e5a0e11e5a7e1552e16e511550e12e3b2b2f1b1556e4b2e1b2e3b4e14e5a1e43e16e52b1f3e57e67e42b0f4ae11e30dee168fe12ee7be69e12aef03e18e30fee66e06e15e04e82e35b5b1e6d38c1e0660e3d3e30e62e00e32e01e71e65e2b3e64e34e2b32eea330eea1e74e42e6b30e41e6ad32e601e47e000ee30cee1a2e06e1a11e33e28e4b3e32e3b7e17e201ee6ae57e5b1efb2e60a0ada64451e5b0e8c4e1a367f04ee1a12bf8e1a440e73e06fe0e73e4d0a0a004efb366f330e50e7000e52e10e0dfe0e126e75a5a002ce15e25e11e21e3c4e5be4ae64e06fe2e15e44efb55445441e5a31e503e412af58b8b5e5205442447e22e40e51e11e53e100ee4118e27e61e25e3c6e5660e46e6a60053e6366f2efc0ebb9ffe5efc,0xb381f2c8f6a344220e3bea380f2c7f6a3440e3b222e0dd9e0d44d5e0ae82c6f0ce1a1afe3e04437df437cf1e80e45e02c5f01a4e43337bf1e1afe9e1ad0d0e0de43325e6b220e4111e44e23bd2c4f6a34110eead2c3f2bd4423b3b0021e3223e04e25e37e1a4e40e21e41e8a2e45e8a1e6b5e2d0e4003e482e8a0e21e41e8a1e20e01e22e31e24e04e21e35e26e4b4e25e3b7e21eea0e24e2b0e25efc2e10e3b0e12e25e4bce1442377f15a442ae40e24e41e6b1e46e1c11440e24e488442442c0f424425226b6beaea0e42372ff9fe44216e61e00e12e0b5fe226e63e03e16e46630e40e36e8a000e61e6b0e340e3d0e30e032e00e30e077371f370f30e5b338c3662e04e70e44e6b0e8a30e40e31e8ad35e41e6b5c3e24e4b4e0b9e12e2336e0b03ee324b4b376f375f08ee3b5fe6e72befae70e4b11377f119e35a5a005a0e5c6e3b5fe10e3be12e2d440e21e3b372f023323e33e12335e21e311e2ae33e15e25e3b3e5a0e20e3b7e5d23b3b436cf244374f50e2d20e35e4b373f22e3b114e3bae2de323b3bdd2e35e72bdf12ee70b0b3e33b11d15c5c8e3200f9fe0e5c6e13e21e36e162e34e3b3e31e3b1e35e3b1e769e3dd342e38e4b3e34e4b0e35e3b3e711d663e26e4b3e2331e3b2e10e3b3e0dfe33226cfe2330e16e24425450e1c44253b3b0eea4e11eea0e12eea224e2b0e23e10b3ea0e5a40e3ea0e3b8e38e52,0x337e03e34e1a2e000ee1a02ee33e01e32e5b0e01e30e5b3e00e32e1a000e7ae01e34e78e0be302fe06ee72e06e78e0fafe0e5b0e6d6da1e002fe02fe0060e002ee1a2e08e1a33d632e67e4b0ebb4e4b0e35e0dfe5e65e2b0e6ae2b3efc7e001ee35e72e02e707e306ee033433398f3d3da1e0744361f7d7da3e07335bfe1e0397f2e069e0441e33e4342fe40e33e4d346e6b3458850e32e6b3d0e341e35e2b44eaea8585ea35e2b1e0d2e0de31e76e02e77e07e3be0344395f1e31e037ff2e00aaf0e002ee1a2e1f07e1abe0344394f3d35a1e0393f0aee1a2e06e1a5e2ae35e3b2e22e40e04e40e37e0b2e42def42e75e438bf6b4e43346e6b22e6b112e42ddf42e8a3e4388f36e40e39e0b37af25113e52d7f3e53e40e37e0b0e42dbf41e72e1c00ee4387f5e1c2daf40e8a3e1c00ee36e8a3e4386f36e40e37e0b2e52d7f3e5d3d21102d6f001e41e3d303e30e02d4f06e1a4e4ea30b21102d3f2b1e42e30e02d2f01e74e40e0d030e0445e09e33e82d1f085e48e038ef38df4389f4385fdaddda1e0383f382f4e0d5e002ee1a2cff07e1a33dd340e3381f4e4b2cef3b0dfeea8e1b5e0dfe0e432e46e6b2cdf42e8ad6b46e6bea41e6bd4e8a442e1cd1e3d43e1cd1e1b0e40e1bd31e1c0e44e1c81e8ad1e8a2ccf40e8a2bd3440e35e2b44380f8e2b2cbfea2efc000e43e037ffd2e02c9f07e1a3e411228fe28fe6e8a3,0x2f6f53e6a2f2f552e3d5b32e5b0bee6a2f5f2e70ae3dae37e5bde32e5b5e3386f3de6a2f2f6e6a331e6d61e30e0bfe600fbfe663a9f633e6398f385f3660bb2f1f1ebb2b41e60eea3a8f3ea2f0f6e64e2b1e62e2b1e66e56641b443e60e0afcfc2efb662efc5efb2e60efc332e500660e3d303e30e64e01e6da3d303e32e6a2e65e40e36a6a3e43e61e55e2b5e63e38e2b1e6a0e03bef0d343bcf43dd30e03bbf3baf1b0e5b1bfbfedaddda33003a7f3a6f0e068e073b8f73cfe0d1e0440e51b1b66555b5b55003a5f002e51e46b6b41b443346e6b3b7f3bfe6e40e00e4331b1bd05eaea1e6b33e4d41c1c3e41e1b442e31c1c6e46a6a66b6b1b1b44eaea1b1bdd0e1b40e1b3a4f4e4b556e4b2e1b1e3b558852bd441b1b0e2b0e5443a3f2b2bae50ad1b50a0ad6a0a50a0a3e1b3c667e1b1e1efe55332e50d0d3d3d3003a7f7d7d35df7002eef81fe73370fe00e02fe39ef001e32e71e02e5b3aaf44d0d32e5b3a9f66d3d3003a6f72e5b362f2a2ad7df8fe700f7fe64fe1ebb2e02e02fe3a2f0e4397f1e32e700d40445e00e43a8f03a5f3443a3f002ecf03afe8440a1e0663a1f447e033d636d665e36003a3f0ebb2ebf2ebb2e33a0f4e300dd00d004330e0d66d3e31e080a80a02e304e31e0d2e0d2e0344dce01afe3e00e3d332e8a6e02eaf045fe3c3c332e500d403e41afe047e30e42e9f02e75e01e44e33e8a1e06e3,0x3e41e31e4be3444e3388f50e33e1c2e6a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 := dS 1546 [0x8302174dc38826174dc3e8261741dd302617d0e430261743e8006d61741e43026174329e02617cb4a802617c2d4a802617094a802d864a8d1d026174a8e802d8174a8e80386171b4a8026174a83b0261710d4a802617094a802e9d174a88802e9d17fa4a82d816fa4a81a2617f0dfa4a82617fa4a802d81709fa4a82617fa4a88826174a833d2d816fa433d261670da802d8160970da80261770da88802617a830d06154a8020a164a8c6d026178b74a802674a802d8674a88802678b74a802174dca802617fa432d816fa742616f0dfa432617fa4302d81709fa432617fa43882617fa74026174333d2d8167433d261670d302d8160970d30261770d3880261770d702616b8454d0216cbb8430217b843d1d0217b8430b0d217b849a0216b84304b16b84304b217b8ba40216b824d30216b84c8d0216b843e80381798b843e8217b843e821a971bb84302171bb843e802108b8433b0217b874038217b874e80217b874c8021774b5d02574b5d021622d43021817430fb2181711e43021817e94302181743021853d174329d0218174302180a1712d43021817a6d4302181743026fd16433ed020817454d020816ecd430208174303821817cb4302081771d403820817c2d430208170943021860943021817094303820810843d1d020817430251d16430b0d2081749a020816fcd43020817430257d16430218a964304b0816,0x6974e8021774e802d81774e80386171b7402617743b0261710d740261774049d261774e8049d26108997403821799748802179974e802178b740382178b74e802176974c8021774c802d81774c803861774c888026108756d4c8021774c8025fd176c74026176c74c8026108e1e7402617994c802169974c802178b74c802179971d4021674dc88261774dce82617741dd02617740bed261774099e261774e859d2617755e02616f0d74038261087464d0261746d740382610874d8d02617743880382608743e803861081b7430261087433b02610843049d2617746dd021674020a164c8302d8174c830386174c838802610856d4c8302176c43026176c4c830261088b4c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 848) (nx := stop_x_6) (dH stop_P 969 2480 [0x3d003c0fdada00d31e6d7738fe0e35b5b0e60e320fe03033d3d35e6da333c1f0e366d1e30331e63390f331a1e6ad0e6a306f6a6a1e30eda0e34eda20feda3b3f3adfdedad00fe00fe1a0e00fe02ee0be33e8c3e05e1a0eda1e6a3b2f3acf4e00fe39af1a1a363f2e00fe13bf0e7f4e1a0e00fe0013af00fe3338fe2e8c2e00fe1e6a3b1f3abf5eda2e00fedada1a3dfe774edad334e00febe02e6d6da1e03e5b6de02e8a1e00fe3e00ebb2e53e65538e2b0e68e2b3ebb7e5b5e3ae00e38e06e76e06e74e2a1e50e3c0ebb8e2c0ebb4e5001e4d4e0663cff443bef344fbfe3aaf1e462e0397f45e0302f0136f74460fe4e46e6b550e45e6b0e50e6b3344558851e45e00e455440e5301f3e52e03a1f550e01e42a9e42e0a2e3c335055332e51bd1bd3d9e3fafe2e338ef39e6a300f9e6a002ee30e1b663cff62e3d3e3fafe631e6338df2e6a2fff660e0bfe33cef003e32e6ad4333b2fef5eaea0e3b3d3b53341e1b0eea8e34b4bae57e5b1eda32e5b0e20feda3443bdf3e5b0e62e5b399f0e438cf4378f33368f32e8a1e00fe35ef2a442fcfccfe1e6a1e8a3e43e6b0e456b6beaea42e6b355e6b2fbf3e57e5bde32e5bae3d00ee72faf6e71e2a0e0a0e8a552e6a6efb0e6a4e57e5bde32e5bae338af3300ee6a2f8f6e6a320fe3e344d4d8e33bcf33c8f7e30e5b2e3389f3302ee6a2f7f8e6a7e5bde32e5b5e3d3de6ad6e6a,0x373f2e5c4e02e2111e5c0e21eea6e25e2b114e21e65c5c4e60e0221e01e10e02e28e33e0be11e3b4e26e4b11e34e21e14e2b221eea1e10eea7e20e12e21100112e5c6e03e21e319e37e08e107ee6ce0be12e06e10fee66e03e105ee38e01e11e8c1e01bfe0aee1a2e08e1a4e11e3b2e24e4b0e15e0dfe5e14e2b1e25eea4e22e1bfe6e01e1ce0d1e02e27fe3e86e08e800ee6ae72e07e2a08ee37e4550e47e61e45588504ee68e564e3be65e4312f54e2a3e6b00ee600ee7311f7e2a08ee300ee62e39ecbd7e2a03ee301ee67e42e2a30ff53e2a30bf52a2a8e31e6decb30ef3e2aae32e2a08ee300ee62e39ecb30bf7e2a03ee302ee6ae72e06e707ee60066556655e60060e566000e63e1f1e63e41e21fe6b6b4e40e02e636b6b4e43b1e67e42e21fe0e3552e60e3b661b1b554e3b0e61e3b558851e65d55660e1c0e60e54468e5663e2b3e47e60030af02e2a0e43e01e62e05e605e61e080a80a04e3008e33e42e30e4309f01e74e41e03e33e01e300ee02e1a4e02e35e1a4e0ae602ee2a2e02e1a8e03e66efa0e03d4f1eda3d3f3ccf3b6f3b0f1eda8e02eda333c0f1e0d1eda7713af00eda1e02eda3d2f3cbf03c3f3d3da3b5f3aff6eda6da5e0308f02e00fe1e3da2e38eda0bfe0bfe3eda336e00fe333d1f3d0f333c6fda33da3c5f3c2f3b4f3aef3339df63339df39bf391f379f369f35ff307f0e8f43fe1e20fe3e,0x16f3e5a00d330e01e13e40e25e44e16e2111e40e27e40e01e40e29e40e35e0b0e5116e57e4ae61e4ae25e11e24e52e11e3b2e2de31e1ae61e2ae5ae40e244ae61e42e2ae46e2a4e14e500ee3fafe32e4b3ebfae1314f3e13eaf1e1de3b5fe3e106ee600ee52e6bcbc2e60e03edf227e61e27e02e2001100110e5224e11e28e511d10e4b2e11e3b0e11e3b225e63ebc2e3b1e13e22e61e200ee54e13e51e22e130034e14e533fafe60b2e67e4b0ebb4e4b0e65e0dfe5e65e2b0e6ae2b3efc8e05c03ee1a9e03ecf2e5c0e6dfe21e0112e1a22d24b225e4b373f20e3b110e3b3e0dfe1e22e10e24eea221e30e25e2b114e2003ebf115c5c4e60e0220e01e11e03e1ab5fe226e63e05e1d0e64e3b1e21e16e4b0e13b3b4e21e14e2b221eea1e11eea3efc2e23e5c1109ee69e017e1a2e08e1a0fee66e08e15e04e88e03eaf2e1bfe1e8c1e01bfe09ee1a2e05e1a11d14b2e14e3b1e14e4b0e15e0dfe5e14e2b1e28eea3efc02e8c1e11e0d11d8c2e0d11dfa0fee01e61e31e00e360e002ee1a2e08e1a2e18e4b2e11e3b2e10e3b3e0dfe02ee08e1a7e30be302fe008ee302fe02fe00ee1a2e08e1a01ee303e35e2b112eea5e31eea3efc6e31eea111e01e31e03e4f300e33e1a0e03e3f01e71e02e34e1a5b5b30e01e16e43e34e65e6b0e21e12e45e8a8e05c06ee1a7e0375f221e32d34e013e1a2e5c4e05e1a00ee0d1e02e6cfe,0xa70a0e04e33a7f3a6f8e33e47e644333f42e2a5e405e6002e605e61e1afe70a70a04e3006e33e42e0b0e4331f01e8a7e42e01afe1afe0e0b3e03e41e30e03e30e4330f42e71e0be43f4f3e42eab24e8a3f3f06e4d1ea30b211032ff3f2f3e42e30e432ef44e8a0e03e40e01e35e40e32e0b0e432df02e8a1e06e43e20e32fe1e22e31e24e34e22e30b4432cf3f1f14e8a0e27e8a4e71e24e0a1e0d0344d7e00e3d332e8a2e032af0a2fe073371fe1e8a3a2f7e01afe3e03e42e30e4329f01e73e44e33e8a39ef401afe1afe0e33e42e30e4328f41e74e4ce05e31e72e02e71e07e3397f05ee01e4116e42e11e21e32e43e2116e40e0441e21e32e45e20e35e0b0e47e8abe69e1327f0a8f3e18e303ee6442e1325f4102ee43e10a8f441e15e4be607ee1325f3e103ee30e42372f3f0f0f9fe0e32fe0b332fed3340e30e32fef9fe7e377324f32fe2e758e32443c0e8a0e56fe5e8a6e32e8acefe56fe233001ee8a663a8feaea31cf0e2b44063a5f061e43b63a4f1b61e433eaea0e3b563a3f3032b2b6443b3beaea3e43e1c9e33e413e41e1b11e8a4a8a8aae603ee1a2e07e1a0aee302fe02fe32e5bde39e731bf2e707e33eefae3003e43eef3de03e30e44e731af3e5a5e43a1f07e43e024e53a0f32b2b1122319f9e42e30e54e7318f06e8ad330e03e20e32fe1eea1e27e2b0e20e32e239ff30b0b22317f19e42e30e44e73,0x3e25e10e03e23e0b336e0b5e6229e60e28fe3e26e31100bc2e144224e12e2003f7f61e4110acf0acf4e123b3b3f6f644225e608e20033e22e60e212e2553f5f60e43034e11e21e0a1e12e0a4e14e0a5e41e0b9e34411e8ad8a8a3e41e20303311e26e43f8f03f7f3443f5f00336f052fe7440a003f3f447e03aaf44e00e6d4e6003f5f0ebb335f1ebb2b2b3f2f4e33a9f66e30d4330e0d66d331e070]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 := dS 902 [0x430eed20a17a2e454d0216454d020ce164303820a1769cb430217cb4302d817cbb7d432617e5e3038261769433b0382108433b237d61769c2d4302174349e02617694a43038210821d4303826108cb094326176943d1d021743d1d02d81743d1d03861743c6d03826108439dd0261736d49a026177bd49a021649a0277d168ad49a02617472d9a0261732d49a02617472d3026178949a026179ad4304b617444d304b6174c304b6164c304b261726dba402168bdba40216ba462d02617ba4022fd61789ba402617462d3026178924d3026174388020a1769438803827cb438826174364d88026108430aed261712e38802617430d9e26179843c8d26174377e0261743e8020a176943e80381743e8038d817cb43e83861743e83837d61749ae802617691b4302171b4302d817981b4302671b438802671b43e803867981b43e82674ad1b43026743e80b0d617407ee80261743e803863ad713e4e80261736e3e80261769433b0217433b02d817cb433b26171b433b0267433b0263ad74303ae2617984307d26179843e807d261086910d43021710d430386179810d432617430f9e2617cb7402617743b03826108c2d740261774a40382610874d1d026177488038267]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 848) (nx := stop_x_6) (dH stop_P 1018 1060 [0xb05ee31e6decb348f3e2aae32e2a03ee33e40e37e0b0e4347f44e8ad3ce41e0b7e32e7d1e8a346f47be4345f479e40e38e0bd8a8a112e8a3e43c7f36e40e37e0b0e44e7344f3e59e433ef42e8a0e37e0b0e44a55110e51e65e36003fbf1e60e3395f1e3bb33df1ebb2e140e10e2b1b1b4e133cf2b17e2b3e16e45e21e12240eea2202ee68e533bf3e55e14e2b1e25eea2e202ee65e3c1e5a0e4a114e3c0e53e40e63e6b10e4ce10e38e4b4e30e63e4b4e17e50e03fdf334330e03fcf663fbf3e3003036e01e7c00bc2e144224e15e28e0112e5a226e60e20e6d111e42e22e50e10e24e45511552e41e15e28e62e25e312e21b1b4e1222e1b3ebc2e4b2e16e4b665a5a5e63edf14b6d0e10e25e604e23301e11b1b61b1b3e21b1b4e210e20e65e1b1e10e51b1b3e52e2113e1f1b1bce262e1b0e52e13faf223e10e5224e11e22e55e28e61e2ae50e150e20e1b1e40e60e1b5e23e16e1b3e26e35e28e61e2ce51e211e23e2b3e26e2b4e63e5a0e20e6d3034e5a0e255226e53e122551e1b1ebc1e1d1550e20e62e1b2b0e35e2b1e44e35e52eea334e59e430e4226e4303e11b1bae11e7b1e26e7b111b1b0e2110e53e11e24e21fe3b7fb9feb9fe0e10e39e20e16e2efe1e23e17e3c4e24e40e23e48e63e25e40acf112be45e2a4e14e0a2448cfe601101ee64e13e26e32e140e100e104e1337f35fe13f8f63f4f35feea35fe1e4,0xeda5e06e303e30e37fe5e035bf02e700ee6ae72e1afe7e2a03ee37e5b5e3ae00e33e06e76e06e71e45e00e43fdf3443fbf441e5a345e0355f02e8b7e48e11e43e24e6b668e40e2ae61e42e26e42e51e140af16e49e67e4ba3e50e41b1123e11b1bd10e54e42e54e49e11e41e24e7b2e21e15e2efe1e23e3c0e27e3c244eb1ebeb655223e14e40e20e40e20ebc2202ee13e4b3e26e0b09ee62e34e5a113b3b110e5228e12e52330e3b20b340e3ea0e3b8e38e5352f3e53e15e48e62e4d222e100ee600ee7350f7e2a03ee37e5bde32e5b5e3407f00ee734ff6e7be434ef42e8a0e37e0b0e4d8a8a2e75e4d36e40e37e0b2e434df42e78e40e25e2a2e12e4ba225e43cdf36e40e35e0b2e6b4e734cf3e57e434bf42e8a0e37e0b0e4d8a8a2e79e4404f42e8a0e37e0b0e4d55110e53e43caf36e40e34e0b37af340e13e4403f3e58eba2e5a9e93eba3e2f3a3a3c9f0e3ad44d40e92e2d5a5ad5a5a3e92e52e42e5a1e4be1b4ae53e11e4de6a349f2e73e5b400fae33c8f5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5)))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 stop_l_7_5)))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 834 = stop_d_7.length := by decide +kernel
def stop_d_8_0 := dS 1489 [0x778a430261088a4a8026178a430208177a8a43026108598a4302610866d430261781d4302617430ed02617693a30216983a3026173a3880261773a0261673a3026173a3026102d73aa8026163a3020816593a302617695302165302d81653038616095302617985302617530261a9753880261775026167530261753026102d75a802616b853021653020816528306165953026175302b261758530261763d5302617530261f974a5302617195302165302c9166853026175b5302617530aa2617f8530261760d53026175329026176954302175430386179854302610854388026108754026177543026108543026102d0854a80261754302081759543026108c0d530261758a302617584302617585430261085430261f9084a430261754302c9176843026176854302610843290261754329026108695a4302175a4303826108985a4326175a74026175a4a8026175a430208175a5302617430f6d26174306b261743ac026176939430217394303826108983943261773940261773943026108394a80261739430208177a3943026108398a302617395302617acd4302617f84302617e4d79430261087943038261089879430261087943880261087943e8026108797402617c0d79302617795302617793930261746d430261760d430261745d430261798ab43026108ab43880261087ab40261794e430261778d4302617,0x597402617594a80261759b84302175943020817431a0261759431a026108594302612ad08f0d430261743da026175943da026108f7d43026179cd4302617e0d4302d817e0d7402617430b9e261785d302616694302b2174302b2d8174302b3826108430e5d261743040d261798432b26177402b26174a802b2617b84302b2174302b208174cc302d817984cc30261084cc38802610874cc0261783e4302617594302617c0d43e8026108c0d43020817c0d7a43026108c0d594302610843092d261743e1d026174e6e0261649c02616439c02617698a4302178a43038261088a43e802610878a40261]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 834) (nx := stop_x_7) (dH stop_P 187 6502 [0xe0331e8a80e10e1bfe331e1881e100e5a5e00e25a5a2925bfe5e50e09fe5afe0e5a4a5a3e09fe5a2e3caaaa6e5a85a5a35a5a85a5a30e3c112e54e126e8a0e23cfe92e8a5e2a8a4432e941fe91e8a3e31e0b5a5a000e108a8a2e32e90e1bfe331e1885e14e35a5a001e24efc0e11e24a13e93e22e3fceaea2e38222e12e36e20e5a1e23e5a1e25e50e3c4e94a0e53e25e5a2e3821e382333e51a2e3011dce3221bfe9e848fe82e38800ee38e80e10e38e1a0e05e38e73e31fe6e1bfe2e5a1e10e9a5a5a4421bfe03ee83e4a3e81e4a5e86e1bfed2e4ad2e4a05e4a5e801e9a2e0d2e01e25e0d04ee00e4a1bfe0e4a5e1ad2e4a01e4a1e84a4a884a4a9e1a5e00e80e94a4a0e89e01a2e9a00df1100cf2e3dae302ee84a4a6e91e4a6e91e81e35e1a00ee35e91a2e300df1100cf00ee302ee84a4a6e82e4a2e301ee1ad0e305e36e701e32e000ee304ee04a4a1e87e09e3d0e3aa0e39a337e04e36e71a2e300df1100cf2e3dae30bee8ae4ad30e18e3d0e301e35e71e18e42e26e2a0e20fe3e48dfe220e95e8a9a2a2a0e02e40e108a8a773e8a0e4a1e177ae1009a0eea1e25eea4e23e16620e0bfe0eea4c4c2e27223e102290e201e76e01e14e02e26e04e70e10e04bfe2e002fe9e00e70e34e808ee701e76e01e15e070bee86e005ee1a9a776e0d70e10e70e31fede701e75e033d1e97e0708ee86e0ae8d70e10e7de002ee8,0x7e36e8d3e1a1e304ee9d04ee9ce16e1abe15cfe1e13e1abe100e144fe17e1a2e10fee1a15a5a1e12e5a4e1d5a3e14e512e5a90fe5a3e14a5a1e15a5a1e12e5a2e16fe39fe5a1e14a5a1e14a5a114e506ee2a3efe2a2a74fe043f043f8ade2abbfe993cfe03ee171fe9941fe12ee15e97e11efa02ee18efa73fede14efa0e11eb7fe43fe4e10e83d1efadb7feb7fe3d6e133d2e1334e10e8fa0e375fe1e38383e10e1a0a2e1335e12e0a1000a2e83e301e0a4e1a9a335a16fe16fe3d339e10e34a0a0a2e11e37e11e1ace1ae87e18e1a8ffe1e13e89e14e1a0e100e13dfe17e81e11e1ad1a06fe506fe52e6ad9e6ad5e1a92feae891fe8e1abafe1e6a3e83e6a5b0e6a72fe8e6a00e6a38fe57e81e6a1a3d330e8d0e1a1e73e5a1e303ff03ff445e5a3c3c5e06fe113e5a4e32e80e34a4a1e3991e36e12e5a03ee10e9ad9a2e51e95e9a111e4a3e12e4a00ee11e4a8e13e9d2e9a1e16fed1e5acbcbd9e9d0a11d80e9ad9a9a1e16fe881e9d2e4a9a9a1e4a1e9a0e4a1e93e4a34a4a94a4a990e4a4e9a1e94e16fe2e94a4a993e4a5e16fe6e12e5a03ee10afe0a0ad6a2e5ae91e4abe10e6a4a4a114a4a114a4a2e14a4a113e4ad2e7c1e16fed1e5acbcbd9e9d0a11d57c0a0ad40fe2e52e91e4a992e4a2e16fe2e91e4a1e9d4a0e10e4a9a9a1e4a001e4a1e94a4a00e4a33e4a11006e8a0e24e8a5e5a2e23e8a9a5a5a3e02e10,0x9a4a4a9a9a4a4a6e1ad0e4ad0e4a4e9a105f4a0e6a0e4a8e0d2e04fe1e14fed2e14fe1e9d2e93e14fedd11d1efe0e04fed04fe04fe1e14fed6e9d4e04fe2e14fe7e96ffe1e9d21e1d25e04fe5e90e4a1efe1efe3237a1efe1efe0e14fe5e94e7a0e204fed1efe1efe22e7a3e04fe4a4a0e94a0e94a0e94a92e204fecb4a4ad6a4a4a3e90e4a1efe4a4afe5e7a009a0e91e57700e4a3e90e4a0e901e32e001ee310e3d39a3301ee1a8e300ee04e32e7d1e87e03e35e08e7070571159a779e1a7799271e00e8771e3c4a84a2e1a3e3c4a84aae00e4a1e0d4ad4a0e74e1ad334a1e05e4ace104ee1a0fbf03ee1c0fe0e108e0b4e10dee1a10e5a1e12fe8e6d5a3e16e5c3fe5a4e17e696fe5a5a2e12fe95fe5a1e1d5a2e14e506ee660fe0e38a38a9e998fece15efe5e90e9f10ee1be609ee197fe6e105ee3de60eef0e104e17e30cee60dee8c2fe4e14e8de6bffe0e100e15e83e11e3d306fe6652e3dae31e82e304ee85ffe9e6a78fe0e35b8e3befe0e300e36e80e6f84e6ad2e9a1e12fed5a2e1bd9e9d0a11d80e9ad9a9a1e12fe881e97e4a1e98e4ac1fe0e9ba0e95e9a5dfe12fe95e12fe1e80e90e5f3e4a5e12fe0aee600e195fe03ee10e9be6d0e3fc3fc32e1002ee1d02ee9d2e7c1e12fed2e5ad06fe1e1d5a3e7c3e3d05ee9d311d50e7cd32e533053305a00ee9d12fe7e9d9e91a2e306fe1152e3dbe31e1d8e300e3d,0x1e13dfe2ce0d2e0d4e06ad6ad5e0d6e0be8cdfe0e845fe9e1a003e85ffe0e8bafe6e8128f51fe5b55b7dfe7bfe5d0d9e1a99fe106f1e6a38fe58e04e24e03e23e1a222e91e0a2e20e74e1a10af222e90e00e34e22e7d023e00e74a223e94a224a4a1e7d21e78eba2e5a1e11e9a1e0efe3eba0e9ad9a9a1e0efe882998ba8e4a0e9a6e4a103f4a4a6e9a001e4ad0efe4a6e0efed10e90e4a001e4add4e4a5e0efed2e9a1e05fed2e5a1e11e9a1e05fed0a11d80e9ad9a9a1e05fe8829988e9ad05fe15e05fed10e90e4a00e4ad2e4a0e14e4a2e9a109fbe4a3e05fed2e6c7e0cfe1e11e6c1e0cfedd11d34fe0e6cd6c6c1e0cfe21122ba7e1cfe2e0cfe2e1cfefefe1e1cfe1e4a2a2a00d4e6c5e0cfeddd21199d1107f234fe34fe3d3234fe34fe0e0cfe5e1cfe1e2d25a226cd34fe34fe24a0e24a4a4e6c4a4a1cfe2e21cfe4a1cfe4a4a0e20e4a6c2a4a4a9dfe15fe4a2a2a2e234fe4a102f3e200229a9a21e1cfe1e1d22991e27700e4a3e1cfe0e4a2e101e2a9a1e2a0101191911d15a1e1d17110100e2ad8a8a9112eba1e4a2eba4a5e2a4a4a4e14a14a1cfe0e23e4a1e2ac4fe2a4a4a3e18a4a101f0e4ad2e8b5e05fe1e11e8b1e05fed0a11d58b0a0ad0a2e521124a4a5e09fe2e05fe09fe09fe6e4a1cfe4a4a9a9a1e4a004a4a2e2ad4a0e10e4a00e4a33e4a1e0d2e0d2e01e25e0d05ee1a4a4a9a9a4a4a8e1a0e4a2e,0x5ba7d59a9ad00ee09a9ad0d79597d5dde0d0e0d2e00e4add4add4ad1e01e7dd3a3ad4a2e04a5e054fe01e11e065fe00ee1a1ebaa1fe1e9a003e9a0fbf0e9a5cfe6e1a12cf21e1c6fe20e19cfe21e144fe27e09a9a0dee0dd1e0d2e8b0e01e5a1e10e8b5a5a21283fea5fe1153fe00e8ba4fe05a5a05500211009fe09fe1eba81feae8bd1e09fed0e09fec3fe0e09fe90fe0e09fe5afe0e09fe00c8fe20e111ef11e8b115f02e2a2e09fe110f0e239fe1e51e05e1cccc0e2a52fe8a8a217e2a220e198fe0e1bbfe0e12124e2a0e20fe224e171fe228a332e29a2a2a000e2ad5a10e01e10011d7114a112e91eba4a4a1e1d2be11e0afe0e4c2e20afea3fefcfc2112e23e0afe226e94a11e94a0e1212e20e0afe0e0bfe20e2a7afe222e1107f223e14a22ea330e2d2efa1eabd2eab1e11efa1eabfafa1eba64fe9efaabab3efa97fe0efa73fe112bf21e17cfe23efa02fe02fe9efe3efa79fe21e143fe23e07d1efad2eab2112d2efad2d277d0a77070d0770e01efaa2fe0e02eab88771188baba0a3e1a0a0a0e80a80a0e048fe01efa0e012af110a0e74e1a9bfe110a0e03e78e01efad072e02990e24a773e84a774a4a1e7d0a1e74e09a1e2a2e0d103e1fa0e77e83eba4a9e2a222e12e0ad223e14a224e2a2e02e14e0a01e8c2e0d2e01e15e0fa05ee81eba3afe9e1a003e8c2fe0e88ffe6e89ffe21e161fe20e8c9e1a9afe2,0xd40fe22d5a1e05fe66fe2e5a2e7a40fe40fe21e05fed0a22d5d0a0ad0a0a1e05fed5a27a7a24a4a0eba4e4a1e8b1a3f6e4a0cfe4a4a9a9a1e4a001e4aa0fe05fe4a4ad0e4a90e4a00e4ad3e4a1e46fed46fedddd1e46fedd0dd046fe46fe00d0d0d0d4ad4a0e9a1a2f1a1f4a184f177f4a04a85fe0dde9ad9a5e0d2e0d2e0dddd5e0d04ee0d4ad4a3e9a1a0f4a183f4a1e0db8fe22d04fe1e14fed2e14fed0e2d7a7ab8feb8fe23e14fedd22decd04feb8fedb8fe04fe1e14fed14fed29d92d0e2d4ad04fed04fe4adb8fe04fe04fe1e94a0e94a4aec170f4aacfed4fe4ad2ba2ba2d204fe04fe0207a04fe04fe5e14fe0e4a07a67fe2d7a020e9d6a11d5a1e12fed5a2e1bd9e9d0a11d5d0a0ad0a0a1e12fed5a1e97e4a1e97e4ad0e9ba0e99a9a1e9001e95dfe12fe2e9001e9dd4e4ad6a11d3a1e2bfed2e2bfe99ba0e9d0e900e99a94e2bfe2e9d2e92e2bfe1e9d3a11d08fed3a3ad3a3a2bfe2bfe1b1bd08fed2e908fe08fed1e92e2dcb4ad6a4a1e914fe3e94a4a08fe3a3a4ad40fe22d5a1e16fed2e5a9d2d0e7a40fe40fe21e16fed0a22d5d0a0ad0a0a1e16fed5a2992d2e4ad7c2e4a0e7c1e4a0e92e4aabfe4a4ad0e4aba0e4a9a9a1e4a001e4a1e914fe4a4a00e4ad3e4a1e0d2e0d2e01e25e0d04ee00e4ad4e4a1e7d2e4a03e4ad0e4aba0e4a9a9a4a6e01e8d0e4a90e4a02e4a1e0d2e0d1e03a3ad3ad5e0d7ba,0x9aba03eba6e0dba03eba2e092ebad2e15e0abba0baba05ee0d2eba4a2e21c3f1e01e70e22e0a1e0d2e0d2e0dbabad5e0ab03ee0e7febabae4fe1c2f1e01e8c1aaf197f18afdbfe7e0d0dddd1e0dce01eef1e2f1d6fe3fe0e81a9fdefe189fdafe2e01e9a9e01e9a5e0d2e0d4e0dddd5e0dae0208f4e01edf1e1f1d5f1cefd2e00e81a8f195f188fd9fe5e0d0dddd1e0d6e0d5e0d01ee088fe1e0f1d4fe2fe1c1f2e01a7f194fddfe179f0e0d5fe2e09a3e0d2e0d1e03a3ad2d225e0d02ee099002e21c0f1e01e71a6f22185f220e0161f00d2ba2ba2d25e0d0d9e00e94a267fe2d24a21e0d2e0d2e099ba0e9d9de0d00e9dce9d00ee090993e01e7a1bff1e01e7d2e94a91a5f1e92e0ad15fe22d6c2e0cfedd3e0cfe2e7a15fe15fe21e0cfedd22d0cd6c15fed15fe6c1e0cfed0cfe27a7a2ba4a0eba4a4a1bef6c4a1b3f15fe1e6c1a4f0e2178f4a0c4a160f1e4a6c6c00d0e15fe9a9ad6c5e0cfe1e1cfeddd292d9d2e1fe20c0cd8fedd20c0cbeba2e5a2e140fe40fe21e0efe3ebad0a0ad0a0a1e0efed5a2112ba8e4a2a2a6e4aadfe4a4a0eba9a9a1e4a001e4a138f0efe4a4add1e4ad91e4a001e4add7e4a0ba02eba9aba9a4eba5e26fe9aba4e26fedba3e26fe92ebad3e16bfe6bfe21e26fedbad2eba0ba04ebad2a4d6bfe2a26fe26fe44d42112ba0cfe3eba4a4a1bdf2a4a1b2f6bfe1e2a1e24171f4a87fe86fe4a,0x9f22afbaba21ff0b1fe00215f00d00d00205f01fbf01f3f1f2fba1dafba66fe1caf8b01b9f00e8bba9ad66fe1affdffe18ef180f0173f16cf0d6a11d3a1e01fed2e01febabe9238f3a1121ef3b21bf3a3a214f3a3a1e01fe20df01fe0e92e21c9f3a21b8f6a1ecb1aef2e93b3a3a24c999a0e900e92e01fe3e900e9d0e94a0e9d0e98eba2eccba91eba11059f059f23ecc3ebaeffe2a4213f059f2a1eccedfe4204f29e9fe92e21c8f2a21b7f059f1e2a2199f9917ff24216bf20e99a9a1eba001ebadccba6ecc4cbaba001ebadd1eba4a0ebad3eba0902e99a99a4eba5e10fed910fe3eba2e10fe993eba3e93e10fed9d2e90904eba219f3a3aeefe3a3a1e10fe20bf4ebfe2e9d9d2e9d94a2e21c7f2a21b6f6a24e9affe943a3a2d55fe11d0afe1e4cd2e4c990eba0e955fe55fe21e4c0e90afe0afe1e55fe0afe0afe5e4c0eba237f229f11f0feea218f0afeeab0fe55feea1e4c20afea2992eafe2eaead102e21c6f0afe21b5f55fe1e0afe1adf2218cf22e1fe24a1d14a2ea216af2d0babadfa1eabd2eabdbabadfa00fa1eab1f1fbaba1d1f1c5ffa01b4f01efa1acf198f18bf17df0e0fad00dfad2eabdddddddd1e0d2e0d1e03a3ababad7e0baba2e0217f2e0210f2e05eab209f0e0202f0e01f7f0e0e8febaba0a1c4f1e01e71abf3a3a0a00172f0d6febe09a9ad0d0d6e0d49794eafe70eba4a0ad8fe7d0a4a78e0,0xbb2e6a06fe06fe5d5e1a26ff8e85b9e845fe2e891fede1a26ef2a0502a7bfe526cf2a1e6a72fe55e80e5b1a770e8d1a3e5440e5a85a86e5a26bf335e06fe112e70e06fe113e70e4a1e7111e72e11e80e72e10e23e1a1002269f110e92e0a3e21e75a5a05fe05fe223e74a4a222e11e7de2a9e16e2ad2a2e502ee1a0fe05fe4e104ee2a4a7e100e130e10e05fe5e1be2abe1d16e2ad2a2ad8ad8ad00ee180fe0aee2ad0e103e100e1304ee1de301ee2a00e1dbe100ee3ce1cbfe04ee11e01e11e0265f00ee1a08e9a03ee0be2a8e13ecc6e2a260f2a2e425dfae9bace99a2e2a02e2a2ecc3e1001e1d701ee15e4c01ee15e0afe4e4c7e10e0afe25ff6a2eea1e972e106e14c01ee9d2efa5eab1e11efa1eab5e2aab2efa1e87d1efa1eabd112e701e76e01e16e00e72e03efa25ef9e00e70e14e82e005ee1a3efa6e0d70e1be78e09a5e2a00ee003ee1fa1e70fee82e07e101e8c6e01e15e0fa05ee82e09e81e0d6e06ad6ad5e0d6e0ae82e07e801e75e0cbcbd9e97de07e72e07e9d70e10e700ee0ae71e0258f024ffbaba240f1e023bfce01f5fbaba1d3f0e9a1b1fe0fe190fdcfe1e09a02ee0d2e01e17fef4fe2e17fe24efbaba23ff1e9a1e17fe23af22bfbaba220f00e9ad9a9a1e17fe20ef0ecfe01fcf01f4fbaba1d2f0e9ad2e9a1b0f19bf18ff181f0174f16df0d0babad8b0e08b008b24dfbabab2fe8b008bdddd23,0xa333e0ae3aa33be801e32e02e35cae3de07e76e06e9d30e10e300ee0ae75e28e61e23e5227e5a3e7c000e6284f5a5a0e03e127ef21e1d21e100e5279f2e57e5b1e1a1e62e6a4455b5e1a286f8e81e5b6e8cdfebe8d1a5b6e1a282f0e5b00e5b27df60e6a0e5b3e8274f85b1e85b5b3e4d0e1a2e76e42e70e4110e72e84a4e7004e5a27cf335a0e8332e50e705a5a05a5a0e72e11e80e72e10e0a4e65a5a0efe0efe229e72e1a281f002e10e8332e0a331e1d21e15eaa7e0efe9e8bae61e0efed5a11d41127ef5a3eaa0e8bd8b2e535a053505ad1152eaa7e09fe138f0efe7e09fed4e09fe42fe1e09fe08ee6d05ee600e1dae6d66dfcdfc1e132e10ce1137fde149fe1e12eaa5e02e65e0aa06ee86e08e87eaa0efa7e6d1d3eaa0efad0e3d3d1e39efa136f6efa7eaade35e80efa1e1a4e300e3d6e35eaa3efad3e38833885e3de7ccfe04ee8ae16e1ace1a1fede100e1c6fe6e14e1a2e10dee1a15a5a1e12e5a6e14e53e181fe0e5a4a5a4e16e2a1e05fe1e09fe5e05fe1e14e55e22e13e5a1e23e51e20e5a4e14a0e26e5a26df11993e14a21e14a5e5be2a0aee164fe3e1be2a00e17cfe9e1882a2ad1e2a8a78a71e1d2e1883efa2e10e81e2a270f1e78786e10a118e2a000a4e13e701e0a3e1a0e2a8a8a05fe05fe73e14a7700ee8be2aae1ae803ee13afe3e10e800ee2a00e161fe6e14e81e11e1ad1a06fe2a2a51e1a1e,0xa1dd5a3e01e36e0d0bee03c3c5a75a6e01fff013bf3c3c335a774a5a774a2e503d0e3d11d8e33e06e71fef02e7d3d35e00e31e04e701e32e02e3dae31e002ee76e06e7d0e310e36e00e3ae71a2e706fe111e5a33d9e970bee81e4a3e96e70e14a4a7e74a4a770e4a4e99e70bee69e3be1a2e000ee19a2e3d36e06e3299f2e19a2e10dee66e03e19e301ee1fa2e002fe7e03e1298f2e1fafa4e32e105ee09a665e007ee101ee0aa15e08e16e000ee11e0d6e09e9d06ee86e06e99e14e002ee16e0b7e1a2e001ee10dee00cee61e0295f08ee602ee3be71fcf02ee1011e07e66e0294f01e1d41e1f5fe5a3e1d45e14e01012e01fbf06e10aee61eeaf5fe03ee15e9290f136e628cf32eea132e101002ee11faf00ee11e0d2e0d4e0d1b1e1d5a3e03e3291f05ee928ff08ee000ee91f9f001ee90bee6d7e628bf32e415cae1e9fe0aee1008e104ee6dae61e0d0dee11f7fbe19e3aa05ee305ee6ce002ee19e0100d18e86e002ee89e64e002ee66e37e82e001ee1a0dee31e0d2e03e35b0e3d3ce033d01ee3ae02e37e86e000ee84e000ee31e003ee30e10e09a2e3d38e033ae1a2e000ee1a1e13e46e35e60e20fe3e45c5c1e8a4e22e30e02e40e108a8a1e300222e35e19e60eea2e22e31eea5e35e60e0bfe3eea2e32e14eea6e201e32e001ee30e10e0fa2e002fe9e0333e86e0be808ee301e32e002ee33e0de33e86e003ee1a9,0xb2e3011d2e35c9e39e7202f2e7007ee32b7f2b6f330e19e32a3f30e01e3ce792e31e0d5e0330e5c115e03de0994e86e08e8f6fe21e168fe302ee0116e81e03d6e39e07e72e07e1a05ee32b5f30e60e36e004ee71e0d2e02e3dce3ce07e76e08e82b4f0e35b0e300ee0ae7d6311dd333b11d30b0b335cd0e5cd3e63b3b22e31e0b33d21e3b2a4fd00d2110e5c3b3bdd33133f6fe3bd33d32e3b30e1332e1330d3b3b1e11e725cf13b3b201f23e14a2114a21e721e3d26e32002a0f0225e3228e3027722e70e24e329ff3b3b0e31e13e71e0b1e30e61e3011d15c5c2e35c5c5e3011e3110e35e72b4fe0e27e329ef44334e70b2e3ea11d2e35cde3dae3de7eafe6e7b4fe7e3d30eea1e3ae71e0d5e033ddd3d5e0d0dd15]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 1509 [0x7997402168b74021674c80261771d740261774dc02617cad740261774059d2617f0d7402617796d40261746d740261769743021774302d8177430382610874388026108743e80261089974302178b74302174c830261774c830261084dc30261796d43026174379e026174a80261643006d2617434ed0261743e8026102d0826e4302617694a802164a802d8164a80382617094a8026174a88802617bb4a8026174a8e8026177402616d2e4a802164a802e9d16fa4a82616fa4a8026174a833d26164a8033d261770da802616a809e026164a8302d817094a830261084a838802610874a8026674a80261774302617fa432616fa43026174333d261670d302616e4db8430217b84303821709b843021798b8430217b843021a97b843880217bbb8430217b843e80217b8740216b87430217b84302102d7b84a8021643b5d021643021816e4d430208174303820817094302081798430208174302081a974388020817bb4302081743e802081774020816743020817430208102d74a80208167a4302d817987a430261087a43880261087a74026177a402081671d4302617428302d81709428302610898428302610842830261a908428388026108742802617428020816784302617b3d43026176959430217594302d817e4d594302610859430382610898594326179859430261085943261a975943880261085943e8026108,0xfcd43026174304b6164304b2617ba402616ba43026174f6e0261624d3026166943880217438802d8174388038261080bd4302617433b88026108f0d4388026108430ced2617496e388026108ead430261769bb430217bb4302d81798bb4326174305ed261743c8d026176943e8021743e802d81743e80386179843e826179843e802610843e8261a9743e8880261081b43026171b43e80261084ad43e802610843e802613ad08433b02617433be8026108f7d43e802610843007d261743e8007d2610810d430261710d43e8026108f843e8026108697402167402d816740382617097402617748802617bb740261774e80261]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 834) (nx := stop_x_7) (dH stop_P 710 5457 [0xe4ea400e4d440044144d4403e8a4401e337fe33442e10fed44330e4344d1e303e42dbf34e4d443e303e40e34e0b2cff340e11e481e8ad1e8a20bf44e8a05efd3441e30031eea442e1f0eea2daf05df6eea2d7f11ea66ea0e0bfe1eea21122ccf21eea115eea20afea6efc1e0d5e03344d1e02eab0e010e0fa2e002fe5e02cef00e3de8209f007ee1ad3e02e30d2e81e0d6e0dddd5e02d6f6e002ee8208f07e81e0d8e0d44d1e02eab9e0d5e002ee8207f004ee1a9a9ad6e0d41d142ccfd2eabbe81e0d5e033d2d227e0d08ee86e08e8d21212d2de002ee81e015c6e0b7e07eac2e06e1a2c0f20e10e0b6e09eac3311ee0112caf2e35c01ee32c4f9e301ee7ecfe6e72bff2bef1e3aaaa9e32adf30e01e3ae711002e10e00e1002e27e05e13663e02e10e00e33e1331e1d21e10d015e01e5c221d4234122c5f6e010e0205f0212122bdf112b0f5e02a4f5a2a0f343d4d35a300115a115a3e5c2e40b0b33e5c2c3f332c1f31e43e8a0b0b325df144204f21e8a5c2b2f2e5c2e32acf2a2f4429df30e129bf0e241fe3ae5c0ce5c000e5c11e35e6440e2330e10e312e22bcf226e62abf440e32e13e32e0bd000e10010e33e1331e1001e108ee5c6e30333e5c8e301ee9ebfe93e35c5c6e32aaf2e36e9ae60025c1e14e3112e312e22bbf226e62a9feaea32eea2e11e33e14e2002e22e02e22e31e00e30e05e22e32a8f0302ee03e9,0x5e0bfed61eea300fd0e5b2fbf3662f2fea0e62eef0eea2dafea3e3eaea33eaea1ebb1e6a25ff6aeaeab0fea3fe3e6ad66a6a72febb1efc1e0d2e02e3d1e32e04e3be05e6a6e06e6ad0e35b0e36e07e38e6a1e0d2e0d3e01b1bddd3d2e33e0d1b5b55b1bd55e0331e02faf08ee03c3c56a57e03e6ad56a6a38fe2e52e02fedd02fe02fe05b5bd1e035b5bd2e300d85b5b270f1e725ef800210fa2fe83375fe0e02e02fe0efadd00f7fe1e32e72e0dd3e05e36e00e32e0fa7e03e34e86e007ee1a0efa3e05e3be78e09a5e3d5bbe007ee302fe1e37e004ee86e06e81e0d6e0d5b5bd5e002fe3e0ce86e08e84e000ee36e0d31e001ee72e02e72e033007e3004e3be740e35e42eff36e4374fe0e42e30e410e329df31e4113e30e03e4340441e355885a0e30440440e30b3345e31eea4430eea2eef38eea85a85aea112e3ea2e3eaea0e30eea0e31eea11301e32e0de31e76e02e72e05e31e08e3000e3000e37e04e3de73eab1e0d8e03d3d5e08286f826ff7e083392fe1e0f7fe02ee01e32e000ee36e0d3e09e76e02e7de04e3be77e033442e3f1e31e02e2f6e0d37febe02d9f0e010e03e37fed37fe4e02d1f00e302ee1a20ef001ee1a0b341e30e3b2ddf32e3b2d8f113b0e37e0b2e3b20df3b0dfe1212ea2e30e3b0e33e3b1e3d3b1e35a8830e435e42dcf060f8e46640e20fe1e42d0f240e13e4edfe46e8a37fe37fe40e03,0xfe218f00ee0afe05ee60bfede604e36e05e62e02ecb2e0be3be6037e0d003eecb1e0d03d6d0e63e0dd1e6d5a331e0332f04ee01e7c2e0ae7c2e01e7c08ee066d2e600d5efa217f2efa0e0d001e32e7330f32ff02eefa02fe4efa1e01e32e00e39e03e34e82e07e88e0ae38e1ace302fe6e07efa7e004ee6fa1e309ee82e000ee1a9a31e005ee31e01e61e0fade82e09e1a1e8c03ee01e61e09a7e0dd0aee1a2e0ae1a1e05b5b321f0d0d31df31cf5b314f5b30ffdddd30af00307f2fef2fdf2f7f2f6f02f5f5b2f4f00e8c09ad2f4f02f0f0e02def02c2f028df1a1a5b5b271f1ad1ad261f1a00216f142f1a0fdf1a3ffe1e1a2e5b0e01e5b2e01e65e05b00ee02e8a7e01ebb4e0d05b7e05b5bd0e5b30e5b3e0d01e5bd0e5b80e5b1e0d0e05b02ee00e5b31bf4430ef5e0306f035d434300f52fcfbe0f7fedae03c3c4456e0215f0a4fe08b8bd48b8b7bfe3c3c58b2e52e3dd333b66d1e35b01ee32f3f5e32ddf3de6a214f6e6a0bfe7e3d30e3b8e38e6a7e5b1e20fe5b32e5b1e3309f344305f304f3e5b0e62eff0e42dcf42c1f3328bf32e8a1e6a260f2a44213f52fe2a60fe333efe6a1e8a0e3d20fe5b6e20fed0e5b00e5b0bfe5b5b001e5bd31e5bd2a0e6a3e5b04e3d5e3d5b330302e3d3d2e43e33e5b7e3303f3d4e30333e5b5e32dbf4e384e6adce6aeefe8e6a1e0bfed0bfeea66d1e0bfe330e5b4e3eaea302f0e3,0xe0f8fe3e86e08e805ee6ce06e1ce02e19e0100d18e86e006ee81e0d6e0d1bfe1bfed5e0344f05ee86e05e801e8c6e01e15e0ae8d03e8fa04ee87e0330eaa3e61e0354faa03eaa3e8cd8c9e02c4f00e1001e33e8c11fe11fe9e0350f34df1e0349f1ce1a2e0ce1a347f05e8c1330e63e34e62f3f33e3b6e30e6a3e3b34cf13b0e13e3b2e1346f3b2e13e60e3b0e1001e1d332e3b1e1b4fe3b5e19e61eea11353f134e62f2f63eea1e168fe132e11eea330e60e0bfe3eea34bf1ea2e10e32e15eea6e1345fea2e114ee0ce1ad1e02e3aaaa2e85e0daaae0332eaad15e0fa2e002feae034ff34af1e0348f19e86e04e8344f0e8faae1a8c8cd6e0d31e168fe35e87eaade31eaa2e00efa1e02fe9e03e34e86e004ee1a3efa3e05e3be71e0d6e0d02ee8be02b8f5c5cd8e028ef3e81e0d6e0d11e5cd1de0d03ee028ef15e86e0ae8b4fe2111e308ee0118e81e0d6e09e9dce07e96e06e81e0d6e0d1bfe1bfed5e0d06ee86e08e800be66e05e62e0be2a03ee07e63e0d09e2a9a668e064e04e61e0339f066d466334f5a333f04ee06e8bb1fe0be8b2e01e8b07ee003ee62e39ecb21bf6ecb6be36e6d30e3b8e302eecbce6338f3e62e42c3f2e65e2aeffe08ee2a5b6e6d0e603e6001e6d39e2a9a2e605e60302e3d3d02ee6337f3d4e30333e68e384e2ad8e2a219f8e2a04e39a1e603ee303ee61eea334f6e62eea2e32e6eaea5e0a,0x6e3aa1e32e21e3262f144f1fe21e3bcfe12e72e34a31a2e70e42e5a1e12e3442703ee81e4a3e81e4a04ee80efa1e1a3e74a4a774a4a0e70e14a4a3e7aa5e713ee6ce02e110ee86e000ee12eaa5e02e65e0aa05ee86e08e85eaa05ee06e65e0371f011d411b5fe5aaa0cee01e16e0223f0cffe0114a4114a5a0e12e51dee61eeab5fe6e107ee3ae1222f00ee14e07c1e62e0d106e10e0d223e1d226e60e2ab0e36e02e12e2be2aae1ce8ce11e4a114e4a04ee2a4a4a114a4a5e19e75eaa1e0aade1a2e08e1aaa05ee02eaa1e8c36cf0eaa4e60036afaa354faa0e8c2f4f8c2e0363f360f035df109e8c220f3e8c35bf1e8c2eaa00aaaa00ee06e65e0369f011d411367f5aa0bee01e16e021ff053fe011d41161fe51e13e02e1d09ee6331e6365f62e3b35ff00ee121ef3e135af1e18e6d10e3b3e100e1f6fe8e119ee61eea367f2e1353f1e6364f62eea35ef2e168fe2e10ae1f0febe1359f1e103ee62e04e1ae06e16e02e1009e16e016e08e11e0d2e0d1e0660ebc4e63e0d21e1d23e01e61e0ab08ee02e27e03e1d2113dfe23e03eaa4eab6e61eab5e2a2eab2efa0e002fe02fe1efa0eab1e32e71e01e61e0fade82e09e1a1e8c03ee02f4f6e0d5b5bd5e002fe3e0ce86e08e81e0d6e034ffde8de0d5c5cd6e0f8fe2e81e0d6e0d11e5cd1de034afce0f8fe15e86e0ce8f6fe21e168fe202ee0116e81e0d5e02e65e0348f9,0xe1dde1f2fe1fa4e1d7e109ee30b2e332fe11d2e35c9e39e7230f2e768fe06ee32b7f2b6f7e3d0e301e3ae7ac2e71e41e71e12e34421e7272f6e7d1fe6efa1e83efa02fe4e700e7a7fe0e71e150fe1e7809ee70b2e356fe11dce3221bfe9e714bf73e3805ee70e87e3d0e305e36e71e05e0b1eaa9e03e0b4e1a2e07e1a8e05e0baeac33de02fe37ef6e0fafa9e02eaade32eaa354faa003efa37df4e328fe0e32e2f5e3ae722bf9e76e04efa37cf30e05e3be71e45e00eaa383f0382f144380f0eaa0e0333f0e02fcf0e03eab1e0341e02c5f110e022af0a5fe1440a05bfe15e08b8b437bf44ce00e4112b0f0e4115a0e1d8e600380f2e1353f131e62fbf1e335fe32e1f4e33e10101229f6e1330bfe331e637afeaea3375f332e10eea2e11e33e1030d4330e0d11d3e30e0330e0332f0e02faf4e03e30e00e33e010a10a0335e07c331e0374f33990e3373f21e3d1b1e30e21131e01e32e00e39e03e34e1a2e07e1a8e05e3be72f7f2f6f7e0d4e01efa1e45e361e3355f352f1e31afe0e32e0f5e36e7228f9e71e0376f30e05e3be7007e3d4e35e0d2e0d1e03344d1e02eab6e02f9f07ee09a9ad4e02e3dd1e3373f42e02eab2e8a6e0227f0d0fe3c3c335a3e74a5a774a5e40e0331f0e02f8f3e32eab0e32e00e38e0b0e00e35eab226f06e74e0d331e06e303e8a0b2e31e45e3d6e3d2e3351f04ee31e1039a2e304e300e3d,0x5a1ecb14fe2215e51eaa2e1003a8f1e1265f10023bf65fe1e10e039bf001e0b2eacaabe02fefa4e02fe2eaa0efa7e628fe28fe3a7f9efa23af2efaaa354faa302fe1efa39af28fe28fe1e32e73eaa0aaaa8eab661e0664eaa3a9f2e61eab3a6fab11d4113a4fd5e2a2eab239fab83feab11d4117cfed1e100443a0f0039df6399f2eab002eab4411387f411385fbe60aee1238f3e105ee38e6d0e308e18e37e1d10ee61e35fe3a4fde1237fbe1353f6639ff1e6398f35fe35fe338ef2e102e132e107ee60be12eab3e105ee3de6ab7e18e3d0e6d31eabd1eab330ebc4e63eabd21e1d2331e01e31eab2e10033eab3e1d21143fe20e0339ef00fafe31eab38df33389f3338cf233dd32211305b5bd35b5bd300d75b5bb3fe264f700236fd2fe733fffe0e0392f391f0038ff1e32e72fef2fdfbe02fe0efa1afe66d2e61afe1afed5efa235f2efa8c355f352f390f1afe1afe1e32e7330f32ffbefa0e02fed044d31eabd1eab3344d1e35eab1e0fafad30002fe02fed02e3dd1e338cf2e8a1e72eab234faba8feab73376fe77d8a77a7fe40044d0d0e0d32eab3e3002e8a0b2e31e4de35e72eab2e700e3d5e31eab7e3007e3ab4e3be70b2e31e45e3d6e3d0e31e103fa2e302fe4e300e3d0e32e21e3263f144233f21e393fe112e350fe3351f09ee3be609ee1f3fe3e106ee3290f8e6d0e101e1ae707ee602fe2e3fa2e300e1dc,0xe10e97e60ecc3c4f227e60e20e6304f2112243218e27c66000e63bff5a10e01e14c226ecc0011d33e1cebc0e10fe8ebc2e10fe901fe4ebc0e1b1e39ebc337f33303f32e4334332be92e10fe8e97e28e62e4c0ebc3c3f228e62eea0e13e4c0e6302f31122ea3216e2d0e6d68e01febcd0ebcd15e1b3a5f381f11368f3b336f63b301f1b2e3b21122e11b1b63e01fe2e12124c3b7f26601b0266be01fe0ebc1e3b31b323b3b4a21e14a2e2d25ad24e1b3c0f0e23b7f23e1b2e2335f1b21b1b21b3e22e1b1e01fe1e11e01fe0ebc10fe10fe0e23301e24e10eccd226e61e25e54e27c66000e6d5a5a4c114c2200e5d4e51101e67c1e62e10fe91e1bd11b1b4e10febcbc4e1b01fe221e13b6f16e1bd13110100e61b21b1b291e1d0e12e2d0e6d64e4c660ebc3e61e4c01fe3b7f2661e2cfe2e6ccd23a4f380f11367f5334f65300f2cfe2e5211232eaea3501e22e5a3e4c3e14a2114a2e54e20e4cd0e2d13e5a1e21e5a1e6cc2210e204ee53e20e5a1e23e5a1e22e0331e55e22e32a8f5a5a1e05e501e32e03e310e3d3ce033d04ee3de06e32e76e000ee7030531155e0d7e1b51b53e32e032e03e30e09e5d2e7c1e12fed5a2e1bd9e93a3f0a11366f50e7c2fff6a2e59e92e12fe8e9d4a0e10e4a5e7cde900e4a33e4a2e21e1b1e23e5a1e26e53e94a2e22e5a6e95e53e20e5a1e23e5a1e25e3c1e5a1e24a2991e51e20e7c005a,0x61e4cfefbfeae6d0e34cfe32e3f2e32e10ae123ff00ee1d1e6ea11e4cae63d3f4be62e4c0e15e4c0e13a9f1383f0e630ef3ea3ea2b0f11011b2fe4c6e118ee630df62e59e12e4c6e1de64c7e100e138e1ce61e4c0ebc3c3f223e6d220eea0e630cf21122ea3216e2ae6eaea25c1e1331e12e312e22bbf12e3deaea3375f330eea3e10fee61eead0bee1ae302ee123df00ee19e60eea1e20eea0e22e11e30e60e0bfe3eea34bf22331eea3e2d22e114ee630bf62e56e15e0afe1e4a114e4a1e1de6d0e108e100e13de104e16e05e12e000ee107e0b9e10dee006ee608e18e39e12e17fe6e1de67c7e38e106ee6309f32e45e12eccce1bc2e13cef00ee11ecc04ee12e4cde64e4c05ee10e9be6308f32eea32e10ae12e4c00ee101e32e02e3dbe31e1d3ce07e32e033afbe0ae96e002ee91e03cbf010ebc0e13e03c6f21e13baf2111e03a8f03ee02e23e03e13b2f21144fe21e07c10ee01e17fe3caf1e5a330ebc111e7c0e33e17fe3c5f21e1fbfe23e7c1e31e17fe3a7f31136af00e7cd32e03e30033005e7c2e17fe00ee7cd0e6d60e00e5a660ebc5e6d2d1123c2f20e13bdf11e5a2e6aaaa95a5a0e03a6f382f11369f0339f00306f02e52111e51e25e5a3e23b1f2239fe2e58ebc2eccbc3c1f3ebc6069f069f1e63ebc338f64305f069f2e429df243b4f3b3f22e12162ecc223b0f2271fe212127ebc1ecc2ebc1eccaebc1,0xbe2a9e16e2a316f2a2e5ce11e4a3e105ee2a4a4a114a4a7e14a4a113e4a7eaa36a6a39e93eaa33ef33313f0e3d3dde9d6e9aeaa0e10fe1e6a335eaa331e6a330aee93eaa33df33312f0e32e10fe2e7f43304330403ee9246f10fe7e9241fd7e97eaa36a6a307ee9245f2e92eaa33d33d3d3d35e97eaade35eaa33cf2e3311f4e3d0e32e6f303ee9244fae92eaa2e302e39a0e3d0e300e302ee92eaa6e09e9aa08ee86e06e87eaa36a6a39e93eaa33bf33310f0e3d32e4fde9241f6e91e13d4f00ee11e2cfe3baf7e10b2cfe2cfe05ef2e0b2e106e1240f01ee105ee0bfe20ee]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 := dS 312 [0x436dd021643020a16433ed026174d6e02616454d026164354d02617ecd43026176943038217430382d817b7d4303826108cb4302617cb430382610843038237d6108433b0382610871d43038261084302a9d617430382a9d6108c2d4302617c2d43038261084a43038261086909430217094302d81709430382610843d1d0261743c6d02617430b0d26174388026174b8d0261649a02616439a02617]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 834) (nx := stop_x_7) (dH stop_P 993 1043 [0xbc2553b8f42d4101fe01fe1e5a4e6443adfae5253f7e51e45e00e4554451e431ff4e032e4252f3e54e037bf4400e4114e501e30fee005ee31e05e34e004ee72e06e7444e00e5ae02e54450554455e4340e05e5251f3e5d2e8b5e0efe1e11e8b1e0efe3acf0e4f9fe40e8b31ef8b2e421128b1e4a3e8b8e4a6e8b0e4a5e8b5e0efed20e10e4a00e4a33e4a4e42e5a0e2554429e484fe42e8b4a553e45e8b2e10e3c114e5d0e5a0e05fe2e5a0e2552123abf5e50e8b66fe0e54a42e8b50cfe0cfe50e8b005a5a4e2ad114e503ee12e0b9e124ff9e13edf0e108e0b9e10dee0b10ee636cf19e3de124ef6e18e63ecf0e108e3ae13b11e01feae6d45e631bf33b33b1124df01fe2e13e63ebf512e01fe4c4c16e01fe0e413eaf2e1d0e6d31e01fed3e01febc6e98e01fe4c2331e6a338e93aaf31136bf5341f3331af32e53e33b3b333b3b5e92e01fe00ee90b2e33b11d2e35cbe31e1b4fe8e31e3bdae3356f8e304ee924cf00ee95eaa5ecc5eaa661e1dfeae61ecc3bff4ecc4c5a3eaa340f64318f1dfe2e4340434042c6f1145e2a2ecc24afcc153f5a114a4114a5a0e12e517ee64e4c8e61e0bfe2eea2e32e106e12e4c00ee12eaa5e02e65e0aa08ee86e08e87eaa30b0b7e6d13c7f3eaad33d0e3d3d1e35e2a266f1d1249fa9fe1e11e77eaade35eaa9a2e304e300e3d6e35eaa33ff2e3317f4e3d0e32e9f5e3de7248f04ee7,0x1e01e61e09aae037ef03ee1a2e0ae1a005b5b11fe328f05b5b3f9f033d35b5b3d5f2e3003ccf37df35b5b357f00e9a2f1f0e02ecf01e39e9a25af6e9a09ee62e4c00ee64e4cae6324f62eea1e132e106e12e4c02ee12eaa5e02e65e0aa06ee86e08e83eaa4eab6e61eab3eaad33d331eab1e35e2a3eab1e11e77eaa5e3de09a33de06e35eaa343f2e0323f9e05e35e76e004ee7de2a9e16e2a322f2a2e5be12e05fe3e104ee2a4e05fe7e14a4a113e4a0aaaa3e05eaa3d4f11e03cbf0113f8f4113baf3f4faa04ee01e12e0258f054fe0113f2f411c6fe3f0f1e11e0aa11ee03eaa8b8b4e17fe3e8bae61e17fe3caf5a113f7f411fbfe5a3eaa0e8bd8b2e0340034002caf110ae8bf4fe17fe01ee8b10e5a1e01fe7e63f6f43e16e5256f3e54c3e63ebf554c4c116e5d0e6d65ecc3eef0e13d3f2e63ecc3aef0e436ef4342f64320f1dfe2e42c9f21296f122e11dfe1dfe62ecc220fff1194fe11212cccc1e1cccc661e1dfe665ecc4c3b8f2043234024a21e14a26e41dfe1dfe63e43c9f42d4113b8f429e4255f421442551e460061ecc4e151e4551147e6444e10feaa1e41e6cc445e13c8f42e13f3f41be48b1e1d1e1254f44e1d0e5a0e4c2e5a1e]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 330 = stop_d_8.length := by decide +kernel
def stop_d_9 := dS 290 [0x694302164302d816e4d4302617430382617094302617984302617430261a97438802617bb430261743e802617740261674302617dfd430261743026102d74a8026164a8302617b8430216430208167a4302617428302617594302617e0d43026174302b26174cc302617c0d43026178a43026173a3026165302616543026175a4302617394302617794302617ab4302617]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 330) (nx := stop_x_8) (dH stop_P 187 1977 [0x1fe31e0d6e09e9dce897e86e06e9d0e9aa0e99a2e011fe7e01e92e8d2e99a2e9d0e6d3011d1e099aa0e9d0e91e09a0e91e0d99dce9d311d8d00d3e093afe3e98ae9103f00ee91e0d5e033d9d5e0d00ee80e988d0e8aa0e89a2e011feae0d6e86e000ee87eaa0e9a7e60efe0efed3eaa0e9ad9a9ad0efe0efe8d9989a9a1eaa6e9abefe3e9a48feae9a11fe11fe1eaad0eaa00eaadaa0e90eaad81eaadd1eaa9aaaaad2e9a05fe11d1e9a1e11e9a905fe05feddd11d80e9ad9a9ad05fe05fe8d990e8aa9e9a5dfe2e9a39fede9ad104a010e7f4ad11e943fe1883bfe4ad1880eaad2e9a5edc9d9d1e9a1edcdd8dd80e9ad3e0d9985e9adc7e9ad09a0d9a1edcd2edcdddd9a009a1edcdd0dd0d00d001edcd0d0d0ddddd9a0d01e9adddd0dd0d2e9a1edcd2edc9d9d1e9a1edcdd8dd80e9ad9a9a1edc88d9989a9ad0e9ad9e9adcdc3e9a74fe0e9a71fe0e9a6ffe0e9a00ddaa4aaadd4a3e9a11fe11fed3e9add1e93dfe4a884ffe4add2e0d2e9a12fe11d0e9a33d9e9d311d80e9ad0e3838de9d9e9d0e9aa0e95e9ad0e900e91e80e9d3e9d2e9a16fe11d0e9acbcbd9e9dd11d80e9ad9a9ad16fe16fe85e9d8e9ad6e93cfe3e9aa0e9d94e9a0e900e9d3e941fe0e981e91a2e9a0d0d0e033d9d2e300dd03ee8d9e8d2e8d7e8aa0e8d8e1a1e0d0e81e9d4e801e9a6e09d9d5e0d06ee86e09e8d0e0aa0e03e9a11feae0d80e96e8,0xdd0aaaad30aaaad0e033aaaad2e300daa00eaa189f188f00d9fe4bfe179f002fe02fe16cf02fe16bf04bfe067fe00eab086fe065fe353fe013af381fe88aaaa7efe1e1ac5fe80010af77fe833bafe31fe31fe5afe831fe859fe1e09a311fe11fed0e09a9ad3dd1e0d6fe3d39393a6fe30eaad71e83bfe32eaa5e02e65e0aa07ee86e06e80eaa9a2e011feae0d0e090e0d8e80e011feaa02eaa9aaa9a4eaa02eaad2eaa1e092eaad7e600d195faaddfe3eaa00178f0016af3e00e3882eaad6e2a116f800109f95fe1e11e8d0aaaad02bf0aaaad1e0daaaad02bf0002bfd00dd189f188fd00d3e0dd0dd88aaaa62fe1e1a115f800108f5efe83efe8fefe0d8d881e0d6e0daaaad5e0dd000eaa00177f2e0d8feae083fe0e0cdfe0e0d009a2e011feae0dd1e0d98e86e0ce8d0e89a2e80d0dddddd00ddd0dd2e0d2fe0138f05e9a107f6e9adae9a11fe3e9a1e11fed11fe0d0d1e0dddd1e11fed00ddd0dd00e9aaefe0e085fe0a8fe0137f88a0fe8c8fe1e11fe9efe800106f0eef875fe872fe1e81e0d5e033d3d5e0d6e0dbe08880fe851fe7e083344fe3e0aa0e0dbe090e082fe3e01e84ffe2e0d6e0dddd5e0d6e8dce0d0e8aa0e89a2e011fe5e0d0e8902ee8105f001ee8d030d30d0d0e033ddd9d2e300dd383d8d00d3e0980e90e8cbfe9c7fe1e1a9dfe900104fbffe1e91e8ddaa3aadd39a31e09a3dd1e0d30e80e9d71e94,0xaaaad3008f008f3aabe91bbf3aaaa199f18bf180f33172f0e301fe3161fde97afe6e91eaf999a0e900e9d0e903e900e9d8e97eaa620fe20fe6aa91eaa2e61d4f9cccc1cefe2fe3eaa17ff620fe171f20fe6d7fecccc160f84fe66fe913bf9ccfe5e2a7cfe9cc979fec1fe9bcfe9973fe995bfe98efe0e99a9a1eaa11fe11fe1eaad0eaa00eaadaaaad01eaadd1eaadaa0e93eaa11fe902e99a99a4eaadc902e9d9d2eaa3008f008f3993eaa7e91ccf9d9d2e9d904eaaaffe33170f0e310fe3adfe153f2e99a4e9dce99bfe8e9d0e6d64caaaad60bfe0bfe6990eaa93e64c4c1cbf0e99a11e0bfe9a6d11e4c1c6fd0eaa1baf1aafaaaa198f18af17df60bfe16ff0bfe6166f4c4c87fea9fe99a1fea6fed01d10d2e10bfe9661fe94c99afec0fe3e9d19943fe1142fe96efed0e6d34edc33d5e903e91b9f311197f0dbfe0016ef3e09e92edc6e9d0e9aa0e99a90e00e9dc991e00e9d8e9d069fe0d69fe1edcd2edc9ddd9d90069fe93edcddaadaaddd69fe69fe1e069fe69fe991edc1b8f1a9f0e1fedefe0dafe0016df3e0151f99082fed00dd00945fe963fe90069fe3edc3e9dd993dfed049fe90d02feaaaad4bfeabaaaadab02fe02fe4bfedaaaad4bfe02fe02fe4bfedababd31feaaaa7ffe31fe02fe02fe4bfe7bfe31feabab99fe96fe31fe3ffe31fe8ffe1a1f189f188f4bfed02fe02fed4bfedababdddddd31fe31fe,0xaaaa1fdfe8feaaaae6fe1d6f001d1f1bef1adfaaaae0fe2e0abfe052fe1a1aaaaacafec6fe9a00c4fe5ffe9a93fe9a90fe1e1a9aae11fed6e11fe17feaaaa1fcf1e9ae7feaaaa1def1e9a1d5f17fe17fee4fe1bdf1acfaaaa19bf18cf0e9ad9a9a168f17fe17fed5feaafe144fa3fe136f9e9a9cfe6e9a3eaadcdc1eaa1edc6e61edc3eaadcfe00174f3e0d3fe6605e2a3edc2e138fe11e09a9a1eaa11fe11fe1eaadcaaaad0eaa90eaad01eaadd1eaad0eaa90eaad0aaaad6afe00aa8edc6afe6afe1e06afe6afe0eaa1eefaaaae5fe6afe006afe1edce3fedc9ddd9d1c6fd1bcf1abfaaaadffe0181f00173f3e0d6fed00dd0054fe0a2fe009feaaaac9fe09fe006afe2edc110fdc78fedc09fe09fedd09fe09fe0e7fd09fe50fe09febbfe070fe09fe0d0e6d301fe]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 33 = stop_d_9.length := by decide +kernel
def stop_d_10 := dS 7 [0x4302616]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 33) (nx := stop_x_9) (dH stop_P 187 66 [0xd11fe9a11fed9adcddcd9a11fe11fe9adddd9a11fe11fe9addcdcdddddddd9a11fed11fe9addcdcddddd89fed89fed1e9ad89fedcdcdd89fed89fed89fed89fed]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 14844109783307407600
def wit : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [11, 2]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [11, 2]⟩, ⟨.and, [14, 9]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 10]⟩, ⟨.and, [17, 13]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 32) (p1 := 48) (p2 := 57) (p3 := 61) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130696__k13

theorem PEqualNP.Outside.V_meta_130696__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14844109783307407600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14844109783307407600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130696__k13.upper, PEqualNP.Outside.V_meta_130696__k13.lower⟩
