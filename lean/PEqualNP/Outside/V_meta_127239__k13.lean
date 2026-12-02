import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127239__k13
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
def WT : Nat := 0xffffffffaaaaffaaffffffffaaaaaa00ffffffffaaa0aaa0ffffffffaa00aaaaffffffff55505550ffffffff0f0f0000ffffffff00ff0000ffffffaaaaaaaaaaffffff00aaaaaa00ffffff0055555500ffffff0000000000fffffafaaaaaaaaafffff0f0aaaaa0a0fffff0f055555050fffff0f000000000ffffccccffffccccffffaaaaffffaa00ffffaaaaffff0000ffffaaaaff00aa00ffffaaaa55550000ffffaa00aa00aa00ffff55ffaaaa0000ffff55ff00000000ffff5555ffff5500ffff5555ff005500ffff5544ffff5500ffff5500ffff0000ffff550055005500ffff3330ffff3330ffff00ffffff00aaffff0000aaaaaaaaffff0000aa000000fffcfcfcfffcfcfcfffafffaaaaaaaaafff0fff0aaa0aaa0fff0fff055505550fff0fff000000000ffeeeeeeffaaaaaaffcc5544ff005500ffcc0000ffcc0000ffcc0000ff000000ffaaffffaaaaaaaaffaaffaaffaa0000ffaaffaafaaafaaaffaaffaaaaaaffaaffaaffaa0000ffaaffaaff00aaaa0000ffaafaaaffaafaaaffaa5500aaaa0000ffaa0000aaaa0000ff55ff55ff550000ff55ff0055550000ff555555aa000000ff222222ffaaaaaaff0f0f0fff000000ff0aff0a0a0a0a0aff00ffffaa00aaaaff00ffff00000000ff00ffaa0000aaaaff00ff00ffff0000ff00ff00f000f000ff00ff00aa000000ff00ff0033003300ff00ff000f000000ff00ff000a000a00ff00ff0005000500ff00ff000000aa00ff00ff0000005500ff00aa00ff00ff00ff00aa00aa00aa00ff005500aa000000ff00550000000000ff000000fffafafaff000000ff550000feaefeaefeaefeaefeaafeaafeaafeaafcfcccccfcfcccccfcf00000fcf00000fcccf000fcccf000fc00f000fc00f000fafaffffaaaaaaaafafa0000fafa0000faaaffaafaaaffaaf5fff5ff00000000f5f5f0f0fffff0f0f5f5f0f0f5fff0f0f5f5f0f0f5f0f0f0f5f5f0f0f500f000f5f0f5f0f5f0f5f0f5f0f5f0f0f0f0f0f5f0f0f0f5f0f0f0f5a0f0a0f5a0f0a0f4f4f4f4f4f4f4f4f3f0f3f0f3f0f3f0f333f000f333f000f300f000f300f000f2f0f2f0faf0faf0f0fcfcfcf0fcfcfcf0f0ffff00000000f0a0f0a0ffaaf0a0f000fa00f000ff00eeeeffeeaaaaffaaeeeecceeaaaa00aaeeee0000aaaa0000eecceecceeeeeeeeeecceeccaaaaaaaaeeccccccaacc00cceecc0000aa000000eeaeeeaeeeaeeeaeee444444ee444444ee00cc00aa000000dddd0000dddd0000ddd0d0d055505050ddccddcc55005500dd00dd0055005500d0d0d0d0d0d0d0d0cfcf0000cfcf0000cf0fcc00cf0fcc00ccffccccccffccccccff0000ccff0000ccfcccfcccfcccfcccfc00f0ccfc00f0cceeeeee00aaaaaacceecceecceecceecccf0000cccf0000cccccccceeeeeeeecccccccccc888888cccccccccc008800cccccccc88000000cccccccc44004400cccccccc08000800cccccccc00cc88cccccccccc00008800ccc0c0c0ccc0c0c0ccc00000ccc00000cc00ff00cc00ff00cc00ff000000ff00cc00cccccc00ccccc8c8c8c8c8c8c8c8c4c4c4c4c4c4c4c4c000cc00c000cc00bb33bb33ff00aa00bb33bb33bb330000bb33bb33aa000000bb33bb330a000a00bb33bb330000aa22bb333333aa002200bb331133aa000000bb00bb00bb00bb00bb00aa00ff00aa00af0faf0faa00aa00af00af00aa00aa00aaffaaffaaff0000aaffaaff55005500aaffaaaaffffaaaaaaffa0f0aaffa0f0aaff5500aaff5500aaff0000ffff5500aaff0000ffff0000aafaaafaaafaaafaaabb0000aaff0000aaaaffffaa00ff00aaaaaaaaffff0000aaaaaaaaffaaaaaaaaaaaaaaaaaaffaaaaaaaaaa0a0a0000aaaaaaaa00aa00aaaaaaaaaa00000a0aaaaaaa00aaaa0000aaaa0000ffaa5500aaaa000055550000aaaa00000000aaaaaa888888aa000000aa880000aa000000aa00ffffaa00aa00aa00ff00aa00aa00aa00aaaa0000aaaaaa00aa00fffffaf0aa00aa00af00af00aa008800aa000000aa000000aa00aa00a8a8a8a8a8a8a8a8a0f0a0f0a0f0a0f0a0a0a0a0f5f5f0f0a0a0a0a0a0f0f0f0a0a0a0a050505050a000aa00f000ff00a000a000aa00aa0088cc88cc88cc88cc8888aaaa8888aaaa5fff5fff0a000a005f0f5f0f550055005f005f00550055005f0055005f00550055ffffff0000aaaa55ff5fff0000000055ff44cc55ff000055f5f5f500f0f0f055f500f0f5f5f0f05555ffff0000aa005555ff550000aa0055555555ffff000055555555aa00aa005555555505050000555555005555000055555050fffff0f055550000ffffaaaa55550000ffff00005555000055ff000055550000550000005544ffcc5500ff0055444444550000005500ffff550055005500ffaa0000aaaa5500ff00550055005500ff000000aa005500ff000000000055005f0055005f0055005500ffff550055005500ff005500550055005f005f00550055005500ff0055005500000055005500000055005500545454545454545451f350f055ff50f050f0f0f000f0f0f050f050f0faf0faf050f050f055ff50f050005000550055004ecc4ecc0a000a004c4c4c4c4444444444cceecc0000aa0044cccccc0000880044cc44ccffff44cc44cc44ccaa00aa00444c4c4c444c4c4c4400cc004400cc003c3c3c3c3c3c3c3c3bbb0aaa3bbb0aaa3b333b330a000a0033ff33ff0000000033f300f033f300f033f033f033f033f0333333333300000033333333220000003330fff03330fff033303030fff0f0f0333030303330303033222222ffaaaaaa32323232323232322a2a2a2a2a2a2a2a22aa00aaaaaa00aa2222ff22aaaaffaa22223322aaaaffaa22220022aaaa00aa1b331b330a000a00113333330000220011001100550055000f0f0f0f0a000a000f0f0f0f050005000f0c0c0c0f0c0c0c0f0505050f0000000e0c0e0c0a000a000ccc00cc0ccc00cc0c0ccccc0c0ccccc0affffff0a0a0a0a0aaa00aa0aaa00aa0a0a0000aaaaaaaa0a000a000f000f00050a050a050a050a05000f0000000f000500050005000500030003000300030002aa02aa02aa02aa00ffffff00f0f0f000ffffff000a0a0a00ff00ffffff000000ff00ffaaaaaaaa00ff00aaffffaaaa00ff0000aaffaaaa00fa00fafafafafa00f5f5f500f0f0f000f500f0f5f5f0f000f2f2f200fafafa00f0fff000f0f0f000f0f0f0aafafafa00f0f0f000fafafa00f0a0f000f0f0f000f000f0faf0faf000aaffaa00aaaaaa00aa22aa00aaaaaa00aa0aaa00aa0aaa00aa00aaffff00aa00aa00aaaaaa00aa00aa00aa0aaa0aaa00aa00aa00aaaaaa00aa0000aaaaaaaa00a0a0a0fff0f0f000555555000000000022222200aaaaaa000c0c0c000c0c0c000a000aaaaaaaaa0000ffffaaaaaaaa0000ffcc0000ff000000ffaa0000aaaa0000ff000000ffaa0000ff000000aa000000fafa0000fafa0000eeee0000aaaa0000eecc0000aa000000ccc00000ccc00000aaaa0000aa000000aa880000aa000000aa00aa00aa000000555500005500000055005500550000000a0aaaaaaaaa000000aaaaaaaaaa00000000ffffff0000000000fff0fff000000000ffaaaaaa00000000ff00550000000000aaaaffaa00000000aaaa00aa00000000aaa0aaa00000000055505550000000005500ff000000000000aaaaaaffffffffff00aa00ffffffff00aa00aaffffaaffaaaaaaaaffffaaaa00000000ffff555500000000ffff00ffaaaa00aaffff0000ffffaaaafff0f0f055505050ffaaffaaffaaaaaaffaaffaa55005500ffaaaaaaff000000ffaa5500ffaa5500ff55aa00ff55aa00ff555555ff505050ff330000ff330000ff0f0000ff0f0000ff0a0a0aff0a0a0aff00aa00ffffaaaaff00550055005500ff000000ffaa0000ff000000ff00ff00ff000000aa000000fef0fef0faf0faf0fcfcf0f0fcfcf0f0fcf4fcf4fcf4fcf4fcf0f0f0fcf0f0f0fcccfcccfcccfcccfafafafa00000000faf0faf0f0f0f0f0faf0f0f0fffff0f0f5f5f5f5fafafafaf5f5f5f5f5f0f0f0f5f5f5f500000000f3f3f0f0fffff0f0f3f3f0f0f3f3f0f0f3f30000f3f30000f3a2a2a2f3a2a2a2f2f2f2f2f2f2f2f2f0f0f0f00000f000f000f000ff00ff00eeeeccccaaaa0000eeee00eeaaaa00aaeeeceeecaaa0aaa0eecceeccaaccaacceecc44ccaa000000ececececececececeaeaeaeaeaeaeaeaddddcccc55550000cfcfcccccfcfcccccf00cc00cf00cc00cecececececececececccecc0a000a00cccceeee0000aaaacccceecc0000aa00cccccccc88cc00cccccccccc88880088cccccccc44cc44cccccccccc0000cc00cccc44cccccc44cccc44cc44cc44cc44cc444444cc444444c4ccc4ccc4ccc4ccc0c0ccccc0c0ccccbbbbaaaaffffaaaabb33bb33aaaaaaaabb33bb330000aa00b0b0b0b0b0b0b0b0af00aa00af00aa00aaffffffaaaaaaaaaaaaffff00000000aaaaffaa0000ff00aa88aa88aa88aa88aa00bb00aa00ff00aa00af00aa00af00aa00aa00fa00fa00aa00aa0055005500aa00a000ff00f000aa005500aa005500aa000000ff00ff00aa000000ff005500aa000000aaaaaaaaa0a0a0a0a0a0f0f08a8a8a8a8a8a8a8a8888aaaa0000aaaa55ffffff0000000055ffaa0055ffaa0055ff55ffaa00aa0055ff50f055ff50f055ff00aa55ff00aa5555ffff000000005555ff550000000055555500555555005500ffaa5500ffaa5500ff00550000005500aa005500aa0050505050505050504c4c4c4c4c4c4c4c44cc44cc4444444433cc33cc33cc33cc33aa22aa33aa22aa33333333aa00aa0033332222ffffaaaa0f0f0f0f0f000f000f0f0f0f0a0a0a0a0f0c0f0c0f000f0000ffaaff0000aaaa00ff00ffff00ff0000ff00f0fffff0f000fafafa00fafafa00f050f000f050f000aa00aa55aa55aa0000ffffffff00000000ffff0000ff000000ffff0000aa000000ff00ff00ff000000ff00aaaaffaa0000aa00aaaaaaaa0000aa005500ff000000550000005500ffffffffaaaa00aaffffff00ffff0000ffff0000ff000000ffccffccffccffccff30ff30ff30ff30ff0c0c0cff0c0c0cff0aff0aff0aff0aff00ff0055000000ff00ff0000000f00fcfc0000fcfc0000f0f00000f0f00000f0c0f0c0f0c0f0c0eeecececaaa0a0a0eecceeccffccffcceecceecceecceecccccccccc88cc88cccccccccc000c0c0ccc0ccc0ccc0ccc0cbb333333aa000000aaffaaffaaaaaaaaaaffaaaaaaffaaaaaaaaffffaaaaaaaaaaaaaaaa0000aa00aaaaa0a0fffff0f0aaaa8888aaaa0000aaaa0000aaff0000aaaa0000aa000000aa00aa00ffffaa00aa00aa00aa000000aa00aa000000aa00aa00a000aa00a000a0a0f0a0a0a0f0a055ff55ff55ff000055ff00ff555500005555aaaa5555aaaa55554444555500005500ff000000ff0055005500ff00ff00550000005500000044cccccc44cccccc44cc44cccccccccc44cc44cc00cc00cc444c444c444c444c22002200aa00aa0000ff55ff0000000000ff00ff00aa00aa00fcfcfc00fcfcfc00f0faf000f0faf000f000f0fff0f0f000f000f050f050f000f000f000f0f0f000000f00ff00ff0000000000fafafafaffffffffffaaaaaaffffaaaaaaaaaaaaffff00ffffff0000ffff00ff00000000ffff0000aaaa0000ffff000055550000fff5f5f5fff0f0f0fff0fff0faf0faf0fff0f0f000000000ff55ff55aa00aa00ff55555500000000ff00ff00ffaaffaaff00ff00aaaaaaaaff00cc00ff000000faf0f0f0fff0f0f0f0f0f0f0faf0faf0eeeeeeeeeeeeeeeeeeccccccaa000000cf00cf00cf00cf00ccccffcc0000ff00cccccccccccc0000ccccccccc0c0c0c0cccccccc00888888cccccccc0000cccccc000000cc000000aaffaaff00000000aaff00ffaaaa0000aaaaaaaaffaaffaaaaaaaaaaa0a0a0a0aaaaaa00aaaaaa00aa00aa000000000055f050f055f050f05555ffff5500ff0055555555505050505500550055000000550050005500500033ff000033ff0000333333332222222233333333220022000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0ccc0ccc0ccc0ccc0c000c000c000c000aaa0aaa0aaa0aaa00eeeeee00aaaaaa0000fff00000fff00000ffaa0000ffaa0000aa00ff00ff0000000000ffffaaaaffffffff0a0a0a0affffffff00aaaaaaffffff00ffffff00ffff55ffaa000000ffff5555aaaa0000ffff00aaffff00aafff00000fff00000ffccccccff000000ff000000ff005500fc0cfc0cfc0cfc0cf000ff00f000ff00ee00ee00aa00aa00afafafafaaaaaaaaaaaaaaaafffafafaaaaa0000aaaaaaaaaaa0a0a0fff0f0f0aa00aaaaaa00aaaaa0a0a0a0a0a0a0a055ff55ff550055005555ff550000ff0033003300ff00ff0000ff0000ffff000000ff000000ff000000a0a0a000f0f0f00000aaaaaaaaaaaa00000000ccccccccffffffff55550000ffffccccffff0000ffff5500ffff5500ffccffccff00ff00ff000000ffff0000fc00fc00fc00fc00faf0faf0fafafafaf500f500f500f500cccccccccc00cc00cccccccccc000000c0c0c0c0c0c0c0c0afafaaaaafafaaaaaeaeaeaeaeaeaeaeaaaaaaaafffffafaa0a0a0a0aaaaaaaa888888888888888855ff55ff55000000555555550000550033330000ffff0000222222222222222200ffffff0000aa0000000000fffff0f000000000fff0f0f0fffffffff0f0f0f0ffffffff0000aaaaffff55ffffff0000ffaaffaa00000000ffaa0000ffaa0000ff55ff5500000000ff550000ff550000ff005500ff000000ff000000ffaaaaaaaa00aa00ff00fa00aa00aa00ff00aa00554455445500550055005500000000003330333033303330303030303030303000f000f000f000f0f2f2f2f2fafafafaf0f0f0f050505050bb33bb33aa00aa00aaaaaaaaaaaa0000aaaaaaaaaa0000005555ffff0000aaaa55505550555055503300ff003300ff000f0f0f0f000000000000ffff0000aaaa0000cccc0000cccc00000000ffaaffaaffffffffaaaa0000ffff000000000000ffccccccffccccccf000f000f000f000aa000000ffff0000a2a2a2a2a2a2a2a25555505055555050555050505550505000f0f0f000f0f0f00000ffff0000000000000000aa00aa00ffffffff0a000a00ffffffff0000aa00fff0fff0fff0fff0ff00ff000000ff00f300f300f300f300ccc0ccc0ccc0ccc0aaff0000aaff0000aaaaa0a0aaaaa0a0aaa0a0a0aaa0a0a0aa88aa88aa00aa00a0a0aaaaa0a0aaaa333300003333000000f000f0f0f0f0f0ffffffff550055004444444444444444aaaaaaaa0000aaaa55ffffff0000aa0030f030f030f030f000cc00cc00cc00ccfa00fa00fa00fa00f0f0faf0f0f0faf0eeaaeeaaeeaaeeaaaa00aa00aa00ff00113311330000000000ffffff0000000000aa00aaaaaaaaaaaaaaaaaaffffaaaaa0a0a0a0f0f0f0f055aa55aa55aa55aa00ffffff00aaaaaafff0fff0f0f0f0f0faf0f0f0faf0f0f0f0f0f0f0fffff0f022aa22aa22aa22aa0f000f000f000f000a000a000a000a0055555555555500000000aa000000ff00ff00ff00ff000000ff00f000ff00f000aa000000ff000000f5f5f5f5f0f0f0f0ffffffffaa000000ffffffff0000ff00ffaaffaaaaaaaaaa33003300330033000000aa000000aa00ffffaa00ffffaa00ffff5555ffff0000aa00aa00aaaaaaaa5555555555000000aaa0aaa0aaa0aaa00f0f00000f0f000022222222aaaaaaaa00cccccc00ccccccff00ff0055005500cccccccc880088000000000055005500ffaaffaaffaaffaabb33bb330000000000000000ffff0000ffffffffff00ff00cccc0000cccc0000aa00ff00aa00ff00cccccccc44444444aaaaffaaaaaaffaaaaaa0000ffff0000fafafafafafafafaeeeeeeeeaaaaaaaaaaaaaaaaaa00aa0044cc44cc00000000ff00aa00ff00aa00ff005500ff005500fcf0fcf0fcf0fcf0555555555500550000aa00aa00aa00aaff55ff55ff00ff00ff555555ff000000fcfcfcfcfcfcfcfcf5f5f0f0f5f5f0f055555555aaaaaaaa0c0c0c0c0c0c0c0cff00ff00aa00aa00fffff0f0fffff0f0ffffffffffff0000f0f0f0f0fafafafa55ff000055ff000000ff00ff000000000a0a0a0a0a0a0a0a50f050f050f050f0aa000000aa000000ffaaaaaaffaaaaaacccccccc00cc00cceecceeccaa00aa00aaaa00aaaaaa00aaaaaaaaaa00000000cccccccc888888885555000055550000cc00cc00cc00cc00ffffaaaaffffaaaa5500ff005500ff0044cc44cc44cc44ccffffffffff000000333333330000000000000000aaaaaaaa0000aaaa0000aaaaff00ff0000000000fff0f0f0fff0f0f000000000ff00ff00faf0faf0faf0faf0ffffffffaaaaaaaaaaaa0000aaaa0000555555550000000000aaaaaa00aaaaaa5500550055005500aa00aa00ff00ff00ffffffffaa00aa0055ff55ff000000000000ff000000ff00aa00aa00aa00aa00ff000000ff000000cccccccc00000000ccccccccccccccccffff0000ffff0000ffffffff00000000f0f0f0f0f0f0f0f0ff00ff00ff00ff00aaaaaaaaaaaaaaaa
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
def s0_d_2 := dS 97 [0x6a04d035ce5230fe523aae5235e2e23f9dfd53bae0230372f23cfd0230f2e230a1e53051a2f305a82f30573e365d0ad23]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s0_P 0 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 15 = s0_d_2.length := by decide +kernel
def s0_d_3 := dS 80 [0x4d05246a05240529a40b5d524dfd0524f905240524b4e6d052491d052425d0524050ad2465d0524]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 15) (nx := s0_x_2) (dH s0_P 0 18 [0x2ddddd1ddddddddd0d]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 12 = s0_d_3.length := by decide +kernel
def s0_d_4 := dS 4 [0x523]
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
def s1_d_1 := dS 10 [0xe2e220a1e2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s1_P 0 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := by decide +kernel
def s1_d_2 := dS 24 [0x4d0230b5d2391d02300ad23]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (dH s1_P 0 2 [0xdd]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := by decide +kernel
def s1_d_3 := dS 4 [0x523]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (dH s1_P 0 4 [0xdddd]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 2893606913523066920
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,32]
def s2_QM : List Nat := [1,2,4,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 63 2 6 64 65 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1]]
def s2_d_1 := dS 13 [0xf925d265de6d2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s2_P 0 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := by decide +kernel
def s2_d_2 := dS 23 [0xf9053e6d05325d02365d023]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (dH s2_P 0 4 [0x10dd]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := by decide +kernel
def s2_d_3 := dS 4 [0x523]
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
def s3_d_2 := dS 4 [0x523]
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
def s4_d_1 := dS 10 [0xa2e22573e2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s4_P 0 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := by decide +kernel
def s4_d_2 := dS 22 [0xf9523524b325d52350ad23]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (dH s4_P 0 2 [0xdd]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := by decide +kernel
def s4_d_3 := dS 4 [0x523]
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
def s5_d_2 := dS 4 [0x523]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s5_P 0 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 166072770328658510
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s6_B s3_B s3_L (by decide +kernel)
def s6_Z : List SliceD := [(71777214294589695,3,[1,0,2],false),(1085102592571150095,3,[0,1,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,64,512]
def s6_QM : List Nat := [1,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1]]
def s6_d_3 := dS 13 [0x51d0524f90514]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s6_P 2 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 2 = s6_d_3.length := by decide +kernel
def s6_d_4 := dS 5 [0x5214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 2) (nx := s6_x_3) (dH s6_P 2 4 [0xd0d1]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 182398568089780872
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
def s7_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,7,9],[0,1,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,128,512]
def s7_QM : List Nat := [1,2,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 8191 3 13 8192 67117057 549755813887 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_4 := dS 5 [0x5214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s7_P 1 1 [0x8e]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 252205427482166144
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[7,8,9],[0,1,2,3,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [128,256,512]
def s8_QM : List Nat := [1,2,4,8,16,32,64,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 8191 3 13 8192 67117057 549755813887 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_5 := dS 5 [0x5214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s8_P 1 1 [0xeee]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 274160810678158286
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s9_B s4_B s4_L (by decide +kernel)
def s9_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,64,128,256,512]
def s9_QM : List Nat := [1,16,32,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 := dS 5 [0x5214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s9_P 1 1 [0x6e]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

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
def s10_d_5 := dS 5 [0x5214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s10_P 1 1 [0xcee]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 572528838726256626
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (14757395258967641292,4,[2,0,3],false) := mkSlice (w := 2) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (12297829382473034410,3,[3,1,2],true) := mkSlice (w := 1) s11_B s5_B s5_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[2,0,3],false),(1085102592571150095,3,[3,0,1],false),(12297829382473034410,3,[3,1,2],true)]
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
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(2,0,1)]),(1,[(3,0,1)]),(1,[(0,1,2)]),(0,[(2,0,2)]),(0,[(2,0,1),(1,2,3)]),(1,[(3,0,1),(2,2,3)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,16,32,64,128,256,512,1024]
def s11_QM : List Nat := [1,4,8,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 10 10 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,2,3,1,4,5,8,9,6,7]]
def s11_d_2 := dS 16 [0x25d2e5d365d2fdd3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s11_P 10 2 [0x76]) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 2 = s11_d_2.length := by decide +kernel
def s11_d_3 := dS 30 [0xf952e5d4f952fdd4052e5d4052fdd4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 2) (nx := s11_x_2) (dH s11_P 10 4 [0x76dd]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 4 = s11_d_3.length := by decide +kernel
def s11_d_4 := dS 49 [0x50d05215052152d5ca052150805215f95214f905215524b14]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 4) (nx := s11_x_3) (dH s11_P 10 23 [0x9811dd2254254dd30212211]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 7 = s11_d_4.length := by decide +kernel
def s11_d_5 := dS 5 [0x5214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 7) (nx := s11_x_4) (dH s11_P 10 21 [0xd1d13e01e32d2d1ddd21332e]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 646276407923050744
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,16,32,64,128,2048]
def s12_QM : List Nat := [1,2,4,256,512,1024,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_3 := dS 5 [0x5214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s12_P 1 1 [0x0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 1152376138517843966
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
def s13_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048]
def s13_QM : List Nat := [1,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 := dS 5 [0x5214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s13_P 1 1 [0xbe]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 1781200831592798392
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,16,32,128,2048,4096]
def s14_QM : List Nat := [1,2,4,64,256,512,1024,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_5 := dS 5 [0x5214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s14_P 1 1 [0xcee]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 3380566053639302890
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s15_B s3_B s3_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(17361641481138401520,3,[0,1,3],false),(18374966859414961920,3,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192]
def s15_QM : List Nat := [1,4,16,256,4096,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 4 4 127 9 7 128 72624976668147841 9223372036854775807 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,3,2]]
def s15_d_4 := dS 8 [0x5f2d215]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s15_P 4 1 [0x2]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 1 = s15_d_4.length := by decide +kernel
def s15_d_5 := dS 5 [0x5214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 1) (nx := s15_x_4) (dH s15_P 4 7 [0x322d9e1ae]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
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
def s16_d_3 := dS 5 [0x5214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s16_P 1 1 [0x0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 12162156373492672712
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s17_B s5_B s5_L (by decide +kernel)
def s17_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,6,7,11,13,15],[0,1,2,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,64,128,2048,8192,32768]
def s17_QM : List Nat := [1,2,4,16,32,256,512,1024,4096,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 := dS 5 [0x5214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s17_P 1 1 [0xe]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 17886906704432140
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,2,6),(3,7,15),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s18_B s10_B s10_L (by decide +kernel)
def s18_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,10,11,15,16,17,18,19,20,21],[0,1,4,5,6,7,8,9,12,13,14,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,8,1024,2048,32768,65536,131072,262144,524288,1048576,2097152]
def s18_QM : List Nat := [1,2,16,32,64,128,256,512,4096,8192,16384,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_6 := dS 6 [0x52145]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s18_P 1 1 [0x22ee]) s18_cfg (LevelN_nil true s18_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)

def s19_T : Nat := 166247171770720492
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (71777214294589695,6,[1,0,2,4],false) := mkSlice (w := 0) s19_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (12297829382473034410,6,[1,3,2,4],false) := mkSlice (w := 1) s19_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (12249977906276641280,4,[2,1,4],false) := mkSlice (w := 9) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_6 : SliceProp true s19_R s19_T (67555025218437360,3,[1,0,4],false) := mkSlice (w := 4) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_7 : SliceProp true s19_R s19_T (71776119077928960,3,[1,0,2],false) := mkSlice (w := 16) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_8 : SliceProp true s19_R s19_T (723401728380766730,3,[4,1,3],false) := mkSlice (w := 1) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_9 : SliceProp true s19_R s19_T (1085086035472220160,3,[0,1,3],false) := mkSlice (w := 16) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_10 : SliceProp true s19_R s19_T (9838263505978427528,3,[4,3,2],true) := mkSlice (w := 3) s19_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_11 : SliceProp true s19_R s19_T (13889313184910721216,3,[4,3,0],true) := mkSlice (w := 6) s19_B s5_B s5_L (by decide +kernel)
def s19_Z : List SliceD := [(71777214294589695,6,[1,0,2,4],false),(12297829382473034410,6,[1,3,2,4],false),(18446462603027742720,5,[0,1,2,3],false),(14355442858917939,4,[0,2,4],false),(3674993371882992384,4,[0,2,4],false),(12249977906276641280,4,[2,1,4],false),(67555025218437360,3,[1,0,4],false),(71776119077928960,3,[1,0,2],false),(723401728380766730,3,[4,1,3],false),(1085086035472220160,3,[0,1,3],false),(9838263505978427528,3,[4,3,2],true),(13889313184910721216,3,[4,3,0],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_11
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(2,[(2,1,3)]),(0,[(0,2,3)]),(1,[(3,2,3)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,5,6,7,13,15,17,18,19,22,25],[0,1,4,8,9,10,11,12,14,16,20,21,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,8,32,64,128,8192,32768,131072,262144,524288,4194304,33554432]
def s19_QM : List Nat := [1,2,16,256,512,1024,2048,4096,16384,65536,1048576,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 15 15 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[10,3,11,1,5,9,0,8,4,2,6,13,7,14,15,12],[17,18]]
def s19_d_4 := dS 10 [0x51d02cdd45]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s19_P 15 0 []) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 1 = s19_d_4.length := by decide +kernel
def s19_d_5 := dS 39 [0x51d05bdd24651dc1d0245052cdd14651d029a45]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 1) (nx := s19_x_4) (dH s19_P 15 22 [0x210221e010e2002a2a4a0d114e01]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
theorem s19_n_5 : 4 = s19_d_5.length := by decide +kernel
def s19_d_6 := dS 51 [0x3c05214605bdd2146c1d05214651d0524504d0521460529a146]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 4) (nx := s19_x_5) (dH s19_P 15 85 [0x52e23a3a2551e0a4e250023e50e1a0e7227a1a0106e72210e06a14e02e10e42e24e025a2dd5e14a11be405ee13e02e50e13e85e099d1e83e1d15e28e0]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_x_6 := toC16 s19_d_6
theorem s19_n_6 : 6 = s19_d_6.length := by decide +kernel
def s19_d_7 := dS 6 [0x52145]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := levelStep_fast (nl := 6) (nx := s19_x_6) (dH s19_P 15 22 [0x1e6d99d1e6d9911d1e6d1d103ee3]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_l_7 (by decide +kernel)

def s20_T : Nat := 252428628342656640
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s20_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (281470681808895,5,[1,3,0,2],false) := mkSlice (w := 0) s20_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (6148914691236517205,5,[3,1,2,4],false) := mkSlice (w := 0) s20_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (12297641735351828480,5,[1,2,3],false) := mkSlice (w := 17) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (361700864190383365,4,[3,1,4],false) := mkSlice (w := 0) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SliceProp true s20_R s20_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_7 : SliceProp true s20_R s20_T (187647121205930,3,[1,3,2],false) := mkSlice (w := 1) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_8 : SliceProp true s20_R s20_T (9838263505978427528,3,[2,3,4],false) := mkSlice (w := 3) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_9 : SliceProp true s20_R s20_T (12249977906276641280,3,[4,2,1],true) := mkSlice (w := 9) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_10 : SliceProp true s20_R s20_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_11 : SliceProp true s20_R s20_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s20_B s8_B s8_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false),(281470681808895,5,[1,3,0,2],false),(6148914691236517205,5,[3,1,2,4],false),(12297641735351828480,5,[1,2,3],false),(361700864190383365,4,[3,1,4],false),(1080880403494997760,4,[0,1,4],false),(6124988953138320640,4,[1,2,4],false),(187647121205930,3,[1,3,2],false),(9838263505978427528,3,[2,3,4],false),(12249977906276641280,3,[4,2,1],true),(13889313184910721216,3,[0,3,4],false),(18446462603027742720,6,[0,1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_11
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[(0,1,2)]),(11,[(1,1,2)]),(0,[(2,0,1)]),(11,[(2,1,2)]),(11,[(3,1,2)]),(0,[(0,0,2)]),(11,[(0,1,3)]),(11,[(1,1,3)]),(11,[(2,1,3)]),(11,[(3,1,3)]),(11,[(0,2,3)]),(11,[(1,2,3)]),(11,[(2,2,3)]),(0,[(3,1,2)]),(11,[(3,2,3)]),(3,[(3,0,1)]),(3,[(0,0,1)]),(6,[(1,0,1)]),(11,[(0,1,2),(1,1,2)]),(3,[(2,0,1)]),(5,[(1,0,1)]),(3,[(0,0,2)]),(4,[(0,0,1)]),(0,[(0,0,2),(1,1,4)]),(11,[(0,1,3),(1,2,4)]),(0,[(0,0,2),(2,1,4)]),(11,[(0,1,3),(2,2,4)]),(3,[(1,0,2)]),(11,[(2,1,3),(3,1,3)]),(3,[(1,0,1)]),(3,[(3,0,2)]),(0,[(0,1,2)]),(3,[(0,1,2)]),(3,[(1,1,2)]),(5,[(1,0,2)]),(4,[(0,0,2)]),(0,[(0,2,3),(2,0,4)]),(3,[(2,0,1),(2,2,3)]),(3,[(0,0,2),(1,1,3)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[7,9,10,11,14,15,23,24,25],[0,1,2,3,4,5,6,8,12,13,16,17,18,19,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [128,512,1024,2048,16384,32768,8388608,16777216,33554432]
def s20_QM : List Nat := [1,2,4,8,16,32,64,256,4096,8192,65536,131072,262144,524288,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 50 50 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[5,4,6,3,10,1,8,28,17,20,16,12,14,13,32,31],[30,18,19,35,34,26,9,27,43,7,33,44,45,46,37,56],[59,40,65,0,2,21,47,53,55,72,140,36,41,48,51,69],[108,109,139,24,39,52,60,64,66,68,71,73,81,92,116,128],[134,141,143,148,196,23,54,57,61,62,63,67,75,76,80,84],[86,87,90,97,110,113,114,115,117,118,119,120,121,123,127,129],[131,135,136,137,150,176,11,15,22,25,29,38,42,49,50,58],[70,74,77,78,79,82,83,85,88,89,91,93,94,95,96,98],[100,102,103,104,105,106,107,111,112,122,125,126,130,132,133,138],[142,145,146,147,151,152,153,154,155,156,157,158,159,162,163,164],[165,166,167,169,170,171,173,175,178,181,195,199]]
def s20_d_3 := dS 24 [0x1c9fd2141cea1c941c283e14]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s20_P 50 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 3 = s20_d_3.length := by decide +kernel
def s20_d_4 := dS 242 [0x1805b2e256be5214558d73d52451cac21c951c5921c959fd5271561d73d05451c0ea7150ea7103d55ea71c951c0ea14560d73d524560d534e14518521dea15521dea71522d21dea1451c6a21c955283e715180520ed518d2d5232d595d567d1451895d5232d51c09a1c857bd521c951c29a1c95567d3b2f145]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 3) (nx := s20_x_3) (dH s20_P 50 8 [0xbc4cd24cd34fed]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 26 = s20_d_4.length := by decide +kernel
def s20_d_5_0 := dS 1497 [0x103d460e1e592146059c2e21460172f5214605882f214614d0592452be059524698d059545afd05245afd059524673d0595246059534e1461c059214618ac059526ac059527661dc1d0514661d09b514661dc8d0514661d089d514661dac0595461805ea1505ea71505ea7146050b2fea14609b5ea1460595ea146022dea145180595ea160595ea71605922dea146c8d05ea146089d5ea14660dc1d5214660d9b5214650d60d59524660dc8d5214660d89d5214660dac59524660d61d59514668d60d5214660d5ea14560d52ea14660d595ea14659521d271650d59521d24659521d252d4661d521d14561d59521d14668d521d2146521dea145521d2ea14659521dea14643d05e9d24609b5e9d24643d0521ed4609b521ed46a0e9b521461c6a027166a027103d6686a527166a5271c9687e052716052710ed61c6a0214605210ed466a0567d1466a05e9d451805232d51805232d460595232d46186a05232d6d2d9b52146186ad2d52166ad2d52716d2d5293e146d2d5232d1466a95d527166a95d5f2d14695d5232d1467bd05271605271dd2f6059a71c861c029a716029a7103d668529a716529a71c967bd0521461c029a1460506dea14639e5206d1465206d2b2f1460567d1450567d9a14604dd59a14605ea145022d9a1454c59a145186a059a166a059a7166a0506d146d2d59a1457be051450544e145012e544e146,0x1c0521c86052c92f7160ae0527161c052103d61c521c95d9e05214605b2e21464dd5192f214614d0182f214614d02141e2f643d14d02146e6e022d21460772f22d214643d022d214643d78d0214678d0214ee2f643d0224e1463be05214658dc1d52146052f92f146052e92f14605f2da3e14605482f214614d09b2146022d9b2146fae0521464c9b52146052fa2f14658d9b52146f3d73d0524673d05f2d246052ea2f146f3d0554e1461cac02716ac027103d6ac5271c961cac0214651d73d0524643d98d0514643d05add14698d09b514609b5add14651e9b521461c059271605927103d6595271c960592]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_0 : LevelN true s20_T 5 s20_d_5_0 := levelStep_fast (nl := 26) (nx := s20_x_4) (dH s20_P 50 295 [0xdb02301ecbfb00fe6b4c2233553c3cd0e3b3110404044001d133c1300440e0401fe05d44135acfb0d4a4aac5fc00fe011fedd0e4a2bec0e4544b4b130e13042600440e26404062042645cdc0e010fefa8b000e2011c5c0d11c9a1e00e9add077d9a8b47aa07aa4e0733fe070efe407cc4bd7aa10adc20b0bd1d3175a75a770b0e70b0b1aa5a0efe25a5a60e5a0b2e5a1aaaa1dd5adaaaa0e5a76b02fadd3230dfe2300d131eb1e01e10e4001e50e05b3c145b77373d4772d1dbc5dbd4c55d5d077aa731aa0e7d0e1de09e71100441e011]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_1 := dS 19 [0xdae0527160872f52716]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_1 : LevelN true s20_T 5 s20_d_5_1 := levelStep_fast (nl := 26) (nx := s20_x_4) (dH s20_P 76 5 [0x80e3b35]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5 : List (List Nat) := (s20_d_5_0 ++ s20_d_5_1)
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := (LevelN_append s20_l_5_0 s20_l_5_1)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 152 = s20_d_5.length := by decide +kernel
def s20_d_6 := dS 1193 [0x5582f2146052197d514d0214514d052146022d2145022d521464c5214578d05214605224e14658d52145f3dc1d052147c1d05f2d21470672f52146052a3e1468ee5214550d09b52147f3d09b5214709b52152d4709b5f2d214773d05214605254e14618ac05216ac052716ac0527147ac09b52147ac05682f21470520a2f14651dc1d05214751d09b5214751dac052460521e4e50595214605216d2f598d0514505add14509b5212ed4751e52145180595216059527160595271473c0595214750d05952460595252d46c1d059521470599b52147059522ed46c8d05952147089d5952147ac052146ac0595246ac0595214761d0514561d059514668d0595214705ea145052ea1460595ea14605952ea14760d5214560d595214659521d214604d09b5214705982f21505e9d2450521ed45a0e52145186a052166a0527166a05271476a50d051466a05f2d1466a09b521476a059521476a04d051466a05293e14705232d1466a05232d14768d0521460529a146d2d521456ad2d521466a95d52146180529a160529a7160529a7147052cdd9a14749e05214605206d14605206d9a147f3d059a146059a152d4609b529a147059529a1476a059a1460b5d9b521470b5d59a1466a052146052184d5012e5214605282f214629052146057dd2146f9059a1460272f5214605a2e2146e6d059a146cfd05214605f2e214605e82f215,0x472f5214605782f214605271505271c861c0527160527103d668527155271c950521c8461c052146052103d4668521450557d21460e1e5214605c2e2146d1d52145c9e0521460521b2f1460521d4e504dd521460]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 152) (nx := s20_x_5) (dH s20_P 50 1874 [0x5ee122d204fe0e20b0bd4a4ad2d11ddddd13e20e0a4addd62265a5a0a0afa33fa66d5addddd5a2e245346fe45fe1a19fe305ee01e501ee1de04d4d017fe5e001ee1be04d4d3e003ee1be04babad3e003ee11e05b016fe03cfe3e05b002202fe2e6a04e2a00dd00eb0dd1e05dd50eb002214fe0e338fe22ad413a533554d423004403e42e0221e43e01e41e00ffe0d2e113fe1045dada0e2a3bfe340413a15fe3e020a1e0d01e42e01e10e4bc1e433afefadd0e05335444e0d3e03131d440440039fe12fe1e05334046b1e41140e344001e1a2e04e45e13e21e13e246a6ad1e20e1db01ee1dd411e4d6a6a4d224db1e40e3a6ad4d1e4fa334dcaca0e42e13e05b1e05b0032377006e1a1e05dd50e0deb0dd0e0eb00dd3230e71a53355d4504d41651a1a0e03e40e653350444e6005335444e06bd0043e00cfe0031d13d30e740040cfe040167e0dd0d0e15e0d440e00e4d5e4d775baba0e41e0416dd4d6e0d11e401e40eda1e030fe43e0d0e40e11e01e41e2a0e00e42e12e3abe01e51e03e1de33e053355e0d0d1e10a0a1e10a0a1e11e0a0053357e07e13e25332eca7e10eca3351e21e13e20e41e13e677fafa770e04e60032e42e11e2dada222e43351e21133446e1221eba1e21e1baba22111e20e41e13e600fafa000e16003e6006060e12e066113a3a1e10e3a53355e0663e11e3a0053351e0be12e26e51e21e103ee3,0xe45e1be06ffeeaea6bfe1e004ee1ca5340d0d306efe04d1132fe880e54485441e82e5044004e4a2a2e5400d554d7e41e6a3e25e11e31e203ee13554046afe0068fe5350d035ddd005043d5369fe005d0d3991e59dd5963fe08fe1e2c1e92e50440997a7a13311a2e5400d55d6e43e7b3e00c002e20c1e04e26e90e08cdd002d0e28c53351e03e29d426533550e9447a4430043353e01e407e4343441412ca588d05880e8aac43e04057fe4ce01e55e01e5be2000e42e01e8441e06b005fe04e22e0abe01e55e0de23e04d462fe1e058feae20dee04d461fe3e003ee135dd9360febe0431fe4d3e003ee1000c3e00c1e054fe051fe04e20e4a0e26e8008c0e0dd0e08c53351e053fe050fe02e2d3e231afe22807fed533550e8026fe20a23350413ddd4d420a442e0443e220fe7c5e44e0d6e4d0e0444e26c3555fe422fe38a20a08fe05329fe25fe00e821fe300d3e4d0d042e268528fe23fe1ffe4a4a5827fe4ffed0dd31efefa20a0e02e4221e901e44e60006fe41e204fe6442e0dd0e042264e0d4b4bd1e00fee10006fe0e0d4b4bd0d000b0b1c11dfe14cfe4bfe1c13e06b05fe0041cfe4afe15fe05fe0020a0d9a9add49a9ad4008b49a9ad400d00e4d4aa9a9a2e7aa447aa4470043351e049a9a2e046e03e434410440dd0e40040dd9a9ad440e01e7aa1bfe4dfe749fe47feaa71e43e0404efe48fe3e25e1d4a4ad1e2,0xe51e01e55e05e202e55e0551e05e233ae01e51e03e29e34e0550e050e0d03fe01fed71fe50fb3232558a55d67fe5ffe550afe544fe00fe5570fe5cb300350afe003fed055233203030afe57a7ad001fe05566fe5efe5d5543fe36fe323255332e21e51e21e53b42fe5c3b220e37e21e3226e32e2b1e51e365fe225dfe5d1e52b41fefc2b7e02e1b0e50e05e41e1b8a558a558a8a64fe07fe18feec58a0e53e8a7a7a04405513310e7a1e57a500e7a1e40e7a1e45cfe42e63e25e11e31e205ee100556e02e501eea50e4d42afe3eeada0e545bfe441e54002afe3e41edaba50eba0e54400d3e455445afe46e63e25e11e31e203ee10e00e2a1e03e6a1e07e102e52e02e1a009e1be01e55e01e5be17e0cc053356e0cc6e13d110043357e07e1be01e55e0de27e0de2d4d409fe5e02e6004d42bfe1e009fe02e41e25334045e04e6de04d4d4e024fe00de21e04d46dfe5e035fe1e43354e06b0e47e2de041b46cfe4e00dfe01ee11e0dd1e053351e07e10043352e0443e0d4001]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_x_6 := toC16 s20_d_6
theorem s20_n_6 : 129 = s20_d_6.length := by decide +kernel
def s20_d_7 := dS 218 [0x96d052146180521505271505271463c05214605bdd214650d052146f3d052146052152d4605f2d2146c1d05214609b52146ac05214651d05214605212ed460595214604d0521466a0521460529a1460b5d52146ca05214608052146f9052146e6d05214625d05214665d052146]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := levelStep_fast (nl := 129) (nx := s20_x_6) (dH s20_P 50 948 [0x1d51e0337e0d0e0d8e100331e0d508ee042efe407fed0d2e0d0d2e004fe1e0fc001e234e2dce200ee0510ebb6e059febbbb0c2e03efe3e1d1d02ee1d0e136e1335e54d4d332e5426fe41dfe1e4de30e5d0e500e510e5d0e50e3d158e32e52e3dddd53e306fe52fe23fe1cfe19fe17fe11fedc0e5d0e500e510e5d0e50cee30d99dd4992e0499d025fe0e07c6c00e4006992e204406244225d1e95424fe7c6c00fb4d4002e2343622de0d8a8ad0d6e0de2d51e033ce0d7e200331e0d5ce0d4e0d4e047a4d01afe3e01bfe2e01e234e2dce20d88ddd880d00d00d88d7c6c0e0d0e016feec005d1e85ddddd1d002feddddd2e00a20a2e2020a00a220a220a0add223d0a0a22de042dfe4d4e03dfe06ee1d51e1331e1d2e0d5e014fe11d2e132e10d2a2add42a2a1d0e0d142a2ad400d1d18b4113a2a2a13a002e13a4415d1e2a54dd1e0d4d8b40e1d1d13a3a33d3a110d1a1add561e1a5dd61e0dd41a1a00d1d008b0ffe441a6d600d2e1d4110fe1616160013611360e15b11db11e6de042cfe4d8e0d150e13be0d09ee1be01e35e04e3be11e3d312e3ce0d0e1d3e13e25e11e31e21e16e24e1331e17e37e1d0e1d3e12e24e33e21e31e20e1d115e25e1331e13e35e23e1d0e1d3e12e2338e01e34e0d114e3be16e3be0d0e1d3e13e25e11e33e21e15e24e1333e1d312e36e28e132e13e25e11e33e21e14e3be16e35e28e132eab,0x3be01e35e0de32bfe3ae0d0e0d8e21e029fe0022fe003fe13fe09e3d00ee31e050d028fe0021fe5dd5040fe12fe01e23d2d320230323203e31e0330e52e33e05500d1e51e30e527fe0020fe55d5d0e5018fe37fe0be3d501ee30e53e33e0331e54001ffe1e400ee31e1d50e00e50e3d0e5d0e5d156e3006e53e037e04e37e0d0d0cee100ee042ffe408fe1e01efe003ffe1e09c19c12e021e09c4410030e056e0fb0e002fe0e030e01100ee009fe0bfe0bfe56fe4e05c01ee]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_x_7 := toC16 s20_d_7
theorem s20_n_7 : 26 = s20_d_7.length := by decide +kernel
def s20_d_8 := dS 6 [0x52145]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_8 : LevelN true s20_T 8 s20_d_8 := levelStep_fast (nl := 26) (nx := s20_x_7) (dH s20_P 50 39 [0xdd33ddd33dddddd33ddddddddd2e3d9bd9bd9bd9bd9bd]) s20_cfg s20_l_7 s20_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 9 := lowSearch s20_B s20_l_8 (by decide +kernel)

def s21_T : Nat := 791220567670455018
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s21_B s15_B s15_L (by decide +kernel)
def s21_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,5,6,7,9,11,12,13,14,15,17,19,20,21,22,23,25,27],[0,2,4,8,10,16,18,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,8,32,64,128,512,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,33554432,134217728]
def s21_QM : List Nat := [1,4,16,256,1024,65536,262144,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_6 := dS 6 [0x52145]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s21_P 1 1 [0x24ee]) s21_cfg (LevelN_nil true s21_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T : Nat := 9851889100749598960
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,0,4),(3,20,28),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s22_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (57421771435671756,3,[0,2,4],false) := mkSlice (w := 2) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (17361376567555522560,3,[3,1,0],true) := mkSlice (w := 20) s22_B s3_B s3_L (by decide +kernel)
def s22_Z : List SliceD := [(18446462603027742720,4,[0,1,2,3],false),(57421771435671756,3,[0,2,4],false),(17361376567555522560,3,[3,1,0],true)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[4,5,6,7,12,13,14,15,19,20,21,23,27,31],[0,1,2,3,8,9,10,11,16,17,18,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [16,32,64,128,4096,8192,16384,32768,524288,1048576,2097152,8388608,134217728,2147483648]
def s22_QM : List Nat := [1,2,4,8,256,512,1024,2048,65536,131072,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 3 3 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[2,1,0]]
def s22_d_5 := dS 6 [0x52145]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s22_P 3 8 [0x3e0112211]) s22_cfg (LevelN_nil true s22_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 12162252031004311496
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s23_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (4919131752989213764,3,[2,3,4],false) := mkSlice (w := 2) s23_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (5787213827046133840,3,[1,3,4],false) := mkSlice (w := 4) s23_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (17361376567555522560,3,[0,1,3],false) := mkSlice (w := 20) s23_B s5_B s5_L (by decide +kernel)
def s23_Z : List SliceD := [(18446462603027742720,5,[0,1,2,3],false),(4919131752989213764,3,[2,3,4],false),(5787213827046133840,3,[1,3,4],false),(17361376567555522560,3,[0,1,3],false)]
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
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[3,6,7,8,9,10,11,12,13,14,15,19,22,23,27,29,31],[0,1,2,4,5,16,17,18,20,21,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,64,128,256,512,1024,2048,4096,8192,16384,32768,524288,4194304,8388608,134217728,536870912,2147483648]
def s23_QM : List Nat := [1,2,4,16,32,65536,131072,262144,1048576,2097152,16777216,33554432,67108864,268435456,1073741824]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 4 4 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1,2,3]]
def s23_d_4 := dS 65 [0x521d4e5e52f5214578d021450521e4e561d05145fee051459ee021450521a4d5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s23_P 4 0 []) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 8 = s23_d_4.length := by decide +kernel
def s23_d_5 := dS 66 [0x52715f3d05214605f2d214651d052146059521460b5d52146580521460521db46]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 8) (nx := s23_x_4) (dH s23_P 4 20 [0x3d01d3d1d0d2d2d10d]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 8 = s23_d_5.length := by decide +kernel
def s23_d_6 := dS 6 [0x52145]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 8) (nx := s23_x_5) (dH s23_P 4 28 [0x1e0d02e3d2d1e01d1d122d1e0d1d1e22e1]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def stop_T : Nat := 1275569498375649792
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,32,34),(2,8,12),(3,1,9),(4,8,24),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (14757395258967641292,9,[2,0,5,3,4],false) := mkSlice (w := 2) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (1085102592571150095,8,[3,5,0,1,4],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (281470681808895,7,[0,3,2,5,1],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446744069414584320,6,[4,3,1,2,0],true) := mkSlice (w := 32) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (217020518514230019,6,[5,3,0,4],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (1080880403494997760,6,[5,1,0,4],false) := mkSlice (w := 8) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (13889313184910721216,6,[0,5,3,4],false) := mkSlice (w := 6) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (14757170082422194176,6,[2,5,0,3],false) := mkSlice (w := 18) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (17361376567555522560,6,[5,1,0,3],false) := mkSlice (w := 20) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (225176545447116,5,[0,3,2,5],false) := mkSlice (w := 2) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (1085086035472220160,5,[3,5,0,1],false) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (3674993371882992384,5,[5,2,0,4],false) := mkSlice (w := 8) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (14699973487531969536,5,[2,0,5,4],false) := mkSlice (w := 10) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (13889101254044418048,5,[5,0,3],false) := mkSlice (w := 22) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (361700864190383365,4,[4,3,5,1],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (12297829379609722880,4,[4,3,1,2],true) := mkSlice (w := 33) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (50529027,4,[3,0,4],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (202116108,4,[3,0,4],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (855651072,4,[2,0,4],false) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (3422604288,4,[2,0,4],false) := mkSlice (w := 10) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (216176080698999552,4,[5,0,4],false) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (864704322795998208,4,[0,5,4],false) := mkSlice (w := 10) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (88304527626320,3,[3,5,1],false) := mkSlice (w := 4) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (93458488382720,3,[2,5,1],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (211930866303168,3,[0,3,5],false) := mkSlice (w := 6) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (144680345676153346,3,[5,3,4],false) := mkSlice (w := 1) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (217017207094444032,3,[5,3,0],false) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (360293467831665920,3,[4,5,1],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (361695345157406720,3,[3,5,1],false) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (723401728212336640,3,[4,1,3],true) := mkSlice (w := 33) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (1080880403243335680,3,[4,1,0],true) := mkSlice (w := 40) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (2314885530818453536,3,[5,3,4],false) := mkSlice (w := 5) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (3472275313511104512,3,[5,3,0],false) := mkSlice (w := 20) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (5787125522518507520,3,[3,5,1],false) := mkSlice (w := 20) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (9259542123273814144,3,[5,3,4],false) := mkSlice (w := 7) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (9838263503687778304,3,[2,3,4],false) := mkSlice (w := 35) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (13835269164735971328,3,[4,5,0],true) := mkSlice (w := 14) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (17294086451893370880,3,[4,1,0],true) := mkSlice (w := 44) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (17361376563513262080,3,[3,1,0],true) := mkSlice (w := 52) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (18446462603027742720,7,[2,5,1,0,3],false) := mkSlice (w := 16) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (3689348814741910323,7,[5,2,3,0,4],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
def stop_Z : List SliceD := [(14757395258967641292,9,[2,0,5,3,4],false),(1085102592571150095,8,[3,5,0,1,4],false),(281470681808895,7,[0,3,2,5,1],false),(18446744069414584320,6,[4,3,1,2,0],true),(217020518514230019,6,[5,3,0,4],false),(1080880403494997760,6,[5,1,0,4],false),(13889313184910721216,6,[0,5,3,4],false),(14757170082422194176,6,[2,5,0,3],false),(17361376567555522560,6,[5,1,0,3],false),(225176545447116,5,[0,3,2,5],false),(1085086035472220160,5,[3,5,0,1],false),(3674993371882992384,5,[5,2,0,4],false),(14699973487531969536,5,[2,0,5,4],false),(13889101254044418048,5,[5,0,3],false),(361700864190383365,4,[4,3,5,1],false),(12297829379609722880,4,[4,3,1,2],true),(50529027,4,[3,0,4],false),(202116108,4,[3,0,4],false),(855651072,4,[2,0,4],false),(3422604288,4,[2,0,4],false),(216176080698999552,4,[5,0,4],false),(864704322795998208,4,[0,5,4],false),(88304527626320,3,[3,5,1],false),(93458488382720,3,[2,5,1],false),(211930866303168,3,[0,3,5],false),(144680345676153346,3,[5,3,4],false),(217017207094444032,3,[5,3,0],false),(360293467831665920,3,[4,5,1],false),(361695345157406720,3,[3,5,1],false),(723401728212336640,3,[4,1,3],true),(1080880403243335680,3,[4,1,0],true),(2314885530818453536,3,[5,3,4],false),(3472275313511104512,3,[5,3,0],false),(5787125522518507520,3,[3,5,1],false),(9259542123273814144,3,[5,3,4],false),(9838263503687778304,3,[2,3,4],false),(13835269164735971328,3,[4,5,0],true),(17294086451893370880,3,[4,1,0],true),(17361376563513262080,3,[3,1,0],true),(18446462603027742720,7,[2,5,1,0,3],false),(3689348814741910323,7,[5,2,3,0,4],false)]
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
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(0,[(0,1,3)]),(0,[(3,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(0,1,4)]),(1,[(0,2,4)]),(0,[(3,1,4)]),(1,[(3,2,4)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(1,[(1,1,2)]),(1,[(3,1,2)]),(0,[(0,3,4)]),(0,[(2,3,4)]),(0,[(3,3,4)]),(0,[(0,2,3)]),(0,[(3,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(0,2,4)]),(0,[(3,2,4)]),(1,[(3,1,4)]),(0,[(0,1,3),(1,0,1)]),(8,[(2,0,2)]),(2,[(0,1,3)]),(39,[(0,1,4)]),(5,[(1,0,2)]),(0,[(3,0,1),(0,1,3)]),(0,[(0,1,3),(1,0,5)]),(0,[(0,1,3),(3,0,5)]),(0,[(0,1,3),(2,0,5)]),(0,[(3,1,3),(0,1,3)]),(0,[(0,1,3),(0,4,5)]),(0,[(0,1,3),(1,4,5)]),(0,[(0,1,3),(3,4,5)]),(0,[(0,1,3),(2,4,5)]),(0,[(0,1,3),(2,2,5)]),(0,[(0,1,3),(1,2,5)]),(0,[(0,1,3),(1,1,2)]),(0,[(0,1,3),(3,2,5)]),(1,[(0,0,2),(2,1,5)]),(5,[(2,0,2)]),(0,[(1,1,3),(0,1,3)]),(0,[(0,1,4),(0,1,3)]),(0,[(0,1,3),(1,1,4)]),(0,[(2,1,4),(0,1,3)]),(0,[(3,1,4),(0,1,3)]),(2,[(1,0,3)]),(0,[(2,1,2),(0,1,3)]),(2,[(3,0,3)]),(2,[(0,3,4)]),(0,[(0,1,3),(1,0,4)]),(0,[(3,0,4),(0,1,3)]),(0,[(0,1,3),(1,0,2)]),(0,[(0,1,3),(0,3,4)]),(0,[(2,3,4),(0,1,3)]),(0,[(0,1,3),(3,2,3)]),(0,[(1,2,3),(0,1,3)]),(2,[(2,1,3)]),(0,[(0,1,3),(1,2,4)]),(0,[(3,2,4),(0,1,3)]),(0,[(0,1,4),(1,1,3)]),(0,[(2,1,4),(1,1,3)]),(39,[(1,3,4)]),(0,[(2,1,3),(3,1,3)]),(0,[(0,1,4),(2,1,3)]),(0,[(2,1,3),(1,1,4)]),(0,[(2,1,4),(2,1,3)]),(0,[(2,1,3),(3,1,4)]),(0,[(3,1,3),(1,4,5)]),(0,[(3,1,3),(2,4,5)]),(39,[(3,3,4)]),(0,[(0,1,4),(3,1,3)]),(0,[(2,1,4),(3,1,3)]),(0,[(3,1,3),(0,3,4)]),(0,[(2,3,4),(3,1,3)]),(1,[(2,0,2),(0,1,4)]),(1,[(2,1,4),(2,0,2)]),(8,[(3,2,3)]),(0,[(0,1,4),(0,1,2)]),(0,[(0,1,4),(1,1,2)]),(0,[(0,1,4),(2,1,2)]),(0,[(0,1,4),(3,1,2)]),(40,[(0,3,4)]),(1,[(0,2,4),(0,1,3)]),(0,[(0,1,4),(0,2,3)]),(0,[(0,1,4),(1,2,3)]),(0,[(0,1,4),(3,2,3)]),(0,[(2,2,3),(0,1,4)]),(0,[(0,2,3),(1,1,4)]),(8,[(0,0,3)]),(0,[(2,2,3),(1,1,4)]),(0,[(2,1,4),(0,1,2)]),(0,[(2,1,4),(3,1,2)]),(0,[(2,1,4),(0,2,3)]),(0,[(2,1,4),(2,2,3)]),(39,[(2,1,4)]),(0,[(3,1,4),(0,2,3)]),(0,[(2,2,3),(3,1,4)]),(0,[(0,1,2),(1,1,2)]),(0,[(2,1,2),(3,1,2)]),(0,[(0,3,4),(2,1,2)]),(0,[(2,3,4),(2,1,2)]),(0,[(0,3,4),(1,1,2)]),(0,[(1,1,2),(2,3,4)]),(0,[(2,2,3),(1,1,2)]),(0,[(1,1,2),(0,3,5)]),(0,[(1,1,2),(0,4,5)]),(0,[(2,1,2),(1,0,5)]),(0,[(2,1,2),(2,0,5)]),(0,[(2,1,2),(2,3,5)]),(0,[(2,1,2),(2,4,5)]),(0,[(2,1,2),(0,2,3)]),(0,[(2,0,2)]),(5,[(3,2,3)]),(0,[(0,3,4),(1,1,5)]),(1,[(0,0,4),(1,2,5)]),(0,[(0,3,4),(2,1,5)]),(0,[(0,3,4),(1,0,5)]),(0,[(0,3,4),(2,0,5)]),(0,[(0,3,4),(1,2,5)]),(1,[(0,0,4),(2,1,5)]),(6,[(0,0,2)]),(18,[(1,0,1)]),(16,[(0,0,1)]),(0,[(0,1,3),(1,0,5),(1,2,5)]),(0,[(0,1,3),(2,2,5),(1,0,5)]),(0,[(3,1,2),(0,1,3),(1,0,6)]),(0,[(0,1,3),(1,0,5),(0,3,4)]),(0,[(2,3,4),(0,1,3),(1,0,6)]),(0,[(0,2,3),(0,1,3),(1,0,6)]),(0,[(0,1,3),(1,0,5),(3,2,3)]),(0,[(0,1,3),(1,0,5),(1,2,3)]),(0,[(0,1,3),(2,0,5),(1,2,5)]),(0,[(0,1,3),(2,0,5),(2,2,5)]),(0,[(3,1,2),(0,1,3),(2,0,6)]),(0,[(3,2,3),(0,1,3),(2,0,6)]),(0,[(3,1,3),(0,1,3),(0,3,4)]),(0,[(2,3,4),(3,1,3),(0,1,3)]),(0,[(3,1,3),(0,1,3),(2,2,6)]),(7,[(0,2,3)]),(0,[(0,1,3),(1,2,5),(0,1,6)]),(0,[(0,1,3),(0,3,4),(1,2,5)]),(0,[(2,3,4),(0,1,3),(1,2,6)]),(0,[(0,1,3),(1,2,5),(0,3,6)]),(7,[(2,2,3)]),(2,[(2,2,3)]),(18,[(1,0,2)]),(0,[(0,1,3),(0,3,4),(1,1,6)]),(0,[(0,1,3),(0,3,4),(2,1,6)]),(0,[(0,1,3),(0,3,4),(1,0,6)]),(7,[(3,2,3)]),(7,[(1,2,3)]),(0,[(3,1,3),(0,3,4),(1,1,6)]),(0,[(3,1,3),(0,3,4),(2,1,6)]),(0,[(3,1,3),(0,3,4),(1,0,6)]),(7,[(2,1,2)]),(2,[(3,0,3),(2,2,5)]),(2,[(3,0,3),(2,1,5)]),(2,[(0,1,3),(2,2,5)]),(8,[(2,0,3)]),(7,[(2,1,3)]),(8,[(2,0,2),(1,3,4)]),(8,[(2,0,2),(2,3,4)]),(7,[(0,1,3)]),(16,[(0,0,2)]),(2,[(1,0,3),(0,4,5)]),(0,[(0,3,4),(1,1,2),(3,5,6)]),(0,[(2,3,4),(2,1,2),(2,3,6)]),(16,[(2,0,2)]),(2,[(0,1,2)]),(13,[(2,1,2)]),(2,[(0,2,3)]),(0,[(0,3,4),(1,2,5),(0,1,6)]),(0,[(0,3,4),(1,2,5),(3,1,6)]),(7,[(0,1,2)]),(4,[(0,1,2),(1,0,4)]),(19,[(1,0,1)]),(21,[(1,0,1)]),(17,[(0,0,1)]),(13,[(0,1,2),(2,0,3)]),(8,[(2,0,3),(0,0,1)]),(17,[(0,0,2)]),(18,[(2,0,2)]),(19,[(1,0,2)]),(13,[(1,0,1)]),(17,[(2,0,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[9,11,12,13,14,15,24,26,28,30,32,33,36,37,39,40,41,43,44,45,47,48,49,52,53,55,56,60],[0,1,2,3,4,5,6,7,8,10,16,17,18,19,20,21,22,23,25,27,29,31,34,35,38,42,46,50,51,54,57,58,59,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [512,2048,4096,8192,16384,32768,16777216,67108864,268435456,1073741824,4294967296,8589934592,68719476736,137438953472,549755813888,1099511627776,2199023255552,8796093022208,17592186044416,35184372088832,140737488355328,281474976710656,562949953421312,4503599627370496,9007199254740992,36028797018963968,72057594037927936,1152921504606846976]
def stop_QM : List Nat := [1,2,4,8,16,32,64,128,256,1024,65536,131072,262144,524288,1048576,2097152,4194304,8388608,33554432,134217728,536870912,2147483648,17179869184,34359738368,274877906944,4398046511104,70368744177664,1125899906842624,2251799813685248,18014398509481984,144115188075855872,288230376151711744,576460752303423488,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 228 228 68719476735 28 36 68719476736 (ofL [68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[18,23,13,16,29,37,5,27,38,35,20,31,3,22,2,28],[19,91,4,67,164,30,25,9,82,64,26,188,88,21,17,8],[78,65,155,90,163,112,66,206,165,204,131,10,199,99,52,158],[181,6,36,77,1,34,147,166,119,151,39,53,156,24,161,40],[51,124,167,174,69,145,47,192,183,144,207,50,184,142,212,143],[33,57,104,46,48,197,95,97,62,203,32,80,61,72,115,209],[71,79,186,141,187,44,98,96,140,218,0,43,45,54,159,83],[116,221,125,146,182,202,14,137,157,149,224,123,205,216,437,58],[150,210,231,383,601,73,111,113,121,128,172,217,261,375,387,432],[433,75,193,226,250,276,388,438,600,74,122,127,200,201,230,233],[274,378,389,455,789,1147,81,84,94,100,229,232,260,268,275,296],[314,330,332,333,339,345,354,356,359,361,363,364,379,380,385,386],[418,435,452,454,543,682,777,778,1023,12,76,85,110,148,198,208],[213,215,228,239,252,256,258,259,280,323,325,328,329,341,347,358],[362,381,382,390,414,425,434,436,439,441,443,502,507,516,542,635],[644,689,690,696,722,732,797,805,807,814,920,1118,1255,1256,49,102],[106,152,185,214,238,240,257,262,277,279,281,284,285,289,293,298],[299,308,310,313,316,319,324,331,337,340,342,343,346,350,351,352],[355,357,368,369,370,376,377,384,395,397,408,411,416,419,427,453],[466,467,469,497,498,499,500,501,506,524]]
def stop_d_4 := dS 57 [0x54df1d57356811d62195689dd1c8351855d062568a92119568a91c835]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (dH stop_P 228 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 6 = stop_d_4.length := by decide +kernel
def stop_d_5_0 := dS 1517 [0x2361855d05236d985d5213655d06271619d0671366808621196680861c836180806219655d0621464ce0614360a92711960a971c83668a927136a9271c936180a927360a91c8436d1da9214360a964e143633d080c3d246b0d0c3d24362848058a461b2808a14628068a1460c3d20c43615d0fb271615d0fb214615d062716dbe280214671d48052461b71d0214628072e21460a931d143628480531d461b28031d146280631d146280a62f214628003e2146480524c7d601d0214c7d61b0214c7d62803dd2146280f9d21465092f2143864ae71d02146cbe71d02146a8d71d0214671d0fb214603dd2143860971d0214671d06214670e0621360c3d214dc601d392802461b392802467ed280524609392802463928062460a980d143628480580d4601d28080d1461b28080d1460928080d146280680d1460b62f21438668a921436e9280a9146e903dd1436e90f9d14365ae2802146fbe28021465be280214628092e2146b86bd057366bd067136180a9a81360a9a87136e1da9a814364ca9a81436280a9a81468fd06a81464805a843860f9da814360c62f214360cb8a1436eb290273860b1e21462d60e62f214dc60d62f21472d6abe02143860cb21462d60cb31d14360b1e214360cb214dc60cb80d1436e90cb143860cb21472d60cba8143861b0214dc6003e214361b0a814386f0d06241d7605241daa36fc21e05236,0x6863b1c836683b2187d3603be3d71366807d0513605992f2aa3620d86d05aa3611d052aa3605d3e1aa3620da2d05aa361886d05aa3605274d1dc620d480563ecc66848052ad366848052196684805c8366807921196680791c836187a11e05268b0b92736062fa42d368b062fa36f0e0621363bd390510d36390b9273639052ddd363985d521363906210d360a390623a63906200d36390623ad36390620b363978520b36efd06213639062e27366809581c83668d8d51c8366858621196685861c836062fa119681dc3d21436d0dc3d21436da08c3d2436d6d0c3d24360919d07136b8680852196b868085c8366809081c836185c085]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 6) (nx := stop_x_4) (dH stop_P 228 19 [0xe3f0264fe64fe0270fe98fe64fed70fe98fedd00e5aa]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 := dS 524 [0x72f21436180944d02360392f27136d90b92119611d0c5d2736d905dd1c83654d057c836d927d51c8362bdd905c836d90b91c836f1d27d57136d927d52136680b9211966853b211966811d5231966805dd1c8362bd6805c836680b91c836685bd051366853b1c83668b2d518ad36f4d68f1d513618d68052196b7e680513618d6805c836680a9d21196680a9d1c83658521f4e362854d05246fc54d0523654d05273645d99621361844d0623699d0d6213611d062719609dd71c83609dd27136685c62119668a3d62119668b2d61c83668f1d61c83611d06273699062119641e06273606d82f7136682c621196682c61c83698e06713648d062119648d061c8366863b21196]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 6) (nx := stop_x_4) (dH stop_P 231 9 [0x65fed71fe14fe14fe71fe48fedd]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 201 = stop_d_5.length := by decide +kernel
def stop_d_6_0 := dS 1566 [0x4dc6ebd0a814360a92a814372848052a84701d2802a81471b2802a8147092802a814728062a814729070d1436bbe0214360f62f2143629071c8361829027362901c84362902a14362908a14362902143d4d7290214323d7690cb21437e80cb214370cb2144937880cb2143729da08243629b0d024362901ad1436eb29021438729025a143871829021386290271386292b21438629021438987eb2908024387b82908024387b8291a0243729021462d6290214362d729031d1436b829d902437290214dc62902143dc729080d1436b829e908043729e901438629e9014338729021472d6290214372d718290a8136290a87136294ca81436b829080a843729280a8146290a814386290a81433870cb214386080cb2143871a0cb214379c0cb214370cb2148c37d90cb2143758080cb2437e9080cb143740d0cb214370cba814360cb2a81437080cba814371b02143861b0802143871b1a0214371bd90214371b0a814361b080a81437b9e0527137f0df906271706271c4e37f90521aa3720df94805237f9fc480523718f94805237f948052737f90a92143719e0527137f0d05271f7d705275b2f137f0d05241d737f0d0624b7170fd062713706241d7360524b1aa377805241d7375b05241d1371cd0524b13717e4805243748052ca2f43720d480524b37fc480524b3721e4805243718480524b37480524b7374805241d437,0x80a9a8143708079a8143733d0805a8437b0d05a8436b8084c5a8437084c6a81437bbd08a81436182805a8162805a8716284c5a814628e2d05a8162805a81c4d6284805a8461b280a81462805a84ab62806a81462805a814987e2d05a81364805a843628084805a8471b28080a8147b8280805a847280806a8147084805a8437042ea814361805a8138605a8713860fba8143862b5a8143864c5a8143860fba8143606a814386785a8143867805a814387eb0805a84387080fba814387b80805a84387080fba814370806a81438778085a8143872805a8143872805a81462ce051436dbd0a81436b81a05a84371a06a81437781a5a81437b8d905a8437d906a8143778d95a8143780e05a814605a81]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 201) (nx := stop_x_5) (dH stop_P 228 489 [0x9afedc0a0aaa50a0a0ebc1a11aa41aaaaa50a0ad3eaa4e12e71e2ffe0e72eaa1e1aaaa13e3a4eaa1e12e76e2ffe3a3e12e2ffe5a5aaaaa4e5a2eaaeaaeaaeb8eaa6e78eaaeb6eaa08fe2eaa3a6e1aa1a1a4eaa3aa2ffe5afe348fe9afeaa3aad5aa5afe31abc8e50e10e51e3a1e52e755dcdc6e50e7110e83e52e70e52e0a0e5d6e52eaa9a9a0eaa1185afe0e9a5afeaa448fedc5afeaa50a0adcaa448fedc4aa2ffe77108feaa118ddc48fe57e08fe1eba0e70eaa5a0eaa50b0ad51e74eaa5e50e70eaa0a0aeaea5eeb1e11e35e00b0b1b0a0a2e11e1b113e072e11e1b1eaa1e10f7f0e1ad06c03d1e13e6a11001eaa0f6f006b73a0012fe01e1d002e3a00e10efe2e03afe006b0e011d0b99fe00f1f0b11cbfe1a0011d65fe6c0cafe65fe110edf1a311eb0e709fe51feebeb0aff0aff0ecf51fe11d1a3b00ebf1a70eaa1e10eaa3e3a0eaa0e70e3a1e7aa1e1a0e74eaa11aa0e7dc48feaaaa08fe08fe0eaf48fe00d3e00ecf0eaf6b6b0d3d0d0d3d6c6c03d3b3baa0daa3b3b3eaa0aaa0a0aaad3abab1e06b3e051fe48fe90d31ad0e0a5eaad3dc0a20164feaaaa064fe50e20ad0e50e20a0a1e50e0a220a0a070fe3ad0e9a23a3a098fed041a1a96641a3a3a]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 1615 [0x14387d90fb2143709d90214387d90621438778d9521438771d0521437d906218c3778d95218c3770e0521360be080214dc7080d72f214dc791d085214dc72905214dc709080214dc70806214dc778085214dc72805214dc70939080243739080624373978085243791d3908524373928052463928052437b8080580d437080680d14377808580d1437280580d146280580d14370580d14386ebd0214386b86808524376809082143768086214375808527ad4371b582808024758280806247eb2808052471858080623758080627371858280526eb180805237eb08052737e90a91436e9080a91437e928084805471be928080147b8e928080547e9280806147e9084805437e90fb14386e90614386e978514386e9080fb14387e9080614387e97808514387e928051438709e91a01437e91a06143709e9d901437e9d9061437e90514dc640d0a92143708092e2143740d28480524740d01d280214740d1b2802147287ee05214740d09280214740d28062147080b72f21472d7080621472d77808521472d7280521472d70f1e2143860b9a8143648e051436b805a87366bd05713606a871365b05a813607ba81436079a81436b8080b9a8437080b9a81437da085a8436b8180805a837b80805a8737b80806a84370806a843ab7180806a81370806a87137b6d0806a84370806a826d437abd06a814370a9a8143606a9a81437,0x1a0fb21437091a02143871a06214387781a52143879c0a92143708072e21437dde085214379c2848052479c01d28021479c1b28021472871d052147b89c28052479c0928021479c280621479c480524379c1a062137080972f21462d7080621462d77808521462d7280521462d708062fa437780852fa437b8080531d437080631d14377808531d1437280531d146280531d14370531d14386022e214386b808995243708996214370a92148c37284805248c701d2802148c71b2802148c7b82805248c7092802148c728062148c74805248c37d90a921437080f9d21437085219c2f43728d9480524701d28d9021471b28d90214705214c7d62805214c7d70928d90214728d9062147d948052437a8dd90214387d90fb21438791dd9521438771d05214671d052]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 201) (nx := stop_x_5) (dH stop_P 254 558 [0x90ad6fe71fe12cf80b200663d5fe06a12ef1e37fe3129f12dfd0e6a015ad37fed02e37fe375fe0dd0fe3efb9efe04420fe20fe904420fe20fe90eba6a6a012990b0771a75fe531a1ad5770e15ad137fed137fed12bcbc1a3e5001e80090a111f0b10afd3fe9107f0f9f00663110f06a5bfed4fe116f337fe124fdcefe310ef123fd88111e81105bfe6a6a018ddd74fe337fe80d66fe373fe0d83e2cd2fe45910bfd1fe45099d13e3a5add15add16a6a0e0441a1a911af450dd0fe4509450915add10e6a09efe6cd116a4403fe03fecffe044565fe9904403fe03fed044565fe955776a6a0189965fe74fe066fe0772e3a5add11d115add111a73fe531a1ad5770e15ad1dd1dd12bcbc1a3e51e0d00d040e0992e0777e00e5a0e10e00a0a0e09fe0eeb1e0a109f09fe3dc34b4aa51feaa109f33d4aa3434b1ababa09fe09fe1e40eba51fe1e4baba9e4351fe09fe5351fe09fe5eb0dcf1554b4b3115a409fe51fe43423d343d23eba09dc39dfe50a200aaaa6a4aa0dbfdaa51fed6a6a015a40dbf51feaa40daaaad40441a1a90441a1a90eba6a6a012991ade5aa59cfe4e5221e5d1550e2ccfe3e3a0eaa51e2d222e0aaa1a1a0e19e51aaa50a0abcbc1a5e7aaaa5aa2ffe2ffe0adf1a50fe1aaaaa50a0a9bfeaa50a0a0fffaaaa1aaaaadcdc3dcdd0edc0eaa0a0fdf0ad0edc0a0a]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 1575 [0x5f3e146e2d0521c4d669284805247e828480524728480524497284888052471b692802147e81b28021471b2802144971b2888021472805f5d146280570d14628052a14609692802147692806214728058a1437e8092802147e8280621472805214d4d7092802144972806214497092888021472888062147280521423d7e8480524374888052437b0d2805246da28085246280a9214628080a92147180520c360908020c437080620c43708061ad143728051ad14605277d143870519ad438615d052713870571c8386bed0527138718052738615d05214387051c84386180fb213860fb2713860fb2714387058a14386a8d880214387880fb21438791d885214387ede0521438705190d438615d0527137180621386062713860627143875b052138605217c38605ec14386098802143878806214387788852143870806dd214387eb1808052387eb08052738718080fb21387080fb271387082bfb214387b0d0524386080b9214387da08524386d6d0524386b81808052387b80805273871808062138708062713878fd080214387082b621438708079214387bde085214387e2d05213860521c4d3864805243860848052438760e05214660e052143870504e14386dbd02143861a0a9214371a28480524701d1a28021471b1a2802147091a28021471a280621471a48052437a8d1a02143871a0fb21438791d1a5214387,0x90e0862143708d1e6214372cd0862143708dcd6214371ee06214372fe062143734d08624360806e3d14370806d92f1437180a92136180a9214370a9271360a92714373c0a9214370a92144a37f6e0a9214370292fa921437047da921437e9e0a921437e1da92143618080a92137080a92713708e1da92143778085200d43708ecd52143708062a14371a07921437d90792143708068a1437780858a1437062105e437e80a92143740e0621437880a92143733d0908024609b0d02436b0d06243679eb0d0543609b0d0802437b0d08062437b0d07dd2436280571c8618280527628051c84601d69280214728058a146e801d2802147283ee05214701d28021449701d28880214728052148e2f728e2d05f3e1628]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 201) (nx := stop_x_5) (dH stop_P 304 486 [0x997a98890a0e80e0441a1a90e0441a1a900350e0a9aa50e0a90e12fe3e0dafedafe0d0dafe0ad0e0efe0e0dd00d090ad10af9d90909090ad09000e9003e9012fe0a9bfe000efe0a0fff0e090a0fef056003443393e10fed7fe887a41a1a955ba0a0a204bc4e0d40e040bc42e01a1a4bc1a44044bc99d0441a1a9001172e13e1b1e15e072e13e1b337fe2e15ad8fe137fe135f6a6a05a116f005bfe6a6a0114e3a1e316fe16fe12e3a3e30e5a2e13d5bfe03dcefe0115e31e13e35eaa337fe3d7fe137fed12991a6a0274fe066fe06a6a011e011002e12e6a12e00e90e0ebeb5e090e09109f9afe0093e80d99aa441a1a95eaa806e5132f0e50e10e50e1511e80e1131f06e50e151e08d588ba550e08d442e53e41006e5130f151e08d588ba550e083bfe4452e42e1003e85e58045090050f6f00ba5012fe0ba500efe045094411045090e44e14e44e10050e0ba5012fe0ba500efe0456b6b04509045090eba6a1e08e188005e83e48e045afe02e6a06a06a6a003e52e6a0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 := dS 1584 [0x37cfe052143718580525a375805275a370de05214370521dc2f4370462f52146480524a1d6012d6dd2143748012d524370062f52143748052436d370162f52136ca062fa437ca093902437ca390624373905294d437052a184d360520ca7d3605a92f1436052a1a4d36052a2f1436e809021b4d47062115e43733d0988021470988021b4d4700e06214371ce051436090881d214370908d0d21437098cd02143709acd021437eed052436eed080524371a0b921437d90b921437013e2143608013e2143709da082436da087dd243609d6d0802437b81808995237b818086b5237b8188b05237b80805271975c0852713755d0527137b808057c83719d057136b868085273768085213197680851c836b808527c937b805270b3730d085271375cd0527137180805231975c0852143755d0521437b80805c843719d051436090821c9437b8d1d08524370885d5214374fe0521437b80802d52437080670d14370881d62143708d0d6214378cd0621437acd062143730d0862143708b3d6214375cd06214379cd0621437da0862436d6d080624371808996213718086b62137188b062137086b6214370806271197080671c8376808627137086271c93706270b1371808062737080621419708061c843708621c9437d1d0862143708a5d6214370806200d437c2d086214370802d62143750e06214377cd06214370806b3e1437,0x390b92143739052d833a739052d84ed37b1d3905d84373905d890d43705d3905213739052d84a373905200d360a093902437093902d843739052fb2f43739062133a70a3906243739062d84373906214a3739062146d373948052437390525a4373907921437ece052143739052d84937390520b36390621493739785214937efd052136390962f5243739062e21437012db92143718589952d83718586b52d8371839052d837585c52713758b2d571c837d8d0571c83768585213197685851c836052fa131975830d527137e8d0527137685852133a7680958214371858996213718586b62137183906213758996214375806271197580671c8376858627137586271c9370627fa13718580627376858621437012d79214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 201) (nx := stop_x_5) (dH stop_P 321 422 [0xd01450dfed1dec77ec0dfe15dfec4e7da40de3fedad7a4dd0e10e010fe00e420e10dfea4fee2fe10dfe0dfed7bfe1d10dfed1e10d0160e100e622e0fe12a3fe0ddffe1d1160e107afe0665a1c1c200a0a7aa3fe7a7afedffe7a2dd0d22027a4e0440e17e044112da7a1e10e5001e53e15e53e100115e4d4dad0442299fe0e3220b1e50441a1a90441a1a96e090abc0044bc4e0d1e01e11e044d1a160079fe50077fe55006a2fe147f05a6a6a078fe51b1b11d146f2e11e8b79fe78feda0fe0d13a3addcfe0e3a1e16e3a50550600e6c09ffe77fea2fe0d5566d142f0e6a01a113e40ebad37fe000e1a23887a41a1a0e947a90441a1a20e31a1a25590a5599400900441a1a90e0441a1a9001e900a7a0a9ffea0fed587aba50140fdcfe1b5d227a0adbfedd13ef013df0520a29ffe080b0b20fe20fedafe7add887a45091b887a41a1a13bf976fe02940a0e20330441a1a93887ad1a1a9]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 := dS 1588 [0xfa42d360b92fa14370a72f2fa1437bb062fa13735d062fa13748052fa437052fa5a4370792fa143769062fa137052fa1356d78b052fa360b920b1437da520b436b89bd0520b470e72f20b14375c520b14370b92714937062b4e14379bd0620b1470620b14c5e7fed060b143768062149377fd06271370521aa493744d4805243720d480524937fc480524937480520b437184805249374805274937a0d0521493707920b143707927149373bd880510d137ffd05210d137069d52133a709069d21437880b92713709da882143709882b214370909d0214372fd8805243709d052d843718880b9213745d885213688052ddd1378885d521361fd880521378806210d1370a8806213a7069d621437da88621437882b62143709d06214378806200d137880623ad13734d88621437e1d886214373de0621437180643e213706f82f2143709488802437488806243720d488805237cbd488802437488808dd24377ed480524371848880523748880527c37098802ba43788062ba43788052ba7c37c0d488805437488805ec4378805ecba4370527b2f1437480524b7d37052ba4b7d37c0d0514b7d3718880792137880792713793d0621437d0e052143793d079214377a88521437880620b1377888520b1373cd052d81373cd062136f0e0521364be0521423d73905210d363905210d1373930d052137ffd390521370a3905233a7,0x4cd062143769990621371806d2e213720d69480523711d480524371869480523718690792137690792713718052edd368b0b921437da8b52436488b0524378b079214370b98a1436056a2f14360d5d8a1436da58a14362b58a1436a8e05143648058a43648058a1437058aba436eee05143607b8a14360798a1436e8b1da6d05137e80b927137e8052d81197e806242d1373fd0621437e80621196e834d621437e8e1d62143706217d2f4370682e27137e80521aa37e8094802437e848062437e8fc4805237e8cbd4802437e84808dd2437d0e48052437e848052737e8485b05237e80902ba437e8062ba437e8c0d5b05137e8c0d480543793d4805243793d052ba43793dc0d051437e807927137e8052edd137e88b062137052]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 201) (nx := stop_x_5) (dH stop_P 355 299 [0x2247fefb2c01009eafb0a51e10fe54e8d0444e101110fe0551e4113e4111e4113e4113e4555e4d8fe1fb2c1a91fb2c5a5a11a21e51e1baba1e41eba111e4551e488a5fe3bfe03e97afe87a7a1e0241afb0100941a0e0882e7fe7dfe42fea5fe8080d220b21022080e7fe7dfe26cd800eba51e13e480a0a5880e323bfedbdb0def4808baba523baba200a211fb04dbdb1a1a90efb4eaea3efb0800eba5e6fe25a041a7cfe004400443e1161f0e41a5e9e5fea1fe8842e4fee3fe2e04215df4215cf2e0442915bfe2c0100911e420e01e10fe0fb0e020242a4fe7bfe41ae2fe40e27dfe7bfe6cd110dec0dfee4feec5a5aecec5aece3fe7b]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 := dS 1535 [0x48052737480527c9374805241964805c84366848052437480557d24374805200d4374805274a3701e05214370570dba436b8e05713678e057136057155e360902764d13705155e4361805264d36090264d1437062764d13706264d14377a5b052167a05217c67a48052467a052ba467ac0d051467a05ec1467a0082f2146f809480246180620c367a05d3d1461805d3d0c36052a16d13668e057136062a71365b052a13648052a436052aba4367a052a14618052a0c36052a94e13618052a5ad3607b71c8361807b273607b1c84367a07b21461807b20c361807b2a13607b2a71368bd05277d4374bd0574e143705277d5a4374bd051cad437b8d024ad146b8d6c021498709024ad146096c0214987a0d051c83668052130bd76805219819768051c83987a0d0521c9371805275a3718a0d052137a0d09021437a0db8d021437189907921371806b792137990792143707927119607971c8366807927137079271c9371807927360791c84366807921437079277d143707919ad43653d0a07921476c079214987a0d0792713753d07927137a0d079214376c06214987a0d0627137a0d06214377abfe5214377a5e3e1436187a052167a0527167a11e0521477acee051467a05e3e1467a0525a147187a05219877a05271987b8d7a021467a0792146097a021467a062146094cd021437690b927137fde05d8143718690b92137,0x521aaaad375c0521aa370521aa30bd720d0527aa3786d0571aa370571aaaad37a2d051aa36051aac8360521aac837680521aa370521aac937c6d05273607d05143618052aa3686d051aa437051aaaad4370521aa4a37ecd052713769e1cd05213758e0574d136e8d05274d1376805274d13705274d145e37d905274d137480570d436bee4805243701e4805243720d48052cc620d48990523720d480952f5237fc480521963cefc480536fc48052ad36fc480522ad3768fc4805237fc480a52f5237fc480524a3720dfc0523648052ad4361848052cc618489905237184806b5237480524cc64899052437480527196a2d480573648057c836480527c83768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 201) (nx := stop_x_5) (dH stop_P 360 543 [0xdbddbdbd16a05a2e9fe1ffe005a6e8fe1b1b625db1ffed4e40fedbdb1b2edb1b1b1ffe2e1b111b1b663a3e13e00e1b0e1a1b1b1e1ae8fe1ffe00111e0dbdbd321b1b31ffe1ffe660edb0d3f22dbdb225a1c23a3a0dbb1c2021e43e1b2c01009fb040e1b9fbd6a3e00efb2e1fbfb47fe6a3e02e2c81fe2c02c0edb1db0dff1e2c47fe2c2cdb3e1b2c2cdb0e2c16df2cfbfbdb81fed2c3003e2c0efb0e6a0ebc0e1a3e1b0e12e01e1001fbfbea5e13e0fbfb00e2c6a081fe2c3e02c2cdbdbeaea247fe0edb0dff1bea2c2ceaea1b1b80fe2c1b1b22e1beadd3e43e00ebc0e1a3e1b01011400efb3fb1e1b21e51e122dbdb22110eba4e1551180a21e50e10e81e180a0a20580a2800a0a2004400440e00e91e044001e4004411445e031e41e099001e811443e80e10e511baba22aa522ba0e21eaa0e34eaa3e511443e82e12e51e150e1221e11e02e50e1a00443e8222e10e524201e56a6a01e53e0332e50e16fe0a6fe9bda7ffe9b00e5a3a3a20e050a1e010fe10fe0e5a6fe0e10fe0a0a88227ffe10fedd1e10fe1e02e50e1a08005e50550550e0550e0551e3168f7716fe3e173ad09771e416fe3a0e33a3a6a006a06a6a1e90044005e9003e907efe0a0a0e50a5]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 := dS 1574 [0x6d9d2137186cd06b6137187ae0621379906b621371881d062137180d0d62137bb990621375c06271197a3d062711975c0627137a3d0627137eae0671c837b2d0671c837f1d0671c837b2d0627137f1d06271372de06271379fe0627137680621196680621319768061c836680621c83768062187d3706382f27137cae0627137680621c93730d0627137b3d062713799062713706b62713718062119668062133a71868062137180621c937091e6214376806214a37c2d062713731e062143702d06271374c23e21436023e2143635d990621379ae06214370862f6214370623ad1419728e062143768062146d372cd062713741e0621437dcd062713734dd52f62143734d62144e2f37e1d6214386c6ee1d6214378fee1d621437186ae062137188ae0621372c062711972c0671c837682c6271372c6271c93797e0627137062718c2f37182c062737682c62143706e3d7136182c06e3d1372c06e3d7137180633e21371806892f2137180d9d3b21370633e21437063b271197063b71c83748d0627137062718d2f3703b27187d376863b2713763b271c93718063b273748d06214376863b214370647d2143870647d64e14374fd03b1436182c03b21372c03b2713703be3d1436c6dfc052360ee05713607d05713607d0571c83707d0527137687805211976878051c83720d052aa36f9e0521aa3786d051aa36051aaaad36,0x6805951c83768b2d51c83668f1d51c8366891d051c83768002e51c837f4d6805213718d680527376805216ad197680516adc837680521e7d19768051c83e7d7680a9d2713705279b2fc9370f72f271c9370b9271c9376809021c93711d05273611d052713730db0e0571370b927141970b971c8437180b92736180527bc37b8990527379905213197185c0521370b91c84365bd0514366805210d137680b921437b818680523718d68052437680a9d2143718052d8c9370521f4e3654d05243654d05214372ee05200d147085d52713705d6805213744d062143711d06214370a30d0621476c06f5d14376c0492f21437daccd621437bcd2b6214371845d06213718fcd0621371806792f21379906213cc7990]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 201) (nx := stop_x_5) (dH stop_P 372 474 [0x3ad14fe68fe0e3ae0fe20e3ad3a1114fe5cfe3a8e1da14fe14fe196f194fdd3ad1193fda192fdd02c2c6c54fe2c2c5a5a005a5a0e020e5a2804581b53080a81e085fe077fe66222e50e1a551e414fe14fe1e0120edb3a3adb3a1edbd0e3a7e9d4fbd41a1a9fb18ef41a001a1a25a110d00a1fe14fe14fe18cf04dbdb1a1a9454fe0e090def0def0e3bc33bc00418cf0effe00e2d020b0b0e2d0eefe22d0187fd07a0ba5a9fe07a554fe0edb25268fe7a0a5cfe0a7a0ad0a220d0584fe0e0a207a7adadadda3fea0fe49fe67fe007afe87a7ada00dadadddffedcfea8feecfe0a0a227a7a0a0a7aebfe00a20d00a285fe27a07a550a0e5009ffe007a7ad8da0202000eba20e0a20a0a0e00e59fe1e01a1a001e1a5e020b0b00b040a0a1a1a80baba50084fe0a0a2d1e03e9050905090a249feba5a8fed2dd00a20a20a20aa522d20eaa53fe0a59fe0a53fe20a59fe59fe083fe7a67fe82fe7aecfedd07aebfeddd7a7a00459aa53d9fe5e059fe59fe53fe059fed3e3005e13a3aea3adbdb1e3a94fe94fefafa1e1b176f94fedbdb0e1b0e1fdbdb1b1b2db1e1b281fe2bd3a80fe12b174f1ffe001ffe1ffe00e1ffed1b1bd4e40fe1b4edb1ffe2e1b3a3a1b1b]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 := dS 673 [0x944d021437dedafe0521370c1e214366c0c1e21437096c0f5d1437bfd0f5d1436b86c05f5d43709daccd21437da57a2f14362b58a2f143609bcd2b2143718990b9213718e0e99052371899052e213745d99521361806bb921371844d0523618052a4e3699d0d52136990b921437e0e9905243799052e21437fbd0b927137d90b92713788e05713638e05271370b92711965c11d0527375c0527ba375cdee0571375c05d3e71375c0c5d2713711d05273197a3d0c5d2713705dd71c836027d571c8372bd057c8360b971c8365bd057136b2d05718ad37f4df1d0571379be071c836027d527137680b927137b868052119768052d81197681be0213197680c5d2131976809021319766d6805211976806521197685c5213197685c05213768a3d5213197f4d68051c837680518adc837b868051c8376805d81c837680500d1c837680901c83666d68051c837680651c837]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 201) (nx := stop_x_5) (dH stop_P 409 227 [0xf4fe0edb22d1e01a1a00331a00e31a111e3113e4113e40411bfeeffe5e150ad18cf7e15e81bfeeefe3e11e057efe0a5abfef3fe057cfe0a50d1edb22dbdb2250088ba0e5f2fed173f5a16fe05adbdb55adbdb216fe53aeafe61a8f0edb56cd18afaafe51b50a0a3e219dfd1b1bd7186fed1b5dbdb5519cfd221b50a0a8822f1fed62fe62fe0c0c5519af0e62fe12f0fe1db2197f1bd0e1b0e0a6e11e1b018ef00df2fef1fe79fed7a07a07a7a07ad187fd3a2ba9fe14fe197fddad114fef0fedb78feddad3a13ae0fe110e21e14fee1feddfe7a6e14fedada7ada1d]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ stop_d_6_7)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 stop_l_6_7)))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 1112 = stop_d_6.length := by decide +kernel
def stop_d_7_0 := dS 1621 [0x280805a81430882d05a8143705a81438605a81433870805a8143870805a8143380829d05a814371a05a81437d905a814375805a81437580805a8437b808052a8430808062a814308780852a81430828052a814728052a814308052a814387bb2902143729021433a7182902136182902143729027136290271437f82902143729021439872969021437e829021437290214493729880214370cb21436b829080243729080243ab71829080213729080271372908021439808290802db4372928021462928080214782d290214372902143862902143387290802143872908021433808291a0214379c290214372902148c3729d902143729580214372958080243729e9080143740d29021437290a814362902a8143729080a81437080cb214371b0802143705216c2f437f0df90527130805271c4e37f90627137f97805271308f95b052137f948052437f94805214308f90806214308f978085214308f928052147f905214387f8052c3e147052db2f1437052713f7d78905214f7d708052143f7d08062e5d143708052e5d437c8e0521437f0d0524b713080fd05271371bd0527137052cb2f1437b805241d43705241d7360624b713706241d1437780524b713081bd780521477805241d143085b0524b137480524b437480524b1430805214e149875805241d437080624b143087808524b14308280524b1470524b14387,0x58280521475805214387eb0805214308b8e90805437e908061437e9780851437e978080514308e908051439808e9088951437e92805146e9280805147e92808051430882de9051437e90514386e905143387e9080514387e908051433808e91a051437e9d9051437e9580805437b840d08052430840d080621430840d7808521430840d2805214740d280521430840d0521438708052aa2f147080521472d70805214372d08080f1e21437b805a8143705a8d8143705a8713606a814367805a81437f805a8143705a81439878905a81437b80805a8437b80805a8143080805a843ab70805a8d814308180805a81370805a871370806a8143778085a81437780805a8143080805a8143980808895a814370805a8db437084c5a814372805a81462805a81437280805a8147]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1112) (nx := stop_x_6) (dH stop_P 228 2744 [0x7f6e0ad0e1aa4e7daa11dd5e12e0acdfe9bfe0a0a0e0afe9e010bf0e00a0a3e0d0d0dddd0d33ddddd31e06b06b6e01a2e0a1e0d0d0d0b0bd1a1a1e0ad0ad37e06b6b004e0c6e50e0c335e58eca0fef00f5f6220d00556e13efe23efe3efe1e3a2e11e20fdf0e26e1d522550e0a222e0a7e57a2d0e23e0a0f8f11d629a33a3a1e34e10e31e13e1a4e10e31a2e4331dd1a334b2e41a41a6eca001a1dd1a35a5a3a3a3324001a40eea3441a1ad43e0a4466449a1e12e76e30e14e77e3112e89e46e10e4995e13e43e5220e43e6a5e56e0c440e9a0c0c2e5255000e9a5e5d551d5224e9a3e2051e2550552e12e41e12e90e46a0ab0eea0e9a3442323e5ae2aecaae40e10e67e78e5771e31e5a5e79e300f3f0f2f722026550e22e71e20f1f222e3a550be262e03fe2e7224eba1e51e74eba17d0e71e20e070e23e72e54e0c4e504e5277054e78e54e42e80e26e4d553a1e54e24e6221e65e2cbfece2cafe551e3a2e70e21e62e2d5221e52e0acbfe0e5d27a21e0a1e26e0a220a0a1e5d250552a2a0e51e27e53e26e0a42e0a220a0a700cafe70fe63adeaea0e9a20e77e1a221e4006e4d041a1a00edf298fe0eea0e9a22e400d0e31ebcae1ad2e3a2e4d4d1e49e90e34dd044d31a1a94dd400d31a5a5a3a9a9a0eea1a1a22e57e40e72e94e7662e93a3a0e65e70a0a340a0a1a1a97742eea71e3a5e73e32e7be3775e87e54e96e4,0x6fe115e5aae05e5a2e0b8e076fe9e0ad0a0a4e06e3a0cee0d13e02e15e0ad8e3aae0111e06e11e3d774e31e6a0e5a1a1a15e05e1a0027fe27fe5e0112e5a15a4e130e3ad2e3ad7fe4e1a15a5a4e3a133f0b01d117e72e0b011a5e18e3a132f4e1a15a5a4e3a01d118e7131f2e07febe010ee3dddd1e05e31eeb00126f0d4fed3fed2fecefe2e06a6a1e01a0e01a8e0d110e04e7004e14e00e6a0e04e71e0d6fe01e11e0a9efe0e72e01e6a5e10e02e3a01e12e3a1e0d5fe05e11e0acffe0e72e01e6a1a110e075fe31a6b6a6a06e1d1e13e6a3e05e35e11dee34e74e130e75bfe0e75e06b6b003e6a3e06b6b4e130e7d0e72e6a5a15a11d0d0d11d3a3a73a1e5a2e70e075fed1e16e71e6b52fe015a5a2e073a3a00e6b00e5a15a1015a8e03a33a3073a8e01d006b6b3e0111f1e052fe00d0e104e7004e1d1fe0e774fe2e76b72fe000e6b1a0d13e01111bf66fe9c9c110f72fe9d0e10e5a15a3e16e3a10ff9dfe15a5ffe5ffe90fe90fe15a3e710ef0b0011dd3e130e7d2e7da0b0b015a5e18e3a10df4e0b15ad4e70011dd3e130e7d2e773fe9cfe2157fe0e04e71e01e13e7ae06e71a12e010bf0e1a99d0e1eb2e13311dd2e16e70afe7710af0a0a1e3b1e7109f0a0011dd5e10afe772e3b5a15a3eaad11d3a3a73a1e5a2e71a11a6e10a0e7d1108f0eaaccfe1e20fe1e0a6e1a73a3a73a1e5a2e73a73a1e5a3e76e0a3e71,0x1a0e0accfe0a9bfedddd0e0a7eaa7bfe8152fddfea1fe1a1aeaeaaa0a8f2eaa66aaaa662eaa55111aaa158f31abc15a7cfe663a51a11dcdaaaa7ffe831abc4eaa3e73eaa116e7611d3ebc1a1e1d5e7d1e73a1e1abdaa4e7d0a0e1e8feaa1115cf85e10e6116f0a10e22e1d11d1e3a2e79e08fe5e1ea0e7d11e08fed15ad5a1daaaa80feaaaa73a3a71e08fedaa1aa7ffe15a15a1eaad3eaa73a72e08fed0eaa1d1ea0eaad1aa0e2aaaad3eaa62262e08feccfeaaaa11a555e7aa4e10eea5bfeaa10e08fe2e15ad108fedaaaadcdcdefed108fedaa11defe13aa08fe15ad10afe9bfeaa7e5dcdc4e1377d0a10e21e11e82e5d11d14e82e71edcdaedc7bfe158f88d6e19a0e7d11edc7e801ee52edcd83edcd8dcaaaa88681d8d0e8188d0e1dcd152f4e7dcdc150fdefe4e10e9a74fedc10edc1e11a1d10afeddcdaa1d1aad11466fedc3eaa77daa4e1d77daaaa0e21e1d111e03fedd111e03fe5a5a883e15e03fe3e15ad111e03fedd0e11e03fedaa11d83e11c77d03fe03fe0e23e10ebc1a1a4e70eaa881a2e18e1abc1a1a10e1a6e71a17e61a1e0adbfe80a0a20a0ad83eea71e3a1e71e5a5e73a3a773a3a6eea4e3a5ad773a3a773a3a7ddeaea73aaaaa73a7ddeaea3a21aeaea0e9a223b3b0a774e82e75e85e57887788786e9a3e704e12e04e11e3d4e3a1e0d01e11e5a5e07e5ad5a08ee06e706ee076fe04e5a2e0b4e07,0x1e426fe0a09fedeaead13d1111bf09fe811dd0e5a443e1caca4b4b8e3a15a11dd113311d43e13310e4b3e72772e44e1440e65e70450fe0961a40195f80a1a1ad0193f40afe0d0a0a80eea192f4aaaa6a9a11e3a5ad1dd3e108fe770010e6a1e19ad11dd12bcbc0a01191f0eaa6a45e5384e1dc77190f010e6b1e13e01e12eeb4e11e02a011eea2eab0e04e6a40e1abd192f2e11eab0191f00e2a5e10e9a2eab11af1a10e21e11e46a0abdeaead100e9ad44142d0fe24e04e73e0d05e10e0a1eab2e0a3e3b3e5effe83e550fe4e84e5daaaa221eaa1a1a15e50e0c1eaad51e0c5eaa551661d660eaa551be2d5e2eefe9e2aaaa556e1ae22eaa1e2d02ee21e0a3e1a88aa1e21a550afe2e22e1a4eaa0e1afafaaaaa1a0eaad11a2efa7efeaaaa660eaa61a1a226e1a2e512e86e1377220e7d0a10e21e13e89e521e1ad0ebc0e1a0e80e1a4eaa111e7aaaa1e15e71eaa0e150fe85feaaaa6175f0eaa7dfea3feaa79fe77fe66cefe50fe1e6d50feaa1a1aaaaa1a7efe7cfeaa15cfe54feaaaa83aa50feddc0eaa8aa1150fe3e10adf84fed1e1aa2e70a0e180feaa1e14e750fe73a55aa51a5513aa0abfd10aafedfeaa4e70a0aeafeaa11e5fe81e10e69efe0a10e29e1d112e3a0a9f49feaa1e12e3a0a0ae9feaa11e4fe55e10e6cffe0a10e21e1dddddcdcddaaaa1a551a0a174f0a0aa6feaae6fe8e2fe87afeaa78fe22a2fe1a,0xd16e76e02e13e77e044110e44e73e91e12e74e91dd00441a1a900e6a442eebf4fe44d2fe0b1f3e650fe8e43abfe340e0a09fe0e0aebeb42e0a331aaf41a7f41a4f3f2fe0b0baafe441e0ad0ad4e0a0afe0afe0aebeb1eea1eeb1a6f4f3fe44eb0b0f2eeb0e60eeb9a0eebaaeaea1eeb1143434b15aabfe9a9a1a63a0e409fe0aeaea3434b840e10eeb1e13eeb4e165e73eea5e35e11fee33e1eb4e13310e4b2e15ad10affdeaea9a9a86fe1e708fe77d10affdea1186fe334b15ad3b3b0aea9a9aaa5eba9a9a4e13310e4b1e114ff775a4417e9a1e09fed6e09fe1a6f40e9a5e12e09fe05ee9a0e5a4415a4417e9a2e09fe343e09fed409fe442e9ad00ee40e109fedf3fe2e109fe09fe386fe4e1d1fe09fe10e09fe5e7dc77]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 1644 [0x8678521438678052143878905214387880521433808eb080524387eb08052143808080525a143808180805213870805271387080fb214387082b521438708052db4387080525a14308b8080524387b80805214380808052438ab708052d81438081808052133808080527133808080fb21437080fb214338080806214387080621433808082b52143380878085214387780805214380808052143898080889521438728052143872808052143808e0d052143729d052143870cd08052437080504e1437dbd08021437e0d08521437b81a0805243081a0806214308781a0852143081a280521471a28052143081a052143871a0521433808b89c0805243089c08062143089c780852143089c280521479c28052143089c052143879c1a05213708052147e2f7080521462d70805214362d0808052fa437080531d143708022e214370899521437b80805248c30808062148c308780852148c30828052148c728052148c308052148c387b8d9080524308d9080621430878d908521430828d905214728d905214308d905214387d90521433808d905218c3780e080521470805214dc708052143dc083908052437080580d1437ebd0802143768085214375808062437587808524375808895243758280805247582808052430858080524387eb080524370805243a1d75808052d84308185808052375808052737580806214308,0x286c052147bb2805214728052143a7280524ab628062146f8280521472805214987692805214308e82805214308280521449308288805214308480524361828080521728080527172808052db4728e2d080521728080521c4d7280848052471b280802147b828080524728080524ab728080621472808052149808e2d08052137080521c4d37084805243782d1805213782d05271370520c143782d080621430882d28052147080520c43708051ad143708042e21437bed052143870521ed2f43870525a143871805213861805214387052713860527143872ae052143873c05214387052144a3870fb2143862b52143862b052143876905214387e8052143870521449387880521438792d05214387052113d43870525a1437052d81438718052133870527133870527143380863d05214387062143]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1112) (nx := stop_x_6) (dH stop_P 435 2727 [0x1e46a06cd01d10441d44142123f215a41e16c6cdd6e76c5e1225e1d0e1abdd2e11eabdd11d85e13772eab122f1a10e21e14e04e73e0d05e10e0a220e73e57fe2e15ad1e16c6cd04e10e0abe11e6c1ecf1e9f1eaf87a2f7fe0b20fe20fed8f6fe15a4e13e3a5a5a7e15a5a115ad1dd015a0d1dd122112d20b2e86e13e8188084e177fed3fe0441c2f09b0fe1def401dff1d6f7af7feaafea2fe9cfed01cbf69fe0a1c1f0daffe2f8fef6fea1fe01caf89feea1c0f06a77d14e3a88fe1130e71bff770e310e6a2e15ad1ddd1d15a1dd011c9f01c3f31bef06a15adda9cfe815a1e7ddf8fe0e1d1dd2e19a0e71bdf0e71bcf010e6b2e15a15adaddd1dd0440480915a0e16c6cdd116c6c0e1dde10eeb4e130e7147f0e70e002ee6a9a9a0040e1dd1caf4e7d101c9f00e2a5e119df0e7146f0e7120fd10eda1e11e46a0dd01d10441d4414811ff910e5addd2e7d1ddae145e16611d0e1abdd2e11eabdd11d85e13772eab11ef1a10e21e12e04e71e0d05e11e0aa0fe0e73e03e4bfe0015ad2e7dd9e104e10e0a1100111e91e0a5dfe441a1a9001e95e0441a1a2e963e1ad2e41e066e45e1442e17707e15a0b4fd00442e044fe10b4fd00415a91a0044fe10413e40e94e143e9a1e41e1ad441a1a9001e42e05e468e48e163a3a0e4100b3fadfe001e0aacfe06e156fe10e07e10b2f87fe00e10e0a8e155fe0e14e6dd0e0441a1a900,0x226f3e0119a506a9e042e0a3e00e6b020ff881d8f441e0aa4fe8dffe1e0a1e6b0e01e40e6b3e040480944ddd21fe990224f4004baba2e020df881d6f441a7f41a4f8e2fe87afe452fe072fe90e6b0e01e421fe6b3e04048091e46a03afed2e0114809042e6a0e0fffe88f8fe441a6f4f3fe87bfe8152f40e02e6a11e09a9a009a9a2e05500404158f06a6a15ab4fe773a50e46bd0e04875fe941e6a0d3e71e05e12a2a115a15a1144e03a33a36a6aae040e01eeb11d100d800d0e01e488006b0e052fe0010e00e544fe6a6a0e0486fedefe06a6a15ad16b72fece06e17e30e6a0e0dd4e19a0e721bf0e721af000e6b1e1004eeb6e15e47e04e73e0d05e13772eab0e04e6a2e04e71e0d05e11e0a14ef0e76e02e6a4e06e15e54e079fed4fe213f214f20df200f7af2fe78fe9dfed2fffeddfe8b8b2e15ad1dd3e12e5a6a6a02e5a15a01dd15adda9dfe015a0885a05a0e1ddfffe0e1d5a5a444e12e5a992e15adadaddd1d04400440b3fe0441f9f09fafe201f40202f8200f0b0b20fe20fed01fefb2fe0a1f8f0df9fe7a87701fdffefeea1f7f06ad15e3a5ad1dd1e130e7b1fe770e310e6a1e11dafd115ad1dd12d20b011fcf33fdfe06a1d4f88112e80e11e2f82e19a0e7fcfe0e7fbfe010e6b1e16cd88de71d1f116e04e73e02a05e1377220e70e04e6a40e16cd1fdf4e76c6c01fcf00e2a5e11c77220e7124f0b10e21e1,0x2eba6b6b99882e048802e2a4488241f4006b1e41e91e2a05ee9a2e2a9e3afe1e00e16e71e9114401e41e16e72e91e16e73e940e10e4115e94e19a0e4d45e944112e80e14e86e70990e12e45e12e3a4e94e1441e7dd234f2e1d1d44116e70992e1004e81e01e81e02e5a0e86e12e83e02e118eecc4e5880e01e9ad1e55e055000ee50e6a2e03e12fe23cf9e088004e80087e5d5510550886e9a56a6a2e03e0efe23bf9e055002551055083dfe441044048200efe23af1e03e84eba3e83e51e02e3a1e2a2e5d88dd4e82eba2a21fe99882e048802e2a4488235f4006b1e41e91e2a7e05e82e6a00ee02a07ee02e6a2e00e488234f1e01e43e9d100d8008afe009a9a0e09a0e4d45e90e6a4e041e16e73e91e4207fedd1dfa00104403e40e944fe4e1fe127f9553e48afeb4fe41232f231f504812df9d6b00473a550449a512cfc8fed112fe230f04e71e00e11e9ae5fe0e7d6fe010e12fe9e1d112e3a0efe22ff01e12e3a1e04e11e9ae4fe0e7d5fe010e0efe1e144dd6b6b99022ef4004baba2e0211f881dcf441a8f41a5f8e3fe8e0fe452fe072fe1e6b0e040e13afed04e71e04e11e9a15df0e7129f010e3afe1e17e400d6e1463a0e02a449a506a3e41e04a3fe126f9009e48afeb4fe00229f228f004806a6ad6b0e04017e4d7e400d11004e1473a55002a2a09a506a56fe0d16a012fe227f3e0119a806a55fe0d16a00efe,0xea5fe30e05e6a44fe5e08afeb4fe0e0aefe0e0ebeb216f206f1edf1e3f0aefe331acff0fe81fe141fe7fe35e052fe72fe4e0255f254f0e01eebb3fe1ecff4fe7dfe06e6a41e044fe0e044fe8e0d1e10eeb4e11eea80fe0e70e0ce6a11441e05dfe0e01eeb214f202f1eaf1dff05dfe331aaf195fa6fedbfee6fe31e0d0dae06b6b044fe6a6a0e037ffe06a6a442e01e10e3a3e0221f01e130e3a168f0e3a0e00e6a02ee15e6a001e5a000e5a3e0220f03e5a05a35a5a220e5a0e04e6a001eeb8e043e08afe0b4fe0213f201f1e9f1def33abfe1a7efe1a7cfe30e04e6a440e00e19a88d11677220e70e00e28e12e59a9a4e1677220e70e04e6a12eefc0448096b251f0a250f6b7e03e130e724ff0e70e04e6a21df0144dd04e7011441e12a2a5e140e1abdaa2e11eabdaa10e2a5e13772eab12ef1a10e21e14e04e72e00e2a5e11e0a161f772e0a3e6a2e824af2e85a5a2e8d002e80992e5a2e86e15e818802a4e16e5881441e9ad2e51ec8fe2a2a0e40e9a9e51e12fe246f5e12fe0e09e9a1e12fe1e89a249f2e9a0e12fe2e5a0e81e1249f113e80e12fe002e11e80e12e80e12fe2e5a1e5d5519a249f9e9ad3a3a1e0efe245f9e0efe0e04e9a6e3a1e0efed5511d1e1d442e15e9ad0e3a0efe244f4e0efe006e1553e84eba4e84eba992e3a1e54e80e10e84e10e5a992e13e85e9a4e82e5988085a86e3a1e2a2e5d88dd4e8,0x1e00e32e15eead771e3ce6a0e102e10e28e01e3d3a3a1e30e6a2e10e5a5e03e4b3e03e5a114a4a4e0deea02ee01e12e710ee005ee3263f260f25df25bf1e013ee35e07e11e3d771e35e6a15a15a13e03e4b7e01e316e010e01dd12991a015a33d015a015a1dd124afe20b01d0022b0015a11dd122112991a15a1dd01d01c3f0125efe207fe108008ee33e4d4d1e30dee03e700acfe111eeaeafe0e70e0ae6a9a9a05e1001e5a2e12e3a04e11eeae9fe0e70e0ce6a9a9a05e1d2e16e6a441e10eeb0e130e3a16ff0e3a0e00e6ade13e0221f105a5a002e5a0e00eeb2e5a05a30e5a16ef0e5a0e00e6a2e5a4e0220f5a0eaea4e044fe00218f208f1eff1e5f331adf19af16df9ff]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 1646 [0x214370837d521437aee05214370762f521437080b9d21437f8d085214370849d521437b83c080524308d1d0852143708a5d52143705d0805214308b80805244a3080805200d437c2d085214370802d52143750e05214377cd0521437bb0806214308080621433a08b8080624370806243ab718080621371808062143080806271370806271430808062143e4d083c080621430808062144a30835d0806214308080621446d308b6d080624370806226d4372c080621430808063b214308abd0621437abd08062143080a92143606a921437080a9214370806a92143083c78085214308780852144a308085217ad43778080524ab7085b0521370805217c370805ec143705217ad4370805217ad4308f8080621430808052a14370807b2143708052498ab7180805213980808052713980808079214370807921439808080621439808690806214308697808521430808058a1437052105e437b8e8080524308e80806214308e87808521430808052143d4d08080621449308780852144930840e0521437b80888052430808880621430878088852143080805214323d0833d0805243708062db437b0d052436b0d080524371828052161828052147280527162805271473c2805214728052144a76928052147e8280521472805214497288805214728e2d0521628e2d052147280521c4d62805214c4d72848052461b2802146,0x88d051439878b052db437058a1db437e80521b4d4308e80621db4308052115e4370520bdb43733d8805214308880521b4d4308880621db430800e05214370805284e4371fe05214377fe0521437080570d143708099d214370881d52143708d0d5214378cd0521437acd05214370805210d14308080c9d2143730d0852143708b3d5214375cd05214379cd0521437aed08052437b6e0521437052149e2f37b8080b9243708059d52437080b921437da0852436da08052437d6d080524370805190d43708521bc437080521bc4308b81808052371808995213718086b52137188b052137b818080524308086b521437b808052737080527131908080571c8376808527137085271c93705270b137080527133a08b80805274308180805273708052143190808051c843708521c9437080553e243775d085]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1112) (nx := stop_x_6) (dH stop_P 616 2746 [0xa7e042e0a2e00e2a223f0d88d441e0a188f8ebfe1e0a1e27fe0e00e46a0e0441a1a90e4059f0e0441a1a9263f427a41a1a90a289f287f41a8b8bebeb288f5a40e10eabdd4e11eab278f262f11243f40e120e14a1e119fe3a3a2eab137f1a10e21e10442e101145e133a3a20e3a28fed25a5a6e14afe40260f87a0b0b20fe20fedb2fe07a0028177fefe00e46a001044125ff442d8fe225df4285f27a41a1a9049b115a40e16cd2e5a440e1ae8b0e6c2e1405efe69fe025bf235f7a238fe207fed0227a89fe234f0efa5a770e46a001044125af448135f9d3e904453fe00e6a4e409e904281f027ef41a1a90e04405e6d0e0d995a5a1e0a1e42e14e1a004402e1d0e6779901e1dd257f01122df43e11e6176f0e712ff011d91e146e19e0acfe6eea08ee0b5fe2eea0e02e5a6e0b5fe12eea0e03e19e02e5a0e02e5a2e0b5fe5eead3a3ace06e3a0eee0d5e15eead0e3a4e06e19e014e3a3e32e10e3a0e32e11e34eea1e3a2eea2e35e5aae34e15a26ff1d26bf3e130e3ad1e5a6a6a00e5a15a015e3a5a26ef1d26af15e7336a6a0e101d04e13e3a5a5a5e15a5a115a26df1d269f16e3a88fe11003e7336a6a1e15a26cf1d268f10dde02e3a7e00e3d0e31e6a2e103ee0270f3e04e38e11e3d3a3a1e30e6a3e100270f13e05a5a3e06e4b9e02e5a1e05e3270f0fee07e4b7e05e5a11d15e09e3dddd1e324ee05e3dddd1e01eee3,0xe29bff9fed7a27a20e0d0b7fe0e0ad3e087fe0e0dd0a0a3e023bf0226f0087fe7a2d7a1e0aeefe249fe2e0a29af0290f0e0d0d0adaffed023af7a227a7a227a0a20299f43b1eeb2233441a1a93887a31a1a298fdd0b20b20ddd0a38d22d27a31a1a297f0927a320fe20fe90addd0b90b9dd08d22d27a320fe20fe9001eeb2e0990aa8fe0090e07e9ce0d991e0a0e91e0991a1a0aa7fe0e091e0931a1a91a0a0ad2e00e900441a0098e02a2a99dada2291a1a0e0a0e2996b1e9090a83fe096b6b1a0ad6b0e0993e0dd0dd0990d0ad2e0a6b6b990e6b99d9d900d9d90a00e9099286f9b6fe9006b90f7f90a0a0e9d92e02a2a1e9227a5e0a6b0e9096e0a98e05e9dd1e6b990090090e0ad255f0254f90e6b0219f20bf1f0f1e8f991aff0a1aef19cf82fedcfeecfe3e0a6b6b996b992e090a67fe0090550e5a0d8d0669e51e9a1e54e051e01b8f9a506a01ee75e49a9a3e02e10eeb2e11e0239f01e130e3a18af0e3a0e00e6a5e14e01e5a000e5a3e0238f03e5a4435a5a220e5a0e04e6a4e03a3a000e3a3e0237f03e3a4433a3a2eab0e04e6a002a2a1e5221009a3e56e9a20e53e0556e0400114663a0e01b8f05449a506a044809251f0a0a28cf27fe2e040e1abdaa2e11eab265f310e2a5e16772eab138f310e21e14e04e72e00e2a5e11e0a189f772e0a3e6a00ee40e1004e156fe116a1e09a9a806a55fe116a1e09a9a506,0x4e3a0bdf2b3f0ce1d105507e261221e3a22b8fe0e26e15a6a0d15ad221055a5aba202442ccfb0fe0e805a0012cff116cb7fe02e11e0ab5fe011249f81e12e6c0e6220e3a76fe010e22e5a117e5a4a0e1044d6a02b0fd10d4410884a480966d0e10eab2aff1b1e3a2e10a0a27af1b11247f80e120e14a11d3a3a0e21e1d9fe0a10e21e102e11e6d2aef0ce16e43e05e3a0e02e3a2e00e3a2e08e77eba0e04e6abeba2e00eba3a3a223e3a6e00e2a5e13772eab0e04e6a0e02e3a3e00e2a3e3a4e9a5eab5e44e03a3a2e0a2e00e2a3e3a440e0a1eab1e0a0e21e3a4eaea3a3a0eea2eeb0e2a3a43a3a221e3a1eeb003eeb5540e10eeb1e15eeb7e71eab2c9f43d1e1abab2adf0e16e702e10e0a0e10eab40e1ab2acf00e12e0a7e1223e3aabba3882afe3230e9106a1d14d142c6f60434463a3a1e6abab2abfabab28ef1e3a550e3a0e60a0e3a22e3a0e26e3a48b8b3a3a5a5aabab8bfe3a4e5a43a3a221e3a0078b8b2e3a1eab55d0e1ab2a9f02e10e0a2e16e71eab5a3a3a1e5aabab2a8f3a3e5a440776e8b0e11e8b1eab1e3a11ab2a7f0010e2a5e13771eab0e310e21e10887a32090ad6cddd4d44065fddd22d0887a320fe20fe9001e41e00e485fe091e02cfe5e95e02e41dfe1e0d5e42e0ad0e00e484fe097e0adfe2e0a3e023cf0227f00adfe0e0a0e2edfe2e0a29cf0291f1e0b7fedd7a2d2b7fe087a227a0a20fe20f,0x3e133a3a223a3a0e310e23e15a663a5502a27b40e6cba2024e05a5a2e0a2e00e2a3e5a440e0a225a5a1e0a0e21e5a445a2d1f6c2c0f5a0e2a2e5a45a5a221e5a005a5a0e60e5a0e0a5540e16c2bff02e10e0a11443e1222e71e6c11445a2d0f6c2bef5a5a115a5a000e5a3e6c0ebb1e5a2e6c002e5a40e16c2bdf0010e2a5e137722770e310e21e11e01eeb1e05e11e6a6e1be00e2a5e1377220e70e04e6a000e2aae12e3a9e03e41e00e4187f09007e90e09e40441a1a9d0d9e042e0a2e00e2a22cf0d88d441e0a18ff8a9fe2e0ad0d1e04405e6d0e02bcf99092e0a256f0122bf42e10e668fe66130f01d901e40e15e1a1e02e42e14e1a6e1442e0d2bbf00e10e0a0e122af46e144e14e64e01e3a6e023ef03e3a33a3a2eab1a1a0e04e6a7e54e050e0449a506a0e404031a1a91e0662e0229f065cfe00e6a112def2ddf3cbbfe2e056fe0e056fe0e011d16c2baf02e10e0a7e12e6c116e5ad16c2b9f003e10e8b0001ee1d16cb9fe0e188012e5a0e6c2e5a4a3e103c1fafe4100116c2b7f003e10e8b00be102dbf62d8f1e02d6f2d3f661e0228f08bafe66effe654fe0e03e6a5a0660e055fe0e055fe0e05a0d2cff6a02b6fd102d5fd5510584aba506ad10e3a0e10bff2b5f1b3a3a2e12d4f1e10a0a27cf1b1124bf511d3a3a0e22e120e14a1113bf0a10e21e1d11d12e3ad3a3a0bef2b4f9e104e10e0a11001100d5e1,0x3e87e6a3e0de44a4a2e47e12e420e14a3e121e4d443e95e144d04044027a20b2f0f4404401e100ae758fed21105e14426e11c1c10e3a5e4d00e407fedada40144d04044027a238fe2edf440e10dfe0dfed2e14403ebb7e72201e16e05a5a0e02eeb3e5a0e05a5a225a5a002e5aae00e2a5e1377220e70e04e6a18e00e2a3e5a0e02e5a5e040e10eab2c5f1b4e11eab266f310e2a0e120e14a1e1d3a3a2eab13ef310e21e14e0112e0a2e00e2a5e10e0a223a3a1e0a0eda1e140e1d2c4f02e10e0a11447e12a2a1140e1d2c3f00e12e0a110e2a0e14a7e140e1d2c2f110010e25e137722770e310e23e140e1d2c1f1e1001223e1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := dS 1655 [0x5214308079d5214987eb18052137eb0527137eb052714308eb8805214308eb18580521308eb5805271308eb079d52147580525a437580525a143085806dd21437052d814a1d71805213a1d7052713a1d77805214a1d71ae58051437580c72f2143758785214a1d7e824d0521430824d880521430824d05214a1d7580f52f521375805213e2f37584805243758054a2f143758521bc43758012d6214308587812d5214308eb012d521430824d012d52143086ed012d52137580520b437586b521437580621436d3085878521436d30824d0521436d308fbd052136d37588b05243758053a2f143758521c9437ca0570d143708e05214370521bc2f437ca0520c437ca052a1437ca6906214308ca058a1437b8e8ca0524308e8ca06214308ca052fa437ca0621449308b8ca880524308ca8806214308ca39052437ca58062437ebca052437ca05243a1d758b0d052437f8052194d4769052194d4308e8052194d4308052194d44930888052194d430888052143b5e080902184d36062184d36f8052184d37052184d39870621a7d36f80521a7d370521a7d398705210d2f43705242ddb4370570d1db43705213d2f43733d090214609021b4d4609021a4d3628d0621360621a4d3688d061436f828d052137f80521a4d37f888d051437052135e437052a1db4370521bc4370521b4d498728d052139870521a4d39870525adb437,0x580c9d214375830d52143758b3d5214370562f521437e8d052143796e0521437052142e2f37580b9214375805190d437e0d585214371858052d8371858995213718586b5213718390521371858052d843085899521437580527131908580571c8376858527137585271c9370527fa137580527133a08185805273758051c843768585214375875d5214375837d5214370ce05214376ee0521437580b9d2143758f8d5214375849d52143758d1d52143758a5d52143758c2d5214375802d5214370262f521437d8d05214371858062137185806214308580627137580627143083ae062143706c82f21437585b0521375805217c375805ec143758052a14375807b2143718580521398085805271398085807921437588952144a3085852135e43758058a1437e85806214308e858785214308588806214308587888]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1112) (nx := stop_x_6) (dH stop_P 755 1700 [0xe94e00e4274144dda2fdf1bbd73a844115e91e3a2fbf5e10e41e15e1a3e10e22e4111e45e161e1a3e101e17a4477d12d72113e4d2e122ae42e10e46e10e8b110e41e12e43e94a11221e18e1a04e14e41e14a4a3e15e51e13e54a110e28e8c0e15e01e18e07e50e02e19e07e535520e53e03e5a9e02f5f3e13e5113e52f6f110e28e8c0e10a57a2285f5e51e13e54a110e28e8c0e1407a22faf0027a015a41e128fe28fed2e1223e1287f7a2402f8f07a27a22010e5add1142e12f7f14a5e17e040281f42e0403e42e7f555e49e1441e13e40e15e1a7e00e3a9a9a6e1441e16fe553351277205500e12204421277fafa550d012207fe04402ee03eda5e01eda5e3b18ee03e7a06ee01e7a9e0a1e11e00e56e160e7d0e70e04e6a112e2bae52b2b6a6a7e0553e001ee0a06ee01e29e0a3e05e8d112e0677220e70e04e6a5e89e56a6a7e08803ee00c0c1e43443e05e13e04a3e1ce420e14a3e121e4d443e95e19e08e59e900ae3b44882eff1e0283f2e3b18ee004ee3b442f1f42eef1e011ee3b1e001ee3b5e01eda5e3b1fee05e0a6e000ee21e001ee0a06ee01e7a9e0a0cee01e20bee0a1e07e5644220e40e00e25e1004e46e160e42f3f0e40e04e6a3e05e84e04e6a244660e41e07e121e43444e0ae12e420e1d3e121e44c443e93e12e42219e59e015e6a5e99e56a6a1e07e91e800111e2b9e56a6a1e07e93e52e7f3e53e4,0x1e3a4e07e40eec3a3a8e1a0e01eecae42e12eecae1a4e02e43e00eec3a3a8e1aeaea40eea6e91eea4e93a3e41eec11440e03e1a4e70e1bcbc1a002e0a0e13e7110e41e13e44e10e21e18b8b40e8b6e9005e1a0ebb3a3e41ebb11bc1a0e03e1a4e711bc1a1a446e1be1a8b8b40e8bbe9773e8b0e4226e1a6e0adfe0a0a4e0adfe8e0a8cfedd7a2d28cfe7a227ad4427a20d08cfe0ad4e087fedd0a0a4e087fe7a2d7a7e0ad0441ad47a227a7a2242e07e9dada22406e1a002e9221a2e0a21a1a1e0a1e03e907e92e03e42e12e06e1a3e13e0bbbb02e43e01ebb08e1a4e02e43e00eec3a3a8e1a110e44e73e92e18e1a2e04e73e02e18e1a0305f16a3e0110304f6a3e0114e02e43e0d88408e1a4114e566443e03e10e41e12e43e94a11221e18e1a442edf177442f0fbb7411e00e4002e46e056fe05585e50e03e6a2e80e05889a3e555fe1e51222e50e04e6a8044512211221024407fe2d0e156fe305f00e6a1155fe304f00e6a2e00e4301f1e41441a440e02e45e92e011dd441a1e0117e02e43e02fff88408e1a1e09a5e53e13e5253f3e521e76776a6ade08e1559e121e7677116a6ade003ee12e4300f04e411440eaa6e92e1ae1a2e04e73e02e18e1a6e17e00e4124afe72d125efe72d7e1d1e4300f02e44e02e44e06e1a3e14e02e43e01ebb08e1a3e47e02e4d0e42fef42fcf2e44e019e02e43e00eec3a3a8e1a9e54,0x4e02e43e01ebb08e1abb316f4e4004665e90ebb5a1e41ebb110e42e72e94e7112e41e16e75e9bb6afe5e4142ebb5a5a344226e1a007e42e18e1a7e87e74e04e14e02e43e0d88408e1a3e01a1a00e1a3e05eec04e1a3e0113e6ae0100662e0100253f01001e131ff31ef7bbcfe1d0dfe312f02e10e0a2e1bb11bbbb5e1d0dfe311f003e10e8b00110ae1d0dfe310f0e15503e71e0dfe0e1bbbb14a4abbbb2e107b117b1bb0e10dfe0dfe30ff00e12e0a6e16a030efd10319f1556afe504a317f60e10c4f30df1b1bd2e1318f1e10e1b551b122d114a11221e1220e0a1d1e1d170c3f30cf3e104e10e0a0e106e160e10c2f30bf0e07e105500e1d2e23e71e28dfe1e25e16a0d1314f122d6c6c00e10dfe8cfe02e1660e0880116eec1e0dfe8e14a0e11e6bc1a1b1b0e1a2e10e1b551a4a116eec14e1a1d1e7d308f3e100e12e0a0e10e00eec8eba0e0a2e45e79eba1e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 := dS 1714 [0x80521fc2f437b8188805213081888052d813088805213cc78806b5213705d88052137b88805214a30888052d814a3088805200d137c2d8805213788062133a70a8806214308b8880621430888062143ab0888062d81430818880621378806214a3788062146d37b6d880621430888062126d43082c880621430888063b2143080643e214371878880521308788806214308788805217c3084888052437488805214308784888052430888052ba4377888052ba430878c0d880514308788805ec1430805214b7d377805214b7d308f88806214308f8788852143088807b21437880525a14308188805213980888079214378807921439808880621439808788852143980893d052143793d0521439808888906214308888952143980808d8805213788052d8149308880520b137880621493778885214937888952149373cd052136f830e0521470520c2f14370a0521423d7180521323d70595214323d08890521423d739052133a70a39052437b8390521430839052d843739052d8143083905214a37093902143766d390521430839062143739065214308390595214308397805214308390521439808390521493791d3905214308e5e3905214308dce39052143088be39052143086ce05214371de05214375805242d437580570d143758099d214375881d52143758d0d5214377ce0521437bce05214375805210d14308,0x78052fa14308052fa143980869052fa137052ab2f1437052b4e14370b9214493705214be2f370d5d2144937da521449372b52144937e8e0521437b1d05d81449308b80520b437b80520b143080520b43ab70520bd8143089bd0520b143080520b143c5e08fed050b143708d0527137b805271493080527d814930868052149370a0621449308062d814493080620b14370627149377fd062143708d78052147780520b143087805271493084805244937480521449308052ba4493705214ae2f3707b21449370521495e9870525a14493080520b143980805271493980807921449377de05214378805210d13730d880521370a88052133a08069d521437b80a880524308880b921437b8880b921430888059d5214308880d5d21437da88521437882b52143709d052143788052d8133a0888052d843ab0888052d814ed308b888052d84308b1d8805d8143088805d8190d4308880521bc430]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1112) (nx := stop_x_6) (dH stop_P 801 2004 [0xefad00328f1efa3e1bfe88141bfe1bfed2000e404044044d05e42e10e21e1222e44a4a2e1442344fbefe2e42e3a1e2346f345f2e122326f1e1323f3e10e4d28e9343f27abdfe7a220e41144d2e49b324f9b114a7e98844116e47e144d9e2d5e21e42e14e25a5a441d0e1323f19e21e06e11e6a15e56e7b0e535522e5255005515e500e54a5e18e53b3b5255050550550e13e84a4a206a440d4112e46e1bbbbdbbd33cf33afec1e0dfe330fdbb5a5a0ebbd001e5a1d77333f32ff1e142e17b14a6e13c055bb7b7bdda00e3c7bd117b7bd7b7b335fdd332fbffe7bbefe0e1441bcfe7b7b40e7b1bcfe7b7bbb7ec0553c3c7b7bdbb7d77dbb7ec71e10dfe32dfec4e70ebb6e7da0dfedd0dfe0dfe1eda0dfeda0dfe2f9f1c8f04401e0dfe2eda32230dfe0dfe58fe58fe7a9eda0d17a6a1107addd7a310f1e7addada7ad7abdfe2f8f69fe04407a00310f2e7a3223399020020edabb002200990da002eda19b324f89fe1bbd77ec110e08101bb1d12bdad100d0551bb1d11d0e10dfe0dfedd2e11e0dfed3e1da0dfef5fe0099d158fe58fe0dfe0dfe13c155bb7b7bdda017b1101bb3c7ec4da000eda009e91ebb08e1a4e00e13e01e15e76e00e10e41e12e40e93e12a2a3e10e41e12e43e94a11221e18e1a4e02e43e02e18e1a110e44e70e96e10e41e12e41e94a3e103e14e4004e18e1a113e41e14e76e9bb661a557b6c6c0ebb,0x440e15e70a0a990e1000e1441371f1e7d366f4e1444a4a01e17e7220203e14233af00dd015a2339f0024062fe5a338f0055023a27337f0055044303f04e7bbe5255005523c1ddada500e3c72bcfe0055113c3c221e125e4d3e10110e44e10e40e1226e12e22e4225e92afe2afe336f2afe1e2d44223e4d442afe2afe4471a1a2d5a5a2335f440e24e71e2365f24e7334f1e78b4e720e70e98e7440e76e20e4d36af0e4da4e97a00330f7a22d0532ff07a27a0d04461fe040427a4238fe4ffeddd007a047a238fe2bffe00550220550310f007a0e20a0a7a360f0e0b447a0e21e97a2422d238fe238fe38fe226e1a4432df7a20e7a220e9d26e91a1a32cf7a1e0b27a7a90927a238feddd007a09091a1a38fe20b0b07fe07fe440bd7a04e7a900d32230e907fe07fe907fe6e9358f77281fafa147a235df355f38fe2841357f354f5a288441a1add0e2c404400e41a1a339904afe2c26cf1d2cdd0d02c1d2c32bf002c5a5a107fedada80142cd353f352f34ff1441e7dd3e1044115e733990e141d5efe7351f34ef494fe5ad734df243a2dd77e80881e188d89b5e828801100e2b2e419b9b8ddd8047a238fe24efe0224880efa347f441e7221e1044116e70e07fe2e15a5a232af0328f001234cffa2e4dd1a1a220e9884044044329f0028af35530e07fe0e0b442348f4460fe34affafa84411fa2b2b1bfe1bfed1144112e2b1,0xe3dfe2e104e1312e63fe3bfe38af2026e13e8044390f838bf1e45e90e845e804e12e3a9e903e10e46e11e42e94e10e44e138ff1e11e42e9009e10e45e12e3a2e96e13e5110e51e15e533222e154402038ef0e8bafe483e42e80e24e488bafe00eba50ecb1d24423e101e11c1c0e42e8d7e1cb405544cbcb1c235d3dfe100363fe389f12244211e80118baba52d388fd14421e13442e16110e2387f0e27e13e22e10e51e126e16551e20e0a10e23e10bafe0221d212201c215a0e128fe28fe386f1e103e105d2207a2522042441e2b8fe00d0e2ad01e200b8fe2e23d4e20e90902346f0e40400550022b8fe7a7a27a3e27a0e2385f2207a7ad7a2d0e26e92e0b00931a1a226e1a2e10e24e4005e41fa04eaea1a345f4012380f110501c2110e9b2b2b37ef11d1c22e44afe1e47e92c426df1044ddd1a91044ddd11221211a20e46e11e42e96e10e47e12e3abe90e45e12e3a2e94e144e13e4112202142211e8044000eba5237cf0550e1ddada37bf3e8044d8d1e45e90e84116e46e13440e27e91e40e2d1e236bf4400340f33ff0e7bd0e7b222e40e5a33ef5a5a9b9b5a5a446e236af033cf7b7b378f1d1e7d369f0e7b0e10e06e733224e10440372f44370fd1a1a220e988404404433bf002e4f35530e07fe0e0b442040422c2c2748441e7221e1044116e70e07fe0e1441e7d368f044115e70a0a996e1441e7d367f3e1001,0xfa110fefe012d1349f11072121d8100350f0552d0e2d2e1dd1e1342f2e13e22e54ecb5e521103e140e1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 := dS 1652 [0x8694805243769480521430869052ba4376907b21437690525a1430818690521398086907921437071e5214987052edd1437180521356d70595214356d08780521456d7b88b052437b88b052143088b05243ab78b052d814308098b02143766d8b052143088b06214378b0652143088b0595214308788b052143088b052143980891d8b052143080a058a1437b8058a1437058a143ab7058ad81437068a143678058a1437f8058a1437058a14398789058a1437e805242d137e80d0d521373fd0521437e80b921437e8059d5214308e80d5d21437e8da521437e82b521437052145e2f37bbe8052d81308e8a6d052d81308e8b1d05d814308e80521bc430805213c2f437b8e805271308e80527d81308e805213197e80521c937bbe8062137e80a06214308e8062d814308e80627137e835d062137e8b6d06214308e8062126d4308e82c06214308e8063b2143080682e21437e87805271308e87806214308e8785b0521308e848052437e84805214308e878480524308e8052ba437e878052ba4308e878c0d05143087893d05214308e807b21437e80525a14308e80527139808e807921437e88906214308e869052d81308e869062137e80521356d7e88b052137f80521485e7052bb2f14370a05214d4d7052713d4d78905214d4d7bb052fa137b8052fa14308052fad81430836e052fa143080526b2ffa14308062fa1437,0x1807921398707927139870792714398085fd079214370625a14370a062149871806213987062713987062714398085b0521398705217c39874805243987052ba4398705ec143987f8180521987f805271987890570d14370b52f521437cde052143718061e52137061e521437a2d89057137890571c8370527125e37188905273789051c8437052125e4378905200d143088de05214377a521436890525a149808188905219878905271987890792149877a0521467a052149877a8905214789062149877a052143789059a2f14370cd052144a30889052a14374cd0521437690b921437690d5d2143769da521437692b5214370c52f521437b1d6905d8143086905d8190d43080521ac2f437b8186905213081869052d8130869990521370a690621430869062d814308186906213706d2e2143718697805213]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1112) (nx := stop_x_6) (dH stop_P 919 2057 [0x45e839af005e0b07fe07fe821fbfb7306f44111e8112e83e15e0b0e144111e83e12e85e70a0a990e144111e83e104e85e70a0a990e1000e17e805e15e8211009e14203dfe3dfe0c3b8f0c0c00d0c0c055044302f04ecbbe5255005512e8d225023b6f11c1c0c0c055011224d3e43b3f5e905e8317f84a4a44221e41e103e11e9c0fe240e2d442e21e9883bfe7a20552d07a0b0b205507a7ad47a20e7a2e21e905508dfe0027a1e20a0a23aff07a7a0e20b0b990e24e9397f20e90e0b0e900227a20bddd002091a0b0b2090e07fe24407fe2d5e29000b2e21e0b926e941a3a7f11d722b7a23acf3a4f0b234af3a6f13a3f3a882b40efbdd2c4fbfb26ef1fbddd0443efb339902c2cd00fb1fbd5a5a10b2396f00fb349f002dfb3a2ffb13a1f441e7dd3e1044115e733991e11ffe4afe71ffe3a0fd5ad7239ff0012bfadddfafa44111e8112e83e15e0b2e15a5a2395f0350f0021e8239ef9b0e8d0e81e0b45e8394f005e0b07fe07fe84404044043a3a5a0c344f1e939cf44223e1a393f27a7a343f420e4d3e45e5a392f0e5a446cd1e43e1a391f3e1342f1e12e0888e15e56ecb0e5350c0c2e525500e45513e501e5223e15e53e2b222eba3e2050550552e12e44e1000e2c0fe1e122d6e10e22e18055210ecb4d2cb1205588cbcb72815521cbcbd2cb110128872d2e28dfe04401e2008dfe7e2d29090393f22fafb2fe07a07a,0x40d042055335220550b9fe007a0a0a7a1e20a0a7a3cff0b0b0e7ad27a2d7a04e7a9002e1a0e98e1a3ccf8b8b0e16feeafa880efa1442c0e426ff1d2c1a1e90e2c30e43bef6e1ad0041d2c5a5a11a23c6f00433bdf5a000e1443e10e40e15e8b3bcf6e1a112213e44e130e43baf6e1a5a5a1416fe16fe5509a523cbf05500baba512dd2284e407fe43c5f00430e43b9f6e1a1100440e14e43c9f81e54e7b0e535522e5255039df7b45503e5d2e53b3b5255050558e5a550e5a206a44005a5a9b5e44a4abe4144bbfe3c000e13e41e3c1bbfe3c055dda00e3c0e44a4a113e4d7e1001e17b45a16fe055447b7b446c6c0eda6cda4404401e6c0eda0e4220a0a0e6c7a9eda07a5a110447ab9fe0e7adada9939cf7a4404407a00b9fe0e7a0e422339900220dada99002200990da002eda19b4110015ad8b8b16fe16fe1105a10e42bdad0440055da4006a6a15a5a0e28fe5e51e1554a110e28e8c2e13e53e42e84e5d99224e94421e14a115e521e4d4421e9d1e9d1e1d5e15e51e7b0e5d50c0c2e52551a0c7b45511e21e5220e7a03ee29551e1a2e4221e7a455289f5e1a11fa9b6e4288f110e9b2efadd44d144d44226e1a116e46e119fe44220e4d99222e911243e2b9e521e9d9e9112e42e145e12e3a3e95e842fe3b5f1e10039bf7e11e4111e43e13e4a13dfe0e13bfe3bfe3b4f110ecb001e17e70e3bfe2e10e83b7f0e81e0b,0x20e57e042e03bfe5e52e054e0d09e515fe52e055002e85585e5d557a05882eba513fe52e055002557a8d447a044513fe14e03e4b1e09e91e2b00e2b3e85e03e4b1e07e98844fb442c3e4b3e07e4be0111ffe4415e03e4b1e05e91e03e85e03e4b3e07e40e50e100e59a9aae10e51e0ae15e40e1b5e12e3a3e904ee07e35e11e03e400ee00e30e27e93e02e120e5a65a5a1e05e1003e19e07e120e4332e99e1dbdb1baba0e1ea6e10a228e3a70e12e1b2e19b1e3a5e11e1b0e1ae04e3a2e0ae12e0105e3a1e06e175e1b0e10e1b5e3a5e1b0e101ee02e3a2e08e15a0e3a4550e15a3a1e1b4e93a3e42e3a000e40e27e9be011ee3d8841e00e3d4e31a6a6a3dcf0e56a0e03e1f3dbfae16a0e03e0f3daf4e1001e93d8f441e50d11d1e3a1e74b4b5a5a1e02e35e14e1a115a5a1d004d44d46e95a441144ddd1e4d1e9d44e03e42e16e7be9003e93d6f4002e90444e01e3d1e0d8e988347f1e01e39e912211e00e30e2be9115e40e1b5e12e3a3e90224114eaa2e10e31e16e73e940e1d3d1f1e10e7b0e16e8b2e5a222e13d2fd2284e407fe43c8f00430e43c4f6e1a112213e40e15e8b3c2f6e1a11440e13e40e13c7f116e8b3c1f6e1a2e8b11440e13e40e15e8b3c0f45e9113e48b8b7e12440e8b1e96e5a2e8b055023d435055004e7b6e535522e525503e5abbfe665ddada5a5a15a27b05506523d0f4e15a0e16e20baba57a2,0x9e54e6a55002e85585e5d5510fe05882eba54e6a5500d5510fe8d4410fe044521e52e83e35e81e58e1a5e02a2a1e5227a0e5355]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 := dS 1619 [0xd81437052a7136062a143678052a1437f818052a137f8052a7137f878052a147052a1bad437052a0c1437052a15ad4371807b21361807b2143707b2713607b271437f81807b2137f807b27137f87807b214707b21bad43707b21465e3707b20c143707b2a143607b22a143705277d14398080521fd2f43717d052143980867e052143753d8bd052143080524b2f1398705210e2f398727e0525a1430805274e5a143084bd055a1437055a19ad43753d0525a143080525a1cad43080519ad4398753d0a0521498080524ad149876c052149870524ad143705216d139870521ead39876c05214398082b05214987f8e052143705190d4398705215c2f437f6d0521439808180525a13718052175e371805213df2f7180521dad987180521cc98718990521398081806b52139808180525a143080521475e3705214dad987990521439808052145f2f3739d052143980805275a137a0d0527137a0d05271398080527130bd7f0d052719870527198197a2d057139870571c8398768052713980805271c93980853d052713980805275a143081805273987180527139808a0d0521437a0d0521439808f0d05214987051c843987680521439808052141f2f370521bd2f43738d05213987052197d398783d521439874c5214398718079213618079214370792713607927143753d0792143707921cad43707925a14370a079214987,0xf805216d137f80521ead37f805190d437d8e052143716e18052137189ed0521379ed0521437052144f2f37f8a2d057137f80571c837d5e0527137052764d137f818052737f8051c843705264d1437052140f2f37f838d052137f8052197d37f883d521437f84c5214370521ad2f437f818062137f80627137f8062714308f8187805217f878052717f8785b05217f87805217c7f8784805247f878052ba47f878c0d05147f87805ec147787a052147f87a052147f878062147f85b052137f805217c37f848052437f8052ba437f805ec1437180520c36180520c437180520c1370520c4d7d3705270c1370620c1437f8180520c37f837e052137f805294e137f8180525ad37f81805d3d137f805d3d7137f87805d3d14705d3d1bad43705d3d0c14370a052a1437052a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1112) (nx := stop_x_6) (dH stop_P 1002 2280 [0x1123f6f0550e5a59a123fbf11221620e15526e806e15e82884e188e10e81e1223f5ffa1005e89e59e027e09a2e50553fbf25513e9a21eba55e0304f2e0553faf0e2b400f2b595fe3e5f2b3fcf112b2b20020eba2261e95fe9b9b2b2b1e595fe3e9f1104e52b881e52b2b252550500e59b8efe2b001100e2b6a3e0111e51e14a3e50050e2b52b2b2e53f4f500e51003fef2b5eba2e2bbaba2bdaba2baba0aba0ababadbdb0eba11e9abe5d55e2b9a9a88252553f3f50a551b1b0e513fdf2b1dddda3f2f9b110550e1ddada3f1f1e523e8f13fbf11221052551629a5112e2b2e82b2b282883f0f8088000e813e80e088d113faf5510baba52015521155d2b55d3e4f2b37df113e2b0e52005a5a22332209b9b2b2b55d3e7f1100112e6a3e010e03e1253e2bbe521e1a3eff0ebc0e1a0e50e1a128fe28fe3eef9b1005e88e56e1a5e85e04e820e5ce01e1a9e56a6a4e02e1a001e8003e85e03e86a6a4e02e1a003e89e56a6a6e07e43e89e9a24e81e6a9e01e1a0dee05e0a6e03f0f6e0ad8d84e03f0f82e0a3e03cbf8834cf4e06e0bd4484e0d0e03f0f9e0ad0a0a09ee010fedd10fe5e0a2e0d83e00e2a1e10fe885e0ad10fe0a0a6e010fe10fe39ef37bf10fe10fed410fe443ebf883e8f1e80e94e8d005e0b07fe07fe007e810fe10fe8810fe5e80e9881e1a8807fe5e02a2a1e58810fe0e5355d0e57e042e0d4e51e6a3e5d0,0xeaa5e4fafaaaaa1e3d132efad0eaad0eaa4c44226e1a0e51e10e8412f0e1410f0e167740afaa10e28e11e510e56e1677409faa10e23e15e45e7d442e86e15e81e03fe84e144d14e51e17e5211aaaa4e12e520e1d10e5d18e73eaa5e10cee06e76e040ef5e0a2e5a4e040ef12e0a2e02e14e05e0b2e5a6e040ef9e0ad0a0a04ee06e15e0a2e0d13e02e15e0ad0e3a6e06e10e01e10e840bf112e00a0e740af0e76a6a8e11e00e56e10a0e7409f0e72e6a004e40e03e9d442e86e13e80e9884e13e85e12e83e0b4e5a00d14e01e13e76e04e10e83eaad11d14e82e72e2a1e20fe1eaa1e1a1e46e15e1a774e82e74e85eba00ee1a55408f406f82b002b2b5523edf2e08e1de321e011e09e81e09e32b2d0022b05e52e2b4e52b2b6a6a7e055005e89e56a6a7e05500855a5a205406f19a51550588407f3a9a7e59a1e55a5ad1e54b550eeb0e42e9a28e524df1e5223a33e52551a1e50e1a553a855a5a2d010020e80e5881d4e89e521e1a3ecf0ebc0e1a0e50e1a3ebf7e5d56a55001e1d3eaf1e03e36e1ae52215e9a20e5d7e052e05e52e2b4e52b2b6a6a7e055004e86e03e4b7e0550016a0d3e6f2e0441a1a91144be6a8e06e19e37e87e6a4e02e1a1e3003e2b9e59e06a7e09a2e51e9a20e55e0305f3e0553fbf15520e82e13e82882e151e1880e13e521e5613b3b1211010555e181e01e87e122ae52e10e54e123f7ffa0e5a,0x677220e70e09e6a1e07e15e83778e05e11e00e50e841cf552e00a55220e50bfe0bfe502e80588ba51e05e57a5d50a0e5417f0e50ffe0ffe500804457a227a7a4d40a20ffe0e016fe16fe005a5a11005e13e1f04e13e0557e13e0f01003e45a5a5e1424f440013e40e03e4423f440e05e9001e42e6a422f442e02e45e1421f44007e45e7420f44004e40e03e441ff441e03e4d100d5a00d0e0d0e0d0e3d37e9113e45e141bf0e4413f0e440cf0e9d4e9008e90e03e93d6f6e43e1442e11e3416f441e30e6a6e14e07e81e00e322441e34e6ad005e46e00e42cfbfb41e3415f441e38e6a5e02e56e11e3414f441e34e6a003e36e82e50e322441e34e6a9e51e25fe41cf5e25fe0e05506e71e25fe1e84a114a12e80e25fe2e5a0e82e14a113e80e25fe002e12e82a2a1e101ee58e0ce10025fe1e12e80e15e525fe3e11e7114e04e100d85e5227a3e58e0251f1e00e513e80e041af0e7412f0e740bf0125fe25fe6a1003e11e07e5677220e70e00e2be11e00e56e160e7411f0e70e04e6a0e02e19a55253f1160e7410f0e70e00e6a5e10e51e10e841af11660e12770a0a10e3b8e11e510e56e12770a0a10e3b3e15e42e73e4bd442e86e15e81884e144d14e51e17e5911354e16eaa0e5d110e28e8c2e15e50e0c1eaa4c31e0c5e35512eaa5519e2d5e2417f9e2aaaa556e15e25e2a1e2d02ee21eaa1e1a2e41e245528cf5e1a1,0x1e11e00e56e11e3419f771e34e6a3e00e56e10e322771e34e6a3e07e80e3220e54e04e6a17e01e16e75e0550e10e84a11000e167722770e0a10e23e18812e84a110e02e80a0a223e5a4e15511881e12e805e11e833222e5a5e87e79e0110eba1e1baba6e10a0a10eda1e160e7d1e70e10e52e155d550e27e140ff0a10e24e10e51554e167722770e0a10e21e10552e155428f2e163a3a22e3ad426f1027e11e81e10e84a0e1428f0e1688220e840ef010e25e14e52e13e8d55224e540df0a10e21e155d1e10442e104e133a3a20e3ad425f1026e15e89e531e81e5255056e5a1e07e5677220e70e00e29e11e00e56e1677220e70e04e6a4e06e1644220e40e04e6a2eba3e53e16a6a6e1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 := dS 1485 [0x4d62143634d0621437e1d621436e1d0621437182c062137182c062143082c06271372c06271430806b82f2143706e3d14362c06e3d143718063b213718063b214308063b27137063b271430807e063b21430806692f3b2143080647d214370647d3b21430803b2126d4372c03b21437780570d1437786c052147782b52146782b05214718780521cc71878990521308187806b521308c6d05213618c6d0521377805214cc7789905214308c6d05214377805271197a2d78057137780571c8377805271c83086878052713087805271c93080521aa3605271aa371878052737780521419778051c84376878052143080521aa437780557d2143087805200d1430878052714a308ecd052143750d5b052137095b021365b0621361cd05213605274d13606217c365b05217c37bb4805243748052433a73c480524374805244a370948024364806243620d480523620d48052437fc4805236fc4805243789e48052437cbd48024364808dd2436eb48052437480524ab61848052361848052437480527364805274373c480521430848052144a30850d48052437485b05236485b052437480527c364805247c37bb052ba437052ba433a70902ba436062ba4365b052ba365b052ba437052ba7c36052ba47c37c0d5b05136c0d5b051437c0d0517c36c0d480543605ec713606ec14365b05ec1365b05ec14374805ec43605ecba436,0x6b62143710e062143739d0621437f0d06271606271196062713197a2d0671360671c83606271c8370627187d3768062713706271c9370627133a718062736180627137f0d06214606214196061c8436062187d4376806214370621c943775d0621437037d621437062713e4d70657d21437d1d06214370a5d62143706200d1437062714a37c2d062143702d062143738d062136062197d3683d62143683d06214374c6214364c06214371835d0621370572f62143706b3e143690e06214370d1e6214370623ad14370627146d372cd0621437dcd062143757e06213606215d2f364fd0614363]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 1112) (nx := stop_x_6) (dH stop_P 1069 2741 [0xd2c0442f1e02c2cdbd2c2e02c2c3abf381f2c0e0dfb6e0435f01e2c332c2cd1a2c2c0e02e6a433f442cfbfb0e02e1a3e01a1a3e0eaea3efb2e06a6a4e1a01ee31a3aaf1a35bf1e31aee00dee4b2e93a9f935af1e4b0cee03e47e044300f442cfbfb2e40e05e6a4deea02ee01e12e71cee0eafbfbea0aee0d02efb1e0dfbdfb04a7e01efb3e03ccffbfb358f3e04a4a3e0d05efb1e0d44fb2c2c5e0d3e02cdeaddea01ee02cdd2cea0f8f70feea8e020aee0d02e2cea430f2c2c32c3d2c1a36e02c2c3a7f37ef2c2cd42c0e0220e00e2c4e01fb2c5a5a132d001a5a001eaea1a1adfbd1b1b3022d24a31a1a20e02e1a3e01a1a2e0eaea2efb8e1a1cee33a6f442c09ee0ae31a1a3a6f42cbe3fb442c9e008ee33e4fbfb357f1e30dee00aee31a1afbfb2c4fbfb357fae02e11e40e04e11e3d441e36a6a4e9111e1ffe5e03e4b1e07e93e004ee3b3e43a5f4356f3e008ee3be009ee33e43a4f4355fbe0a13ee01e3be04e32e15e06e32e19e04e32e1be00cee33e41ffe1ffe354f3e05e301ee000ee31a1a1ffe1ffe141ffe1ffe354f1bee03a3f4494fe05ee3ae01a1a3a3f494fece00b0b4477e30eee02e5a3e009ee301ee00e43a2f4353f0bee005ee35e09e2d1e208ee02e3a5e2de00eee31e21e05e310ee02e3aae05e03fe2e3a5e06e32e3a6e05e03fe2e3a08ee33e4fbfb352f1e31bee00cee33e41ffe1ffe351f3e05e3,0xd0edb119b9beaeafafa0e1b11e1b46cf9b11dd1b0e21b1b439f1b1b660e1b1e9b460f9b3e1b55ead220438f64a45ff6226dd437f11c1fe70e3a2b110e9b2b2b436f1145df3efe3a6e0d7e0dddbdddb09ee0dc1fed9b3e0db9afe99fedb6e02d8e045af09b26d62d269bd9bdbd9bd9b6e09b9b0e2b009bdd2e9b0e011e01e9b45af9b006600e23e0881102efad0fafa3e03e400114a4a0e0435f06e91a5e1b2e1a1e1b0e9b2efad1a1a2efa434f1b1b0e65e1a15a433f773a3a002b02ee0d9b2e01ffe2e09bdb457f9b23d32d237e09b3aef384f9b9b0e2b009b11012432f6625a110fa049b9b28ef0d3f2431f642ff550623456f220430f64ad62fad331a1e3bcbc3e1a28df1a8e31a1a0042ff0e1a337e1a0e01e03fe2e1a4e03e1a6e3a3e3de01e32e0aeda25ee01e36e000ee7a11ee047fe10ecf15e04a4a11d147fe1e01e15e09e2d1e209ee0dddd5e2de00eee31e21e05e37e08e310040e2b9e05e388fafa003e42e00e93e3d441e36a6a4e91e0441efb5e4b1e07e97e031ebc0e1a31fb2c33e4b8e1ad001a5e30e1a1e3be1a33ea01a1adfb443f31a1a4bce341df0e0443adf435ef1e31cee005ee33e43acf435df1e31eee047fe47fefbfb47fe0aee0d02efb02e6adfbdfb0442f2e01efb3e03ceffbfb35cf2e0442ffb4e043df05efb0e02e6a43cf44fb2c2c00ee0dbdb5afe71fedb0aee0d00ddb2cdd2c02e6ad2c,0xee01e7a9e0a0cee01e24e0476f05ee0a1e001ee0a06ee0d4d429ffae0a004e93b2f4363f1e029ff02e45e07a22404ce0a1e001ee0a05ee0d0e9d9d8e0a292f1e04e93b1f9362f6e0a2e91e02a2a1e9227a8e0a6b2e93e0475f2e04e0a0e2488f0a0a475f0e048bfd2d248bf7a227a0a291a1a20d048bf0ad1e0dd00474f6e07add7a1e0a489f2487f0a0a474f00d0931ad97a227a7a91a90a23e07a221a02e1a7e05e1a0e22eaa1e2dbe2be8a1e91e295529ef4e8a473f99dd9e91a2291a5590e3473f1e91e05e0a02e0a475f3e0475f0e06bfed2d20d6bfe7a227ad442090d06bfe0ad5e07add7a1e0a2e0d0a0a474f0e0dd0e0474f00d0441a7a227a7ad47a09d0e47a4424e00e2ad07a227a440e0a0e2d36e06b294f1e044e0400441a09098e0d0a0a3e06b990e08e9dd6e00e1ad1a1a2e01e1b5e41e1b0e9b2efa44ff0e1b42ef0e1b1efe44226e1a6e15e6a3a3a09a9a07eeace01e5a6e709ee00e2a2e16e7be02e2a7e15a5a440f3e0552e10efa2e143ff77281fafa15a5afaea43ef8b8b221122113ee047fefafa16e0d2e011fafa47fe1e01e15e04a112e01efa1e01e11e045cf01efa2e1bfe05ee10e41efa43df04e4fa1001243cf77285e045cf111efa2e02e17e05e12e01efa1e01e12e00e9b6a0110046df9b1143bf1e04a4a4e055119b9bea9b0edb1dbdbeaea1143afeadb2eea1e9b461f9b3edbbaba9b4eea,0x3f1e7a4002b0f1e41e9be21e5220e7ace23e1b551b221e7a2e1a552aff1e1a2e02e7a00ee0a1e90e7a0e05e97add7a7a4a7fdada7a49cf7a7a386f7a308faffe48af479f04402e7a386f02000b0b22339907a7a1e47a7a41e7ad7a04421e45e97a1e42aef990e00e27e05e40e24eba1e22e3cc2e1a7e01e25eba5e01e25e5db22dbdb5226eba23b4edb22db20a227a7a6e53e25e55e0b7a4550b27a3e21a2adf2e1a442e0b1a000b7e1a27a3e90e27a7a0e0b00d8e0b442acf3e1a220e50552a2a0e53e0aae53e24e0a2365f52abf4552a7f20a5e57a7a0a0a220e52e0a1e24e0a4a6f224a4fd7a20a2d0e421e921e48bfe5e4242e2d000e4226e1a2d0e21a1a2a9f0e1a4401e21a002a7f7e1a0aee05e0a6e000ee2ae08e206ee01e29e0a1e001ee0a06ee01e29e0a5e01e25e0a5e01e2be0ade07e20aee01e22e0a0e22e0ad2e00e27e01e24e0a2e25e01e23e0a1e22e0ad2e1a3e04e0a223e0b7a0b7a0e00e0bd0e0b1e07a7a02ee07e0b7a4d40b0e22e1b220e7abe2be8a1e9221e7a9552a6f5e1a0b7a1eda92a5f2e92e0b9002e0b3e90b7a3e90e0b7a7a0e0b00d7e1a7a7a442a4f1e91e0223e00e2ad5e0220e0a2e27e02364f4d42a0f7e07a7a0e0222e0a1e20e049bf22499fd7a2d220e81e42a3f23e941fe41fe42e2d004344226e1a2d220e8992a2f24e91e29002a0f1e23e90aee05e0a6e000ee23e7a01ee0a06,0x24adf3e93e244007a2e232e1a0b0b1e42b7f223e0221e0a3e01e2be0a3e0221e0a3e01e2be0a07a2e03e7a01ee01e7adb0fef0f2fdb5e07ade01e50e04acf7a7a5e52e7a1eda1e01e7aba550d55d30ef002b6f7a4b8f1e7aba55ba0491f482f05ae01e7a885e57a7a2edad55d05504b7f7a1e0a3e7a0a7a7ada6e0adbdbbabadb1e0a1e7a9e0a7a7e0a9e53e7a0e0a3e2d222e0a0e7a1b1b551bd22d30df552b5f7a4b6f1e7a0a490f481f0a5e57a7a0a0a228e51e0a226e0ad22d4b5f7a0a220a0e01e7a4e07a7a1e07a1e0a7a7a0eda0e07a0e0d48df47ffd4b4f7a047ef7a7add7a4aaf0e7ad7addada7ad30cf2b4f7a7a4b1f7a48ff47df05508dfe0027a4b1f0a220a0a48dfd07a7a0550020b8fe7a7a4b1f7a4a9f7a20a20a7a7adadad047ff07a7a30bf2b3f7ad7a7a48ef47cf28e00e7a3e27a7a2edad22d4abf4e7a1e27a7a4e20e7a1e0a008801e7a0e20a0a48bf6bfe00e200be25e04acf07a7a4e0a2e27e08cfe00b7fe7a4aaf4a9f7a1e05e0ad2d23e005ee31e7a1e00fee33e2a2e5d1e7a4e82eba0eda0e7a2e04553e43b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 := dS 1576 [0x214308680652143086805952143086891d052143086805216ad430868052143e7d0868002e5214308052d81c94308180521c93709021c9437052717c2f3775d05271375ee0521437ebe75d021437037d5271370662f521437e7e052143705212d2f43729e05271370b9d27136f8d05271373fe052143749d05271379ce052143799e0521437052da2f1437052eb2f1437ade0521437852f0521437a9e0521437052ba2f1437b8d1d05214308d1d052d8143084ee05214370a5d52d814308091e521437052ddd1437efe0521437085d52143786e0521437052142f2f371fd0521437d8d05200d1430818e05214370521ec2f4377cd05200d1430805d05271376805214a37c2d052d814308c2d052713731e0521437b802d0521430802d052d81430802d0527137cce052143777e05214370521cd2f437f5e83d52143783d521439f2f706e4c5214374c52143bf2f7bbd4c21436bbd4c02143717d062143700dd62143706242d14370670d143681d06214370d0d62143706210d143730d0621437b3d062143776d062143706214fad370a062143a706216d1360621ead366c062143702dd621437ced06213606213ed366fd061436da621436da06214372b6214362b062143706190d436e0d06214370621bc437f6d062143701dd6214371806213cc71806d9d213718990621371806b62137bb1806213706d9d21437990621437,0xa3d0527131908f4d0571c83705718adc837b80571c837057d81c83705700d1c837b2d0571c837f1d0571c837f4d0527137b2d0527137f1d0527137b86805271308680527d81308680521319768051c836680521c83768052716ad308052713e7d768052713e7d08a7e05271c930846e052713705271c930bd08b805271c93080527d81c9308680521c93717d052713700dd527137052710d1370c9d2713630d0527137b3d05271370b927143705271bc4308b818052737180527d837052713cc799052713706b527137c0e0521437081e521437052d81419718052131970652141975c0521437a3d0521437b8051c843705d81c843768052133a7b8680521430868052d8143081868052137680902143766d6805]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 1112) (nx := stop_x_6) (dH stop_P 1220 2467 [0x4e27e0223e01e21e07e37e01e21e07e33e0b3e07a7a8e04e55e03b5f7a0e4552c2f5e2a220e7a02ee21e1b1e1a2e4221e7a4552c5f5e1a4c6f7a1e97a7a42c4f3e91e7a4002c2f1e43e94c5f7a3e97a7a40e7a4400d1e45e97a7a442c3f1e93e0222e01e2a4e01e5352e25e0236bf4552bdf4d3f424b0f220e81e42c0f23e941fe41fe42e2d004344226e1a24aff220e8442bff24e91e24002bdf1e23e94e0ae81e07e35e83e09e31e7a004e50e0d3bfe3bfe36af557a7a8e01e7ade03e7a06ee01e7a5e3be00eee31e29e0a7e03e6f0e06e33e6f07a227a4e0a0e2d2e3ccccd2e04e9227a1e07e35e0a0aee05e0a6e000ee23e7a01ee0a06ee01e7a9e0a0cee01e20bee0a1e001ee0a06ee0d8842bcfae0a004e988368f1e02bcf02e45e07a22404ce0a1e001ee0a03ee00e2a0e488d9e0a2e04e488367f5e0a3e02a2a1e4227abe0a9e212ee05e207ee07a222e57e32e4227a9e501ee07a7a1e0a3e01e7abe0a5e01e7a5e0a3e07a7a5e0a5e52e20a55e2d55d02e80e024cbf25e01e21e0a0e01e0b493f485f0b0b484f0e04e0b4caf0e2312f2baf0550310f007a0e20a0a493fd00e2d4aef1e2d224c7f24c7f0e205507a00b9fe2e20a0ad0d485f0311f2b9f224adf24c7f2d0e21e07a7a4c4f23e50a555e2d5d0e802ee01e21e0a2e20e07e9d224aef1e24a1f23d0f0e230fff9fe044023d0f1e27a7a007a0e233990e0b,0xea4a0e3ad2e3a8e23eaea3a3a1eea2e30e3a3e30e3a20e3a4a3a3a0e32e3a1e30e23e3a1e11edb112edb6e17e2115e42e1ae1a006e86e132e54e3005e81e0be35e56e1c0c0c2e525501c7b45515a9b4e45a5a2e9b001e5a0040e1c226e1a111e4110e41e16e73e96e50e10e0ae8c0e13e58b8b5e12213e8b3e93e12c9f1a201a1a171a1a55011bc1a0e14402e1ae1a423355040e10eab4a8f0442e16112e1c5eab6e12e54ecb4e504e54e42fe36ef45515ba111e41e10e41e16e73e9fa4d7f0e41a5e91efa00440044dd2e4006e936dffa442c8f1e46e06e132e54e35e83e0be32e52eba0e42fe36cf55e35e55e31441bb8b8b1a5576c6c1126e5001e1ae8c0e11e41e18fe002e50e18fe2e51e3efe1e59e90e50e45a1155d5771a8b8b20a22afe2afe224eba1e255224d6f2afe24eba0e2afe0e51e20e052e215d1d3a773a71e128fe4a7f0e28fe4e7664e731e7423355050e21e8b224a6f28b8b7e3a5501e8b774e8b8e248b8b3a3a5a5aabab4a5f3a4e5a04408b8b2e3a440e8b4eab2e3a2c6f1a201a1a171a1a5500e1224a4f12e3a0556e17e211bc1a0e14402e1ae1a001e84eba1e55e12a2a2e54e35e85e0be35e04e86e50e04e6a447e121e46446a6a1e07e92eba3e53e16a6a6e1655220e50e04e6a3e89e9a250e9a3e81e6a7e00e52e1ade07e26e02e14e0a2e2be04e20e00e22e02e14e0a2e20e02e14e0a2e21e0,0x224aff5512e3a0e9b6e17e22e0c3fe83e00e2ad0e0885e0a4e3fd0a0a7e03d4f3b7f38bf376f44e0f42e4f1221c2fe045a4413501e3c0e84dff3c1e81e6004e6f81e00e23e8d00221e0800e82e3c2e01e7b1ecb0e62e0c7b7b4e01d07b4dcf0e01ecb0e7b0e03e54a1ae00e14e262eba0e27e07e1d114e5f22e3a1e24aef5e105504a5e1000e17e20e1224adf05501e14a118b8b2e11e21e8b1e27e14e0115e07e10e322771e34e6a3e03e2b1e0be36e55e6a0e03b6f7b443e527e56a6a5e04acf004e4f5510552cff07e84a4ad816ee04fed9b440e81e42cef0e42e9b0e0445a40e044344226e1a112e42e11e40e2a2e16e73e95e50e83c62ccf2e84e5d1b1b221e1b1a1a17e51e7bd550e27e1b0c7b1a550e15ad3a1e28fe4abf1e5a314f5a00e5a0e020e5a4dffb0fe005a1d28fe28fe40215a5a3a00550d128fe4aaf1e1055027e70e28fe1e5a117e5a00e139ee5c15ad773a3a004128fe28fed01151e5c04dcf144041a05511d110e18fe0e162158fe4a9f0e58fe4e109e114ee02fe7e01e20eba66eba0e22e06e3a22001e10e04e74e04e3a2e20e04e22e00e11e02e1ae1a0e00e23e04e46e10e31e25e4b00e3a6e06e3a4e02e3a5e00e2a3e3a440e9a2eab2e04e3a8e56e17e32e42216e55e9a7e3554455220edb0e3a220edb0e22edb6e20a2f0a2f3edb1e3a5e0228e0a1e208ee02e3a7e20edb0e3a3edbea3e3a4e,0x8e5d5561e1b552e96fe0e25e1b514f21b551504f96fe3e53c3c66882e1b2d8f503f3c5e51e3cd1b1b221e1b51b13e5d55222e57b7b0e61e7b5e1b551502f7bbe50e63e2553e2113a3a31af551501f0d3f2d1e8b0e24bef221e3a31bf3a4fcf2e3a551b0e3a1131af4a3a3a660e3a3e2d211770e24bdf0e3a0e14fbf1e11b553a3a3e160e14a11d214e22afe2afe224eba1e255224f8f2afe24eba0e2afe0e51e20e052e215d10e21e8b224bcf28b8b7e3a5501e8b774e8bae2720e1224bbf14e3a0551e14e3a1e20e0a14e250ff4dff503f2d6f085a1dda050250ef14e1f73a502f0550115a4e1fdd3a3adddd4b8f4b7fddd8efed46df3fef319f2d5f00c1fe8efe004f6f4f4f0317f84a4a3ad3ad1d1d13a3adddadda4b6fd2e14fe11d46cf13fdf1d0e3ad1318f0e12d4f1ddada14f5f14f3f160e3a6120e114fe14feddada10e4ad3a773a73a712e714fe4b5f73a3a73a6e7666e761e7d1d1c1fe73ad116e53e2b881e52b2b25255050550551e18efedddad01e15d145df3efe3a2b2e10e51e156e165522550e0a10e23e10113fcf8efedad9b0bafe2d3f0201dda10504dcf3efe3a18efe1e7d4b1f1e103e1001e10e00e12e06e17e200e2b7e01e2b1e23e02b2b1e07e53e2652e27b7b3e06afe5514e1f7b5e08e23e7a09ee01e7a6e29b9b224b0f55316f2d1f9b5a9b9b2200e9bdd5a005a6afe9b9b0e05a0e8bd8e20e1,0xc9fed4c2f0e5506f0e9b04a3e52afe2afebaba2e2550e2513f505f2afe5e51e2afed252e215d1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 := dS 1501 [0x2b5214de2f37bcd2b521437092b02143705212c2f4370570dd8143781d052d8143080d0d52d81430809e052143730d052d814308b3d052d8143082fd0524365fe052d8143080362f52d8143089de052d814308dfe052d814308b1da6d051437a6d05190d437e0d05243ab7e0d09021437b8e0d052437e0db1d051437e0d05190d43747e0521bc43080521cc2fbc430809021bc437b1d051bc437051bc90d437c7e052143705214d2f43709f6d021437f6d052143af2f080901dd21437180b9213618e0d052137180521bc378ed18052137180521a5e37b8180521cc718052d81cc7180563e13cc718032e213618032e213cc71845d05213718fcd052137b8189905213081899052d813081820e99052130818052135ed71899052135ed089905213cc7b81806b5213081806b52d8130826e18052137186cd06b51379906b521371805242d13718099d21361881d052137180d0d5213776d18052137180521fad37180b921437180521bc43088ed052143705214a5e37052d814cc745d0521437fcd0521437bb99052137b8990521430899052d81430820e9905214308990521435ed0806b52d8143086cd06b5143776e0521437052146f2f3739d052143cf2f080b927136057190d36e0d052713705271bc37c0e0527137081e527137b8052711970527d811970c5d271360c5d27131975c05271375c0527131908a3d0527137,0xfce05214376fe0521437bb17d052137090242d1437f7e052143705211d2f4370981d02143781d0595214308ace0521437090d0d2143744d05214373bd0510d1437e8d05210d14308d7e0521437052145e4379cd05210d1430811d052143730db0e0514378ce0521437ded05213676d052133a776d09021437052a4e14370528b2f1437090214fad370a0570d14370a30d05214308090216d136096c0214376c05f5d1437bfd6c0214376c0592f214370902dd21437b86c052437090213ed3609da21436daccd521437a6eda521437da52146e2f374deda52143709da021437092b214365de2b521437d6e2b521437]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 1112) (nx := stop_x_6) (dH stop_P 1307 1835 [0xe5a11221e10e21e124cbfd5e100e1004e10bbfe562ddfd201155a27b005505631ef550e5a555a5a0e83c9f55003e50e0a50e27e5a24c9f1baba5a1e11e2112e25e124c7f5a0e1226e12e29e53e03e1004a3e10dee05e0a6e0be243fe4c6f55110efa5e70a0a228e11bfe4c5f0efa2e1d111efa1e1bfe553e103e1529f1e14e04e8d7e70e04e15e01e84e08e14e0c3fe82e0a3e03d2f88370f4e06e0b528f4481221c2fe0e14424e0113e07e10e322771e34e6a0e08e1be34e1006e55e13e436ff1e10e4005e10e09e1a112e42e1440e22e16e73e924c4f1100e10e21e1223e3ad1e10114e6ffafe0021d2040115a5a0c0c7b7b55010012d7724122d0115420055053113e4226e11e23e12e26e06e17e35e85e0be322e0114e0521f0e0c3fe9e0a516f0a0a09ee0d510f4effd5e0a01ee0d4e205ee02e3a0e02e3a2e01e1be56e3a00ee05d5510c2fe2e9a5be01e10e02e14e07e1677220e70e04e6a00e2b7e00e2b772263e02b2b1e01e500880eba551e02dbf50ff3c3c1e50e00e5d01e502e53e07b00e7b0eba551e0550ef7b6e07a6e03e7a09ee01e7a5e0a57e00e7a881e57a7a1e6a1e7a51cf5551af0550cf7a4e4f0e9b97fe4c1f5531cf2daf9b507f9b9b5500e9b4edf4ecfd0e0d6afe9b9b0e0466f0e8bd0e2d61e97fe5597fed4c3f0e5508f19b9bd04a0ba51e1c9fe4c0f155112e3a010e4a2e16e3a0ec9fe0e1,0x443e13e838ff110e09e1a3e85e15e891107e1440e13e40e13c7f116e8bd6e1a002e488375f1e02e1f06e4da224045e3bce91e003ee3b2e00e2a0e488531f5e3b04ee011440e13e40e15e8bd45e944111e83e10882a2a1e85e70a0a990e10e45e12e3a2e96e1441e7d4cff3e10010e2a0e15e70a0a990e14e02a2a1e488374f1e03e42a2a1e422da5e3b12ee00e363fe63fe2e52e3bfe7b45515e50e7b1e1b1efe31e0c4e30c7b355143a3a4455041a005507b555e011ce04e32e14255005533543a3a1e455008ee33e488372f1e309ee073a55055041a0015a5a55425500553357255400554e03b8f62febe074400ee53a3a7e34e02e3a15ee0da222e57e3de0ce51e5a2e57e3ce56e3a7e04414420e4000e422dade5be02e45a5a62fe01ee0ae5223a9e57e3ae06e17e3003e2b5e0be31e0dada1e0a1e01eda5e3bbe06a2e0113e01eda1e03e4dada1e0a19ee05e0a6e0c3fe6e0a530f852cf82e00e13e025fe7e50e06e1be59e00e15520c2fe0e01e5a2e103e852af112e0677220e70e00e25e15e01e84e00aee105e5111e89e57e10e50e15e55e20a12552e13e82e10dee05e0a6e0be25e52e20a13e22e13e82e11bfe4cef550e10efa52bf11000e11efa1e1bfe1e152df4e100e143fe4cdf1550e1010e27e70e43fe8e12def03c14e6fd20501127231ffbcfe00551120e1d77251218e53b3b5255050550550e12e85582d,0x4e00e13e01e13e7ce05a5a2e00e2a3e5a4435a5a220e5a04ee08e13e0dada8e06e542feda0e4552e9f7e03e5112e50e100114a4a6e533220e12e408e121e43443e93e143feda44dada42ebf04e43fe4002e9f1e49e906a6a0115e41e12e76e91bfeda3e40e1bfe0eda440053bf5e4dada442eaf9e94452bf111e3ad4d5f1e1001443e101e133a3a223a3a0e310e23e11e5224e51e2662e52e237af455751e2bb6afe41a557b0e6cba28e5006e15e14fe0e11e41e18fe008e57e9555a773a550507b44ba202445a5a4edf5a4ecf6c4d4f1e5a005a5a0e16c6c2e5a41e5a0e35a0e23e5a24ebf1e421e45a5e45a5a221e5a6646e244115e41e12e76e911ee01e2be05e2d44810e07e47e01e82e06e81e07e30052af14e01e13e74e04e13e00e2a6e133a3a20e3a4e04e15e83e05e31eda5e05e51e1334a110e28e8c2e14d3f50e359b5a5a445a5a06ee03eda5e01eda0aee35e0401f0e04e3401f0da22da4e3b0e2537fce3dd00535f0e1d4d2f34e733267f31553e14e6536f310e21e12e02e14e33e15e0ad773e38e6a2e16e4b3e14e3b22773e3002e422da5e3b1e008ee3d08e6a1e001ee3b5e01eda5e3b08ee001ee3b5e0534f8842e1f6e3b04ee0441e7d4d0f044115e70a0a998e1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ stop_d_7_6) ++ (stop_d_7_7 ++ (stop_d_7_8 ++ stop_d_7_9))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))) (LevelN_append (LevelN_append stop_l_7_5 stop_l_7_6) (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 stop_l_7_9))))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 1485 = stop_d_7.length := by decide +kernel
def stop_d_8_0 := dS 1678 [0x521db43080521db433a0833d05214370521b4d43728d0521360521a4d3688d0514360621db437f80521db43080521db439808690521db4308e80521db43080521db449308880521db430892d0805214308bb0805214308080521433a0808052113d4308b808052437b808052143080805243ab708052d81430818080521371808052143080805271370805271430863d080521430808052143e4d083c080521430808052144a3080806214377808521437780805214308f808052143080805214398080889521437088905214308690805214308e8080521430808052144930808880521430808052db43728052146280521437280805214728080521430882d052143782d080521430805214386052143387080521438708052143380829d052143729d08052143081a08052143089c080521430808052148c308d908052143085808052437580805214308e90805143740d080521430805a814360805a8143708052a814308290214362908021437b8f905214308f9052d814308f90527137f90621437f97805214308f8f905214308f90521439808f98905214308f95805214308f90805214308052c3e1437052143f7d7052e5d1437b80524b143080524bd8143080524b71371bd052143705214e143705241d14370624b1437780524b14308f80524b143080524b1439808890524b14308580524b14308080524b14308,0x30e052143705214323d739052143792d5805214308bb5805214308580521433a0858052113d4308b8580521430858052d81430818580521371858052143085805271375805271430863d580521430858052143e4d083c580521430858052144a3085806214375878521437587805214308f858052143085805214398085889521437588905214308586905214308e85805214308580521449308588805214308079d52143758079d5214308eb0521437eb5805214308052143a1d758052143a1d0824d052143724d580521430858012d52143086ed5805214308580521436d308fbd580521430859e5805214308580525a2f14308bbca05214308ca0521433a08b8ca052437ca0621437f8ca05214308ca0521439808ca6905214308e8ca05214308ca0521449308ca8805214308ca58052437052194d437052143b5e7052184d360521a7d36bb]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1485) (nx := stop_x_7) (dH stop_P 228 7361 [0x77d55e10e622770e8a70e21e7070fbf2e3a0f9f77662e7000fe00fe0ce6ce06e2be08e26e06e20cee0d1e01e23e0602a1e307ee262e2ad2a9a2e2a1e2d0eee28a2a2e22e2a5e24e32e06fe2e2ad31e2955d9e27e6052a52a50514ee2d03ee21e42e11e6d6e67e23e55e82e60f3f5e54e96e42e80e50992992992a990e622558a8a99224e96e52234e5cb57b1e60e3d552551e34e621e5be3550e3553e6d553a2e20f5f0e2025e60f2f61e2d0e24a22ae68e20f1f06ee299fe551e72e3a661e20e62e25e2a1e2d22ae4c1e22e2ace2cafe1e2a1e5a2e7220e4cde2d0e2a60e2a4c4c6e28a8a2a4e21e33e4cae06e25e025ee365fe02e5a3e02a068e31e26d6e6d266052a72a5079e203ee69e2cbfe06ee20edf552e5a71feae60e21e66e21e51e2d0e22a0e208e21e0ad228e8a5e206ee8a2e41e290a0a48fe331e25e8a77fad0d990e33efa00d0e30efa9e9fafa964fe5e4d3a30e233dd30e633661e3221e3633226eca775e87e54e98e42e82e70e30e4c22778a8a99222e93e85e50e34e06fe0e92a0e9d3e81e5291e06fe5e521e98a6e9ae4770e31e5a2e732e7ae90e74e41e3a2e74c0e920e3664e9662e97972e6d6992e76e92e761e7664e93a220e3ace6226eca00ff663a3a3cfe3a1e5a2e73a2e703ffd00fe3a3a03a6d3cfe3cfe1e61e3cfe0e60a0ad33cfe3cfed00ff2e3a0e73e6223cfe3cfe0e8a3cfe0e21e3cfe,0xf0a70e21e7d077dd3e10f9f770afe77d070e00fe74e0a1e26d6d1e2d00ee2dae2dddd1e276fe660afe7e25a15a11ddd6d6d11d3a3a73a1e5a2e71e0afedae0afedd7dd2e1d9fe70e6d660e7d73e0afeddddd7ddddd7d12721d7dd71e6110f0afe10ef6e0afe0e6d663a3a73a1e5a2e73a63a1e5a4e70afed73a3a773a3a6d779e61e70e60a0add77d52e3a0e73e62770e610ff0a70e21e70dd3e0dd0dd8e8a33dd0dddd5bfe0000fe1e8ad04ee8a015a00d0d0e0d11d3a3a73a1e5a2e7007d02e174fe70e0d0a0a0e70a0ad0d0d7dddd00d1d7d1d7dd78a8ad7d7ddd72e0ad0e0d015a5a6e0a1e00fe001e00fe3e52e84e46e82e50e499333e81e52551e68a8a50e23e42552a5505528e522361e353e627e3550e33e57bcbcb2e50e3255d5521e53e31e6d551220e6227e65e2108fae2107f556e1666e200e20fdf0e25e64a0e2d9e22e0a1e21e51e2d28a8a8e21e8a22ce8a2e41e24559dfe8a8a223e8a330e22a8e25afe20e0a2e29e8a77fad31efa4e4fafa49cfe3e4d132efadd30e633633223e33e42efa4006e1a06fe44772e88e40fff550e2a7e10e49900e46e10e4c22770e8a70e273e36e4c3e85e51e06fe23e40e521eca8acaca8e4336e81e56e1a0e71e3a3e32e12e46e1633223e3772e39afe32e14e76e32a2a4c4c770e366990e11e4776eca1e44e1277662eca3e45e13e1a4e0a41e63a1e1044fdd5e70e0ad3,0xe5fe7141f133fdbfe79a9ad1fe6b11af6e6b0e9a0e5a15a15a15a1149fe453fe646d7d4dd47ddd3a63a63a73a72e6bdd3e6bdd6b1e027fe6d6d0d7dd0740049a9a2e0d0d2a2a7adfe07abfe8818ef4480fe47ffe5140f513ef411bf0d0fe1e6b02ee010ee36e15e39c0e04a0e023e062e322e38a2e022e0d6e04e73e0d04e130e713df0e70e04e6a9c02e1d0060e7d0e7d0000fe00fe0e0d772a77d0e190fedd3e10e3a90fe90fedd11dd1186fe0e14a1e1168f0e3adafe0e3a9efe90fe10eda2e5a15a4e12e5a00fe00fe2e120e15ad2e757fedd6e757fe7dd77d877d1122e11c77220e7cffe0b70e21e7d077dd1e1d7760e7d0e7d070e00fe77d774a77015a0e1d3e12e3a5ffed1e5ffed7e10e3a5ffe1dd11d8114a0e1211effe1e11c3a3a220e3a116f0b10e22e15ad2e74bfedd6e74bfe4bfedd77dd774a0e1d1e17efe0e713bf0e7cefe4bfe70eda1e7d077dd1e1d7760e7d0e7d070e00fe77d772775a4410e42e5a1e23fed6e23fed0e4d2e160e7663e23fedd7d42e1a5fe77d9fe7774fe2e23fe6677d4d440e16eca5e644d6d0e1d12e623fed966ca003e61e0ad077d43e11e676fe0e75bfe070e05fe72e0d701e12e700fe00fe1e05a15a11d7e61e26fed6e26fedd7dd2e1a5fe3e63e26fed3ddd7dddd37d11c71c1d76d68a8a66fe3e26fe3b0a0a0aee60afe0afe66d0e6046fdd2e71e0add77d55e10e620e7111,0x5fe92e0dd0ddd3deaea0039e9cddddecfe009c3ccfe70fe31e9cdd0dd0d00fffe02e31e9cd0d0209f0e0d0d5e0d8e0de35e9cd00ee0d0d0e0dddd1e08e34a4a1e0221e0d3e09e35e9c8a0e060e02a1e0d11d1e3a2e78e9c2e5a85fe70e0d06cfe0e76cfe6cfe3e9c1acf11a5f7197f1191f7ecfe85fe7e8fe316ff77cfe7146f135fdcfe76cfe6cfe11ff011ef4e9c2e0d10d5a0d00b2fe0073a3a01e9cd07001f9f006b6baefe5dfe015a00d00d3e073a02e9cd2e07d0e084fe0e06cfe6cfe00f9fe07aefe05dfe0e0f4fe1a4f196f190f084fe3316ef161fa0fed7fe9ffe30e06e6ad100d5a00d00660e063a3a62e9c73fe0060e027fe0e06b6b00e2a3e0d11d14e82e72e2aae21fe2e2a1e16e71e96b0e2a4a0e2a20e2ad2a2a661e2a221e2a8a8a2a4e21fe2e040e721fed04e700d072a2a5e116df0e7142f0e7d2fe0721fe21fe91e76b6b2e1d7760e7d0e7d070e6b74e0d2a2ad9a2a2ad9add9addd2a2a9ad9ad2e9a1e6bdae6bf7fef6fe2a2addddddebfe9a9a6b9a9bfe98fe9a1e6b0e2a22e2a4a2ad2e2ad002e2ad59a2e2ad00d88dd22e2a9a9ad2e2a9a1e82e9a5e6b8a2a7e6bd2aae6b0e02e2a62a64d0d3e2ad4488d4006b1e41e95a15a11dd88fe7d7d11d3a3a73a1e5a2e71e6bdae6bb0fe1baf7affed2e1edfe70e9ad9a9a0e79a9a3e6b9caefe9c5dfe1aaf1f3fe7195f118ff7ebfeedfe781fe9aa6fe7,0x78fed8feea001ee6a61e066ae0d1e0d4e071e0231f22cf229f225f5cfe040e0ea9cfe64feea5e0f6fe01baf09bfafa9b4433173ffae1fefaddfe30e06e6ad100d5a00b1fe00660e06600d3a3e027fe0dd040e7059fd06e70020af070e2a5e14c0e7e0fe0e712cf070e0cfe1e727fe2e11f0f77660e760e7d0e7d070e6b77e06772a770e5a15a1149fe453fe64669fe74d47dd3a63a62e27fedd27fe27fed1e070740049a9a2e0209f01f9f0e2aaffe02b882b4406fe06feeafe5a3fe577fe3d6fe0d3fe1e27fe05ee02e5a14ee06de01b8f02e1054fe0e9fe77a2fe7706e6a606ae02e154fe6e72e02e187fe00663e71e0772e01d1f05e130e7dffe0e70e07e6a2a776770e040e1057fdd5e10e3a057f1219f208f111e0f40e120e14a1e119fe3a3a220e3ad5feca10e22e5a15a4e160e3ad1e5a6b6b0e1d0e15ad2e7056fdd116e7056f7218f207f771dff8774a11222e11c77220e7129f0b70e21e707d0e1aafe77663e70a0a6b6b0e74a77277677277015a0e143e12e3a91fed1e91fed7e10e3a91fe1217f206f111def411d0e120e14a1e11c3a3a220e3a75feca10e22e15ad2e76dfedd1e14e76dfe6dfe07d0e1189f77664e70e6dfe0e7216f205f771ddf1d0f774a11222e12bfe77220e7127f6dfe70e21e76772772774a7704400d07ee61e35fed9e35fe1e42e1623fe6eca201f071c8f42e1d6d1e6a1fe66120f0e3,0x660e01d06271fbe6d661e1cfe255f9e1cfe0e07236f0082fe2e611d7d113e63e1cfe21df0202f0fcfe71e8f1d7f1cbf1c1f00682fe64a127d14a73e67bfe214ef0e612ef0122f4e1cfe3e01d0d66d0e1001d2e17e6d0e3a1cfe254f106a1106b007e1a9fe11d0e11e0a21cf0111e7f1d6f114a112112114a1e14a112112114a110e6220e3a12df010e21e12e02e3a2e03a3a1e61e3a3e0f8fe03e3a440e6220e3a0e05e6a2e3ad003e62e0d0e3ad0e3ad71e0d3a1e0661e3a1e64661e3a2e62e6efed3a6efe6efe253f00d1e3ad3a3a03a3a660e3a0e60033a3a23a3a23a3a33a3a333a0e2a3e3a440e6223a3a0e33a0e21e3ad662e3a05df252f244f4e11e0a21bf3111e5f50e120e14a1e10e6223a3a0e8a10e22e5a15a4e10e5a6b6b0d0e1d0e11c112111c112110d3a066d3e6d3a663a3a1e5a2e605cf251f6b3a3a03a6243f3ad1e3ad2e3a660e3a0e60a0a21af33a3a1e4f53a3ad3a3a23a3a23a3ad0e3a20e3a4a3a3a1a1a0e6223a3a0e8a3a0e21e3a0dd00d0d0e0dd0dd00ad0d0ad2e0a0e6bd0d0d00d2e0a0e023bf233f00232f22df22af226f68fe67fe0e0222f0e0a9dfe48fe1e0add0020bf0fefe02afafe1d4f2a1bef1bdf007a1aef21a7f2199f7a193f05fe68fe67fe8a8a175f0a27dfe158f279fe137f0a0a8a8a73fe0dddddd0aee0deadea09ee0f7fe0b0fe001adf1a6ff0fe192f05cfe0174feae6fe,0xd0e1d114a11d114a1e11e5a0115a5ad445a273f1e5a2e6ffed5a6ffe6ffe25afd1e5ad5a5a01e5a000e5a00d5a5a25a5a25a5ad5a5a20df05a0e2a0e5a20e5a4a5a5a441c5a5a220e5a131f05a0e21e5a0e05a5a113e0d006001e3a5e05e10e3a3e01dbf03e10e0d11d1101e133a3a220e3a0e04e6a04401e4265f6261f61e1dfe4afe5e1dfe000e404422ef4227f60e4661e1dfe0e01fcf0489fe4001aff1a8f19af194f176f6e7fe7afe138f6d4fe2e1dfe2e600402e4d0e1dfe1e049fe4d0440049fe4b3feb1fe0040e61e027ffb5fe66279f272f2e65e044e62e00e2af5fe03c883c441e6a4fe6152f60e07e6a5a5a1001e6d006b6b3e053fe0e010e02a53fe1e021fe21fe061dfe4e6044002ee62e2cfe5efe6e2cfed6d3e60241f44238f402e13e63e2cfe6d6fffe0b2fe0188fe402e10e6defe66124f0e2cfe97e00e15a5a01dfe001e6d066e0a7fe1e055fe01d0d0663e01d9f01c3f07bcbcb7b6a7fe0e02a2a11daf069fe0e01e6e2fe6150f60e04e6a6d9e61e2dfe257f5e0a0e01237f0083fe9e63e2dfe8afe0203f0fdfe11eaf1d8f1ccf1c2f00683fe4e62214ff0e6130f0123f4e2dfe3e05a106271f2e61e2dfed11d114a121d121015a0d1e6271f12e62dfe256f15a5a006e11e0ab4fe0111e9f8114a112112114a1e10e6220e5a12ff010e22e15a100e61e5a0a0a6b6b0f1fe0e1d0e14a112114a112116d,0x1e4a4e60a0a6a6a01e26e600ee2d9e200dd01e21e65e2004e420e14a3e121e41efe443e04e1440e1d113e04a11d112e060e4d0e40e06a6a4e9111e18fe2e03e18fed3e42e18fe4a4aae521e41c446a6a1e0de90e041e007ee6d04ee00e2a0e48829ef1e6223f2e65e02a2a000e2ade68a2e023e02a2a000e2a4e04a0e020e017ee6d0eee02a9f0e42a2f429df002a08bfe6e05e31e69e2b8fe5e2002aff2a8f01e69e2600ee21e4a05ee6d0e0b7fe00e4a5e0a002aef2a7f01e4a4e60a0a6a6a01e26e62e22b0f1e23e02adf2a5f01e21e607ee2be0d21e0d7a06ee0ad4e0a8a0a0a0aee03e42a1f429cf005fe3e0222f6e0a2e0d0e1d3e1d1e74c774e05e1442e1d3e160e7d0e70e04e6a1118fe4410e02a2a1e0d0e42a0e0d0e0d800d2b3e0d9e5d1e406fe446a6a1e0de90e03e420e14a3e121e419fe443e96e11e40e12116112114a11d11660e160e4d6eca44188d120e14a4a4e721e71c77067fd2110b7e10440e1d6e70a0a990e10e40e11e46112112114a0e120e14a1161e1d3e11e421e41c447e99e1441d1d120e14a4a4e721e72bfe77c5fed1ec5fe7e10440e1d6e70a0a990e1016e05a5a000e5a3e01dcf03e5a05a35a5a220e5a0e05e6a0e5ad000e62e5a1e02e5ad11e0d5a2e00e140e1065f25bf03e10e3a0020ef010e2a0e120e14a1e11efe3a3a220e3a132f010e21e15a4e160e3ad0e3ad010e6b11d0e1,0xe7220b1e10e41e12e43e94a0e1d0e11e47e90e1d1160e4d4ecad112116640e62e94e7664e97220e3a0e6229e9147171fe63eca4e0a661e44e10e40e11e43eca2e16e63eca1e43e11e627765eca005e51e13e04a110e24e51e011004e160e3ad0e3a0e00e6a3e10e04a11d110e0111e5a009e56a6a5e03e5a00e5ad5a1e0225e04a5a5a0e24e51e00e5a1e05e6ae03e42d1f42cdf1e607ee01dfe03ee02c9fae001ee0a08ee02d3f2d0f2cef2ccf02caf6e0a9e02bff7a1e02bcf206ee0a00fe6e04e12c6f002a2a0e02bef0e12bbf14e71e011002e1d112e060e7d0e70e07e6a2a1144fe110e00e5a55112c9f44e06e9a6a6a7e0550e040023df0e52a0e00e9a2bdf2b002baf84e52e027fe040e106dfd2e11e5a554e160e3ad1e5a6a6a0e12c5f4414a11221e11e3acaca220e1228f0e15ad2e706cfd5e12c4f8814a110e24e70b0b220e10550e1d11663e70a0a6a6a0e16112114a112110550e143e12e3a06bfd15a5a8e12c3f44122ff114a11221e11e3acaca221e15ad2e7c6fed5e10550e1d11664e70ec6fe0e12c2f12c1f14a110e25e7c6fe220e14a1121121161104405e6069f0e0d995a5a1e0a1e46e3a2e9d4d440e16eca04ee623fe66221fd664e04a0e0203ee005ee6213ee3d1e0dddd0044fe02a6e05e31e01e2a4e017ee624e08a05ee01e2a000e2a0e04488d5e61e01e4abe61e4a3e6d0e0d00e4a5e0a00dd,0x1e1054fe2e72e0d7e05e154fe3e72e01e16e77e91e12e74e92acf1e10e43e12e42e90e12dbf11660e160e4d49e94a11221e18eca0110ebb2114a11441e7072fdd116e7072f11882eef2ebb4a4a5e7220b11044115e70a0a990e129bf110e40e161e12e1f1e11e44e95e12e43e96113ebb4a114a11221e18eca441e74dfedd1e14e74dfe4dfe044116e70e4dfe1e12fcf12edf120e14a4a4e71e4dfe112a0f11de010ee34a0e025e005ee3d06e17e32a067e01e15e74e06e70e01e10e02f9f440e02e12e72e92a1e11e2a9a0e2a0e0d88dd4e82e9a2e2a99881e02eca2e2a4488d42c9f0049fe53fe5eca0e2a4a0e2a20e2a1daf2a2a60e2a20e2a8a8a1e2a222a2a2e011dd440e04ecad442a0e42e4f88449fe53fe8eca0e1bbbb1dd2e4d9905fe05fe994e00e2a22e2a4a1e2a002e2afbfe2e2ad00d11d122a22e2a62a65e82e722a22e2a8a2a03e2a998802e6a55062a60e2a3e0d2e2a3e12c8f00a8fe2e71e9449e1d1e767705fe1e9d1e960e11e0d06e73e02a442ecf02e1a8fe2e74e9de00cee33e4d4d1e08e34a4a1e0221e0b3fe0e062e32ae38bfe8e02e43e0d442e3f42ddf401e46e9d100dbb00d0060e4d4ecad442a1e41e74cfed044116e71e4cfed6e74cfe3e1d1d2e2f0e14a4a4e71e4cfe23e10e41e12e43e9d1121e11e48e911d16ecad114a1104401e49e792fed1e92fedae792fe1188d4a0e1211bbfe15,0x4a113ebb4a1e10e60a0a221e04401e10e60a0a990d0e12e0f0e14a11ebb4a11ebb2e01d06bdfe9e6d661e24fe313f9e24fe0e018cfe002e682fe11d1d113e61e24fe1e02fef2faf2f3f100682fe64a121d14a15e63e24fe3e01d00d0e100442e15e6d16624fe312f106a1109007e1d112d9f0e1660e02fdf104a112112114a1e14a110ebb2114a110e60a0a222e02e41a4e00e461e43e03a223a3a44244662e1a3e4bbbb1e04e1ad0e4d0e4d41e0d11e066bb4413e60e02e605fe1e9d3e9d1e4d440e02e461e1a34424424433e43a220e3a0e6226e1a0e61ebc1a1a1e13e1a115534a11221e18e1a0443e14e1ad0e1d0e11c112111c1121104405e61a60e11e6bcbc5e1a307fd1e1ad1e1a62e1a61e1a3553d1a1a3ebbd1a1a4a4a71ebb0e3a0e6226e1a0443e0dd0dd1e41a41a2e0a05fe05fe99095e0a000e4044304f4302f02caf0e068fe67fe0a0e40e0a0e91e02a42a4007a2e6f2422dff7a400fe68fe67fe0a0a24241e0ad4d908ee01a41a416ee06601ee02eff002e5f42def405cfe01e45e06063e01e4000e4303f4301f0e05cfe02e43e0d100dbb002e9f00660e060e4d5eca2e02f2f0e49bfafa402e46e02a446440e0110e46e73e91e12e75e96e160e7d0e7d9905fe05fe994e011bb441640442f8f42f7f11dd1e405fe1e9d1e903e404eca6442a443e0300f442a2a0e42b88427fe8eca01ee017d112ee0600ee,0xe4a00ee00eee3d1e01e4a1e05e37e4a6e002ee320e02a0e000ee4a02e2ad2ad0e2a0e5d1e4a22e2a65e82eba22a22e2a8a2a04e2a2eda55d455402e2a22e2ad41e4a455224f1e41e90e4ad4a4ad1d1dd4a4abffe3e4aec7ec70e4ad4a2e7ddaddadd2eda11d7ecda7d1d10e4ad0e12cbf11189f2e7ddada1012ad2a10d4a4a66bffe6e4a61272167011eda0d216101bbbb018e05a076f076f3e01ebb0e5a2234e0bbbb2e061a1a2e01440d41e0d12e02e10e41e12e43e94a11221e11e45e90e1d11660e160e4d0e4d9905fe05fe0e9d0e1d0e1d112a11d112a1e1000e41144dbb326f1e405fe1e9d1e9d1e4d3e402e400d443ebbd3e44a4a42ebb5a1e44e90e0bbbb7e161a5e06e1075f13e01e10e0d11d1102e122300ee02e42e02a2a0e43c8841dfe1dfe2e46e0bbbb102e4d0005fe05fe1e00e400e40e02a11e02a441e0331f32df0e00e1bbbb0e01e6d069e0a7fe0d012e7f040663e02f5f0107bcbcb7b0a7fe0e02a2a4fbfe010e01e63e01e6d6e61e36fe6afe5e0a0e018dfe002e683fe4e61e36fe1e02fff2fbf2f4f100683fe6e63e36fe3e0bb106bdfe2e61e36fed11d114a1bbbbd1bbbb01bb11d0e6bdfe12e636fe314f1bbbb006e1660e0880]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 1658 [0x3980896d0521439808180521398718052143980805214d7d39808052713987052714398085fd052143980863d05214398083c0521439808052144a3980850d0521439808052152d4398080792143607921439870621439877852143987780521439808f805214987bb8905214308890521433a081889052137188905214308890527137890527143083c890521430889052144a30850d89052143088906214378952143987890521498789052143980878890521476de89052143088905214ce2f3080cd0521437f889521437f889052143080a6905214308b8690521430869052143ab0869052d8143081869052137690621437697805214308f86905214308690521439808698905214308071e52143705214356d78b0521437058a1436bbe8052137e80a05214308b8e805214308e8052143ab08e8052d814308e80527137e80621437e87805214308f8e805214308e80521439808e88905214308e8690521370521485e37052143d4d7052fa143708d05214370521495e370a0521449308b8052144930805214493ab08052d814493080520b1437052714937062144937780521449308f8052144930805214493980889052144930888052133a70a8805214308b8880521430888052143ab0888052d81430818880521378805214a37880621437788805214308f888052143088805214398088889052143088805214937,0x78052144a30850d78052143087806214375b052136785b052137785b0521430805217c367805217c3778052147c308480524364805214377848052437052ba43678052ba43778c0d05143705ec14367805ec1437f892d05214308f8052113d4308f80a05214308f8052d814308f896d05214308f818052137f81805214308f805214d7d308f80527137f8052714308f863d05214308f83c05214308f8052144a308f850d05214308f8052152d4308f80621437f878521437f878052147f87805214308f80521bad4308f80521465e3080520c1437f80520c14308f805215ad4308f805d3d1437052a1436f8052a1437f80522a1430807b21436f807b2143753d05214398080521cad43980892d0521439808052113d4398088bd05214398080525a14370525a14398080a052149870a05214398080521498ab7052d814]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1485) (nx := stop_x_7) (dH stop_P 862 6636 [0xfe1e72e61fed161fe61fe387fd1e1d7e1d110110114a110010e2a0e15e733990e17bd1c0fed1392f7b110e7b0e2d3c3cd7b38df22bfed72d2707ef386f207fe207fe0e7b363f2edf1d102a2a0e7b354f353f7b0e07b7b001e7bd51e7b655336a6a0cbcb1d1d9e2385f6e237df136df2e15e200e4a35af0e4abffe0e4a00e4a05ee2d224ace2d224a0e2d1e27d7d1e2d221e2bfe221e2bfe5e2384fbe21a1a71a7d1e22e7220e2bfe2e21e4a24a4a352f2e4a23e4a5e20e7ad7a7adddd7ad1e7a238fe238fe0e7ad0e238fe238fe0e20e7ad7a7ad07fed07fe38fe2207fe37cf371f36af366f2e7a361f2302f2ccf29cf226f38fe2238fe07fedd07fe00e7a2a3e7a34ff0e7a00e7a37a0e20e7a00e7ad0e7a0e24411d9b1a1a41fed370f1369f19b9b360ffa4301f225ffafa0440e9b34cf009b41a1a41e41fefafa110e9b0e2d1ddd1d1d2edf2bfe2bfed0e2d71e41fe2b369fd9bd441e760fedd4e160fe60fe35df010e2a0e16e70e60fe0e12b14a11224e12bfe77220e7d60fe10e21e10112112114a1e11e2b242b2b4412fcf1d11d2b27271a1a2e4efedd4efe4efed369f9bd1365f10e2b44efe4efedd2b0440e2b34bf002b4553399088441e7078fd11d0e135ff12e79b14a110e27e7078f220e10011358f40e15e733990e10114a112110112d0e21144d1e2d02ee2dae2d0e4d14a4a2e17e21e4ad24a4a34af2e4a8e2,0x112110114a11220e10e422caca222e14e8144040443c5f43c4f83bdf1e45e90e82e40442440442a3e8cb2e4d99224e944211011011d3e421e14a3e10e4101e13c3f1e121e41c3e421e9d5e9d1e1d9e102a2a0cbcb14410cbcb3c2fcb3bcf11d153ecb0101ecb442e0c1cd0e0c24082f3b9f6acbcb02ca2ca7b7b0ecb363f41410e211ddd1d4e2274f20d2a12ad014e266274f03ee26d9e23b8f04ee23b4f13abf11e2362f22e1f1129ff114a1014a1617e2d0e2011d1d02e2274f21e4a24a03ee24a4a5e23b7f04ee23b3f13aaf14a4a3e1d1e4a7e22a0e205e2d44d02e2d2e2d07ee2d2e202e29ca91eca2e47a7a3e2361f242cef422af5eca0d0e4000efa11044dfad1e4be9360ffa44229f114a443efa0e9b4a4a42efadd44d1441c44226eca0e45e12e3a4e95e10e4d7e11c44220e4d99222e9110440e2b2444a0e42a0e4d4421e84a1e8144d11044d8d5e421e9dde90e81e45e12e3abe935ff1e144d6e12e3a3e94a4a2e2d23a5f4439bf07ee238af6e2d0e24e45a45a6e24a4a02e4a357f2e4a8e21d3a3f4e7081f389f3e1001135bf2a1e1356f11003e7336a6a0e17b14a110e25e707fe222e14a11011d1101144d11c0fe393f3c3c38ef4ffe388f0e3c42cdf227f0440e3c355f003c65561e4ffe880e12241e3c7bc0fe7227d07fed1e4ffe07fe12fcfd10e3c2a3c403c00e3c13c21e14a11441e139af0e121e72b,0xe1dcb1881cb3fcf114a4ad2ecb880e0c1cd2e0c087f3f7f20b20bcb3e0fcbcb2eef1d102a2a0ecb3d5f00cb001ecbd54e0c336a6a07b7b1d1d0e4ad4a4a8e20e4a7e23f6fae23eff13e3f2e10e4ad115e200e23d9f0e2befe0e200e24a01ee20e4a2d1e2d88d1e2d01ee2d2e2d0bd2e0b3eef883e1f23dff2e2304f2d0f2a1f22df0e20b0bdd0b00e22a3e23d2f0e208e200e2d0e20e7a4411fad1a1a086fd8181fa4fafa303f22cf114a4ad2efaddd1d1d2eef1c1cd1efa0b0b220b880440efa3d1f001efa339909b9b368fdfa44112e84e13dcf882a2a1e85e73399110e84a11224e11c77220e7d0b10e21e12114a114a112110e5a4a8822e8188d188d3e828288d80b0e8fa0e818488373f5e83d0f001e8339902b2b441e7085fd1884e1fa14a110e26e70b0b220e100113d8f40e15e733990e10112114a1120e144d9e2d5e21e42e15e20e4ad44d3e4a02ee23cffae20e4a35ef4a223e00e22e02e206ee01eee3d3e04a02a0e01e21e008ee202e2ad2ad2e2a1e2d0cee28a2a03e2aae202e2a4a2e2ad41e245522bf6e2d0e211d1d4e2befe2012ad2a10d4e266befe0dee2d04ee2d1d1d0e20e12cff11aafe1614a1014a16e26e2a1e23befae22e2aae23b5f2e2a1e2364f2e102ee2d0e2a00e2a662a6e28a8a2a6e200e2a4a0e2abe204ee020ee33adf1e02a04a006e15e202a2a0e147e1651084f3baf106a6e1cb1d11,0xe24240e21e7a9ca91eca2e423dff2e7a42d3f4232f5eca00e7a2a3e7a41af0e7a00e7a8a8a1e7a410f21e7a00e7ad0e7a0e211d9b3e4fa1e4231f1e40e9b0e244dd44d14419fe44226eca00e4421f41e9b417f00430e440ff4eca1efa1e9b241e9b110e41e15e94e14c0e440ef46e96e119fe44220e4d99222e93a8f1e1242e2b1144d11d2b1e421e9d7e982e9241e2b2a2a1e2b425f440e2a1e2b416f00406fe0e440df6eca112e44e10e45e12e3a6e94e130e440cf45e93aff114a4abe00dee35e4a5e005ee3d02e5a1e07e32a020e000ee4a02e2ad3e5d1e4a22e2a65e82eba22a22e2a8a2a04e2a2eda55d488422e2a04d0e2a0e43def1e4a4552e5a1e90e4a11ddd1d4a4a27cf3e4a16fe5a16fe5a2e16fe115addaddadd2eda11d5a16fe16fe5ad1d113ddf1e4a2dbf112a4f12e5addada1012a5a2a105a4a4a2227cf6e4a6125a2165a011eda05a012121611e2dddd220e4a00ee2dae2dddd221e4a305fbafe2a3f230f5e2144402f9e23f9f5e21e42e15e202e23d7fae24a2e2d3e4a2e29e4ad1124a4a13dfe84e7088f3f8f3e1cb14a110e24e70b0b222e100113daf2a0e15e7336a6a0e1011211d112110e810e83fdf2e84882d1f22ef3e83d6f001e8339903c1e820e84a88cb2e8d0b80e28818d12882a8808821e821e14a1e8110e80e121e71c1e721211d10b88d1e1d7e1d112110112110882a2a1e85e733990,0x32e10e32111c114e30e73a3ad5a3a3a4e5a118e34e3a307f3a3a0e3d3a1e322333e3a43ff663320e362e30e3a4e05e31e7331e3a3e700e73e0771e02e3a772e02e3a0e027767700ee00fee3442f443e1f4366f3e0ae37a0e025e002ee37e2a03ee000ee4b06ee0d2a04ee05a441144d0d11d10e41e5a2e71e2efed5e2efe5e35e15ecaddd42e19a09a06e30e2a0e5a4410448e07e4b2e03e2efed4e02a0e488365f1e05e3d2e4881e02e33e93e002ee32e5a2e02e705ee029fe07ee02efe0024e05e42e00e13e02e32e98e01e3d47e9211ae02e3ade91e04a0e16e02e33e903ee017d108ee02e11e087fe2e7be020e04a3e020e068e060e02ace020ee34e2a000ee2ac4fec4fe2a2a4e02a2a6e15e329fe05e16e32efe06e11e3d771e32e6a42e108bf431f3e102a2a4e16611414f51336a6a0e17b14a11220e10e422caca222e14a11011d110114144434f3c4485e40e3c420f41ff40e04460e4413f47e90e3c7b7b2e4d99224e90e3c2a440440e3c4421e14a1e10e40e121e419fe4421e9d1e9d1e1d7e1d110110114a2e40e141ef11000e160e4412f45e91441433f7b111e7b44219fed42d2408af430f2ca2cacb3e0f7b7b414102a2a0e7b41df007b001e7bd51e7b667b7b411f57b336a6a0cbcb1d1d9e242ff6e242df1427f2e15e200e4a423f0e4a27cf0e4a00e4a664a07ee24a7e2d2e24a221e7ad44d7ad1e7a1e42,0xbc0e1a0e80e1a1c81e2b2a2a2b2b4e81e58e1a882882a88288d3e821e84a1e89e5281e06fe6e80e521e1a8a0ebc6e1a0e86e1a3e85e5281e9a5e521e1a0a0ebc2e1a0e81a1a1e9a2a2a1e9a281e9a2a2a3e8558e1a3e80e02a2a1e0d4e8d0e8d8ce9a23e84e56a6a4e06e1a00d1e1ad1e1a02a2a3e0dd0dd9e8a29e8a3e32a2a0426f3e2f3a9f36cf308f00235f5e8a0e2ad2e2ad1e2a002e2ad2ad0e2a0e0d88ddd2e2a35e82eba0e11fe3e2a99881e04e33e2a446f448836bf400234f5eca0e2a22e2a7a1e2a002e2ad2ad0e2a0e0d88dd22e2a35e82eba0cfe2a0cfe911fe11fe99881e04e33e2a442f448836af400233f5eca4e2a05ee000ee4b06ee006fe06fe0aee029fe44fa449b5e03e4b3e02e2a00e488369f1e05e32efe00d2b00d800d0e0d0e006fe0e4d4e31e2a2e5d11d14e82e72e2a995a5a19112eca2a29fe45e15eca27e2a9abe2a2efe2a2a0115e02e10e400e13e02e34e94e11e3d441e36a6a4e9d1e11e5a5e03e4b1e0be900d2e400e5a3e02e33e90eee0448f3e02e7ce060e028e015fe4e044ff01e5a0e02e5a0020d7e044ff111e5a6e02e11e04a4a1e0224e01e5a1e0115e02e5a0e02e5a0e0211d119e044ff6e01d7d3a3a06ee0447f3e06e3ace04a0e0d0e060e028e013fe4e0d17e03e3a33a3ad0e3aae08e1004a4a1e0225e04a4a1e0d1002e3a1e01e11e3a3e32e135e15e3111e33e10e3a0e,0x2a02a2a9551e00e2a449f0e45527fed2a2a107ee9a1e39fe468f5e39fe5e30e16e71e39fed02ee9ad2e9a113dfe2a2a102a2a3e04e9a7e4b2e039fe39fe1e0462f4e0100d1e5d2b00d80e06e3d4402e2a6bae2a9a9a4e2a09ee9a8e2a99880be9ad10e01e11e9a238f2e71e92a2acb2a2a7b7e0d559a0e58804e506fe33d2e4bbe02a2a0e0550111e2b3e084e56a6a7e05500d51e02a2a5e00ffe0ffe3e52e0d440459f15fe8002fff800d59a009a00289a9a2866e55e0bfe46ff467f3e0bfe461f5e0bfe3e0459f80448f08dfe00237f9a889a1e0bfed828d828d88d880ffe47cf6bfe1e81e0bfed8d8112884a882884a2e80088d1880047cf86bfe5e82e0bfe46ef80880e0bfe0e00e81427f8836dfd882882a88288d882a2a2e82b2e81e0bfed44811e02a2a1e0d7e80bfe885e00e86e56a6abe08800400d458f13fe5002fef500d59a009a00dd2b2bd52b2bd05d500bfe47cf6bfe259a9a2567e5d9ad59a5e0ffe46df466f3e0ffe460f9e0ffe3e0458f50447f08cfe00236f2bdd2b9a559a1e0ffe112d1e2b251e2b055002fdf0d0e9ad8d80dd1e2b2a2a1e2bd02b0e2a1e2b88262659a52b2b06fe2b4d2b842e0ffe46cf465f0ffe0ffe45ff6a06a2b2b091e01012b3e3f3aaf2b2bd42b3e85e51e2a3e40e521eca464fcaca7e466e81e58e1a3e86e51e2a6e81e6a3e07e44c4e81e08e1a11283e2b5e55e821e1a8a0e,0xe0d16e74e06e19a9a2e1fbfe0e13e2a60e74bcf0e70e04e6a1e2a2e5d11d19e4c2e2a5e46fe3e3d1e2a1e16e71e90e2ad0e2a1c0e2ad0e2a60e2a24c2a2a8a8a2a1e46fe4b2a2a2e31e2d2a2ad1e2d00ee2dae2d2a2a43ef1e230cf2d4f2abf23af5e21e2a2e5d11d14e82e72e2aae3ffe2ad1e2a1e16e71e90e2ad0e2a20e2ad0e2ad0e2a1e4c4b1f3ffe1e2a221e2a43ef2a2a774e82e74e87eba884488ae42e82e72e4c4e2a4b0f340e21e402a2a3e0dd0dd9e8a29e8a3e32a2a0429f3e5f3aef36ff30bf00239f5e8a0e2a3e0d11d14e82e72e2a99881e03e3d1e2a1e16e71e90e2ad0e2ad0e2ad10e00e2a8a8a1e2add1e2a1e0cfe0e03e2a2e84abf2a2a4a4f4a1f8847ef3e822a22a2a46bf2a0b0e2afa0e2a5a444a5e8d001e8339902b441e85e2a25e812a2a4a3f1882b2b882b7e82e93fe46af2a93fe2a2a98802a9b0e2a10e4882b5e87e03e4b7e02a2a00d2e81e06e3d4407e8d2e89e08e4bbe02a2a0e088011d2a2a12a2a4e06e9a6a6a7e02a2a0044cc552e2a0e9ad2b00d84e52e027fe44002a2a09a9a0e2a9a0e0495f48ef0488f47df0e9a2a2a6b6b1ebf2a004a52d254ad2a2a3e59a52e9a256d9a9a2d259a9a1ecc463f03eecc0e02a2a00428f3e4f3acf36ef2f8f2f7f02a6f069fe1e08bfe5669fe9a559a1ecc2a2ad2a2ad01e2a0e52a2a1e53e9a2a2a1e5882b4e506fe55d0e5cc2a6a2a2a469f,0xa4c3a3ad0e3a13fe4e6f4e13fe008e12b14a112112114a3e14a112a11d112a1163a3a220e3a4b8f010e21e1004e85e43e81e03e31e3a3e82e50e322441e34e6a06fe44114e82e10e84e10e5a991e1886e10e4c22880e8a10e21e12112a111c112113e83e54e82e5988085a38e3a88d882882882a2e82e50e4c22880e8a80e21e3a7e50e02e75e82e7991e3a3e82e70e4c22770e0a70e21e72776776772772e0d0e1d15eba4e54e00e1d1e1d0e14e8d113e02a3e10e4c220e70e04e6a0e2a3e0d88dd4e82eba0cfe0cfe99881e03e34dbf1e2a4488371f40023bf1e41e90e2a7a0e2a20e2a4d0f2a0e00e2a8a8a1e2a4c3f21e2a11fe11fe2a2a00ee026ee34e2a000ee2a44af02a2a0d11d1e3a2e79e29fe5e15ecad10d5a0d00d00d44d3e30e2a2e10e0114c9f774bff774b5f1e29fe1e0445fdd40444e01e42e29fed000e2a00e488370f1e07e3d100d800d0e0d0e04c0e4d47e99bfafa41e01e34c2f441e34e6a441f442e2a6e13e81ec7fe2a6e10e2a0e10e2a23e14c8f0e84bef0e84b4fc7fe10eda1e13e2a5e13e818802a6e12a2a4a0e11e2a3e11c88220e84b3f0b10e21e102a2a000e2a0e0ddd1d0d1001e2a004a121214a12a2a3e5752e7276121671efcd03eefc0e02a2a03e12d5f001f0f16144fe10e02e71efc44d14e51e15e50efc006e12a1e12a2a0e10e2a0e04c7f0e74bdf0e74b2f01fcfc6a16e0d0e1d1,0x2e34fffae345cf0061e0dd005ee6d0e0d6a6a06a1e03e34d7f45bf042af3e9f3b0f377f6e6336a6a00ee00eee34e0f1e0443e8f4376f3e08e3dd1e0dd1e0b3fe0e062e34fefae345bf10ee04dff1e0443e7f4375f3e00cee3dd1e0d1c1e0d2e06ae006fe0020e30e22e01e2d00ee2d5e23e34d6f45af01e230df0023ef5e2de00eee34def1e044fafa374f3e08e3dd1e0221e0d2e0d2e068e345af002a2a5e02e81e05e31e5a4e81e00e322881e34e6a4acf4e85e19e34e13e84aef3e10e322881e34e6a7e01e5d0e1d1e15e32e19a9a6e11e34c6f771e34e6a499f116e5881e04c33d0e3099f7e02a005502a2a7bcbcb2e549ef551e34c5f551e34e6a14e03e513fe13fe3e71e01e1006e1677220e70e07e6a2a11d110e09e51e15fec3fe5e15fe004e5f0459f806e71e15fe1e813fe4f1f11e80e15fe2e5a0bfe459f84d5f4d3f4cff100664ccf0fdfe1664cbf721224c1f7614bbf04b7f4e15fe2e021d1d1210e81e14f1f113e80e15fe004e11e80e12e80e15fe1e5a0e84a112112114a114d4f11660e1688220e84baf010e21e12112a11d112111e015fe4e12e74e04e188d113e02a3e14d2f112e0677220e70e04e6a2e055015fe4f1f16e5d7d3a3a1e13fec2fe9e13fe004e4f0458f501e16e3a1e13fe0ffe458f54d1f11e0fcfe14a1d1d14a1664caf7214c4f24c0f7614b9f04b6f4e13fe3e05500d0e100441e13e3,0x1e32eea1a1adfad330e1a1e31a6e37e1a243f1a0e3d1a1a2efa1e34a4a32efa526f515f30e633633226e1a6e03e371e01a0e3530f3a02efa514f005eea225e1a2e0eaea3efa08e1a000efa0eea1efade00bee34dbf1e0443eef437cf3e0ae352ef7a1e052bf21e0524f2e050cf2e08a2e3502fae30e2a0e02e3d003d0e0d1e03e34dafc1fe030ff00240f3cdfe0ecf336a6a01e4ad00ee4a0cee04e3f8e01e3be05e33edf449b0e0513f2e050bf2e0507f2e3501fae3c1fe00252af9e08e310043edf49b9e05e3fa449b2e052affa1e0512f0e050af0e0506f0e3500f4e32b00efa0e22e01e2d00ee2d5e23e34d9f45df01e230ef0023ff5e2de00eee34e2f1e044fafa37bf3e08e34a52af00511f2e0509f2e0505f2e32ae345df05ee002ee35a004fafa9b4fafa37bf1e00e9bdfa4e0510f0e0508f0e01c33224e3880dd2e3d3d3d0e0d6a6a06a3e34d8f45cf042cf3ecf3b2f37af352fe0ebf336a6a0211f0051bf0e0dd0dd0d03d00d0e0d0b1fe6e0d4e0dd1e0dd3e0d3d3d2e030aee042bf3ebf3b1f379f2e9f2e0b1fe0372fe0eaf31e09c9e0221e04a4a4e020e0338a2e024e02a0e0600aee34e1f1e0443eaf4378f1e312ee0dd1e0dd1e0504f]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 := dS 1489 [0x718052d8137180521dad371805213cc718990521371806b52137bb1805213718052113d37b8180521430818052d81430805214dad37052143cc799052143706b52143766e0521437052143f2f3710e052143739d0521437b805271370527d8137f0d0527137052713197a2d0571360571c83605271c83768052713705271c93792d05271370527133a7b80527143080527d81430818052736180527137f0d0521437052143197051c84366805214370521c943763d05271370553e2143775d0521437037d5214370521c2f1437052713e4d70b9d21436f8d052143749d0521437b83c052143083c052d814308052b92f14370521438f2f70557d21437d1d05214370a5d52143705d052143705214fe2f37b8052144a308052d8144a30805200d1437052714a37c2d052143702d052143756e052143705219d2f43738d052136052197d3683d52143683d05214374c5214364c052143792d0621437bb06214370621433a7062113d4370a0621437b80621437062143ab7062d8143796d06214371806213618062143706214d7d3706271360627143763d0621437062143e4d73c0621437062144a3750d0621437062152d43735d06214370621446d37b6d0621437062126d4372c0621437063b21437bb7805214308780521433a080a780521477805214ab71878052137187805214308780527137780527143083c7805214308,0xd0d52143705210d14370c9d2143630d0521437b3d0521437052113d33a7aed052143776d052143705214fad37bb0a052143080a0521433a0805216d1360521ead366c052143702dd521437b80a0524370b921436b80b921437ffe0521437059d521437ced05213605213ed366fd0514360d5d21436da521436da05214372b5214362b0521437bb052d814308052d81433a08052d843ab7a6d052d814308052d8144ed308b8052d8437b1d05d8143705190d43605d8190d437e0d0521437e0d052d8143080521bc437052d81bc430805214c2f4370521437f2f7f6d052143701dd521437b81805213]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1485) (nx := stop_x_7) (dH stop_P 1332 6101 [0xee02e93f4f9382f1e024ef2e0abe020e07a00ee0a311f0e024afce0d21e0d7a4e001ee0ad06e8a09ee02e93f3f9381fd0d2e0d0d2e024df5e0a54ff0e0993e0dd0dd9e8a0cfe6e8a3e30e90993f2f9380f90024cf4e8a54ef0e8a1e0cfe2a9007aca292ca7a9dca1e024af93e8ad2d1e8a54ef1e8a0443e0dd0dd8e8a0e32a41e11fe7a42d247ad311f41e0dd5e8a0bfe6e8ad5e8a54ef8a8a00e40443f1f437ff40024bf6e8ad1e8a0fafa2e05e41e00e9b0e200529f0e050ff0e01efe330e27e93e01e3d441e36a6a4e9455f1e41efa7e03e4b1e0be900456f1e44a4a02efa528f0e050ef0e01c330e25e93e003ee31e17eea0bee09a02ee0d8e09c1e008eeea0aee0d0d2e13e0241f2e7ae051bf01ee00e2a0cee04e5f8e0eafafaea4e051af2e062e0661e0229e00bfe2e0d0e0539f01efa1e0dfadfa0020fafad0d9e0539ffa01efa4e010042dffafa37df1e04a4a02efa1e0519f00660e06600e23e082e0d011e02efa1e0d44fa001efad01efa6e0d0e0539f6e09bdeadd9b02ee04e4f8e09bdd9bea107f99feea4e0518f2e062e04a4a1e0dd1e0661e0503f29e00ffe6e0dfa4e0d09b1e09b9bea532f9b9b39b3d9b1a38e01009b3eff3b3f9b004d49b004a4a1e0221e0517f00660e04a4a1e0d9b1e06600e23e02b011fa9b0efa1e33e1a244f110e9b2efa527f516f30e633633225e1a4e3d008e1a001efa1c31efa,0xfe461f06afe00257f0a220a0a55ef557f002d001fe586f585f0e20a0a2d0d2d200d0e23e021e0586f2585f03ee256ef2e26e0a0088042ff2e2385f2314f00256f0e20a0a55df556f000e22a3e27a5e20e0a0e2d0e2d0e2d0e29e033fe224e03e201ee0a0eee0d2e0d2e29e0a1e0d07add033fe586f585f00a57cf2e0a7ad0add0a01fe01fe2e07a0d1e0a00c2fe460f0313f00255f7add7a0a108f0f1f0a0a55cf555f000e7ad25e0d2d2200d01e7ad2a4e7a1e20a207a7a0a0a577f23e0a228a7a0a0ad7a27a7a1eda7a7a00568f23e07a7a00d7a2e0a004e6f45ff07a7a3f6f23b7f0e7a312f00254f7a7ad7ad0e7a0a220a0a55bf554f01ee09e20aee01e21e030e24e34e25e0be3d0e0d0e0333e25e31e21e32e2a1e2d2de31e209af04ee31e24e31e2400253f225e31e21e5220e7a00ee26e8a3e3883221e7a1a55252f4e8a330e22a3e2d20e0a2e26e8ad0e2d2e22a0e205e21e502e2d2e2d221e8a2e25e8a2e206ee8a33883d2e2d2e2384f21a55251f225e8a1e26e0a227e8a4e2be8a0e08801e21e0a226e0a220a0a7e2de0a220a0a0e2be0d2e2d200ee05e28e0a0dee01e2d0d2e0d0d3e0a0e23e8a00e7a4e0d1e7a9e8a21e8a228e8a2e93f5f1e7a900250f5e8a1e22fe23e7ad7a0e00e7a3e8ad21e7a0e2d0e7ad0e7a002a0e202e27e02e2d2e2d07ee21e7abe8a1e9d2e2d2e2383f290024ff5e8a6e0ce0a05,0xd1d1e2d00ee2575f5e23e1a11a13e2318f0e125ef17e201a2a12a1a015e2d1010125cf102ee2ce0de207ee01e21e002ee2de68a001e23e02a2a000e2a9e209ee06e22e31e26e6220fee01e200d0d0e02e66e21e09e2574f5e2004edf473f01e69e2604ee26e602ee2573f9e2004ecf472f01e21e69e26e600ee2572f9e200dd01e21e69e26e600ee2571f9e20e04ebf1471f4005e25e6be21e02a42a1005e25e606ee29e65e24e62e2570f9e200dd01e22e62e2d6e29e65e24e62e256ff9e20e04eaf1470f1a005e28e6ce21e02a12a1a005e27e66e28a8ad9e20200ee010ee31e21e06e30e24e002ee3d0e0d1e01e24e0596f1e7a4e82eba0e20e7a1e01e33e43f9f1e7a40025bf1e41e922e7ad2a0e00e2a8a8a1e2ad21e2a1e2d0e2ad2e2a0e23e2a2002e2d25abf2e2a1e2587f04ee222fe222fe4e21e02e3d2e2d2e41e238af240025af1e21e92e00e20e7a00ee023ee33e7ad0d4e05e30e0dce011ee3462f00431f3f8f3baf389f1e08e3d7a1e0d206ee0ad0e0d03ee05e801ee03e488388f1e04afe01e45e02a2a002a2a2e02a2a000e2a45fe1e02a2a000e2a0e0d022e0d07a000e2a01ee0d4e0a8a00ee0a17fe01ee0d0d2e0d0d000e2a0e488387f1e05efe6e0a03ee07a0e021e0de38a0e3d11ee3430f3f7f3b9f386f3e0d0d8e35e02be0a06ee01e7a5e0a9e001fe01fe04ee0ad0e0d5e00a22e0a0e24e0a00c3,0xf0e1266f101ee35e2d0e300e302ee23e54e83c6265f2e84e509905d6f443e83e50e8a80e28811a1a10e3c2a880880e3c5e51e7b880e0c1e60c0c6e30c7b3552e33e6001e7b1c33e0c1e35d5f55d3f5227e09e4a5e0ae1c1aee32e5a3e0d0d8e300ee202e2ad2e2a220e4a0eee28a2a03e2aae2d2e2ad2e4221e4a4555a9e24e61e4a01ee600e1c2a0e1c7e6de257bf04ee2534f551220e4a2e13e1cd1d0e1c4e211d1d220e4a02ee257af5e23e1a11a13e231bf0e1264f17e200e1c2a8e1cd0e1c00e1c05ee21144d220e4a00ee2579f6e23e1c2a0e1c02e1c1e4a2e1c00e1cd1ce22e90e22e4a31af0e1263f1be26e2a1e25c7f22ae1efe4e22e2abe22e41e238ff2455262f220e1efede2d0e2a00e2a1efe1efe6e28a8a2a6e2d0e2ad0e2abe203ee007ee211ee0d0d0e01e21e05e23e87e54e82e59880864885c2f838ef6261f80e60882880882a2e80e50e622880e8a80e2883a1a1a83e39e5d552ecb1e31ecb4e55e60c0cce35c5f555c1fcb38df3553531e21e60e23e6052a52a5057e62e205ee69e2578f06ee2533f5544cf1e238cf21e6260f6316fdd5d525cfd220e64e2d0e2029e61e4a662e21e6228e67e2577f06ee2532f553a5c4f2e25c0f20e63a3ad1e4a220e66e28b44d1e2d228e19fe5e2576fbe22e43e238bf2319f43a425ff3a0e21e19fe2e2042a42a404238bf6e2d3a0403a316f419fe19fe06ee211,0xee3584f01ee0478f001e4a1e05e37e4a6e002ee3d0e0d0e01e2a6e4a2a2a3e4a002e2a22e2ad00d1e4a22e2a35e82eba22a22e2a8a2a03e2a583f2ad01e4a2e6a880d2e2ad4538f0e2a0e43fbf1e4a400270f1e41e9be26d6d220e4a6e2582fae2537f4f0f477f44ef220e4a2e2324f6626ff1e20e4ad4a11d1d1d0e4a3a3a73a70e4a5c6f4a2e7ddadda580fd2eda11d73a3a7536f1476f11e4a3bbf0e4a323f0e1a9fe2e7ddada10d2a12ad014e4a3bbf0e4a21010121372127310d1eda014e4a042a12a4010e4a3faf3e4a1144d1d1e4a0118fe18fe01211e41e4a21342433a3a114d0e957ff93eda04dada099111e1a2e44a4a3faf5e4a2d9f0e126ef15e1a5e022000e28e61e208ee02e3a62e2ce04a0e0dbe25eaf0e05e7f9e00cee601ee20eee01e21e026df2e6320f2e026af2e00e22e01e2d24c4c8e21e4c2e257ef5e23e30e402e1322f0e126cf14c8e21e4c2a4005e2d11e026af14c4c6e28a8adce22e01e2d00ee257df5e24e32a41e06fe5e2320f41e0d3abe20e00e402e3a321f40026bf3aae23e301ee69e203ee60e214ee31e21e633d3d0e3225e3ce6d2e24a205504e2be61e201fe4e25e2f4e257cfce25e1f2e25dff205500e62e3a220e65e22e01e2dbe29e8a3e32a2a01e231ef00268f5e25e31e2d29e3220aee32e3abcfe4eaea267f3a0e200ee34a4a36e2d30eea2e303ee25e31e2d212ee32e131c,0x4aba55ba06a6a01e61e4a64a4a0a0fda0ada58df2e0a1e4a540f4f5f482f452f1e61e4a0adada0a5e64a7e62d2d6d6d622d1e4a0e60e21e34fe58cfae34fe53ff4f4f481f451fd22d32af66277f4a61bf1e4a1e34fe22d0e2029e61e4a662e2662266226e6223e63e258bf08ee253ef553ad2e2d20e63a3a61af1e4a61e2662e21d1d0e4ad4a4a5f7f4a4a3a73a2e71e4ad4ad4a4a1e5c589fae5c53df1480f1329f0e1276f10e4a611f4a4a2e71e5c0d4f3f1dd01befe10101214a611f1672127615c5c1eda010e4a0dd1485fd011d1d012101274f11e4a611f4a4a5edf4a4a3a3efe3a3efe213efe3efe23a63a3a113efe3e4a1e02fe588f04ee02fe53cf147ff10e4a328f0e1275f14a4ad0e4a2e3a02fedada17e08e23e4a09ee01e4a1e2ce04a01ee2d0e0d0e00e4a02e2d25e02e4a02ee23e4a01fe4e2d4e2587fae2d2e2d20550326f00273f4a5faf1e4a5e26e0608f83e00e2a1e3c887e65fcf3c668e03c3c3fdf3bdf3c0272f45f9f43c2e0221e04a4a3e0221e00e3c1e6d00221e02fdf016e0607f7b2e04a4a1e0227e0601f01e7b1ecb1e7b201e7b5e6203e65fbf7b66ae07b7b3fcf3bcf7b01d07b5f8f5eef7b1e4a1e24a4a5e2586f6e2539f4f1f47cf44ff1e4a9e26be266d0e6d000e4a600f0e4ade69e2585f03ee20016bfe0bdfe2e6271f14a4a5f7f15edf0e4a4e2000e2d02ee2d0e2d0e20e4a00ee000,0x434f88393f0b5fe0e02a2a881e02e81e063ff4482e0221e04a4a002e8d00221e08010e04a4a1e02888e0607f7b0e04a4a02ecb3e04e61e0c8e0433fcbcb392f32df001d2e0643f01ecb1e7b1ecb4a05e0c1e063efcb63bfcb3e00e22e02e206ee020ee348cf1e0d0d006e1be23e2a5e20e02e2a4a2e2ad01e2606f6e262a05ee28a2a03e2aae2d2e2ad1544f2e2a1e2391f2e16e2d0e211d1d1e2605f02ee2594fae2543f148bf1432f4e232cf0e1f1fe15e20d2a12ad012432f6e24a101014a105ee21144d1e2604f00ee2593fae2012a42a1046e2390f24a11e8b4a15e266d5e22e93e2390f22e0f0e127af100ee203ee609ee01e21e002ee2de68a001e23e02a2a000e2abe206ee023ee3d0d0e01e21e09e26e600ee2592f9e2000e4003e23e67e21e02a42a1005e25e606ee26e600ee2591f9e20e01489f003e23e67e21e02a12ad005e25e602ee27e0630f0e0608fbe6626f660bee0279f03c61ef613f3c1e69e020e03c3c5e6d2e001fe4e02fef0e0fcfe00ee062ff0e0607f0e07b7b60ef0e0be6d04e6625f6613ee0d0d0e07b61df612f7b1e67e04a4a3e04a6e03e4a2e0590f01ee0484f3e01e4a0a2f10af0f7f0a2fce04a0060e028e0d0e0d0e00e4a00250060ef55d00d2e03e4a600f4a4a25652566e53e4a5e04fedd4e04fe58ff58ef04fe2e02eda550dd4f3f5485f5dd541f05483f5032bf00278f4a61cf1e,0xa5a0d0e0d33d33be054e07bcbcb2e58bfe557e30440e02a42a4004a42d244ad9a009a0e0662f646f0633f609f002a400cc3e53532433243e9ad0e059df990906a6a006a6a2e03e30e40448efe4395f0e02e7f400281f280f5e1a2e5cbcb7b7e09a0e505044fe6e5d33d3303ee050e0be4a03ee024ee31e4a00d0d4e05e300ee4a17ee624e08a05ee01e2a4e01e4a5e61e01e4a05ee6d0e059cf00e4a5e0a0e01496f003e4a7e61e0a6a6a1e02a12ad005e4abe61e0a1e6a2e01e4a05ee6d0e059bf00e4a5e0a0e02a12a4005e4abe61e0a1e6a0e00e4003e4a7e60e0a0e919ee027ff2e64e065ff0e0608f2e61e0658f8652f82e06e6d2e024e02fff0e0fdfe0e04a0e02ae0ce62020cee0331f4e0d0d0e01e64e065ef0e0607f0e0cbcb64df03e0c1e0657fcb651fcb00ee06e20fee0492f1e0d0d4e07e23e020000ee2004a10064df11d00d05e26d01ee2dd3e259af6e2d14f9f1493f1d1549f01491f82e14e22e03e2606f7e2653f2e21d1d9e2598f6e2548f1490f1330f0e127ef15e20d4f9f1dd01bffe101014a105ee2d22605fce264ef0e264ef221d1d9e2597f6e201d5a493f105a4a11e8b27cf15e266d6e2547f148ff132ff0e127df1ce2604f7e264ef22d3e21e09e2596f5e200882e14e2002e24a7e2640f5e2d10e00e4a664a6e2d04a6e2d0e4ad0e4a01ee06e212ee0d0d4e01e28e0200be28e0608f82e63e0,0x5ee6d0e05a5f00e4a5e0a002a2a01e4a4e60a0a6a6a01e26e62e25a4f1e23e02a2a01e21e607ee202a2a005ee629e8a3e32a2a043bf406f3caf39ff1e65e8a02a2a005ee6d0e05a3f6a6a06a5e0a002a2a0dddd285f5e60a0a6a6a0044005ee6d0e05a2f99095e0a0e01e2a0043af1405f13c9f139ef14e6285f6b6fe4e61e0a1e6a1e01e2a004a121214a16b6fece61e0a1e6a3e02a2a005ee6d0e05a1f6a6a06a6e0a54bf02a1e2f2a0dddd4e60a0a6a6a0044005ee6d0e05a0f995a5a6e0a54bf054af00e2a49af400439f1404f13c8f139df1be61e0a1e6a0e054af02a2a6b6b1e1f4004a121214a1be61e0a1e6a4e08e500553e01efe3326e3402f7b05502a2a3e0d551e3d551e32e6ad2ad0e2a1ecb9e0d1e52ecb005e51c00c0c2e4b9e0d2a2adcb39bf055be0d7e0be612ee03e48839af0673f9e39e0553e0675f33674f6e3401f7b0558e00ecb5e3d5d503ee01e7b2e05e51c00c0cae3d55dcb399f055019ee33e488c0fe0671f5e38e0214ee0d0e01c0fee0437f400f3c6f397f3e0670f066bf02ee328e39e21e01e2635f6e259ff5e23e04fbf498f05e2333f00282f1e29e303ee0d00e0c0e06612ee0436f0c0c396f1e33e066ff066af5e05500671f0d0e0663f11634f10e31e5a2e7d0e059ef6a6a5a5a1e04e35502e1332f0e155fe1e7336a6a0e02a12a5004a121214a1fc11e02a13321271e31e6a2e06e55,0x7e469cf5e05e2ce03e4a5e808ee02e11e028bf03881be02201e4a4e020e068e0336f0e028af00e4ad4a3e0649f1e4a4e82e7d0e05adf00e4a1e04e388002e4a5e7336a6a0e02a12a8005e4ad11e028af13321271e31e6a4e02a12a4009e4a3e0336f100d11648f1e4a1e321332463e8003d0e05acf0e6a006a6a000e4a1e03e30e4005e4a2e15e1a007e51e1004a11221e15e31e1004e11e3d551e30e6a3e167df1e11e3dfe9e03e4b5e05abf00d2a2a102a3dfe3a5f681f1e54a4a00e20e06e35a442e01e4abe63e4ad0e05aaf2e00e4a3e34fdf49df01e61e4a0e6336a6a01e26e600ee25a9f5e23e34fcf49cf01e21e65e2015a0068ff05ee6d0e05a8f6a6a5a5a1e03e354cf0149ff49bf02e17e61e36a6a009c9c20ff02a12a49ff49bf004a121214a1be622d0e68a8ad06a6a22d6a3e044005ee6d0e05a7f99091e04e32a12a4004a121214a1be61e31e6a0e00e402e17e60e30e92e008ee33e4883a3f08ee3d09ee067af1e02a2a3e0664f647f0636f60af9e8a29e8a3e32a2a043cf408f3ccf3a2f334f00286f5e8a00ee05e804ee03e4883a1f1e0288f01e45e02a2a002a2a2e02a2a000e2a21e02a2a000e2a00ee02e5a0aee02e12e02e79e04a0e028e060e028e00e2a03ee01a41a40fee0221e04a4a6e0b3fe2e0221e066be00e4407f43a0f3e0287f05e1a0e2a1e09e25a6f5e2002a2a01e69e2600ee21e4a0,0xe4a114467ef164af1e4a1e42e3a114d0e95b1f92eda112e1a041e2a010e4a40af4e4a33ef10101d1641efa61041eda0990e2a444a4a40af3e4a33ff0e1294f15e1a0e2a1e20e00e2a004e260ef2001e2a004e26660ef01ee26d9e25b0f03ee2002a2a01e23a7f233cf00291f337fdd5d528cfd8e22e01e260dfbe29e8a3e32a2a01e233bf00290f9e2696f4467cf1e260cf00ee25aff5e23e1a0e2a443e23a6f233af45a428ff5a7e2041e2a0423a6f6e2d5a0405a337f466d06ee2114467bf1e260bf00ee25aef9e2440e2a443e2339f0e128ef17e2041e2a015e2d1010128cf102ee20e2ad200ee004ee4b05ee]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 := dS 79 [0x5284e143717d052143700dd521437bb92d05213705242d14370570d1436099d2143681d0521437]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1485) (nx := stop_x_7) (dH stop_P 1704 353 [0x9e00e2be04e266008ee210ee01e21e029af0345f2e0299f05e206aef0e22e01e2610f00ee25b6f5e24e314adf001e23e15e21e02a12a4adf005e2d11e0299f105ee22e01e260ff00ee25b5f5e24e32a42a4005e2345f41e0d5abe20e00e4003e24005aae211ee01e204ee0d4e20004ee2a69df02a2a00e4a0e00e2a004a4a64df3e4a001e2a004a4a2264df5e4a2e50e4a2eba0c0c610c0c65d0e05b4f01e4a3e6a006a6a006a55002a2a1140bf1e4a343f11b9fe1133ef1d1d1293f1ba55106a6a01e2697f2a2a680f220e4a00ee25b3fae254df2a2a457f221e4a342f2d8f2b7f297f5e20e4a3e064cf1e4a9e8a29e8a3e32a2a01e4a341f00296f5e8a0e4a114467ff164bf1e4a0e41e5a2e7d0e95b2f92eda11d43a3a440e2a443e4a340f0e1295f2e71e9041e2a015e4ad10101293f164212461041eda010e2a]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 458 = stop_d_8.length := by decide +kernel
def stop_d_9 := dS 317 [0x92d0521437bb05214370521433a7052113d4370a0521437b80521437052143ab7052d8143796d05214371805213618052143705214d7d3705271360527143763d0521437052143e4d73c0521437052144a3750d0521437052152d4370621436780521437f80521437052143987890521437690521437e80521437052144937880521437580521437ca05214370521db437080521437f905214370524b1437]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 458) (nx := stop_x_8) (dH stop_P 228 2175 [0xa2fed8fe11bf19fe5b5b19fe1e32fed0e4ad3e4ad0e4a60e4aacac1e4ad5b1e4a8a4a0e20e4a1e5bd1e5bdddd1e5bd02ee2dae2dddd5bd2e5be5fea1fe135f11af5e2d0e5bd3e5bd0e5b602ee20e4a5b5bd0e5bd5e5bdddd62e5bd2e5bd08ee2d04ee2dddd4a4a3e5b67fe5be4fe147fd7fed0fe5e20e4ad4a4adddd4ad1e4a5b2bfe5b2bfe0e4ad0e5b2bfe5b2bfe1e31fedae31fedddd2e4ad5be3fe146f133f9efe2bfe5b5b2bfe1e31fed0e4ad3e4ad0e4a60e4a64a0e5b0e4a8a4a0e007f0e4a0e5bdddd6d6d6dd6ddd6d6d6d2e61e05fedae05fedddddddddd6a0fe0e6cdfe52fe660f5f70fe663e05fedddddddd4ad5bd5bd4ad00fecdfe52fe667cd7cd665e05fe0e60dd00d05ee602af0e0d6a6a08ffe5e0a00dd0dddd6d5e60a0a8ffe8ffe0d0e6d0e6d4a1e6d5bce68a0e67c0e600fe660dd066d0e6d0e6d5b1e6d4a06ee6d4e6ac4e6029f0e0d6a6a08ffe07c2e68a5e600dd0dddd605fe3e6cffe1e60a0a8ffe8ffe00bfdddd6ddd6d6dd6ddd6d6d6d2e61e00fedae00feddddddddddcdfe52fe0e6d0e60f4f98fe663e00fedddddddddddd4ad5bd5bd4ad05feddacacd67cdd7cdd66d00fed6e00fe0e61e5b6d6d1e5bd5bacac8e5b1eac2e7cdae7cdddd1e5bd66dacac6e7cd0e7cd8e5bd7c0e69e7c2e8a1e5b6d6d1e5bd0e5bd0e7cd8e5b1e6d7c7c8eac8e7cd06ee7cdddd1e5bd66dacac1e7c0eac2e7c,0xe5bd0e6d0e6d2e5bd5b00ee65e5b7e63e28afe03ee2001f0f1caf01e5bd6d2e6d6d3e66e2ddddddddddddddd8ad8ad8ad8ad8ad8a0e00fed8ad8ad8ad2e8a20df1eff69fe1baff4fe19cfeefe49fe168f78fed9fe122f8a5afe0eaf8a8add8a0dd0d00d0e0dd0dd1e3d3d3d0031e1afedae1afe1eef1edf1ecf89fef5fe5dfe01aaff1fe18afa8fe7efea5fe00d3fe120f30f9f65fe31e1afec4fe5dfe0d4add5b0d5bdd4a0ddd060d6d0e1fe0acacd35b0d5bd3605e1afe11fe89fef5fed2a2add2a2adddddddd2a2a4cd4cd4cd4cd4c1e0cfedae0cfeddd88fe2aacfe56feabfe19af189fa7fee7feddfe138f11ff4c0f8f71fe4c1e0cfe11fe88fe2a4ad5b2a5bd4a2add62a6d66fe2aacacd4c5b2ad5bdd62ad8ad6e0cfec4feacfe56fe88fe0cfe2a5bd4a2a5b2a4add2a2ad6da4fe2a62adddd2ad2addddddd5bd06fe06fe5b2a06fe06fed2a2a06fed06fed06fed06fed06fe5e11fedd3e11fedae11fe89fe1afef5feddd2aaffe1b8faefe1a8f199f188f83fe7dfe77fe137f11ef06fe0f7f48fe06fe1e11fe0dd3e0dd0dd1e3d3d3d003c4fe0e0d6a6a06a1e02e35dfe0acfe56feddd1a7ff0fe187f82fee6fe7cfe00d2fed1fe30f6f64fe336a6a01afed04ad5b05bd4a0d0606073fe0635b05b3608a020208a00cfedd1e4adddd4ad1e4a5b19fe5b19fe2e5b19fe5b19fe1e32fedae32fedddd5b197f2e4a161f,0xe022af00e25e0a00fefef8fe01e4a4e60a0a220d0e6d0e601fe01feae68a60e20e6d0e6d1e6d6d2622e61e33fe229f6e33fe214f1f9f1d4f1c1fe8fe66d5fe62261e33fed2d201fe4afe5efe5e2d2d0e2d0e2d26d6d21e64afe25efe04ee2228f00ee2213f1f8ff7fe1c0f1acf2e284fe216ff66129f5e2d0e2d3e24a01ee2d0e2d2e2d0e2d2e233fe224e63e2608ee2227f03ee2001f7ff6fe0d2e2d2e21e65e26d6dd4ad4a33fe4afe5efe252f624df2e64ad6dd61e01fe226fae01fe212fb1fe1d1f1bff16ef6675fe4add4a60fbfcafe61e01fed0e4ad0e4a6d6d66d2d2266d0e4ad3e4a1e26264a4a6623df23e622ac4a66d4a20e4a1e01fe225f08ee01fe211ffdfe1d0f1bef4a4a19df218cf0e4a16df66127f4a4ad4ad0e4a62261e01fe0e22e01e2d2acae21eac2e2224f5e23e3fcfe1cef01e281fe66126fac5e28a8a7e2d20e6be2d0e2d0e266ae262e2d332a2a31e2d2e29eac1e200fe4e2d4e2223fce2d2e2d332a2a31e280fe66d4fe220eac6e26d6d220e4a03ee2222fae2210ffbfe1cdf1bdf5b5b1e4aa6fe66124f5e2d0e5bd3e5bd5b0e6be2d0e5bd2e5bd0e5bd2e5b1e6d6d62e5bd2e5bd5b5b1eac2e5b5eac5e2221f06ee220fffafe1ccf1bcfd2e5bd2e5bedfe5b7ffe66123f5b5b0eac2e21e5b6e65b5b7e67e2220fce220eff9fe1cbfb0fe1e5b1e65b5b0e62e265b5b667e5b669e2665b5b666,0x2d0e2d3e4a29cf2a2a289f4a272f1e4a22a2a1efe2e21efe21efe1e22fe231fae22fe218f2a2a1c3f4a86fe1e4a175f14ff140f131f1efe221efe1e22fe22e4ad0e4a60e4aacac1e4ad21e4ad8a1e4a01fe01fe1e4ad0e4ad2e4a5e22a0f2262e2d229bf2a2a288f1e225cf04ee201fe4e2d4e2230fae2d2e2d2217f2a2a1c2f1e2a9fe2174f14efdbfe130f5e21e4ad0e22e4a2e0271f3e4ad4a64a4a2e33e264a20e4a200303cf0e022ff03e28a4a24a4a1e03e31fdf1ddf03e4ad4ad0e4a173f0012ff322332200dd0296f07ee603bf0e022ef6a6a06a6e0a216f01fcf1d9f1d8f055fe1a1f191f68fe4e6336a6a0038f66d4a1e6d2ce68a0e620e6d0e6d0e602a2a0d1e6b6fe00278f270f6266f25bf02a2a6249f6240f2e61e17fe22df9e17fe002a2a01afff2fe190f5cfeeafe79fe6612ef12df60fdfcbfe61e17fe0e64a022a204a2a038fb6fe06622a2066d8ad6e17fed0a4fe2ad066fe2a617fe6d622e6d64a602a2a04e6287f5e6d4e6acce65e45fed60e45fe0e022cf6a6a06a6e0ad6d2e6d6d6215f02a1d7f2a01aef19ff18ff54fe1e612cf1e60a0a6a6a00dd066b6fe0d0e6277f26ff6265f25af0e64ad202d4a017fed01e3248f623ff2e620acd66dd2366038f0e022bf6a6a06a2e0208a0208a3e3b2fe1d6f01adfaafe18ef85fee9fe66d6fee1fe0dddd73fe339afe99fe336a6a00e4a2e0201ee6037f,0x8bfe2e22e01e225df00ee2232f5e23e31fef1def01e2176f00132f5e24a2e2d0e2602ee2d0e]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 35 = stop_d_9.length := by decide +kernel
def stop_d_10 := dS 7 [0x521436]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 35) (nx := stop_x_9) (dH stop_P 228 48 [0xdddddddddddddddacdacdacdacdacdac1e30fedae30feddddddddddddacddac2e]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 1275569498375649792
def wit : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [5, 1]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 6]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [15, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 12) (p1 := 46) (p2 := 47) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127239__k13

theorem PEqualNP.Outside.V_meta_127239__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1275569498375649792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1275569498375649792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127239__k13.upper, PEqualNP.Outside.V_meta_127239__k13.lower⟩
