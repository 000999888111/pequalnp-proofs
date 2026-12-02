import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127665__k13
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
def WT : Nat := 0xffffffffffff5050fffffffffafaf0f0fffffffff500f500ffffffffcccc0000ffffffffafaaafaaffffffffaa00aa00ffffffffa0aaa0aaffffffff77000700ffffffff72727272ffffffff70007000ffffffff5f005f00ffffffff55550500ffffffff55550000ffffffff5050f0f0ffffffff0f0f0700ffffffff0f0f0000ffffffff0f000500ffffffff0a000a00ffffffff07070700ffffffff05050500ffffffff00aa00aaffffffff00000f00ffffffff00000700ffffffff00000500fffffffafffffff0fffffff0fffffff0ffffff00ffff0700ffffff00ffff0500fffffa00fffff000ffffdd00ffff5500ffffafafffffaaaaffff8888fffff8f8ffff8888ffffc8c8ffff5555ffff5050ffff5555f0f05050ffff5500ffff0500ffff0500ffff0f00ffff00faffff00f0ffff00aaffff00aaffff0000fffffafaffff0000ffff5500ffff0000ffff0700ffff0000ffff0500ffff0000fafa0000fffafffafffafff0fffafffafafafafafff8fff8f8f8f8f8fff0fff0faf0faf0fff0fff0f8f0f8f0fff0fff0f5f0f5f0fff0faf0fff0faf0fff0f5f0fff0f5f0ffaaffaafaaafaaaffaaffaaafaaafaaffaaff00ffaaff00ffaafaaaffaafaaaffaaafaaffaaafaaffa0ffa0a0a0a0a0ff88ff88f888f888ff88ff888f888f88ff70ff7070707070ff55ff5500000000ff550000ff550000ff50ff5050505050ff0aff0a0a0a0a0aff00ffffff000500ff00ffaa0000aaaaff00ff00a000a000ff00ff0070007000ff00ff0050005000ff00ff000a000a00ff00ff0007000700ff00ff0005000500ff00ff000000aa00ff00ff0000005500ff005000ff005000ff003300ff003300ff000000ff005500fefefefefefefefefe00fe00fe00fe00fcf0fcf0fcf0fcf0fcccfcccfcccfcccfafafffffafaf0f0fafafafafa00fa00fafafa00fafafa00fafaf0f0fafafafafaaafaaafaaaf000fa00fa00fafafafaf8fff8fff8ff0000f8f8f8fff8f80000f8f8f8f8f800f800f8f8f8f888888888f800f800f8f8f8f8f6f6f6f6f6f6f6f6f5f5f5f5f500f500f5f5f5f0f5f5fff0f5f5f5f0f5f55500f5f0f5f0f5f0fff0f5f0f5f0f5f05500f0fff0fff0ff0f00f0fff0f0f0fff0f0f0f0fafa0000aaaaf0f0f0fff0f0fafaf0f0f0fff0f0a0aaf0f0f0fff0f00f00f0f0f0ffa0a0aaaaf0f0f0faf0f0fafaf0f0f0f0fffffafaf0f0f0f0f0f0a0a0f0f0f0a0f0f0a0a0f0f0f050f0f05050f0f0a0a0f0f0f0f0f0f0a0a0f0f0a0a0f0f05050f0f05050f050f050f050f050f000faaaf000faaaf000f000faaafaaaf000f000fa00fa00ececececececececeaeaeaeaeaeaeaeaddddddccdddd5500dddddd00dddd5500dddddcdcdddd5050dd00dd00dd00dd00dcdcdcdcdcdcdcdcdcdcdcdcdcdc5050dc00dc00dc005000d0d0d0d0d0d0d0d0cececececececececd00cd00cd000500cccccccccc00cc00ccccccc0ccccc0c0cccccc88cccc8888cccccc44cccc4444cccccc0ccccc0c0ccccccc00cccccc00ccccc8c8cccc8888cccc4444cccc4444ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc0ccc0ccc0ccc0ccc00cc00ccccccccc8ffc8ffc8c8c8c8c8ccc8ccc8c8c8c8c8c8c8c8c8ccc8ccc8c8c8c888888888c888c888c888c888bb00bb00bb00bb00b0b0b0b0b0b0b0b0afafafafafafa0a0afafafafafaaafaaafafafafaf00af00aeaeaeaeaeaeaeaeaaffaafaaaffaafaaaaaffffaaaa0000aaaafaffaaaa0000aaaafafa0000f0f0aaaaaaffaaaafafaaaaaaaffaaaaa0f0aaaaaaffa0a0f0f0aaaaaafaaaaafafaaaaaaaaafffffafaaaaaaaa0aaaaa0a0aaaaa0a0aaaa0000aaaa0000aaaaaaaaaa88aa88aa88aa88aa55aaaaaa55aaaaaa0aaa0aaa0aaa0aaa00ff00aa00fa00aa00faf0aa00faf0aa00aa00faf0faf0aa00aa00fa00fa00aa00aa000a000a00aa000a00aa000a00aa000000aa000000a8a8a8a8a8a8a8a8a5a5a5aaa5a5a5aaa0ffa0ffa0a0a0a0a0a0f5f5a0a0f0f0a0a0a0f0a0a0f0f0a0a0a0aaa0a0aaaa8f8f8f8f8f888f888f8f8f8f8f008f008d8d88888d8d88888c8c8c8c888888888c888c888c8c8c8c8c008c008c008c0088ff88f888fff8f888cc88ccc8ccc8cc88cc88cc8ccc8ccc88aa88aac8fac8fa888c888c8c8c8c8c888c888c888c888c8888c8c88888c8c888888d8d8888000088888c8c8888cccc888888ff8888f8f8888888f88888f8f888888888cccccccc88888888c8c8c8c8888888888f888f88888888088888080880f080f080f080f077fa77fa77fa77fa777777777000700077777777070007007777773377770000777772727777fafa77707770707070707700770077000700770077007300730077007000770070007700070077000700730073007300730072fa72fa72fa72fa7272777772720000720072007200720070ff70ff7070707070777077707070707070707070007000700070007070707066666666666666665f5f5f5f5f005f005a555a555a5a5a5a5a505a505a505a5055ff000055ff000055555a5a55555a5a555555555050f0f055555555500050005555555500005050555550505555fafa55550505555500005555050055550f00550050005500500050ff50ff5050505050fa50fa50fa50fa505050005050f0f04c4c4c4c4c4c4c4c373737373700370033ff330033ffff00333333ff2222aaaa3333222233332222330033003200320032fa32fa32fa32fa32223222322232222a2a2a2a2a2a2a2a230023002300230022aa22aa22aa22aa222222aa2222aaaa222222223232323222222222222232320ff00ff00ff00ff00f0fafaf0000aaaa0f0f0fff0a0aaaaa0f0f0ff00f0ff0f00f0f0f0f0a000a000f0f0f0f050005000f0f0f0f00000a0a0f0f0f000f0fafaa0f0f05050f0f00000f0c0f0c0f0c0f0c0f000f000f00afaa0f000f000f0005000f000a000f000a000aff0aff0a0a0a0a0a0a5f5f0a0a0a0a0a0a0f0f0a0aaaaa0a0a0aaa0a0aaaaa0a0a0a0a0a000a0007f807f807f807f807070707f8f8f8f80700ffff0700070005fa05fa05fa05fa05050505fafafafa050505000505f5f000ff00fffafafafa00ff00fff8f8f8f800ff00ff00fa00f000ff00fa00ff00f000ff00f000ff00f000ff000000ffff0000fa00fafafafafa00fa00f000fa00f000f800f8f8f8f8f800aaaaaa00aaaaaa0000ffff0000aa000000ffff0000a0a00000ffff000055000000ffff000050500000ffff00000a0a0000ffff000007000000ffaa0000aaaa0000ff000000aa000000ff00000055000000fafa0000aaaa0000f0f0aaaafafa0000af000000af000000aaaaf0f0fafa0000777700007070000050500000f0f0000007070000f8f80000070000000700000005050000fafa000000ff0000fafa000000ff0000f8f800000000ffff0f0000000000f500f50000000000f0f0fafa00000000afaaafaa000000005f005f0000000000070007000000000005000500ffffffffa0f0a0f0ffffffff80f080f0ffffffff00f800f8ffffffff00f000f0ffffff00ffffaa00ffffff00ffff5500fffffaf0fffffaf0fffffaaafffffaaafffffa00fffffa00fffff0f0fffffafafffff0f0aaaaa0a0fffff0f055555050ffffaf00ffffaf00ffffa0aaffffa0aaffffa0a0fffff0f0ffff80f0ffff80f0ffff7700ffff0700ffff7000ffff7000ffff0f0fffff0a0affff0f0faaaa0a0affff0f00ffff0500ffff0a00ffff0a00ffff00f8ffff00f8fff8fff8fff8fff8ffeeffeeffeeffeeffee0000ffee0000ffaaffaaffaaaaaaff22ff22ff22ff22ff0fff0f00000000ff07ff0700000000ff00ffffff00ff00ff00ff00ff005500ff00ff0055005500ff00fa00ff00fa00ff00aa00ff00aa00ff005500ff005500ff000500ff000500fcfcf0f0fcfcf0f0fafffafffafff0f0fafafffffafa0000fafafafffafa0000fafafafa88888888fafaaaaafafafafafafa0000fafafafafaf0fafafaf0fafafaf0faf0faf0f0f0fa00ff00fa00fa00f8fff8fff8f8f8f8f888f888f888f888f5fff5fff5fff0f0f5f5f500f5f5f000f5f0f5f0f5f0f0f0f555f555f555f000f0fff0fff0ffa0aaf0ffa0aaf0ffa0aaf0f0fffff0f0fafaf0f0fffff0f00000f0f0fafa00000000f0f0f7f7f0f0f0f0f0a0f0a0a0a0a0a0f000fa00f000fa00f000f500f000f500f000f000f500f500f000f000a000a000eecceeeeeecceeeeddccddccddcc5500dd00dd00dd00d000d8d8d8d8d8d8d8d8cdcccdcccdcccdcccceecceecceecceeccccc8c8ccccc8c8cccc0000cccc0000cc44cc44cc44cc44cc00cc00c800c800c800c800c800c800afafafafa0a0a0a0afafafaaafaf0f00afafaaaaafafaaaaafaaafaaafaa0f00aaffaaffaaffa0f0aaaaffffaaaafafaaaaaafafaaaaa0a0aaaaa0aaaaaaa0aaaaaaa0a0fffff0f0aaaa0a0aaaaa0a0aaaaa0a00aaaa0a00aaa0aaa0a0a0a0a0aa00af00aa00ff00aa00aa00a000a000a5f0a5f0a5f0a5f0a5a0a5a0a5a0a5a0a0f0a0f0a0a0a0a0a0a0a0a0a0f0a0f08d8d8d8d888888888d888d888d888d8888ff88ff88fff0f088ff888888ff888888f888f888f888f888c888c888c888c8888888ff8888f0f088888888f8f8f8f888888888f0f0f0f0888888888888fafa888888888888aaaa88008800f800f800880088008f008f00777777777272727277777700777707007772777277727772777077707770707077557755775500007700777777000000770077000700070070707000707070005f5f5f005f5f5f005f555f555f550f005f505f505f505f5055ff55ff50f050f055ff50f055ff50f05555f5f50000f0f055555f5f55550000555555ff5050f0f0555555005555ff00555555005555f5f0555555005555500055555050fffff0f05555000055555050550055005500f5f055005500050005005500050055000500545454545454545450505f5f5050505050505a5a50505a5a505055555050f0f050505050f0f0f0f0333377773333000030303030303030300fff0fff0aaa0aaa0ffa0ffa0ffa0ffa0f0f0f0ff0f0f0f00f0f0f0f080808080f0f0f0f070007000f0f0f000f0f0a000f0f0f000f0f05000f0f07000f0f07000f0e0f0e0f0e0f0e0f0a0f0a0f0a0a0a0f00afaa0f00afaa0f000f000f000a000e0e0e0e0e0e0e0e0afa0afa0afa0afa0a0a0a0a0a0aff0a0a0a0a0a0a0a0f0a0a0a00000f0f00000a000a000a0a0a0a0a000a000a00ff000a000a000a000f0007070707070007000707070700000000070707000707070005050505f0f0f0f00505050505000500050505000505ff000505050005050f000500ffff05000500050005000500ff000500050005000f0000ff00ffaaaaaaaa00ff00ff00f800f800fa00ff00fa00f000fa00fa00fa00f000cc00cc00cc00cc00aa000000aa00000000ffff000005000000faff0000fafa0000faff000000000000fafa00000a0a0000faf00000faf00000faaa0000faaa0000fa000000fa000000f8ff0000f8f80000f8ff000000000000f7f70000f0f00000f5000000f5000000f0f00000fafa0000cccc0000cccc0000afaf0000aaaa0000afaa0000afaa0000aaaa0000fafa00005f0000005f00000055550000505000000f0ffffff0f000000a0a0000aaaa0000050000000500000000ff0000ff0000000000ffffaaaafffffffff5f0f5f0ffffffff00fa00faffffffaaffffaaaafffffafaffffaaaaffffaaaafffffafaffff00f0ffff00f0ff88ff88ff88ff88ff05ff00ff05f000ff00ff00ff00aa00fafffafffafafafafafafffffafafafaf8ff0000f8ff0000f7f7f7f7f0f0f0f0f5f5f5f0f5f5f0f0f5f5f500f5f5f500f5f5f0f0f5f5f0f0f5f50000f0f00000f0f0f5f5f0f00000f0f0a0f0f0f0a0f0ddccddccddccddccccccc8c8cccc0000cccc88cccccc88cccc88cc8888888888c0c0c0c0c0c0c0c0afafafafafafaaaaaaaaafafaaaaaaaaaaaaaaaaaaaa0a0aaa00ff00aa00ff00aa00fa00aa00fa00aa00aaaaaa00aaaaa0aaa0aaa0a0a0a0a0a0ffffa0a0a0a0a0a0a0f0a0a0a0f08f8f8f8f888888888d8d8d8d8d8d000088cc88cc888888888888cccc8888cccc888888cc8888cccc8888888888cc88cc888888888888c8c888008d008800ff00880088008800f8008800880088008f0077777770777770707777727277770000770077007000700072fa72fa72fa7afa5f5f5f5f5f5f00005f0a5f0a5f0a5f0a555555550500050055555050555500005555500055555000555055505050505055445544554455445050ffff505050505000500050005000333333333333000033223322332233223300770033007700323232323232fafa0fff0fff0fff00000f0f0f0a0f0f0a0a0f080f080f080f080f000f00afaaafaa0f000f005f005f000f0005000f0005000a0affff0a0a0a0a0a0a0a000a0a0a00050500000505000000ff00ff00fa00fa0000fafa0000f0f0000050500000505000000a0a00000a0a000000aa0000aaaa00000000f5f0f5f00000000000007700ffffffffffff0700ffffffffffff0500ffffffff70707070ffffffff0000aaaafffffafaffff0a0afffff8f8ffff0000fffff5f5fffff0f0fffff500fffff500ffffafaaffffafaaffffa0f0ffffa0f0ffffa0a0ffffa0a0ffff8080fffff0f0ffff5f00ffff5f00ffff0000f0f0f0f0fffafffafffafffaff88ff8888888888ff77ff00ff77f000ff00fff00000f0f0ff000000ff00f000fafffafffaff0000fafafafafafa0a0afafafafafafa00fafafafafa0a0a0a0af8f8f8f800000000f7f7f7f7f7f7f0f0f5f5f5f5f5f0f5f0f500f500f500f000f4f4f4f4f4f4f4f4f2f2f2f2f2f2f2f2f0f0f0f0f5f0f5f0cc00cc0088008800afafaf00afafaf00aaaaaaaaafaaafaaaa00aa00af00af008d008d008d008d0088fa88fa88fa88fa88cc88cc88cc8ccc88aa88aa88aa8aaa88888c8c88888c8c8888888888880000808080808080f0f077777700777770007777727277777272700070007000700055ff55ff55ff0000555550505555f0f05500f5f05500f5f055005f0055005f00550055005f005f005500550055005000505550555050505022aa22aa22aaaaaa0f0f05000f0f05000f000f00050005000a0f0a0f0a0a0a0a0505050505050000050505050000000000ff00f000fff0f000f000f000f000f00000ffff0000f0000000ff0000000f00fffffffff000f000ffffaa00ffffaa00ffff5555ffff0000ffff00faffff00faffccffccffccffccff05ff0500000000ff00ff0000000f00ff000000ff000f00f7f0f7f0f7f0f7f0f0f00000f0f0f0f0afafafafafaf0000aaaa0000aaaa0000aa00af00aa00af00a0a0f0f0a0a0a0a0888888ff88880000888888cc888888cc888888888888f8f85a5a5a5a5a5a5a5a55005500f5f0f5f0550055005500ff0055005500550000005500550050005000370037003700370033003300770077000f0f0f000f0fff000f0a0f0a0a0a0a0a00ff00fff0f0f0f000f800f800f800f800aa00aa00aa00aa0000fff00000f0f00000f5f00000f5f0000077000000770000000f0f00000a0a000005050000f0f0000000ff0000aaaa0000000000000f00ffffffffffff5500ffffffffa0a0a0a0ffff0000ffffaaaaffaaffaaaaaaaaaaff00ffffff000000ff000f00ff000f00f0f0f5f5f0f0f0f0f0f0f0f0f0f0fafaf0f0f000f0f00000f000f000f000ff00dd00dd00dd005500ccddccccccddccccaaaaafafaaaa0000aaaaaaffaaaa0000aaaaaaaa00000000aaaaaa0aaaaa0a0aaa00aa00aa00a000a0a0aaaaa0a0a0a0a0a0a0aaa0a0a0aaa0a0a0a0a0a0f0f088aa88aa88aa88aa880088008800800077ff77ff77ff00007733773377330000770077007700700055505550555055503737373737370000330033003300300022aa22aa22aa2aaa00ee00ee00ee00ee000000f00000f0f00000000055005500ffffffffffff0f00fffffffff8f8f8f8ffffffff77007700ffff0000ffff0f00ffaa0000ffaa0000ff55ff00ff55f000ff00ff00f800f800fafafafffafaf0f0fafafafaaaaaaaaafa00fa00fa00f000f0fff0ffa0aaa0aaf0faf0faf0faf0faf0f5f0f0f0f5f0f0cc00cc00cc000000afafafafaaaaaaaaaaffaaffaaaaaaaaaaffaaaaaaffaaaaaafaaafaaafaaafaaaaaafaaaaaaafaaaaaaaaaaaaaaffaa5555555555005500505050505050f0f00000ffff00000f000000777700000000ffffff00ffff0f00ffffaaaaffff0000ff55ff00ff55ff00ff00ff00ff000f008f008f008f008f008888cccc88888888888888008888000077770000777700005555555555555050323232323232323200ff00f0fffff0f00000ffff0000f8f800000000f8f8f8f80000000077007700000000000000aaaaffffffff50505050ffffffff0a0a0a0affff7700ffff7700faff0000faff0000f8fff8ff00000000f0f0f5f0f0f0f5f08f888f888f888f888c8c8c8c8c8c8c8c77777777000000005f005f005f005f0055555500555500005555050055550500505050f05050f0f00f000f000f00ff0005050500050505000000555500000000fffff5f0fffff5f0fffff0f000000000ffff0a0affff0a0aff00ff0088008800ff00ff000000f000f5f5f5f5f5f50000f0f0f0fff0f00000ee00ee00ee00ee00afafafaaafafafaaaaaaaa00aaaa0000a5aaa5aaa5aaa5aa77777777770077007777777770707070777077707770777050505555505050500f000f000a000a000055000000550000ffffffff55005500ffff8888ffff8888fafafaf0fafaf0f0f5f5f5f0f5f5f5f0f0f0f0f000000000cc00cc00cc00c000aaffaaffa0f0a0f0aaffa0f0aaffa0f0aaaafafaaaaafafa8c888c888c888c88888888888c8c8c8c4444444444444444ffff0f0fffff0000fff0fff0fff0fff0fff0fff0fff0f0f0ff00ff000f000f00f0f0f0f0a0a0a0a088ff88ff888888880f0f0f000f0f00000f000f000f0000000000ff000000f0000000f5f50000f0f0fafafafafafaaaaaf0f0f0f0fafafafac8ccc8ccc8ccc8cc88ff88ff88ff0000888888888888ff88888888888888cccc0f0f00000f0f00000f0a0f0a0f0a0f0a00000000aaaaaaaa000000000000fafafffffafafffff0f0ffff5050ffff50500000550000005500000000ff0000f0f0fffffffffafafafaf0f0f0f0f0f0fff0aaaaaaaaa0a0a0a00f0f0f0f0f000f000a0a0f0f0a0a0a0a0a000a000a000a0000fa00fa00fa00faffffffffff00ff00aaffaaffaaff0000a0f0a0f0a0f0a0f000ff00ff00000000fafafafaf0f0f0f0777777777777707000000f0f00000000ffffffff07000700ff00ff00aa00aa00fafffaff00000000cccccc00cccc0000aa00aa00aa00ff0077007700770000000000ffff0000ff00ff000000ff000000f0f0fafaf0f0fafacccccccc88888888aaaaa0a0aaaaa0a05555555500000000330033003300ff000c0c0c0c0c0c0c0cffffffffffffaaaa3300330033003300fffffff0fffff0f0f0fff0fff0ff0000f0fff0fff0f0f0f0aaaaffffaaaaaaaa0f0f0f0f0f0f0a0a0000ffff0000aaaaff00ff00fa00fa00aaaaaaaaaaaafafa222222222222aaaa00ff000000ff00000000ffff0000fafa0000aaaa0000aaaafcfcfcfcfcfcfcfcf800f800f800f800eeeeeeeeeeeeeeeeaf00af00af00af00777777007777770022222222222222220700070007000700fffff0f0ffff00005555000055550000fffff000fffff000fff0fff0f0f0f0f0f500f500f500f5007777770077770000000000000f000f00ffffffff0000f0f0ffff0700ffff0700fafafafa00000000aaaaaaaafafafafa70707070707070700f0f0a0a0f0f0a0afaf0faf0faf0faf0ffffffff88888888ffffffff0f000f00f5f5f5f5f5f5f0f0a0aaa0aaa0aaa0aafaaafaaafaaafaaaf5f5f5f5f0f0f0f0ffff5500ffff5500ffaaffaaffaaffaa880088008800880000000000fffff0f0a0a0a0a0a0a0a0a0555555555050505000000000fafafafaff00f000ff00f000fafafafafafa0000aaaaaaaaaaaa000072727272727272725555550055555500ffffffff05000500cccc8888cccc88880000fafa0000fafafafafafafafaf0f00f0f0f0f00000000ffff0000fffff0f0ffffff00fffff000f0f0f0f0f0f00000000000000000ff0000000f0000000f00000000000000f0f0fffffafaffff0000880088008800ff000f0f0f0f0a0a0a0aafaaafaaafaaafaaf0f0fffff0f0f0f0fffffafafffffafa0000f0f00000f0f0ffff0500ffff0500555550505555505005000500050005000f0f0f000f0f0f0000000000f0f0f0f088cc88cc88cc88ccffffffffaaaaaaaa00000000ff00ff00f5f0f5f0f5f0f5f0f8f8f8f8f8f8f8f8fa00fa00fa00fa00ff00ff00f000f000c8c8c8c8c8c8c8c8ffff0f00ffff0f0055555555555500000f0f0f0f0f0f00000000ffff0000f0f0f000f000f000f000ff00ff0000000000aa00aa00aa00aa000000ff000000ff00ff00ff00ff000000cccccccccccc0000ffffff00ffffff00fffffffffffff0f05500550055005500ffffaaaaffffaaaa0000ffff000000005050505050505050cc00cc00cc00cc0077777777777700007700770077007700ffffff00ffff0000ff00ff00ff00f0000a0a0a0a0a0a0a0afffffffff0f0f0f00f000f000f000f00fffff0f0fffff0f08888888888888888fafafafafafafafaffffffffffff0000ffffffff00000000ccccccccccccccccffff0000ffff0000f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaff00ff00ff00ff00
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
def s0_d_2 := dS 99 [0xe1deae134be423713f4231d2f4234f43f2348a84348d1231a9239d2f1231053f231233f4314b0e314743f314a0e308d0d23]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s0_P 0 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 15 = s0_d_2.length := by decide +kernel
def s0_d_3 := dS 78 [0xeae1424e1d1424142f0d41b5e424a81424481424142740c142425d1424a0d142414d0d24081424]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 15) (nx := s0_x_2) (dH s0_P 0 18 [0x2ddddd1ddddddddd0d]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 12 = s0_d_3.length := by decide +kernel
def s0_d_4 := dS 4 [0x1423]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 12) (nx := s0_x_3) (dH s0_P 0 12 [0xdddddddddddd]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 3327647950551526958
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,32]
def s1_QM : List Nat := [1,16,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 := dS 4 [0x1423]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s1_P 0 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 10272304543006887566
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,128]
def s2_QM : List Nat := [1,16,32,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 := dS 4 [0x1423]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s2_P 0 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 12442509728149187756
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,128]
def s3_QM : List Nat := [1,2,16,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 := dS 4 [0x1423]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s3_P 0 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 119347211219239336
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (1085102592571150095,5,[0,1,3],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(1085102592571150095,5,[0,1,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,5,7,8],[0,1,2,4,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,32,128,256]
def s4_QM : List Nat := [1,2,4,16,64,512,1024,2048,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 4095 4 12 4096 68736258049 281474976710655 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_5 := dS 5 [0x14204]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s4_P 1 1 [0xdee]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 193094780416033454
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
def s5_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5,7,9],[0,4,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32,128,512]
def s5_QM : List Nat := [1,16,64,256,1024,2048,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_4 := dS 5 [0x14204]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s5_P 1 1 [0xe]) s5_cfg (LevelN_nil true s5_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 1781200831592798392
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,16,32,128,2048,4096]
def s6_QM : List Nat := [1,2,4,64,256,512,1024,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_5 := dS 5 [0x14204]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s6_P 1 1 [0xcee]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 1799778463527868666
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,4,5,6,7,11,12],[0,2,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,16,32,64,128,2048,4096]
def s7_QM : List Nat := [1,4,256,512,1024,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_5 := dS 5 [0x14204]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s7_P 1 1 [0xaee]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 1800904380614842622
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (3689348814741910323,3,[2,0,3],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (6148914691236517205,3,[2,1,3],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false),(1085102592571150095,4,[0,1,3],false),(3689348814741910323,3,[2,0,3],false),(6148914691236517205,3,[2,1,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_3
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(1,0,1),(0,0,1)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,4,5,6,7,11,12],[0,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,16,32,64,128,2048,4096]
def s8_QM : List Nat := [1,256,512,1024,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 13 13 127 9 7 128 72624976668147841 9223372036854775807 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[3,2,1,0,5,8,10,15,9,11,14,16,18,19,6,7],[12,17,4,13,20,21,25,28,29,32]]
def s8_d_2 := dS 26 [0x4876df0d3e1d76d73d0d963f03]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s8_P 13 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 3 = s8_d_2.length := by decide +kernel
def s8_d_3 := dS 105 [0xc1d1b0e04d84a0e04142773f4e1d176d24176d2f0d448476d2448d0df0d04476d274e1dd0d7040876dd0d249e2fd0d204d0d2d904]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 3) (nx := s8_x_2) (dH s8_P 13 6 [0xa0ed0add]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 12 = s8_d_3.length := by decide +kernel
def s8_d_4 := dS 185 [0x1e23f42054be142054814f0d0514643f20548d14205e1d1470525d12f0d0514b0e04142b0e05a0d4270514a0e04142a0e051476d241476dd0d251ae14205142873f05e1d1d0d2051d0d2f0d05484d0d2054d0d270508d0d204142d905]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 12) (nx := s8_x_3) (dH s8_P 13 45 [0x12a101a02d0e12d0e0baaa3a7a373dd1a0d002add0d11d6ad6a009ad0d]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 22 = s8_d_4.length := by decide +kernel
def s8_d_5 := dS 60 [0xe1d14205142f0d05481420514270525d14205a0d1420514d0d2050814205]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 22) (nx := s8_x_4) (dH s8_P 13 162 [0x9921122ea12a933120e101d03e611660e2122d03a0fa2da7a2d8821e01a83302010d0e03e500d13a1d2550e2022ca75a11d10115a3312211dd1e1414a00d10e04a3302200dd0040e02e4d4d2dd244dd0044dd0e100a10e0d108a33020d110e0]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
theorem s8_n_5 : 8 = s8_d_5.length := by decide +kernel
def s8_d_6 := dS 5 [0x14204]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 8) (nx := s8_x_5) (dH s8_P 13 16 [0x5e32dd21e32dd2dddd]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 7 := lowSearch s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 3093457196460944110
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,32,64,128,512,2048,8192]
def s9_QM : List Nat := [1,16,256,1024,4096,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 := dS 5 [0x14204]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s9_P 0 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 3381691970726276846
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s10_QM : List Nat := [1,16,256,4096,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_3 := dS 5 [0x14204]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s10_P 1 1 [0x0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 9845019008500271264
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [32,128,2048,32768]
def s11_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 4095 4 12 4096 68736258049 281474976710655 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 := dS 5 [0x14204]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s11_P 0 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 9870352142957185274
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s12_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 := dS 5 [0x14204]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s12_P 0 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 12154837912427341998
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,5,7,11,13,15],[0,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,32,128,2048,8192,32768]
def s13_QM : List Nat := [1,16,64,256,512,1024,4096,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,15]]
def s13_d_3 := dS 105 [0xb8ec1d1242c2f140414673f0414e9041a12041f5e20414a9d041eee20411fe2048ad14241476d241ae1404781424142c6e414d904]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s13_P 1 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 15 = s13_d_3.length := by decide +kernel
def s13_d_4 := dS 91 [0xc1d14205b8e1420514205ed51984205d814205dcd1420514203c5391420525d14205a0d1420514d0d2050814205]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 15) (nx := s13_x_3) (dH s13_P 1 22 [0x1dd00d0ddd0dddddd0dd0d]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 12 = s13_d_4.length := by decide +kernel
def s13_d_5 := dS 5 [0x14204]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 12) (nx := s13_x_4) (dH s13_P 1 18 [0x3e0dddd3e0dddd1e0dddd]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 12298392341016521388
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s14_B s3_B s3_L (by decide +kernel)
def s14_Z : List SliceD := [(71777214294589695,3,[0,1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,32,128,512,2048,8192,32768]
def s14_QM : List Nat := [1,2,16,64,256,1024,4096,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 := dS 5 [0x14204]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s14_P 1 1 [0x0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 12465591028432153854
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s15_B s3_B s3_L (by decide +kernel)
def s15_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(6148914691236517205,3,[1,2,3],false),(18374966859414961920,3,[0,1,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,4,5,6,7,10,11,13,15],[0,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,16,32,64,128,1024,2048,8192,32768]
def s15_QM : List Nat := [1,256,512,4096,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 3 3 31 11 5 32 1162219258676257 36028797018963967 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,2,1,3,4,6,7,8]]
def s15_d_2 := dS 14 [0xaaf0d031c9f0d3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s15_P 3 0 []) s15_cfg (LevelN_nil true s15_T 1) rfl rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
theorem s15_n_2 : 2 = s15_d_2.length := by decide +kernel
def s15_d_3 := dS 59 [0xaa420412573f04281f0d04159f0d04a81f0d041a43f204142c9417f0d04]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 2) (nx := s15_x_2) (dH s15_P 3 4 [0x4d3d]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 8 = s15_d_3.length := by decide +kernel
def s15_d_4 := dS 41 [0x2814205145920512f0d04d814205a814205142705]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 8) (nx := s15_x_3) (dH s15_P 3 19 [0x72d60ddd00531d0d1dd]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 6 = s15_d_4.length := by decide +kernel
def s15_d_5 := dS 5 [0x14204]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 6) (nx := s15_x_4) (dH s15_P 3 18 [0xd11d4e0d00d112d2d22e]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 17213583384201326306
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (71777214294589695,3,[2,0,1],false) := mkSlice (w := 0) s16_B s3_B s3_L (by decide +kernel)
def s16_Z : List SliceD := [(71777214294589695,3,[2,0,1],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768]
def s16_QM : List Nat := [1,4,8,16,256,4096]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 := dS 5 [0x14204]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s16_P 1 1 [0x0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 119624288149503400
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (1085102592571150095,6,[1,0,3,4],false) := mkSlice (w := 0) s17_B s6_B s6_L (by decide +kernel)
def s17_Z : List SliceD := [(1085102592571150095,6,[1,0,3,4],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,5,7,8,10,11,12,13,14,15,19,21,23,24],[0,1,2,4,6,9,16,17,18,20,22,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,32,128,256,1024,2048,4096,8192,16384,32768,524288,2097152,8388608,16777216]
def s17_QM : List Nat := [1,2,4,16,64,512,65536,131072,262144,1048576,4194304,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_6 := dS 6 [0x142035]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s17_P 1 1 [0x1fee]) s17_cfg (LevelN_nil true s17_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 119626512942563246
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (1085102592571150095,7,[0,1,3,4],false) := mkSlice (w := 0) s18_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s18_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s18_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (6148914691236517205,5,[3,1,2,4],false) := mkSlice (w := 0) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (1085086035472220160,5,[0,1,3],false) := mkSlice (w := 16) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SliceProp true s18_R s18_T (3689292520605548544,5,[0,2,3],false) := mkSlice (w := 16) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SliceProp true s18_R s18_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_8 : SliceProp true s18_R s18_T (361700864190383365,3,[3,1,4],false) := mkSlice (w := 0) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_9 : SliceProp true s18_R s18_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_10 : SliceProp true s18_R s18_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s18_B s1_B s1_L (by decide +kernel)
def s18_Z : List SliceD := [(1085102592571150095,7,[0,1,3,4],false),(71777214294589695,6,[0,1,2,4],false),(3689348814741910323,6,[0,2,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(6148914691236517205,5,[3,1,2,4],false),(1085086035472220160,5,[0,1,3],false),(3689292520605548544,5,[0,2,3],false),(4222189076152335,4,[0,1,4],false),(361700864190383365,3,[3,1,4],false),(3472328296227680304,3,[0,3,4],false),(13889313184910721216,3,[0,3,4],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_10
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(0,[(1,0,1)]),(1,[(1,0,1)]),(0,[(2,0,1)]),(2,[(1,0,2)]),(0,[(1,0,2)]),(3,[(1,0,3)]),(6,[(1,0,2)]),(0,[(2,0,2)]),(2,[(2,0,2)]),(3,[(2,0,3)]),(6,[(2,0,2)]),(1,[(3,0,3)]),(0,[(1,1,2)]),(0,[(1,0,1),(1,0,2)]),(2,[(0,0,2)]),(0,[(2,0,2),(1,0,1)]),(1,[(3,0,1)]),(0,[(1,0,2),(2,0,1)]),(1,[(0,0,1)]),(0,[(1,0,2),(0,0,3)]),(1,[(2,0,3)]),(0,[(1,0,2),(3,0,3)]),(0,[(3,2,3),(1,0,2)]),(5,[(1,0,2)]),(1,[(0,0,3)]),(1,[(1,0,3)]),(5,[(2,0,2)]),(3,[(0,0,3)]),(3,[(3,0,3)]),(6,[(3,0,2)]),(5,[(3,0,2)]),(3,[(3,0,3),(2,0,3)]),(5,[(1,0,2),(3,1,3)]),(1,[(3,0,3),(1,1,4)]),(1,[(3,0,3),(1,2,4)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,5,7,8,9,10,11,12,13,14,15,19,21,23,24],[0,4,6,16,17,18,20,22,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,32,128,256,512,1024,2048,4096,8192,16384,32768,524288,2097152,8388608,16777216]
def s18_QM : List Nat := [1,16,64,65536,131072,262144,1048576,4194304,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 46 46 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[6,4,17,5,10,1,21,15,37,12,34,40,11,18,23,13],[0,22,27,14,16,7,8,9,29,41,65,24,26,28,30,32],[33,36,46,48,50,2,47,49,54,62,70,3,20,35,42,53],[55,56,61,19,25,31,38,39,43,44,45,51,57,59,60,68],[74,77]]
def s18_d_4 := dS 62 [0x23f420351499db8d351abd2b8d351499d01ad521d4262f3c3521d6fe23c35]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s18_P 46 0 []) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 6 = s18_d_4.length := by decide +kernel
def s18_d_5 := dS 367 [0x21d14262f03621d16fe2036e5d55e4203621d1499d03621d1abd2036a8e59d42036d3e12f0d03670d1499d03670d1abd2036e5d142b8d361499d035e5d1499d0361abd2035e5d1abd2036e5d59d420361499d03c361abd203c36e5d14201ad621d1421ad3c621d55e423c3621d59d423c3614203c572f65ae1403c3670d4201ad3c670d42b8d3c3670d14201ad6142b8d3c3612f0d0372f368ad12f0d0361420572f55ae140358ad4d0d23c3693ed0d203c368ad1423c36]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 6) (nx := s18_x_4) (dH s18_P 46 46 [0xcb8b01fed400feabfcdb0abdb4c449bd3da0e4dec404c00a9b0d2dd4da0034ca1e40eda0]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 34 = s18_d_5.length := by decide +kernel
def s18_d_6 := dS 371 [0x21d55e142037e5d21d142037159d4203621d159d42037a8e21d142037d3e142036d3e14205ed37123f14205ed37e5d70d1420371420b8d3670d1420b8d371420093f36dcd70d420361420883f36141fe2036e5d142036e5d14203c3714201ad3614201ad3c3721d1423c3693e14203693e14203c3714203c672f3770d4203c3670d14203c37edd4203c36a0d4203c361420372f368ad1420368ad14d0d20371420672f361d0d205ed36dcd4d0d20364d0d203c3614d0d203c37]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 34) (nx := s18_x_5) (dH s18_P 46 450 [0x4fe0efad0d07fe11ad0b3c88d0d1fafa4e1ababa4433e1a7b7b0b21a1a03fe10b06fe1d7a220e1ad8a8a3e1a0e8ababa44caca0e8a2e418a8a0e48a4a48a8a7a0ceb3d0ddc53e60c23e83e62e87a7a5c666c50c7a3e2111e0a1e20a0a3e188115588660e21cc0e10e7a6e83e6885e11e61e91e40e60e45e10e0afb6d1e0ad4d31e2d2d07bd2fb05c7d2d7b2fb3c216e0a3e20a0aeb250e2d228c127c510e2d6b6b22556b6b22551e211dd10e20e4242e2114e4eaea0e24cbeaea12d08bd7428a0e2d22115b5b111e20e7ad55b5b220d0e10e255d1e2114b4b21bc150e14b4b1e210e63b3b22ea1553b3b213e20e4340eca4e2d5e12e6d98b1e6443443660e90e60e49b510e62e2d2449d1e4344222e48a1e044005111e453e41990066552b2b66992b2b1191ac100e1221122501e9d991b1b22d0e9a991b1b1150e9ad5400e1]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_x_6 := toC16 s18_d_6
theorem s18_n_6 : 35 = s18_d_6.length := by decide +kernel
def s18_d_7 := dS 71 [0x21d14203614205ed3670d142036edd142036dcd14203614203c36a0d14203614d0d2036]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := levelStep_fast (nl := 35) (nx := s18_x_6) (dH s18_P 46 292 [0x1e0556e35e07e30e58c551e31e0559e35e01d0bddd1dce0de4a3e01e53e01e4a3e0dd14ab41d0e5baba44ba0e0db009e35e08e3117a05fe102fe7c11e30e01e17a7a0bddd7a7a5e38e09e35e03e311e02e16c3e12e01150e1d0e15e38e01e55e3a62c2c9c1e53e3ad2e153e11e3a2e19b11d0e100e17112e3a0e100e1d3e1dd1eaaddd2e50e1de72aaaa9add9a9aabd9a9a1e53e7ddaaaad12e511e52e719aeb1cb8b11e05e5a5e03e5a4e1d3e100e18e050e1d0e12e5a0e102e11e05e2a5e099ddd4995e2a6e0d003e2a13e09d1dd12a4412e011e0]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_x_7 := toC16 s18_d_7
theorem s18_n_7 : 8 = s18_d_7.length := by decide +kernel
def s18_d_8 := dS 6 [0x142035]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_8 : LevelN true s18_T 8 s18_d_8 := levelStep_fast (nl := 8) (nx := s18_x_7) (dH s18_P 46 28 [0xd0055e6a1e05bbd53e6ad1c1cd5dd51e6abbddbb]) s18_cfg s18_l_7 s18_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 9 := lowSearch s18_B s18_l_8 (by decide +kernel)

def s19_T : Nat := 192157996508950190
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,19,27),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s19_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s19_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (14757395258967641292,4,[4,3,2,0],true) := mkSlice (w := 2) s19_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (1080880403494997760,3,[0,1,4],false) := mkSlice (w := 8) s19_B s1_B s1_L (by decide +kernel)
def s19_Z : List SliceD := [(18374966859414961920,5,[0,1,2,4],false),(1085102592571150095,4,[0,1,3,4],false),(14757395258967641292,4,[4,3,2,0],true),(1080880403494997760,3,[0,1,4],false)]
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
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,5,7,9,10,11,13,15,17,19,21,23,25],[0,4,6,8,12,14,16,18,20,22,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,32,128,512,1024,2048,8192,32768,131072,524288,2097152,8388608,33554432]
def s19_QM : List Nat := [1,16,64,256,4096,16384,65536,262144,1048576,4194304,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 4 4 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[3,0,2,1,6,7,8,9,4,5,11,12,13,21,22,23],[24,25,27,29,30,32]]
def s19_d_3 := dS 49 [0x14962f42d4e1d14d142d41f0d42d1841436e42d4e4e1242d4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s19_P 4 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 5 = s19_d_3.length := by decide +kernel
def s19_d_4 := dS 266 [0xaa2f1423514d14242d5142db3514242d185d7e14242d5142a73f351fee4242d514962f035e1d1242d35e1d14d103512f0d42d351f0d0318570d14242d575e142351436e035e4e12035142b62f351432d0351d33f2035142c62f3514242dc85e1d3912353912f0d355e2f14235813f1423548e1d1035142c93517f0d0351333f423514d9035]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 5) (nx := s19_x_3) (dH s19_P 4 14 [0x546d5d4d098dd]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 30 = s19_d_4.length := by decide +kernel
def s19_d_5 := dS 142 [0x14242d3514d14203614203186d7e1420361fee42036e1d12035e1d14203612f0d03570d14203601d14203614203c86edd142036391423548142036142703625d14203608142036]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 30) (nx := s19_x_4) (dH s19_P 4 78 [0xbaaa9a8a7a5a3a2ad7d6a0dd4add0d0d0dd1e01a600e20d1e20d2000a04dd00dd2d00dd21dd17dddd11d1ddd10d]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
theorem s19_n_5 : 17 = s19_d_5.length := by decide +kernel
def s19_d_6 := dS 6 [0x142035]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 17) (nx := s19_x_5) (dH s19_P 4 37 [0x1e1d1d0d2e02d2d1e13ddd23dddd1e1d13dd3d22d]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 7 := lowSearch s19_B s19_l_6 (by decide +kernel)

def s20_T : Nat := 1781451812301765884
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,0,4),(3,21,29),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (18374966859414961920,6,[1,0,2,4],false) := mkSlice (w := 8) s20_B s7_B s7_L (by decide +kernel)
def s20_Z : List SliceD := [(18374966859414961920,6,[1,0,2,4],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,4,5,6,7,10,11,12,13,14,15,19,20,21,23,27,28],[0,1,8,9,16,17,18,22,24,25,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,8,16,32,64,128,1024,2048,4096,8192,16384,32768,524288,1048576,2097152,8388608,134217728,268435456]
def s20_QM : List Nat := [1,2,256,512,65536,131072,262144,4194304,16777216,33554432,67108864,536870912,1073741824,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_6 := dS 6 [0x142035]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s20_P 1 1 [0x20ee]) s20_cfg (LevelN_nil true s20_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T : Nat := 1781454019914956542
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,21,29),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (18374966859414961920,7,[0,1,2,4],false) := mkSlice (w := 8) s21_B s8_B s8_L (by decide +kernel)
def s21_Z : List SliceD := [(18374966859414961920,7,[0,1,2,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,19,20,21,23,27,28],[0,8,16,17,18,22,24,25,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,524288,1048576,2097152,8388608,134217728,268435456]
def s21_QM : List Nat := [1,256,65536,131072,262144,4194304,16777216,33554432,67108864,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_7 := dS 6 [0x142035]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 0) (nx := []) (dH s21_P 1 1 [0x1eee]) s21_cfg (LevelN_nil true s21_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 8 := lowSearch s21_B s21_l_7 (by decide +kernel)

def s22_T : Nat := 9259558658897907594
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (281470681808895,4,[0,1,3,2],false) := mkSlice (w := 0) s22_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (47851476196393130,3,[4,2,1],true) := mkSlice (w := 1) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (14699973487531969536,3,[4,2,0],true) := mkSlice (w := 10) s22_B s1_B s1_L (by decide +kernel)
def s22_Z : List SliceD := [(281470681808895,4,[0,1,3,2],false),(47851476196393130,3,[4,2,1],true),(14699973487531969536,3,[4,2,0],true)]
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
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,7,8,9,10,11,15,23,31],[0,2,4,5,6,12,13,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,128,256,512,1024,2048,32768,8388608,2147483648]
def s22_QM : List Nat := [1,4,16,32,64,4096,8192,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 3 3 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[1,0,2,3]]
def s22_d_3 := dS 8 [0x1b5e0184]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s22_P 3 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 1 = s22_d_3.length := by decide +kernel
def s22_d_4 := dS 15 [0x14201851b5e2035]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 1) (nx := s22_x_3) (dH s22_P 3 2 [0x3d]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 2 = s22_d_4.length := by decide +kernel
def s22_d_5 := dS 6 [0x142035]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 2) (nx := s22_x_4) (dH s22_P 3 9 [0xe1d022d1e0]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 17213583504460410622
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (71777214294589695,6,[2,0,1,4],false) := mkSlice (w := 0) s23_B s15_B s15_L (by decide +kernel)
def s23_Z : List SliceD := [(71777214294589695,6,[2,0,1,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13,14,15,17,21,22,23,25,26,27,29,30,31],[0,8,12,16,18,19,20,24,28])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192,16384,32768,131072,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s23_QM : List Nat := [1,256,4096,65536,262144,524288,1048576,16777216,268435456]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 511 23 9 512 (ofL [18049651735527937,144397213884223496,2256206466940992,262657]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_6 := dS 6 [0x142035]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s23_P 1 1 [0x1eee]) s23_cfg (LevelN_nil true s23_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def stop_T : Nat := 8285060905972665082
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,25,27),(2,0,4),(3,4,12),(4,11,27),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (14757395258967641292,9,[2,5,4,0,3],false) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (281470681808895,8,[5,2,0,1,3],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (4294967295,7,[4,2,0,1,3],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (1085102592571150095,7,[0,5,4,1,3],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (3689348814741910323,7,[0,2,5,4,3],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18374966859414961920,7,[2,5,4,0,1],false) := mkSlice (w := 8) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (225176545447116,7,[5,2,0,3],false) := mkSlice (w := 2) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (18446744069414584320,6,[3,1,0,4,2],true) := mkSlice (w := 32) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (4278255360,6,[4,2,0,1],false) := mkSlice (w := 8) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (56294136361779,6,[5,0,2,3],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (280375465148160,6,[5,2,0,1],false) := mkSlice (w := 8) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (1229782938247303441,6,[2,5,4,3],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (4919131752989213764,6,[2,5,4,3],false) := mkSlice (w := 2) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (14699973487531969536,6,[2,5,4,0],false) := mkSlice (w := 10) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (868082074056920076,5,[0,5,4,3],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (3422604288,5,[2,4,0],false) := mkSlice (w := 10) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (224300372118528,5,[2,5,0],false) := mkSlice (w := 10) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (16557098929935,4,[0,5,1,3],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (187647121205930,4,[3,1,2,5],true) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (1085102592318504960,4,[3,1,4,0],true) := mkSlice (w := 32) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (3674993371882992384,4,[0,2,4,5],false) := mkSlice (w := 8) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (12249977906276641280,4,[1,2,4,5],true) := mkSlice (w := 9) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (18446462598732840960,4,[2,0,1,3],false) := mkSlice (w := 48) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (18764712120593,4,[5,2,3],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (75058848482372,4,[5,2,3],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (13107,3,[0,2,3],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (52428,3,[0,2,3],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (855651072,3,[4,0,2],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (2852170240,3,[1,2,4],true) := mkSlice (w := 9) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (3435921408,3,[2,0,3],false) := mkSlice (w := 18) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (4278190080,3,[2,0,1],false) := mkSlice (w := 24) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (13245679143948,3,[0,5,3],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (56075093029632,3,[5,0,2],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (186916976765440,3,[1,2,5],true) := mkSlice (w := 9) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (280375465082880,3,[2,0,1],false) := mkSlice (w := 40) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (14757170078986272768,3,[2,0,3],false) := mkSlice (w := 50) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (18374686479671623680,3,[2,0,1],false) := mkSlice (w := 56) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (3435973836,6,[2,4,0,3],false) := mkSlice (w := 2) stop_B s7_B s7_L (by decide +kernel)
def stop_Z : List SliceD := [(14757395258967641292,9,[2,5,4,0,3],false),(281470681808895,8,[5,2,0,1,3],false),(4294967295,7,[4,2,0,1,3],false),(1085102592571150095,7,[0,5,4,1,3],false),(3689348814741910323,7,[0,2,5,4,3],false),(18374966859414961920,7,[2,5,4,0,1],false),(225176545447116,7,[5,2,0,3],false),(18446744069414584320,6,[3,1,0,4,2],true),(4278255360,6,[4,2,0,1],false),(56294136361779,6,[5,0,2,3],false),(280375465148160,6,[5,2,0,1],false),(1229782938247303441,6,[2,5,4,3],false),(4919131752989213764,6,[2,5,4,3],false),(14699973487531969536,6,[2,5,4,0],false),(868082074056920076,5,[0,5,4,3],false),(3422604288,5,[2,4,0],false),(224300372118528,5,[2,5,0],false),(16557098929935,4,[0,5,1,3],false),(187647121205930,4,[3,1,2,5],true),(1085102592318504960,4,[3,1,4,0],true),(3674993371882992384,4,[0,2,4,5],false),(12249977906276641280,4,[1,2,4,5],true),(18446462598732840960,4,[2,0,1,3],false),(18764712120593,4,[5,2,3],false),(75058848482372,4,[5,2,3],false),(13107,3,[0,2,3],false),(52428,3,[0,2,3],false),(855651072,3,[4,0,2],false),(2852170240,3,[1,2,4],true),(3435921408,3,[2,0,3],false),(4278190080,3,[2,0,1],false),(13245679143948,3,[0,5,3],false),(56075093029632,3,[5,0,2],false),(186916976765440,3,[1,2,5],true),(280375465082880,3,[2,0,1],false),(14757170078986272768,3,[2,0,3],false),(18374686479671623680,3,[2,0,1],false),(3435973836,6,[2,4,0,3],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(0,[(1,0,3)]),(1,[(1,1,2)]),(0,[(2,0,3)]),(1,[(2,1,2)]),(0,[(3,3,4)]),(0,[(1,1,3)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(0,[(0,0,4)]),(0,[(3,0,4)]),(1,[(0,0,1)]),(0,[(1,0,1)]),(1,[(1,0,1)]),(0,[(2,0,1)]),(1,[(3,0,1)]),(1,[(2,0,1)]),(3,[(0,0,3)]),(7,[(0,1,2)]),(1,[(0,2,3),(1,1,2)]),(9,[(1,1,2)]),(4,[(0,1,4)]),(9,[(0,2,3)]),(11,[(0,0,3)]),(11,[(1,0,3)]),(4,[(3,1,4)]),(11,[(3,0,3)]),(9,[(3,2,3)]),(11,[(0,0,1)]),(4,[(1,1,2)]),(9,[(1,0,2)]),(11,[(1,0,1)]),(4,[(2,1,2)]),(9,[(3,0,2)]),(11,[(2,0,1)]),(11,[(3,0,1)]),(11,[(0,1,3)]),(11,[(1,1,3)]),(9,[(3,0,3)]),(11,[(3,1,3)]),(11,[(2,1,3)]),(8,[(0,1,2)]),(10,[(0,1,2)]),(3,[(1,2,4)]),(3,[(3,2,4)]),(3,[(0,1,4)]),(3,[(2,1,4)]),(3,[(1,1,2)]),(3,[(2,1,2)]),(0,[(1,0,3),(3,3,4)]),(3,[(0,0,4)]),(3,[(3,0,4)]),(3,[(0,3,4)]),(0,[(0,0,4),(1,0,3)]),(0,[(1,0,3),(3,0,4)]),(0,[(1,0,3),(1,0,4)]),(0,[(3,0,4),(3,3,5)]),(0,[(1,0,3),(1,0,2)]),(0,[(2,0,2),(1,0,3)]),(0,[(1,0,3),(1,0,1)]),(1,[(1,1,2),(1,0,1)]),(7,[(1,2,4)]),(0,[(2,0,1),(1,0,3)]),(1,[(3,0,1),(1,1,2)]),(0,[(3,0,1),(1,0,3)]),(0,[(1,0,3),(0,4,5)]),(0,[(1,0,3),(1,4,5)]),(3,[(1,0,4)]),(0,[(1,0,3),(3,4,5)]),(3,[(2,0,4)]),(5,[(3,0,3)]),(0,[(1,0,3),(2,4,5)]),(3,[(1,0,2)]),(0,[(1,0,3),(1,2,5)]),(3,[(2,0,2)]),(0,[(1,0,3),(3,2,5)]),(0,[(1,0,3),(0,1,5)]),(3,[(0,0,1)]),(0,[(1,0,3),(1,1,5)]),(0,[(1,0,3),(3,1,5)]),(0,[(1,0,3),(2,1,5)]),(3,[(3,0,1)]),(0,[(1,0,3),(0,1,4)]),(0,[(1,0,3),(1,1,4)]),(0,[(3,1,4),(1,0,3)]),(0,[(2,1,4),(1,0,3)]),(0,[(1,0,3),(1,1,2)]),(0,[(2,1,2),(1,0,3)]),(8,[(3,1,2)]),(10,[(3,1,2)]),(0,[(3,0,3),(3,0,4)]),(0,[(3,0,3),(1,0,1)]),(6,[(2,1,2)]),(0,[(3,0,4),(2,0,3)]),(0,[(2,0,3),(1,0,1)]),(1,[(2,1,2),(1,0,1)]),(0,[(3,3,4),(1,0,5)]),(0,[(3,3,4),(2,0,5)]),(11,[(2,0,3)]),(0,[(1,2,3),(1,1,5)]),(0,[(1,1,3),(0,0,5)]),(0,[(1,1,3),(3,0,5)]),(1,[(1,0,2),(3,1,5)]),(0,[(1,1,3),(1,1,2)]),(0,[(1,1,3),(3,2,5)]),(0,[(3,0,4),(0,3,5)]),(0,[(3,0,4),(1,3,5)]),(0,[(3,0,4),(2,3,5)]),(6,[(1,0,1)]),(6,[(3,0,1)]),(6,[(1,1,2)]),(0,[(1,0,1),(0,3,5)]),(0,[(1,0,1),(3,3,5)]),(8,[(0,0,2)]),(0,[(1,1,2),(3,3,5)]),(8,[(0,0,1)]),(0,[(1,1,2),(3,0,5)]),(8,[(2,0,1)]),(10,[(0,0,2)]),(0,[(1,1,2),(1,3,5)]),(0,[(1,1,2),(0,0,5)]),(10,[(0,0,1)]),(10,[(2,0,1)]),(0,[(3,3,4),(0,0,5)]),(0,[(3,3,4),(3,0,5)]),(3,[(0,0,3),(0,4,5)]),(3,[(0,0,3),(2,4,5)]),(8,[(3,1,2),(0,2,3)]),(10,[(3,1,2),(0,2,3)]),(7,[(0,1,2),(1,2,4)]),(13,[(2,0,3)]),(37,[(2,0,2)]),(9,[(0,2,3),(1,1,2)]),(9,[(3,2,3),(1,1,2)]),(1,[(0,2,3),(1,1,2),(1,0,1)]),(9,[(1,1,2),(1,0,2)]),(9,[(3,0,2),(1,1,2)]),(0,[(3,1,4),(2,0,3)]),(3,[(0,0,3),(1,1,2)]),(3,[(2,1,2),(0,0,3)]),(13,[(3,0,3)]),(13,[(0,0,3)]),(37,[(0,0,2)]),(37,[(3,0,2)]),(15,[(2,1,2)]),(16,[(2,1,2)]),(3,[(1,2,4),(1,1,2)]),(3,[(3,2,4),(2,1,2)]),(3,[(3,0,4),(2,3,5)]),(3,[(3,0,4),(0,3,4)]),(0,[(3,3,4),(1,0,3),(1,1,2)]),(13,[(1,0,3)]),(16,[(1,0,2)]),(15,[(1,0,2)]),(0,[(3,0,4),(1,0,3),(0,4,6)]),(0,[(3,0,4),(2,3,5),(1,0,3)]),(6,[(1,1,2),(1,0,1)]),(6,[(3,0,1),(1,1,2)]),(0,[(1,0,1),(0,3,5),(1,0,3)]),(0,[(1,0,3),(3,1,5),(1,0,1)]),(11,[(3,0,3),(1,2,4)]),(11,[(3,0,3),(1,1,4)]),(3,[(1,0,2),(1,1,2)]),(3,[(2,0,2),(2,1,2)]),(0,[(1,0,3),(1,1,2),(3,3,6)]),(12,[(3,0,3)]),(12,[(1,0,1)]),(16,[(2,0,2)]),(3,[(3,2,4),(0,3,4)]),(3,[(0,3,4),(1,1,2)]),(6,[(2,1,2),(1,0,1)]),(15,[(2,0,2)]),(0,[(1,1,2),(3,3,4),(1,0,6)]),(0,[(2,1,2),(3,3,4),(1,0,6)]),(3,[(3,0,4),(1,2,5)]),(6,[(3,2,3),(1,1,4)]),(15,[(3,0,2)]),(15,[(0,0,2)]),(0,[(1,2,3),(1,1,2),(3,0,6)]),(0,[(1,2,3),(1,1,2),(3,3,6)]),(0,[(1,2,3),(1,1,2),(0,0,6)]),(6,[(1,0,2)]),(3,[(1,0,4),(0,3,4)]),(15,[(1,0,1)]),(15,[(2,0,1)]),(11,[(1,0,1),(0,3,4)]),(3,[(0,3,4),(0,1,4)]),(15,[(3,0,1)]),(16,[(0,0,1)]),(16,[(1,0,1)]),(16,[(2,0,1)]),(16,[(3,0,1)]),(0,[(3,0,4),(3,3,5),(1,2,6)]),(0,[(3,0,4),(3,3,5),(1,1,6)]),(0,[(1,0,2),(1,1,2),(3,3,6)]),(0,[(1,0,2),(1,1,2),(0,0,6)]),(0,[(1,0,2),(1,1,2),(3,0,6)]),(6,[(2,0,2),(1,1,4)]),(15,[(3,1,2)]),(8,[(0,0,3),(0,0,1)]),(16,[(3,1,2)]),(0,[(3,3,4),(1,0,3),(0,4,6)]),(9,[(3,2,3),(1,0,4)]),(6,[(2,0,2),(1,1,2)]),(3,[(0,3,4),(1,2,4),(1,1,2)]),(12,[(3,0,3),(1,2,4)]),(12,[(3,0,3),(1,1,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,3,4,5,6,7,9,11,17,19,20,21,22,23,25,28,29,30,32,33,34,35,36,37,38,39,41,44,45,46,49,51,52,53,54,55,57,60,61,62],[0,2,8,10,12,13,14,15,16,18,24,26,27,31,40,42,43,47,48,50,56,58,59,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,8,16,32,64,128,512,2048,131072,524288,1048576,2097152,4194304,8388608,33554432,268435456,536870912,1073741824,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,2199023255552,17592186044416,35184372088832,70368744177664,562949953421312,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,144115188075855872,1152921504606846976,2305843009213693952,4611686018427387904]
def stop_QM : List Nat := [1,4,256,1024,4096,8192,16384,32768,65536,262144,16777216,67108864,134217728,2147483648,1099511627776,4398046511104,8796093022208,140737488355328,281474976710656,1125899906842624,72057594037927936,288230376151711744,576460752303423488,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 243 243 16777215 40 24 16777216 (ofL [281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[28,15,23,33,30,11,16,25,10,36,7,19,3,53,35,34],[124,9,62,83,188,6,67,24,56,59,14,144,54,17,189,128],[77,125,12,97,27,84,72,145,165,203,31,70,38,66,219,26],[71,60,87,163,78,181,158,32,88,22,43,63,146,29,52,73],[225,174,220,171,75,69,44,162,86,224,207,212,153,76,221,180],[107,64,58,108,81,164,142,132,182,47,148,175,95,150,149,80],[90,137,74,110,198,79,196,172,193,223,154,37,151,152,101,122],[184,134,117,226,49,103,85,114,93,96,82,138,233,205,206,41],[201,227,109,161,192,197,115,135,89,46,48,42,51,234,45,98],[167,92,215,228,111,140,178,229,139,156,179,202,176,0,123,155],[213,113,217,232,236,50,39,166,94,130,168,169,211,210,5,40],[129,240,243,245,252,102,119,160,231,246,118,247,251,291,349,1],[91,105,185,204,248,260,264,267,292,346,112,136,343,347,351,395],[439,445,451,874,133,183,250,253,276,281,294,344,348,379,429,430],[448,480,498,679,120,121,177,190,230,244,256,257,271,274,277,285],[286,293,295,331,332,342,345,364,365,377,398,431,446,452,460,481],[515,550,551,607,681,872,1388,8,258,259,296,330,337,352,356,358],[363,369,396,399,401,420,421,426,427,428,435,437,438,458,461,469],[486,505,506,552,601,617,636,654,718,723,814,873,875,880,1000,1890],[21,99,100,104,116,159,214,216,235,249]]
def stop_d_2 := dS 56 [0x44e2b63887b6e3fe2f758388761e37ce75833de7038870ad3fad72b3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (dH stop_P 243 0 []) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
theorem stop_n_2 : 8 = stop_d_2.length := by decide +kernel
def stop_d_3 := dS 436 [0x9ada82b648ce7583488120ad4881261e47ce125843aca1e843de12047cdca124dfd75864087762f584087b6e64f03f7586408761e6488758c5d40bd72b6444e58364087581cd46de75864fad75834887582b4e2e88758468d88758421d88758414d887584e8d88758430d75854ca7b1d5488758f84ca7f8e843aca764b0d75864eabdd704a4e7d3d54887588a4cfd7586488702b4ca768384a3d78d704a4e7da3848cdffd70468d67d758444e583548870b1d430d70e8488758184ca799640870ad6470d88758488758c847de7034fad122b4fad7b9342c72b64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 8) (nx := stop_x_2) (dH stop_P 243 27 [0x9cfeaffe81fe7ffe79fe8afefffe8afe81fe78fe9cfed7ffe7ffe78fedddd79fe79fe0cdaffed0ed]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 53 = stop_d_3.length := by decide +kernel
def stop_d_4_0 := dS 1341 [0x70b1e55889a706508758685530d70b1d55ca276855887050d35087a8df86508758f865882706858870f8e85ca27f8653a887065eab0d7065b0d706e85bdd2706530d2706564e70d3d55a4e27da550821e08a65087588a6588270da5882cb08a588708ae85cfd706e85403f270650870d8d65087022e656908719056908cb705ca703385887b903508702b65a3d087068530d706838578d706838569087068530d7033858cd0870da564e70da385ffd70da385690870da52c7a6d35508706810d50870da10d5b8087583567d087583568d087585508758c5d55dad7583550bd758355ab08583552c75835534d701865ded0870650b8870185887190185e3d887018588cb70185ca7018650de701865c2d8870185ca701855f9887018588749018538d0870650870b1d65087068e8530d70185534d701855eb887018588fc701850870dae85087581865d2d701865798870185887018e854b887018588701838528ca736528ca7355887099658859719350871960d65887060d65887060d55ab75836569ab7065ab75835505e70186570d0875865ab15836588175835ab15835508758c8658870c8e857de1203578758365ea44d703562d703e852a44d703578703b656978706562d7033857875835544d70186562d70186562d701855787b6d3385fad12b9352c122b652c7b936594d2c73552c732b55692f081205a92f081205,0xca12680a5881258c85ca124c65ca124c5513fe58365a8881583513fe58355488883d03548882583548ca2685548882068548ca2f86548bdd20654830d20654879880185087582b65e2e087586588087583568d087586508758c5d65dad7583650bd758365ab085836521d08758652c75836514d08758658870f4d3588758348875803588275835e8d8870e8588cfe7065ca703e858870b1e6508e88706588]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 53) (nx := stop_x_3) (dH stop_P 243 121 [0xd81feebeb9efed9ffe113fdddb3fe11afb3fedddb4fed111fdd78fed110f9dfeeb111fdd106fb2fedd10cf8bfed82fed2dfe2dfe8dfe10ef7afed10dfcffed9dfe10cf109f9dfe8bfed7afe8dfed10afd8cfed7afed7afe0c107fb1fed106f105f0e2d20cd0c0c8bfed78fecefe7afedd7afeb0fe0cdd0fffdd9dfe29dfed7afed20c82fed9cfedeb8afedd0ed20ed79feaffe78fed78fedd]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 := dS 1041 [0x5d8e145b6547e27d140547e14b5d051b2f14b5d68531d1286d0514286d585142e53f050b14e9d05d8e14e9d6514c9de9d65ea14e9d05a3d14b5d05fce74d01865d23f45b0655a7f2f20651982c52f6514216e585a8185d2b659ada858365a8140ad65a814581cd5a3da8182d059ada858355a81982b65abe475865147762f585147b6e6510e758365185d72b651470ad6520e7583655bd472b6588475835147581cd559d4758651bd7583659ee4758651be4706549e140e854b2f14065aee47065bbe470659b475865ea8bd4705a3d182d705a3d56d4705dbe4706858cd1e5e7058cdbb47053e2f470da510e75835520e7583551bd75835500e7583555a47586519872b651a7583651a75835539472b65dfd1258650812efe58508120ad65081261e65881258c5d50bd122b65dc8815835881d958350812581cd56de125865fad1258358812582b514d881258570d881258568d881258521d8812585e8d881258594e12685530d125855ca12b1d5594e12f86584e12f865881258f8579ca12f85ca12f8e853a9dd10653ad2d10653a8810e853aca12659bca1265b0d125865eabdd1205b0d12d63f05b0d12062e5bce12065881202b5dfd12065203f120685ca1268385a3d78d120568d67d12585b03f120657934d1018588183d018579ca1018588125818588120b1d574e12065d2d12068530d120e85ca1299657cd30d1205,0x9ad122b658ce12583]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 53) (nx := stop_x_3) (dH stop_P 289 72 [0xb8fea0fe7b8fed118f0fefb6feb5fea0fe9ffefffe9ffe117fd7cefecefeb0feb0fe78fe78fe11fffffeb7fe11bf8efe11af9ffe79feebeb117f83fe116f83fe79feb4fe9efe110f8afedb3fed111fdb2fe10ef10df10cf122f8dfe122fd10af77109f8cfe121f8bfe7cffecefe121f0fff82fe9dfe7afed9cfe120f]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ stop_d_4_1)
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 stop_l_4_1)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 263 = stop_d_4.length := by decide +kernel
def stop_d_5_0 := dS 1587 [0xd120c7d666ae78120667812038b3f6487820c7d6678270c7d667a7870c7d567839123d82f6783912f72f567b2f78120367812e63f03678120d93f564a2f78120364878203b2d6782703b2d6781276ea7d06781276e0b2d67812030b3f618e7812000d67812000d62e648782000d567827000d5678120362e6b87812000d67812000d667812a7d000d67812000db2d67812e0da7d367812e0d3b2d67812e0d00d5678120d72f6678ece1235608120e72f5678dce123567840e273567812b6d33867827b6d35678703ac3862c12b936694d2c123562c1232b562c7b93552c7b9353862c27b935652d48dc0805648dc0806856dc081068386081206842e652d0898d125636d98d1235628e081205652d4808d90564808d90685618dc4d1203608120ca3f5628d48082056b80812f9d3654e12f9d35628d081249062b2f081203608120684ad628d082705628d4808d9056e8e4808d93560827f9d35628d0812f0e068b2f08120360812012e4ad64808d9012e56781203b2d618e0812000d60812000d62e67812000d560812a7d000d60812000db2d64808d9a7d036082703b2d60827000d56ecd081200d564808d90172f364808d903c82f64808d90872f56c4d12e0d3560812e0d68560812e0da7d360812e0d00d569b2f0812356081d9068386081d9012e38687d12e0d35616d12e0d35628d78120567812f9d356782e0d6c356,0x88270c866081de70338648082068ac60827068ac6087050d3ac608270daac6087b903ac6087b6d0338608562f70338608597b6d356ab703ac3865f2f120366781258366dad120366ea44d1203662d1203e862a44d12036781203b6678120e72f5669781206662d1203386781203fb3f6781258356dad12035679781018667811b0186644d120186662d120186662d120185644d120c86662d120c8664844d203664862d203664844d203564862d203564878201866ea7870366787036e8644d27036662d27036644d27035662d27035678bf2f273562a7870366787033b5669787035678703386678703510d61c7870356787035e86787018657870185667827018667830e2c935608d787033862a787033ad6acd7870185662]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 263) (nx := stop_x_4) (dH stop_P 243 86 [0x27d214fe9cfe0b0b105f8bfe106fcffedcefeb1feb0fe0fff0fef7379dfe77afe82fe2138bfeb1feb0fedcffed9dfed7afecefe0fff82fedb1fedb0feddd33dd2233d9cfe2228fe0e20ed8afe81fed7ffed79fe0ddd14fe14fe010fe00ed00ed00]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 := dS 1470 [0x386082706838608270da3867a08706856087051e3567a0870da56087a6d0356087490310d608fc70310d60873ed0356087583550875803560875831856d2d7031856087080d18660b087018660871901866e3d0870186608cb70186688701865c2d087018661c087018660870d6d1866087190185608cb70185688701855887018566f9087018660874903e86087490186638d087035608703b1d560870186856fa08701866087db49356087db0186629087db18560b08701856eb0870186608fc703e8608fc701866087018da56e3d08701856082758356d2d27035679087018660870186e868827018668827018564b08701866087015d18566908701856087018386628887036628887035628cae087356087032ad56f8d0870356fa087db356087099650870995662808709966fa087099562808a9dc93562808703b2d628087000d5628087b9356280870186628087db356082709966087099185608597193668859703660859719356885970356bed0870356087060d65087060d566ab7036e8605e27036605e27035669ab70356ab7033866ab7035e86ab701865ab701856611dab082056ab08251d356ab082038b6ab08206a56ebab080338628ab08c9356081758366881703e8611d48082056881208a66081703b6601d69087056690817066881703386081758356881701866881701856ea0870c8660870c86e86,0x870dad3d5664e270da56ffd270da5608270da66082cb08a66ea08708a6608708a6e86882708a66cfd270654b8827036087033be8608703b6508741e03562908703b566b08703b56087e4d0366aed087035608703d8d560801e7036668e08703560870322e560872ed0356087091e338669087065087190338608cb70338688703385087b9036608742db9356087032b56f9690870366908749036fcd087033860870683850870368386087071e3386296908705694d0870356eb690870366908fc703669e087033860870da38508703da3866b69087056690827066882703]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 263) (nx := stop_x_4) (dH stop_P 264 302 [0xb6fe2155f0c13ffdd13efb6fe2d2fe0c2150f0cb9fed2b6fed214ff14efddd20c0cd0022d0c9ffeeb21feebebb1fe2dfe0c0c2dfebafedb9fedebd1feeb149febebb0fe09feb2fe09fed00fffd00b09feebeb147f222dfeebd0fff0b0b146fd81fe0ebdeb79feeb142fd83fe00dd0e010fed83fed10fe09feeb7ffeeb13dfdb6fedd0e010fedb6fe0ceb009fe118f13bf13afddddebdebdddd10efd0fefdb5fe11cf12ff2dd8efe12ef7afe212df212af2efe212cf0c2129f11afdddd22d7afed0c129f282fe20bd11afb8fea0fe120f11ffeaead82fe0b0bd83feb7fe8efedddeb2ddebddb6fe2efe2d2d0c0b11bf3dd211afdd9ffe118fd2ddebb4fed0eeb33d71fe0e3fb2cfe0e0113feb9efedebb3fe0ebeb111feb3dd70fe330c0cdb2fed0c0c10df0cb2fed0bdd0c33220b0d8cfe10afdd2209fe107f77270c744fe227d72271e2d2107f]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 := dS 1469 [0x20c868812190c867988120c8688120c8e86ca120c866d8ca12366d8ca1235608165d2066881204c66881204c5608120e6d66a808158366a888103e8669a8081066a888103386a808158356a888101866a88810185688120c3d6688120c3d56480883d03664834d20366480825836648d2d203660b48882036488821903648798820364888203e86e8d4888206648ca20366480829a06648ca20356b848882066f94888203648882490364830d2068564878d20685648082068d7d64830d20356480883d03564834d2035648082068664808219f866488820f866483a08206648b0d2065484b8820366948082066488820338648082068386480825835648d2d203564879080186648882018664888201856480820996634d2703660870f4d366087a8d03660821e70366087583650875803660871903e8608cb703e86082758366d2d2703660b8827036882719036e3d8827036882cb703679882703688703e85882703e86e8d8827066ca2703660de27036688efd7036688e0e70366089a70650829a70660870f4d356ca27035688efd7035688e0e70356b88827066f988270368827490367ad08706856087068b1d5630d270685678d270685630d270356087050d366ccd087035634d270356082706866082719f866ea0870f8660870f86e8688270f8663a0870653a0827066b0d27065eb8827036882fc7036ea0870da56,0x7988120186ca12018660812581866d2d1201866c2d881201868812018e86ca1201856f988120186d2d1249036881249018638d081206608120b1d6674e1203560812068e8630d120185634d12018564b8812018688120183865a881206628ca1236628ca1235688120996616d1203b2d616d12000d56881592193608121960d668812060d668812060d568826c0366ffd26c03668826c03560826c0c5d6684d08120667cd08120686480820680a630d120680a678d120680a6ba081206869cd081206634d120c8669dd120c866081258c866d2d120c8660828c0c8660b881]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 263) (nx := stop_x_4) (dH stop_P 342 305 [0x17af11bfbcd12bfb5fed9fe11cf129f3cd711afd0feb8fed8fec0fea0feb7fe8efed18dfd083fed95fed122f121f9ffe118f77117f18af116f7b4fed2b9efe113fb3fe111f3189f11d71d03fe03228cfe187f06fe4e2d2107fbcbc7186f17185f1dd3183febddeb4afe4afeebebd7ea7ea181f180febd17ef17afdeb217df017efa3fed0a3fe17efa3fe2da3fed0dd2200ebeb0eb17afdeaea3eb131f8efeeb16ef94febafe153fb9feeb139fd7fedd152fbefeebdebebdddd110fdd15ef146fbdfe105fdd1fe83fecffe149fb6fe0cdb5fed6fe11cf12ffeb84fe12ef9efed12df2150fd2fe12cf211bfebeb09feebebdebd09fea2fe2209fe14ffeb2dfe16af09fe168fcffeeb0cd09fe11afd2d93fed12bf117feb12afebdebd1e0d4fe09fe0e009feeb148fd0fe116febdebebdb8feeb84fea0fed3fe13bf83fe8efed162fbbfe144fdd143fbbfe141f122f8efedeb121f83fe8efe84febbfe2bcfe2dfebafed146f83feda2fea1fe09fedd8ffebbfed00d71fe0e0fb00dd0022ddeaea120f2d2fe11ff213af]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 := dS 1494 [0x81258c5d66dad12583660bd1258366dc08158366081d95836621d081258662c1258366d2d1219036c92fd2d1206684e120366881283d03688120f4d36881cbd203688125835881258036e8d88120e868812cfe06679ca12036ca1203e8688120b1e6608e881206653d08120669ce12035688120b1e5688129a06688181d206628ec4d12056086bd206856103f1206856081258685674e12068560812068d7d608120684cd630d120b1d5692e30d12056ca12685501d30d120568812050d360812a8df8669dd120f866081258f866d2d120f8661dd0812066881206857988120f8688120f8e86ca12f86588ca12f866ea3a0810663a08106e863a88120669b88120660812a5d06679b0d12066eab0d12066b0d1206e86b0d11b2066bdd1206572eb0d1206630d1206530db0d1206679eb0d12066b0d12034b3f6b0d12000d565ceb0d1206608120d8d66bce12035608ec20c5d666908121906ca12033868812b9036081202b66dfd120356a3d0812068630d1206838678d12068386690812068630d120338626d08120686082ee2068562c12a6d356081206810d6b80812583667d0812583668d08125856081258c5d56dad12583560bd1258356dc08158356081d9583562c125835684e12035677e081203608183d0186634d1201866ded08120660b7908101860874d0186571d081018660b881201868812190186798810185,0x296919875694d19873561987a6d3561987583561a920683861a9758366e3dbad12036ebbad12036bad1208a661a9703b66691a970661a920da3861a9758356bad170186614758c86614cb0c8e867be470366d84758366ea13d470362a13d47036d84703b6669d847066d84758356d80970186613d4701866394758366ea3947f8663947f86e86394703b662939473b566939470663947b9366394732b56296939475694d39473563947a6d3563947583568dd42068569ce1203667934d120360841d20c5d669dd1207a3f6694e1203660812582b6614d0812586670d08125866880812583668d081258660]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 263) (nx := stop_x_4) (dH stop_P 401 299 [0x9fe7ffe13cf132feb77eb7ebeb728cfed2dfe09fed2297fe170f2dfe297fe09fe2dfe2dfe09fe97fe81fed79fe09fe7ffe13cf132f192f1a8fbffe1b1fd96fe16ff1b0fd10cfc1fed4a177fa5fe1b8fe2fee1fe176fa5fed175fd174fd173f1b2fdebebdd7fea4fedd8afe170fdd8fe1a7fdafe181fc0fe2b16efa4feddd9fed187f183f180fbefed6fe10afdffedd1a6f199fbdfed16af0bfe0bfe77169fdcfe190fdbfe168f7167fd5fe20165f7d4fe0e2d163fddfe18df095fed162f1a9f0e7196f7d7188f17ff161f7bcc0fed3fe94fe21a3f19afd15ef1a6f19ef2d8fe1a2f198fd77c0fe17ef84fe0e7dcfe7199fd1a1fa2fe95fedbfe77dd1a0fbc19ffbc17df93fe1e7110e70dd1a1f0d8ffed7d10e707bcfe19df2019afab0da1feab198f95fe207ababd717cf92fe6e795fea3febbfe3e728fe28fed19bf18fe18fe19bfd01fe0eaabafe19afdd1fe148f199f147f146fd198f8afed145f195f00d95fe7144fdd143f142f95fe141f13cf13bf139f138f194f137fd136f135f134febeb132fdafe192f131f130f0dd77330c0c12ffdbcc0fe12ef190f7]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 := dS 1459 [0x58685627d470685649e142066147a8df86614758f86614cb0f8e86cbe427066ea07d1406607d1406e8607d1092066142662f053a10970663abb470663a3bd47066ea9b470669b4706e869b09270668bd427066792f14205892f1420585e470da5609d470da568dd420da561420583f51421e08a66147588a660e2f4270668dd4292d0368dd4204ed368dd4206ed56182d2c96856142c968661092c9f8663a142c9661470d8d66147022e666914719066914cb056914cb70614702b66a3d1470686182d706838656d470683866914706868cd1470da61e5e70da386bb470da386691470da673d4706838673d470da3866fd47b935669142cb06142c96838614706810d61470da10d6b81475836aad1758356185d75835648d17583565fd47583565bd475835625d4758356a0d1758356084758356c1d17583561411e01866ded147066f1d170186673e170186689097018669fd470656dd47018669fd47056638d1470661470b1d66147068e861411e018561470dae865a47583565a097018669bd4701866ebe47018667fd47018662be47018661a925835614758186614231e01865a4706e865a09270669bd4270668ee470366109709966bb4709966142c999662845d5973561471960d661097060d66bb47060d66198758366ea1987f8661987f86e861985926a56198703b662919873b566919870661987b9366198732b56,0x2969a81985694da8198356a819858356a81458c866f1d1c0d23661c0d092f86677d12068386db2f894206614296d58364806d420664872d42685648d4e2068564877d20685648894206864872d42f8664866d42066488bd420664847d4206614246e196648fb420686489bd42066147582b66e2e1475866aad1758366185d75836648d175836670d14758665fd47583665bd475836625d4758366a0d175836608475836621d1475866c1d175836614d14758661a92583661543f203664bd49a7066149acb051429acb061099a7066bb49a70666bd4706856147]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 263) (nx := stop_x_4) (dH stop_P 448 192 [0x202421dbfd1d8fbffe178fdd1d3fdd173feb10cfddd173feb184febdd7feddd16ffd4a01e5c0e700709fed09fe163f1d1f0e7294fee4fe15efd727d0e70e5c0e70014a71fe71fedc4fedd4a4d1e01e41e01e41e0153f1c1f152f4a2bafeb9fed1fe5c70e5c0e75c7149fa6fe97fe146f71cbfe3fe145fd143fdd143f7142f71c8f1c7f140fd13efdd13ef713df013bf13af139fd134febd134feb182febd130f0e2da2da2da23b3b22b7fe8efe83feb6fe1c1fd23b22da1c1fb5fed4a3b71fe71fe113f70fe3b70fea6fe170f2dfe2a6fe7709fe2dfe2dfe709fea6fe81fed79fe]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 := dS 1544 [0x646d42b7d05646d4206a567c42c992d367c42c96a5631daa20366bc2f45d12356b846d4203646d420366189d59268661bbd592366145b060d66f3e10920661982c0e3661982c0e35641d982f8651dd19826519828cf86671d1982f86619822b657ae1420668ae142066142063f0686142d53f06867cd14dbd2069c2f14206866d2f12068527d140680a614b5d0680a6ba182d20686ba47d420686ba56d420686ba122d2068624d28c0c86653e14206671d1420686cc1483d066cc29d42066cc1425866cc58d420660bcc894206cc8942190614216e0e861092a1d0c8689459219c86bae17b203679fae120c8617b2fbd06617d1982c8661a12583661a125835679165d4066165d0920662fd1092066ead12035cd61a165d2066ead1203d5d6ead1204c66ead1204c561a120d1e661a120e6d661dd3914266391422b6614bc5836614bc03b666914bc06614bc58356a814582b66aada8158366a8185d58366a870d145866a0da815836621da8145866c1da81583661843f20366a814586856a81406810d6a81458f8663aa8109066170e406e86170e09206669a8141906a81402b66a3da8140686a8182d06838669a8140686b8a8145836aada8158356a8185d58356a0da8158356c1da8158356f1da81018663be1401866a8140b1d66a814068e86a810909966a819858366a8198f86e8669a8198066a8198b9366a819832b56,0x9b8f2f12066add12a5d066923f420685a3db4d14206a3d182d2051723f42068672d14268386d4e12068386a3d56d14206dbe142068627d1406838614b5d068386fb182d2068635d12068386bae35d1203635d12080d38610e12583569ad125835620e125835614162f5835614fe25835614d9583561bd1258356a3e174d0186610974d018661bbd201866fa2f145b066145b0da3f66f1d5a1206631d5a20655a1c43f206600e12583565a142586615ee4206631d12a1d036142a1d5836142363f0361092a1d0186142a1db93672d1429966ed2f142066145b0996637d10920661b23f42099665e14299661092a1d099637d7c4206614231e099646d4292d03646d42038b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 263) (nx := stop_x_4) (dH stop_P 480 113 [0x19ff17701e45e0441e2f1cbf4a195f3e4a1e0e3fe1ecf195f01c9fd4a01c5fc5fec3fe98fed753fe7dabab77d221c2f1c1f0ffe301414a4a12e40c0c000e777fe770ffe0e70d444c4c44a7fea6fe4c8afe00e71e7fd20ffe1bffc2fe7186f185f3797fe8afe7e6feddd8dfed4a4aa7fe1e2f7dd109f1ed]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 := dS 1204 [0x6688142583614d958366142581cd5142263f5866159d4258661bd1258366fce274d03661bbd209a3f6624d12fbd06624d120082f6684d24d120660b2f145b066145b02a3f66145b01a3f66145b0aa3f66145b0d6e6649d45b036653d88d12066cb2f14206606d109206653d1092066181d091b20631d129a066b831d11b20653d89420661be14206653dbb4206609d140072f66145b0072f66145b473f066149a5b0667e2f420356df2f6bd2068568c2f14205627d1406823d627d140689b3f627d6bd40685614b5d06823d614b5d0685c3f6ca2f14b5d685614c9db5d6856142c9d68567d2f1219653fd1219f8661dd10920661d43f20651bbd2f86572d1092f8661428c0686142c52f066142763f06639e145b066145b0ea3f66c8e145bf86614c9d5bf866142c9df8663a41d40653a31d120663a72d142663a148c0663a14ebd0664c2f142066142f53f0663a145b06639e1420661aee4206614286d0e86109286d05f7d14286d063a1486d0e863a109286d066cd14286d063a14258663a109205ad6b4d14205ad63a142662f0607d3bd420663a142052e6ea166d4066166d406e86166d092066613f420356bbe1420669b14258661823f42066142663f06631d9b20659b1e43f20669b42ebd06671d9b42066ea18bd420614e9d065142e9d066ad2f9b140669b14e9d06614256e0667914a5d066141ba5d0661092a5d066,0x3fd120686641d4201cd5b4e41d206a3f6641dc23f420541d42b8d65b4d1425866abe1425866142efe58519ee42586610e1258366185d22b659ad12583661420ad6514236e586620e12583665bd1422b6614162f5836614fe2583]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 263) (nx := stop_x_4) (dH stop_P 493 153 [0x21e7441e01e5a001e41e0a8fe1dff45a5a06fe1bbf1d3f1dcf1f8f444c4ce6fe1dbfe7fe96fed1e5f1e41e4f1daf4c1baf1d9f1d8f96fe4a1d7f1e41e3f1d6f4c1b4fe5fe1d4fdeb1ebf203371eaf221d2f0e2d70dd1ecfd1e12e71122112e21e8f772e2443e01f3f2e01cffa8fe740ffe0ffe0e7d77a8fe1f1f7d7d1cefe4fe20707722abab221edfc4fe0d71edf7dd0e5c75c75c700d0e75c1d0f]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := ((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ ((stop_d_5_3 ++ stop_d_5_4) ++ (stop_d_5_5 ++ stop_d_5_6)))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append (LevelN_append stop_l_5_3 stop_l_5_4) (LevelN_append stop_l_5_5 stop_l_5_6)))
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 1017 = stop_d_5.length := by decide +kernel
def stop_d_6_0 := dS 1721 [0x490338720ddc0810357dc0810359c790d28dc10357dc78103538728dc78103570812283f03570812490342e7781203542e7f90898d123570898d123523d77898d123567898d12035790d98d1203570812a63f03570812f52f035708191dd90357c4d12d9035752d0812d905799e081203570812c63f035763d081d9035736d12d903570812d906857ba2f0812035708120893f357081d9050d35718df2d08120370812f73f035718d89e081203728d08120560812f9d3560812f9d0357081249034ad728d0812d9057e8e0812d93570812d9f9d3570812f0e034ad70812d9012e5790d0812a7d037081203b2d690d081203b2d70812000d5690d0812000d5790d87d1203570812d9a7d0370812d903b2d70812d9000d57ecd90d08123570812d90172f370812d903c82f70812d90872f57f2d0812e0d3570812e0d49357082e0d6c035790d0812e0d3570812e0d772f35718d4b081203715e12d90357081d9e4d0357081d9b90357f9081d903387081d9490338718d081d903387081f0ed90338726d1d903538726d12d90357ecd28081d935728081e0dd935720d081d90357081d90359c72887d1d90357280812e0d35787d12d903570812e0d05d35716d12d90357081d90359ed718d7812035778120354ad7ecd7812d93577812e0d3567812e0d03577812e0dd93572a781d90357781d903538728781d9035778159d90357,0x90d781276e057992f781203577812000d5678120300d5790d7812000d5790d7812e0d357487821ed03577821ed70357b8bfd7812037bfd781203677812035db3f7781203d72f577826c03567808ec20357782de1203576ce081203577826d12035754e0812035733d78082735778082c973572a780870357780870353872878087035778085970357ab782703570830e2703577812b6d356781203ac3877827035ac708d082703579ae0812035708270353ad778081203b2d7780812000d577887d1203570821ed70357780826c03577812e52f035743e087035643e082703572cec203562c12b93562c12b9353872c26c03562a2c703562c70353862c27035387282c70356282c2703572c59703560f2f270356dc08191d0357dcc4d120357de2f0812035752ddc081205763ddc0810357dc36d12035708013f120357dc081206857dc081050d35708120a83f357dc081b90357f9dc08103387dc081]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 1017) (nx := stop_x_5) (dH stop_P 243 480 [0xdd18fe8cfe1d8cfe18fedd2cfe2cfedd1e2cfe1ddddd2133fdd18fedabab0dfe01feaaaa2132f01feaaaad1e355fafa001cd000eef0eefdd114fe0e21c0eb012bfcaeb08afa0bd000b0e712df0ecb12cf1eab2d12bfdd0eb2beb04bfe01fe8a8a0fafa004e38a007e32001c01c1ddd14fe14feb8feb7fe6e14fe1a0fe1e3200fa0fa0e2dfe001c01c049fe2dfe2dfe0e09c49fe49fe1e09fe00dd0e009fe2e0caca0ca0ca0d49fe3303e38a08a003349fe49fe0049fe330032e00e349fe09c0fa0fa0e300332e01e30e2002200eaa1d120f0eaa011ff0eaa1122fd1121f4b4b014fe00d0e049fe10e014fed1dd01fe01fe0dfe0dfe111eab149fe49fe0eaa1d330011bf10fef013fe12b0e4bd2b0eaa002b0005fe119efe19dfefffe4b4bd0e4b2b00db4fe0eef0eefd10ef2b116fd113f79fe3c4a4a2b3cd2b14fe110fd0e14feaffe14fe14fed1dd2bb2fe4add2b0e4bd4ad14fed1d10df1d8afe4b4bd7107f7afe2b0eef0eef4bfe8bfed0e4bfe10eef106fdd2cfecffed0e2cfedd282fe81fe117afe4b4bd4ad4bfecefe82fe4ad2cfe1d9cfeaaaadaaaadaaaaddd2b178fe0dd181fed7ffe6c6c0014fe0d0ebdcacaadfe49fe0e0adfe49fe49fe81fed8a8a7ffed07c7c00d2d137fefafa18fe18feaaaadfafa0edf1eab0eaa0edffa023e021]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 1565 [0x6d3570826c035ac70827b6d0357f9082703ac708274903ac7082562f70357eb082703ac7082fc703ac7aae082703574b082703ac708703ac386082703ac38728087035ac708597035ac7ab27035ac77978120367ea781203677812036e877811b2036744d12036672e7812036762d12036662d78120367797812035744d12035662d12035662d781203572a781203677812033b5778ec203566ce781203576978120357781203386754e78120357781203510d77855d203562f2f781203571c781203577812035e8778120186678120185673f2f781203577812a2d356ba7812035778120c866781c0d2356b8487820364878203664878203567487820353874878203185748287820357b878270367827036678270356733d7827356782c973562a787035678703538678270353877a78703567870318567827031857287870356287827035778597035630e2703567830e270357ee2f782703577812c935608d7812036708d78120338708d48782035708d782703579ae781203572a7812033ad7487820353ad778270353ad7acd781201857acd487820357acd7827035772e7812035778120c7d666ae781203577a78120c7d574878203c7d57782703c7d57781203d82f678120f72f56b890d781203790d7812036790d48782035790d7827035790d7812a7d037092f78120357781203b2d67812035b2d790d781203b2d7,0xab703185628ab7035640e270356ebab0820357ab08203593d74aab0820357ab082c90357ab08703538728ab08703570827035eb3f70840e270357ea081703670817036e8788127036788127035711d0812056081251d3566bb8081206081208a660812038b6081206a562a081703670817033b5769081703570817033867081703510d71c081703570817035e87081701866081701856708127018676b081201857280812c9357085c703560825c70357ba0870356ba0827035708270c86608e970356082e97035704d087035604d08270357081de120338767d0870338667d0827033870866e7035608266e7035708120693f3570812068ac60812050d3ac70812b903ac70812b6d03387081592b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 1017) (nx := stop_x_5) (dH stop_P 322 900 [0xca17efca3a3aeb0deb0bd0170f712d4fe17af177f23ddc175f1d163fdcdbffe16ff2123772edcd7716ef7d6fe169f162f1e71e2ab771e15fe7d7befe716af168f161f1e7bc7117714ff2128fe21edc178f7167fd3fe771e20e7174f7bdfed5fe94fe0e715fe15fe7117bcbc128fe84fed22177f231da2fe1e3551c1c008dfe2d131f175f93fe12d8ffed14fe12ffbcfe1e320eea001d8cfe18fea1fe1d92feabd1e1dd1e3223165fbbfe154f3ddabab1e211155fd01fe330ecb01102111e622003e20dd1e62e2330dfe0dfe1e19c0e20229c9c1e1bfe165fdd2bafe1e2339cdd0d307e31e20e31e04e3dd33bbfe3154f3322dd3b9fe223300dfe92fe84fe8ffe155fdd33003337fe37fe5e0d0331e033fafa00153f0550d0e0d2fe1c1c0e00dfe0dfed0e09c0dfe0dfed92fe0d7e0152f0caca000dfe2e3d1fe22330dfed30dfe3322dd33dd30dfe8e3150f0eea33d0dfe1e38a8a1e0330dfe0dfe000dfe331e00e30dfe09cfafa00331e01e337fe37fe000b0bd0200b0b12ef2e3fafa00efa00eab7152fab12dfcbd12cf8dfed2fe8dfed150f2ab0e2d22771e114efab1122bafeb9feabd4e2d1d8cfed1fe28cfed2dd20edcd0dfe0dfeabab0b0b0edcd0dfe0dfeabab0b0b2139f18fe1dd13af2138f18fe0dfe9c143f213cffa0142f313bf0edf141f137f135f8dfe8dfe2daffed13af4bfe4bfedd1e4bfe1140f136f134f,0xcd33dd0c0c5e30c0c0e3223e38a8a00330b0b00330332e00e31e0b00e0b00197f1c1c00dfbfbd6c10fed2d7c196ffafa0022d10fe017ef0b0bfbd0e20b00b212ef002efe18af0cdafe2d9fed77209fe189f194f44fe2b77192fdd8fe22ea188f22b722b7c0fe95fe0e20e0b00d0e04a4a1e314fe000e14fe2000e20e01e30e01e122020220d25b0200e2334bfe000e4bfe332cfe000e2cfe000cdafe2d20bd9fed09fe44fe2d72200d44fe20b0c2d2244fe7722323232323e3d2335b30e23232d5b2e3225b3300333e06e3ca26e30e6c3e320200771e0dd0e21e022d0e20e02331e06e37c24e38a003e32187f09fe09fe1e009fe09fe0e0cad009fe09fe1e0ebeb3a09fe09fe2e00e09fe4e0ca14fe14fe770eab9efe11d185f1e71e1184f182f14fe181f12df2b17ff181f17ff12cf0e0ebdd180f0b22d2ca3a1e09feebebdebd220bdebeb0012bf]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 1532 [0xa2908703572a6b0870357087033b56087e4d03560801e7035669087035669087035387b808703386087033866087b90356087b9035387f90870338608749033862908703538708e2d7035387eb0870338608fc7033866b08703538726d0870353876908270357b808270338708270338670827b90357f908270338708274903387eb082703387082fc70338726d08270357f97a08703577a087490357eb7a08703577a08fc7035708703510d60870cd0356c2d0870318571c08703561c087031857087035e8608703185e8708703d6d185708701865087018566f908703185708749031857fa087031857087db0356087db0318572908701856eb08703185708fc70318576b087018561c082703570827035e8708270186608270185670827db0357290827018576b0827018574b08703185708703185387b828087036280870366280870356733d280873562808c9735620d087035620d2808703570870359c6280870359c7fa0870356fa280870357087039956280870399572808a9d7035790d280870357280887d70357b8280827037280827036733d28082735728082c97357280870353872808703185720d0827035708270359c7fa0827035708270399570887d27035716d27035616d08270357b80859703608597036608597035670870359ed60870360d560ae0870356b8ab27036ab270366ab2703567ab7035386,0x8291d70357c4d27035608c4d270357f90827036752d082705663d087035663d0827035736d27035636d0827035708274903670827068560827036857087050d3560827050d3570827071e35729b80827060b0827035708270f8663a08703563a08270357b0d2703569de270356089de270357eb0827036711d0827056d2e0827356082751d356cce270356cce08270357082fc7036708270da56082703da576bb8082706e3d08270357082708a66cfd270356082792d0360827038b6082706a568de270356088de270357082704ed3608270317e6082706ed56ace270356ace082703574b0827036708270315d570815e2703572ab80870362a08703662]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 1017) (nx := stop_x_5) (dH stop_P 415 1256 [0x1fe2dfe0c0cebeb3a3adeb17fe1ceb1dcf3a20eeb09fe09fe0eebdebdebe5fe22ebe3feeb2e09fe92fe09fe19ef09feebc2fe98fe3dd2eb1dbf23a1ddf07fe98fed3d3d31d0f31cef3d3d22eaea1e3d6eeabbfe2eea19dfeaea223a3add98fedc4fed31d6f31d4f1c7fd31cbf31c9fdd4eea155fea19cfeaebdebebc4fe2dd1cffdd2dd96fedefe0e3d33ebeb0e396fe30e70fe330c0cd96fee4fe3a23d0e31eea3ead33a3a1e3eaeaebd1c1c1c7f2dd2efe22deaea0e3ead33a3a331eeaeb2efe2efe0d07fed2007fe1e0d07fed07fe22a5fe3307fe22d0eea154fea0c2eea003aa6fe07fe97fe07feda4fe33ea1e3ad0e09fed09fe09feebdd6e00e71fe21fe21fe0e31e04e3d0e71fe0e3fbebeb33e2fe31b4f07fe07fe220d8a1eebe1fe0e3fb7e3d02e3196f1e31b2f03a3a0eb0eb0e010fe0eebd0eb00ebc1feebebdeb0eb5e0eb1e010feeb1e371fe71fe0e3fbebeb3e0fe3d22e0fea4feebeb33dd3e0fe8e32cfe1e3fbddd03a8a8a0d3dadfe21fe3a5fe07fe2dffe0e3ad0ebebdd33defe0ebebd33d0331e01e37c7c1e04e321fe09c0e070fe70fe1e033d1e0ebeb33dcfe307fe307fe307fed0e70fe330c0c00d1eebdbfedfa3a3adeb0eb6e0eb000b0bebeb33dd33a5e30e70fe330b0b3e30e0b001e33a3a5e322000eea8e00cd3319df0c0c3322d0e0c332200b19ef0c19ff19cfd0e0bd19ef0d5e00b0e0caca,0xe01f5f01effdd0e09c0183fdd0e010fe2021bf1f4f3a21ecf1c8f0c200220e0ea1e03e30e0eb1c7f22dfe2dfe0b0d0e0d00dd0e20022dea216f0ea0e0ea00d033e01e3221e03e32e09c0e010fe33001e34bfe4bfe0e0199f331e01e32cfe2cfe0e0198f331e01e38a8a1e021e32e09c0e0fb331e02e39c0e0fb33002e39c0e0fb331e01e37c7c1e02a6fed0eb2009fe09fe1bff3e00c0cebeb2efe2efe0e09c021fe3e0eb0e2dfe84fe2dfe0c0c3eeb213f2efeeb20ffeb20cfeb02dfe211f20ef3a0210f20bf3a2efeebebd2efe2efedeb2efe3a3a20efdd2efe20bf2efed0e2dfea2fe2dfe0b0b0d1e0dd3a3a3e00b0b0d1e0dd003a3a000b0b09fe09fe207feb09fe200f1fffe8fe09fe1f8f1f7f1f3f2e09fe93fe09fe1a0f09fe21fe21fe09fe09feebebde7fe2221fe0eeb009fe09fe8e010fed0eb2e009fe09fe1eeb00deb09fe0eebdebc6fe00ebd2200deb2e09fe8ffe09fe19ff09fe0d0e0d00e7fedebeb2e0182f00b8fe014fe010fe0eeb0a0fed0eeb0e010fe0eeb1e0ebeb0de5fed0e0dd7e0d010fed009feebdeb01eeb0d0eeb0e0197f0eeb1e0ebeb0de3fed0e0dd5e010fe0180fd022eb0ebeb0a8fe21fec2fe0e09fe3a2d3a09fe97fedc1fe00b7fe3a3ad0e3ad3a00eeb2d1eaf3ad0eeb2d1e9f3a23a3a0e09feebebdebd22ebd09fe09febcfe09fe0b0b1e3ebeb333a3a3e30b0b1ddfeb1bff1e2dfea,0x335e01e313fe13fe1e0eb1d6fd0e0ebeb6e09c0e0fbae3fb005e33e01e305fe05fe1e02229fe5fe1d4f07fe22cfd0229f5e01fdf01f0fdd0e09c0185fdd0e010fe20229f1fcf3a1d2f1eef1d1fd20d00d1d2f4e0184f0e010fe1fbf10fe1e02201eea0ea1e03e30e0ebc4feebeb2d0d0d3e0dd224f0223f1e022dea222f0ea0e01eea0ea00d07e3fb003e3d00d035e01e31e21e0333e01e36c6c1e02eb1cbfd0e0ebeb6e0193f0e019bf3e31e00e39c0fb3e033001e314fe14fe0e019af333e01e3caca1e02221bfe3fe1c9feb2d021bf3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 := dS 1610 [0x57d808120186708165d20357081290e0357081297d0357081204c66081204c5677a081204c57b80812e90370812e90367bcd08120357081203e6d5728081e9035708159e903574a04d0820357a8081036e87a888120367a88812035769a80810357a8081033867081bee0353871ca80810357a8081035e87a808101866a8081018567282ce081035708120c3d6608120c3d567b8480829a037480829a03570b480820367480821903674879082036748082036e87488820366b848082066480821903574879082035748882035648882035674808291d035748c4d20356f948082036752d480820564863d08203574836d203564808249036748082068564808203685748082050d35729b848082060b480820357480820f866483a082035748b0d20356484b0820367480820315d5769480820357b848082033874808203386748082b90357f948082033874808249033871c48082035748082035e8748082018664808201856748082db0357294808201857b848280820374828082036720d480820357480820359c7fa480820357480820399574816d20356b8080ed7036b8089a7036b80829a7037089a703560829a703570b082703670827190367e3d08270367082cb703677908270367ea0870366087036e860827036e8788270366b808270660827190357082cb703577908270357882703568827035670891d70356,0x81592193578815920357bed08120357af2f081203570812060d660812060d567b80826c0360826c03660826c035670826c03c5d57fbe0812035702d081201867083ee120357081207ed185708125c036784d0812035708120302e570825c03593d761d081206608120680a6b8ba0812037ba08120367f9ba0812037ba081249037081203c72f570818fe203577a61d0812057081203b72f579cd08120357081203482f5708120180a670812b9d0357f5d08120357081592a2d357dae0812035771d081203570b08120c8670812190c8677908120c867ea08120c86708120c86e870811b20c867890820c86688120c86688120c85672a08120c86708120c838672808120c8670815920c867d888120367d8881203577dd0812035708175d203578fd081203]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 1017) (nx := stop_x_5) (dH stop_P 564 885 [0xe201e21e9cd1e29c29cd5fe1e2267f266f25af258f2252f22dd5fe22ea2d203e1bfe00d4e9c8efeb5fe00111bfe1bfe03e1bfe002c9fed9cc9fe0e9c257f9c186fdd9c9c83fe11cf9cd001129cc9fed209c3e2000e11fe0e1bfe0e9c3ad2d9cd9cd2225cf9cd225bf9c20e9c5e200e2d022d9c1bfe1bfe2e200d9c29ceafe09fe202d3adeb14fe003ad0eb9cdd2eb9c07fe9c9cd07fe22d0e2165f2e2eaea0e29c9cdea3233a02251f3003d31e1bfe2e00e2efe0e09c0e02dfe2dfe021fe1e00e09fe4e010fe23af09fe2e021fe21fe09fe09fe239f21fe0023af009fe5e021fe21fe1e09fe1e009fe09fe0e010fe239f21fe21fe0eb1e2f246f0ebeb2d0e9fe0229f24afc5feddfe07fed245f161f20eba7fe244f022dfe2dfe23df021af021bf249f1dffeb2243f0c2c3fe242f009fe09feeb2efe2efec8fe2efe219feb0e2dfed4fe2dfe0c0cebeb213f2efeebdebd2eeb207feb09feeb09feebebdebdebd09fec7fe22ebd09fe218febeb241feb2e09fe163f09fe1a3f09fea8fe3deb09fe98fed2240f234feaddea225fddea217fdebdebdeaea1defea1c2f1bcf1a9f1e2dead161fd0cdd1e0ebeb0022234fea0e0eaea4e0dd0eaea020206f1daf1a8f3ad94fe2020205f1d9f3a20b209fe09feeaea233f232f221f220f215feb204feb1f1feaea1d8fea1c1f1bbf1a7f22eaead94fe0b0bddd1eeb1d7f2335e06e3fb,0x12b1a8f72b2299f1a7f2296f2b1a6f0e16d1e20007fe07fedcfe07fe3d0e18fe60e18fe6611dbfed1e020e00c0c36e01e07fedd3295f330c0c0dfad32334a3233294f23d3239c9c0e32232b2b30e21e1edfe31e1d0e028ff01e7d00e1dd1e1023edfe20d023023323edfe3d34c1e020200288f611202d1200287f616af2286f5c1e718afdb20202d020d02189fd2285f1b20200c1e0201e5c0221e0d0e71e2ddbcbcdd2192f74e2188f0e270e2d16af1e58fe1e70db2020e01b0620200206d72b2280f11d72b227ff1102323281f27ef6d202011e327ef2e23d23e611d3320227ef2332d3109c9c27bfdecfe4afe4afed278f72b2276fea72b27af277f72b2275fea72b27bf4afe4afedd4afe4afe2efe2efed4afe4afed230e27722ea3302fe02fe3d02fe02fe1e11e207fe07fed0e230e211d026af9c26af9c9c09c270f9c07fed2d9c25ef2c9fe26ff168f2254f26ef9c2eafe1bfed07fed226dfeb268f2dd225dfdd2253f22d2d168f1e2ea29c9c268f29c]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 := dS 1638 [0x66081219033878812033860812b90367081242db93570812032b57083912b93572c0812b935708120c83f357f969081203769081249037fcd0812033870812068386081203683870812071e33872969081205794d08120357f926d081203726d081249037dce0812035767e0812080d5701d0812080d57082d9d03667a0812068570812051e3570812a6d03570812490310d708123ed03571cc2d08120370812583560812580357d2d12035608125831857d2d12031857081203d6de870812080d660812080d18670b081201867081219018677908101866790812018670811b018668908120186708120186d1d7881201866c2d0812018671c08120186708120186e8708120d6d1867081219018578812018568812018567f908120186708124903e870812490186738d08120357081203b1d5708120186857fa0812018670812db493570812db01867290812db18570b0812018571c4b08120374b0812018670812015d185769081201857081201838675a08120665a08120186708120188a6728881203672888120357280812018670812032ad5708ef2f120357280812b9357f8d081203579f2f08120357fa0812db357280812db35708120996608120995670812099185701d08120995728081209967fa081209957280812038b728081206a5728081203b2d7280812000d5790d16d120357081592193678815920367,0xfd08120357ae2fc4d120357c4d12f52f0357f9790812037f9881203652d48081205752d080c1205708113f1203570812d0e035799e36d120357be2f36d1203578812490367ad0812068570812068b1d5792e08120685748081206857080c120685730d120685678d120685601d08120685730d1203560812050d367ccd081203576f2f081203570dd08120357081283d035734d120356081206866081219f8667908120f867ea08120f86708120f86e870811b20f86788120f8663a08120669b08120660812a5d0357b0d1206579eb0d1203575ceb0d1203574b88120360812033be87081203b66081241e035729081203b570812e4d0367aed08120357081203d8d5708120b83f357b808ec203608ec2036608ec203c5d57ece0812035701d69081205708122ed03570812091e3387690812]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 1017) (nx := stop_x_5) (dH stop_P 668 912 [0x74f3c2b2b2d4f773c2a3f2227af258f204f1f1fc0fe0bfe2bd174f772effec6fed12af12b202fd2b201fd2d0fe8e14fe2b200f2b1eefe1fff1fefda9fe111e70e0257f1fdf1f0f02ccf9efedd11122ffffe11da9fe1fcfd1fbfe8fe3c3c2b2be7fe129fd12ff113e01e07fe1e71e11eef12c9f1d011edf11ebfdd1eaf11e8f2befd2b279f256f1e7f1c6f18dfd2bdddddd4a4ae6fe172fdd7fe23c2b2b2acf255f1c5fdd7fe112b2f1e5f2b1f1e4fd07fe1e11e07fe0007fe07fe1e72e107fe0e71e3f12baf1e2f2b7f1107fed2d11dcafe7c5fe2b6fbefe207fe7d72b5f1e7170f74a4a0e07fe0e3770e07fe254fc3fe2b4f1e7db0e7d737716ff0e74a4a3e34aedfe07fed07fe3aefe72b0f2aff7ddbcbcd7d2aff71e22a2f192f278f253f1def1c2fd8fe2277dbefe772211ddf2b0f1b1dcf107fe6d798fed22aff1dbf1661dafbdfedd2adf2abf2a4f2a3f1e2277f252f1d8f1c1f95fe7a7adbdfe3e71d7f1d6fd0e1a9fee5fed2aafcafe1d4fdd1d3f11d2b1d2fd221d111d1fd1d0f332b1cff11cefe4fe1c4fe1d07fe1a6fed1221bffc2fe121197fed20d200e2771e60002fe02fe01e34a2335b1bcfd2b7729ff1bbfd2b71a5fe0e12b1b9fc1fe12b1b8f12b96fe1a4fe3e11e3251fe2fedffe3d0e01fe60e01fe6611e1fe01fe1defe331b4f2e0fe1001b1f1b0f1d3d7ffe129bf2bddfe29cfd72b229af1a9f2298f,0x2aaaa11bf1d330fefbc2adf267f233f0ebc2b2b15fe15fe2b2bdc09c2012b11ff0eaa772eff715fe15fe772abf72f5f22266f232f1e7231f12c9fd07d1a9fecafe1d230fd72f9f2f8f13719c292f00d1d9c772dff772e15fe2d0f7d7291fd7265f22ff1e7d15fe71e15fe770eab2cff7290f264f22ef0e72eab4a4a2f6f0e3772dff770e15fe2cdf72a6fd7262f22df0e715fe15fe71ebc2cafe22cfd22bf02261fbcbc15fe2bbc2a5f260f22af1ebc3e17a9fe7cafe1e0c9fe229f2eff1e72dff1e74e172225efe9fe7717722771172eef2e5f0e72eafc8fe2e4f0bfe2d9f1d1202d1effea9fe1d2e9fc7fed22edf2e3f3cd1202e2f7bcbcd70ebc70ebcdd2e8fbc222e7fbc2225df225f22bcbc2dffbc7dbcd1ebcdd0e025cf224f223f0d01fe10e01fe11773e001fe01fe21e0220d21e1770e20e02e6f2e1d201e1dddd1e102021e120025bf2222f02dabdabdd1e7a0eab2ddfab2daf1e1d1d2d18fe18fed01fe0eaa72a4f25af215f15fe0e715fe15fe2b2b1e221fe21fe214f1e170e07fe0007fe07fe213f07fedafe2b0e0bfe177f0e0bfe4a4a1212f1211f0bfe122d9f20ff20efd20dfd21e020e04a4a2b2b1e007fe07fe00222b2b32d7f334a4ad131f0e4b190f01209f1208f2b2d6f7727bfeafe207fa8fed9fe2b2b175f0e3c4a4a3e1003c3cd11206f1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 := dS 1523 [0x7d80927036713d427036713d42703572ad8470367d847033b5769d8470357d84703386775d4703538775d4270357d84703510d71cd8470357d847035e87d84701866d847018567d842701867d8985973562a1a703561a70353861a27035387281a70356281a2703571a59703561ae9703561a2e970357142e9c935704d142c9357ea394703673947036e8729b839427639427f8662a394703672a2939473573947033b57693947035739470338673947b93563947b9353872939473538739427b9357394703510d71c394703573947035e873947018663947018567293947185639427018672939427185735e1420660c1420683870c182d2068570c1420680a70c427068570c1420684cd7480c42068570c142068670c14219f86734e1420f8674ce1420661420684cd61420a1e6657d1420a1e67b8082462f036b853d081203753d08120357081283d036734d12036608120f4d3670b790812037081cbd203670812a8d03670841d203669dd120366081258366081258036708121903e87d2d12036617d0812036708274d036608128c036771d081203670b8812036881219036798812036881203e86e8d8812066ca12036688ca12036788efd1203678812e0e036708129a06608181d206608120f4d357081cbd2035708128c0357ca12035688ca12035788efd1203578812e0e0357b88812066ca1203567ce2f08120357,0x1a92050d3571a92b90357f91a92033871a92490338720d1a9203571a920359c73dd12035387e3d1a920367ea1a9703671a97036e87bad1270367bad1270357eb1a92036711d1a92056d2e1a923561a9251d3561a920da566bb81a9206e3d1a9203571a9208a661a9292d0361a92038b61a9206a561a9204ed361a920317e61a9206ed562a1a9703671a97033b57691a9703571a97033867eb1a92033871a92fc033871a9703510d71c1a9703571a97035e871a97018661a970185671a927018676b1a920185733d281a92357281a92c935733d3dd123563dd12c9356eb1425c037142cb0c867ea1470c8671470c86e87ead8470367d847036e8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 1017) (nx := stop_x_5) (dH stop_P 769 831 [0xe91e04a2faf2e11e47e24e321fe21fe0e00c0c3002305f305f02212bdf274f310f1e15fe323f2bbc2bcfbc28df273f250f0e28fe15fe1ebc1cafe2b24ff30ffd22baf1d2130ef2f4f12d9f24ef17df21e007fe07fe00222b2b3d334a4a2b0bfe0bfe2f3f1e07fe0bfe28cf07fe07fe0e0bfed17dfd4a4a0e2b2c8f315fdd2b2fd28bf27df272f24cf248f195f30df2bd2b2bdddddd4a4ad2f2f1effe24bf30cf17cfda3fe22d6f1a9fe24af313fbffe2b3c2bd3c2f1f3c2b1f3c28af271f247f22d3cda3fe117713e01e72b9f30e07fe1e7330c0c294f2289f232b8f3edfe220ebc2b7fbc288f270f246f15febc15fe15fe72b2bd22dcdc3ebc2eff772b772b6fbc29cf7d7287f2226ff245f4e72eef772b5f72b4f7286f26ef242f77309f4e7d72b2b1e22b3c2b2bd2bd3c2edf773c2aff223c285fecfe26df241f240f194f2b0bfe30bf3c308fbffe7715fe77d2226cf23ff2215fe15fe1e21e15fed7301f2215fe15fe77bcbc2ecfbcbcddbc2b3f2a1fbcbc284f283fbc26bf23ef0e28fe15fe771172ebf0e28fe15fe15febc0e723cf0e3cd22b3c3cd7723bf111e677112e026af23af239f0302f3c12e3c1e11e6d0771220e0301f24e12b238fd220bcbc77bc15fe15fe2d5fbc2aef2a0fbc282fbcebfe237f771170e28fe77236f0e3cd22b3c3c235f2b772b22268f234f2215fe15fe0e21e15fed7d7715fe1e715fe22,0x14fe0d0344f02aa3eb341f2340fd77ebd77342f33df0eaa343f70eaad0e005ee3770e033ff1e700ee020b0b770022d20eaa0e021e009ee33e03e3eb341fd3a340f09fed77eb0d3aebd2eb7722d233aaaa32322e31e02feea0e02fe007fe07fe009edc330efa002033bfdada20e718af0e2d2d2189f338f2dfe336fd335fd09fe333f12d332f1a2337f1a2d2dfe336fd2dfe335f09fed09fe09fe2dfed09fe33aad1e3d33b4e3eaea0e3ea0e3bea33000e36aaaaa5e02dfe2dfe2e036fe2dfe2dfe0e09c36fe36fe1e09fe5e0caca1e036fe335e03336fe36fe0036fe33000e336fe09c1e0331e07e32330f2dfef0fe232cfd32ff09fe225e0eaea2e01e3dd000eda22e025e0ea2202dfef0fe02dfe32dfdd2dfe32cf329f09fe328fd32bf009fe0d328fd3e0b8fe14fe14fea0fed009fedb7fed09fe2dfed09feaa22e323b3b3e3ea22ea333b3b1e3eaea2e3eaea2e5a4e23e100196ad001747427da0e7da2da0e20e1efe0e2773e12e42]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 := dS 1525 [0x72912d47018576b12d47018577fd470318572be47031857142758357fed14201867142cb0186779147018671470186e8710927018678942701867bb42701867142cb018574a14201867142c90186729142c918574b14701867147015d1857691470185714701838675a427066281097036728bb47036728cae147357147032ad57f8d1470357fa147db357fa4ee470357147099661470995672814709967fa147099572814a9dc9357b8287c47037287c47036733d287c47357287c4c97357286e2f4703572845d7035611d281420572814251d3576bb828142072814208a6728142d62f357b828142c93728142c9367281cee2c935728147b9357281470186728147db357fa142c9357142709967142c9399571470991857287c42c935728aa42c93572845d27035714597193671095970367bb459703671459719357bed1470357147060d66147060d567ea198703671987036e8729b819827619827f86611d1982056198251d3566bb81982066b1982f856198208a662919828a561982038b6198206a562a198703672a2919873571987033b57691987035719870338671987b93561987b9353872919873538719827b9357198703510d71c198703571987035e8719870186619870185672919871856198270186729198271857281982c93571a9291d03571833f2035652d1a9205663d1a9203578d2f1203561a9206856,0x7a14706857147051e3577a1470da57147a6d0357147490310d714fc70310d71473ed0357147583561475803571475831857147080d18670b147018671471901867fed1401866e3d1470186714cb0186614cb701867109701866894701866bb4701866c2d147018671c147018671470d6d1867147190185714cb70185710970185678947018567bb47018567f9147018671474903e87147490186738d147035714703b1d571470186857fa14701867147db49357147db0186729147db18570b14701857eb1470186714fc703e8714fc701867147018da57e3d147018575a47035e875a47018665a4701856712d470186612d47018567fa12d47035]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 1017) (nx := stop_x_5) (dH stop_P 839 639 [0xd1e3223b2e3eaea0e3da2da2da233d3b0e2d21a0e2ea2271ddf23233b1dcf1dbf21daf21d9fea0effeadea1d6f99fee5fe36cff2fe1d4fd1d3fd9b21d2f2d61d1f31d0f66239b1cff0e3b1cef3b3be4fec4fed1cbfcbfee3fe2efe21c9f2d71c8f1c7f35efd09fe3b35ef0e30c0cd1e3d3b3b2e3ea1e0c3b35efeada2da2da2d0e3b363f2362f2e2d3bd24ad1a1c6f022605a2724a4a245c5c7c3fe20e3d3dada23235ef98fe24a4a235df1aea00e3bea23b3bea02d47b7b262eaa22a6fe1a1a21bff5ac2fe23097fe3bd0e00c0cd1e0d4e071fe9b35af171fe9b359fd1baf19b1b9f9b1b8f96fe33aad2e3d3e3e2feaa32cfe2cfee1fe1b4f43e0fe61b2f002335e00e3357f003e1358f10c1fe10a5fe223a4fe00eaa358faaaa01fe3dffed6defed0356f9b3ddfe355f70fe354f1a70fe09b1a8f9b1a6f3daad2e3d3b3b3e3dcfeaa3dbfe352f2dfe34ff234dfd351f7709fe22aaaa3e20e02e2eaea4e03e304471e0dd0022aa21eaa3e2022e02e20eea004a4a8e32e14fe4a4a5e01eaa5e01e12244aaaa0e24a4a441e01122aaaaae30e4bfe4e4d00e2cfe02dfe34ff02dfe34efdd2dfe34df34af09fe349fd34cf07709fe0d349fd0e014fe1e0b8fe14fe14fe1014fea0fed4b4b09fed114fe0b7fed09fe2dfed209fe770eaa2aaaa0e32323e31eea220e321e3eaea0e30eaa233ea0eaa233ea107ee3770e0346f1e73e0,0x1eef380f1edf1ecf37ff348f327f1ebfd1eafd1e9f1e8fd9bddd33efdd1a1add1e7fd18dfd347f334f326fe6fe360f5a367f1e5f2e3b1e3f331e2fd32dada3df2fe3aa2332c5fe30e70e30e724e3a7fe72dada2e35a3e5c0e71e35c732efe25c7aa23321dff771e02fed2d2f3fe2366f2333f21a0e20eea1e30eff]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 := dS 1517 [0x28142038b7c1d12038b6a0d12038b612fe2038b6142b7d92d06142b7d08b614206a5678e14206a614206a52e62814206a571459206a57c1d1206a56a0d1206a56b814206a614206a6614292d06a614206a8b612fe206a56142e9038b7142e906a57154d292d036154d2038b6154d206a56aa42e903570c42792d03748142038b748d12038b61a942038b708427038b74814206a5748d1206a561a94206a570c42706a570842706a5733d1426a560c42704ed370c42706ed57142c9193671092c90367142c91935714291dc9357142c949367142c96856142c936857142c950d35729b8142c96142c9f8663a142c935738eb8142061420682f66142c992d36142c96a566b2f142356147033be8714703b6614741e03572914703b576b14703b57147e4d0367aed147035714703d8d571401e7036768e14703571470322e5701d691470571472ed0357147091e338769147066147190338714cb0338614cb703387147b9036714742db9357147032b57ede47b90357f9691470376914749037fcd147033871470683861470368387296914705794d1470357eb691470376914fc703769e147033871470da38614703da3876b6914705769fb47035735d7035386b873d470338773d47b9035773d47490338773d4fc7033876fd47035387691427067142cb03387142706838714270da387142c9b9357142c949338735d27035387,0x1dee251d3561dee4251d357e1d14251d357a0d1251d3560814251d357c1d1251d35611d14249063b2f14203614206893d611d4814205711d48d1205611d1a94205711d084270574814251d35748d1251d3561a94251d3570842751d35711d142fc065b2f1420361420da93d6ea1470da571470dad3d571e5e270da57bb4270da570c4270da576bb8140ed066bb8149a066bb81429a07b811d142066b1429a0576b3a142057b8142a62f067914208a67109208a66894208a66bb4208a6610fe208a665a4208a6614270da67142cb08a67ea14708a6714708a6e871092708a67bb42708a6729e1420364a1092036714231e03698e142036]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 1017) (nx := stop_x_5) (dH stop_P 897 537 [0xe03a2f30e0d1e912e06a1e93e021ff37ffdcbfe2721ef19388f4a721cf387fd21cfd1e00c7f6e00c7f0e00c7f1a1e03e401a5e3d1e40e71e11eda4e40e21e0224e42e0223e40042e21e4221e4a1e41e0224e46e0cbfe2170021bf05adada20221af3b219f392fd22cbfed235ef218f224a235dfeadada2d2afeea3e01e5a75a5a424a002e735ff30e71e33e0449e5dfe07ee33e01e401e30e43e373fe9e59fe3e03e403e30e419ee3d4bfe5e5dfe4a2cfe5e59fe73fe4abe3dd0396f44395f24a4a20e0396f30396f0e0381f4bd4e0396f022025e0220d7700394faaaad0e022023e0d1e07e40e20e45e005ee3bb214f1e9b2efe34ff2efe341f9b9b336ff0fe1a1a2efe2efe213f2efedafe212f34ef32df211f210f393f20ff20efd220df392f20cf20bfd220af190f44fe209f208f9b391f9b9b390f738ff9b9b4afe34df4afe340f9b9b335f32cf1a1a4afe4afe207f09fed9fed0206fd9b0e70043e5c0e7005c7d005c7205f38ef34cf32bfc6fe09b202fd9b34bf32af201f14fe383f200f9b38af1fff11fefd99fe1177004bd2e0385f0d3e01fdf4b0d99fe71fcf34af329fe8fe9b349f328fe7fe1f8f9b7386f1f7f11f6fdcbfe11774bd2e0384f0d3e01f5f4b0dcbfe771f4f1f3f9b9b09feebeb1e09fe5e0caca1e014fe383fddd4382f4a3c1aa8fe0e0d170e4b381f1346f001f0f0e4b33ff001eff14fe14fedeb,0x2e30e14fe4a0e30e14fe4a3314fe14fe7e03a3f1e41e03a3f3e9d1e912e06a1e91e09900193f2e03e4a14fe2e31e4a5e03a2f1e41]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 := dS 1573 [0x60e4203574839d4203574814209967b848aa4203748aa420367cdeaa4203574813d420367485dd4203674813d420357485dd4203574875d420357484dd42035748d8420186748d84204c6748d842038b748d84206a574a24e42035724e42e90357142068d7d6791420c6d6789420c6d66791420c6d57281420c6d6714240d1936714240d193571420f1e6614240d0f1e6714240d01867b82814240d372814240d36728aa4240d35714240d038b714240d06a57aa4240d0357281440de9357b8142062f36b84bd49a7037142062f3564bd49a7035714211e03671470f4d3671428c036719e1420367147a8d03671421e70367147583661475803671471903e8714cb03e8614cb703e87142758367142cb03e87f1d127036773e12036673e127036789092703676dd427036714286e066149a70661429a70671470f4d3571428c0357b8142cb0619e1420357b8109270678909270357b8bb42706788e14205645e491d703577ad14706857147068b1d57182d270685756d42706857147050d367ccd14703570ee47050d35714211e0357142706867142719f867142cb0f867ea1470f8671470f86e87109270f867bb4270f86707d1420663a1470663a3bd4703573a14270679b427066eb14291d0371420ba3f5611dc1d1205611d1984205711de1d14205711da0d1205611d08142057b814251d36f5d14251d3574d2f1251d356,0xb9e142036714296d03e87481429a06703e1420664872d420357b8488942067b9e1420357484fd420357f9488942037f914296d0374889424903748182d206857481420680a74847d42068574856d420685748a8420685748142068d7d74847d42035748e3e420357481483d03574829d420357f9e142035748142068674814219f8674889420f86714296d0f867483a1420674866d420357489b4206614246e066694814206714296d03387481982b9357483942b935743d142b935748142068387b848fb4203748fb420367f948fb4203748fb42490374850e42035748142583574858d420357487914018674889420186714296d0186714296d01857485a42066485a42056729485a4205748ddd42035748]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 1017) (nx := stop_x_5) (dH stop_P 932 616 [0xb26ad770e011fe11fe26a9e2eafe9b435e14fe03cdf257f0e4b22d2256f45a5a49b2254f747743b2332e722da2da2d0e3b003b2e2251f0eaa4e23b23224bfe2cfe1a440e6a0e90e6a0e9004a2fbf774421e41e24a2666a4226a221e40e31e4be27b7b2014bfe2cfe8a3e05a5a3bbf3e33bbf03319b374fdada2f2fe9b224ff42fe42fe00e70213b2f393f224ef39df392f224df9b37ef3c0fdd39cf9b9bddd345f9b9bd33cfdd1a1add24cfd195fd3b1f38efd353f339f331f24bf391f99fe24af390f9b79b9b73b0f9b0e79b9b5c1e733bf5c738ff7cbfe5c7249f5a4d360f4ad1a248f382f34724372fdc4a24a224a24a4a222e4ad4a1eea24a371f2249bf3fe4a4a236ef21a21e025a5a14e06a5e5a7e03baf702e4b3b8f2e03b7f2e0d0023af4b01a3b9f0e4b3c00239f9b2238f01e5c0e73e021e7dd1e01e71479b4aeaea15ad9b4a4a29b9b1aea5ad5e3231f380fd99fef2fed7230f199397f38cf4a722ef938bfd22eff2fe122cf22bf0999bf1fedada20e044396f99fef2fe1700229f472172e9fe00d0773b0f27123aef352f3a7f330fc8fe393fd238ef99fed2d3adf351f3a6f32ffc7fe3acf11395f3aaf24a23a5f2ea3a9f2d21efeeaddaad1e0d71e01eaa6a2e04411e0aad2e0d3e0224faa0113a8f0d1394f101fe1efe1efe223f0e042e0dd0022aad1e0d6e02e40e96e04a1e34a2e01e4a3e00a0a331e14fe,0x20d2d26af0e4b6e5a4e20e6a0e0225a23d3f264f1974292f6b3cffdd9264f99d325f263f003cff22261f023d3f3cffc9fe74742225ef743cef1d23cffd21e72225cf3d1f0eaad2da26a6add0e2da441e06]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 := dS 1597 [0x66a8149a066c3e142066a8140f4d357a81420683877ada81406857a814068b1d57a8182d2068577aa81406857a814050d367ccda8140357a814206867a814219f867a8140f86e87a810920f8671fdd420f8673aa814066170e4206601d69a814057a8142ed035769a814066a8141903387a814b90367a81442db9357a814032b57f969a81403769a81449037a814068386a81403683872969a81405794da81403573be14031857a8143ed0357a81458356a814580357a81458318571133f4031857a8141901867a8109018661fdd401866c2da81401867a8141901857a8144903e87a8144901867a81403b1d57a8140186857faa81401867a814db4935728a81090367a814032ad57f8da8140357a81409966a81409956728a81409967faa81409957a8198036e8729b8a819826a81982f86669a81980357a8198033867a8198b9356a8198b93538729a8198353871ca81980357a8198035e87a819801866a819801856729a81981856a8140c86e871fdd420c867cde14e90357142068e7d610920c3d6619820c3d66291982c3d561c0d092036752d1c0d425629b81c0d4261c0d42f8661420282f661c0db43f235640e12035652d77d1205677d1206856b84806d420374806d420357481483d03674829d420367f9e142036748142583674858d4203670b48894203748894219037f6d4889420674872d4203670b14296d037,0x1a1203527e7bcd1a1203571a1203e6d57281a1e903571a159e903571a26c035604d142038b704d14206a57391425836717d39142367142d52f0367142d52f03577939142f867ea39142f86739142f86e8739141b2f867afd142f8663914203b6729391423b57693914206739142b93673914232b572c3912b93572969391425794d3914235739142a6d35739142583577939140186739141b01867afd142018670ce1420667914208ed67141b208ed67ea14bc036714bc036e8758eb8142061420882f662a14bc036714bc033b576914bc035714bc03386714bcb935387142bcb935714bc03510d71c14bc035714bc035e8714bc0186614bc018567142bc01867a8140f4d367a81458366a814580367a8141903e87f1da81203671943f203]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 1017) (nx := stop_x_5) (dH stop_P 985 621 [0x5f4a0bfe032df0bfe32cf1a404f4a3c1e0407f32bf312afd32afd0fe2e14fe329f3c00328f129f0327f02caf326f1a1a403f4a2c0f4a72e34a72e326da20220e0771e61e07720405f2404fd777e01e122445e0405fd404fd7714fed2770eaa25e30eaa2f4fe1a1a3eff3fdfd1a1addd3ddfd27df1e1a9b1ad3f8f3f3fd3e5f3f4f3e7f3eaf243dcf14adc1a224a21e4ad1e2001a1a1e070e06b2e03e5a1e0221e1001a06b3daf13f9f73e7ff4fed3f1f1974ad6f4fe3e7ff4fe747471274713f3f3e7fd3e4f3f6f3f7f23f5f13dbfabab4a3e7dada2fbd1e0444e06b1efedfbd00770e10e01efe2e03ffe1a3f4f1a1a44fe3e3f44fe27bf1e1a9b0e1ad03f3f3e2f01ad1a3e1f1a3f0fd3e7f10fed1e06b072e0d3e7f3e0f1a3dff3e9fd1addd279f1a1a9b1ad3def1a1a3bf4feda27dadad0e27720e1a21a9a9a1a1e5c70e1a0e7335c733d23e7f3bf4fed1a2dac1a1a3e6f1a1afbd7e32cfe3e3fd3e4f2005e20e16e04e377fed0efb20222e07442e02e20e11e03e3f3e0f3dffd3e2f00d3dffd3e0d0ddfb21eda7722e30e24e32d200eda2772e40e93e0110e61e4a2e22e12fe0e40efb2e2001e23e33dbfd24a4a2001a2e3002209bfe4e00e5a0e0fbd00771e0220e01efe2e02e10e45e0331e4a2e8a0e03300e33e0b1e01a4e3770e0d003d4f0771e023d7f3d7f2274f442420272f3d8f5a5a49b2443d3f422d3d2f202,0x32d3003322e0407f331f5a41a1a406f4a314f70343307330f0bfe2dada0200407f1232ff023cd020701e5c1e200e20e0222e0f0fe001a4]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 := dS 1578 [0x617b06e2035717b297d035717b208a662817b20c86717b5920c86783e120c86671d198203577919820c8671981b20c867899820c8661425c0c867ba1420c8677be1420367d81425836717ee420367142463f036715fe20366d815fe20367ea113d42037142862f0367142b52f0367142862f0357142b52f03572a113d42037d814203b6714203a3f567dd142036769d8142067175d4203672a175d4203739175d42357d81425835717ee42035779d81401867d8141b01867d8109201867113d42018675dd14201867165d42066165d420567d8165d42067113d420c8671d5e06e203571d5e297d03577914204c67141b204c67109204c662fd1420662fd1420567d8109204c67113d4204c67d81420d1e6703d14204c671f5e2038b61f5e206a567914e90367141be903671092e903677914e903571420e6d66142e90e6d67142e901867287c4e9035728aa4e90357142e90c867d81420e6d67d819859e9357142e904c67dde140356dde14e903571aec20356d8ead1203671a120365cd7d8ead1203577dd1a1203571a175d203578fd1a120357d81a12018671a165d203571a1290e03571a1203d5d672a1a1203d5d71a1297d03571a120355cd71a1204c661a1204c5677a1a1204c57b81a03d120371a03d120367281a03d103571a12035e82f71a1203d1e571a12038b61a1206a56b81a12e90371a12e9036782e1a120357,0x14297d0c8671420e6e6687e1420661420f6e660bcc142067cc14219067cc79142067cc14206e87cc894206614216e066cc14219057cc89420567f9cc142067cc14249067cc142068570bcc142057cc4b142067cc142015d57cc14203867142952f03572ae14203572810920c8672889420c86728bb420c867142a1d0c867a4d1420c86728cc14206728142852f0672814203fa3f71420e1e66281420e1e6728149fe23571459219c86763e1420c8671095920c8678945920c867bb45920c8671459219c8571420782f6617b2068562a4b17b203717b95d20338717b2080d562817b59235717b753f2035717b2fbd035771d17b2035717ba53f203577917b20c86717b1b20c867fae120c866897b20c866f6d17b206]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 1017) (nx := stop_x_5) (dH stop_P 1034 514 [0x200110e7b6e41e01e41e03e11e0110e7b6e41e041df32fe2afed2dadad232feda241cf70e40e77bd2afeda2d212fe12fe41bfddda2da1e2da0032fe0e7007d117220e5c5e22e0992090020141af4240e7d201e7b02e10e45e02014419f7724d20240e10e26e41e02e42e4a3e0418fd90e492e0416f417f77201223e4d42442e23e4a44221e022e4a0e42e01e41e02e4d20e01e4221e4a1e41e020202e422002e2441e62e20e2ffe20d0ffe0ffe1e020e42eda4e033af2424a4a339f5a44d4a40e62244a1e6afe0e4a4e24a2338f334335c5c22400e62337f3336f5a40bfe4a3e324335f3c4a045a4334f2d4a112412f474a3743b474a333f411f424a0e70c0c2332f33b426d0c0cdacac00e24fe2e3b30c281f0e0340ef0c40dada2774774341e1410f1e4a4e244aad1e370e30e40e39900e24a7766233b440af4a30e7b9e30e42403e4331e41e34a27ef337b7b6a6a33b409f4a11fe11fe7b7b6e322e0283f740ff240cf11012d282f740df240bf110232340ef409f6d20e0d00201201e3409f2e23d21e300d339c9c240af1bfe1bfe0d334bfe2e0332cfe2e0202409f2302]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 := dS 1622 [0xd0367281464d039c7142ffe06661d14219061420a82f668ae1420357f5d180e20357180e7fe203577cd1420686b4d1420680a714dbd20680a7182d20680a647d420680a656d420680a656d1420680a761d1420686ba14219037bac1d120367baa0d120367ba1420686ba14203687ba1420680a7f8e14d4d203714d4d20680a723e142a2d3579cd14206661d28142067142b9d0367f3d142b9d037281420c93f57f5d1420367180e592a2d357122d20680a6b8ba122d2037ba122d249037b8122dd4d203723e122d20357122d2b9d0357f5d122d203572dd12a2d356ba2dd1203572dd1d4d2035761d19820662961d198256ba1982036729ba19823579be14206655d420c8d5614e2d0d3d66142e2d0d3d6714e2d01866142e2d0186714553f20685713e1420995728142036b3f714206832e614232d0685714232d0da5714dfe32d033876914232d057281432d099572814afe235714232d0995771dc1d12035771da0d12035771d5d2f1203571420d3d6614283d0c86729d420c8660b791420c8779142190c8714cbd20c86741d420c86614258c86658d420c86617d1420c8677910920c8671091b20c867f1d120c8660b89420c868942190c86890920c866892bd420c86789428c0c8678924d20c8661428c0c867142fbd0c86771d1420c8671091b20c85771d14249037142007e6653e1420357142068d1d614653f206857,0x1982f86e861981b2f866891982f8661982f86d1d6198203b662919823b566919820661982b9366198232b564dd1982b9357296919825694d1982356fb1982b93571982a6d3561982583567919801866791982018671981b01866891982018675a1982066295a1982565a198201867295a19821857281982038b728198206a5710925c036784d14206684dedd14205784d1425c06784dd9e14205714226e5c06714226e002e5714d1425c06784d14d1420571425c037b3f71425c0186770d1425c0671425c03ab3f775e1425c357413f142035711d1425c0571425c0b93f571425c51d3571420382f66f3d142a1d0371fd142039c7281420a72f5733e14203672814203cd671420982f667ae1420357e7eb8142061420582f661fd14203671420a72f561464d01866281464]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 1017) (nx := stop_x_5) (dH stop_P 1058 703 [0xa4a3e3f34df08fe3c0e11e41e1001e9432f0e5a0e92e06fe93e2f34cf112af44d2e40e06fe443e1f34bf4cd0fe014fe1943e0f34af08fe3c444e08fe05e5a43dff349f08fe129f4411014fe14fe13e40def0def110def348f08fe2caf3e06fe443def347f4c2c0f3e40e47fe70e43fe0e343fe43fe2e740e71e5c330ffe73e326fb20220e070e00e20e10e022e00e20e14e30e26330e26350f2475e4334a294f3e1001e42fe442fe19900e42fe1e91e1a3e06a90900201e1431f3e46e2d997e0111e5a2e42e2330e41e06e92e2997e5a443e5a1e31e1a1e4332e40e31e1430f0e45e0d0e442df2e400e4a293f2e4d0e41e6afed0dd01e4428f9d1e4a3e10e4a290f3e9427f2e91e15fe6e744426f5e94e75c5c74dd1290f5e4332e40e36a444a11fed6a6add0011fe28ff443e044011fe425f6a05e4334aedfe114e34342401e9425f0e4a1e91e700d1e4a1e44a4a30e22e431e14e20e4314e36a46a422e42e21e17e21e01e11e72e46e21e11e72e47e290992392e432e40e93309900e90a01e11e72e44e212fe12fe421f420f6e44e012fe12fe1e42afe6e43e01e441ff6e45a5a3ddf33cf4a28bf0041ef5e42e00ffe415f32fe32fe0e72473e42440e20eda0e4a2e241df4e03e404e441cf00419f0e06e72e4723e4a1e20e720424f1e020770e0221e0d77020289f2001416f00272422f1e1423f6e41e0d1e4d4e41e70e09,0x442e4c432f1e4770e477fe1e4c3e3c441b1b04423e4f351f4c3c0e777fe77d0ffe70e11e77fe0e5c3e72020ffe7000e5c22002200e22e077fe0d00e20e11e05e4d0077fe103e244dada000e42e04e5a0e41e4c0043fe34ff4c0bfe11e489fe89fe1e60089fe34ef4c0bfe113e44]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 := dS 1635 [0xd1420996765e142399571ee1420996728109209967142a1d09967a4d1420996728109209957a4d142099572837d1420672814203bb3f728142db9957281420182f6714e7c4203577c1420996737d7c42035729e281420372814231e0374a14209967b84a7c420374a7c4203674a46d4203574a7c4292d03798e281420374a7c42038b74a7c42b7d05728142b7d92d0728142b7d08b778e2814206a72814206a52e7281420352e7b82814206a72814206a674a7c4206a572814292d06a72814206a8b74a7c42c935728142c992d3728142c938b728142c9b7d5728142c96a574a7c4e903572814e9038b72814e906a572814e9c935720d154d20357154d20359c728154d292d03728154d2038b728154d206a5728154d2c935728154de903571aa09203671aa4201867ced2845d123572845d159235720d45d12035745d120359c71aa420996743d60e42035743d39d42035743d14209967b843daa4203743daa42036746d42035646daa4203572846d420357281420972f6714592196867189d5921936731d1592036789145921937142a52f036714595b0367142073f0367189d59219357142a52f03571421960d661092060d6689142060d67bb142060d67f3e14206610926c0367bb426c036748eb8142061bd26c035641d982036619825836617d198236619828c036771d1982036719828c0357791982f866ea1982f866,0xfa5a142067ddd1420186729ddd142185715ee4203576912d14205712d142583577912d1401867ebe14201867c2d12d1420674e2f4203567fd142018672831d1203672872d142367a9e14203673ce14203672814ebd03670c2f14203671c2f1420367142952f03672ae142036728145b036709e142036718ee420367142a1d03e871092a1d036f7d142a1d037281092a1d0376cd142a1d0372814258367281092035ad7a4d142035ad72872d142357a9e14203573ce14203576928142067142a1d033872879140186728109201867142a1d01867a4d14201867142a1d01857285a14206720d142a1d0372814202ad6728142b9367f8d28142067281092039c7a4d142039c728142b939c7281425835779142099671092099668914209967bb14209967791420995710920995637d14206637]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 1017) (nx := stop_x_5) (dH stop_P 1078 468 [0x3ac32efb2320455f125a1a5a71a0c0c364f2e7d1e4363facac454f4a24a2440f344ff32442443342042249b244df13342104dada235bf453f70ffe0ffe2e7451f1a1a2e0ffe41afd0e7449f1a1a453f452f7d5a4475a4d4000e06fe450f74cccc1451f4110ffe1e7dcc4c4c2006b450f466d10e12fe15a94c4c45a44771e45e644cf43e6f35af4a01fe0e3d401fe6359fd41efed601fe62e4a2e2cfeaad1e071e02eaa6a2e0d444af01fe01fe6d0eaa449f420e7d5a49206fe06fe1448f06620448f1efbd3447fd42358f01fe643ef43df446f445f444f443f8a46fe442fd0f2fdd343466441f0f1fd442f441f0d0e0d1e024a4a2d1efb23d357f0e01efb01fe1e343ef43dfdd46fe8a46fe8a66114443cf1d44124ad419f3142243af04dada2116e41a356f629bf1e45e6439f41a355f4a18fe1e318fe64354f3b41ad618fefbd003b0e07003efb1e024a4a2297f41a297f7e00e3fafa0e00b0b1e4436f3343fe43fe0e5a44a4a1e31e4432f0e5a0e41e06fe0e5a43e5f353f06fe314f771e43fe2e7415f0ffe0e70e32fe11434f433d433f4420dcc7777fe1e70e2ffe0e71ecc41e722002477fe3e4dbdb77fe352f08fe0bfe2e40e77fe0e0bfe1e08fe0e244d044]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 := dS 1558 [0x16ee4206669142190614202b66903f12b90357a3d1420686b4d14068386b4d14206838714dbd06838614dbd2068387182d206838647d14206838756d142068387691420686fb1420686fb14206838750e142b935735d12b9035735d12490338735d195d2033874f2f12035387fcd73d14203773d1420683876fd142b9357fde14280d56303f12080d561e33f2080d56fde1423561092d9d03677ab4d1420572ee1420685714206810d6b81425836a4d14258357aad1258356185d258356185d4258357e1d142583575fd142583575bd1425835725d14258357a0d12583560814258357c1d125835677e1420361483d01866129d4201867ded1420667914080d1860b7914018679141901861a5e401866791421901871474d018661092080d6679109018661091b01866f1d120186631d12018660b891420187891421901878910920186772d142018671428c018678924d120186714ebd0186671d14018669fd1420666dd14201867145b018661425b01867195e420186714258186658d142018671474d0185679fd1420567145b01856738d1420661420b1d66142068e8612d14206857139d4201867fb142018670b5a1420675a14219067795a1420675a109206619bd420665a19bd420675a142066c3f704e1420665a109205675a142038675a00e120665a14258357795a14018675a10920186719bd42018675a14206e87,0xea3a140663a1406e863a14206e873a10920663a89142067f7d3a1420673a14206d1d73abb14206714286d0663a14286d0676cd3a1420673a142065ad7b4d142066b4d3a1420673a3bd14206707d3a14206707d3bd4203573a142033b3f73a14206a57166d420663a166d42067f2e3a142067f2e66d420357799b142067ea9b1420679b14206e879b141b20679b1092066f7d9b420669b4206d1d618bd420669b18bd420679b142065cd747d1420669b25e142067142a5d0669b142a5d0679badd12066add25e120357add12a5d0357c7e1420668be1420661420d8d66a03f12e4d0357803f1203561bdec20356a7eb81420670dec4206675eec42356e4eec2035608ec420367e13f142356]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 1017) (nx := stop_x_5) (dH stop_P 1110 1127 [0xe15e0469f1014fe14fe014fed0dd01385f0e10fe383f02e3b2e02e3b2e00e491e00e3b2e024a4a775a2cbf05a5a2e44e9003f9f380f4a2c9f0e40e5a3eff37ef4a2c8f0e45a5a0e43eef37df44ad4a441e4a3edf37cfd2c3f4a37afd4a379f1ad4a2c3f378f2b4a4a3ecf377fd0e4a2b4a376f4c4c5a5a41ad443ebf375f40e4ad4a0e4c2bef7e4334a2bdf1e3623343b3e43b373f0c2bbf13e41e3b003e44a2e70e47fe2baf330e42e1a7e40e5c2e71e31a1a331e9a1e1a1e3cc3b1e1a44773b3bd45ef1e3773b3b3e32b9f733e10e1a1e4a77474a4a70e40e7444a70e1a771a775a5a0e4a77d4a75e42245af43eaf372f1e4a1e24a4a6afe0e4a224a4a459f4a2e21e4ad2e24e344374f3fe4a1e7263e362024e366e42e27e404a4a2b8f0e40e370c0c2da0e236ff3b0e270e05e3b44236ef24fe24fe2677dd772eda2da2da4e21eda2043362334a3e45a5a1e4456f41a360f4a2b2f2e3226736df0773e43b36cf0c2aaf3e6003e41e73e400f4fef2fe4acafe408fe08fe1e4775e4003e7f99fe4aa9fe05a5a2efb21e322624fe24fe20c0c24feda27440e7dadad2235dfd1e277110e2d4424fe24fe3b0e724fe24fe1e0775a0e7003ccf35cf5c700244fe44fe20775c4da27077000e0c1e70e10e3b1e003fe03fe06b0e0c21e070e00e20e0c456f367f1ad4a74a0e24366f4a0e24a0e3b1a1a1b1b24365f0dda235ef455f,0xa4a2e9f0e4c0e4494f443adf48af1491f1efe1efe101fecccc497f442e10e01fe3f7f3aafd01fe496f7493f490f71e13acf489f0d11efed01fe100495f1efed01fe1431fd00101fed430f3a9f1efed101fe7dd0ffe0e7000e7d442e0ffed70e0ffed7005c7d08fe08fed492f7ddcc01fe2ffe2ffe0e4101fed748ff1e70e2ffe0e71e4007d43a8ffbfb48df048df0d48cf394f6a6a01fe1d488f48cfdddfbd00770e10e03d1f2e00efb01fe1e0d7479f20773a7f47ff43aef2dada00d0d12443a6fd043adf2077478f0d1e1440e1223a5fd1e2772e23acf477f2d113e40e24a2e4d2224fe25e4d4e41000e44e024fe24fed0e724fe24fe1e077dd3e703d0f3a4f5c0e70e24fedd1202000e75c120e47040e5c0e73cff001e7110e0d2e026b6b06a7700dd0011fed6a6a1e011fe2e6f2006a0475f11fe21e0220d21e0770e20e0475f1e19c9cd205e4332e40e35a5a1e03e61e00e11e1efe4e4001efe393f4a2d9f9e320e04a4a1e05e45a5a1e05e5a9e30c0c3e37e5a11e06a2e5a3e01e1a1e43f4f391f08fe2d6f2e40e4c005e474e4432f4c4c044407f3f3f38ef4aeffe014fe0e4473f1e4472f4a4a0e446ef3f2f38df4a2d1f2e40e12e4d045e90e2ffe7112e700d974c4c0e40e71e9004a774d1e91e11e4a1e146af93f1f38cf4a2cff00d9d100d1d938bfd9dd12cff5e43f0f38af4aeefe42e4c0010fed003cdf0e0441,0x440e08fe2eaf443aef48bf5e4d040ffece404]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 := dS 1611 [0x6631d121903577931d12035731d11b203571bbd203567142c0e035724d2bd12035724d128c0357891429a0678981d42066f1d8912035731d892035672d10920357b81428c067a3e128c035710928c0357bb1429a067bb81d42066b809d1406609d140f8567b8145b066145b0f8567145b0d3d567b81425b067d03f1291d0357c9e4fd42035788e14291d0571733f291d035745e4296e03570fdf4e120357f4ebde120357f91428c03763d1633f20357c4eade120357c4e12d0e03571428c49037213f142068577adb4d1420571043f2068566bd42068566bd14206857623f42068561425868561343f206856423f1420685714dbd20b1d57bb2f14206857182d20683c3f6ec2f120685672d1426856313f1420685714256e06857d4e120685614853f206857142c53f068571143f20685653e1420685714953f2068571243f20685627d140685627d1420685714b5d06856142b5d0685714256e0357703f12050d3570dd14203670dd1c5e203571c5ebfe20357e9e1420357182d206866ea2f1421966189d219f866791420686142a8df86685e420f86641d420f86614258f8661dd142066109206866109219f8667910920f8671091b20f86731d120f8668914206868910920f86772d142f8661428c0f867142f62ff866142ebd0f867142a6ef86671d1420f867cbe14206609d140f866145b0f8661425b0f8673a79142067,0x31d121903677931d12036731d11b203671bbd20366f1d8912036731d892036689142fbd06772d10920367891420082f67f6d2bd1420670b1428c0371428c1903784d1428c067142c0e036710928c036784d89142067f6d1428c067f6d24d1206624d2bd12036724d128c036771d1421903771dc1d12036771da0d120367142563f0367145b0d3d6609e145b0367c8e145b0367145b0a93f36714c9d5b03671425b0d3d67142c9d0367ced145b0367145b005d36706d14206606d1429a0674bd1429a06753d14206653d181d42067cdd181d4206788d181d20663fd121903574ae142035779149a06679181d42067141b9a066181d41b206710929a066181d092066b81091b20617d10920357109274d0357f1d121935679f1d120357f1d11b20357b831d120]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 1017) (nx := stop_x_5) (dH stop_P 1186 953 [0x3fe437f02024e03c15e5ad1e5a4e066ab2e72125a042fe442775a3b7fd5a1a4bbf13c3e5ad5a5a0e75a2e2441a1e5c0e21e1a0e7d221a1a0e79b79b1e5c2da221e7d7d222e709b1775a7d04bafd021e9c204a9f0394b8f2e492e44a4a72e492e494b5f3b6f4ad493b6f4a2fff095c5c72e40e95e02e492e493faf3b5f4a2fdf2e40e4a2e44a4a79095c5c79d773110eab1e4a1eab4a4a74a4a0e53fe4a03fe2e4a1e53fe2e7470f77003d6f5e09947af09770e046ff003d5f0771e09090992e492e44a4a7423f9099092e42e4a3e00e7d0e5c7742af5c77d75cd3b4f746cf3b4f0974a4a0e7d7ddd0e5c75c77429f5c7099d746bf1747af0243e174743e177474a4a74e5c71e40e1774470e1d11e7442d2e70e2ffe73e4006e42240e21efe3b2f4a2f4f3e41efe3e49e23e44a1f01efe5e4436f04a3e03e4491f3e42242486f4223f8f3b1f4a2f2f771efe441efe0ffe4adf0ffe0ffe435f0e0ffe408f0ffe2f0f71ecc0e03e17473e4a77474a4a71e45e10e24a4e7d171e4a224a0f0e4a483f4a2e211d1e4ad6afe2e20e5c0e73d3f000e72e04a9f1e0774a774aafabab17749ffbcbcd1e03d2f0e0221e0220e0d0d49ef434f6e45e2431f049df2481f6e422023e0422f0433f480f0430f77da2da2e2441e23aff22772e2499fd20eda1e70eda2da2da7e25e1efe3e7ddddda2da2da0e2dada4e2499f00d49af45bf21240e7,0x53fe4a24a0e14a4a24c2f4a24a753fe53fe4a0e6afe4abf0e6afe45df6afe43bf0e6afed5e274466dc0e74a24a0e70e2723e04d1f14aaf21123e34d0f4a042fe44a9f443324438f24770e34cff4a0e03b00200e5c1e21e0d000eda33d23d2424f23422f2e424a4a22077d4a5f770eda2da2da2da4e279b2d2da4a4f79b2d2dada4c9f24a5fda24a3f2dda20eda24a2f04dada279b2d2dadad245bfdada22e10fe4c6f003d7f0e0221e15e03c13bbf0e10fe0e11fe4c5f6a6a4c1f4bff6a6a0011fe305f774e011fe4c8f6a3e5ad0e5a1e05a5a3e153fe253fe1e73e5a0e2ffe0e70e5a0e0771a0e75a5a442e5a7005c74c4f7d01e5a21e5a1e1a5e1d5a1a3b8f4c3f3c0e5a4c4f113e5ad3e5a0e211fefe0e1afefe2e74c2f70ffe0ffe0e1a0e720e7dfefe0e74a7716e45a5a445a5a4e4a2fefe9953fe53fe4a4c2f770e53fe1e21e53fed1e253fe20e53fe2d4a4a53fe1e4a0e5]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 := dS 435 [0xb853d88d12037b888dcdd1203753d88d12035788dcdd120357e9e1420367189d2068663fd121903674ae142036779195e4206721d41d42066c1d41d2036641d9842036741d420e6e66cc2f41d20366b4e41d20366b4e41d42036770d41d42066a0d41d203660841d420367142582b6614d1425866a4d14258367aad1258366185d258366185d4258367e1d1425836770d14258665fd142583675bd1425836725d14258367a0d1258366081425836721d1425866c1d1258366a3e1274d036717d10920367109274d0367f1d121936679f1d120367f1d11b20367]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 1017) (nx := stop_x_5) (dH stop_P 1235 298 [0x4c8f4c8f26e40e17474443cf4e1774744ebf753fe4aef2d3e7242e5c441e0d0e40e3b5e00e0c1e4a444a334a0c0c2e42afe6e45e00e0c2e4a0e34a1e007fe07fe00222b2b3d334a4a0c0c45a5a1e0d1e5ad00e3b5e00e0c2e4a0e34a0c0c4e4d4e44e1f44ad444dcf402f3cbf4a31ff1e5a1a3bef06fe31efd5a5a0e45a5ad453f5a42e5a45a4401f3c9f0e4a444ad4a1e4d0e5a40e5a44a4a5a4400f3c8fd318f4a06fe06fe41e5a3fff3c6f06fe31df1e5ad0e5ad5a5a443c5f5a4d4ad3c4f5a41ad4a318f3c3f2b0e4c4a06fe4a06fe4a3fef3c2f1e4ad0e4a2b4a3c1f4ad5a5a41ad1e43fdf3c0f4c315fd2e4d0e4d2e5a45a43fcf3bff0e4a440e4ad4a249b45ff21dfefe1e712445ef4a7714e75a5a475a5a4e4a7442fefe4217]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ stop_d_6_7))) ++ (((stop_d_6_8 ++ stop_d_6_9) ++ (stop_d_6_10 ++ stop_d_6_11)) ++ ((stop_d_6_12 ++ stop_d_6_13) ++ (stop_d_6_14 ++ stop_d_6_15))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 stop_l_6_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_8 stop_l_6_9) (LevelN_append stop_l_6_10 stop_l_6_11)) (LevelN_append (LevelN_append stop_l_6_12 stop_l_6_13) (LevelN_append stop_l_6_14 stop_l_6_15))))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 2290 = stop_d_6.length := by decide +kernel
def stop_d_7_0 := dS 1635 [0x808270357082703c357ab127035767d08120338767d08270357081266e03570812b6d0357f9081203ac708124903ac7aae081203574b081203ac7081203ac387280812035ac08081592035ac080827035ac7b87812036781203667812035672a7812035778120353877a7812035778120318572878120357781592035778120350a7781203c857a8781203574878203567827035678127035708d7812035778120353ad7acd78120357781203c7d5778cf2f12035790d7812035778121ed0357bfd781203572a7808120350878081203538082878081203508780815920350878082703577812035ac708d0812035708120353ad790d7808120350808121ed0357bfd7808120350843e0812035708270c6e3572a2c1203572c12035387282c1203572c159203572c270356f2ddc081203508f9dc081203508dc081203523d08dc08124903508dc08103538728dc0810357dc78120357081203542e70898d120357f2d0812d903508f90812d9035080812d903523d080812d9490350889e0812d90350818d0812035718d0812d90350808120354ad70812d90354ad080812f0ed90350890d0812035790d0812d903508ecd0812d9035080812d90772f35080812e0d03570812e0dd9035084b0812d9035082a081d90357081d90353870812d9035380828081d90357280812d9035080812d9005d350808159d903577812d90357,0x4808203f857484b082035748082035387480820318574828082035748082005d357b80827036b80827035708270366082703567f2d08270357f908270357082703523d708274903572908270357082703f857eed08270357eb08270357082703593d7082fc703576b082703570827038a574a0827035733d082703570827081e357082c9703574b082703572a087035608703538608270353877a0870356087031856082703185728087035628082703570827005d357085970356ab270356ab08270357b80812703708127036708127035608eb08120357081203593d76b081203570812038a574a081203570812c903572a0817035708170353870812703538087a0817035708170318570812703185082808170357280812703508081597035702d0827035708270350a7082703c857d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 2290) (nx := stop_x_6) (dH stop_P 243 4040 [0xef11b4feabfeabfe13fed1d13ad5d12b10cfaafeaafe0afe12b12b8bfe3ad2d11d2b1d3a7cfe7cfe05fed52d1d0fe19efe1dd18dfe3ad80fe80fecb12cf1fafefafe6ccacab2fe0bfe0bfed2b110f2b0e1c4cfe1c1c7afe0e1c2b2b1e0bfed112b13e1c0e3a2b2e1cd2b10af4cfe4cfe1c10e1c3a2b2bd2b5e3c12b12b2bd2bd2bd772eca3dfe2bca82fe0ecad2dd12b8efe73dfe3dfeca107f1d2d1c109f1c1c90fe90fe53a17fe01fe01fe8a16fe7dfe8a0dfe0e8a11d2bd2bd11e01fed01fed18fe18feb3feabab2e8ad9ffeb3fe16fe16fe8a0dfedd2d7c7cb0fed1106ff9fef9fe37fe9cfedd2d1efa3a53a8a1111f8a7bfe7bfe7c0fef18fe18fedd18fe18fe12b2b10e18fe01fe01feb3feb1fe0fffabab5efa3ad0efa34fefffe8afe0efa49fe3efa49fe0efadd1105ffafa34fe34fe53afa81fe49fe3a5d1f8fef8fe0e6c1ecad0bfe0bfe0e01e55fe7ffe1c1e0bca3a0bfe0bfed3a77553a3a0e53a3a1e3c8bfeddd11eca1d1d0eca1e22fed2eca79feca3a0eca10eca2b13a3a22fe22feca22fed53a01fe01fe1d1d01e26feaffe8a3a0e8add01fe01fe3a3a55112e8ad51d3a26fe26fe8a26fe3a0e8a0e7cd8a0e7c1d8a86fe86fe7cd518fe18fe113ad18fe18fe8a3aab3a3a0e4efe1efa3a3a78fefa0e3a2efa7a7a1dd11e7a7dfe1d1ddddd7a7add2e51e3cfe2e53cfe0e53a3a17dfe13afbfe3aabab3a55,0xaddddeaeadd5505bdfe4eea00e5d50dfe53cfe50d6fe169f03eead000b0b16fe165f3a005e7a1e1d2eab0dfe82feababd6e5d17eab1e528fe28fe12b0afed2e10eab1e28fe0eab2bab3a3e12b2b9edcd2b2b3a2b12e05fed16eab2e18a0eabd2dfad3adcdc1eab8edc8a2e7cdabab11eab0e0dfe2e7cfaabab8a8add8a1e68a8a162f161f010e8a3e17e65e8a331e01e37e033d0d003a03a00553cfe0500e5050e0bfe112e49fea2fe49fe010e1c0e149fe1e0bfe3e11e1cd049fe2e1c49fe49fe3e3c2e1dd0e13c1e149fe113eca93fe8ffe4eca12eca6613e649fe8a8abcfea1fe010e8a3e11e649fe49fe115e8a66116649fe4e12e60e49fe1efa92fe49fe2efad49fefafa16efa2eea2e03eea1e01e32e0d49fedd03eeadd00d49fe8e53cfe55d3e513feabfeabfe3ad5d3a1d1d1fe0afe12b140f1aafeaafe148f3a3a2b13ad2d3a05fed5d113a13ff17cfe7cfe2d149f3adcb1142f13ad180fe80fe3a3a1e3c148fddd3eca145f0eca0e72e3a22fe22fe3aca3a01fe01fe144f0e8a113a3a26fe26fe3a8a3add01fe01fe3a3a0e5d8a8aabab7a7a0dfed7a7ad0dfe1e50dfe0e50e0dfeab5510dfe141f11e7a13ef13df0dfe110dfe0dfe3e53cfe3cfe0dfe7dfe7dfe0dfe0e10dfe0dfe3a3a3e3c12b2bd2bd3e3a1eca3a3a3ecad0eca01fe01fedd01fe01fe1e3a12b2b11e01fe2e3a2e8add0e8a3a3a8a8ad3e8a12,0xdfe660dfe4e12e60e0dfefafa0dfe0dfe1a9f0dfe0050dfe517cf0dfe00efa0eab7dfe50dfe11553e32e1d1e0d000dfe0e13e505e11e53e0d0223e620e022007e202e64e233001e30e5000e52e02e3d000e11e0dfe3cfe007dfe7dfe00e100d9c2dd2e9c1bfe1bfe9c29c0dfed0dfe20dfed2d9c9c0dfe9c1a2f19ef9c219bf195f1e20dfed9fe182f0dfe9e53cfe3e5d03dd2e01e31e02e3d00d00d0dfedd03d0dfedd3dd00d0dfe0e501a1f19df0319af194f1eeadd000bd0dfec0fe181f0dfe331e02e310e0d1e01e3551e05e352e04e5101000b0bfbfe0e500551d1d0afe0afedd1eab1e0afe0eab199fab216ef0eabd8feab0dfe3e1abab9edcdabab0dfed1e10e05fedd3eab1e05fe0e6d22dd0edc3e21ddc0eab20edc187fdc0dfe3e63eabdab6edcdabab0dfed1e60e2dd3edc2e21edc37fe37fe0dfe0dfe10eabd0eab60edcd3edc0e0dfe55ab0e11eab0dfe0eab0b0bababdd8a8add8a8a0dfeabab0dfe8a8a11ddddd166ddddd2fffe8afedabab10010dfe0dfedcdc1eab8edc7dfe7c7c1abab5dd3eab0dfeab7c7cddfafa0dfe0dfefafa0e0dfeabfafa10dfed120dfed213ef13df0e0dfe1efbfed00dfe7dfe7dfe0dfe174f1c0dfe7ffe12b5d50dfed5dabab3a173fd582fe51befeca145f79feab2b2bd2b1172f8a144faffe0eab7dfed5fefafa0e8ad7fe5d4fefa0dfe78fe0dfe5163f0eab8a8afafaeae,0x30e51e08e31e50e02e51e0b3c3c1e11eca1f3fa8fe01e3c12ecad13c3c113a0e12b2beaea3e0d0deaea001e500eea0e03eea6e03a3a001f1f1f0f00503c3c1e13e3c5e13ecadd016ecaae71eab1ebf11eaf73ad3a2ecb1e8f1116efabab8e128fe28fe12eab2b0e0afe1e7f4e12e2b112b2b1551eab773eabd71eabd0fe1d2ecbe6fe2e12ecb771eab6c1e2fab1e6c5e72eab2b2b5e6c77113a3a6cc5fe2e12e7112b2b1e53a4e3c2b2bd2bd110e2b3a1ecaa7fe1dffca2b0eca11befe2eca1def72b2b72b11d72b2b772b1ddf5d5eea0d6fe0ddd00b0dddd3a3dfe3adebdebdeaeadd550e00e5bdfe5d505ee62001bcf2e2fe023e7aababdafeab180f4e602ee19e6dddd0e698fe3e632320e6c2fe3e62331bbf2e1fe32ddcddcdd0e6198f1e7adcdc190fdc17ff3e622e1be6d0dfec3fe0dfe11cffe3fe161c2f0505123100221baf1b4fd7ab199fabd7d1dbfedc1abab1e21d10e0dfe1c1c0dfe0dfe1b1f0dfe0119ff1c1c0e10dfe20dfed23e1550dfe0dfed00dfe0dfedabab0e0dfed2c3fe21d6e10dfe110500eca01b9f1b0fc1fe0abd8feabd1a3f11eca0e60dfe0dfe0e20dfe0dfea5fe0dfe36196f1e210dfed160dfe3e6550dfe0dfed00dfe0dfedabab0dfe1dd166dd60dfe7e60dfe660500e231b8fa4fedffe3ab187fabd19cf61e22e60dfe8a8a096fedefeddfe08a8aabab3e11e60dfe0dfe1150050dfe557,0xfe31a9fd7fe0092fefa0e0b1e3ad03dd2e01e31e05e30e0bd2e0bd0b0bd2e0b57e0bd2e0b53e0beaea56fedd56fe1eead6dfe6dfed0bdeaead0b0e5051dcf2eea170f0051e0b00bd01eead002e0b0e020df33227e3228e31e20e05b01e29e01e32b2b71e220cf4e3dd22202f2200f332232321eeae7fe7e32e2d0e2335b30e2002b2b772b2b1003ac6fe209f206f201f05053232002d55b02b0e02b2b1e1c01c1c00e1c0e02b022e02e1c3a3a002e1c00d1e321e311e0d2e06c0e0caca020fe0ca00ecad03e31fff2e20eea30e212b2b13e34e25eea3e0d05e30e201e205b0200e21e38a000e8a10e0d0e020e3d2e37c0e01cfe1cfe0330032e03e31fef037fe37fefafa4e03a00efa0dcfe00efa0b05efa0d4e01c01c5e02e0b03a3ad0e03a554e3adc6fe0d2e00eca3e0caca00ca3e0ca0ca2e00eca006ffe00eca10eca2b13a05050caca0b2e32329e32e0b3ad23a331e22e3add22dd23a1e32e23e32323223327e30e2335b30e2d1e2d23a05053225b335e09e376fe00e8a00333a3a55110e8a000e8a1d3a3a8a8a0b8a8a0e7c005331e00e33a03a1e08e30efa3a3a0e02e0b335e01e3550e0556e33a2e00e3a00dd005055de313e0d0d0e03a001e355050e053e0d09e3eaea2e30e00e200221e31e20e05333e01e3550e050e04e312e03a3a00dd0050331e07e33a5e033d0d003a03a00553cfe050e05331e01e33e01e,0xdd0330034e033242f0233f0037fe37fee0fe0176f0e06dfed0e0d0e0ea0e3d4e33a3a00e50055001a8f16ff00331e01e37e0331f6f01f5f007c7cd0d0e06dfe330036e01e33e033241f0232f002efa003a03a1b2f0175f0e0218f0b00b005050d1e03a3a03a3a247f006c6c0c5fe001e0b20d6e022fe22fe050d5d0ebdeb3e0d02dfe2e0d02dfe2e0ebeb1e2dfe1c1b1f174f00a2fe1c0e0b22fe2e3ad3a3ad2e3ad6e3addeb25cfeb09fed0ebdeb00240febebdd0d00d00d009fe05ebeb5d0d00d00d009fe1e0debebca1f3f0caa7feeb1e09feca1b0f173f0093feca21ff6ffe217f3a3ad224df2dd022ff0ddd0505dd0e02e3a0aaf3a246f3a231f003acacad53dfe5a8fe1dffc1fe8ffe0b0b3aca22fe3a2eea33d3d2e3d3d5e35eeaa5fe2eea0e0b0e3ad3a3aea3a3ad2e3a23e3adddddd1eeadd0eea0e3a3d3d323cfd3dd2d0eea33d3d0e21eead0eea2e3beeaa4fe2eea21efeaea0dd0eaeaddea3a3a022df0ddea22eaeadead3ad3a0e22e3a230f333a223eeadffeea0b2eead03dd2e01e31e02e3d00d008a1def1e71fe3defe172f00bcfe8a21df76fe216f0dddd03dddd30e3a5d000e8add8adddd03ad033ad0e3a00e3a8a8addfea1fe0b0b3a8a26fe3a0dd02dd23a3a500500516fed5331e01e37e03326fe03a00e3a7c7cd0d00505000b0bd03dd2e01e31e05e30e3ad2e3ad3a3a26fe3a3ad3a3a0fa1ddf1e7,0xeea2bbfea5e0d21fe0dd03eea2bbf0eabe0283f021fe27af026df0eaea00220eea1e01eea6e03a3a00dd001eea2bbfeaea3d3d0eea2a3f0e3d3d0eea292f3e3dd07fedd07fe1eeaeafeea24cfeaea244f234f33c8fe07fe0e2d8eeae1fe2eea221f3eea2200d00eea332a4f0d32b1f32abf0e0293f0d329df3297f00d3aeb3a25cfeb24df3a286f282feb07fe279feb26cf07feeaea258fea24bf243fc7fe22dd9eea1b4fea220f5b337e01e313fe13fe0e06dfe08e33a3a00dd005500dd0e0d5e0276f026af265f257f000afe0afe01e7f0e00adf0e02a4f024e0240f22ff003a3a00d6fe0500d1e3ea1e39e0d0d003a03a001e305fe05fed0d005050e06dfe0d3e0eaea00ddbe0275f0ebfe264f256f0e03a03ad0d0cbcb0e6fe0e05d0056fed08e3281f274f33252f3249f3322eaea31eea35b0d306e323cf22df333a3a31eea3e0d05e38e0d0d003a03a1e322d03eea01eea05b335e01e36c6c0e056fe08e31fdf1fcf0dd00d5e0272f0268f263f251f001c1c01e4f0e021bf0e0293f024e055003a3a000b0500d1e3ea1e3d1e0d7e01fbf0e8fe001e3cacad0d0e021af0d5e0eaea00dd7e0271f0267f262f250f000e17fe3a03a505001e3f0e056fe051e5f5d06e3280f270f3324ff3248f3322eaea0e3ea0d303e33e25eea3e0d0be30e00e21e322d0ea0e0ea333e01e38a8a0e0219fd0e0d0e0ea0e3d4e31f8f1f7f0,0x3e9cd9c6e1bfed9c9c3ad9c3e29c7e200e29cd9c9c3a3a9c9c6c6c9c0e6c3a3a29cd2e9c3a9c3e6c04e6c3a3ad22d5f2dd9ceefe9cddd0e9c0e3a3eca1b9f6eca22fe22fe0eca9cdd9c22dd23a3a9c2ccf9cdd1e23a5e21b8f6e2eaea0e2dd3a3a9c3a96fe0e8a9cdd9c2dd23a3a9c9c3e8a26fe26fe4e8a1bfe1bfe1e9c4e1bfe3a9c0e3ad9c3e7c9c6e7c00e7c02a5f2eea294f0eea2e33eea245f235f00e9fe21fe4e2e2fe2eea222f4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 1720 [0x20359c08fa08120357fa28081203508081203995728081203995084a28081203508081aa2035728081aa20350890d280812035080887d120357280887d120350808120272f36081203b82f608120d6e560849d2035608149d203575de120356085de120357cad0812035716d12035616d08120357b8081592037081592036708159203560808120359ed708120360d570826c035608126c03570812e52f035702d081203677a02d08120350802d081203185080812037ed5708125c035761d08120357b80812030a70812030a670812a2d0357f90812030a7081249030a7ba08120357ba08120350a08081d4d20350a087a08120350a080812031850a082808120350a080815920350a080812035d1d708120c86608120c85672908120c8572a081203c8508081203c85380828081203c850808159203c8508b8d80812037d808120367d808120356082ad8081203508d8081203538087ad8081203508d80812031850828d8081203508d8081592035086ad081203570812035d5d7b3d081203570812034c57d80803d12035080812e90357d80812e90350804d08120357b8a80812037a808120367a80812035608a8081035387a808103185728a808103570812035e7d7081203c3d57081c0d20357b848082036b84808203574808203664808203567f2d480820357f94808203574808203523d74808249035729480820357,0x2ab808120372a081203672a290812035080812033b570812e4d035708ec20356081ec20357082de12035769081203576908120353808b808120338708120338670812b903570812b90353808f9081203387081249033872908120353808fb08120357fb0812035380826d0812035726d0812035380808195d203670812080d5608120380d57082d9d03560812d9d03570812b63f0357f97a0812035087a08124903508081203510d708120cd03570855d2035608155d20357c2d081203185081c081203571c081203185080812035e87081203185e808081203d6d185080812018660812018567f9081203185080812490318508fa081203185080812db03570812db0318508290812018574b0812031850808120318538085a081203575a08120318508081203188a508b828081203728081203672808120356082808120353808280812031850820d0812035720d2808120350808120359c728081]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 2290) (nx := stop_x_6) (dH stop_P 738 2981 [0xfe37fe7c7cdd009c9c1e7c9c1e7c1f8f1f7f01dfe6e7c5003a0062fe62fe2e60e8a1f6f1f5f010e8a3e17e68a8ad5e8a2e321fe21fe1e00e24e30e21feea0002fe02fe338e007fed222fef207fe330e20e3d0e230e272b2b31e22fbf3e30e07feea3335fe35fe303a2fff07fe302f2fdfd572b2b772b2b772faf35fe35fe3a3ad2fff0d1e01eca00ecad0e022fe0022fe22fe0dd22dd23a1e32e232e20eea333efe3efe2e31e6dfe26fe0026fe26fe0e0333a3a0e0d0e02b2b002b3e02e3a4e03a3a3eca00eca12b2b0e3dd6e32e3a4e23a3a3e230e23300e33a3a1e01e32e3a1e8a2e097fe00e8a16fe05e8a22e3f5e22d0f9c9c21fe1e21bcf02ee2ea6e22f2f21e9c21fe9cd9c7e22f2f9c25e9c21fe2dbf9c0e29c9c4e203e22e9c3a9cd3a5e22f2f221bfed1bfed0e22e1f22d07fed07fe0e22d4f222cff1bfe1bfe07fed8e21bbf08ee2ea7e29c9cd9c0e21bfe1bfe2e2f9cd1bfe2ebf1bfe2e7f9c9cd3a2d5f3a2def07fe2daf07fe2effedd9e21bafae2ea0e21bfe1bfe2e9c0e13fe00e13fecb4e1bfe3a9cd3a1e13fed13fe9c2e13fe9cd2e9c2d8f0afe0afe9c2e0afe00e0afe0e9c2e2f9c20e9ceefe9c3a5e0afe9c9cd1e1bfe21e1bfe3e9cd9c9c3ad9c3e05fe9c4e05fe00e05fe9cd3e9c229c9cdd2e9c2d7f9c3ad3acbcb9caecb00ecbd9c5e1bfe2d1f221bfe5e230e29cd1bfe9c2e1bfe2ccf1bfe3a5e2,0xe3a1e05e33e3a002e0b18fe18fe12b2b10e18fe01fe01fe0efa3a3a3efa3e3a163ffa3e0b13e333ff2e231e713e216e307fe133cf0e35efe7734a2003ad1d3d133af1233df4a3e20e1be33a33af33d6e233e22e1d2e122dd27e11ecad1eca1fdf1fcf016eca22338f2b2e3330f3e232236e25e3f0fe33a5e27e3336f0021fe12201e13e22e04e211dbe3335f3307fe232cf0e2b331e232b2b110e230e2331332e14e3329f32af003a4ecb0a6fe1cb9e13311e0334f000afe0afe05e12e2b4e034e0d30e1333f001ecb04e1dddd2b2b9c0e6c1fbfe8fe01bff2e6c0e17fe77f0fed2d1132af0029c9c5e6c009c060fe3a12006c0215cfed2303fed003a20d00dd303fe01d00d1dd003a0201007e3d003a01e2023fe0200e212e20d0d0e2100dddd0e220cf2231bf0031afdce2e7fe22d2e21e6c2feae2001e21ce031df31cf02007e20d2e20e600e22e02202e201e63e20667e3d0db20022002b2b2d01bd062002d200202062e122006e221fe030df03e65e11e3314f2e3223d0e21e672b2b31e2310f2e307fe330cf33e1d572b2b772b2b7730ff1012b15003ad00d2b2b013230ef65003ad0d3d030af0603a309f15000e8a050fa3a308f8a8afafa1330afe02e14e33a0d02e10e02b2b002b4e02b2b02b14e05fe03e05fe1e12e201e60e02e33a0d02e612b2b0e3dd7e33a30af3d7e233e21e6050e07cacfedd12b2b77dd237,0xf22ef0d2b2b22b0e1147fcffe1123df12b16632ccf23cf22df301fe01fe60e01fe6612b2b16352f6d3320021e01fe23bf6352fd3312b2b166dd6352f9e6d0202d632cbf23af22cf32e01fe660e01fe66d239f2d608a01d6d1fef309f1cfe2331e02e32e8a7c7c08a8a2e016fe00e8a0e057fe208a237f146f8ab5fe1d6db1feabab01fe01fe8a22bf12b2b10e01fe18fe18fe1e8a112e8ad5fe8a8ab0fe8a8ab5fe8a236f3a1cefe2b5fe8abe65e3a5e65e13e3a1e67e10e3a1e0bbe65e3a5e15e33e3a1e17e60e3a1e0bbe65e3a5e15e33e3a1e17e60e3a1e0bbe65e3a7e15e33e3a1e17e60e3a1e0b333e15e31e3a1e15e31e3a7e1be65e3a7e15e33e3a1e17e61e3a5e10e60e3a0e16edc1e3a8e16edc0e3a3e0b3e37c04e15e30e8a7c7c2e11e6be11e67e16e32caf7c22af07c1e16e6ababdab0dfe3e11e67c229f0e16edc0dfeab0fefab3e14e60e8a7c7c5e121fe5e62e21fee9fe21fe00221fe2344f21fe0214e18fe0e65e166d110e07fe0e672b2b71e6346f607fe6607fe0e631af07fe07fec8fe07fe33207fe2343f07fe32d0e18fe64e18fe1e1d72b2b772b2b77345fc7fe2342fdfa3a3ad2b2b212b3e13e3a02b2b23a3a225f3a0d2b2b212b113a9dfe0e12b2b166dd63a4e63e3a02023a3a224f3a33e18fe60e18fe66d03dd2e01e31e05e301ee3a0fa1e9f03fad317cfd4fe0084fefa0e0b1e3a331e05e31,0xf1bdbdbf1fe2b300f2d6f25ef24ef204f0bfe0bfe1c5f0e0bfedbdb2b2b1edbd112b1221c1c0021e0bfed2b37af25df13a20e2b0e1b12b12b2bd2bd2b373f7707fe07fe02b2b22fff2d5f25cf24dfc6fed2b7e3cc3fe0e3c1b1b12b386f366f379f6d725bfd21ddb378f23a25af137bf07fe379fdd6d6d6636ef6636cfdd07fe379fd07fe0e235ff6607fed2d2364f363f220cf362f2314f6622fef07fe2d4f2eafe24cf202f200f2d8e7a98fe8e7a0e62213a113a11ddd1d99fed6374f6372f1173a73acbfe07fe365f07fe2233ff232cf2002fdfeffe258f24bf201fdd6e7a1c2f0e7a6612bd257f12b12b99fe21dd136dfd1d12d256fd6359f255f1355f30e6d6612b2b12e6359f358f2e6020232d2f254f24af318fe18fe64e18fe66d359f6f2fe13a2253f110e6d1e32232d1f252f249f37a7a63e7a66d2e63a2e63a7a7ad1d247f210e1bd10e1b2b1d2d246f00d0331e2000e20e06e30e20e048fe48fe0d2330e24a2d1fff20235b2e121fe02d0f245f235f010e01fe3e621fe21fe1120022e01fe5e11e635ff0e607fe631bf32cff244f234f3d0e01fe60e01fe1172b2b71e6357f6353f207fe07fe1123321e01fe1243fd8a72b2b772b2b77356f135cf231f2e12bd1358f230f2e6355f12b0eefe240f22ff012b11148f8bfe112b2b22bd212b11200222bd223ff12bd112b2bd2b2b212b8e12b02b2b22b102cdf23e,0x66fd1b303f2dcfecfe26ef207f1e3c1cbf0e3c0e1b21fe21fe1e1b2b2bd11398f211220021e3c21fe0e2b27bf23a11e1b3e10e020202dbf27af26df01e3c10e3c11d11b0e13a3a3c3c0e2b1e1b11d2b2e1b2bd12b2b3a5f110e2b3a111b365f32b2b21b31cf302f2daf279f26cf206fd2b6e3ce3fe0e3c0e1d0e1d0e166398fd22b2b35cf3e1d020202d9f278f26bf011ecf1194fe1d177f2d2b9fe10df110e2b13a1277f15efd2b112b2b2e02d8f276f26af0397f2b11d1fe10cf0e12e2b1e11e2b1d373f11d0e1dd2e13a3a0e02d7f275febfe0396fd0fe0e1d149f8dfe11d21274f3c32b2bd2b1331e0ca000eca0e06e32110e03dfe3dfe0ca002004a3c3cddca266f2b2b3c3c178fcaca107fcaca1c1c3e3cd11177f773eca2b2b26ff0e2b8cfe23a113a1e11e07fe7720e7385f72e10e07fe000e07fe212392f132e711e73e1385f7e1be3a2e0d071e13e3a5e73e10e3a1e0b1122772e1385f778e16e3a772077d073a3a5e74e1dbe11e35e1de3a5e76e11e3a331e11e33e11e3a1e15e33e3a4e16e75eab0e3a3e17fe3e3a1e13e0b265f12b0afe002b13a2d264f138ef13ad1cb03a3a3e1b12b2bd2bd5e3a02b2b23a3a261f3a205f3e3c1c8f0e3c1b1b1e612b2b11e65e3a0e32023a3a260f3a364e01fe662eea2e01e39e3a1e05e30e28eea1c7f5eea1e0b221e05e31e21e05e31e3a1e02e0b38cf137bfc9fe1b367,0x1121fe21fe283f21fe010e0bfe112b2b21fe21fe1edb3e12221fe21fe3aff021fe21fe0e0bfe3c3c21fe1e172e07fedb31df07fe07fe282f07fe209f2b0e0bfe1cff0e0bfe0edb2e2b2edb3b6fdb2b2b3b3f110e07fe222b2b3aef32b2b1e0bfe1281f0bfe0bfe3b4f233b2f333a0edb2b2bd0edbd2bdb3a3a13b2f1dddb5e3a02023a3a27ff3a208f3e0bfe1cef0e0bfe0b0b1d2e166dd25e3a0e02023a3a27ef3a011bffe2d23a10ef11d03d2b2e01e39e3a1e05e33e3a02b2b031cd3e4fea3fe00d3fe1c0e3a1e0b331e05e31e3a1e05e31e3a1e02e0b0bfe0bfe1e3a12b2b2e0bfebffe11d13e1c2e3a2b2b0bfe0bfe17af1c3e0b1b1b3a8f2b1b39ff39ef399f1b21fe21fe1b3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 1574 [0x2c93c35704d147035704d142703508b839427037394270367394270356082939427357394273f8572a3947035739470353873942703538087a39470357394703185739427031850828394703572839427035083945970357bd2f4270357b835e14203735e14203570c142190360834e1420367b80c1420670c142190350834e1420357513f142035752d0c1420578e2f14203570c14249036080c142068570c14203685081420d83f35729b80c142070c1420f8674ce14203578a2f1420357b8142034cd7142383f035714249034cd71420c1e661420c1e567291420c1e57b857d14203757d142036757d142035608192f57d1420350857d142035cb3f0897e142035797e57d1420350814203a1e5757d14203a1e508b80810ed2037b808129a037b808181d203708129a035708181d203570b0812036708121903677908120367ea081203670812036e870811b2036789081203670812036d1d788120366b8081206608121903577908120357890812035788120356881203567081291d035708169d20357c4d12035608c4d120357f90812036752d081205663d0812035719d0812035736d12035636d08120357081249036708120685608120368570812050d357081202cd3570812071e35729b80812060b0812035708120f8663a081203579b08120357b0d1203564b0812036708120315d5708179d203570815e120357,0x1a927035608eed1a920357eb1a9203571a9203593d71a92fc03576b1a9203571a92038a574a1a92035733d1a9203571a92081e3571a92c903572a1a9703571a970353871a92703538087a1a9703571a970318571a9270318508281a970357281a927035081a959703573dd1270357eb02d142037145c703571425c703508ba1470357ba14270350814270c8676b1420c857b8d8427037d84270367d842703560833dd8427357d842c973572ad8470357d847035387d842703538087ad8470357d847031857d8427031850828d847035728d842703508d845970357d898270357d8a9270357d803d470357d84e970357d842e97035081a270356d81a270357d8142c935714e970357142e97035084a142035714]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 2290) (nx := stop_x_6) (dH stop_P 952 3083 [0xe12b2b11d2b6374f1e02ebf2b1fd2b2e28fece6112b2b0e12b12b13321e28febe16e02eafd2b0f0d7e1152fab137fab0aee61e10e02e9f2aff2aef011d2fe134f3e17e620022136fd2333e105fe04e16e33a0d02e11e6de11e65e16e32e8f05fe2adf005fe1e16e6ababdabd3e11e605fe2acf0e16edc150fab133fab3e16edc136fab3a4e18e63c5f60e177373f6372f107fe3cbf11e012312e7f2abfd3e711e73e13c5fce139cf177dd74e1337f0e0d072e02e6fd2aaf0d0e11eef11d0e7d73e114ef7132f70e13e62e13c5f77be139bf73af3fe77391f36ff60e32077d062e5fcafe77d1e722e72e61d0e166df3fe27e1020202e4f2a8fa9fe011edfd2130f21114df12ff11331e15e3d003a2e1cbcb04e16e73eab39af73a130f3a2ecb2a6fde12002e3f22a5f0219e7a04ee1ce65e1663e12b699fe33002e2f2a4f1e28fe3e611773a2bd3a20021e28fed28fe2b2b1e1d2e1d1e1dddd3bef6e102023bdf6e12002e1f22a3f02d2e7a3bbf17a4e19e7a2e1d161e1660e02e0f2a2f2a1f010e01fe3e17e620021e01fe11d120e13e32205e18e23a0d06e1d16de11e65e15e62002dff22a0f021e18e7aababdabd9e13a77cbfe002def286fd3e70e11e710e73e12b2b2332e7112277110e78e107fe771b1b77367f0202002ddf285f5e71e1335e15e36c6ccaca16c6c06e1771e16c284f4e72eab6c6cca1e6c3eabb2fe1e1,0xbfe1e2b3a8f2b1b2b1b62b12b2bd2bd2bd1b3c1f770e2b07fe1b379f32b2b21b322f306f2f4f2bef2bdf212fd2b3e3c3f2f2b2e3c1d9f0e3c1b1b0e73c0f0e70e07fe37ff707fe7720e7385f0e7d1107fe07fe77321f0e07fe272d732e71d8f2e70c0c03e337ef22e3320f0e231e733e2133223e307fe3d0e365fe7722338f3306e3d3307fe237df0e33e2323fe322b0e230e23e3f7a77d2b2bd70e7a3bff7a7ad72bd2b70e7a37cf7a7a361fbcbc34bf722b2b220e7a31ff22319fbcbc2305f2f3f22bcf211f2e2d1e7addbcbce5fe7d7d70e23fe2b222e1772b2b71e102b2b22e02f2f22bbf023e3f2e7a16e7a1e68e1d2e1d113e7a13e79e66e1773a7f6377f134af73ad3a330e02022f1f2baf1e7111d1f1e727711773ddf7707fe1e72f0f2b8f1e71d3f733fe0e7224e7d1172b2b2002e7222e01e2005e27e33a0d0e04dfe771e7a0e73dcf2b2b3d5f71e7a3b8f72b3a6f2b70e7a376f7a7a360f15fe15fe349f722b2b3e2318f15fe15fe2304f2eff22b7f210f27e7add15fe15fe1d1f7d7d70e23fe2b221e7d3e72b2b772b2b715fe15fe72b2b772b2b77375f72b2b772b2b7731ef2eef2b6f25e7d711663e11e63e14e320202edf2b5f2b4f011d213af2155f139f11333e16e3d03a111e313fe06e11e6de11e65e16e32ecf13fe2b3f013fe1e17e6d7d73e11e613fe2b2f0e16edc3a713af3a4e16edc154f7138f75,0x6b04e23e6b3eac0e6bd6bd221efe1efeda20e6b5e20e1efe0e2d44240cf6b26e6b06e2d6b1eac0e20e2bfe0e21e6b3e23e2bfe6e20a0a4e91e03fe9e25e41ebb5e27e9004e5cfe6e23e92a2a1e2be9000e6baecb5e9d1e90e1afe6b6b8ecb11e22e40e2122be9ada1e23eda12ee20e41e21be45e1a8b6e4aae23e40eac9e242eac2e3b1e26b6bbbbb6b0e20ebb4e23ebb6e26e6b1e9ada2da2e20e9a0e270a0a71e240af2409f23e9a5e26b8b270a0a770a0a7746b0acbcb10a6b0e44e25e41e25fe6e24223e4d7e41e2bfe2e4a8e2d24210edb111edb0e12e21fe2c9f21fe00221fe2d21fe0214e0bfe0edb0e10e21fe112e1b1e11b1b110e020202f9f2c8f2c7f014e3c113ecf1b0e10e21fe0e13c3c8e3d021fe0e32206e13ebf26e0113ecf11b2e121fe21fe5e1b2e121fe111b1b110e020202f8f2c6f2c5f03c3c14e3c1e13ebf11e34e27e3d03a0e01e32208e10e62b2b11402f2b6383f336326f2f7f2c4f3f5f2b2e28fe664e17707fe2bd2b23321e28fed28fe2b2b11e71e63c4f5e63c5f7766773fbf6382f634cf707fed7336325f32322f6f2c3f3f4f3e766e5fe1e72771177d773c3f707fe1e7381f7380f7324f2f5f2c0f3f3f3e71dbf733fe1e710e7277d1172b2b2332e72bdbdb3c2f72e07fedb323f07fe07fe2bff07fe213f2b0e0bfe1daf0e0bfedbdb2b2b3b6fdb2bd110e07fe222b2bd32b2b1e0bfed0,0x2e311e042df2e0333e03e30e8c6e02e7c1f8f7c7c6ad8a8a62fe62fe7c1e8c1f7f13ee16fe33001e342cf8e0de31f6f8a0e0331e2a110e8a001d18a3bfe3bfe1f5f01e3bfe429f9e3226e02e2ea0e23e00e2428f3e3dd2241bf2418f330eda22e324e32e2ea22000efe41cf427f423f41af8b202ead02e3426f420f22419f2417f227e3eaea6e322d00e33e01e29e0ea220dd8e0a2fe1c000efe0efed0e06a220efe0efed41cf0d00dd0e0d7e0caca4e093fecaca0d0efe0208ffebe3ea220efed20efe331e2dd22dd20efe0e3dae3224e3ea22dd0efe0e3bea33000ee3bcfe8a0e0330efe0efe22110e8a0010e0efea1fe112a2a330034e00e30efe06a6e02efa92fefafa0e32e01e3223e05e50e00e6b2e25e5a1ebb5e2416f1e5abbbb5e2416f4e5a1e5cfe9e27e5a1ebb5e26b40ef240ffda275a5a47442771a7740df1e1ada2e5c2e21a1a2e21770e21a1a1171e1a5e26b6b1a1a6b6b0e1a0e21e1a0e6b1a1a4e21eac1a1a221e6bd20e6b25cfe5cfe215a5a4744221a1a71a1e5c0e21a1aae21a1171e1a5e23eac0e40fe0e13fe1e6b4eac2e40fe5e13fe1e6b0e1a0acfe3daf4e6b0e1a1eacfe6a1a9eac0e1a0e05fe1e1a5eac1e1a5e05fe240ff75a5a449916b40ff0e6bd5cfed0e6bd0410fd05cfe3d0f1e6b40bf9d774471e6b001e5cfe6ad26b40ff8b219744774469e91e1afe4e5cfe6ecb6b3e20e9bfe0e21e,0xa003a3ad454f0d2e00eca4e022fe22fe0caca3e01e22fe00ecadd3a1023a3a3e30b0b3e31e3ad23a331e2dd22dd23a1e32e24e3dada3223e31e3efed1e2d23a6023a3a5e326fe26fe2e00e26fe0e0333a3a0e8a00e8a00dd3a10e3a8a8a0e7c0331e00e33a03a000b0b2e01efa1e4efe331e02e3d0e0d1e01e3222e02e50e16fe003e16fe006e344bf2e34e0335e03e30eca6e02eca1fdfcacad6a6a001ca1e38fe1fcf33de01fbf1e6c1e3220a0a0e6c000a60fe60fe6c1a1ae8fe1caca1a1a020e044d1e22c4e0dd0e21e00eda21e0dada3e2024e02e2e7fe221e0229e0105ee3223e010e0bbbb0e0eaea1e33e06e3dd33439f3437f33220bafd1e3d2e310e31a1a0e3eaea0e308c43af442f43ff438f8b5d01ea33003337fe37fe03ee0331e033faface0d9e0435f1c1e08c8cd0e06a008c8cd43af0dbe0d4e0434fca0e08cd02a2a433fbe3eaea0e38cd38c332233dd33dd38cce33b4e3eaea0e3d8c1e3bea9e311e0432f8a2e0338c8c5512e02a11e8c431f112a2a333e00e38c06a00436f0fa1e010e02a2a0e0430ffa0e0330334e01e3d088fe1e8b102e510e00b0b0e0550e0333e01e322001e8b3a0e03a3a000e3a0e0335e02e38c3e08c0331e0ae30e8c42ff7c0e06a6a1e8c42ef2eea2e01e31e01e32e0d36fedd03eeadd00d36fe8e53cfe2e50b6e5333e01e3224e04e312e036fe36fe00dd008b8b4e3fafa1e0,0x464f07746af37003a454f45cf459f452fd2102ea336e06e3ca03dfe3dfe1e0d0e0458f1c1c6e0464f022e08e1c00d1e321e3d1e0d2e06c10ca3e0771e020e7d76e0457f003a0e17fe1eabae17fed03e3450f224e3d303e39e23e0d06e32eda3e03e3d0e0d0e020e3d2e37c07bfe7bfe0e033000e344ff0044dfabab5e0d0e0d0e020e3d2e33a05e37fe0e8b1e03a3a0e0331e04e38a0016feabab5e0330032e03e344ef037fe37fefafa44cf0fafa0e34febefa0d1e00b0b2e00e55fe003a3ad0e03]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := dS 1624 [0x57147db03185082914701857eb147031850814fc703185086b147018575a4703185712d470318571c1427035081427035e808142701867142701856081427db035082914270185086b142018576b14270185084a1420318508142c903185084b14703185081470318538085a4270357b8281470372814703672814703560833d281473572814c9735720d147035720d28147035081470359c7281470359c08fa1470357fa28147035081470399572814703995082814a9d703508287c47035728aa470357b8281427030828142703608eb28142035082814203593d086b281420350828142038a50833d281427350828142c935728142c90350828142c97350828147035380828147031850820d14270350814270359c08fa14270350814270399508287c42703508aa427035728aa42703508142c905d357cad4270357b814597037145970367145970356081470359ed71470360d570ae1470357b819827037198270367198270356082919827357198273f857eb19820357198203593d76b198203571982038a574a198203571982c903572a1987035719870353871982703538087a198703571987031857198270318508281987035728198270350819859703573d2f1270357f2d1a920357f91a9203571a9203523d71a924903574b1a9203571a92035387281a9203571a92005d3573dd120356b81a9270371a9270367,0x14270315d50879d42703572ab81470372a14703672a29147035082a6b14703508147033b57147e4d03571401e70357691470357691470353808b814703387147033867147b90357147b90353808f914703387147490338729147035380814e2d70353808eb1470338714fc7033876b1470353808fb4703538773d4703538769142703508b81427033808142703386081427b903508f91427033808142749033808eb1427033808142fc70338084a1420353808142c90353808fb4270357fb427035380873d4270353808f97a147035087a1474903508eb7a147035087a14fc70350814703510d71470cd0357c2d14703185081c14703571c1470318508147035e8714703185e80814703d6d1850814701866147018567f91470318508147490318508fa1470318508147db03]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 2290) (nx := stop_x_6) (dH stop_P 1132 2504 [0x9911e2491f0e348df487f22480f247ef1e2133e22e32e2eaea6e32200d00e36e0493f330e20e01e31eda103e22e02e20eea2e90090992e1c3e92e08e1c00d1e321e311e0d4e36a103eca4a4a1e0d3e4d0e342442e27e49e23e0d5e4d331e2103e2dada1e03300e388fe88fe00e8a10e0d0e020e3d2e36a00e8a0e11e0330032e03e347df06a6afafa1e34febefa0dd0e00b0b5e0a2fe1c00ececd0e06a00ececd483f0d00dd0e0d000eca2e022fe22fe0e0caca4e093fecaca0d10eca91ec1ca0208ffe5e02fe5e30eeaecd2ec331e2dd22dd2ec0e3d333e20e31e02fe0e3224e30eeadd1e242ec62023ea3304e326fe26fe1015e0bcfe8a0e033ecec22110e8a001dec18aececa1fe8a8a0e7c0330034e00e3ec06a0b0b100efa436f4e02efa92fefafa0e32e01e33e01e3222e0550e03e500336e04e33a0d01e13fed73e028fe28fe2e0474fabab5e01e28fe0e0472f03a5e0afe00d1e321e33e0d003ad03e05fe5e0773e020e7d72e0473f03ad1eabaecb77003a3a2e03e72e03a05e6c3a3a3e3c0472f0ddd0e00e3a1eca470f8eca01fe01fe3a3a03a57fe4e8a0dd01e01fe3a3a005e8a331e04e33a00e3a16fe03e7c5e02e7a2e01e300dfed01e7a57fe000dfede51eab4e7a16fe16feab0dfe3e50e0465f33227e322000eda2e01e22e02fe5e01e3d371e2463f4e3dd22453f2451f3322d0e2330eda324e31e21e35fe,0x4b0e00e9b23ff9b104abf118a09b9bd9b09b4e04b4bce023ef4b023df9b10be323cfaa39b9b34bbf3d0eaa0e3d3323bf4bbf634a9f668a09b9b33dd34bbf8e3aace323afaa3d239fd631d02a18a08a238f00e7c0dddd0bff8a0bff8a2a2ad0e8a87fe87fe2200be3d8a0e0333bfe3bfe00e8a4b1f664aefbb101febbbb235f0eaa22064b0f14adf34aaf9a101fe9a9a234f24a7f0eaa22300a000e6ad66d18a4b4b6a6ad24330e7bd1d18aaaaa7b7b144ff87fe87fe233f0e00efe0efedd0efe0efe01adfed0adfeadfe1fef004a8f4a6f102eaa4a4f004a3f1e0adfe47df18a8c8cfafa087fe87feadfe44ef0efe0efe232f1e0d108a231f09b9b10dd608a230f334a5f231472f022ff0e4b22000e6a0a4b4b9b9b1471f022ef6d601fe322df0eaa220d00e7b466d33d601fe322cfd87fe87fe0e8a0333e01e38a8a5e011e020e0550d1e3bfed08a8a33002e30e0efe5e0333e01e37c7c1e03eaa55000e50e06e3bb06a7e0bb0e0e9feaa333e033d3e39b9b3349cf39a39a39aaad2e3d5e31a0e3c8feaa300d1e9b49bf0bfa0fac7fe2a2ad9b09b9e00e9b4e0225f4b09b9b33dd32ace33b4e3224faace3223f37fe0e01e33e2a498f2e3494f339eaa221eaa3e22e02e21eea5e00e2497f0e34471e2492f4e3dd22482f247ff3322aa0e2dada133e2324e32e20eea0e0447799100ec483f48ef48af481f0bbf21202ead01e3,0xdf2439f0e341bf20e9a2e02feeafeea202f0e22a2add4d2fd4e6fd34f0f34eef74e1f7d34e5f34e3f0e02fed2e02fe481f02fe452fdd32324def4dcf438f41af1a1a02fe02fe258fea201f9bd6257f9b9b4e6f2dd4e9fdd2d6256fd4c0f634dbf255f4a5f6621e3d339b9b0e34c0f7e33b2e3254faa3d4c0f4e7f2a22e3b253f3d661e3480faaaa0e34daf33419f3e3252fea3d32a2a3e39bd1c251f1c1c4e1f2dd7f7fe22d250f2c2c2e34d9f3e324ffea3d32a2a1e33bd33dd3b3bae322e3ea1e0c22dd0e3bd3bd0e2ddada2da233d2d0e29bdb0bfe1a24ef42ef7fe0d00a0a20a49a8b21b3c021a24df09a00d44d1e21e2c4cdf664ccfd9ad9a224aaf339a2202fed02fe47ff2e02fe7a451f2e02fedd4c6f3b003b437f418f2e9a29a9a02fe02fe24cfea200f004d4994002a4caf9a4c7f9a67a01a24bf7b7baaaa4a9f0eaa18fe0e3b24af0eaa4cbf47ef67a0417f3249faaaa42a001e30e4044302fe02fe1fff4413e41e2c0e02fe450f33248f0e2cd49aaaa0e7b426d4a8f0d7b7baaaa40eda2d7247f0e3ffed233ffe3ffe9bdd2ca30246f00d01e32e01e3223e0223e3b551e0c01ee0245faa0e3bbbb0eaa0e04b9f0e33e06e3aad2e3d5e3244faa39b9b334bef34bcf9a9a0eaa0e34b8f334b4b8a08a243f1e9b4bdf17e3242faa01eaa4b7f8e0d0be3241fadfe0e34baf02a2a4b6f009b7e0240f4b00e9bd09b0e,0x277fd2e9b1e09b9b3e0276f4b00e9b4e0d4effd0e0dd2e4b6e0516f3e0275f4b0d4b4b487f420f274f9bd9b010e9b12a4b4bca020ca273fd0e9b1e09b9b3e0272f0c3f00e9b2e0d4e4f1177d0e0dd7e0515f3e0271f4b0d02270f229b09b9bd9b09b9e0ca2e0dca0e09b9bd9b9bd9bd229bd0c2fca0c2fca00dca1a0eca513f0a441bbb4c8f1b3cbb26ef220023ffe3ffe6a6a4b4b91b1b3c02026df5a12a2d0ad10a0a11b92a3ffe4c7f13c321a26cf150ff6a6a4b4b4abf00486f1475f41ff02026bf0e4b474f0026af4b4b9b9bd0e4b50ef912a1473f00ebfe04a4a458f00268f0e67fe00d9b9b1457f00267f4b4b0e6a5a5a9ca10dd6a6a4b4b0a0e4bca335e01e3caca3e00eca0e1a000e50e01e9b0e67fed1e9b00265f0e9b2d264f508f2ad263f0e9b2d262f507f2a22a2a0e3ffe9b9bd9bd229bd4afe485f4afe456f2243cf41ef2a2a4afe4afe261f09fe205f1e39b9b332a2ade3260faa34f8f7c9fe9b4c9f23230e2efe484f2efe455f43bf41df1a1a2efe2efe25ef2dfe204f9b9b2a2ad9b17fe0e1c9b4f7f3b3b25df2a20e9b3ffe3ffe0e9bd9bd9b4eff7229b29b4e4f9b9b4afe483f4afe454f0e9b243af41cf1a1a4afe4afe25cf09fec6fe9b4c8f4d2f3d321bda2324e0f25bf9b4f6f22a725af4f8f9a4d2fd3d3d34eaf34e8fd3d3dd0e20e2c1e31e02fed6e02fe482f2e02fe453f2d323d24dff3234d,0x20977442003ffe3ffe4c9f17285f335e01e36c6c4e00e4b4e1a55ce0283f4b09b9b2efe2efe0e06a0e0bb1e077009b9b2efe48ef2efe45cf9b9b00442f427f1a1a2efe2efe282f2efe209f3e9b53cf2efe9a538f9a535f9a22048df426f281f53af537f2a0280f539f534f2a2efe9b9bd2efe2efed9b2efe2a2a537fdd2efe534f2efed2efe2efe48cf2efe45bf22441f425f2a2a2efe2efe27ff2dfe208f0d1e0dd2a2ade027ef4b00d1e0dd002a2a9e027df17fe17fe3ffe3ffe52ff9b3ffe527f526f522f3ffe520f51ff51bf1e4afe48bf4afe45afd3ffe440f424fbbbb4afe4afeecfe4afe207fbbbb3ffe3ffe9b9bd521f1e2bb9b9b451af27bf2a03ffe3ffe3e0116e0518f4e027af4b0d09b2e01e9b00d9b3ffe0e9bd9b52bf009b9bd7d9b9b112009b9b4afe48af4afe459f2e9b20043ff423f1a1a4afe4afe279f09fe206f0d0e0d00521fd9b9b3e0489f4b4b1e0422f1e0d2e0278f4b00e9b4b4b488f0517f421f0ca]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 := dS 1573 [0x35608142f63f035714296e03571491d7035714291d70350869d4270357f914270360852d142705759e1420357142373f035763d147035763d14270350819d42703571427490360814270685714270368508da2f14203571420993f357147050d3571427050d350829b81427070b14270350814270f86707d1420357142273f03573a14703573a1427035089b4270357ebb8142037ebf2d14203714203f93f57142e73f0357eb142703608ebeed14203711d14205611d1420357b81420393d714251d35614251d0357142490393d7ba1420357fb142035711d1427057d2e1427357142751d357142fc703608142fc0393d714270da57142703da5086bb8142066bb81420576b1420f857142a62f03576bb8142707e3d14270350814208a6614208a567142d62f03572914208a5710fe2038a575a42038a57142708a676b14208a57b84a1420374a14203674a1420356084a14292d037142038b64a142038b74a142b7d05757e142035714206a56142036a574a14206a57142e903574a14e903574a142e9035084a154d203571aa4203574aaa420357142792d0371427038b7142706a5733d4a142357142704ed3714270317e7142706ed57b8142c9037142c90367142c9035608f2d142c9357142c94935729142c9357142c93f85738e142035714203682f571cee2c903574a142c9357142c981e3574b142703608eb4b142037,0x1420c6d18572814203c6d508b814240d03714240d036714240d035608492f14240d0350814240d0354c3f08f7e1420357f7e14240d0350814203f1e5714240d03f1e50814240d035380814240d03185082814240d3572814240d0350814240d05d3574a14240d0350814240de903508b8142362f037b814286e037b8140ed7037b8149a7037b81429a70308142362f035714286e0357149a703571429a7035080b14270360814271903608fed1420367e3d142703608142cb0367142cb70360879142703608ea1470367147036e871427036e808109270367894270367bb4270367b8142706714271903508fed1420357142cb0357142cb703508791427035081092703560889427035789427035608bb4270]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 2290) (nx := stop_x_6) (dH stop_P 1342 3033 [0xe04bfe4bfed4a4a20bf4bfe3e30e4b56df0e3562f2e3560f055df4bfe00d4a1e03e3d0e0d2e0ccfe337b02200e61e03e31000a0a0e0d1e37b024a4a0e11e0d44d8e49903443d00d5e4ad0eaa48ffaaaa2cfe4a2cfe1e06e32cfe02cfe2cfed4a4a20af2cfe1440a0a0e4d0e4d4ae34433445eaa02ee3d0e0d0e00eaa53ff0055ff055cf2cfe00d4a1e00fee1dfe9e36a6a2e06ad7bd42df7c1dfe55bf3e3d0e0d0e020e3d2e37c0aaaa0e013ee1cfe9e3d0e00e8a3e32e4b540f3e0332e06a4e4b462f073e0d0e0290f4b0331e01e33e02e3d00d04a00461f0d3e01a0e028ffd0331e02e3550f0e053ff1e02e3d00d04a00460f0d3e0d0e0edfed01e313e0d336ace053ef003e31e03e32e06a4eaa45ff073e0d0e028bfaa0333e01e33e02e36a4eaa45ef0ab3e01a0e028afaa0331e01e33e02e36a4eaa45df0ab3e0d0e0289faa0545f2e3542f33aaaa1e34aef027eaa2026e37e033d33544f0e30a0a71eaa541f3e34ccf4adf321eaad4eaa2327e300d3549f000a0a770a0a100aafa12336e03e3d2e0d1e0dd3e00a0a0e050ef0e0d5e0d05e34cbf322323e3001e30eaa4a8f0e31e0d06e3d1e022023e0d03e343e35e47b7b3eaa1e33e0d7e425eaa24a4a5e0330032e03e34acf037fe37fefafa44cf0faaaaa6efa3e3d3e0d330eaa42df2e0330033d0e042cf5e00a7004caf17286f023319b1a1a1e02e9001a1a002e1a,0x11ee27fe15ee20fe0e00a0e0591f8e0d00d04a00469f0d3e01a0e029cfd9e30a000e4b2e3000e36a2eaa468f0ab1e01a0e029bfaaae0331e01e33e02e3d00d04a00467f0d3e01a0e029afd2e0257cf0a4e4f4e3f9a2170297fd1e311e0d1e058ff31e06a8e057cf3e4bd1e04473e051df0510fdd0e06a4bd4e4b466f070e0d3e0d0e0296f4b02057cf0e3447744751cf2a250af4e2f8b21702295f4b1f000c7f1e02fe494f2e02fe2e02021e02fe20df21e0d0c7f0dd1e4a2e0583f0e3542f3223e02fe2e30a4d442e0991e03fece0d1e00a5e40a0a442e0d3e0493faaaa7e0ccfe5e3d5e41440a0a3e4ccfe3e343443eaa6e33e022002e02fe465f023e00c7f0e0294fea6e021e30e033009b4e1f4a464f293f79b9b28b8b010e412e4100100d442afe0e24b0f002afe1e02fed2e02fe57ef2e02fe492f2e02fed044d257df5b3e02021e02fe20cf21e41441ce0990222e4a4e45e0de44aff027eaa202be0221e0491faaaa4e0aaaa3e33e0d7e42eda5e0d3e4221e012e0d0e044d23e0dd0e2002202fed1e02e02fe463f020d4c6f5e02afe0e0292fea2e0227e011e33e01eaa565f2e36a02200e12e34e4bd1e01e34cdfaad3e3d730e0a331eaa564f2e37b32230e11e34b4b8a70a0a770a0a774213e356ef0e3563f0e3540f000a006a055ef700e11e0d0e0a7e91e0a3993d001a5e4ad0e4b490f4b4b4bfe4a1a1e06e34bf,0xf1702abf05b8f3e4b59af1e04472e4b548f1e0524f0511fdd0e06a4bd4e4b477f070e0d3e0412f0e02aaf4b0205b8f0e344774466547f523f2a4ecf50cf4ebf8b21702cafe990e097e01be96a6a3e4b1e0be90a0e06a4e4b2026e0d00d4ecf3e0118e0d4e02a8f4b06a6a0e4b546f1476f020a9fe2eaa545f1e02200498f4eaa7a00eaa429f3e09bfe0e02a5fea6e04eaa542f1e30e033009b4e6f128fe2a4fd000e9b28b8b00d0d0e044d5b1f007eaa544f00dd5b0f05aef1e022aad1e0497f4eaa7a020d5adf3e0428f3e01efe0e02a3fea0e0d031e03e30e4b0e0a2e3ccfe2e32eaa6a02200e11e0331e01e33e03327eaa2025e0d030e00e30eaabe02a2faa0e04eaa0e0d00d584f66543f101fe2bfe2bfe2a1f0eaa220e0d00e30e96e01e3223e03eaa2a2a0e0556e02e95a0e00a6e96a6a3e4b3e06e3d1e03e959bf0014e00a0aae45a5a0011e4a7e05e91e0a660e9d42e00a0993e4bae09b4e5f4a46af029df0e019b9b5e344bf6e3590f001e0a59cf2e0a4b3f001a1e0ad4a00496fd1ad4a1a6e0599f01a0d4a4a20ffd1e0a586f3e5a432e4a1e3586f440a0a7e5a4430e4a6e31e0a15e441fe41fe32e4a1e3586f1e32332e4b5a5f2e06a2e4b24a4a3e03e9d0e0a7e91e0a3993d001a5e4ad4a00dd1ad4a1a1e06e3595f01a0d4a4a20efd03ee94b2f001a6a0e4bd1e4b495f4e4b2027e0d1e311e0d1e0d2e96a5e0,0xbdf5c5f225b3f70a0a71e2581f2578f2575f1154cf9b9b224fbf24d1f4c5f4a0f1edad2dd5e25cef0e2445f20e1a2e20eea02e30a2e3580f339b9b334faf34d0f33220c8fd1e322e30a330e1a0e3eaea0e35c3f225b2f0a0a2257ff2577f9b9b224f9f24cff4c4f49ff0eda2da2da230e2d21a1a9a9a2e2ea220e00a0a005c7f72e09b9b00224b5c5f4e4b7a0205c3f3e01a0e02bbfea024e4bd2e0dd1e024b4b5a5a4454bf044752ef4f5f49ef2ad8b217022baf0e32e73e00e27e3d02770e11e0d1e7330033222e7110e7d110e752df7512f0e74cef29b9b2725c5c711e727733001a1a05c5c703300200a52cf4f4f2a25c78b2022b9f0a5c5c72b8f220029b1a1ad70a0a770a0a7741e9b4f3f8b4a25c4f2ea330e01e30e01e3225e00a000e1a0e0551e02e91e9b4f2f0c8fd20aead2e91e9b4f1f8b201aea331e04e3fafa7eaa2023e0332e04b4b0e0d333eaa3e06a4eaa2021e0332e00e33e02e31eaa7e0d0e02b5faa05acf1154af21eaa47cf0240fe40fe2b4f332e00e33e01e313fe13fe4e0111e02a0e0552e09b4f0f128fe02b1f1e4b330e9b0e00a004b4b8e06a4eaa47af0aa3e01a0e02b0faa8e37e00e0a7e36a02200e11e0333e01e33e027eaa2023e03301ee02affaa0e04eaa0e01a000a11479f1a1a2aefaaaa6a6a1a1a337e01e305fe05fe1e02eaa0e1a0e0550e025b8f0e044549f19914eff4eef9a5bc,0x1e8ad21e6a46fe8a10e8a5e4f0e7b37fe6a8a0e6a5e7c08a6ad2d0efa8bd26a6ad06a7c0e00a0e5a28e5a6e4b5e05a3e05a2e0586f0e32332e4bd4e36a4e4b2023e05ccf3e5a00589f42e02efe2efe0e06a9e02c9f4b09a0e0bb0e0588f42e03ffe3ffe0e01e4b7e0d0e02c8f4b05cbf3ffe1e01e4bbbbb587f5a5a1e4b3c0202c7f5caf5a1bb5a5a0e4b7e5a2e03e5a6e4b9e05ccf6e5a4b4b0e00a2e32e4bd4e36a4e4b2025e05cbf03ffe3e00e4b42e0bbbb1e3ffe0e01e4b7e0d0e02c6f4b05caf5a1585f1b220e4bbb13c0202c5f035a5a49b501f128fe32c4f0d330e9b2dada305b7f05b8f35a5a4454df34475d6f500f4a1f9adaa2173322c3f02e31e74fff34d5f772e31e710e323e3d32770e11e3035a5a49b4fef4a46ff32c2f079b9b2dada35c7f773375b6f33277110e7d110e75d5f75d2f774fdf74d4f29b9b2721e5c711e727733744af1a1a35c5c7033757bf057cf0a5d4f4fcf9a25c7aa23322c1f0a77582f4d3f33fe72c0f0223329b1a1a9b2efe2efe5b5f772efe57af9b9b2efe49af2efe46ef9b9b2efe449f447f42bf1a1a2efe2efe2bff2efe213f9b9b53cf2efe9ad9ad0e9a222e9a52ff9b3ffe9b3ffe9b9bd9bd9bd3ffe5b4f7229b29b9bd7d3ffe579f1e9b4afe499f4afe46df0e9b29b9b3ffe448f446f42af1a1a4afe4afe2bef4afe212f513f3d30a0a20ad1b49a3ffe4d2faa21b3c321a2,0x2e4222e40e2441e20e44e2d337b7b426a4e25e9f6a01e6a02ee23e6a7b7bd6a6a70a0a71e25ecf25ebf1e25eaf5e8f7b30e7bda2da03ee26a6ad70a0a770a0a7748b226a0a0afecbcb10a6a05fe0e2447e25e4337b7b6e240e23e4d7e430e7b43edabe2d2422006a6a0a1cad337b7b422dd6a6a5e3f11e8a122e6a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 := dS 1721 [0x977d12035777d1203523d777d124903571f2f120356b8481429a0308b803e142037481429a0350803e14203570b481420360848142190360848791420360848142036e808488942036714296d0367b848142067481421903508487914203508488942035748894203560814296d03574814291d035084869d420357eb2f1420357f9481420360852d481420574863d142035084819d420357142863f0357481424903608481420685748142036850848142050d35081420683f35729b848142070b4814203508481420f867483a14203508489b42035714246e0357484b14203608481420315d5084879d420357694814203508b84814203380848142033860848142b903508f948142033808481424903380848fb42035748fb4203538081c481420350848142035e808481420186748142018560848142db035082948142018508485a420357b84828142030848281420360820d4814203508481420359c08fa481420350848142039950848aa4203574828aa420350848cad420357b848d84203748d842036748d84203560848d842035380848d84203185084828d842035086ad48d8420350848d842035d5d08b3d48d8420350848d842034c5084a48d8420350848d842e903508d824e4203575a2f1420357b814203d7d7142083f03571424903d7d74b14203d7d728142035d7d081420c6d661420c6d567291420c6d57,0xa814018567f9a8140318508a814490318508faa8140318508a814db035729a81401857b828a81403728a814036728a81403560820da814035720d28a81403508a8140359c728a8140359c08faa8140357fa28a81403508a81403995728a8140399508282ce140357b8a81982037a819820367a8198203560829a81982357a819823f857a8198035387a819803185728a81980357a8145c0357baa8140357a81420c867a814e9035704da81403576a2f1420357b814203e7d7142183f03571424903e7d7c1d12035e7d71982035e7d702d14203e7d7a0d12035e7d71420c3d661420c3d567142b73f0357291420c3d57198203c3d571420c3dc857b81c0d420371c0d4203671c0d42035608f91c0d423571c0d423523d7291c0d423571c0d423f857c1d1c0d203571c0d9820357e92f142035714203282f570d2f1c0d20357c03f1c0d20357d81c0d423571c0d423c357a0d1c0d20357f2d77d120357f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 2290) (nx := stop_x_6) (dH stop_P 1520 2191 [0x1ee22def6a1a1a747440a0a126a2ddf193447746a1a3e6a1e1a0e6c1e01a6c61af2dcf4993ffe3ffe22431614f22dbf6a6a1e4b5a2d2a613f22dafd0a10a0a11b99bdd5faf22d9f199d6a6a0e0612f2d8f0e4b2a0a1d611f2d7f0e4b90dddd61fecad5faf2eca61fe20a0a001a1acaca1e9b2d6f5a49b20a026ad8b2d22d5f5c8f44245a5a49b6a9a6a6ad9a0eda2da2d2609f3b0e25f9f21a2e22d4f22d44266222c2c225eaf6622c2c4e26a6a608feffed449920e2c3b3b2d2f647b7b0e32607f22d1f0eaa2a4622dd2ddada2d3b0e23e0c003b22d0f2602f5e9f0eaa0e6a2cff2603f2601f65eff5e8f0eaa0e7beefe19b9b2d006a6a2cdf0e4b4bfe4bfe4b4b2ccf6432d337b7bd2cbf0eaa2cfe2cfeaaaadd46fe8a2a2e46fe0e8a5e4f8a00d0e8a5e7f008a0e7b5e7c62fe62fe1e06b7c0e6a0e2bbbb0e2dada1e06b221e6a1e7b5f9fda27b7bdd25f8f221a1a0e21eda1e3ac26a8b2dd2ddca0d3b3b232a8a2a2a1eaa0afecbcb8b6b05fe1e28bacd228c8a5f5f6ad2dfafa8b2a12a7c005f4f5eac22dd50e8b20a0a4e4991eda9e26e5a4319e24e6a0a0a3e60fe6e24e95a1e2be96a0a1a1a6a996a6aaecb5e9d91e6a06a998ecb442e6a0e6c1a1a996a6a0a0a1e2006a6a0a6a11e22e40e2122d442afe0e22c225eff442afeda1e23eda6e2d0aee20e41e21be4d449942444e21e4ae22e422449e247b7b4e47b1e2,0x9ad2dadad24d26a621f2622fda263cf5fef22f6f75a5a45eef1744260df2f5f6a21a1a70a75f2f30a0a261af7bd9ada2d22f4f5dcf442637f5a5a49b633f2dd2620f260cfda2da0e2d2d5fef1a1a0e2dada44225f1f22331a1a77d7761ff0e21771e2d1177d260bf345dcf77220e5cce26a6ada26a6a633f26a6a1a2e22f2f2274421e6a05e21e6ad221e6ad20e6a260fe60fe25fcf22f1f15a5a45edf174422f0f21a1a70a75f0f00a0a0e2630f62efda0e2d5fcf2a2a0e2dada1e9001a1adda0e22e92262ff78e2d1177619f260af045c8f1e5cae2d22edf6a6a0e04e7b0e0efe60fe60fe0e13fe113e36b13fe2e7b2e13fe1e6a7e7b005e13fed2ebfd5a5a41e6a0a123e6a1a001a62fe62fe2eaf62fe3dbf5e6a001e62fe1a1a3e7b2e9f1a1a000e6a4e7b0e8c0e05fe62fe62fe0a0a1e01a1a7b7b3e6a5e7b01e6aae05fe2622fd2e7f75a5a449916a622f0e6a615f60fed0e6addd6a6ad00410f60fe60fe2e6f60fe3d1f1e6a5f3f9d774471e6a001e60fe6b410f26a622f8b2d22e5f1974477446d22e4f196a6a0e07e92e6a96a993e60fe0ecb0e6a2ecb6a1e26a1e29bfe2e22e3f221e6a04e23e6a3e7b0e6a2e2f15a5a42ad28b8bd24d26ad6ad2261ef6ada20e6a1e2d261cf6a20e6a1e21efe2e22e1f22d44261bf6a26e6a04e2d2e0f2d000e6a22d6a1e7b1e20e8c0e2dada1e91e06b0e2d6a23e6a5e201e6a0,0x5e4a3e03e0b9eca00eca140e9a2e4133133be9a1e5bd6e5b64ff2e5b34420e5b2c3e31e9a1e5b2fbf20e41e9a1be44e1a3e4a0e40e399204a4a2fafae40e3b4efb6e33e41e5b64effbfb3e342efb2e3b003e4d5e4d1e32eec3efb6e21e00e5b4e30e19fe9e364bf1e3bbbb3e33ebb2efb220e0bb5e38e01a0e364af331e9afbd0e344720e3649f0e32e9a221133222e39a4e301e1a00b8a044770a0a774a4a200e1a4e01a1a0e00e1a00e1a2a2a3e0d2e30e1a6e01a1a0e0d00e325fe25fe3e3220e325fe2e31a0e30e3b2a2a1e31e0d0330e25fe5e3220e02bfe2e03300e30b0b1e01e32e0b1e46fe1e02e8a5e46fe3300e31e0b1e01e32eec2e0b4e8a4e05e35e40e25fe2e4a1e33e0d7e40e2bfe0b0b1e4a24a4a7e03300e30b0b1e01e32e0b1e46fe2e0ec6dfe6dfe2e8a3300e30b0b1e01e32eec1e8a2e00e0b2e46fe0e38a8a6e0332a4e02e6dfe3300e32a2a9e03300e30b0b1e01e32e0b1e8a2e0d1e6dfed05e8a331e013fe3e04e31e40fe4e13fe0b0b0e728fe28fe001e1a0e0afe4e00e28fe772e1a5e0afe00d1e321e33e01e1a1e01a1a0b03e05fe1e0773e020e7d71e03e1afe4ecb004ecb2e7a2e01e39e0b9e57e0b2e7a3e0b3e5d22f9f6a6a0e0636f6a6a5a2e6a6e23e6a005e2635f21e6a5a3e2636f6a6ad22f8f15a6a6a0e022635f5a5a2e6a5a220e5a6a6ade23e6a005e26a63df2f7f639f5a5a46a,0x1e3bd1a1a3b1ad31a1a66df1a1a2e5b656f31a1a25b2fdf3e1a20e1a2c4e1add669f3bd2dd3b2bfeac0e3d331a1a0e33bbe33b3b33655ffbfb1e324e31a1a2a2a01ee3bbbb0e06b33e01efbdbe31a1a33665f3663f1a1a0e3ac00b8a1e1a664f01a4e01e1ad01a01e1a1afe6b1a1ad1a01a1e01a00ee01a7e31a1a3662f3b3b0e3ac662f3bac1a1a33dd3662f3efb00ee3ddacac0eacfe2fcf1e12a2a1e0660f6e322ae32e20e12e35e00e265ff3343fed22657f243fe0efb20efb1e22e374431e264ff4e32e20e11e3000b658f43fe65df656ffb2744779977421d00e289fe65af22655f289fe2e22e319911e264ef333e20e11e37efb00d00e3002e322ae06e20e11e00b0bd658f0d00dd0e0d03e61fe6b4e0dd22dd20b0e3d1e34eda6e302efb2e00e12e0330b0b0e06b331e07e30e6b2e033be03e31a1a02002afed0e21e05b22e01e22e0d4401e22c4e02e20e61e033009e3d2e0339e04e36b00a0a4e97e01ebb5e40ebb1e4a2e07e96b6b2e56fe6e04e5a0e0be90e6b1e0998e05e9d1e90e1afe6e0be93e0b7e61fe1ecade93eec0eca006eca336e02e32a2e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 := dS 1692 [0x4d1420350804d1aa4203508793914203608ea391420360839142036e80839141b203608afd1420367793914203508afd142035729b839142639142f8662a39142036082a2939142350839142033b50839ec420357c13f142035769391420350839142033860839142b935739142b935380829391423538081ce14203571ce14203538083914203510d083955d420357d13f14203571c391420350839142035e8083914201867391420185608293914218570ce142035739aa4203572839aa420350839426c03579a2f14203577c2f142035714208ed6614208ed567b8142bc037142bc0367142bc03560858e142035714203882f572a14bc035714bc035387142bc03538087a14bc035714bc031857142bc03185082814bc035728142bc035081459bc0357b8a8149a037b8c3e142037a8149a0357c3e1420357a81421903608a814036e87a8109203671fdd420367b8a8142067a814219035081fdd420357a81491d0357cd2f142035752da814205763da81403571f23f420357a81424903608a814206857a81420368508a814050d3571420783f35729b8a814207a81420f8673aa8140357170e42035769a814035769a8140353808b8a81403387a814033867a814b90357a814b90353808f9a81403387a814490338729a81403538081bee4035387c2da81403185081ca8140357a814035e87a81403185e808a81401866,0xd8aa420357b8142e9037142e90367142e903560882e142e903508142e903527e08bcd1420357bcd142e90350814203e6d57142e903e6d508142e90353808142e903185082814e9035728142e9035081459e903571982e90357142e90350a08142e903c8508cad142e903508b8d8142e90308d8142e90360882ed814203508d814203527e08bcdd814203508d814203e6d50828d814e903508d81459e903508d81982e9035086ad142e903508142e9035d5d08b3d142e903508142e9034c508b3e14e90357d8426c03572a1a1203571a12035387281a1203571a15920357b8d81a12037d81a120367d81a120356082ad81a1203508d81a1203538087ad81a1203508d81a12031850828d81a1203508d81a1592035086ad1a1203571a12035d5d7b3d1a1203571a12034c571a03d120357d81a03d12035084a1a1203571a12e90357d81a12e903508b3e1a1203574a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 2290) (nx := stop_x_6) (dH stop_P 1649 2239 [0xb215a5a474477171a1a71a1a2e5c0e7224e71a11724e1a10e727733001a1a5c771a1a2331e0337e02eac2e0333e040fe3e05e31e40fe0e200e1be01a6e064cf000e11e1a646fab00e1be3de03e31a1a337e05e31e1a2efb221a1a4e0268df66ef66df1a68ff75a5a4499771068df1e067df0ddd0e10fed1e0629f2e01e56fe651f0077442e06b0645f700e11e02068df67cf2a66cfd66bf5b21974477447710d00d66cf5e00e6b4e0be91e1afe4e10fece0660f00e29bfe2e064bf000e11e9bfe7a7a00e18e05e31e0d0d001efed688f01efe2efbd1e065fffbfb1e01efe2e0d440687f002efb64af000e11e1efe7a7a00e13e0d04e31e95e04e36b00d031e0333e03e33e2bfe2efb2202bfe4e044fe44fe684f1a44fe67ff67ef67bf1e44fe65efd44fe44fe303f1ebb3ffe2ebb1a1ad67af220ebb1a1abbbb083f083f7e06b2e03b3b1a0e01e1a00d1a083f0e1ad1a682f001a1a44fe65df220044fe302f5e1a9b1a0d0e0d0067afd1a1a0065cf10fe10febe01a1a1afe1afe65bfd0e1a1e01a3e01e1a2e0d66ef40fe0e0dd4e06b2e0d065af1ad1a02a6b6b1a1e6b3e05cfe301f11670f1a1ad0e0c659f0c300f1e1a9b1a1a0e3bd1a1e20e1a083f083f0e1ad1ad1a66ef1a1a44fe658f2244fe2fff1e1a9b1a1abb1a3d5b2d670f0e9a31a1ad366af33b1e5bd6e5b657f231a1a232321e31e5b2fef2d2e9a29e9a2c9a9a,0x226a0f69ef222e67a1e21141af4992001a69ff67a113e2419f417f0e23b4e27a227e600d03e3223e06e34e26eda4efb1e08a8a4e0208a1e30e27e00efa84fefafa20a0a4e4339e26e5a4345e26a0a2e6a2e6c2e1a4421e6a005e6c12e27e6d44d0e26aaf222e61e25eda10ee20e41e21ce099023e4a01ee06abf339eaa221eaace25e01e34471e26aaf4e3dd226a0f269ef330eda21eaade20044770a0a1000efe6a1f6a9f6a6f69ff8b212d03e343e37e49e23e0d6e42eda3e26e0d8e00efe0efed0e06a000efe0efed6a1f0d00d1e00ecade0d10eca0a10efe1ca9e30efed20efe331e2dd22dd20efe1e32e2ce3d1e2420efe6233be0330efe0efe1eaa0e8a001e0efe18a8a0e7c0331e00e30efe06a8e00e44fe5e044006b2e0697f44fe0e0bb0e01e5a3e06e5a3e56fe2e0696f2e5a4e0697f044fe1e0bbbb1e44fe5e01e4006b4e0696f3e5abbbb5a5a6e01ebb8e5a3e56fe3e068cf068df69af673f1a1ad5b275a5a47447711a1a684f1a44fe1a44fe1a1ad1ad1ad44fe68bf1e1a44fe661f2244fe654f44fe306f5e1a9b1a1a2268af1e1a672f21a668f1a5b5bd4e21a0e21e1a1e2650f21a1a64df111a3e2d21a221a771a77689f3e1a671f71a0e5c1e71770e9a1a1a11724e1a10e7277337653f1a1a5c771a1a2001a1a00e1a001a2e00e1a1e00e1a7a7a00e10e01a1a2e0d1a0e01e56fed1e020683f66ff1a1ad5,0xe0d02e613d0e3dd7e336fe6ccf3d7e233e21e3ddd1e36fe0036fed7736fed22110e36fe0e37fe0e136fe36fe0dfe6e37fe020e07c0b1e38a2e010e0d0e020e3d2e37c0e0fbfefbfe0dd1dd77dd237fe37fe7c7cdd009c9c1e7c9c1e7c42ff42ef01dfe6e7c20037fe0062fe62fe33fa5e03e30e36fed007dfe7dfe0307f01d6d42cf6a8a46fe46fe0efb8a0208a6c2f6b3f76aff5c71223326c1f42bf5a41a6adf4a0bfe6bdf2dada323326bbf1d6c0f1242af34421b41a6acf1b3c6bff6b2f21d12376aef3230c0c702e36bef0e36b1f0e5c3e232e20e15fe5ebc1a3d30e26eda5c7220024e31e22e0aebc2a0d00e26eda4e2429f00ee27a2207ee107ee61e1dddd2e11e21105ee2428f5e2d2e218e27a3e21427f5a91a6a9f10bfe226bdf2323321426f0bfe0bfe26bcf231dd425f0443b3b6a8f0b0bfe3e30e6a1e03e30e1cd3fe4b0e0335e02e32e0efe3e4b5e1c6bbf6b7f424f41bbb6a7f1b3c116b6f0e5a0022d16baf1423f30a0a21b91a6a6f13c1d6b6fd09900617f422f41ff013a2f1e5a00e0a00616f6a4f01194fe1d0e1421f0e0a6a5f15efd21420f3c3d1b2e3caca3e06e36b6b2eca6e61fe06b6bcaca11d41ef00a0a22a6a3f1b3c3e30e6a2e02e30e2eaea0e00e26e05e35eda5e241df1a6a2f4a0bfe20021d1241cf04421a6a1f1b3c1e1dd0e6261e2660e241bf418f0e2d4426b0f3b226aaf422629a9a,0xd1f30df7b6e6a74471e7b6f4f46f3f2e7bdd7b6f2f7b7b330d0fd7b7b1e0d0f7b6eff7b7bacac330d0f30cf6a744770a0a774d8c1dfe7c6a0a110a6a00e7b0e4334a30bf7e4337b1e4a220eac7b423e4d7e43347b1e4a1e7bacac334a30afd247b3006a6a0a1d337b7b422e7b5e3f2e62fe309f2e8c00d00d1e8c2007c55bf2e7b8c006a6a1e062fe308f7b7b6a7b7b2e6a4e7b1e7c0e6a88fe006aae7c6a0e6b1dfe7cd20eac1dfe7c6a00207c7c1dfe2006b006d1f0d1f26eef2337b6ecf1a336d0f0d0f06a0a6cff4a20e6b6a6a06b6cef4a37b46cdf4a20eac7b7bd33b6ccf4a6b6b6cbf62fe1e06edf002a006caf62fe37fe37fed20062fe0b007c1dfe6b7c1dfe6b6b6a6a0a0e03b7c1dfed3b3b7b7b48e3dd2e03e324e01eaa2a2a0e06c9faa0e00bfe0bfe12e36fe435f36fe02e136fe1e0bfe3e11e1cd036fe2e1c36fe36fe3e3c6e136fe113eca434f433f4eca1e12e636fe8a8a432f431f05e11e636fe36fe115e8a6636fe4e12e62e36fe430f36fe2efa6c9f36fefafa14efa2e1228e36d8f06d1f03e65e11e36e2f2e3223d21e373d31e26dbf2e36d7f36d0f33e1d2706dcf7736dff776daf1016def120036fed00d06cef01326d9f620036fed0d3d06ccf0606d6f6cbf12000e8a020fa36fe6caf8a8afafa1330afe3e04e336fe0d02e10e026dcf00d4e036fe6cef0d14e05fe03e05fe1e12e25e02e336f,0x5e314e055bf00fbfb1e09e7b006a6a1e0d1f6a6a6b6b0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 := dS 1691 [0x203c8571982035d1d719820c86619820c8567291982c85602d1420c86714207edc8571425c03c850861d1420c8571420c80a67ba14203c850879d814203608ead814203608d8142036e808d8141b203608d810920367113d420367d8113d4203608d81420365cd085dd142036779d814203508d81092035608113d420357d8113d42035085dd14203572ad814203608d8142033b508d8ec4203576be14203577dd1420357d87dd1420350869d814203508d81420338608175d420357175d420353808d8175d42035084dd14203574dd1420353808d814203510d08d855d4203575be14203578fd1420357d88fd142035081cd814203508d8142035e808d814201867d81420185608165d420357d8165d4203508dd2f142035728d87c420350828d8aa4203508d8198592357bad814203508d81420c86714203e93f5714290e0357d8142a2d357d814290e035087a2f14203576c2f1420357d814203d5d6082ad814203d5d08b3d1406e20350814297d0357b3d14297d03508b3d1d5e20357d814297d0350814204c6614204c5672fd14203577a14204c5714204cc857d81420355cd08d814204c67d814204c56087ad814204c508b3d14204c57b8d803d1420308d803d1420360828d803d1403508d803d198203508d8142035e82f08d814203d1e508b3d03d1420350803d142034c5084a03d140357d8142038b7d814206a57,0xf91420c8671424903d1d7142490c8671420307e571420c86857b3d1420c86714297d03c85081420493f3570b1420c8574b1420c867142038a3f57142015dc8572a1420c86714203e6e5787e14203571420c838671495d20c86714203f6e571420c880d57cc142066cc1420567f9cc14203508cc142490350829cc142057cc4b14203508cc1420353808149fe20357b2e1420c8671420c88a6737e281420350828142035d1d08281420c867281420c8560828cc1420350828142852f0350857e281420350814203e1e572814203e1e508fb2f2814203508145920c867145920c8560814203782f57f917b2035717b24903574b17b203572a17b2035717b203538717b95d203572817b2035717b592035783e120356f6d17b2035717b2035d1d717b20c86617b20c8567b3d17b203572917b20c857b2e17b2035717b2038a572817b203c850817b59203c850883e1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 2290) (nx := stop_x_6) (dH stop_P 1785 2270 [0xb0eac10a0a14eac9e0c30c313f44acacd36e1f0c41e33b3e03e31e3bfafa0c0c0e11e016f1f08a8a16f0f0e8a066111e63efa436f88fe0efa88fe2efa11660e88fe6edf88fe88fe1efa3e106c1e11fe6b6b111e6220622e022e0220e0d4402e62e02afe06eff00e24e614e40a0a8e5a440e1a0e4a8e36a1e0a774421e6a1e5a6a0e1a5e11fe6b6b0011fe312f4e3cbcb3e00e32e11a2e02002a6a6a0e06e0f11fe00a0a4e9ae016e5a05a1e4a3e00a000a0a5e00a0a1e1a442e00a0a0e4b6e015a96dff1016def11e073fe007b705f0b7b7b10a0a15e7b001e7b007b7b1e72fe7b7bacac0072fe311f2a00704f72fe5e35e4d0d02e62002a7b7b0e06ddf72fe10e4137e6d44d700f346f4f435e6dce634427e62332321e6310f21e41441be473fe73fe49946fff0e43e60e39921122630ff33dd0e30e973fe3e31130e0a2e3ccfe4e3440eaa3e373fe1e42233630ef44ccfe2e41e73fe0041e00e65e373fe73febe3127336dcf4a11e36eef6d5e35f8f0e3d4433e26fbf36ecf36dbf234e61e04993226daf63226d9f69e02e273fe3e020e06d8f0c6a336fcf2acac6fbf336d7f0c7b16d6f0b6a0e088fe0acfe0e37fe0e037fe0b6a06b0a0a6b6b0a6d5f0bd33b443b3b46d4f0b037fe0b7bd33acac0e7b443e38c8e06ebf8c05e35f7f3e04e31a0560f06d3f4bfe00d4a1e05e35f6f3e04e373fe055ff06d2f2cfe00daa1e0,0xda334d3714f1d12446fd4431b43c1b70df212370a7702f1a6f7f73d770c11e670cf0e60e20e622445f2274471e2701f26fef0e21a575f6f6f1a1e2d2d0edc72e30fed7770bf0e5c1e70e24fe5e30fe1a7d7710e7277337706f5fff444f5c74430fe30fe16623776fdf75c40127335a46e7f4a01e370af771e35fef330e70ebc112e31a3d32770e11e31a6f5f75c3371a011744770a0a77424a1e30fe718f2e24feae30fe2a7d7710e727733005fdf443f5c74424fe24fe6623775c41e35fcf2e04ebc112e32a0d02770e11e0442fd5a5a90bfe122717f2330a715f31d441f45a5a4400bfe0b5e323e02e32a2a6e9f4b00e4b1e0333e00a0a00bcbc0e3d2e31e8c2200e11e06ad6a6a0011fe317f0e6a3344222e8c4e11fe0e6b06a6a6e5f11fe0a714f440f1b43c1b10e5a45a02d43ff713f0a0a31b93c16bd6b6b712f3e6b774420e6bfafa5e66fe711f05fbf43df066fe316f996b6bd043ef0d6e4f66fe0a3e35faf3e04e30e6b0efa00e12e06bca143cf40a0a01b43c1b5e321e04e32a2aeaea00eaa1e03e31000e0a2e3ccfe2e30e8c0e200e11e01e7b3372fe315f10a0a12e7b2e8c2e72fe220eac37b7b6e3f72fe443bf40a0bfe03fe03fe0a401d1243afd4403c1b1e1dd0e6d66000e6235f9f439f437f36314fd44d709f3b707f46f4f46eef3b221a4cdf6f2f1a7a7a6e2f4e611438f4994708f47a63b3bddacac3b3,0x2df221e45b4e00a020218ad00d1e174af4b0f0e62afe6d672cf66dd6600631bfd44d22749f0747f0746f22afe2afe2e62200211099020d7b745f0eaa7b7bd01d569f4aff7b8a123e0d0e46efbacac2efb24a4a5e0d18a2d00116d110e2afe0e6d442afe222afe2afe73ef02afe2afe62afe0e6d672bf3e6dd660e0202631af11d099024e0d7e425eaa24a4a3e04e40e4a3e06e49095e0afe1e45e6d3e490991eabaecb2e473cf1e71e07e4995e6c0e9d0e92e1c7e9005e1cbe9000e973bf4e4a6eca2e4d0020e4d4e49008e17fe2e6739f62e8a09902e6739f005e8a66739f0e609902e6d0e6aefa1e68e49905e601ee51e4a3e7aabab4aab4a3e500730f08e35e4d0d04dfe4dfe0e09e4d00d14a4a5e0730f1e22e40e2600d44d0e272df2272cf0072bfd5e272af6e2d05ee20e41e2dce099026e4a0e08e25e35e4d0d02e62e0221e4a1e24e066de37e42202fe4a4aea5e0d6e40e25b4a4a5e3d12002d200213e0d0e43e620e022006e22e64e2be4d000b103e2dada3e012e27e6d44d0e2492f222e61e2664e25e6d05ee20e41e21ce099020e45e60eda08e211e2009900e2491f11ee208ee61223e425e46e20cfe0cfe6e02afe0725f00e20e66e04e0cfe5e32ce3d20021ca6e01eda9e27e32e20e91e21be0724f002afe20e9dada3e24e94e0d27fe6c200270ef7703f1a6f8f75c13371a3447f71df5a5a40bfe4a717f2da,0x3e4758f6e41e00e6220e013e0902e4a1e05e4766f1e4d8e03e420e0768f2e0757f00994e43e03febe0d7e4d000b0b1e4a24a4a5e02e610e0d4e418e49756f00d442e673df4a4a0e01e92e02e4225e44e21e411e02afe0764f00e25e6d20eac0072fe72efbe4221eaa3e25e016e09755f8e03315e406e4754f6e41e00e416e091e03fe2e0be40e1adada1e4a24a4a6e0220e4115e42afe2afe753f4e00e40e02e92afe2afe6e95a5a004a31df0e9220e9763f3e92afe2afe1e4a220023e0d7e40e19fe111e4a24a4a5e300f5fe08e37e4211224a4a0e11e03e9dde900752f4e4a3e909921b1b001b31cf1e12afe0e420e0761f3e02afe2afe4e43e03febe0d7e40e19fe0b0b1e4a24a4a6e0226e419fe19fe5e42e19fe0b0b1e4a73af4a4a2e42e07bd7bdd2afed2afe74af7b7b2afeda1e2dada6e2d04ee2d3e20e7b222cbe2755fd7b758f7b757f754f2afe752f2afeda22eda2d6e270e12fe2e23e0d10a755f20e00a12d2d10a19917b7e25e0d2e7bd2d10a10a0a1d19fe10a0a110a22745f7b10a0a13e2000e7b01ee21e4226e42e21e42c3e02e22e5b2c0000ee43e202244dada2e23e02fe7]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 := dS 1710 [0x122d20357b8122d2030a7122d2a2d0357122d249030a7ba122d20357122dd4d2035728122d20350a082dd120350a761d198203571982030a67291982350a7ba19820357ba19820350a08198d4d20350a087bd55d4203571a23f4203577bd142018679be1420357b92f1420c8d571420c8dd3d577a1420c8d571420c8d18570be14036614e2d0366c2e14e2d035714e2d03d3d57142e2d0367c2e1420357c2e142e2d0350814203d3d57142e2d03d3d5087a14e2d035714e2d031857142e2d031850801d142068571420483f357ac2f1420357d92f142035701d69142057142034a3f5701d142080d57142163f035701d1420995701d2814209950813e28142035083ae1420357283ae1420350814353f20357142d73f0357142490332e75c2f14203572814203532e081420393f357f914232d0350814232d4903508392f14232d03508142dfe32d0350813e142035714afe203574b14232d035082a1432d03571432d03538714232d0353808281432d03572814232d03508145932d0357142fbd03c8508142c73f0357142b53f0357142a6e035771d142035771d14203c85081420c8d660b1420c867142190c867791420c867ea1420c8671420c86e87141b20c86710920c86689420c866891420c867bb420c866f6d1420c8671420c86d1d7142190c857791420c85608141b20c8560810920c856789420c8567bb420c8567,0x142973f0357142ffe035761d14206614219030a7142a2d036714203a82f57f5d142a2d035081420793f357147fe2a2d03508180e2a2d0357f961d14203761d14249037f8e142030a71420680a614203680a72961d14205729142a2d3572a2f1420357b8ba142037ba1420367f9ba142037ba1424903729ba142035089cdba1420350814203c72f57148fe20357f5dba1420350861dba14203508b8ba142030a08ba142a2d03508ba14249030a0861d14d4d203508b814d4d2030a0814d4d2a2d0350814d4d249030a0823e1420350a087a61d14205714203b72f579cd142035714203482f571420180a67ba142031850861d281420350828142030a60828ba14203508142b9d0357142b9d0350a0828142b9d03508f82f2814203508281420352c3f08f5d1420357f5d1420350a08f5d281420350861d145920350814592a2d357dae142035728122d20357122d59203572dd12035661d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 2290) (nx := stop_x_6) (dH stop_P 1898 2314 [0xf0e1a112200276bf00d736f20029e1774470e2d222e11e25eda12ee217e477df4760f4e4773f40440e6326f0010e412e42afe4d424a4a1e60e244d04419e420e4768f2e477cf475ff44744f74bf442afe1e44e6242772f4000e704426325f77dd12fe12fe42afe42afe75ef582ffcfe776ffcfe734ffcfe728f1e7fcfe324f2afe2afe21070227d0074bf440efcfe220022e41e2afe6e45a5a2afe449f4a323f4420e4763f3e40e2afe24a4a1edb0e244d01e4f5fe1e421e461e4d4e404fe0e42afe75df42e1b24a4a3e4d4044242441b1b654f448f1b322f7709df09df2afe440e2afe04fe2afe222afe2afe761f02afe2afed000e2afefdfe775ffdfe733ffdfe727f1efdfe1e70202fdfe321f11e22e40e2122d44d0e2581f2274ff66742f65e2d6e2771f05ee20244244d44d2e4744775cf20580f0274ef00741f1e58fed2e58fe731f2e58fe726f1e58fe2e20e022e0d0d0d2e58fe00e22e020da20e00e200225e020258fe58fe0e2320f1e20e0cfe223e02afe0d00e20e61e09e474470e257ff2274df44740fda1e25eda6e20cfe04ee20e414e4220024411e2730f220e04e25e42afe0d00e22eda00fe002210e0227e4d002afe20dada3e23e40cfe0e04e213e04e66e4975af0073ff3e45e07799fcfe00e04fe1e79900e1ffe2076af0e41e21ce4d499423e4a3e48e2ce4990759f3e4a3e46e0ae499423e4a3e48e2,0x3e402ee22e44e27e42e26eda793f05e4780f6e40e2441eda1e22e4ace22e44e20e4117e46e2d04e4660e41e24e40e2446eda8e2be11e23e108ee205ee9a9e1774470e2792f222e11e23e114ee20e42e27e47e23e4d6e40e2441eda1e20e03fe6e21e134471e2780f2791f21e174471e2790f278ff24e12108ee20e42e27e4de24242e23e4780f6e40e2441eda1e20e4a6e2d24224dada2e20e42e27e47e23e4d6e45e2444eda6e2d1e242267fe67fe2e492e49900e4a3cdf10e478bf44117e4d478af43e62e4118e4332e03fe7e33e43e39e40e1a6e6c5e31e96e38e1c0e90e4686f532f4a3abf0e4004e4787f40e1b440a0a440e9be33eca6e30e41e900e4a393f0e4117e40e29fe1e4a0e72e4119e40e1c44ae17fe0e44e2cfe44ccfe5e4784f2e2cfe2569f786f78df43d1d569f785f444e30a0a18efb6e8a3440e30a0a15e3440eaa8efa4e4116e43344aecb5e4d2e48e34e42e6c9e4335e6c43342ce433442e72fe6e7c1991330e92d0e39910e93991990e3d0a788f1c1c3e31130e0a2e3ccfe2e3445e8a33785f330a0a13e3440eaa8efa0a16c6c5e92e1c3e94422ae91eca0e9d94ecad330eca0a199e3990e3d29fe29fe0e8a1e31d29fe2d8a8a44331e90e329fe445e376cf201a1a001737f4e4116e49900ce2de40eda8e2be41e1a750f002a00101002025e041fe0a0a769f3e9d729f00d327f1e0a1e41fe1a1175,0x2334a330f440e1a2e41e340a0a44de91e1a1e4a990e4992334a32ff447a9f3e41a1a44334af0fe7e431e4a2211200ee98e0c991992334a32df3e9dbe93e1a20e1a61e4a7a4a4a1e9441e34a32cf1a41fe41fe331a1a7a8f2410e34346d101fe7a7f337a4f291a0e4b6a6a6bd2e6b774426b6b1e1a005e66fe7a6f6b6a6a6b6b0066fe32bfd6a66fe79df1a1a572f6d4b2f6a8a11fe11fe18a6b6ad1a1a6a6a0011fe32af0e6a774421a1a000e11fe220e6a11fe79cf6b1a1a000e1a10e343411a1a001a1e91a0e0a1a0e1d1e01329f6a1a1e6a0011fe328f2e1a4421e6a0e1a1e11fe220e6a01fe01fe0e11a10e8a3e11e01fe1a1a115e8a11a1a4e10e18fe01fe01fe1a0e1aefa1e7abe11e7a1e1de51e13e7aabab4aab4a3e120a0a3e91a1a0e4a9e26e5a9395e27e37a1f0079ff3e13e22e0be91e1a79cf001a79bf14a1e1becb5e9d1e97a0f0115e0d0a0ad0a0a79af0e6c0a2e6c2e1a9921a1179cf005e6cd3e0a77992d110e1a799fce17fe1d00d5e92e1d1e0d00d1e07e13e2798f1e4797f2e4339e26e5a434ae21e9dbe30e1796f3343fe20e9112e22e10e94e322d33e211e9795f3389fe29112e22e10e97e32e16ad6a6ad1e6a2e6c0e6a774421e6a005e6c0011fe6c6b006a66fe17fe227e0793f1e42a2a1e20e01e24e4117e402ee21e11e70e44e244794f0e4780f4e49a9a22790f78ff7e2d0e43e0c2e24e422,0x1e31ae5a441e3448e37c0f7e5a10e5a0a7e31a1e3443313323e31e0a7bff2e0a7a8f331a2e0a2e68fe798f2e68fe3e0a2e323268fe68fe22338f22e0a441310e37a9f4d31e4a22130e00fedbe90e11e97b2f3391a1a3e95e33e912e9660e37bef3e391a1a7a4f331a0a0a4e12317e33e0d7e4d000b0b1e4a24a4a9e011fe7bcf1a1abe90a0e06a0e01a2e4b2027e07aaf6a0b7bbf00ee97a3fd00d79bf1cb116ecb0e44e32e40e30a3e40e21e41e37b3f2e46e36e45e37acf7e03e3d99766f997e17aff7adf059af07abfd99d5e17a2f2e1dbe1d099dd2e062cf0413f1e1337f11e9d0e3766fae97aef33992e5a5e10e98e3797f325e314e40e30a3e41a1a0e00a0a3316e5a9922313e32e90a0a331a1a005e36e5a432e4a1e31e6a0011fe336f1e41fe1e6a000e11fe220e6a0a8e6a0ad6a6a1e1ad796f0a0a41fe724f33d335f2e1a7a9f41a41fe41fe1a1a117a4f0e1a11221126a6a0011fe334f442e01a1a4e6add4e6a0011fe333f3e91e06a795f420a6a0e31a1a40e1a33be42e1a2e4a440442334a332f6a3e1a774426a0e1a5e11fe006a6a6b6b11fe331f1a1a000e1a6a333b3b41fe41fe011fe7a1f6b0a6a0027fe6c0e1a0e6ad011fe7a0f0a246b330e41fe406a0c79ff007aaf6a6a1e66fe17fedd6a6bd0b79ef6b0e6a1e42]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 := dS 1701 [0x7b81426c0371426c03671426c03560848e1420357c1d126c03572d2f126c03571433f26c035725d426c0357a0d126c035708426c03577919820367ea198203671982036e871981b2036789198203671982036d1d77919820357891982035729b8198251982f8652a198203672a2919823571982033b571ec9820357691982035719820338671982b93561982b93538729198235387fb19820357fb19820353808198203510d7155d98203571c198203571982035e87198201866198201856729198218565a198203575a198203185084a281982035081aa9820357281aa9820350819826c035702d1092036702d55d420357fbe142035702d142018673ee14203573c2f142035714207ed18571425c0367d9e1425c0350884d142035784d1425c035081420302e571425c0302e50814226e5c0350814d1425c035081425c031850870d1425c03508fb1425c035081425c03593d08f92f1420357f3d1420186714203382f57f3d2814203608f3d28142039c081fd281420350833e14203572833e1420350814253f2035714203cd662914203cd5728142033cd50814592033cd508142e62f03671a2f142035714203982f571420593f357b814264d03714264d03672914264d03508e7e142035714203582f571fd142035714153f203577a1464d03571464d03185714264d0318508281464d03572814264d03508145964d0357,0x4a2814292d030828142038b7281420358b084a28142038b084a28142b7d05082814206a5728142036a5084a2814206a5084a28142c935084a2814e90350828154d203574a28154d203508b81aa420371aa4203671aa420356081aa4203538081aa420318508b7e142035745d1aa20357b8281aa420308281aa4203608292f2814203508b7e28142035082845d1203572845d1aa20350820d1aa42035081aa420359c08fa1aa42035081aa4203995084a28aa4203508b843d28142030843d281420360820d43d1420350843d1420359c08fa43d1420350843d142039950843daa42035743d28aa4203508281420355b3f082814203972f5084de49d203564de149d20357cad603f120357145921936763e14203671095920367891459203608bb1459203608145921935763e14203571095920357891459203508bed14203572e2f1420357142060d66142060d567f3e142035]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 2290) (nx := stop_x_6) (dH stop_P 1985 2489 [0xe0a1e01e438fe0e43303fe340f9e40e38fe2e03fe38fe38fe993e41e71e41e303fe33ff0e416e41a47d7f47a03fe03fe660e03fe991e4330c33ef8e42e3b2e03fe002331e12fe2e30e70e27e341e72e30e4660e4115e4220e42a44221e34a33df3e1244227e0f47def427dcf1e1777daf7d7f0e1d3e17d6f725f321a1a33133cf7ddf217d8f1e4d3e47d9f0e4a0e4d334a33bf7e40e32fe1e4a22002dd42be4331e4a440442334a33af247dbf3d2d138fe4dd21d12fe12fe44d244142d1dd1d05c8f0ca1ca006b6bcaca144bfdd1d0e11feca0339f223e09e99e23e9222e94e21e97cff0e97c6f4e99a0e1a7c3f1a5e23e0d8e95e26e0d5a5a9667caf9a7c2f7c5f27cbf21572f7c1f7cdf0a0d572f6d1a990d6e04424e10fe6e8a09901a2e04420e00e1a0e4b8efa7e0a0e21001e0a0e27c6f227caf001a2e0a3eda6e20a08ee216e5a009e20e0a0e42e21d05a5a00211a20025e91e27c9f3e5a97c5f991a0e902ee25e06e5a05a05e23e4d7e4d442a40eda1e20e4aae2be9004e11fe6e7c0e07c7f20222e022000edabe28e01e0a1e27c6f21a1a7c5f112e1a7c3f21a7c2f2e1ada1e21a1a8e2009923000e9d3e42442e27e49e23e0d6e44e26e0d3e00a0a000ecc00d41e0995e8a01e1a3e044200e1a0e4b8efa2e92e23e91e21e9d4e93e2990eda4e21a0e21e1a0dae0d991a1a0e8a1e00e1a00a8a8a9901a3e900e1a5e0,0xe92e89fe0e0bfe989fe48df10bfe0e10e5a1edb7f5f0e92e122332e915e4d5e4d1e45eec3e4c0442ec48cf4c0bfe0e34e4b5e36a6a3e4b2e1c3e30e1cd3fe4b0e0447f4f1e47f0f2e945a41e08fe45a65ef48bf08fe3c0e41b1b1e42e08fe7eff0e5a3e08fe220020e91b1b1e9d3e94e17f3f1e912e90b115a0e95e139925a965df48af13c0e1d4e97eff9d991e15a995a09ee15a995ad9914fe65cf0def14fe489f486f14fe1e194fe15e913e911995e17eef9914fe65bf488f115ef99d93e1b10e90e199115a93e139925a965af487f13c61e9d0e92e12e32e10feca3e06e36b6b2eca0e12e0d9006b6bcaca15e42e08fed3e45eec3e08fe0992ec485f08fe3c3eaa1e05e3223eaa0e20e02e30e2eaea0e02e494a4a659f484f4c0bfe8e43e0bfe220023e42e4cd3e47790e4c2e3c0e4c0442658f483f4c3c10e4147e6dd44d43fe5e61e7abe6d4427e7f7e5f2492f421e6657f43fe2482f47ff2661e7a0e4ecec44100ee40b499422445e6499200656f481f67a10e414499400ee649927e6f7e4f2491f42655f89fe2480f47ef2660e7a08ee600d02d2e31e23e06e34e20e11e0dd2331e2688fe8a01d6d47df6a8a11fe11fe3300e30daf0daf3e10fe6e30e6b1efb0e8a008a8a2e00efb8a00daf208a0e32e02e31efa4eaa3efa2e00efa84fefafa4e4771e03fe7e216e41a17e1f10e2660e70a0a337e03e42a2aea1e03f,0xe9a49cf9a9a1e6346f61e41e4cde47e1a4e4c994001a49bf6345f00d02e30e3b3e04e30e13e3b20c0c0e14e0804f335eaa27eaa200eaa1ebb00344faa335e01e34471eaa73ef4e30e9a1eaad4eaa2323d1e31e1a33343faa30044770a0a100aafa120fa342fd3e429fe29fe3e37e47b7b3eaa3e31e05e322eaa1e0b1efa3eaad00eaa331e05e3fa2eaa1e0b000efa3a3a0eaa331e05e31e3a000eaa003e0b0e3a3321e00efa3eaa1e3afafa331e02e31efa2eaa1e0b003a3afa3afafaaaaa22e4b7eaafafaaaaa2e3aaaaa0e0b0efa72ecc7fcfcccc443fe1e77ebf47eaf772e47fe728f47fe1e70e12fe5ecc41e7223321e47fbf0e41e43fe0e42e39fe443fe49af39fe0bfe447f6f2e40e43fe0e0bfe0e140e244d31e47f4f0e43e06fed3e47faf44770e443fe5a406fe06fe3e3c441e06fe34425a4661f499f06fe3c1e77f9f0ffe0ffe0e70e43fe7e9f443fe770e0ffe110e7d0ffe70e10e43fe0e76e0ffe727f32320ffe702e37f8f0e37e8f770ebc222e3726f0e232e20e15fe5ebc43fe3d30e20e11e322798f9e47f7f33d3343fe24133e240e24a4a0e34e20ecc1e743fe1e70e2ffe0e7aecc41e7220025ebc0e01e22e0aebc0b0d00e20e11e01e1660f2498f2110e7aae1de61e1dddd2e11e7a5e1d2d21e165ff2497f2111e7a1e910e91e43fe990e0bfe0edb943fe48ef10bfe0bfe2e92edb7f6f0e96e12233212,0x1efb747f5e30eac2efb222e3601f2e310fe10fe8a044770a0a774a4a200e6b0b0bca0d0efb0eda26e33e44efb2e4a3e31e02e32e8a7c7c08a8a2e02e1cfe0efb01fe02081af6746f0efb01fe3381ef23819f00a00e6b10fe10fe3430eacfbfb01fe01fe0d0821f8a8a4b4f4a2f00b2e8a0820f81ff00e01fe18fe18fed005e8a0e046fe46fe08a10fe10fed00e6b10fe10fe0a0e10fed08a0fbfb01fe32d22fbfb40efb01fe08a38a4a3f6f0f8a8a281af5e9f00281bf2819f6815f5e8f3310a014fe14fed006a6a00a4b4b6432d337b7bd34aaaadd46fe8a46fe8a5e4f8a00dd8a25e7f0d0e06a6a0a6ad337b7b42be65e3a7e15e33e3a1e17e60e3a1e0b333e15e31e3a1e15e31e3ace13e37c5e05e30e8a7c7c8e1d2e1a444e1a80bf41a1a0e0a2e1a6d811f1a6744f1a4a1f634cf72ecc3e1a0ecc743f5c1e70e12fe5ecc0e1a1e722332111a1a110e1a112e1a1e680af41a661a2e63e18fe742f1a4a0f1a2806f2d18fed2809f741f32313b3b3d318fe12808f740f49ff2805f611ad1a2d0c0c18fe112e6112e1a442e1a0e61a1a0e0a1a0e1d11a673ff1a49ef134af1ecc1a1e2ffe0e7aecc0e1a1e72200211a1a4e12e61a2e6aefa0201a1a0d0fa140a0a3e40ebb0e4a0e45abb49df4a348f11ebb6e5a3e08fe22002333e038fe3e06e31e38fe2200e11e04c4c1e9a1e6d4e61e1abe6dce6d44d807f3b473ef43b1e6,0xd083ef836f833f5dfe6a829f11fe11fed83af01a01a5dfe7e3f005dfe351f00a0a039931a1a000e5dfe4bfe4bfe004bfe6a6a0e4b0a0a0d0183df835f832f82ef828f5dfe4bfed0dd831f59fe7b01fe62dd073fe073fe59fe7e2f0059fe350f0990344373fe73fe000e59fe2cfe2cfe002cfe1ddd220eaa443d0dd6830f82df827f59fe2cfe0d0dddd182cf826fadfe4a3f0d06ad7bdd1825f11fe6f0f01fe01fe036fe036fe57fe2e8a0dd01e01fe36fe36fe006e8a0dd01feddd46fe46feae30e6b2efb220e0602f3e35e01e3823ffbd0e3447]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 := dS 1718 [0x4201850812d42038a577fd142031850828791420360828142036e8082810920367288914203608f7d281420360828142036d1d0828bb14203608142a1d036728142a1d036086cd2814203608281420365ad08a4d1420367a4d28142036082879142035082810920357281092035608288914203508142a1d035728142a1d03508a4d1420357a4d281420350869281420350828142033860828142b935380828fb142035081c281420350828142035e8082814201867281420185608285a14203508142032ad57160e42035720d281420360828142032ad50828142b935720d28142b9350828160e4203508f8d142035714e1420357f8d281420350828142039c60828142039c38082814e1420350820d28142039c08fa142db357fa4ee14203508139d420357fa139d42035086cd2814203508281420351b3f0828142db357fa28142db350828139d420350814209966142099567142099185737d142035737d14203995081ee1420399508592f2814203508281420355ad08281420996728142099560828142099185082837d14203508fa14209957fa28142099508b8287c1420308287c14203608281420350c3f082814203182f50820d7c142035087c1420359c08fa7c142035087c1420399508b84a2814203084a281420360820d4a142035084a1420359c08fa4a142035084a14203995084a7c4203574a287c4203508,0x58d142031850814203d6de87142080d66142080d18670b1420186714219018677914018667914201867141b018661092018668914201867f7d142018671420186d1d7bb14201867c2d142018671c142018671420186e871420d6d186714219018577914018567141b0185671092018567891420185608bb1420185608f9142018671424903e87142490186738d142035714203b1d571420186857fa14201867139d420318508142db493571420f83f357142db0186729142db18570b142018571c4b1420374b14201867142015d1857179d42031850869142018571420183867fb14203185085a1420665a1420567295a1420575a1420353808ddd14203575a00e1203575a142035e8085a142018675a1420185608fa5a14203508295a142018508ddd1420318508a2e14201867a2e5a4203571420188a67c2d12d1420350812d142035e80812d1420186712d1420185608fa12d142035082912d1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 2290) (nx := stop_x_6) (dH stop_P 2115 2548 [0x4990e39fe0e94666f4c1f4a35bf0e44c4c1e44e39fe1e4a22002339e00e0a3e33e4b6a0e17fe00e11e0863f0a45a41e12fe0e4c6dd0ad15a91860f0e15dfe0efe18a184bf06a6a4b4b11d110e3b4c0f6359f1e42e64bfffbfb2cfe440333e06e30eac2efb222e3604f2e00efb01fe320e45a5a4dcc8a2ffe2ffe10e39fe0a45a44e3b4a9f6358f440e684df5e64484df660efb8a020efb081cf10e4147e6d441efebe6dce6d44d858f857f4747f4855f1e6665f1efe603f4bef4a7f1efe1e6357f61e41e08febe4d44992e08fed44e62cfe2cfe499400664f4bdf6356f1e40e62e4ae62cfe2cfe2bfe4a5f6355f00d08e31000e0a2e359fe2e34eaa6a0e200e11e0d1e497b7b4d01fe01fe6d0e4040eaa40a10e06fe18a70a4114e61efe6d6684ff746f663f4bcf6353fd44d0e61efe1efe3e684af846f81ef81bf11d4d49942184df0e6d1d59fe0efe01fe01fe1849f022aaaa44662f4bbf6352f4411e4661e2cfe66d664b9ffbfb845f204b8f684cf3acac84af844f236b0a0a6b6b0ad24422410fe10fe14fe0d26b6b0e10fe0a10fe10fe0efbdd2acac0efb4fbfb845f06839f4aef6a01fe0e11fed3846f844f3d83af6838f4adf7b01fe1215a5a982bf18a06a6a4b4b6a6a5a5a982af149644a8f01fe68a022aaaad497b7b44a6f01fe6dd46fe0e8a842f840f83ff837ffa834f7c82ff8a46fe818f8ad04a4f6f1f816f2,0x86cf161a1a70a785ef44cccc86ef1874f9a06fe06fe01fe06fe06fecccc879f5a5a411e686bf0e61a2e674ff668f4c5fd01fe878f7876f0e0a873f71e685df4854f21a1a110e01fe22575f824f274ef316d101febcbc85cf3dd3877f5a5a47caf9ad01fe1d2d27a8f101fed33d2474df4c4f619ad101fe70a285bf2dd272e0ffe0e70e32fe4e0ffe77d786af1a1a441e0ffed74e0ffed7774cf3235c5c716d875f77853f1a1ad5a5a4865fdcc01fe47fe47fe863f101fed74872f5a471ecc869f1a1a770ecc74bf5c0e70ecc110e71a1a41e7223327d7852f1a611a4461a12fe12fe0a785af44cccc2e61a0e62e8a0e10e0a862f11e6859f4851f21a1a115e8a11744770a0a77406d18a10dd0771e32fe3e0ffe5e32fe86df7868f1a1a447e0ffe7cef77205c5c76866f71a1a771a1a0e2ffe0e74ecc2e12fe1a1a41e7220027861f7850f1a611a4486ef4991e06fe0ecc6d1864f2a5ad0a1e15a911e0a08a8afbfb0e6b5a440e12fe185ff18a4c4ccccc45a5a4111e63bd9a2e61a6d66867f4b0f9a4aaf635ffd44d4e60e3b2e6224cdf823f20e1d44990e4cd08a8afbfb0eac14e43e0a6e08fe5a5a3e4a1e5a44245a667f4c2f4a35ef333e06e30e6b2e10fe222e0605f2e0d5a5a966865f864f0e1d45a5a0e08fe45a1d0e11afe1afe4abf135cf0e1860f5a5a4e11e14fe10a0a860f110e10fe8a020e10fe081df40a0a4e,0x6dfbe425eaa2025e09e412e46e3b1e42e0c43b443b3b4e8f636cf45e0c443b3b4e7f6f2fe3e415e41a1a660e49001a4e6f699fe4412e44e1a0e4cf1fe0e92e40e9a1e44e4c1e1a771e4001a4caf03fecbfe4404fe04fe6e491e03fe2241a22e42e04fe7e4c1a1a3e04fe44001a4c9f4a367f1a1a440eda235e4bbbb1e1b0e488cfbb4c8f4a366f2ebb3e41e1b21e9a0e91e9a1be93e1a5a5a3e4a998a1f992897f91a4c7f4a365fd32440e260d0dd3b891f3b867f003b1e5bd2e5b7e7f2e5b02022e0609f24c6f021e5b364f2dd0dd001efb3b3b2e5b896f2e5b2c57df025e03b897f05bd0e5b4e0608f0e0715fe15fe3e01e63e07e6f00e2607f3e03efb2e02e3d06b0e44fecaca13300e33b3b1e0606f4e04e30eac2efb224e0d0331e25e05e31e3b0e00eda891f0dda24e0f88df1a3c4a03b891f3b3b890f03bd1e0cd2e5b7e5f4257df400e3b4dff3b35b363fd440e3b88ff443b3b4e5b7a0c0c2e5b44003bd004def49945b5b7a6d3301fe6ac3b7e4f3388ef0efb7afbfbd3b3bd330eac0efb23e4224e44e21e42c3e42c2c4e20e4220e4a33887f3b203ee42e2442e02fe7a3e4a1e43b3b57df40442302fe02fe362f888f7ddacdda2044fe44fe888f3bacacd1e0c2da20e3b0e24ddf3b0e2d4425b3b3b886f4429a3b3b0e65e23bd4dcf49920e5b4dbffbfb2cfe024daf0223acac0e40e21e4d40e2d3b3b4d8f3b0efb,0xd001e7aefedaefe7e8f424204580f43360cf4faf4d0f3aefe37ef223b4c4c04899f3b0d4470af1a4fff4d5f3d9a9a37a7ad2eaefe5e4222e46e2449a0e47c6f4e49a0e1ad0e1a7a22664e27a9f1e49a9e4d1e1a9a1e1a4e68fe7a4a4a2e40cfe0e421e34a37df7730fe30fe770eda2da22440e257ff40e24f9f4cff0e20cfe2d3b22780f422d4429a9a22dd0e260e27a1e2444c4c8e43b77443e4c044888f670f4f8f4a37bf5e41b1b1e4a224d22e40e3b1e43b41a4f7f4a37af6e42e1a2e03fe942441e4c1e9a61e4d3e404fe3e1a4e1b7a4a4a1e4d442891f41a4d2f4a379fae43e3b0e43e4c044993b3b4f6f4a378f10e43e4c1e40e66e49661e1a2e490066ff4f5f6377fae43e71e49903fe03fe74e1a771a8e43e7443e71e49977d4a71e41441be45e1a4eba1e4992898f41a4f3f4a7a00aefe0e94f2f20e0cfe1e77a6770e94f1f0e0cfe2d41ad67a5e4661e4001a4f0f6374f1e410e411e42e1a2e4c942408fe08fe5e48a4f1e47792e40066ef4eff03fe373f5e48a6f0e48a5f2e41e74990e43e604499266df4eef6372f44d0e41e3b0e5a3b4edf0c371f16e44e4c2e3b2e03fe0023e4d5e40a1e47743e06fe240e4c044266cf4ecf4af3fe2e61e4cd3e46e4c4e41e92a66444e4c9044d66bf4ebf636ff5e4661e4890f466af4eaf636ef0e44c4c1e43e62248a2f2d00eac0efb2433ae40a0a0e494949669f4e9f63,0x8aaf43324433226d3e49a4e43b3b0e40e4c386fae19e9a5e18bdfbe177447899f74761f471e11e9a1e1385f10e4c9a9abe48c3f49a9a2e1ffe2e9a7e4a443b443b3b443b3b502f4a384f17e48c2f1e1a661e48b8f48a0f41a501f6383f4410e412e49a0e1ad0e1a7a4a4a1e6224d213e40e63e4d0e48a5f2e48c1f48bff40e71a1a869f441a444e67a428b7f489ff470af442673f500f6382f49a44d44d44d2e41e69fe8bcf6e69fe7ebf77447894f4488af70ef446b3f1e69fe381f72e9a4404fe04fe1a442e71a4fff7d1a771e9a1adcccc9a0e1a0e9a7786cf440e1a69fe7eaf1e69fe89ef582f1a60df4d3f1a69fe380f1a1a0e04fe0e9a1a1a44869f0e1a66224d5f1a29e404fe9a9adb3e9a1e7efe8bbf6e7efe7e9f3e74473b443b70df446b2f0e9ad9a9a7efe7efe4a4a37ff710e4d2e4144144d0e1ad1a0e286bf441a63e7ad6e7a8b6f44289df893f2581f4270cf442672f1a24fbf4d1f22d1e7a77d]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 := dS 1654 [0x9badd1203574b10920367fd2f1420357179d420367c7e1420357e03f179d20357142033be8714203b6614241e03572914203b578be1420357142e4d0367aed142035714203d8d576be142e4d035081420193f357a13f142e4d03508b81ec420371ec420367c1d1ec20357a7e1420357b13f1420357dc2f1ec20357ff2f1ec2035770dec420357eddec42035725dec420357a0d1ec2035708ec4203571422ed035716ee420357142091e3387691420661421903387142b9036714242db9357142032b574dd142b9035081420293f357ede142b903508f9691420376914249037fcd142033871420683861420368387296914205794d1420357b8fb142037fb1420367f9fb142037fb14249037142035a3f5750e1420357fb35d12035769fb14203508b8fb142033808fb142b903508fb1424903380850e142035380835d12035387fb35d1203538086973d14203508b873d14203380873d142b90350873d142490338086fd142035380810995d2036704e142080d5767e142080d57142080df6e57323f142080d5704e1420357142d9d03670a2f14203571533f2d9d03577a14206857142051e357142a6d0357142490310d71e2f14203575be1420cd035081420e83f357913f1420cd0350865e1420357503f155d20357195e4203185081423ed03571523f4203571cc2d1420371425835614258035758d14203571425831857,0xf98914203759e63d142035081033f420357ab2f63d1420350819dade14203508142d0e035719d142d0e0350819dc4e120357791424903710924903678914249037b4d142068577ad14206857142068b1d5714dbd206857182d20685647d1420685792e1420685714206807e5756d14206857b4d1420357182d203685747d1420357142050d367ccd1420357e3e1420357e3e142050d35080ee142050d350814202cd3673a2f14203570dd14203570dd14202cd350814bfe202cd35081c5e202cd35714283d0357129d4203571420686614219f866791420f867ea1420f8671420f86e87141b20f86710920f866891420f867f7d1420f8671420f86d1d7bb1420f8673a1420663a3bd1420350807d3a14203508166d4203573a166d4203508f2e3a142035089b1420669b25e14203508142a5d03579b142a5d03508]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 2290) (nx := stop_x_6) (dH stop_P 2248 3119 [0x13e1a20e48bdf3e41a1a1e13e7474428d7f03fe03fe700899f7701e0c7700e3b0e00e15fe1ffe1ffe2e7d000e13e3bd770e11e00e41e900e4a394f7e40e29fe1e4a0e73e0761f7e42e19fe0b0b1e4ad4a4a1e00e40e02e0c1e700e0c70e24fe1ffe1ffe2e71e24fe2a3b3b1ffe1ffe4e0c4400899f04e30e3b2e0222e72e15fed000e13e3b2770e11e011e322720e3761f4e33e9a1d4e1230e71e31e1a11392f16e37e40e29fe2e4a3e31e11e33e11e3a6e11e3a2e12e499d4e49690f50cf6391f1e08fe8d4f44113e47e6d000e42e08fe5e42e1afe3e06fe1e49921afe50bf03fe390f3e42e08fe5e40e1afe2e06fe7edf4e08fe6b5f09921afe509f03fe38ff5e4d1e42e1afe0e4001afe508f03fe38ef335e09e40e38fe2203fe03fe0e11e00e49640efe0efe01fe68e44e3bfe2efb2025e0448c0eaa3300330efe8e03e37b7b4eaa222e0221e05e31e2001e33a3a1e01eaa1e3a8acf044233624334a444e4c6e40a0e39fe0e42e03fe992678f506f4c38df00ee4221c1c10e03fe20e03fe4e32e4c38cf445a442e4c8c7f44d0e0a7e41e0a5a441ad441a5e4ad4a44dd1ad4a1a1e0a5a445ad44d677f1a60ff505f4d6f1add4a4a38bfd03ee485ff441a70e4cd1e4c7ecf4e4c242710f446b4f0442676f504f4c38af3e31e960ef3e06e3205c8f0e200e11e03e48abf7e45a5a0e41a1e4a44895f4488bf675f503f4a388f,0x83f52ef13a7f7e93e06fe8f0f3e5a9864f2e11e97f3f4e06fe996baf3992682f52bf13a5f1ce90a0a0e5a95a90e06fe914fe14fe681f52af13a4f3e4d5e40a3e470e4c43e06fe21e4a7f2f4c4c044246b9f680f529f4a3a3f7f1f9008e3f2d1be90a006a5e4b2027e014fe99528f8dcf0e10fe0e5a0e4a0e45a67ff527f4a39ff441e1000a3e40ebb5e48e6f2e5a990e03fe0e45a67ef526f03fe39ef3e41e08fe00993e10e98def40fe525f139df1e91e1d998a4f99ae1dd99dd9e1d8e18e5f8e4f959af98ddfd99d1e167df694f615f524f511f415f1e139cf11e9d0e98a4f0e99e10e92a5a990e5a3e135a5a995a67cf523f139bf0e90e47f0f0e08fe6b7f67bf522f4a399f4410e42e08fe000a4e41e06fe0e40e08fe2e5a0e47eff0e08fe6b6f67af521f4a398f6e5a3e08fe220021e0614f8e30e6b0e200e12e37e03e38a1f0a0a1e3613f0e30e0a22f5fe6e32110e230e11e300612f2e31e12e34e0d34e0611f2e33e10fe1e00e49e34420e4a02ee3610f4e04e30e6b2e10fe222e0331e0ca5e06e36c6cca0e00e20fe0a51af5a4bb3c4a00e5acaca0e02003c10a07eef9008e3f6b6b1e10fe8e2f1d1e08e1f10d000e6b0e10feca2b2b3e3c02b2bd2bd000e2bd3eca519f50df4ecad3eca0020010a5a4bb425a5a335a22518f0e10fe14fe99517f8dcf10fe10fe0e6b10fe10fedd516f0e10fe6bd514f6b0e10fe3e,0x6bdf0e9a53cf9a9a1edb3b6fdb1e40e39fe8e41e3b2e4c2e0c443b3b53bf0c3b5f15e425fe25fe1edb7f5f4c4c0446bcf25fe53af4a3b4f3e4c2e3b00d06e31ae5a2e3b20c0c0e11e03e93e39fe8fcf0e99e9a0a0a4e39fe939929a538f13b3f0e40e925fe537f4a3b2f5e40e25fe1e4a220023e4d7e45e2bfe2e08fe242e08fe044245a2bfe536f4a3b1f9915a5a90efe0efed18e94e3bfe2e10fe2025e0998c0e4b2e08f8f6e36a6a4e4b222e33b3b003aff4b1e38e09a9a0a0a330e0a220e3763f4e31e9a211332230a0a8f7f3e31a1a333aef8f4f2e31e05e36a6a0e4b2e31e0b4b4bd03e0bd00e0bd3e429fe29fe5e37e40e29fe2e4a332e29fe3300330efe8e03e36a6a4e4b222e0331e05e30b0b0e4b2e30b0b1e00e1c3a3a0e0b331e06e31e1c2e33a3a1e01e0b1e3a00d08e33e5ad02e3bd1e0c0a1e06e30a0a3e5a2a2e0c3e31e1c2e01e30e3a1c1c2e0b331e06e31e1c2e30b0b1e03a3a0b3a1c1c4bd2e4b1c0b31e4b0e3a1e1c2e0b3a1e5a4b4b2a0e1c4a4a2e06feae5a40e08fe3e06fe5a5a442685f531f08fe3aaf008f2f9e5a10e00a3e310e0d0041fe41fe0221100220e07e39911e97e13b530f13a9f1e0a8f1f4e0a86ef441a2e0a2e1b7f4f2e1b1e0a714f446bbf684f1a61af52ff513f1a1e1b3a8f1b2e0a440e08fe0e5a08fe08fe4e1b5af5fe4d5a4d0a1e06fe9e90e11e9115a91e1a1e935a5a96,0xfe04fe1efed0ffe1efe5e0ffe0e1efe0ffe935f1e0ffe7f9f3e0ffe90cf0ffe0ffe6bff02020ffe3c0f1e1d2e1d1e1d44d923f02ee19e7a932f44290bf6e12268af25b3f22d1e7a00d70e070e0922fbcbcd1e07f8fbcbc44e0620f0e0222ebc905f00d002ebc1efe0d07a7a00e11e03e4921f3e40e24a4a0e290af44e2007c9f44110e4d44110e41efe2d27a22114e211e07bef1e0766f4411e0d5e4d001efe920f02e68fe7a5e4a7f7f02000e40909f5e03e791ff30feda20e30fe2e2443e25b2f2200d30fe27e30fe0e2d1efe22dd0e210e27a1e21e1dd1efedd1efe7e1d8e1dddd1e1688f1efe61ef5b0f5aef1efe1e13bef1ddddddae1918f5b1f917f913f912f911fd5afffbfb916f20dd01d6d543f6a6a01fe11fe11fe00d031e0333e06e30e6b2efb22061df2e0d0efb01fe020910fd2d001e1dddd5e1d8e10d2d023e120061cf25adf021e13bdf1dd0dd025e1904f5b1f0903f902f0901f5e1d026b6b00900f0b0e6ad6a7b3e6a5e7b005e11fe6b6b0011fe3bcfd2006a2a008fff11fe11d120e13e3226e08e2d0d08e10e1a1e03fe7703fe03fe1e716e40a1e72211a14e32e00e27e3205c8f22770e11e03e11e1a112e1a8fef6e31e1a2e1220e1a001a4e3d4e44e31e44e3432e4a3e35e15e35e1a6e11b1bbbbb8e41e9a2e5a9a53df4a3b7f7e0a1441440ace9a2e0a6edb7f6f2edb1e0a8fdf5a4763f45a717f44,0x8e7f771e24fe7b5f97b4f0e7062af5bdf5c70e24fe662e71e24fedd77dd0e710e73cef77447791af7cccc1e78d6f2e47fe0e74ecc6e12fe41e7220023e62e1941fde4974477440e67e19744774464a700905f772e02e3627f2e04ebc112e32ebc2a0d02770e11e01e93e06fe8a5f9e5a9111e94e06fe9399268ff5bcf13cbf0e5a0e468ef5bbf4a3caf8e5a3e08fe220023e3626f3e06e30e6b0e200e11e0900200d1995baf0e10fe2e9660e3768f7e39945f331a992e12311e9de38e5a432e4a1e36ad1e6a0011fe3c8f0e6a774421e6a000e11fe220e6a0011fe944f2a006a0b943fbe9d00dae1cc2e0a1ecc3e12fe0ecc0e1a2e2ffe1a1a202625f1a2ffe3c7f333e06e3d02a2ebc22002e3624f2e0ce193ef748a4f4791af748a5f475e1938f2e1d8e1933f74766f47905f74768f471e168df622f5b8f40ff1e13c5f6e1d174471e174471e1937f9e17ad2e1774471e172442768cf621f5b7f40ef1e13c4f1ccccd70ecc70ecc41efe41efe927f2ffe2ffe936f1ecc7fcf2ffe2ffe90ffcccc6c2f2ffe3c3f1efe1efe2ecc91afcc71ecc440e2ffe220024e40e1efe926f41efe5e47fbf08fe08fe90ef446c1f1efe5b5f4a3c2f448fcf442e08fed440e11e1efe7a4a4a2edbd244d01e42e4c8f0f1e48a4f43e4cd6e404fe0e41efe925f4924f4e4c7a5e4a7faf4c4c044290df446c0f68bf5b4f4a3c1f3e71efe440e1e,0x1e3630f5e3d2e36e01a1a10a6ad11fe11fe337e05e31e1a2efb221a1a2e01a1a0e06a0e0965f0b6a7b7b3e6a5e7b005e11fe1a1a0011fe3d8f6a002a00964f11fe333e105fe5e06e3d0d02e17793ef712fe12fe1e71a2e2ffe72e12fe1ecc440018e6938f1e4775a5a44991e13e75a5a449903fe03fe700933f30e00e32e062ef7e3660e0d1e07791af773e12fe8edf98ecf4961f1e70e12fe7b9f5c70e12fe662e71e12fe42e7d0072e499d4e49693f5c0f4a3d4f1e08fe8d4f6e477d4a4a2e08fedd44d0441e4c8a4f2e48a5f1e44e4cd2e49770e4959f2e4cd4a4a2e49044d692f5bff4a3d3f771e32fe8ebf98eaf0e7d0e32fe662e71e32fe41e5c3e77b8f0d05c5c70e1941fce18e9f1774474e1d8e14a74a70e17b7f1774471e1691f62df5bef414f7d4a4a3cef700905f772e08e8f771e07b6f0040e062bf0e00e15fe662e7d002e15fed0d0d770e11e02e492e49900e4a3d2f10e478bf6e4d4d4d4a4a114a4a0e710e0766f2e0768fae49d00d11e4ad1e4a3e00e40e0770e24fe]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 := dS 1100 [0x53d181d420308b8cdd181d420308b888d181d203706d142035706d1429a035084bd1429a0350853d142035753d181d4203508cdd181d420350888d181d2035714283d0367129d42036714219068671420f4d367189d21903671420472f3670b791420377914219037c2d7914206714cbd203671a5e420367142a8d036785e42036641d420366141d420367142583661425803671421903e8758d142036717d142036714274d0367109219036779109203671091b20367f1d12036631d1203660b8914203789142190378910920367f6d8914206772d1420367892bd142036081428c0367891428c036088924d120367142f62f0367142ebd0367142a6e03671421903d1d771d14203676dd142036709d140366145b03661425b03671429a066181d420661420f4d357189d21903571420472f35714cbd203571a5e420357b879142067b8141b206717d14203560814274d035608f1d120356b81092066109219035779109203571091b20357f1d120356731d120356772d1420357892bd142035081428c0357891428c035088924d120357b889142067891092035772d1420356081428c035608b8bb1420676dd14203560809d1403567145b035671425b0356084fd14203574fd14291d03508c9e14291d0350814291d96e0350845e14291d035080fd14203570fd169d4203508bde169d4203508f4e169d20357f979142037,0xb8142462f037b806d142037b806d1429a0308b84bd1429a0308b8142173f037b853d142037b8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 2290) (nx := stop_x_6) (dH stop_P 2408 2611 [0x41a1a7440e7989f178e15a5a47442985f770a0a70a0a3e7988f0e7984f0e7224e71a11741e72271a2d1e70ffe0ffefefefefe1e1a0e70e1a222e7110e7d111a1a0e7987f5e70a776af72d2983f722e16e6d5e4d44d19916497cf4421991643e15e4a1e21e4ad2e4a53fe4a4ad03fe4a4a03fe24ad4a4ad03fe4a4a03fe24a97bf79e2119e2d0e2330033871f2e0634f4e04e3870f01a2ebc223e0201a00980f0b0e42fe967f963f10a0a11e42fe870f11d0042fe7fdf1e42fe021a1a0042fef4fe20042fe1a0097ff42fe222e01e2005e27e3d0d0e00eda01e5c770e0633f00772e01a0979f07a772e15fe0e0a1e0d00d00223e15fe20a0a70a0e7d20e0a1e25c4fdce297af1171a7977f70e22e23fe4401e715fe15fed00e30fe0ebc1e15fe2d244220a0a440e7dd24fe24fe0a1e5c1e7225c3f20e71e24fe974f1a22972f96ff0e210e27a2e21e24fed22d21e24fe0cfe0cfe0e724fe77da2770ebc0e30fe0e24fe211e7d3e71a1a771a1a77ddada1e24e5cae2be1a1e7d3e79b9b779b9b77d79b9b779b9b77ddada1e24e5c2daae2d044770a0a77479b9b779b9b778a7fda2123e3631f3e06e30e6b0e200e11e096df00200d1d2005acf1d6654af0e11fed096af2d5c1f0efb3e7b0011fe3e0f1e6a5e7b000e11fe220e6a0011fe969f02a6a6a000b968f00e6a333e16e3d0d111e313fe06e12e47fe3ddf3e4000ecc4e1a,0x2327e37bff9e4766f1e49a8f3341a1a3e45e30a41fe0ad41fe92cf1e1a8b1f41a330a0ad7fef0a0a41fe76bf33d3f6f2e1a7a9f41a0e41fe1a1a1187df0e1a112233224fe24fe770e30fe8affda2da8e25cdf2270ebc1e20e24fe0e21a87bfd1a0e26eda974f2771a1a70e292af0eda1e23eda08ee209ee9a972f2779b9b70e2929f2779b9b70e2d22ddddda1e23eda1e2dada0cee296ff22928f34471e2780f2d287bf11d79b9b71e28aef28adf287cfdd80ff0eda2da2dada05ee23e125a5a0e1b3e1992f0e1a990f1aae198efce197ef1a1a976f1e1dd5a5ccf5ad697f1a636f5cbf5caf1a1e13ecf4e1991f5a5a98ff5e198df7e11e20e00fe1e10e0dd5ccf0d1e1d197df05a5a975f22e1002021e13ebf1e1be40a44770e41a2e4c240e4c0442695f5c9f4c3eaf13e49e62e13e45a5a4480df7442e7989f171e15a5a47442d7be4d000b0b01002025e0cc4e1a2ecc0e1a4e2ffe1a1a2022ffe3e9f331e0333e05e32e1a1100221a1a2e012fe12fe3e1a0e2ffe0e71e12fe41e72200772e12fed1a77d9a9a3e12fe32fe32fe3e1a0e32fe2e1a98cf0e5c1e71a1a77205c5c772e32fed1a1e32fe04fe04fe1e7d32fe770b98bf770ecc0e0ffe0e32fe002277221001e9b8a9f0b98af11e71e6be15e6de51e13e7aabab4aab4a3e52e12e0a98cf0a5e16e7a1e0a1e11a25c5f22986f2e7a8e1d6e1d0e13e49e62e13e45a5a,0xad9c0f3313133230e71e31e1a333f8f7315e4937f5e6938f1e4775a5a41a1a7440e79bff475e60e75a5a474429bcf0e70a77936f3e1a8bcf41a779bef1e7776f9bbf1e710e7221a1a11741e72271a298cf770ffe0ffe7935f3e1a8bbf40e1a20e78bdf0e7d111a1a0e79bdf5e70a7775f72d29baf713e6d4e6d44d0e68baf3e69b8f4420e6774f3e6699f25d1f26e611e7adcdc4adc4a224adc22986f226afe4a4ad0e2934f22d4a4ad0e28b9f22885f6afe6afe812f9b7f02ee268e2d9e20e38b8f1e3773f3363df0e314e39b2f1e30030e0a0e30a3e3933f773778b7f3811f32e7772f3340e363cf0e316e3110e79b1f1e3770a77932f0a778b6f77d0e21e7771f0e25cefd4e21771e29b5f1171a79aef70e22e23fe4401e5c770e063bf00772e09b3f09acf09abf770e11e0221e0d0097df000e2007733931f0e38b5f884fbcbcd3e363af1e30e30fe0ebc113e3883f31a2ebc222e3770f33d23d3b339aaf0c42fe979f42fedd42fe930f244227e0f4d1e42fe883f11d7742fe8b4f3342fed42fe7fff2e42fe76df321a1a3342fe3f7fd276ff233d42fe1a339a9f42fe03e38b3f22e376ef0e232e5c3e2d33223e3d3d0e30eda3e492ff3e41e27c9f3e5a41a1a880f441a1e4dada01ee20a2292ef1e0a1e27c6f21a1a880f112e1a8b2f21a881f2e1ada1e21a1a8e23e492df2e4110e37bef3e341a1a87df331a1e413133,0x110e3768f7e34d331a44131332321e45e31ecc8c2f41a0ecc77df47fe402f110e1a1e43312fe12fe74e1a3ecc93ef770a0e78c1f48bff1a1a41a0e5c1e777cf5c712e711771ecc443312fe12fe3e1a0e2ffe0e71e12fe42e71a0079a9a0e12fe992f1a77d0e04fe12fe12fe77cccc5e1a1ecc0e12fe774e1a4e47fe77bf323247fe401f02e31e1a8c0f30e1a332e1a8fef0e323e32e1a1133220e1a001a2e33e493df1e43e39fe8fcf0e49e9a444e39fe2439fe39fe434429a5daf39fe400f0a22e40e293cf22be9a2e0a3eda12ee20abb2e4d3393bf33be9a2e0a2e4ad4a33802fd1e9a1e0a9d4f33d3e31e9a3d4a4add1e09a9a0a0a330e0a220e3763f4e31e9a211332231e0ad0e377af4e31e9a3d4a333fffd0e30a8d3f2e49c4f44d441e0ad5a48abf41ad441a2e0a2e4ad4a44dd1ad4a1a1e0ad5a4779f45ad44d69cf1a63ff5d8f5d3f1add4a4a3fdfd3e4d0e493af2e43e06fe8f0f3e5a4874f441a70e06fe44d1e06fe801f4e06fe2406fe06fe4722f446c6f344269bf5d7f06fe3fcf8f1f406fe06fe9e48a4f1e4775a41e1a3e435a5a469af5d6f06fe3fbf03e38aaf0a0a3340e3778f3363ef0e30e0a22f5fe0e323e32342fe0e230e11e332fe32fe770ffe0ffe3e9a0ffe9c1f0ffe0ffe800f0e0ffe777f0ffe6c5f0ffe3f9f70ecc1e0ffe0e32fe23e9a0e0ffe2233201e322720e3761f4e39b9b338bef32e9,0xe08f8f0e326e3bbbb7e4b2021e31e3b00408f4b334e05e3644f8e30e6b0e200e11e099bf36e05a002003c199af5a5a5e1f0e10fe999f0e07c7f200e22e02200224e4b7e24e03e6a0011fe407f1e41fe1e6a000e11fe220e6a998f41fe6e6a0011fe9e4f6b997f000c9e3f6a996f8e3d0d228e1995f28e099bf08e3643f3e06e30e6b0e200e11e099af05a002003c1999f25a5a5dff0e10fe6a6a998f6a41fe5e6a0011fe406f1e6a1e41fe1e6a000e11fe220e6a997f6a0011fe9e2f1a996f6b000b9e1f6a11995f2e5a3e28e5ad0d12e28e11e12fe1e0a1ecc0e12fe1ecc2e1a8c6f41acc2e1a4e47fe77ff3232642f1a47fe405f01e38c5f0a0a331e0a0ebc115e3d31a2ebc22340e377ef1e3641f2e315e47e1774744814f7442e74e19dff0e74747445c5c71e43e06fe8a5f6e40a2e5a4770e41a442e06fe241e06fe4344269df5ddf06fe403f15e493ff5e6d1e4775a5a44813f744711e79bff4710e75a5a47442d72e4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5))) ++ ((stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8)) ++ ((stop_d_7_9 ++ stop_d_7_10) ++ (stop_d_7_11 ++ stop_d_7_12))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 stop_l_7_5))) (LevelN_append (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8)) (LevelN_append (LevelN_append stop_l_7_9 stop_l_7_10) (LevelN_append stop_l_7_11 stop_l_7_12))))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 1902 = stop_d_7.length := by decide +kernel
def stop_d_8_0 := dS 1592 [0x35d7d714203c6d5714240d0357b81427037b8142703508142703671427035608f2d142703508f9142703508142703523d081427490350829142703508142703f8508eed142703508eb1420357eb14270350814203593d7142703593d08142fc7035086b14203576b142703508142038a571427038a5084a14203574a14270350833d1427035081427081e3508142c90357142c97035084b1427035082a1470357147035387142703538087a147035714703185714270318508281470357281427035081427005d35081459703571982703571a9203561a927035702d14270350814270350a08142703c8508d84270357d8142703508142703c3508394270357b80c142037b80c142035080c14203670c142035608f2d0c14203508f90c142035080c14203523d080c1424903508290c142035080c14203f85081420354cd714203c1e5757d1420357b80812036b80812035708120366081203567f2d08120357f908120357081203523d708124903572908120357081203f8574b081203572a08120357081203538708195d203577a0812035708120318572808120357ced081203570812005d357081592035702d0812035708120350a7081203c857d808120357081203c357a8081203574808203560827035608127035767d081203570812035ac778120356780812035708120c6e3572c120356dc081203570812d90357,0x2939142357391423f8572a39142035083914203538087a39142035083914203185082839142035083914592035081420351c3f7142038ed57142bc0357b8a8142037b8a814203508a81420367a8142035608f2da814203508f9a814203508a814203523d08a8142490350829a814203508a814203f8508a814035387a81403185728a8140357a819820357a802d14203508a81420350a08a814203c8508a8d814203508a814203c3508142035e7d714203c3d571c0d42035777d120356b848142037b8481420350848142036748142035608f2d4814203508f948142035084814203523d084814249035082948142035084814203f8508484b1420350848142035380848142031850848281420350848142005d350848d8420357142]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1902) (nx := stop_x_7) (dH stop_P 243 8659 [0xe66e15e6de11e6d2e13a6e12e65116e5b9fe7e545fe15119e5d02dd2e01e30e3ad2e3ad3a3ad2e3abe53a3a8e5132f9e510e3ad0e3aba0e3ad0e3ad0e3a13e3a31fe31fe3a3a31fe31fe3a3add2dd2dddd2dd2d3ad3a23ad3ad3ad3a5e5131f06ee531fe5e5ddeaddeaddddeaddeaddddeaddeadddddd3add3aead3add3add3add3a0e5148f513ef1eea5130f122f511afb4fe5d6cfed3a531fe5d02dd2e01e31f6fed0df6fe1022d012fdf6fe22df6fe1f6fe1f6fed00d3add3a2d3add3addf6fef6fed3a0e5d0e5d0e5037f0e5d0e5d0e5d0e51e3ade512ff2e56cfed6e51e7ace1d111e7a1e100ee5d1e5116e7a17e57e7a8e13a0e1d0e16e511de7a0e1120fab11dababd11d11e7adab3a2b8bfe2b3aabd12bd2b11e7ad11d08ee5d551e17e5121f9e5d17add2e11e61dd17add7ad11d15d17a5d545fe51155dd5dd51dd17add1e7adddd0e45fe0e12e7a2e11e7a1dd11e7ad11d00ee5d5510e5dae7a112e510ef0e578fe0e52e1dabd014f118e7a3a014fb1fedd014f3ad1e54e11e7a6e15e6de11e7ad2e13a2e108ee5d7e545fe1511ae52e7a2e13e7a1dd11e7ad11dce5d7e545fe6e53e7adddd1e7a0e3ad3a3a3e7ad2e3ade53a3a8e5d4e53a3a3e510e3ad0e3a5e7ad0e3a10e3a6e531fe31fe3a1e53a3a3e7adddd1e7a1ddddd1d5e7add1d1ddddd3add3a3e7add3add3a00ee53e31fe6e531fe8e5d2e51e3a6e5,0xe3ad0e3aba3a3ad3a0e63e3a551e3add1e3a5e7a1ddddd1d1ebadd0eba0e3a6d6d66c5fed66ddbad1ebad3ad3a2eba3a1ebae6fe663a98fe2e2fe2dd2293fed3e2dcfe662196f3a185f2169f168f154f153f3a01ee7a137f8e7a0ebad16dd2e11e613ad163ad663a0e13a3a18ae1fe168aa4fe6dbfe118a195f3a184f8a167fd5fe152fd2fe3a103df140f1e01fe6136f8efe11117f03dfb2fe3a03df81fe7ffe3a2e1dddd1166dddd660e3a0e18a8a8ffeddd8a8a03df03dfb1feddd03df03df1e6be12e63a6e15e63e3a1e17e60e3a1e0bd2e1d2e1ba2e6d3e62e3a551e1dd1e1551e1dd1e11e66e15e6de12e64ffe3e13a2e11e6d2e153e0183f7c165f03a0e12edcd1d2e15154e13aab79fe3a0e1d16dd2e11e67e3a0e13a110e3ad0e3aba0e3ad0e3a4ffe3a3a1e1fa1b4f16fadffe61a3f11fa1e3ad4fe3a150f1e3a53a53ad3ad0e3a118fe13ff1e18fe6135f83fe11116f039f0e3aaffe1e3a53ad3a3a1e0b0e1dce177dd21e15511be514ff7e518e52e20e1d8e13a0e1d0e151151fe51fe110e5d322e0fe022d12d2b0e11a2f011d00d11d11e3dd3a084fe03ad12b2b12dd2d11d1e100ee514ef55117e5134f9e510e2d4e2dd3e21e0661a0f211e2d1eba0dd0223a293fe4e2d66d04ee214df3e55eba133f9e5d16dd2e11e61dd16dd6d11d7e5113e5bafe7e545fe6e52e1d0d01166d0d32e23ad8ffe0dd3a04e11,0xe11a2f0e150e1120f0e151e1d4e6ba4e6de1d2e13a2e15e6d2e152e16e395fe05fe17cf005fed1d2e15152e17e6b3feab109fab3e1dde1baba1e1dd7e120ff177202f1f4f63e13a1d3e11bbf0e0cb063e1cbcbd110018afcba3fe0cb0e1144f3e75e151d0e1111f78cfe70e1d101ee6121cf20ef10eba1f0f3e612310eba1b0f3e6233189f217af325e7a0e69e7a2e1d0e616e6c5fe0e63a0e61a0f0e6225e7a9e1d101ee63e1d2e13a2e65e1d2e156e6200188f2bffe021e1d16e7a3e69e7a3e1dae13a1e1773a1eff3a1e12e06c072e0187f6c16ef03a0e1142f3e73e13a782fe3a3e1ba0e1d8e150fe1150e1d0e150e1d0e1d12bd2b3e1d10bfe1be3a12b2b10bfe1cc1fe0bfe1a8f111c1e3abefe3aa1fe3a3a12b2b1e0bfe044f13afa0fe119ffe044f0e3a9cfe3a1e0b50fe3a3aba0e3ad0e3ad3a0e13e3a551e3add1e3a50e3ad3e3add3c3ce8fe2b3c3cd12bd2b0e11e5f2b11dd1d11d11d13c2e13a3a13a3a3c3a1eef3a1e7f113addcaca84fe2bcaca12b2b13ccaa5fe3c1a7f11ca197f3a186fcabdfed6fe92febbfe3add3c3c8bfe2b3c3c149f12b141f2b1e3c041f139fb7fe11118f041f110f3a041ffffe8afe3a3e1dce13e3a4e1baba1e1dd6e13e3a2e017fe071e15e3a5151d1d116e73e13e3a51d3e12eba66d6d1eba1e3aba7e3ac3fe296fe2e21a6f6621e3a16af3a155f3a3a5e7a138f7e7a1e0b10,0xe0acb774483e6b1ecbd6b1ecb04ecbd6b4eac25fe25feac5e20e25fe0e215a5a11eac256f221eac25fe25fe4e26b1a1a6b1eac25fe25feac2a8e2250f21eac0e23e6bd6b6eac1e2bfedada2e2dada7e20e2bfe0e21e6bd6b22e6b1e25eac04e20e5d2e0a22d1e0a6b6b2e0ad2e0ad2e5a05ee2a02ee8b1aee510e20a4e2dd2e22e422250f211e2d1e205ee2a02ee8b1aee5d6b2dd2e6bacac6b2be2a6e8b06ee52e2a6e56b6b0ad0ad6b6b22dddd228e2ade51e9fe5eba1eaf11e4fe1ebadefe11219afdafe2182f161f2e213df6e7a1eba23efba1e1d1d121d11e7a0eba23ef1ba02ee121ef1214f0e11eba3e1221bff13e22e0190f2181f029e7a16e7a4eba7e13a0e1d0e150e1d0e15e7a23efbaba6d6d0ebac7febabadddd0eba1f7fbaba1e9f66c4fed2d20eba1b2fbabaddfe662199fd9fe2180fd3fe2d8e7a13cf6e7a3eba0e1d12eba1e6c8fe2b11d766234f16622ef10eba1babad73a2be8fe2b3a7222f121df2b213f2b209f10eba1f6fbaba1e8f111cbfd722e0fe2b221c5f122c2fe2b220eba1b1fbaba1a9f112198fc0fe217ff94fe2dd07ee7a13bf6e7a0e11e600ee11e65e16e318df13fe17ef013fe1e17e69efe78dfe71e1ae63a0e1d0e150e1d0e1551e1dd4e1dde1210f116c6fe1f5f64e11bcf0e00afe062e0d8fe0afe17df00afe0e1145f11e28fe63e1113fab10afab5e1c8fe0e1ba3e11e5f0e13a,0xdd2e01e31e02e31d010d00d8cdd03d8cdd3dd00d8c0e59e3cfed2e3cfed2e3cfe0e02e30e52a2a100100e8cd8c0dd2a0d5d3e3cfe331e02e310e0d1e01e355008b8b3e51e04e352e03e52e3cfebafe51e04e3100280f001002a002a2a00dd000e50e8b1e0331e01e33e01e3d001001002a0e010e0d1e033d0d002a02a001e8b3e5008b8b3e53cfe6e02e5b9fe55d02dd3e0d3d331e02e31010e0d0efedd02d0efedd2dd00d0efe9e8b1e58b8b00ee53cfe55d552a9e5b4fe0e52c9fe1e25ebb2eda00ee22ebbde2255f20e6b1ebbbe2ebfe21e6b1ebb7e26b6bd2e2ebfe6b24e6b1ebb2eda2e20ebb0e2111e225bf6b5e20e6bbbbb7e22e6b0ebb2a7e21e6bd21e6bebfe22ac1a1ad0e225ef22be9ada1e23eda06ee22e9a5e2d0e20a0e2ba2e2258f2e2254f20eac0e275fece26b6bd6b0e2acac1a1adac1a1a263f6b6b7e1adada2e23eda8e20e1a0e2d1a1e20a0a1e2111e20a0a1e2ba0e2257f0e2253f111a1a4e2acac3e6b0e40fe0e13fe1e6b4eac40fe40fe4e13fe6b4eac0e40fe2a0e13fe0e8b6b4e13fe1e6bd13fe2e6b1a6b6b1e1a0e6b1e1a0e0afe0e6b0a0a0e1a84480e6b1a1a4e0afe0e6b1a6b26b2e1a8e0afe0a1a1e6b0e0afe6b6bd1eac21eac3e6b0e1a0b0b6b3e05fe6b2e05fe0e1a0e05fed1a1a2e6b05fe05fe3e1a4eac1a1a4e05fe6bd3e6b226b6bdd1e6b2e1afe6b6b8ecb0e1afe0ecb1e6beaf,0xa2a4f2e3efed3b05053b5edfe272f2e2a22a2a3efe3efe168fea153fd03dd2e01e31e02e31d010d09e26fe2c3f2e26fe2a3f26fe1e01e328df0e0271f00e2a2e26fe167f26fe152f26fe0dddd03dddd30e2a551d0108a8a0e26fe8a8ad8a0d08a8add1dd18dd857fe11d1ddd02ad2a32ad0e2a00e2a8a8a26fe2c2f2e26fe2b9f2a2f2e26fe28cf270f2e2a8a0e2a26fe26fed5fe26fed2fe0dd02dd22a2a55157fe057fe1010e8a000e26fe0e5d0d0d5331e01e33e01e3280f000e7c10050e010e0d1e03326fe02a00e2a7c7c2e86fe505002e86fe2b8f0abd1e055e02a0e0165f86fe0d03dd2e01e31e02e3101000e2ad2e2ad2a2a26fe2a2ad2a2a9e4efe2c1f2e4efe2a1f2e4efe1e01e328bf0e026ff02e2a52e2a2e4efed4fe4efe150ffad02dd3e0d3d3310d0d01022d3d022d01010d00decdd02decdd2dd00dec8e50e8b1d05ee528af2e51eec8e5b4fe0e53e7adddd1e7ad3ad3a1e7ad3ad3a5e5d0eee5d02dd2e01e3d0d0d0d022d3d022d0d0d0d00d3add3a2d3add2dd00d3a8e5d2e58b8bbe5289f2e51e3a5e54e31fe2e3d0e0112e33e01e355008b8b4e57e32e514ff0e56e32a001000a001002a2a00dd000e50e8b1e0559e31002a000a0010e00a0e0116e3d0d002a02a001e31e8b3e5008b8b3e58e02e514ef553e0d00e27e00e22a004e2cd330e24e00e2000e21e31e8b3e5008b8b3e58e32e514df55d03,0x34febcfe34fe330032e01e3d0e0d3e03e311e0332fbf02e6f002efa002a02a002e34fe2aaf03e34fe505294f1e00e0efe1e051e00efe0e016ff34fe00d0e0d0e010e04471e02a2a02a2a302f006c6c002ef8fe2bbf073e02a0e016eff8fe0e020d2e05001000a000e6c22fe22fe058b8b550e0d0e0d09bd9b3e0d0f7fe10e0100d0f7fe1e09e55fe2c9f2e55fecafe1c2e01c01c293f0e0277f00e2a2e55febefe55fea1fe1c22fe2e2ad2a2ad2e2ad2e2a1c1c5e2add3ffe31cf9b3ffed03ffed9b002faf9b0dd0d00d00d03ffe10caca0115d10d001d00d03ffe1e0de22fe2c8f2e22fe2a8f22fed0caca0dcaca2e0ca0ca292f0e0276f00e2a2e22febdfe22fe92fe22fe2a2ad230bf2dd02e3f0ddd1100eca0a0a011510a0ad0a11d3cfcfc3cd11d0e02e2a3ffe2a301f2a2e5f002acaca2e22fe2c7f2e22fe2bafa9fe2e22fedd0505d5291f275f2e2aca2a2a22fe22fed6fe22febbfe2e2c33d3d2e3d3d2e2c2e39e6efe2c6f2e6efe2a6f23232e2290f0e3274f20e2a0e6efe2216afea155f20e2ad2a2a2c2a2ad2e2a22e2a222e2adddddd1e2cdd0e2c0e2a3d3d32f6fd3dd2d0e2c33d3d1e24e2cd1e2c2e3de3efe2c5f2e3efe2a5f23232d3223d3e228ff0e3273f20e2a2e3efe169f3efe154f20dd02c2cdd2c2a2a02e1f0dd2c4fcfc43e24e2cd2cd1e2cd88dd2ad2a0e22e2a2e4f332a222e3efe2c4f2e3efe7,0xafe2cdf2e5afe3fcfc20e2c299f4e32321e5afea2fe2130a40a3142c371f3d31313351f31e21e2c3e5afe1e229fe29fe1e2cd03e3fcfc40e2c371f4e3345f335f3330ff3305f3322335afe3da332aff325e329fe0e3174fea33d303e34e20e2c338b8b51e3100a00a0101e2cdd0e2c371f2c2e410f1fe010d00d0e2c44fcfc00e21e2c2eaf0019fe9e48fe5d7e48fe2ccf2e48fe1e0d75fe7e32021e48fe93fe23e0d00e37e01e2d332c2c4e00e21e3222e48fe5050048fe0da002aef02300f5e019fe0e0173fea0d03dd2e01e308c32af038c304f357fe008c9e16fe2cbf2e16fe1e06e38a08a1e16fe8ffe8a11d00a0d0ad010babad3d0ddd32034fe34ef0ddd55d6e16fedd0331e01e335cf0e034ef1e01e38a8a002e16fe2adf08a3e08c0e0172f16fe0d0e0d0e02c0e3d2e3100282f281f05500e8b002def00330032e01e3d0012e0332fcf02e9f0e006af002ef9fe2acf0ab295f5e087fe0e0d7fef9fe0d0e0d0e02c0e3d2e334fe002a2a00e5005500e8b055002a2a0e0331e01e33e01e357fe0e010034df1e03327ef027df007c7c2e7bfe505002e7bfe2abf0ab2dbf5e03bfe0e0170f7bfe0d03dd0d0e0d00d3d33100a00a01020d3d02357fe34ef000efe329f030efe303f32e8f2e7f02dcf00efefafa0efe0efe500efe0efe9e34fe2caf6e34fe5d3e34fe1e01e3283f0027ff000efe0efefafa2a0100fa0fa1e,0xe02a02ad0d0cbcb006e80fe2bcf079e01afe0e0a3fe80fe0d05e3fcfc11e2c375f1e310e3353f33346f339f33312f3307f3322332d1f32131337a321e3279f3e325fe0e317afea33d301e3833f1fe33833351f0e32f6f2e1f332a2a338b8b51e33e0d05e32e0d00100100d0e037cf332c2c0e310e0352f1e0d0d002a02a1e3228b08b00505002d0f02101007a02d1e051e0278f3e02bfe0e0bffeea01e338ef0e0112e33e01e36c6c002efafe2b3f073e038fe0e0178ffafe006e30a0029ef29df05500e8b00349f00d2e0ad0e0a3e5a34bf2e0a5afcfc1a2edf001a9e4cfe2cff2e4cfe29ff0e0a0e0fcfc1c2e01c01a1e4cfe15ef1c0e0a20e0ad0e0ad0e0a10e0a10e0a50e0a3e4cfe0e1c0e0a2a0e0a0d00d000a1e0fcfc5a3e0337f032cf323f311f001c1c002e4cfe2b2f01c5e01a0e0177f4cfe1e0379f021e010e055002a2a008b8b51e00e0ad0ad2e0aba0a23d2e0a10a12e0ad0ad2e0ad2e5a0ad2e0a3fcfc32ecf001a5e3dfe50abe3dfeeefe2e3dfe0ad2e06e3ca01a1e3dfe84feca00d1e32c1e3d1e0d1e010e00a00381f06e329cf029bf001e3caca2e3dfe505002e3dfe2b1f0ca328f5e01a0e0176f3dfe00d0010e0d0e04473e02c2c00dd3e00a1e0336f032bf322f310f000e17fe2a02a5050e02e90fe2b0f01e90feae067fe0e0175f90fe0dd3e2c2e40e2cd0e4fcfc40e2c306f2c2c2ebf3329fe9e5,0xd010d010dbb0dd02dada2e02c2c3b8f02c4e0100393f0038bf0010e037df2c00e2c3e0348f0bb33ff0331f02c2c000eda2da0e0101007a027e0bb0e0181fea00e2c2e0d00100d001002a2a00dd0058b8b2e03b8f2c2c3d3d0e2c399f33d30ad0a3dd3e2c378f2c372f0e2c36ff31313357f3dd9add9a1e2c319f2c30af2c2c2fef2eef332d9f9a0e21e35fed6e35feeffe6e35fe7a2b5f3e35fed323d20e2c29af22297f0e327bf22e9a229a222e35fe180fead3fe0e200d00e2c3339af0d33a9f33a2f00d700a0a379f0a0a0d7d1130a0a38ff0a0a311382f1e2c377f2c0236ef11356fd2a9b2a31cf9b30bf2a34cf347f9b9a33ef9b330f9a2c2c318f2c309f2fdf2d8f222e35fe5d3e35fe2d2f2e35fe7a2b4f2dd0505d5323200296f27af0e1a21a235fe35fe17ffea94fe332e0392f0e0113e310e0355f1e01e313fe13fe002eabfe2bff073e040fe0e017efabfe004e3d00100d001002a2a00dd005500e8b0550e0d1e0d1e01000a0a1e04483e033bf0f0fe325f317f000afe0afe002eaafe2bef00afe5e01a0e017dfaafe1e039af02001000a001000a0e02faf2e3f002a2a008b8b53e0d1e32c1e33e0d00100100d0e00a0e0116e3d0d002a02a001e305fe05fe2e7cfe505002e7cfe2bdf005fed1e055e01a0e017cf7cfe00d3e02c2c00dd1e010e0388f1e0448010e0354f00100d00d0011e033af032df324f316f,0x6a22e6a1e25e7b04e26ad6a6a2a2a3e6a2a2e6c187f6c6c2a2a26ad2e6a2a6a5e6cd6c3e6a3e5f0a6c774471e6a04e6c111e6c387f1a1e6c2a2ad2405f2dd6a3fdf6addd0e6a0e2a2e07ffcadd3eca3f3fca2a2eca186fcaca111eca0a0a1eca11ca0e0acaca5afcfcca3d5f11ca22fe22fe4eca6add6a22dd22a2a6a3fbf6add1e22a4eda2d3b3e23f2f22a2e2185f224fcfc2baba1e22c2c1e2ba0e23e0f0e23d4f8822c2c4e2dd2a2a6a2a07ef8a3f1f8a2a2e8a184f8a8a6add6a2dd22a2a6a6a5e8ad8ad518a3e4f188a3dff83d3f3d2f8a0e18a8a26fe26fe4e8a57fe57fe1e8a111e8a7b7b1e6a4e7b2a6a0e2a8b6a3e7c6a6ad6a3e7c6a6a2a2e7c183f7c7c1e6a1e7b365f6a7c2e6a1e7c3d1f6a7c2e6a04e7cd6a2dd2e6a1e7b6a8cd8c28cd2d6a6a8c6e8b6e56add6a2dd1e28c8cdd8c8c0e5ce8b0e6a553cfe3e5d2e5d2e0a22d1e0a6a6a2e0ad2e0ad2e5a387f2e0a6a6ad2e0a2fcfc2d5a5a1a02ee8b1aee510e20a4e2dd2e22e4223d9f211e2d0e244fcfc42219fe19fe2c3e2d22d4419fe02ee8b1aee5d6a2dd2e6a7b7b6a26a6a0ad0ad6a6a22dddd2e26a8cd8c28cd2dd8cd06af8c16fed8c8c365fd8c8c6e8b25ee5039bf3e2c37ef2c37af4e2cf3fe01010358f03e2c2fff2eff002dafbb0e25e64fe2d4f6e64fe7a2b6f2e64fe2e2298f0e0ecfe02ebb22bb220e64fe22182fea161f22c3b8f2c1e0,0x9e2a9e51e2a7e5dce52417f5e23fff6a6abb2edaae23f6f2e2bb8e2dafe8e23def20e6a0e22cbe242af21e6abb6ad6a7e26a6ad2e242af6a25e6abb40df6a2eda1e20e6abb2e2190f22111e2f4fe6a5e21e6a07e22e6a2a6ad2a7e21e6ad21e6a42af227bd7bd0e2415f22d9ad9a0e2404f223fef7b7b9ada1e23eda6e2d8e23f5f2e29a8e2d9fe0e2d0e20a0e2ba2e23e3f2e23ddf20e7b0e22cce26a6ad6a0e27b7b416f6ad7b421f7b41cf6a6ad2a405f2a411f9a40cf9a2403fdada2e23eda2dd9e23f4f21a2e2c0fe22d71e20a0a1e2111e20a0a1e2ba0e23e2f0e23dcf1122c4e27b7b5e6a40fe2e13fe18df13fe13fe1e6a5e7b04e13fe6a4e7b2a6ad2a0e13fe0e8b6a2e13fed13fe6a0e51e6ad13fe2e6ad2e6a40af6a0e0afe6a6a1a2e0afed8fe0afe0afe0e6a0e0a0afe0afe84481e6a04e0afe0e6a416f6a20e6a3fdf6a2a8e0afe0a0afe1e6a0e0afe6a6ad1e7b21e7b3e6ad6a6a2a8b6a3e05fe6a6ad6a3e05fe6a6a1a2e05fe95fe05fe05fed6a05fe2e6a1e05fe1e6a5e7b04e05fe6ad3e6a226a6add2e6a409f6a2ad6a6a4ecb6a2ecb1afe2ecb18afcbcb1e6a3e6f0acb774483e6a1ecbd6a1ecb04ecbd6a5e7b401f7b3e27b1e225fe2e2189f221fcfc11e7b3e1f222e7b34e26ad7b6a2e7b3fbf7b2a8e23d9f21e7b0e23e6ad6a6e7bd6a6a2adada2e2dada1e2d6a3e26a1e22bfe2e2188f221e6ad,0x2add3bdd3b1e5bdd0e5b0e2a3d3d3469fd3d3b3bd03ee5b45ef232323223225e31e5b196f21e2a1e2ce2a2c2a2ad03dd2e01e39e76fe45df8a1e05e376fe76fe8a8a195f8a8e2a15e2a26fe2a00dddd03dddd30e2a8a0b0b0e8a008a8a2ad2ad02dd3e0d3d330eecd2eecdececd2eec4e55b5b03ee5ecec6e510eec452f0eec20eec44bf0eec441f0eec10eec6e511ec1e5ecec331e0334e0553e06e31e38fed38fe000e50e8b1e010e0451f07e32e50e11e0111e38fe386f01e38fe559e3d1e1a2a1e1a1e38b8b3e52e01e52e01002a000a001001000e0a7e32e50e17e0d00e25e0223e19fe1e38b8b1e50eda5e26e03e5b2c004e244af4e32e50eba1e033006e3555e04e31e8cd8c000e50e8b4e02e343cf00110e02e52e8b3cfe0016fe01e8c111e8c331e01e31e033d03e3bfe008b8b3e52e01e55e02e3361f01e3bfe111e3bfe43bf00110e02e50e11e00e2ad2e0a20d2e0a12e0ad2e0ad2e5a04ee2a0b0b2e0a56e4ad0b00dca1e2a386f2e0acacad0e0a0e0fcfcca1e00e2acacadcaca194fca140a30a4131e5bdd0e5b2a2a2e413440f313d33d1e5b05ee2a03ee5bd2e5b3fcfc21e75fe2c32e75fed3e31e2a5b5b22193f2d03dd00d0d0e0d3d339e2a0e0b8a0b038a0b3d0b00d8a1e2a100a00a01020d3d0236e2a1e8a11d0e0b55d8a1e01e3d00d002e2a8a8ad8a8a192f8a16fe08a8a361f08a8a3e7adddd1e7a,0xff2e9a1e5bd6e5b463f2e5b31a1a20e5b45af3e39a22e9a1e5b199f2d0e9a0a0e9a3e5b44ff5b1e9a448f0e9a13e9a7a7a9a6e5b2c9a9a2200d00e5b331a1ad31a1a48ef001e9a479f1a3e9a482f2e1a476f5b1a46ef1a2e5b51a3e5b462f01a1a531a1a2001a21a1a5b198fd1a1e9a0a0a1e9a111e9a0a0a1e9a1e5b44ef5b1a1a447f110e1a7a7a1a2e5b2c1a333e03e340fe5e05e30e40fe439f700e12e04e31e40fed40fe005500e8b3e00e40fe100d000e40fe01a3e047ff0e1a475f2e01a1a2e01000a0a0e08440446f000e11e1a438f0afe00e14e01a020e046df0e1a2a2a008b8b51e01000a001002a1e0d1e35b1e33e0d1e1a2a1e1a1e38b08b005053e01a2e0d001001002a2e02e3445f000e11e1a437f05fe00e12e0d3e05b5b00dd3e047ef01afe1afe474f02e1afed01afe1e058b4e01afe2e010e0454f0077442e0111e1afed03e1afe436fcb00e11e0d04e325fe47df33471f325fe1e3461f321e325fe2e31fcfc11e5b44cf0e3444f330e11e25fe7a7a30e12e31a1a02e3469f25fe31e25fe1e5b1e30e25fe440f338330e25fe3e0d05e30e0d03e2bfe1e32e5b500e5b460f023e02bfe6e0d01e2bfe112bfe2bfe3e3443f000e11e2bfe7a7a00e11e00e2add1a479f1a083fd01ad1a0046df1a1add0d00d00d0083fde6ffe45ffca051a1acaca2e0ca0ca1e06ffe6ffecaca197fcad2a2a102ee2a22fe2a,0xefed03e0efed24b8f21d2e1dd0e1d1e10efe4e13eca110eca276f275f0ecadd1eca0a0a1eca1e15afcfcca1ca2a2acaca4a6f4a5fcaca2e1118f1eca2e20efe0efe8822880e2274f0efe0e241a1a22e821e0efe4a4f0efe222e67a1e210efed120efe1e87e2d00efe0e51e0efed01e0efe1dd122dd20efe2e8d4e80efe4e63e2880e2273f272f0e24fcfc2d3b1e24a8f41e22e822a2a224a3f4a2f222e67a1e28813e80efe18a8a110e8a271f270f0e8a1e12e88a2a2a8a8a4a1f4a0f8a8a2e1117f8a8a3e11e80efe0efe115e8ad0d1e8a16fe057fe2a02a0e8a8811880efe4e12e80efe0e13efa110efa26ff0efe2efad0efe1efa1e12e8fa1e0efe49ff0efe00e2a1efa34fe0efe1efa2e1116f1efa0e5d2e0a2210e0a03ee1d2e0a2a2e0a2fcfc23e15e58e118ee510e20a4e2dd1e202ee844fcfc0222a04a8f0e2be64e55eda18ee5d02dd2e01e3100a00a01022d3d02216fe00efe0efe1034fe00d0efedd02d0efedd2dd00d0efe9e8b1e50e8b1dee50489f7e5b470f2ebb5e5b464f2e5b5e3bb22ebb1e5b19af6e5b449f0ebb13ebb7a7abb6e5b2cbbbb5b496f5b1e00ebbdbbbb0e5b2e0bbbb10d0ebb5b5b496f05b4e01ebb483f0bbbb5b5b000e5b4e0bb2e0111ebb456f01ebb0e5b1e00ebb7a7a00e11e00e5b2e01ebbdbb000e5b2e00ebb100d000ebb496f5b5b31a1ad0e5b488f330e9ad3e9a477f5b0e9a46,0xd12e20e14c7f4bff10e24b5f0aee2279f0cee27a22ce64e20e82e23e85e1d12e82e1ae60dee2278f4e23e100ee27a3e21dd110efe0efe111c1c110e1c277f0efe0e1c1e15afcfc5a11c1e0efe4a7f0efe1c1c2e19ffe1c1c0e10efe20efed23e15e1cd00efe0e51e]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 1631 [0xba1420350a0814d4d20350a087a1420350a08142031850a08281420350a08145920350a08122d20356122d20350a719820350a77bd14203677a7bd142035087bd14203185081420c8d5614203c8d570be14035614e2d0356142e2d0357f901d1420350801d142490350801d4b142035082a01d1420350801d142035380801d1495d20350801d281420350801d145920350814203532e7142b62f035714232d0357f6d14203c850837e1420357142035d1d714203c85d1d081420c8661420c8567f914203c85081424903c8508b3d14203c8508142c62f0357291420c8574b14203c85082a14203c850814203c8538081495d203c8508cc1420357b2e14203c850814203c88a5082814203c85081459203c850817b2035617b203c857198203c85702d14203c850814203c850a08b8d8142037d81420367d81420356082ad814203508d814203538087ad814203508d8142031850828d814203508d81459203508d819820357d81420350a08d814203c85086ad14203576add814203508142035d5d7d8142035d5d08b3d1420357b3dd814203508142034c57d8142034c508d803d142035084ad814203508142e90357d8142e903508b3ed8142035081a120356d81a1203571420983f36142032b3f614200a3f5614453f035614a9d0356142a9d03571eee2035604d14203571b33f20356b83914203739142036739142035608,0x287c142035084a28142035081aa420357281aa420350843d28142035081420272f3614203b82f61420d6e561a33f20356f13f42035649d420356149d4203571c33f20356cad1420357b814592037145920367145920356081420359ed71420360d571426c0357b819820361982036619820356729198235619823f8562a1982035719820353877a19820357198203185728198203571985920357fc2f12035602d14203677a02d1420350802d1420318508142037ed571425c0357003f120356f3db8142037f3d1420367f3d2914203508f3d7a14203508f3d1420318508f3d2814203508f3d1459203508142033cd57142e62f035714264d035761d142035761d1420350a08b8142030a7142030a67142a2d0357142a2d0350a08f9142030a714249030a7291420350a08ba1420357]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1902) (nx := stop_x_7) (dH stop_P 1227 6122 [0xf3e04e3d8c0364f363f004d7f8a00e16fe1e010e0d0e080e3d0e3283f001dfe05500e100d000e8cd6a7bdd2e6a1e7b6a6a0ad0ad6a6a7b7bdddd7b7b7c7c1e6a53cff6a8cd6a7b8cd7bdd6a6ad8c364f16fe363f9e1dfedae1dfe6a7cd6a7b7cd7b1dfe6a6a7c1d7c7c6a6a8c8c459f8c7c282f281f8c1e1dfe19df7cdd1dd12dd22115dd001dfed1e1dfe6a7c6a7c153ebf50e6a503ebf287f286f01dfe19cf6add6a7bdd7b7c7c1e8c364f363f04ecf8c04d6f7c4d5f1e1dfe7c6a6a5e38c3e04e31e8cd8c04d4ffa00e0b4e02e343cf00e8c5500e100d0016fe002e7a2e11e61dd11e7ad11dce5285f7e545fece5d12dd2e11e31dd12dd2d11d7e5113e5284f7e545fece511d0d01122d0d32e2ddd0ddd04e101ee800ee10eee51e8be100ee60eee51e8be100ee60eee51e8be100ee60eee51e8be11e809ee12e8ce51e801ee15e8de15e81cee12e80aee59e85e100ee60eee51e8be11e80bee17e8458f3bfe8a27ef27df8a1e119bf6e108ee61e8a16fed361fd8a8a1e8be100ee60eee514caf03ee8be21e12e2ecfe4e27e622bb0e24acf0e25e17a4e20cee17e84c9f1e8dddd0e24b7f4e61e23e603ee21e82e227bf5e2d0e20a0e23e84aef221e8229a0e24abf0e25e67a4e22e1be80e1d0efe4b8f0efe14c8f4c2f124b6f112e23e19e2112227af22d71e20a0a1e2111e20a0a1e21e84adf228821a24aaf22e17a1e2,0x2a16fe057fe888c4e12e88c1e1531f6e1fa8c8c28bf8c0058c54ebf8c0511a3f1e11e8fafa1e8c4fef8c4f2f1e8c16fe8c058c50e8c4e7f14def4e11e81e13e85e15e8d03ee15e83e528af55113e56e13e82e2ec514f2cbf04fdf4f1fec00e59e1553e32e152cf1e0d008c113e54e03e3550e0ce10e0a5e31a04fcf00e54e13e0d0223e820e022002663e58e3554e0de851df2e319fe04fbf00e54e610e0abe13fcfc309ee16e30afe01a1e11a2f10e0a20e0ad0e0a10a0a2a0e0ad0e0a550a9e15e33f0f0e00e10a0a5e31a04f0f04ddf105e12e3d008c0d05508e10e0ad2e0a2010e0a03ee1d2e0a2a0e0a1e15afcfc1a16ee10e0a0e0fcfc05fe2e005fe01a1e11a1f10e0251cf00d4e08c4f6f0d1e1ae03eff0e01e10a000e15afcfc0e01a04eff04dcf104e11e88e4fcfc009ee61e05e82002021e61a0f2100a00a0108518f30e22adf1fe0dd2a055d9e65e33eef4e00e8518f331e2511f04eef04dbf200e64e00e30e28c0d05508e6140a30a4131e8dd0e8518f02ee844fcfc4d32a4504f42a33d11ee63fcfc28e8d3e82332321e619ff213d0e3dd7e38c4f4f3d1e6ae33edf0e34fcfc31e2d330e80e2510f34edf34daf234e6ddd8c9afed6b37fe6b37fe8c8c288f8c09afe19ef18cd128cd25110e8c0e9afe0e58c0e18c8c6b1a1a6bacddac37fe37fe50ff8c01e8c4d9f9afe4d8f2e9afe6b6b1dfe8c1dfe5e33ec,0x14ee210e2d4e2dd1e2ce8d3e84499022ec02ccf0e2be65e54e611ee2120e02e2d8e4220028b8b3e52e08e23e0cfe0a004e2d4e319fe0d00e50e61e0551004e00fe0e020e00e2d05e2dde9d0019fe2000eda2e50e8b3e52e08e214ee62003f6f2298f021e1defe4e62e2bb517ff3fe050bf4f9fbb07a7a4e6fae60cee19e8dddd0e8538f7e6dce632320e852ff4e82333f5f2297f321e6ddfe2dd0a30add33e8521f851bf32e29a516f36ff350af4f8f9a37a7a4e5f9e622e1be8d8c539f8c154cf545f18537f2e15d4e105051231000e123f4f296f11a9fd7d0a0a00a0a51cfd700e10a0a30a0a528f0e11e8520f851af0e21a36ef509f1a7a7a4e4f5e1d18c8c3e11c8c8c293f8c011a8f0e10e0a527f15afcfc5a1c1c1e8c4eaf14e3f5e18c28cd26e10e58c8cd08c8cd01e8cdd3e8cd2539f21d6e18c5e105050e1ca03f3f292f291f011a7fddd0a0a00a0a4f6fdd01e15afcfc5acaca2a32af502f2a4e9f14e2f4e10e88c8c3e828c8c290f8c361a6f41a1a41e851ef8519f0e21e8c7a7a4e1f4e618cd188c6e60e58c8cd08c8cd01e8cdd1e8c1dd188dd88c7e88c5e605050e8233f2f28ffedfe36dcfe4fcfc4d3bdf1fe40504f44f4fd3b00e80e22a304f501f2a7a7a4e0f4e62e88c2e18a03f1f28df28cf01dbfe1e11e88a8a2a2a515f57fe500f4fff4f3f2a4e8f14dff8e11e88c8c2e10e5d050cf0d50e8c0e8a55,0x8d3e4958cf001afe09902e6577f03e62e00e4ae0d0e42e820e0220022e656bf224e36e00e851df1e319fe0d00e25e6de810e20a0e26e82009905e8222a0d0e205ee6516ee210e0107e8200fcfc058bf20375f029e656af3e6561f4e61e04e82002021e61b0f66d8e8501ee8223e0dae419fe0058af002a11e03fe576f03fe03fe1e00e42e0200100d001001e04fed4e4fc1e03fe2e03efcd8e93e19fe0b0b1e4a575f4a4a995a5afcfc52fe52fe004ac1fefcfc221e19fed019fe19fe6e919fe19fe1e4a55005fcfcdfcfc2fcfc0afcfc29efcdde9000efc19fe589ffcfc2a1e4a11e4a574f4a4a990fcfc55a5afcfc3afe3afe004aa5fe3e0dae42e19fe00221e19fed01e19fe1e1ffed3e40e19fe11e03fe573f03fe03fe000e03fe0e00e44e01e2dd227b7bd7bd2d1e2d19fed19fe3e2581f7b7b19fe6eda10ee210e20a8e2d20e7b0e22c01ee23e0d6e40e22e19fe2e5b569f224e34e02c0044af3e32e22e5b2c7e02a1e0d44299fae33e202eda3e248fe1e2568f22005b7e31dd188dd88a4e8d2a2eaf2a0e819fe2e6572f567f3e68a88006a4fe0fcfc022df1fe0dd0d22d1e819fe19fe2e65500511a1a188dd8fa4e82e19fe0e80fcfc0221e19fed01e19fe2e819fe4e6571f566f7e6fa880e05056dffe2eba66d6d1e6dddd1ebad66d5e5d0eee5d0e2d4e2dd2e22e422d061e2d0e244fcfc022d0d4e2d00d1e55ebad,0xfed47e17fe2e829fe0e84e8a4fcfc41e8d8d229fe29fe335e8a18a5caf188a1e82a2a8a8a5bef5bdf5e8a5c4fd1e8add1e8a8829fe0e84fcfc42e829fe6e68efa11a1a18fa1e81e29fe5bcf29fe30e2a1efad29fe7efa0e5be00fe12e0ad2e0ad2e4d2e0a2a2e0a1e00fed331a00ee8b1aee5de8140a30a4133e81e2449945e85c4f32a4d42a36e622ee52e2c33d3d1e3130ad0a31d5e2cd31313d3dd29fedd29fe3e2cdd33d29fe9e8b20ee520e02e25aaf8e42200211e256ff0edaae20a0055ff3e319fe0d00e22eda00fe001e27e41e0a1e2585f001a6eda10ee20a7e2d0e210e22a0e2d02ee21e0a5e00fe12e0ad2e0a5a1f2e4d2e0a2a2e0a1e00fe584f001a5e4dfe50abe4dfe564f2e4dfe0a0cfe2e0a226e32021e4dfee0fe20010e03e255df1e35a9fde4d0019fe2000eda2e24dfe4dfe1e256ef22000cfe9e315aaf25a9fd28d8d8859df882dddd58ff2587f378f586f2583f8857bf1ebad2eba56df2eba563f2ebadd25a9fd20e852ff88245af229af21eba1b2f1e210544112211d022d0120059af44d4885a2f0885a0f0100100d44d599f0596ffc593ffc592f058ef20377f02582f0057af1ebadaebaccfe2eba562f2ebad0544d22560f02255cf022883e02021eba1b1f21000a0a2e0dce4fc58df001a2e6578f4a4a3e00e42e01000a0010020e059af44882e4fc02e4a1e010e0d2e0dde4200100d001001e,0xe1feddd0a0ad0a0adddd1e12fcfc21a1a2e1550051a1ad1a1a811a2e1d1a0e12e1a0e1d1a1a2a1a1a0a1a1a2a3e1a2fcfc211a4e15fff1a6e11a1a110e050511b4f2e7a2e11e7a10a0a11e7ad11d5e5d11ee5d2e0a22d1e0a112e0ad2e0ad2e9d2e0ad2e0a2fcfc2d111a117e5d6e51e10aee5d322564f0220e1d00ee1d1e1ddec0eefe0ecd1e129923e15e504ee107ee59e1774470e25edf222e11e23e112ee20cfe1182e25b5f29e15e7f9a1e15e6f5e3f02ee24e42e24480e25e9f4e41e67fe5def67fe4e28e47e2d040e51e67fed21e67fe3e4d6e40e2443e22e46e244d41e25e0f41e280e25e8f4e42a2a225ddf5dcf5e20e15b5fbe12dd26e11e51110ee52e18826e15b5f120dee1222a25e0f2e2d2d0e27e14e59eda1cee50e1d02ee106ee503ee2a0e1dbe12dd2ae10eee50e1d01ee122dddd22de122d67fedd2203ee126ee54e4fc0e4fcfc2e0afe1440a0a6e41a45c8f3e0afe7e4fc4fc8e0afe0a441440e0afe1e45e8d3e49499443ecb996ecb10e45ccf6e4111ecbd41ecb1afe45c7f4ecb2e429fe2e42e6c7e4fcfc4e6c8e42a45c2f4e6c111e6cd41e6c0efc29fe2e94e1c7e91e29fe5c1f29fe4e1c7e90e29fe7e1c1e29fed31e29fefcfcdfc1e3afe7e9440efc29fe2e4a2ecafc4ecadfc1eca0a0acaca9e92a2afcfc5c0f5bff5eca2e429fe441e1ffed3e429fe29fe0e42e03fe6e17fe7e43e29fe1e17,0x627f3d0230a0a2e139931e1602f1606fd2a0d02ad05ee15d7e11e352cf9e100cb0cb1e197fe16e94e0a2e91e11e0a115e961bf00617f1a1a605f001a2e15fbf05e1501be0d2e0a0e12e0a2e1624f2e0a3fcfc31e12e0a00ee17e30afe01a1e11bcf117e0ade14e0ad335a1f337e1d3e1dd3e1623f61af0388f0616f39939e15faf04ee17e350e100cb0cb1e11bbf122d33e00fe10efc3e1d5e3622f3325fe3fc2e17a1e4a5f3f1e10efc4e38330a33833d0e30afcfc114e5afc32e4a1e3d6a0ad0a6a6ad0a0ad6a6ad6a41fe6a0e0a1a1a41fe1a60ff1a60cf6a6a1a9e27fe5f2f2e27fe6a0a0a6a41fe6c55bf6c530f6a6a6c45bf1a6c29cf29bf1a1e27fe1baf6c6a6a1e0a6a6a41fe41fe612fdd1a41fe41fed1a1e6a606fd0e0a3e27fe1e6c6a6a11a6c6c0a0ad0a0a41fed0a6a0a0ad0ad1e0a2e1a2e27fe5f9f0a27fe27fe5f1f6a6a0e0a6c0027fe1b9f2a4e1afcfc21a11605f0e1a11551150a0ad0a0a3bd0a6b0a0ad0ad1a5e0a387f3e1a2fcfc2d110e1a2e91fe5f8f0a91fe91fe5f0f1e91fe6b6b0e0a17fe0e051591fe1b8f22d1a1e00fe7e91e1a20e1a61e4a7a4a4a99440e1a2334a96fed1a1a2a1a1a0a1a1a2a8e91a1a1e4a5500522dfcfc0afcfc0afcfcd9efcdde9dfcfc2a22fcfc00fe00fe61e4a7a3e4a99440efc20fcfc5334ae2fe8a8ad8584f81d3e1d2a2ecf2a0e11a2e1600f5f7f3e18a11001,0xe29a0e2644fbe216e5a99220e16e26e5a95a1a4e20e980e264cf4e925fe2643f4e2648f41e2885e22e94e27e96e28e92a0e1a63ef1a5e22a2a1e2d1a1e23e9d6e90e2993e20e98e299d91e2641f4227e92a2a2263df63cf5e21d0e11a0e14e8a0e10e0ad129921a1a115e8a18a88a64bf81e12a2a8a8a63bf63af5e8a640fd1e8add1e8a11a1a4e1299211a6e18efa1a1a81a64af81e12a0e1a639f1a1a0e2a1efad1a7efa11220e0a5e2d0a2e22e422648f011e2d0e2440a0a0222a0641f4e2d00d00ee8b1aee50e1d03ee122d0d91e22e129921e1640f02a9d92a06e122ee5d02d0a3e0d02101e0a1022d1ad022d01010d000e0a1a1a2d1add2dd00d1a9e8b20ee51e00fe636f0a00fe0e462ef0a0a62df44629f0e00fe440a0a42614f1e00fe60ef33603f9e5bfe5f5f2e5bfe320a0a220e00fe55df4e32321e5bfea6fe3e23e00fe0e0ad31313627f32a3612f4d32a43e5bfe1e2131e00fe23e0a1e30a0a7e961df33619f1a1a5bfe1e4a5fdf4a4a1e30e0a2e34e200fe00fe6e5afc32e4a1e35e00febe1626f61cfbb038bf0bb618f1e00fe9e17a5fcf01ee17e32021e11bff1e20ace1222e12e23e00fe0e1d0a5e00fe2e0ad0a12e0a634f30e00fe1331e0a625f2e0a9a0a0e00fe610f00fe00fe60df111a2e0a6e5efe7a0a7e5efe5f4f2e5efe3e0a220e10e00fe55cf4e32325efe5efe11c2fe20e1d6e1628f9e120,0x1e15a99ec0aee1ddcacaeefe9caca1e15a99ca1e145ffecca2c8f2c7fca1e1118f1de81eec20eec05ee649925e80eec2c6fecec661e7a10eecd0eec8ec01ee60e20eecd0eec14d4d4141e8dd0e8ecce8d3e8449942e2ec0eee64992dd222ccf4225e845efec22c5f2c4f2661e7a1e81e13e85e16e8ec05ee15e845dfec8a2c3f2c2f8a1e1117f6e15e8ecec7e11e8a2cbfddd8a8a1e84e14e86eecbe16e8ec10ee11e8531f2e10eec2c1f1eecfafad0eec1e1116f19e65e11e65e12e66e56e19e5be1770a0a70e0cfe666f0cfe0cfe5e1dbe17750a0a220e0cfe560f4e32321e11c5f2e21e10cfe0cfe9e19a0e1662f0e17a2e162e10e0a1e40cfe0cfe2e42443303fec3fe7e41e38fe7a03fe03fe660e03fe1a7e438fe38fe1e03fe0e544d044111e38fed41e38fe3e4d8e40e0cfe440cfe0cfe1e03fe0e424404453303fe98fe22d4414465ef441441e0cfe663f4e42a465af2a7a03fe03fe660e03fe990e12e0cfe2e11e0cfe0dee1d32a465ef42a30e0cfed0cfe0cfe0eee121e11e0cfe0a32e0cfe55ff4e32321e11c2f1e1d03ee12ddddd2dbe1d38fed38fe14ee1dca55efca1e1386fdcaca0adcaca45cf38feca29ef29dfca1e11c1f11e7abe11e7a1e1de56e1ce5115e26e10bee27e101ee25e1bb0e2645f0e29e122112e0a0e21221e0a0e2655f22653f111a2e0a3eda6e20a0aee287e0a82e264df2e2649f20e10,0xe15e80e03f7f7c2dbf08c1e11d0f6e1de88c8c16fe01dfe4faf8c8c55d01ee12ebbce8bb11ee60ebb2daf1ebb2bb695f0ebb1e1e4fe660cee13e8d4e88e9a3e8d0e9a0a0e9a3e8698f89a1e89a5e6d06ee6d1a1ad0e857bf3e80e9a2d9f1e9a29a694f0e9a1e6c4fe682e16e8d1a4e18e1a0e1d1a1e9a0a0a1e9a111e9a0a0a1e9a1e8697f81a881a4e1d1a8e1d1a1afa11a1a1857af1a2d8f1a2693f211cbf0e2ad2e0a20a10e0a03ee101ee2a0dee1d2e0a52e0a5a995a1e10e2a2d7f2a2a1e1e3fe1140a40a4141e8dd0e82a03ee8be2a11ee64994d3b54579f453b5e80e2a2d6f2a2a1e61c9f6d03dd2e01e3100a00a01020d3579f02316fe0fafa1034fe001ee2a0e0bfa0b03fa0b3d0b0066affa1d0b0bfafa0b0b5dfafa1e2a1e01e34ebf0e04b1f06e2ad0dfafa1c8fd1c7ffa1683f11ee6464f22d4f2112e7a02ee17e8682f1e8dddd0e8672f4e61e7abe6d2d20e8563f3e8463f2effe2661e7a24e109ee83e1d7ec4673f4ec711681f167cf0e10e8671f5e65e7a06ee1d722564f42211225f4f0e10e8562f3e8462f22d2f2111e7ad12e80e1680f679f10e8670fde6125f3f10e8561f22461f22d1f2660e7a05ee65e1d12e82e15e802ee15e8460f22d0f2111e7a0e1d4e1d2e17eec06ee15a995a1e10eec2c9fecec1e19ffe11ecec20eecd0eec00ee10e1c0eecd3eecd93c3c673f93c3c0e1d7e1dd6e1d6e1ec,0xdd6b87fe6b87fe08ff8a533f0e8a2f1f2dff0e8a18ad188ad82a110e2a8a0e15e8a6bdd6b2dd287fe87fe6b6b1e8a6d0f8a6cff1e8a1cfe8a1cfedd08c08c57fe66df0057fe1ddf0dd03dd38c8c001e57fed8ad360f06b1f8a11d608fddd188d57ffddd82e8f2e7fd500f4fffdd8ad2e57fe1cfe6b1f0e8ad03dd2e01e303bfed033bfed31cfe003bfe9e1cfe66cf2e1cfe100a00a01020d357ef0233bfe3bfe8a8a102a03bfe3bfe14d2f108a8a5e1cfe55d8a1e01e350cf0e04b3f003f9f8a2def08a1e1cfe1dcf8a360f16fe0dd03bfe03bfe1cfe66bf1d607f18d57df82a110e2a00e102a2e1cfed8ad532f4b2f03f8f2f0f2ddf01cfe1dbf6b1f57fe0dd03dd33bfe3bfe000e1cfe2e8a360f0d6aaf8a6a9fdd6a0efe6a0efe08df2e8a6add6a2dd20efe0efe6a6a5e8ad8ad18ad188ad83d3f3d2f8a4a1f4a0f4e8a57fe57fe8abe85e2a09ee65e11e2a1e11d7f1be85e2a09ee15e81e2a1e11d6f1be85e2a09ee15e81e2a1e1e5fe11e8be100ee60eee51e8be100ee60eee5be85e2a0bee15e81e2a1e1d1be85e2a0fee1de85e2a5e155d6e1de85e2a5e11d4f11d3f1e11e8be100ee60eee51e8be11e80be]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 := dS 1131 [0x7141b2036710920366891420367f7d1420367142036d1d7bb1420367b81420661421903571421903560879142035779142035608141b20356081092035610920356789142035789142035608bb14203560814291d03571933f20356169d420357f9142036752d14205663d14203571443f2035619d142035714249036714206856142036857142050d35714202cd35729b8142060b14203571420f8663a14203571f33f203569b14203574b14203671420315d57179d4203572ab81420372a14203672a2914203508142033b57142e4d03571ec420357691420357691420353808b814203387142033867142b90357142b90353808f9142033871424903387291420353808fb1420357fb142035380873d14203538081495d20367142080d561420380d57142d9d0357f97a142035087a142490350814203510d71420cd0357155d420357c2d14203185081c14203571c1420318508142035e8714203185e80814203d6d1850814201866142018567f91420318508142490318508fa1420318508142db0357142db031850829142018574b14203185081420318538085a14203575a1420318508a2e142031850814203188a50812d1420318508b8281420372814203672814203560828142035380828142031850820d142035720d28142035081420359c7281420359c08fa1420357fa2814203508142039957281420399508,0xb8140ed2037b81429a037b8223f142037b8181d420371429a0357181d4203570b1420367142190367791420367ea1420367142036e8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1902) (nx := stop_x_7) (dH stop_P 1759 5559 [0x4f8a1653f60df18582f46ef2fdf11e8fd7d0a0a6f1f0a0a6e5fd7d0e10a0a701f0a0a6f9f0e11e86ebf86e3f21a1a2e12236ef6c0f22a2ad8707f81d2e16fffd3e10e2a5a5a0e12a3e1d8a2ecf8a2a2e5f11e7fce10e0a6f8f15a995a2a2a2e1caca32af6bffca1dd188dd82a3e86eff3b3e82a2e82a3e6d8a2eaf8a2a2e4f6e6fe4994de86eaf86e2f0e3b2e622304f6bef210e0abe15a991a09ee15a995a1e146df1a3fdf2faf2e3f1a1e11e5f10e0a20e0ad0e0a10a9e150e0ad0e0a1d0e11a1146cf2f9f11e4f0e10a0a6f6f15a995a1a1a3e16daf6d4f6b5f6aef16f6f86f1fd8d1d3e18a8a608fd8a0e10e0ad2e0a20a10e0a0cee12e0a5a991a0fee1d2e0a50e0a1e15a995a1e146bf1a3fcf2f8f2e2f1a1e11e3f16f6f1d86e5f81d8e1d0e11a5e1d8a607f8a652f146af2f7f11e2f1e10a0ad0e15a995a1a1a3e16d9f6d3f6b4f6adf1e88e499409ee649945e8469f25fe3fbf2f6f2e1f25fe1e6c5fe6140a40a41486e0f88d9e65df1fe4dd542e825fe88468f2f5f6a7fe49940e86e0f86dff825fe25fe3e66d8f6d2f6b3f6acf1dd186dffd8d3e68a8a57ffd8a0e8140a40a4141e8dd0e86e0f02ee8449948e8d11ee64994dd5457ef45d85d3f5e8467f2bfe3faf2f4f2e0f2bfe1e61dff61dd188dd86dff9e8d0e82bfe5e6d8a57df8a5d2f8466f2f3f61def49941e8d8d0e82bfe2bfe3e66d7f6d1f6b2f6abf,0xe649945e8534f3b54d453b472f3b402f314f308f3b1e6a8fe63e4d4e46f5f41e8741f5e41e82a442e85e3b8e62e0c443b3b443b3b313f61f1f10e4147e8d4499403ee6670f4e64994736f72ef4375f4724f1e84b5f8471f25fe401f312f307f25fe1e61f0f66d8e82a7e82a6e81d0e411e4d9e42a2a440e70e2a1e03fe440446c2a302f03fe1eff2a2a3e04fe0a444e04fed4e42a1e03fe224d22a2a1994e3afe0e90a0e9199d95e3afedde90e40e2a0e5a0e2a5e4a99d992735f99ca2a301f4a1eef1e5bdd5b5b3e0d1e5b03bd2e3b704f003b9e5b66ff2e5b1e01e5b4e3400f2300f021e5b1edf2100a00a0105e5bd01010534f0223e5b55d6e5b2c373f003bd0e3bdd1e3bd03bd9e0c66ef72bf42373f402e3b30ef3b35b1ecf499453e3bd883b3b4e5b7a0c0c2e5b5e4d6e40e2443e244d46e21e42c443e0f3e42c2c4e25e451e4d44306fbe42e2442c2c61e4a7a3e4a443b3b373f402723f42334a1ebfd3bd0e3bdd1e3bdac3bd9e0c2e2d42e230df3b0e249925b3e3bd8822a3b3b0e85e2ce8bb06ee6470fbb3fff2fff2effbb1e11eaf6e6bbbb9e126deff3fe6d6f6c2f6bbf26b0f80cee19e8d9ad9a0e8706f4e89a2e6dce6dddd0e8583f3e846ff9a3fef2fef2eef9a1e61e9f6dd0ad0addd3e86ecf86e4f0e89a9a9e626ddf36ff6d5f6c1f6baf26aff82e1be8d2a707f2a19a70bf18705f0e11a2e1dd4e1d8a58,0xa10e0a143e52fe50e0a10e0a50e0ad0e0ad440a2e4755f6e4ae0c443b443b3b31df4a1fbf4410e42a4452fe52fe2e42e3b2e03fe9421e0a5e3afe10a12e0ad0ad2e0a74bf2e40a04fe2e0a9a9a1e3afe707f441a5e1b50abe1b673f2e1bd2e0a52e0a1e3afe539f444b8f479f1a405f31cf30bf1a1b1b4a4ae8fe3c4410e40a44763f4473bf1e4754f1e481e4d7e404fe404fe9a9a5a5a443afe3afe61e4a7a3e4a44d442732f44728f478f31bf4ae7fe10e4d1e40a1e4753f0e42e1ffe2a9e403ee0c0e40443b3b993b3b31af4a1f8f1756f9a754fdd8d8d88746f88742fdd9a754fd9a0e8706f889a1ebad6eba672f2ebadddd738f731f72cf378f72af727f538f884b7f477f9a404f319f30af9a1eba1f7fba0e8142a44112a411d4d4d41d44740f44d48874cf48874af4144144d1a2a44d9a9a73ef49a9a73af99a9a0e8705f881a1ebad00eeba671f2ebad44d666f4655f9610f95edf4737f730f4377f4726f537f884b6f476f1a403f318f309f1a1eba1f6fba1440a0a2e4dce4988443e60e490440afe475f317f61f5f881440a441440a0e4740f44882e4941e4a2294210e4d2e4d3e44e8744f3e4d44144d441441e8d3e498844884992a3e62e03fe9044cb4992474f316f61f4f3e4d0e42e86f5f42e8445e672ff44725f473f315f61f3f1e40e86eaf1e43e6224d27e8d4e8140a40a4146e86f5f44992e3b6eff16e,0xdcad1e20feca1e0ad0a0a2d0a6b0a0ad0ad6b6b0e0a67fe2e093fcaca5e0acaca333f326f0eca386f0aca1e0a5a99cad11ca2a2aca0e15ecaae1de9a04fe113e1ffef5fe1ffe6e11e9a3e1d05ee1774470e1ffe592f1ffe1ffe1e13e9a21779f4e1209f1e1f5fe7e17e2a09ee1dddd1e11e2a1e1208f1e12e1ffe6e1f5fe11ffe09ee105ee2a15ee1d3b54591f453b1ffe1ffe5d5f4590f0e1ffe1e11e2a1e1207f1e1d01ee120d3591f0239e101ee2a05ee15d9e11e33e16e2a2e1206f1205f11e81e1a882e41a1a325f6c6fe1440a0a2e46e60afe0afe005e41e1a1e4a229421440a441442a3e45e8d3e4993e1afe0e42e03fe949921afe324f6202f10e4773f6e4111e1afed41e1afe2e6cbcb0040e2abe1b12e0ad2e0ad2e407ee2a03ee1b676f2e1bd2e0a52e0a1e3afe53ff444bcf0e2a321f2a2a1e1b201f1bde8140a40a4145e801ee2a12ee649945e853dfd54d45d0e2a320f2a2a1e6200f62e2c2e01e39e2a9e02fe675f2e02fe100a00a0105e2c53df01010d01e29e02fe55d2668f0e05eff23e2c53ef0e04bbf23e2a0e02fe221fffea1fef20e2a769f0e411e4756f9e4bbbb774404fe04fe1e4a44044729f47bf31ff4a1fdf440a4473df3e43afe3afe1e4a224d21e52fe7e473ff1e0a2e3b708f441a9edb674f2edb1e0a1e52fe53af444b9f47af1a406f31ef30cf1adbdb4a4a1fcf0bfe0e0a5e52fed0e0,0xf0a0a784f91b484f340f1b215f0e1b1e0a1b1b6e5a12e1bcaca95a95e1b00ee11e1b09ee1792f78af20a38bf0a2783f1e1b1e1483fbb40df33ff331fbb1e1214f1d110a5e12aae12e0a3e1b0e1d0a5e1b2e0ad0a12e0a79ff0a0e1b1993e0a9a9a0e10e1b73af1b1b70bf111a2e0a00ee1b67cf2e1b1e0a791f2e0a20a0e1b593f1b1b545f114c2f482f1a40cf33ef330f1a1e1b213f1b0e1d9e1d6e129793f9d9290a0a2e15a995a6fff09ee167bf02ee15a995a1e14c1f1541fd59d95d481f1afe40bf33df32ff1afe1e1212f16e94e0a3e90e11e0a115e9110a0a1170af8e167af3e1789f0a0a782f14c0f540f99ca480f33cf1211fd2e0a112e0a5e15a991a05ee1790f2e0a5a995a1e147ff1a40af33bff0fe1a1e1210f117e0a5e1ce0ad9974bf997e1d3e1dd6e15a995a2e12a09ee178ff788f0a388f0a781f5a995a5e147ef1afe409f33af32df1afe1e120ff199d93e1b1be91199115a4e4a679f1139925a994bff47df339f120ef8990a99899d0e90a99114e5a95a1e4acaca95a9d03d0a00d00d01e300a0a0338fe739f3709f0038fe9e20fe678f2e20fe00e0a006e3408fca328f0ca1e20fe20df0eca1e0a1023594f0d320d01010541f0caca101658f38fe38fe55d6e20fe2e0ad0a0a3d0a00a0ad0ad000e0a38fe2e20fe677f3e0aca0a0a0407f334f327f020fe20cf0eca1e0a5a995ad11540f2a11012a2a,0x73df04fe04fe11ee1d754598f4570e04fe597f04fe04fe1e11a410f34af1a1e1221f1e1d01ee131a73cf30dee120d3598f0235e15027fe1a0a06c6c5e155d4e16e340ff6c349f01a1e1220f3e15edbae16edb1e10ebb348fbbbb1e121efdbdb3e11ebb7e15edb02ee120ebb7b0f0ebb1bbbb112e0a0edb1990a00ee9a2e0a6edb681f2edb1e0a0edb596fdbdb54cf114c8f0e9a347f9a9a1edb21dfdbdb5e0a5edb7bafdb1e0a7b6f0a0e13e9a5edb20e0a7aff0e0a16e91e25fe0e9680f1dbdb994c7f25fe346f121cf5e90e25fe1e4a1c1c95a0e91edb7b8f0e96e1223327b5f41e25fe881e25fe1edb0e0ad43edbd0a0edb2a2a2e4147b5f414d44d1edb07ee2a03eedb67ff2edb40a0a4d5a54595f455a1e52fe54bf444c6f0e2a344f2a2a1edb21bfdb0e1d03ee129d9d92901ee2a16ee15a995a1e1549fd59d95d0e2a343f2a2a1e121af1d03d0a2e01e38e2a0b0b0a0a031c0b3d0b0067ef1c1e2a101e0a1c1c20d3595f023549f01010d05e2a1c1c11d0e0b55d1c00e0a00d0e3d354af0e04c5f03e2ad0d1c1c219fd218f1c0e2a1e1b7a1f0a1b0e4799f44798f44794f0e1b44bb0a0abbbb0e1b73bf1b1b70cf44bbbe1b67df2e1b40a0a41b5d7f1e1b546f444c3f485fbb40ef341f332fbb1e1b216f0e1b0ebb3e1b0e0ad41414793f41b1b149e1b55a594f4d5a54bb3e0a1e90a0a7e9440e0abb1b3e4a0e5a78b,0xef05fe3a3f005fe1e1231f6e1de82ad3a7f0dd2a055dae106ee87d6f84e1d7474bf470e874af883e19a17e3f4e1d06ee1d745a1f470e85a0f883e1217def0e148ef41cf3a2f263f1e122ef1e17d6fce1796f11dddd9e1dbe162bf11dddd1e148df41bf3a1f262f1e122df15e86e17d6f180eee1795f11d72a4748f42a788776f8747f02ee65d06ee162af11d75459ff457885dbf859ef4e848cf41af3a0f261f1e122cf1e1d7e129d9748f92905ee15a995a16ee15a995add5939ef95d1e148bf1afe419f39df39cf1afe1e122bf1e1d7e120d359ff02303ee13993dd2a039ef02ad03ee15d01ee11e35e100cb0cb1e122af7e1683f8e14caf1489f417f39bfc9fe1e1e9fe02ee1ce85e11e8de12e0a0e8740f8806ee12e0a0e859af3e81a416f39af1a1e1c8fe0e62e10a0a2a0e0ad0e0a550a6e150e0ad0e0a1e1d2e1d1e1dddd7cbfae1d9e1682f4e1dddd7c5f6e14c9f1488f415f399f25ef1e1c7fe2e1d1801ee13e80bee15e8487f2bfe414f396f395f2bfe1e1225f6e10aee65d398fddd5d1e8be100ee60eee51e1d18de11e80bee19e8200413f2394f021e1224f6e13e81e26e12ad398f0dd2a055d08ee10e04fe2a449a9a0e04fe73ef04fe04fe5e1dbe1774470e04fe599f04fe04fe1e11a411f34cf1a1e1222f11ffe1121e104fe04fe9e10a7e120e17bef3e12e04fe2e11e04fe0aee19a1e11e04fe0a42e04fe,0x110e7d110e1a0b1e7815f4e5c3e70a0a770a0a775a6f1a2d5c5c72eba2e11e610a0a11eba713f1169cf7e5d0eee50e20e1d12eba0e62e0ad0a62e0a7f1f10eba166d2e0ad0a7c0f2e0a77ff10eba74ffbaba712f111adebad6e7a80cf2e0a22669f2e0a220eba5a5f22550f1121a23b2f22d1e7a1e0cfe0e77faf007f0f00e3770a0a01e0cfe711f0069bf9e23fe684f1e23fe770a20e0a221e0cfe4e3427f23b1f021e23fe23bf1e2de0cfed0101054df02ad3b6f0dd2a055d6e23fe0e0a1e7d3e70a0a770a0a70070a0a770a0a7774ef23fe1e7d4e5c73e0a773e0a0e75a4f40426f3b0f5c73e27e0cfe1771e0cfed1171a7d1a7a77110e7441e7d3e70a0a770a0a724fe24fe70a0a770a0a7774dfdada1e24e5c222e0a222e0a1e25a3f0e23aff220cfe771772e0a1e2822110e2d112d1a22dd0e210e27a1e21e803ee15e8be13e816ee15e8dd5d3adfd5d493f40fe424f3acf3abf40fe1e1238f11e8be100ee60eee51e8de11e80dee1de82a0dd3adf02ad5e155d4e17e80e0423f13fe3aaf013fe1e1237f6e12e0a4e1d2e0a0e874cf3e82e0ace1d2e0a0e85a2f3e81a421f3a9f1a1e1234f00ee60e10e0a2e10a0a110a0a7e10a0a110e0a13ee1491f420f3a8f265f1e1233f06ee61e801ee11e80bee15e8490f1a41ff3a5f3a4f1a1e1232f6e10aee651a3a7fdd1a5d1e8be100ee60eee51e8de11e80bee15e80e041,0xa0e27cef221e0a0e2759f2271df441a2e0a3eda6e20a09ee20e0a64df0e2d0e210e29a0e2d0e27a2e268e2636f0a00fe0a0a00fe00fe12e0ad2e0ad0a0e00fe7cdf33d2e0a9a2e0a0e00fe758f00fe00fe71cf331a5e65fe7a0a23e0a6e65fe686f2e65fe0a0cfe3e0a220e00fe5a9f4e323265fe65fe22240f2809f2770a0a70e27ccf2770a0a70e2757f2271bf30fe30fe69ffda1e23eda8e20e0a3e25abf8e23b9f5e20cfe2282e25b5f2e2d0e210e2d9a1e2dd3e262e27a3e23e181df0a0a81cf5e1818f8e180df0a0a809f1e1496f42af3b8febfe1e123efbaba8e1d6e1d1e11e83e104ee8be10a0a1e17a0f110e8752f3e869ef170ef72a4d42a705ee15d6e1635f110e85a8f3e854df754d457495f429f3b7f268f1e123df182e13e40a0a2e10a0a4e81be89e1770a0a770a0a7741a1a7441a2e1817f0a9e17a0e70a0a770a0a7747445c5c71e04fe0e77fbf0a0a7f2f72e04fe0a9a0e0a9a9a3e04fe714f12fe12fe1a9e33fe685f1e33fe770a0a71e04fe551f12fe12fe4ccf1a428f3b3f1a1e33fe23cf70e9ade04fed1a1e12fe70ef70e0a5e33fe51a3b6f7d1a52e7d3e70a0a770a0a712fe12fe1e0a1e1a1e0a2e1a751f41a33fe1e7816f4e5c770a0a770a0a775a7f5c73e9a7e04fe1770e04fe1a1a1170a1e72271a21e7d3e70a0a770a0a732fe32fe1a1e0a0e1a1e0a2e1a750f41a04fe1a1a11a1a9e1ffe,0xf42ff3c4f26bf1e6246f681df04fe77d0a0ad70e04fe7d4f04fe04fe0a9a0e0a9a9a1e04fe75ef04fe75df04fe04fe721fcccc1a1e33fe83af6e33fe68bf1e33fe770a0a70e04fe5b2f04fe04fe55afcccc4d1f1a42ef3bff1a1e33fe245f72e9a11d4e04fed1a1711a716f70e0a5e33fe21a3c3f7d1a270adb2e0a0edb7d3f440ade9a2e0a6edb68af2edb1e0a0edb5b1fdbdb559f444d0f0e9a3bef9a9a1edb244fdb0e0a7bafdb0a0ad0e0a13e9a7a7a0a6edbd21e0add4e0a7a1f0a1b0a0a1b1b80a12e0ad0ad2e0ad0a0e1b7d2f440a04fe3e0a9a9a0e1b754f1b1b720f441a5e1b7a0a23e0a6e1b689f2e1bd2e0a22e0a0e1b5b0f1b1b558f444cff499f1a42df3bdf3bcf1a1e1b243f1b81cfbb770a0a70e1ffe7d1f1ffe1ffe9a9a0e0a3e9a75cf1ffe4e9a04fe9a9a3e1ffef5fe1ffe1e9ad9a0e09df3e9a1e5ffe839f6e5ffe688f9e5ffe770a0a70e1ffe5aff1ffe1ffe557f09df09df4cef3e9a29ad0e9a5ffe5ffe0c0c242f7818fbaba60a0ad0eba7d0f66d0a0ad0eba75bfbaba71ff666a1f4ebad6e7a834f0a0a20eba5aef22556f662498f23bbf22d1e7a80df0cfe77d0a0ad70e0cfe7cff3770a0a70e0cfe75af0cfe0cfe71ef336a0f1e23fed6e23fe687f2e23fe0a20e0a221e0cfe5adf0cfe5acf4e342cf23baf321e23fe241f3e211d4e0cfed31313552f39ad3c3f3dd9a37a7ad6e23fe1e0a22e0,0x117edb3e15edb03ee100eedb1e10ebb3ccf1ebb2bbd0ebb1e124cfdbdb5e13ebb9e19e1b5e13e1b01ee100ee1b1e1dd25a3cdf5a2d49efbb434f3cbf3cafbb1e124bf1824f1b5e11ebbde15e26e1ce2106ee25e1bb0e2dce2de13e21e15e00fe01ee15e00fe5e1bb0dd3cdf0bbd5e17a7ad13e00fe2e1002021e124af1e1823f00fece12e27e1824f11bde10ebbbe1b7e1bb2e13e1b16ee11e1b1e1dd55a3c8f5a5d49cfbb432f3c7f3c6fbb1e1249f2e1823f100fe01ee11e00fe04ee13e2be00fe5e12a0dd3c8f02ad5e155d0e122e13e00fe2e1002021e1248f3e11e81e0a4e884af2e0a0e8760f3e82e0ace6836f2e0a0e85b4f3e81a430f3c5f1a1e6247f63e1880a0a9a0e0ad0e0a7a7a0a6e620e0ad0e0a3e10a5e87d5fae87d6f8d0e80e0a849f70a83ff0a70e875ff3e86a3f8716f79a4d49a71e683bf02ee67ad3e6835f70a82af0a70e85b3f3e8552f724d42749a]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 411 = stop_d_8.length := by decide +kernel
def stop_d_9 := dS 327 [0xb8142036b81420357142036614203567f2d1420357f9142035714203523d714249035729142035714203f8574b14203572a14203571420353871495d203577a1420357142031857281420357ced1420357142005d3571459203571982035602d1420357f3d14203571420350a77bd142035701d142035714203c857d81420357dcd142035714203c357391420357a81420357481420357142703570c142035708120356]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 411) (nx := stop_x_8) (dH stop_P 243 2049 [0xfd88d22d1ebaddddd22ad141fd2a21ebad88d9ebadd7ebad2ebad5d52e851e85fedbfe885befe5129f51ebab1fe5d18dd2e11e81dd18dd8d11d9e45fed2e45fe15d585d8850e155bdfe92fe5d0feb8fe51e45feb0fe511dddd1188dddd880e52ad13ffddd2add5d6e45fe0e19e85e11e809ee12e8de5d2e1d2e185fe2e8d5e8d2a1e5dd1e5d2e531fe5e51e86e15e8de11e8d2e12aae131fe4e1d00ee12e845fe3e74fe55d6fe5a0fe51e00df0fff5dcdfe2dd3ecdfed8d88cdfeddcdfe2dd2d74fe74fed6e8b02ee50e74fe2e5b7fe5e5002f0e5d0e57a0e5d0e545fe552a0e5d2e531fe2e579fe3e5dd75fedd75fedddd75fedd75fe0e2ad2e2ad2a2ad2e2a9e6cfed2e6cfed5d575fe5d5d5d52a52e2a6cfe6cfe550fef5002f0e2ad0e2a7a0e2ad0e2ad0e2a74fe3e2ad51e2a31fe31fe1e2a31fe2a2add2dd2dddd2dd2d2ad2a22ad2ad2ad2a6e8b00ee5d2e52a8e59dfe0e5002f0e5d0e57a0e5d0e5d0e574fe0e531feae5dd2cdd2cdddd2cdd2c002fddddd002fd2c2cdddd2c2cdd74fed74feddddd2add2a2cd2add2add2add2a0e59e31fed6e31fedd3e31fed5d52c5d5dd5dd52e2a552a552e31fe7afe31fe82fe5dd2dd2dddd2dd29e2a6e8b04ee52e2a5e5002f0e5d0e57a0e5d0e5d0e574fe1e2aae5dd7add7adddd7add7adddd7add7addddd5d57a5d7ad5d5dd5dd5d7ad2e7add004fdd004fd004fd004f1e,0xd5d141fd5d1eba1a9f88183f172f2a8ffe134f133f2a1eba8cfebad18dd2e11e812ad182ad882a0e12a2a9e4ffe201f2e4ffe11f3fa7fe18e4fee2fe81a8f11182fd7fe2abcfe132f131f2a1e4ffe107f4ffe11dddd1188dddd880e2a0e15e4ffe5d13ffddd5d1e8be12e82a0aee15e81e2a1e1106f1d2e1d2e1ba2e8d3e82e2ad2e1ba2e1d51e1dd1e11e86e15e8de12e84ffe3e12a6e1ba4e1d00ee11e8d2e152e12aa1fe130f2a1e1105f1d18dd2e11e87e2a0e12a110e2ad0e2a80e2ad0e2a4ffe2e2a9e54fe200fae54fe1a8fe1dff18c4fee1fe81a7f11181f0e2a12ff1e2a52ad0e2a1e54fe8bfe54fed18dd3e1d8d881dd18dd8d11d0e11e7a0eba11515151dcf5851b2f51a6f115170f512ef55d5579fe50e1dde10cfedd0cfe06ee152e10cfe51b1f51e116ff512bf51e1cffe1e580e1d8e12a0e1d0e1d2e1ba2e151fe11d12d0a3e1d1210a0a12dd2d11d6e8b6e5107ee551fe5580e5d0e5d50e10e52a0e5d00ee5dd00fe00fe1c6f0a00fe00fed10ad0a0e11a3f0a11dd1d11d11d100fedd2a0a146f0a2ad10a0a100fedd00fed11d5e51feddbe51fed2e51fe2e15515500fe51b0f5dcfe11516ef512af551fe51fe55cefe50e1dbe12dd20aee102ee51e1baba1e5dd9e1d2a1e5ddce52eba88d8d1e8dddd1ebad88d6ebaae5803ee510e5d0e5ba55d50e80e52a0e5dbe51dd2dd121ebadd0eba0e58d8d8819f,0xe8177fd3fe14dfb6fe1e1111f1e1dde1baba1e1dd7e124ef118244f237f83e12a1d0fee11e7f1181d2f1c1f83e151d0e1176f94febafeb5fe1e1110f1d101ee81eafe24df10e8233f02ee6207f4e611f6fe6fe10e8c2fe3e8188f8175f15efb9fe11cf1ebab2fe0e6d0e816e8222f0e82a8e619ff0e8589e1d101ee83e1d2e12a6e89ebad9e1206f8e1d2e156e8187f1174f84fed1fe11bf1e110ef1e1dae12a2e104fe2a232f2a09ee104fe1d1f97fe04fe1e12aa2fe139f2a1e110df1e180e1d8e150fe7e150e1d0e1d10ad0a3e1d152fe1be2a9e6bfe205f2e6bfe10a0a152fe1d0f1bcf52fedffe11186f0e2a138f2a2a1e6bfe10cf6bfe50fe2a2a80e2ad0e2ad2a0e13e2a52a0e10e2a50e2ad3e2add3afe3afe23df0a3afe3afed10ad0a0e1c7fe0a11dd1d11d11d13afe2e12a2a12a2a3afe2a231f2ae9fe112a03ee50fe204f2e50fedd50a146f0a5d10a0a13afe1cff1bbf3afedefe11185f173f2a93fe137f136f2a1e50fe8dfe50fe0e1dce13e2a4e1baba1e1dd6e11e2a0fee11ffe1cef1baf1ffe1e13e2a51d4e110af12eba88d8d1e81e2a87e2a9ebac6fe2eba1fdf1f5f1e2f1daf1ebaddfe88184f0e2a135f2a2a1eba109fba10e2ad0e2aba2a2ad2a0e80e2a8eba50e2ad0e2a1ddddd1d1ebadd0eba0e2a8d8d88222fd88dd8d1ebad2ad2a2e82a1ebac8fe882a03eeba202f2eba1fcf1f4fc5fe1d9fd,0x1264f5eba22bf11210f5eba20af6ebac1fe1195fe17dfd5fe153f8efe1eba117fbabaecfeba1e1d1d2e1d1d10ebaecfe1ba02ee125bf1253f0e11eba0bee11f8f11ecf0e11eba1e117cf165f152f83fe1e1116f2eba7e12a0e1d8e150e1d0e1ecfebaba8d8d0eba262f88dddd0eba23afbaba22af8820ff1ebad6eba209f2ebadddd0ebac3febabaa5fe8818afa3fed4fed2fe122f1ebab4feba0e80e1d12eba1e8263f0a11dd8826ef188ebfe10eba188dd2a0a23df0a2ad25ef125af0a252f0a249f10eba239fbaba229f1120ef5ebadd01eeba208f2ebadd50a1c6f0a5d1fef11f7f0a1ebf0a1dbf10eba98febabaa4fe11189f17af163f150f121f1eba9efeba1e800ee11e809ee15e8bffe162f14ff120f1e1113f11ae82a0e1d0e1d2e1ba2e150e1d3e1dde124ff118245f238f808ee11e8f1181d3f1c2f81e1178f161f14ef11ff1e1b3fe3e1263f0e183e1c7fe0e12a8e11a3f0e151e1d4e8ba4e8de1d2e12a2e15e8ba4e1d04ee1d2e152e15]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 36 = stop_d_9.length := by decide +kernel
def stop_d_10 := dS 7 [0x1420356]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 36) (nx := stop_x_9) (dH stop_P 243 51 [0xdd85fedd85fedddd85fedd85fedddd85fedd85fedddd9e63fed2e63fedddd85fedd85fedddddddd1e63fed63fe]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 10161683167736886533
def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 11]⟩, ⟨.or, [12, 2]⟩, ⟨.and, [15, 3]⟩, ⟨.or, [16, 8]⟩, ⟨.and, [17, 14]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 13) (p3 := 29) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127665__k13

theorem PEqualNP.Outside.V_meta_127665__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10161683167736886533 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10161683167736886533 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127665__k13.upper, PEqualNP.Outside.V_meta_127665__k13.lower⟩
