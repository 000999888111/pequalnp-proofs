import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_129889__k13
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
def WT : Nat := 0xffffffffffccffccfffffffff0c0f0c0fffffffff030f030ffffffffcccccc00ffffffffccc0ccc0ffffffffcc00ccccffffffffc0f0c0f0ffffffff3f003f00ffffffff33333300ffffffff00ff0000ffffffff00ccccccffffffff00300030ffffff00ff00ff00ffffff0000000000ffffccccff00cc00ffffc0c0ffffc0c0ffffaaffffff88ccffff5050ffff5050ffff3fffffff0000ffff3333ff003300ffff30ffffff3030ffff30b0ffff30b0ffff00ffcccc00ccffff00cc00cc00ccffff00c0ffff00f0ffff000cffff000cffff0000ffff88ccffff0000ff000000ffff000077330000fff30000fff30000ffcfccccffcfccccffccffccffcc0000ffccffcc33003300ffccffcc0000ffccffccff00ffccff00ffccccccff000000ffcc0000ffccffccffcc0000ffcc0000ffc0ffc0fff0fff0ffc0ffc0c0c0c0c0ffc0ffc03f003f00ffc0ffc033003300ffc0ffc000000000ffc0c0c0fff0f0f0ffa0ffa0ffa0ffa0ff3fff3fff00ff00ff3fff3fccccccccff3fff3fcc00cc00ff3fff3fc0c0c0c0ff3fff3fc000c000ff3f3333ff0f0000ff3f0000ff0f0000ff33ff33ffccffccff33ff33c0c0c0c0ff33ff3330303030ff33f030ff33f030ff33cc00ffffccccff333333ff330000ff333333ff000000ff332222ff332222ff30ff30fff0fff0ff0fff0fccccccccff0cff0cffccffccff0cff0cff0cff0cff0cff00ff0cff00ff0aff0aff0aff0aff02ff02ff02ff02ff00ffff00000000ff00ff00ffffffccff00ff00ff00ffccff00ff00cfc0cfc0ff00ff00cf00cf00ff00ff00c000c000ff00ff003f303f30ff00ff0033303330ff00ff0030303030ff00ff0030003000ff005000ff005000fcfc0c0cfcfc0c0cfcf0fcf0fcfcfcfcfcccfcccf000f000fc303030ffff3030fc0cfc0cfc0cfc0cfa00fa00fa00fa00f5f0f5f0f5f0f5f0f5c4f5c4f5c4f5c4f4f4f4f4f4f4f4f4f3fff3ffc0c0c0c0f3f3f3f3c000c000f3f30c0cf3f30c0cf3f0f3f033003300f3c0f3c033003300f333f333c0c0c0c0f300f300f300f300f300f30033003300f0fcf0fc00cc00ccf0f0fff0f0f0fff0f0f0f0f0fcfcfcfcf0f0f0f0f0fcf0fcf0f0f0f0f0c0f0c0f0f0f0f070307030f0f0f0f03030f030f0f0f0f030003000f0f0f0f000c000c0f0f0f0f000300030f0f0c0c0f0f0c0c0f0c0f0c0c0c0c0c0f0c0f0c030003000f0c0f0c000000000f03cf03c3c3c3c3cf030f030c000c000f000ff00f000ff00f000f000ccccccccf000f000c000c000f000f00030303030f000f00030003000eeaaeeaaeeaaeeaaee00ee00ee00ee00eaffeaffc0c0c0c0eaeaeaeafafafafaea00ea00fa00fa00e0f0e0f0c0c0c0c0df5f020adf5f020adddd00ccdddd00ccddccddcc0d0c0d0cddccddcc00000000dcdcdcdcdcdcdcdcd5c0d5c0d5c0d5c0cfff00ffcfcf0000cfcfcfcfcccccccccfcfc0c0cfcfc0c0cf0fcf0f30f030f0cf00cf000f000f00cf000000cfcf0000ccffccccccffccccccff00ffcccc0000ccfcccfc00f000f0ccccffffcc00ff00ccccffcc0000ff00ccccfcfcccccfcfccccccccc00cc0000cccccccc00c000c0cccccccc000000cccccccc00cccccc00cccc00ccffff00cccccc00c0ffff00f0cccc00c0cccc00c0cc3ccc3c3c3c3c3ccc33cc3300000000cc00cc00f0f0f0f0cc00cc000c000c00cc000000ccccccccc6c6c6c6c6c6c6c6c0ffc0ff00000000c0f0c0f000000000c0ccc0ccc0ccc0ccc0ccc0ccc0c0c0c0c0c0c0c0ffc0ffc0c0c0c0c0fcfcfcfcc0c0c0c0f0c0f0c0c0c0c0c0f030f030c0c0c0c0e0f0e0f0c040c040c040c040c030c030c030c030c000c0c0f000f0f0baffbaff30303030ba30ba30ba30ba30b0f0b0f030303030aeaeaeaeaeaeaeaeaaffaaffaaeaaaeaaaffaaffaabaaabaaaffaaffaa00aa00aaffaaff88cc88ccaafaaafaaaeaaaeaaafaaafaaabaaabaaaf0aaf0aaf0aaf0aaeeaaeeaaaeaaaeaaeaaaeabafabafaaaaaaaaaffffaaaaaaaaaaaaeaeaeaeaaaaaaaaababababaaaaaaaaaaafaaafaaaaaaaaaaaeeaaeeaaaaaaaaaa00aa00aaa2aaa2aaa2aaa2aa2aaa2aaa2aaa2aaa02aa02aa02aa02aa00aa00baf0baf0aa00aa00ba30ba30aa00aa00aa20aa20a800a800a800a800a0a0a0a0f0f0f0f0a020a020a020a0208a8a00008a8a000088cc88ccf8fcf8fc880888088808880880c080c0f0f0f0f080c080c080c080c08080aaaa8080aaaa80808a8a80808a8a753075307530753070f070f070f070f05f005f005f005f0055ff55ff55005500555555554444444455505550550055005544554455005500554055405550555055115511554455445510551055505550550455045544554455005500f5f0f5f055005500ddccddcc55005500cccccccc5500550075307530550055005540554055005500551055105500000077330000550000005500000054fc54fc54fc54fc4040404050505050404040404040404040004000c0c0c0c040004000500050003f3f3f3f150015003f3f3f3f0c000c003f3f30303f3f30303f3f0c0c3f3f0c0c3f3f00003f3f000033ffcc003333cccc33ff33fff0f0f0f033ff33ffcccccccc33ff33ff3030303033f333f3cc0ccc0c33cc33cc00000000333f333f000000003333ffff3300ff003333ff330000ff0033333333ff00ff00333333333030303033333300333333003333003033330030333033303300330033003300ffccffcc33003300ff00ff0033003300f3f0f3f030fc30fcfcfcfcfc30f030f0fcfcfcfc30c030c030c030c03030fcfc3030fcfc30303030ff30ff3030303030f030f030303030303000300030003000f0f0f0f02e2e2e2e2e2e2e2e22f222f222f222f222ee22ee22ee22ee22a222a222a222a220302030f0f0f0f0202020202020202015001500050005000f0ff0f00f0ff0f00f0f0f0f0c0c0c0c0f0f0f0f0c000c000f0c0f0cffccffcc0f0c0f0c0f0c0f0c0f000f00ff00ff000ccc00cc0ccc00cc0c0cfcfc0c0cfcfc0c0c0c0ccc0ccc0c0c000c000c0c0c0c0aaa0aaa0aaa0aaa0a2a0a2a0a2a0a2a0a080a080a080a0800ff00ffc0c0c0c000ff00ff3030303000ff000c00ff000c00ff0000ccffcccc00fa00fa00fa00fa00f000fc00f000fc00f000f0f000f00000f000f0c0c0c0c000ce00ce00ce00ce00ccf0fc00ccf0fc00cccccc0000000000cc00cccc00cc0000cc00ccc0c0c0c000cc000c00cc000c00cc0000cccccccc00c0cccc00c0cccc00c000cc00c000cc00c000c000c000f0008a8a8a008a8a8a00330033000000000030003000300030000c000c000c000c000a000a000a000a0000ffff0000ff000000ffccffccffcc0000ffcc0000ffcc0000ff00ccccffcc0000fc000000fc000000f0000000f0000000cc00cccccccc0000550000005500000000cccccccccc00000000ffffff0000000000ffcccccc00000000ff30ff3000000000fcfcfcfc00000000fcccfccc00000000ddccddcc00000000d0c0d0c000000000ccffcccc00000000ccccffcc00000000cccc00cc00000000a0f0a0f00000000088cc88cc0000000070307030000000000ccc0ccc000000000c0c0c0c0000000000c000c0fffffffffcf0fcf0ffffffffccfcccfcffffffffcccc00ccffffffff33003300ffffffff0c0c0c0cffffffff00c000c0ffffccccffff0000ffff33f3ffff0000ffff00ff00000000ffff00fcffff00fcffff0088ffff0088ffccffccccccccccffccccccffccccccff770000ff770000ff333030ff333030ff030000ff030000ff00ffccff00ffccff00ff00ffccff00ff00ff00ccc0ccc0ff00ff003f003f00ff00ff0033cc33ccff00ff000ff00ff0ff003000ffff3030fcfcccccfcfcccccfcfc3030fcfc3030fcfc0000fcfc0000fcf0fcf0cc00cc00faaafaaafaaafaaaf4fcf4fcf4fcf4fcf3f3c0c0f3f3c0c0f2faf2faf2faf2faf0f0f0f000f000f0f0f03030f0f03030f0c0f0c0f0f0f0f0f030f03000000000f000f000c0c0c0c0eeffeeffccccccccececececececececeaeaeaeaeaeaeaeaddd0ddd0ddd0ddd0d0c0d0c0d0c0d0c0d050d050d050d050cfcfcfcf45004500cfcfcccccfcfcccccfcf00cccfcf00cccf4f0000cf4f0000cf0f0000ffff30f0cf0f0000cfcf0000ccccffccccccffccccccccccffccffcccccccccccc0ccc0cccccccccc0c0c0c0ccccccccc000c000cccccccc0000cc00ccc0c0c0ccc0c0c0cc0c0c0cffff0c0ccc00cc0033003300cc000000cccc0000c0c0c0c0ccccccccc0c0c0c0c0ccc0ccc0c0c0c040004000c0c0c0c000c000c0c000c000f030f030c0000000ffff0000bbbbbbbbeeeeeeeebb330000bb330000b030b030b030b030aaeaeaeaaafafafaaaeaaaeaaafaaafaaaccaaccaaccaaccaac0aac0aac0aac0aa88aa88aa88aa88aa00eac0aa00faf0a2a2aaaaa2a2aaaa8c8c8c8c8c8c8c8c88888a8a88888a8a88808880888088807030703070307030555500005555000050f050f050f050f0500050005000500044004400440044003fff3fff0ccc0ccc3f3f00000f0f000033ff00ff3333000033ff00003333000033333333c0c0c0c0333333331100110033330000ffff0000333033303330333030ff30ff0000000030f0f0f03030f0f030ba30ba30ba30ba3030f0f03030f0f030303030b0f0b0f0222a222a222a222a20a020a020a020a00fff0fff000000000f0f0f0fcccccccc0f0f0f0f000000000c0e0c0e0c0e0c0e0c0c0c0c0ccc0ccc0c0c00000c0c0000020a020a020a020a00ffffff00cccccc00ffffff0000000000ffccff0000cccc00ff00ff00c000c000ff00ff000000cc00ff000000ff00cc00f000f0c0f0c0f000f000f000c000c000f000f00030003000cf00cf0000000000ccffff00cc00cc00cc00cc000c000c00cc00cc000000cc00cc000000cc00cc00c000c030f030f0008a008a008a008a0030003030303030000c000c0c0c0c0c0000fcfc0000fcfc0000cc000000cccc00008a8a00008a8a00000c0c00000c0c00000000ffc0ffc000000000f000f00000000000cc00cc0000000000c0f0c0f00000000000ccccccffffffffff000000ffffffff88cc88ccffffcccc00000000ffffcc00ffffccccffffaaffffff0000ffffaaaaffffaaaaffffa0f0ffffa0f0ffff88ccffff88ccffff5500ffff5500ffff44ccffff44ccffff30f0ffff3030ffff00c0ffff00c0ffff0000ffff00ccffff0000ff330000ffff0000ccccccccffff00003333ccccffcfffcfccccccccffccffcc0f0c0f0cffbbaaaaffbbaaaaff3fff3fcc0ccc0cff33ff33ff330000ff33ff33ccccccccff30ff3000000000ff303030ffff3030ff0fff00ff0fff00ff00fff0ff00fff0ff00ff00c0c0c0c0ff000000ffccccccfaf0faf0faf0faf0f8f8f8f8f8f8f8f8f3f3f0f0f3f3f0f0f3f30000f3f30000f0fcf0fcfcfcfcfcf0f0f0f0c000c000eeeeeeeeeeeeeeeeccffccff00000000ccfcccfcfcfcfcfccceecceecceecceeccccffffccccccccccccffff00000000ccccccccffff0000cccccccc3c3c3c3ccc0ccc0ccccccccccc0ccc0c00000000cc00cccccc00cccccc00cc00fcfcfcfcc0c0f0f00000f0f0c0c00000f0f00000c000c000ccccccccb0b0b0b0b0b0b0b0aaff0000aaff0000aaaaeaeaaaaafafaaaaaaaaafafafafaaa20aa20aa20aa20a8a8a8a8a8a8a8a88a0a8a0a8a0a8a0a7733773300000000773300007733000070707070707070705f0f00005f0f000055000000ffff00003fc03fc03fc03fc03f003f000f000f0033ff33ff00cc00cc33333333ffff00003333333300cc00cc33330000ffffcccc30fc30fc30fc30fc30303030fcfcfcfc303030300000000030003000303030300fff0fff0ccc0ccc0f0f0c0c0f0f0c0c0ace0ace0ace0ace020202020202020200ff00ff00ff000000f000f030f030f000f000f03030303000cc00ccc0ccc0cc00cc00cc00fc00fc00c000c00000000000300030f0f0f0f00000ffffffff00000000ffffccccccccfffffffff000f000ffffffff0000ff00ffff0c0cffff0c0cffff00ffffff00ccff3fff3f00000000ff000000ff330000fcfcfcfcccccccccfcccfcccfcccfcccfc30fc30fc30fc30fafafafafafafafaf3fff3fff0f0f0f0f333f33300000000f3330000f3330000f0c0f0c0f000f000f030f030f0f0f0f0f000f000fcccfcccddccddccddccddccdd550000dd550000dd00dd00dd00dd00ccccccccff00ff00cccc0c0ccccc0c0cc0c0c0c00000f0f0babababababababaaaaaaaaaeeeeeeee5555555500000000554055405540554055115511550055003f3f3f3f3f003f003f3f3f3f0ccc0ccc33f333f300f000f03333ffff0000cccc33333333f0f0f0f00fcf00cc0fcf00cc0ccc0ccc0c0c0c0c0cae0cae0cae0cae0c0ccccc0c0ccccc0c040c040c040c040a020a020a020a0200f000f00000000000c0c0c000f0f0f000000000f0c0f0c0ffffffffc000c000ffffffff0ccc0cccffffccccccccccccffffcccc33330000ffffc0c0fffff0f0ffff33ffffff0000ffff3333cccc0000ffff22aaffff22aaffff0000cccc0000ff00cc00ffffccccfcfcf0f0fcfcf0f0fcf0fcf0fcf0fcf0f0faf0faf0faf0faf0f0fcfcf0f0fcfcf050f050f050f050f000f000f0c0f0c0cf0fcf0f00000000cececececececececccccccccc000000cccccccc00cc00cccc0c0000ffff0000c0ffc0ffc0c0c0c0c0c0ccccc0c0ccccc0c0c0c0c0f0c0f0aa00aa00aaaaaaaaa0f0a0f0a0f0a0f0a0a0aaa2a0a0aaa28a008a008a008a008888aaaa8888aaaa808080808080808050005000f0f0f0f044004400cccccccc3fff3fff0c0c0c0c3f3f3f3fc0c0c0c03333cccc3333cccc333330303333303030f030f00000000000ff00ffff00ff0000ff00ffcccccccc00ff00ff003000300000ffff0000cccc0000c0c00000f0f0ffffffff30f030f0ffff0cccffff0cccffff000033330000fff0fff0ff00ff00fff0f0f0fffff0f0ffccffcc00000000ff3f0000ff3f0000ff33ff00ff33ff00ff30ff3030303030ff00ffffff00ff00ff00ff00ffffff00f333f333f000f000f0f0f0f050005000f030f030f000f000d0d0d0d0d0d0d0d0cfcfcfcfcf00cf00cccccccc44004400c0f0c0f0c0c0c0c0c0c0c0c0f000f000c0c0c0c030303030aaffaaaaaaffaaaaaaa0aaa0aaa0aaa088cc88cc88cc88cc8800880088008800555555005555550055105510551055103030303030f030f00f0f000c0f0f000c0f000f000f000f0000ff00cc00ff00cc00000000cccc00000000000000f000f0000000000000ccccffff333300000000ffc0ffc0ff00ff00ffaaffaaffaaffaaff00ff00ffc0ffc0fc54fc54fc54fc54f0f0f0f03030f0f0f030f03030303030f000f000f030f030ccccc0c0ccccc0c0ccc0ccc0ccc0ccc0cc0ccc0c0c0c0c0ccc00cc00ff00ff00c0c0c0c0c0c0f0f03333ffff000000000c8c0c8c0c8c0c8c0a8a0a8a0a8a0a8a00000000ffccffcc0000000030f030f0ffccffccff00ff00ffccccccffffccccf3f3f3f3f0f0f0f0cf0f0000cf0f0000ccc0ccc0cc00cc00cc00cc00ccc0ccc0444444444444444400cc00ccffff00cc00c000c0c0c0c0c000c000c000f000f00000000000cc00ccffffffffff330000ff00ff00ff30ff30f2f2f2f2f2f2f2f2cccc00cccccc00ccc0f0c0f0c0f0c0f0aaffaaffaaeeaaeeaaaa0000aaaa0000a0a0aaaaa0a0aaaa5500550055445544505050505050505044cc44cc44cc44cc3f3f3f3f0c0c0c0c2a2a2a2a2a2a2a2a00000000ccfcccfcfffffffff0f0f0f0ffffffff33330000ffffffff00f000f0ffff30f0ffff30f0fff3f0f0fff3f0f0ffc0ffc0ffc0ffc0ff33ff33cc00cc00f0f0f0f00000f030dddd0000dddd0000ccccccccffffcccccccc0000cccccccccc00cc00fcf0fcf0cc000000ffff000055005500555055504c4c4c4c4c4c4c4c3333333333003300ffffffff55005500ffff000000000000ff22ff22ff22ff22fc00fc00fc00fc00f0f0f0f0f030f030c4c4c4c4c4c4c4c4c000c000f000f000aa0aaa0aaa0aaa0a3c3c3c3c3c3c3c3c33cc33cc33cc33cc080808080808080800cccccc0000cccc0088aaaa0088aaaa0000ffff000000000000cccccccccccc00000000ffff00cc00000000f030f030ffffff00ffffff00ffff0000ffffcccccf00cf00cf00cf00ccfcccfcccfcccfcaaffaaff00000000aaeaaaeaaaeaaaea00ff000000ff000000cc00ccf0fcf0fc00cc00cc0000000000000000cc0ccc0cfff0fff0fff0fff0ff00ff00cc00cc0055445544554455443f003f003f003f0000f0f0f00000f0f0ffff2222ffff2222ff0fff0f00000000cfcfcfcf0000000030ff30ff3030303000f000f0f0f0f0f0ffff00aaffff00aaff550000ff550000ff00ff00330033003f3f3f3fcccccccc22aa22aa22aa22aa00f000f0ccfcccfc008800880088008800000000ffffccccff00ff00ccccccccccffccffcccccccccccccccc0000cccc33333333333300000f0f00000f0f000000f0f0f000f0f0f0ffffffffcccc0000ff00ff000f000f00f0fcf0fcf0fcf0fcf0c0f0c0f0c0f0c0a2a2a2a2a2a2a2a23fff3fff0000000000000000ff00ff000000000030303030ff0fff0fcc0ccc0cff000000ff000000c0c0f0f0c0c0f0f030b030b030b030b000fc00fc00fc00fc00cccccc00ccccccffffffff0000cccccccccccccccc0000c000c000c0c0c0c0330033003300330030f030f03030303000c000c0f0f0f0f0fcf4fcf4fcf4fcf4c000c000c000c00000c0f0f000c0f0f0c0c0c0c0c000c000c000c000f0f0f0f05555555555005500fffff0f0fffff0f0ccccccccfcfcfcfca0a0a0a0a0a0a0a033330000333300000ccc0ccc0ccc0ccc0000ff000000ff00ff00ff00fff0fff000cc00ccccccccccaa22aa22aa22aa22f0f0f0f00000f0f000c000c000c000c00c0c0c0cccccccccf0f00000f0f0000030303030f0f0f0f000c000c0ccccccccffffffff30303030ff00ff0000000000cccccccccc00cc00f0f0f0f0f000f000cc44cc44cc44cc44ffff3333ffff0000ff33ff33ff00ff002222222222222222ffffffff00cc00ccffff00ffffff0000ffccffccffccffccc0c0c0c0000000003f3f3f3f00000000ffffffffcc00cc00f0f0f0f0c0c0c0c0aafaaafaaafaaafaffffccccffffcccc00ff00ff00cc00cc0000aaaa0000aaaa00000000ffff000000aa00aa00aa00aaffff00f0ffff00f0cccc0000ffff0000ff30ff30ff30ff3030f030f030f030f0ff33ff3300000000ff0f0000ff0f0000f000f000f000f000ffffffffffff0000ff00ff00ffccffcccfcf0000cfcf000033f333f300000000f000f000f0f0f0f0aaffaaffaaaaaaaaaaeeaaeeaaeeaaee8a8a8a8a8a8a8a8aff000000ffff0000cccccccc0c0c0c0c33333333ccccccccf0f0f0f000000000cccc0000cccc0000ffffffffcc0ccc0c0a0a0a0a0a0a0a0a00000000c0c0c0c0ffffffffc0c0c0c00000cccc0000ccccffff3030ffff303033ff33ff00000000f030f030f030f030cc0ccc0ccc0ccc0c888888888888888800f000f000f000f0f0f0f0f030303030ffffffffff00ff00ffff00ccffff00cccc00cc00ccccccccff330000ff3300000000f0f00000f0f0fcfcfcfcfcfcfcfccc00cc00cc00cc00cccccccc0000000000ff00ff000000000c0c0c0c0c0c0c0c30303030303030303333333300000000c0c0c0c0f0f0f0f000000000f0f0f0f000cc00cc00cc00cc00000000ccccccccaa00aa00aa00aa00c0c0c0c0c0c0c0c0ffffffffcccccccc5500550055005500ffffffff00000000aaaaaaaaaaaaaaaaffff0000ffff0000f0f0f0f0f0f0f0f0ff00ff00ff00ff00cccccccccccccccc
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
def s0_d_1 := dS 11 [0xc98828fdc82]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s0_P 0 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := by decide +kernel
def s0_d_2 := dS 21 [0x8842342c83c9023028fd3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (dH s0_P 0 4 [0x10dd]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := by decide +kernel
def s0_d_3 := dS 4 [0x4023]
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
def s1_d_1 := dS 10 [0x2be22442e2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s1_P 0 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := by decide +kernel
def s1_d_2 := dS 22 [0x784234082357d423433e23]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (dH s1_P 0 2 [0xdd]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := by decide +kernel
def s1_d_3 := dS 4 [0x4023]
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
def s2_d_2 := dS 4 [0x4023]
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
def s3_d_1 := dS 10 [0xb1d024d4d2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s3_P 0 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := by decide +kernel
def s3_d_2 := dS 21 [0x8840340803c940330d403]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (dH s3_P 0 2 [0xdd]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := by decide +kernel
def s3_d_3 := dS 4 [0x4023]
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
def s4_d_1 := dS 11 [0xfb30d2c9492]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s4_P 0 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := by decide +kernel
def s4_d_2 := dS 21 [0xc940330d403fb42349423]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (dH s4_P 0 4 [0x1dd]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := by decide +kernel
def s4_d_3 := dS 4 [0x4023]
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
def s5_d_2 := dS 4 [0x4023]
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
def s6_d_1 := dS 10 [0x45d22b1e02]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s6_P 0 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := by decide +kernel
def s6_d_2 := dS 23 [0x76d02330d02357d02349023]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (dH s6_P 0 2 [0xdd]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := by decide +kernel
def s6_d_3 := dS 4 [0x4023]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (dH s6_P 0 4 [0xdddd]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 48414434739880108
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,32,128]
def s7_QM : List Nat := [1,2,16,64,256,512,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 4095 4 12 4096 68736258049 281474976710655 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 := dS 5 [0x40214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s7_P 0 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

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
def s8_d_2 := dS 14 [0xb82dbe3fbd4b83]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s8_P 10 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 2 = s8_d_2.length := by decide +kernel
def s8_d_3 := dS 70 [0x362f021402dbe14fbd401440e13f14c976d014c52f4024402f13f48a2f4024402643f4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 2) (nx := s8_x_2) (dH s8_P 10 2 [0xdd]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 9 = s8_d_3.length := by decide +kernel
def s8_d_4 := dS 89 [0x29d402153940215402173d540ba2156402152b402154021b8d5184021576d40215c9402154028fd1530d40215]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 9) (nx := s8_x_3) (dH s8_P 10 42 [0x109801107601dd5dd014011223100a01d10dd10dd01]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 12 = s8_d_4.length := by decide +kernel
def s8_d_5 := dS 5 [0x40214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 12) (nx := s8_x_4) (dH s8_P 10 20 [0xdddd14e01e1dddddddd112e]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 255020220199601034
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s9_B s5_B s5_L (by decide +kernel)
def s9_Z : List SliceD := [(1085102592571150095,3,[0,3,1],false),(12297829382473034410,3,[3,2,1],true)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,128,256,512]
def s9_QM : List Nat := [1,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1]]
def s9_d_3 := dS 12 [0x40c8142b0214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s9_P 2 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 2 = s9_d_3.length := by decide +kernel
def s9_d_4 := dS 5 [0x40214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 2) (nx := s9_x_3) (dH s9_P 2 4 [0xdd1]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 497092393899001574
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (71777214294589695,4,[2,0,1],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (12297829382473034410,3,[3,1,2],true) := mkSlice (w := 1) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (14757395258967641292,3,[3,0,2],true) := mkSlice (w := 2) s10_B s5_B s5_L (by decide +kernel)
def s10_Z : List SliceD := [(71777214294589695,4,[2,0,1],false),(18374966859414961920,4,[0,1,2],false),(12297829382473034410,3,[3,1,2],true),(14757395258967641292,3,[3,0,2],true)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_3
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,5,6,7,9,10],[0,3,4,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,32,64,128,512,1024]
def s10_QM : List Nat := [1,8,16,256,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 8 8 511 7 9 512 18049651735527937 9223372036854775807 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,3,1,2,4,5,6,7]]
def s10_d_2 := dS 14 [0x46d0ba345d4ba3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s10_P 8 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 2 = s10_d_2.length := by decide +kernel
def s10_d_3 := dS 14 [0x46d021445d4214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 2) (nx := s10_x_2) (dH s10_P 8 2 [0xdd]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 2 = s10_d_3.length := by decide +kernel
def s10_d_4 := dS 36 [0x88402154080215c94021530d402154940215]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 2) (nx := s10_x_3) (dH s10_P 8 13 [0x7026d35024d11]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 5 = s10_d_4.length := by decide +kernel
def s10_d_5 := dS 5 [0x40214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 5) (nx := s10_x_4) (dH s10_P 8 18 [0x225e01d1d1e03d3d311d]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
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
def s11_d_3 := dS 5 [0x40214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s11_P 0 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 646839366466537722
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,16,32,64,128,2048]
def s12_QM : List Nat := [1,4,256,512,1024,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 := dS 5 [0x40214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s12_P 0 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 9476281162516300674
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (18374966859414961920,4,[1,2,0],true) := mkSlice (w := 8) s13_B s3_B s3_L (by decide +kernel)
def s13_Z : List SliceD := [(71777214294589695,4,[0,1,2],false),(18374966859414961920,4,[1,2,0],true)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(0,0,2)]),(0,[(0,0,1)]),(0,[(2,0,1)]),(1,[(2,0,2)]),(1,[(0,1,2)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(1,[(2,1,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,7,8,9,15],[0,2,3,4,5,6,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,128,256,512,32768]
def s13_QM : List Nat := [1,4,8,16,32,64,1024,2048,4096,8192,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 10 10 2047 5 11 2048 17600780175361 36028797018963967 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[1,0,2,3,4,5,6,7,8,9,14]]
def s13_d_2 := dS 16 [0xe8e2b8d342e0b8d3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s13_P 10 0 []) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 2 = s13_d_2.length := by decide +kernel
def s13_d_3 := dS 65 [0x3a0214bed0214b1d0214ac2f0214408c814e8e421444f2f214442e01440c13f14]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 2) (nx := s13_x_2) (dH s13_P 10 2 [0xdd]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 9 = s13_d_3.length := by decide +kernel
def s13_d_4 := dS 89 [0x78402158840215402c815408021576d40215c9402154028fd1530d4021557d40215fb402154033e2154940215]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 9) (nx := s13_x_3) (dH s13_P 10 42 [0x10dd10dd100ad10910dd810107610510dd410103210]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 12 = s13_d_4.length := by decide +kernel
def s13_d_5 := dS 5 [0x40214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 12) (nx := s13_x_4) (dH s13_P 10 22 [0x10e00e12e0dddd12e0dddddddd]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 10083713430938749936
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s14_B s2_B s2_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false),(12297829382473034410,4,[1,2,3],false),(14757395258967641292,3,[0,2,3],false),(18374966859414961920,3,[2,1,0],true)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_3
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(1,[(0,0,2)]),(0,[(0,1,2),(1,0,3)]),(1,[(0,0,2),(2,1,3)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[4,5,6,7,8,9,11,15],[0,1,2,3,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [16,32,64,128,256,512,2048,32768]
def s14_QM : List Nat := [1,2,4,8,1024,4096,8192,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 10 10 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,2,3,1,6,7,8,9,4,5]]
def s14_d_2 := dS 14 [0xea57d1349dcd13]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s14_P 10 2 [0x76]) s14_cfg (LevelN_nil true s14_T 1) rfl rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 2 = s14_d_2.length := by decide +kernel
def s14_d_3 := dS 28 [0xea4b8144b8dcd14ea401440dcd14]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 2) (nx := s14_x_2) (dH s14_P 10 4 [0x76dd]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 4 = s14_d_3.length := by decide +kernel
def s14_d_4 := dS 49 [0x29d4021540ba215e0d42144b82144b8021588402154080215]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 4) (nx := s14_x_3) (dH s14_P 10 19 [0xe22e1dd22541dd543098]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 7 = s14_d_4.length := by decide +kernel
def s14_d_5 := dS 5 [0x40214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 7) (nx := s14_x_4) (dH s14_P 10 20 [0xd22dd122dd1d1d31e03e33e]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 12172289627275438316
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s15_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 := dS 5 [0x40214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s15_P 0 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 12304021926451391168
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s16_B s5_B s5_L (by decide +kernel)
def s16_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [64,128,512,2048,8192,32768]
def s16_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 := dS 5 [0x40214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s16_P 1 1 [0x0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 12460524401540771052
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def s17_QM : List Nat := [1,2,16,256,512,4096,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_3 := dS 5 [0x40214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s17_P 0 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 12465028069888666876
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s18_B s2_B s2_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192,32768]
def s18_QM : List Nat := [1,2,256,512,4096,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_3 := dS 5 [0x40214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s18_P 1 1 [0x0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 12609708415564820222
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192,32768]
def s19_QM : List Nat := [1,256,4096,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 15 12 4 16 18764998447377 281474976710655 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 := dS 5 [0x40214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s19_P 0 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 16910711687805332142
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s20_B s4_B s4_L (by decide +kernel)
def s20_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,3,5,7,9,11,13,14,15],[0,4,6,8,10,12])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,8,32,128,512,2048,8192,16384,32768]
def s20_QM : List Nat := [1,16,64,256,1024,4096]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 := dS 5 [0x40214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s20_P 1 1 [0x8e]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 16918030148870662856
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s21_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := []
def s21_d_3 := dS 5 [0x40214]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s21_P 0 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 17077872304630844
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (281470681808895,6,[0,3,1,2],false) := mkSlice (w := 0) s22_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (6148914691236517205,6,[1,4,2,3],false) := mkSlice (w := 0) s22_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s22_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (14757395258967641292,4,[4,2,3,0],true) := mkSlice (w := 2) s22_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (17361641481138401520,4,[4,1,3,0],true) := mkSlice (w := 4) s22_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s22_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (93823560602965,4,[1,3,2],false) := mkSlice (w := 0) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (6148820867675914240,4,[1,2,3],false) := mkSlice (w := 16) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_8 : SliceProp true s22_R s22_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_9 : SliceProp true s22_R s22_T (264913582878960,3,[1,3,0],true) := mkSlice (w := 4) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_10 : SliceProp true s22_R s22_T (280375465148160,3,[0,1,2],false) := mkSlice (w := 8) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_11 : SliceProp true s22_R s22_T (9838263505978427528,3,[4,2,3],true) := mkSlice (w := 3) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_12 : SliceProp true s22_R s22_T (11574427654092267680,3,[4,1,3],true) := mkSlice (w := 5) s22_B s5_B s5_L (by decide +kernel)
def s22_Z : List SliceD := [(281470681808895,6,[0,3,1,2],false),(6148914691236517205,6,[1,4,2,3],false),(12297829382473034410,6,[1,2,3,4],false),(14757395258967641292,4,[4,2,3,0],true),(17361641481138401520,4,[4,1,3,0],true),(18374966859414961920,4,[0,1,2,4],false),(93823560602965,4,[1,3,2],false),(6148820867675914240,4,[1,2,3],false),(12297641735351828480,4,[1,2,3],false),(264913582878960,3,[1,3,0],true),(280375465148160,3,[0,1,2],false),(9838263505978427528,3,[4,2,3],true),(11574427654092267680,3,[4,1,3],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_12
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(1,[(0,0,2)]),(2,[(0,0,1)]),(0,[(0,2,3)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[(3,0,2)]),(0,[(3,2,3)]),(1,[(0,0,3)]),(2,[(0,0,2)]),(0,[(0,1,2)]),(1,[(1,0,3)]),(1,[(2,0,3)]),(2,[(2,0,2)]),(1,[(3,0,3)]),(0,[(2,1,2)]),(1,[(0,2,3)]),(2,[(0,1,2)]),(0,[(0,1,3)]),(1,[(2,2,3)]),(2,[(2,1,2)]),(0,[(3,1,3)]),(1,[(3,2,3)]),(7,[(2,0,2)]),(1,[(0,2,3),(1,0,4)]),(0,[(0,1,3),(1,2,4)]),(1,[(0,2,3),(2,0,4)]),(2,[(0,1,2),(2,0,4)]),(0,[(0,1,3),(2,2,4)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,4,5,10,11,13,15,18,19,20,21],[0,1,6,7,8,9,12,14,16,17,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,16,32,1024,2048,8192,32768,262144,524288,1048576,2097152]
def s22_QM : List Nat := [1,2,64,128,256,512,4096,16384,65536,131072,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 41 41 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[10,12,7,9,3,11,1,2,5,0,28,8,23,41,13,29],[30,39,4,20,36,38,14,18,21,22,26,40,44,6,16,37],[43,52,15,17,19,24,25,27,31,32,33,34,35,46,48,49],[50,51,53,54,56,57,58,61,63,69,73]]
def s22_d_2 := dS 8 [0xea0523f3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_2 : LevelN true s22_T 2 s22_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s22_P 41 0 []) s22_cfg (LevelN_nil true s22_T 1) rfl rfl (by decide +kernel)
def s22_x_2 := toC16 s22_d_2
theorem s22_n_2 : 1 = s22_d_2.length := by decide +kernel
def s22_d_3 := dS 18 [0xea01163f498e0f4d34]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 1) (nx := s22_x_2) (dH s22_P 41 1 [0xd]) s22_cfg s22_l_2 s22_n_2 rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 2 = s22_d_3.length := by decide +kernel
def s22_d_4 := dS 123 [0xd10d421500d42afd1530dc6d0135ea76d013588469135dee402f4d54b2f02f4d3500d402f4d51802f4d353842f4d3500d43d402543d18023510d42135]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 2) (nx := s22_x_3) (dH s22_P 41 3 [0xd3ad]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 13 = s22_d_4.length := by decide +kernel
def s22_d_5 := dS 304 [0xd29d4021647d2f0213645902136448d0213600d40ba21610d4213510d4ba213610d40213642afd1354ba2afd13600de0d402164c6d021363840ba2364069213640c1d213600d4b80216394b802364b80ba236ea40213600d784021640f3d213600d884021638884213688421cb36402513f13600d402c81631d40235402f4d35402f4d1363842c813600d408021643d4021364a0d02136]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 13) (nx := s22_x_4) (dH s22_P 41 95 [0x21a8c7b1a23d1b1b7a7aba7ababa7a1b7aba421d5b1e4aa55aa0e5aa5b3a5aad435c3a120e521d21ad3a33a1203c1a2021e31e0d32b4311d11d3202b55d122cd6b0ddd]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 33 = s22_d_5.length := by decide +kernel
def s22_d_6 := dS 107 [0xd4021529d40213639402136402173d3640ba2136e0d402136384021364021cb364b8021367840213688402136402c813640802136]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 33) (nx := s22_x_5) (dH s22_P 41 369 [0xfe00fcec00cc9c7b4c6b1a1e21a1a5e23b3bde2d301e3111c2e36a6a0e1d441611770e1000c2e010e0bc1e0fbeb900222e00a0d4406600e70e020e093e01e30e01411d0071e161100113d0e6a10033220e300dcac4ddddd43a0a5a5a0a5a0a5a5a2e0a6ddb00e40b550b50b022fafa4d114e50e0d0e04007c2b1e0cbbb900222e0d1189a86680e788420e093e0144d00e40e846c400743e2a8852adfadd4884322344d113a889aeaea9aea9a1616dab10e4da55da5da3223d8844a4e5d3dd140e3119b3e3d880e14a1611770e1d3320e390e3d811dd0e1d0e40e144b114b71e161e1d8b48a8a49229d88d448a8a4acaca4aca4a7676]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 13 = s22_d_6.length := by decide +kernel
def s22_d_7 := dS 6 [0x402135]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 13) (nx := s22_x_6) (dH s22_P 41 28 [0x9d5e9dddd1e9dddddddd662e71e6776e6]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)

def s23_T : Nat := 253198295072213634
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s23_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (12297829382473034410,6,[4,3,2,1],true) := mkSlice (w := 1) s23_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s23_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (1085102592571150095,4,[0,3,4,1],false) := mkSlice (w := 0) s23_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (187647121205930,4,[2,3,1],true) := mkSlice (w := 1) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (71776119077928960,4,[1,2,0],true) := mkSlice (w := 16) s23_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_7 : SliceProp true s23_R s23_T (12297641735351828480,4,[3,1,2],true) := mkSlice (w := 17) s23_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_8 : SliceProp true s23_R s23_T (1080880403494997760,3,[0,4,1],false) := mkSlice (w := 8) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_9 : SliceProp true s23_R s23_T (9838263505978427528,3,[2,3,4],false) := mkSlice (w := 3) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_10 : SliceProp true s23_R s23_T (12249977906276641280,3,[4,2,1],true) := mkSlice (w := 9) s23_B s5_B s5_L (by decide +kernel)
def s23_Z : List SliceD := [(71777214294589695,6,[0,1,2,4],false),(12297829382473034410,6,[4,3,2,1],true),(18374966859414961920,5,[0,1,2,4],false),(1085102592571150095,4,[0,3,4,1],false),(1095216660735,4,[0,1,2],false),(187647121205930,4,[2,3,1],true),(71776119077928960,4,[1,2,0],true),(12297641735351828480,4,[3,1,2],true),(1080880403494997760,3,[0,4,1],false),(9838263505978427528,3,[2,3,4],false),(12249977906276641280,3,[4,2,1],true)]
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
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(1,[(0,2,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(1,[(3,2,3)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(1,[(0,1,3)]),(1,[(3,1,3)]),(6,[(0,0,2)]),(4,[(0,0,1)]),(5,[(3,1,2)]),(7,[(3,0,1)]),(4,[(2,0,1)]),(2,[(2,0,3)]),(6,[(0,1,2)]),(2,[(1,1,2)]),(4,[(0,0,2)]),(1,[(2,1,2)]),(4,[(2,0,2)]),(0,[(1,0,2)]),(6,[(2,0,2)]),(0,[(3,0,1)]),(1,[(0,1,2)]),(6,[(2,1,2)]),(0,[(3,0,2)]),(7,[(0,0,1)]),(5,[(0,1,2)]),(5,[(3,0,1)]),(7,[(0,0,2)]),(0,[(0,1,2),(1,1,2)]),(0,[(3,0,1),(1,2,4)]),(0,[(3,0,1),(2,2,4)]),(1,[(0,1,3),(1,2,4)]),(1,[(0,1,3),(2,2,4)]),(5,[(0,1,2),(1,0,3)]),(7,[(0,0,1),(2,2,3)]),(0,[(2,1,2),(2,0,4)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,7,9,11,15,16,17,23,24,25],[0,2,3,4,5,6,8,10,12,13,14,18,19,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,128,512,2048,32768,65536,131072,8388608,16777216,33554432]
def s23_QM : List Nat := [1,4,8,16,32,64,256,1024,4096,8192,16384,262144,524288,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 52 52 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[9,8,5,4,7,6,2,1,25,18,22,0,30,26,21,10],[15,17,19,16,20,40,14,41,11,12,28,13,32,49,37,42],[43,47,48,50,23,52,166,34,44,54,64,29,45,57,62,68],[3,36,53,58,63,65,66,67,97,167,169,263,46,56,60,75],[82,83,92,108,174,189,265,24,27,39,70,71,73,77,84,91],[93,94,95,96,99,103,119,122,123,124,127,132,133,134,145,146],[152,154,163,168,170,178,187,264,55,59,61,69,72,74,88,89],[90,98,102,104,106,107,117,118,120,121,125,126,128,130,131,135],[138,147,150,151,153,155,158,159,160,161,162,175,176,177,179,181],[185,186,190,194,221,259,279,280,289,412,441,31,33,51,76,79],[81,87,100,101,105,113,114,115,116,129,136,137,139,140,141,143],[144,149,156,157,164,165,180,182,188,192,193,196,201,207,208,213],[224,231,232,233,234,235,236,238,242,243,244,245,252,253,254,255],[256,257,258,261,268,271,272,275,278,281,282,283,284,285,288,290],[295,296,298,310,317,332,333,337,338,342,343,349,351,355,365,366],[415,417,443,449,458,461,35,38,78,80,85,86,109,110,111,112],[148,171,172,173,183,191,195,197,198,199,200,205,206,211,212,214],[215,216,217,220,222,223,225,226,227,228,229,230,237,239,240,241],[250,251,260,262,267,270,274,276,277,286,287,291,292,293,297,299],[300,301,302,303,304,305,306,307,308,309]]
def s23_d_3 := dS 119 [0x64d385bd24ebd02e8464d39d024ebd069094ebd0693442aed1de8464d0d1de5d4f7d421dd4408f2f24762f3a234e1e2c0bae4e7d02c4e449dcb0d34]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s23_P 52 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 13 = s23_d_3.length := by decide +kernel
def s23_d_4 := dS 1267 [0x23540fae21dd517e400fd25400fd2abe587e4021dd596d02fa353a0213f1353ad6d21356fe021353a0303f235383ae9235ea3ab80353ab80dcd353a0dcd135c5e16e02359a2fdbd3a035dbd3a093e353a093e13588d8e21358840690958840d1de858812d3a13588dbd3a235883ab8235402913f15f8e021ffd5b1ddc023531d96d023531d458d23597e4c813538420ce354029fde854029fd095ba2f021353842bbe3538408ecd35a4d42f4d35a4d408b835a4d4b82354bc7e02354b0298d3540298dc2d5fdd402d2d540298dd2d5f7d402d2d541d42c0bae541d42c0d53f541de1e2c035e1e2c023541d40b0d354b41d2c0354b2c0b0d3541d403d2d540b0dc2d354098db0d354b2b41d0354b2b0b0d3541d42c0c2d5ddd402c2d540b0dc2d4402b0dc2d542c0b0dc2d541d40d2d441d42c0d2d542c0b0dd2d5f7d42c235fdd180235f7d4b82354b41d013541d01305e5fb4b0d135494b0d13598e3a180353a18093e35883a18235a4d18423566db1d0235e7d66d0235469e02c4e5479e02cbe5c94069095c940d1de85cdd402e85c0e4020954ad2f213545ddc0235fb99dc813541bec813538407f2f2538402733f538884223d5884205d23d549dc02e8549dc0209549b4dc8135c8e4c813572d494b0d358849dc23549dc02bce549dc02ece549dc2c2358892d4923592d4900fd2592d49021dd579db1d023588492123d5,0x991ed40253842ae2e8564d3802e5d53821d0234e5385bd42e8538458d2e8564d380250d564d38026b538ebd0209538ebd02353896d0209538cbd0209539d402e8564d0209439d40690951ed402095e7d40209539d40693540d1de8e5d564d02d1de8502d1de834e564d02d1d35e7ddc0235e7d180235f7d92d4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 13) (nx := s23_x_3) (dH s23_P 52 67 [0x2ffe30c3a9c30c3d3a3ac30feac04fe4c1dd3addd9c3ad3a3cd03fedd112a32a3bfbd3b9b3b0e9b0e3b9b3b2a2a3e3b1e9b2e18b8cd053bbb0dba]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 130 = s23_d_4.length := by decide +kernel
def s23_d_5_0 := dS 1519 [0x4b7830d01364b30d0c81363845d4023645d4b802364b45d02136c930db80236c930d0c8136c945d02136fb4592136372f402136fb99d02136401be213638fb402e8638fb40209638272f4023688472f421363888fb423688fb4b823639fb4c8136fb4c8173d363840a5d258840a5d2164080a5d21688fb4a5d2163840223d588402123d640802123d688fb42123d688fb4fed2368840205d3688fb4205d3640a5d205d540205d23d540a5d2105d6402105d23d64b800ad236400ada5d216400ad2123d6400adfed23638402e6d364b802e6d3640a5d2e6d16402e6d123d640fed2e6d36402e6d05d3649459213649b4d02136fa2f402136c8e4021363849402e8638494020963849dc02368849b1d2136388849423688494b823639494c8136494c8173d364b384902364b884921364b492c813638c9490236c949b80236c988492136c949c8135c9492c8136c949d4d2136c9497cd2136c93a0213672d88402364b72d023572d884942364b72d49023672dc949023672d49402bce672d49402ece672d4942c23649dc023572d49dc023649dc021368879d494236c979d49023692d4902354bb1e021363a021353884d4023684d4b8023684d4d4d213684db1d0213672d84d4023684d79d4023649b1d02136394083e1364083e173d36bbd4b802364bbbd02136bbd79d4023646d490213688fb4921364902123d54902e6d136,0xddd40213640b0d135402b0d13642c0b0d13647e4021363a1802354cc2f02358878184236b1d18023588b1d180236792f40235184082c83688184082368866d4023666d408023666d479e02566d402c4e566d469e023666d402cbe3638c9402e8638c940209638c940693638c940d1d3638cdd4023638c0e40236c94069136c940d1d136cdd402136c0e402136c919e02136402d13f136162f402136c9402fa3631dc940236c9408c8136c999d02136384d4d02364d4db80236884d4d21364d4d2c8136c94d4dc8136b0e4d4d2136c9402033f36c9f1e021368847cd2136852fc94023684d47cd2136c9b1d0213630ddc02354b3830d0236]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5_0 : LevelN true s23_T 5 s23_d_5_0 := levelStep_fast (nl := 130) (nx := s23_x_4) (dH s23_P 52 307 [0xe2a2c2a2c2a2c2a2cdd00e2a2c107fe0dd0012e03e5ad06fe0066fe8c66003e5a1e0d0d00e85a5abefe0e30e5a3a3a3365fe5a30e5ad0dd64fe05fe113fe133fed0ddd1e012e0112fe01d088001e5a32fe166882200d0022012125511fe1c1010fe35cdada31fe5ba355dabadcdd3d330055dc0e0d0e500dbb0ccbbcc1e03a3a00d9e00e1ac11334c33dabc310c310dd10004fe03fe00dd0e8223e011223e022101120083a000b0b4a0b000b0b004fe0e04a0e04ada2ffe3ba9c5d0daba3c88d00a0a111e0a0ddd11003fe000a0dadad01ebadd1e4a20b20012e08c0d033020e0bb4400d3e0]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_1 := dS 1481 [0x6448dc8135448d0c813699d40c8136448d2c81369931d402364020ce13631d4e90236972f402136993842c83638402c8e8638402c80964029fd35384029fd36402c81e86402c8109621e402353a2c813531d8840236400f2f213696d0802136092f402136402bbe136cbd08021364080bcd136f82f4021364080ecd1363820d40823638408e9236dc408023692d40802364082f4dc836408c81350d6a4d42135a4d42c813699408c8136408b8c835a4d40135a4d4080136408b82c836a4d402136ca2f080213638884023688408b823688408c81363846d4023646d4b8023646d42c81368846d421364b402fa364b3a021364bb1d021364b31d402364bf1e02136a6d402fa363aa6d0213631da6d402362b3a0235c7e402352bfdd4023640298d352b40298d364b2b7802364b2b8802364b2b02c8364b2b0802362b88402c2d62b402c8c2d62b88402d2d62b402c8d2d62bf7d402364b2b0acd23640acd2d2d54b2b02ccd36402ccdc2d58842c02364082c023641d42c03541d42c0236ddd42c023642c0b0d3542c02b0d3640d2f2c02364b2c02352b41d40352b41d42c0362bddd402362b40b0d352b402b0d362b42c0b0d364b2b2c023642c02c2d542c02d2d542c0acd23642c02ccd362b47e402364b2b003e236fdd40213640298d136884021c2d6402c81c2d6884021d2d6402c81d2d6f7d40213641d4013541d42c0136,0x88784e913688a4d4013688784b823688408a21688402189688402fa36883a02136b5e40263e168840bcd13688458d2136e52f884023627e4021ffd688402233f368840ecd1368842cd213688f8e02136884021553f6884021953f68840d1d13688448d213688ab2f0213638b1d40236b1d4b80236b1d18021368b2f40235e5e31d4023631d402fbe3631d402c89ce631d402c8fce6402c819ce6402c81fce631d12d40236402c8d3e3642cd2c813696d02c8136402c8c3e36402423f13631d402350d6458d2c8136662f40213640023fc81364590c8136b4d40c8136402c81ca6402c811b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5_1 : LevelN true s23_T 5 s23_d_5_1 := levelStep_fast (nl := 130) (nx := s23_x_4) (dH s23_P 88 389 [0x23fe1cfe11d022fe00d521fe002d5102a2a63fe2a2ad8c1e11e01132a52a132a152a43fe05513d3131306ffed2a2a12aac132a132aeb2aeb2aeb112aebd4c2aeb12a11fe4c2a2a020fe0d41fe2a40fe2a2aaa5e033dd2a2a132a132a0e02e13e011012e0551d01efe1dfedd51103ffe106fe1d1103efeebeb5e0d1cfe1d0e010b0b020b0b001144110e00e13dfe002e10e00e16dfe15fe2a1bfe003cfe4e02a6efe6cfe2a240bd422400d0b241afe1d2a2a1dd2a2a6bfe08fe022e6b0e1d13e6b242e5b111afe13e5b009b9b113bfe2e8bdd7b09fed8b09fedabad07b13b3b09fe8b2a2a3afe2e7bd8b08fedaba00dabadd0b0b0038fe8b3e118fed18b102fe0e12a68fe17fe12a1afe69fe0e7b37fed0e2ad2a7b2a2c2cec02a119fe16fe2a24ddba0b2edaddddd113eda1ebad1dd0e13ebad0110babad0e02a2a13132a31132ad002fe1102fedd102fe5e102fe2a]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_2 := dS 1321 [0x250d638402ecd3638402e8e5d63821d402e8664d3802e853802e834e538402e850d638402e5d369938402e8638402e86b664d3802353839d402096384d6d020963839d402363812d4020963820d402096384e902096402e809538e7d4023640692095406923096402d1de85402d1de836cdddc402362b2fdc40236dc402e85dc402095dc4069236dc402d1d36e7d402136262f40213692d400fd2592d4021dd592d40fae23617e92d4023692d402abe3687e92d4023672d92d402367896d0213678459013678b4d4013678448d01367899d4013638784e923638408a2538402895408a2189612d402fa36402fa350d699402fa364e902fa3602e40235408a2fa5408a2fa36402fa895402fa389600d3a021363a0261d13612d3a021363a021350d6993a021363ae902136383a02353ab802353ab802136c5e3a021361b2f3a0213616e3a0235dbd3a0235dbd3a021363a18021363a08a2153a08a21363a0218953a02138963a0f3d2353a02fa35bed0f3d235bed02fa3588402d3e36884dae21368896d0213688402c3e36885bd42136884021ca68840211b688f7e42136884027ad3688cbd0213688408be13619d884023688b7e40136993888423638884236b63888402e8638884020963888406936388840d1d3688dc40236884021e868840210968840691368892d402368812d784136883a2135883a4213688a4d42136,0x8fe42cd023612d4ded0216bfe4ded0236d8e02135d62f40215edd402150d6172f40213697e4021369940273e16b52f402bcd36d0e4e902166bd402153842cd02363896d02351ed40235381ed40236384ded0236ffe40235385bd423538458d23538458d023638402b33f3638edd423538edd4023638421ce353840273e3638cbd0235993812d402638402bcd3638d0e40236384e9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5_2 : LevelN true s23_T 5 s23_d_5_2 := levelStep_fast (nl := 130) (nx := s23_x_4) (dH s23_P 135 451 [0xe3550072fe0e0131331163fe25542fe25531e00e3c7fe33881155fe3e8cb30e813cb550e1550e3a3e053fe0e3a5552fe550e3a10e51e180e100e1330e032afe330e0daa1051dfe53fed54fe1528fe2bfe0e53d30afe29fe30b0b50fe337e8d1e85a5a4ffe33dd51fe5109a3a3a0afe0e3d3d3329fe30b0b4efe331e8d5a00fefc1cb0e31d000fe7afe3d5a5acbd5a55311d510e350e8d1e87bfe4dfe0d1d0e146fe15513fe1d1d33151d113371fe1dd05fe164fe1511d14dfe88118bc8805fe5a33113a3a115a0c3a3a11550e1d01e1d00eda2efe4bfe27fe55da8334ebafb3378fe4afeba3a33d0dd351bdd35ca83a135fa21c1c26fe1ffe212a112a2a1520fe47fe00e13300550e10e500aa1d0e0115e010e01dd0d070fed11ffe047fe0d1e1010023fe0dd110011d75fe11d0110e0145fe0dd001e173fed1e10016e010e00e14e010e0119e024d130e11efe71fe3146fe152ad0d04fe44fe013312a03fe70fed11d00107fe]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5 : List (List Nat) := (s23_d_5_0 ++ (s23_d_5_1 ++ s23_d_5_2))
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := (LevelN_append s23_l_5_0 (LevelN_append s23_l_5_1 s23_l_5_2))
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 437 = s23_d_5.length := by decide +kernel
def s23_d_6_0 := dS 1458 [0x8a6d40213788a6d402137a6d402c8137a6d408021372b78402362b88402362b402c8362b40802364b2b02352b402c2d52b402d2d52b40acd2362b402ccd3642c02352b42c02362b4003e2362b884021372b402c81374021c2d54021d2d540acd2136402ccd13642c021364003e213678184023688184023618402c83618408023666d4023539c9402137c9402173d3738c94023638c9402137c94021cb37c94b80236c97840136c978402137c988402137c940c8136c9402c8137c9408021372fec9402137c94021133f374d4d02136c94d4d02137b0ec9402137407cd2136c9407cd213784dc94021373830d4023630d4b802367830d401368830d40213730d40c813630d402c81374b30d0213645d40213645d30d402137403be213630d403be2137c930d0213639fb402137fb402173d3738fb4023638fb402137fb4b8023688fb4213688fb402137fb42c8136fb4080213740a5d215fb40a5d216402123d5fb402123d6fb40fed23640205d35fb40205d36fb402105d37400ad2136fb400ad2137b0e402136402e6d136fb402e6d137f62f402136394940213749402173d373849402363849402137494b8023688494213688494021374942c813649408021374b4902136c9490213672d4023572d494023672d4940213779d4940236b1e40213684d40213684d4940213740283e136bbd402136bbd49402137fb4902136,0x402f4dc83612d402c8137d8402c8137402c81350d7409c2c81373940c813639402c813740c8173d36402c8173d3799402c81374e902c813738402c83638402c81374b802c8367842c81368840c813688402c8137f1e40213612d40802137408021350d720d40802137994080213740802136b7408e902137384080236408b802364082c81364080c813640802c8137e82f408021374080213363f77840213678408013688402136884082136884080213746d40213646d408021374b38402364b784021374b884021374b402c81374b4080213738a6d402367]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6_0 : LevelN true s23_T 6 s23_d_6_0 := levelStep_fast (nl := 437) (nx := s23_x_5) (dH s23_P 52 2427 [0xd0fb43fe41fe8a1dfe6a2200dd099e020e0113e096ffe40fe9a19ae3d1e30d0d05ee200d0223e033003efe3dfe006dfe0c3fe0442e002ee5d1e50d0d01ee48c04400d4e00e255001cfe3cfe006cfe0c2fe0e08c000efe0efed6e03300e5006bfe009fe06fa2e00e6883a3a2e103a3a81e6fafa0d0101ee0a8800d4e0d800d3a000efa103bfe2e0ddfafa002445e1d0e101199e6a099ddd10093e02200e400e300e60092e02443366300dd996a6a006e9bb900dddd100bb0010e02200e403311661e10e05c0019fe63104fe24d0d2d00618fe066d6312ffe8837fe017fe015fe3e05530dc011e0ddeaea05fe0d000eea2e0aeaea6632412fe4a4a0e0a0dfe0dfeec0eaea0eaabab36fe2e010feea1e05530cc09c0e06600eea0e016fe0e935fe966fe32fe10019fb2200d0e911e9dd0fb907fe8a0030fe6a6a0e92200dd0908fe4e034fe67fe6e011e092efe219a00996a6a240e244dabdd224406feabbffeabab31fe3c2e422000e44e2dd0ddd065fe11fe10013e4d00d105c0d83a3a883a3a80d010d9e0a7e64a660a6688d0d0d3e03a080ac011e0dd4a4add0d0eea00ea244ad30dfe0dfed0ab0d3e055304c003fe1e0eaea0a0aead0ea0a0aea110010e0d0e010e02200e403311662e123e0d3e0dd009924433663006ad9d0dd006ad1244336600330dd09de01d0e10d0e6a112444e1916a101d009d92200d4e0d41e0d2e2,0xa00112200e4006a0e0d00220e01eaad5a00d000bfe997efe8a98a2442006a0bfed9d2e91e8a0442091e058fe6e0d05e7a0e07a00bfed02442009d1e6a2cfe2e9a11355335530d0dbe0ad35d53d5ad5a0e33e0a6324db2cb26633688000e0a10a15fe3550e87bfe00dc11ddddcaca0a0ad6d6caca66324ddd6d60a0add00d62fe62fe00caca0aca0e4a25fe4a36fe4a4a3553007afe00cc0eca1b1b25fe3e0225e0220011001106a0124cad14fe6a6a35fe027fe228fe79fe009922be034fe002a2a2020e04ffe0e024fedca0fc24cfe24fe67fe209950fe0d0110ca6242bd336cadd0dd024433663002e6a9bc5e6ad02c1fe214efebc0d024cad9d904433660033000e6a00d6e05c3e0dca0e0214fec0fe6a04bfebcd0d0880026fe0a0e188550e177fe0010a2e11b1bd0a4e161fe61fe001b1b111c4a4a25fe1e4a355300c6fe009c0e1bcaca25fe0049fe0e011010e01229e0221e100223e048fe4e02a2a090e01024fe11b1124fe9110e24224d1cdd22440b0b2247fe3c1e420e40e2dd1001d0e976fe0e9244336631e9000e11e90e176fe20e044336600330990200117e011b0e0911211d1d22d14e422fe355624d006d021fe0d35d660368845fe2e044fe30020fe50010c5fe2e0ddfafa004a4adfa355660244a0efe0efe23fe0fafa0fa3e03300e5006efe0c4fe0e00afa0e09942fe1ffe1efe3ffe119fb22000e6add,0x1e10014e02200e4000eaa661e10e05c00222e011017e021e1d8a10011e924421e8a00111e90e10bfe5bfe1101fe6a6a91d1d00dd05bfed06a6a116a2efe244336636a6a006a0e9110d1108503e3a26fe0a17fe80e50a0a06fe0a0b0e858180050e858691fe49fe255dd2242090fe16fe24d2242400d38ffe2d48fe08fe2004248efe23c242433a05e3a33a33a001e83a330e83a3a3255dd2244024244200d3400224424210e091fe0e02200e40e10e0d000e23e10e011611d1e100190fe0e9244200111e9e5fee3fe88fe07fe8a8a5afe6d60442091e0108ffe6e0e4fe8dfed0d00600e2a007a7a0e102440e1918efe1e6a0e187fe2e19a9a20e40e22e4dddd22e48cfe0b8afe0b86fed8fe0bd3fe06fe0bae49e21dd1ce22e689fe66d7fe2e60e35e41dd1be40e28bfe2e6d6fe2e60e52441e1d01d3e4b0e1d6b4e1d5fe60ffe0ffe2441e15afe01d4e2bd5b6e185fe6dbdbdababadadababada0d0ddababadadddddd0e60d03ee4a2442d1ddddd0e1d4e4adda66dba66d6d0e600e6007c7c04420d00e1d4e0664a0600e6068a8a66384fed2fe82fe6d606632a2a7a83fed1fed000e2a8e30e63e3661e31dd103ee27e4665e5661e51dd101ee40ffe2e12440e15e60ffe0d01bdfe1e4b110edb6db2442669e1db082fe015e2b67c67c7c667c02e64a2442005e4ad1ddddd0e1bcfe8e4a04421e60e4a00d011ae059fe2e0aaa,0x553607a08a7a7a3e0edfe8e042d37ad4002d0d01317add044242d30d9dfe13d7a0e2a0e7a2a7a112a7a22fe19fe1e2ad2ad2ad2a132a1dd8a2a7a1e2a0e7a2a2a7a7a2a2ad2ad2a7a112ad2a7a21fe18fe8a8a7a7a132a0d100d3a8fe9cfed00d3d055300cfed2e016e0ddd0d2a2a7a7a0e01132a2a7addaa2a2a055308a1e09bfe9afe0d00e7a07a9e011015e07a7a0e1dbe02a2a7a7a9001fe00d8a1001fe10094fe0e04cfe1e04433660033099023e0119a1dd6a9dfed115dfe9a1dd6a9cfe241d242419a0d5cfe1d242442dd0e103550e10cfe11e9fe02e19a2e1d102dfe9bfe9afe09a9a113553008a2dfe1e9ad9a099fe09c1d1d1101fe1dd1e158fefc1e8fe100d0e0deb0e02a2ad0d001fe3e019a1d001fed119a14d6a2]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_1 := dS 1116 [0xc2150d6edd4021364021ce1364021ca540211b54590213640e3d2136b4d402136f7e402136448d0213699d4021364027ad35451d0213640273e136cbd021359912d402169920d40216408be2136402bcd13619d40235d0e40213640903f21364e902150d64e90216b6b7e402136402ecd1363812d40236d8384023638402350d638409c2363820d402369938402363840236b6384e9023638402e8538402e8363840209538402309638406923638402d1d36dc4023538dc402364021e85402109540692136402d1d136dc402136962f40213640c1d213619e402136384023592d4023512d78402137784021350d73978401367840173d369978402137784e902137387840236784b80236408a21578408a21678408a2137402189578402189678402138977840f3d236402fa3578402fa363a021353a402136783a0213678bed02136b3d88402137884021314d78812d402137d888402137884021350d788409c2137398840213788402173d378820d402137998840213788402136b7884e9021373888402363888402137884021cb37884b8023688784213688784013688784021378840263e137b5e884021378840213ffd727e884021373fe88402137884021333f37402c813640802136b1d40213688b1d40213784d88402137b3d402c8137402c81314d7e5e402c8137402fbec813731d4023531d402c83631d402c8137,0x402d3e3542cd0213640dae213696d02135d812d40216402c3e354ded02136407e2f21365bd402136458d02136409]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6_1 : LevelN true s23_T 6 s23_d_6_1 := levelStep_fast (nl := 437) (nx := s23_x_5) (dH s23_P 321 2122 [0x6f2e145ffe0e0183f00221e05ffe33195f4182f200ee5d1e5015bf0101ee4110014e025ffe050e1194f1e10e0181f00440e02d005193f180f40e16e03300e51e1610e017ff0e017df0e01e6d1d2e10d0d1e6aaaa015af01098fe093fe1e6d5a5a00fe011e0110014e0dd00dd0030e10e017ef0e017cf0e01d1dd1d2e10d0d0d11dd0162f159fa5fe010d0d0d11dd014fe013e0161f0097fe092fe0e6fe10081fed0014fe012e04433660033000e6a3e0110014e0dd00dd00d0e1d2e1a5fe00200110014e02200e400d0e1d1e10e05c00155252344331b3fe8adadfedd92404428ad138fdaffe244224113bf17a7add7adabfe8a8a0e7a2a2a08add9a0feb5fe24db0fe2424d8ab4fea3feb2fedaefe242442dd100145fe37fe3553001114af00dcdddd8a8ad07fe311a18a8a113dddacfe9a9a8a8a0cfe9ab1fe002dfe8a8a0cfe8a23feecd8a3553009a2dfe1e8a149f00ccd1159fe3e1dd0e100ecfe1d0d9e01e100ebfe0d1d01dd8add9eafe158f24d4dd2d8a24154f2d8adddd948a2a2addddd93318a2a044336603e7a093e018e019a0e102444e1913e6add0096fe0e980fed927fe9930fe24433113000e90e6a90c7ffe1afe91090c000c9028fe0132a50020443132a00146f5200145f34140f113af10f8fe0f6fe05efe01095fe0e7fe029fe011e07e632e6d2e60d0d05efe1e016e0dd0e7a2a2a3e07a2a2add32a2a,0x1872fe838fe60fe2e61b5f110e31b1f2e60e31d331d33dd331a03e8d880a0e86660fe3633661b4f3388d551b8fe55d116bfa7fe12e3a55fe5a15a46fe5a69fe60fe661b7f2e60e51b0f2e611d551d5510551ad55d5e3a33d31e61b6f6333a3a3550e116af111a017cfe11d00e1dd4e1aaaa1aff13551e1301169f112bfe0154fe1dd6e17a7a1aef183a3a883a3a80168f09efe5e0a4afe2e0a05fe05a3a3a85ad5ad1e0afafa0e6110a68fe355312bfe5a10e0a311d866d3a66d6d6fa1e5a61e5a8e30e63e3661e31167ff3fe103ee27e4665e5661e51166ff2fe101ee4aa2e12440e15e6aa165f117a7a11aa52fe11d0117a2442669e17a00e7aacfe117a00afe0151fe163a3afafa66fafa66fafa62e5a110a12fe24421e01e0a0e5a0afe5a130e4a2e18a0018a24424e10e8a1002afe112445e19a000e8a119a0d0100abab61e5ac8fe1e04421e6eaea0e5a2afe013e03553355300cfe019e0a7e60e33e0a355335530164f0eefe059e4a10fe0d35d53dddd1e4a6d0e3b3fe25519bf190f2aa1d0effea4fe25519af18ff2aa11aa1aa2e17a7a4e1d0e1d0e10eaa1aa0e1d1aa1d1aa1e130e17a7a0e1255199f18ef2f5feb6feb2fe255198ff7fe18df20d12e019ef30019df50e10e018cf000e0a3e1aaaa00f1fe11b1fe0e0aaaa111e03300e5009a0e0a6feaa018bf004a4a0e0ae3d1e3015cf0107ee2110014e030e119,0x36601e39001221d0f10e01e17e08e30e63e3661e31176ffefe103ee2de5661e51175ffdfe101ee48a68a1e68a8a11a3fa9fe124420e65e8a0a9fe10e68a75fe3afe0d039fe04421e61e7a8a8a0e7a0e0117e0ca6ca66ca1a2ffffe61e5a115a6afe24420e62eca0e4b5a0039fe0e10e0174f0e024400eaa1e61e9a4e069a69a0e69a9ab7feabfefcfef9fefbfe24420e61e9a0b7fe2e9a0e69a0d01bfe61b61b61b1a0ffafe1c1c61e5acb5a74fe5a5a4420e61b1b0e5a0e1b5a001bfe1101ee3661e30173f0102ee2113007e390013e2be31e0f21cff30901007e200ee31cef1e30172f0a2fe01ee2bbfe33e2440020e40e3112e246e0d0e00e40e31e21ddf0413e510e46e15171f112015e42e566d7e51ccf50202b0fea1fede40170f019e48e52e63e42e51def1cbf5003e47e510096e45e150e09015e42200bafe550e3117e400d2e0d00e35e423e1316ff16e211e3662e140011e2be31c9f30404aefe9ffe7e23133bbfe4e855d003d880a0a1e81bcf330e8631d3d131e10e50e3a0e1d002e3a60e1d2e1330e51d5055d5d5bafe3e3ad5511c4f0e53a3a0e3131e1d1dd103e83e10e38831e05dfe3e810d0e0d000a0a1e8b8fe33000e5d55055b5fea8fe001c2f0e51e3a15d132e3a11a1a155d001000e50b4fe4e00e3b9fe0e5003d0e30b6fe5cfe0013d157e81baf1e51a0e831d33db9fe3116cff4fe13d8d0e87dfe8,0x1ee3661e3117bf13ff103ee21dcf3adfe13ef2e366d1e304415e21e302e36600e3004410020e017afae000ee31dbf1e31a4f179faafef0fe01ee2132e2111e33e11e7f0e41e4f21de5661e51178f13cf101ee4d0e41d8f5112e566d1e519017e42e56600e50090140e0117e00e50e01d6f50e0177f04e405e50e609a9a220e0d004e41d5f51d4f55affe139f4e5aaaa2217e422d43e131e3f3e2d221d2f11d1f33111e24e3559013e22e]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6 : List (List Nat) := (s23_d_6_0 ++ s23_d_6_1)
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := (LevelN_append s23_l_6_0 s23_l_6_1)
def s23_x_6 := toC16 s23_d_6
theorem s23_n_6 : 270 = s23_d_6.length := by decide +kernel
def s23_d_7 := dS 236 [0xb3d4021364021314d612d402136d84021364021350d6409c213639402136402173d3620d40213699402136402136b64e9021363840235384021364021cb364b802357840213688402136402c8136408021364b402136a6d4021362b402352b4021361840235c940213630d402136fb40213649402136]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 270) (nx := s23_x_6) (dH s23_P 52 1394 [0xe00fe185fe2cfe0ddd07077d033fe0d8ad8adddd8add8adddd8adddd8addd57fe56fefccb94ffe978fe926fe74fe921fe8a93efe96afe915fe36fe95cdc2d4d4d2d8a8a6d6d8a8ad57fe56fedfccbdd1e93cdd7ad7a204d402d7a7ad6dd601a1ad7adddd7adddd7a57fe29fe56fe0d0d0dd0d7a2cfe2afe0d0dd51fe0afec9fe04efe04bfe049fe73fe044fe7a7013fe070d001cfe3dfe039fe1bfe035fe00cc019a19ad1d2e1dddd9ad11d9a00fe1fccbddd2d414d219a9a61619a9add1ddd6a4dfe6a27fe6a48fe1143fe9a13cfe6a16a34fe6abc6a6add6a6afb12e26e523e5d1e5dddd5e277fe57e738fe2e70c77e5224422442244223e42e20e44e30e40e3d1e3dddd04ee27e3442244224422444e24422442dddd7d9e7d24d42d6d6dd6d4c60e1a221e40e24421a1e61a1a334421a1e60e1a1dd1755e70e1a7e7d21e6d44e6d0e6d0e6d0e6d0e60e1a24422442dddd9e75e1ad2e1a71a1a2440e24422caddca2442caddddcaddddddce7ec2e7ac7221e422caca6d6dcaca0e7dd13feddd3cd7ec72440e24422e124421bd11d1bd6cddd6c7d9e7ec5e7221e4221a166c611a6c0e7dd33fe6cddfb6c7d724422442faddfa2244220dd0dfa0ddd0d02ee7bb7d2d244d4d4221a1adfa60d6dd1a0ddd0ddd01e7bb724422442eaddea2244220dd0dea0ddd0d7d8e7d3e7bb771e21e422eaead6dd601a1adead0ddd0dd1e7d7,0xe518bfecffe104ee41a2e5d0e52e3d0e4d8e4de50e23e4137f2e5d2e4d2e45efe33a1fe1e598fe8afecefe7dfe0bee46e2dbe30e54e3a0fe1e3189fecdfe122d2d0eee21a1a660e35531a1a0e60e3553661e1a97fe188fe81feccfe13553660e1a5a5a42fe5a15a19fe5a12fed21e6d43e61e1ad0e6d0e6d0e622e61e52661e1a1e63550e31e60e1a33553d2e6d0e61e1a96fe187fe59fe80fe1355322e6d0e60e1a5a5a20fe5a15a18fe5a32fece3a6fe3e39ffe1e30e1fe055fe08ee21a2e3d2e3d0e2d0e20e4d2e272e21e4d7e5d3e55dfe1e595fee0fe7ffe7cfe03ee48e5d0e4d0e42ae4d4e51a6e5d2e4d5e50e33e4a4fe335cfe1e50dffe054fe0bee44e2d8e3d339efe1e394fedefecbfe2bfe8e3d0e2d0e240fee2dddddddd93feddfe58fe53fe0a28fe0a4cfe0a41fe0a09fe0a17fe0a11fedd6dd6d6d60e1add0a0a4c661a1a661a1a335511a1e61a1a335531a1a662e1a1dcfe0bfe135531a1e61a1a5a5a40fe5a15a16fe5a10fed21e6d44e6d0e6d0e60e1ad0e672e61e53e399fe0e63551d2e6d1e633550e31e61e1a086fe01055372e6d0e60e1a5a5a1ffe011e03553355392fedbfe7efe52fe7e1ad1a1a35534a1efe4a3bfe4a08fe4a31fe1ad1e1a1aa1aad1d11d1d110d0d0d11daadafe5afed9fe2cfe000fe1050fe079fe04afe1122feaa01dfe3ffe03afe11e0d2dd40d4dd201a1ad160d6d11a0d4f,0x9e30e63e3661e318dfe84fe101ee24e52255225522558e2be31e44e3662e31e44e3661e31e2fe83fe109ee44e3aafe7e3a7fe2e3a3fe1e35bfe8cfed0fecafe08ee21a2e3d0e32e5d0e2d0e2d2e272e22e4dbe5a2fe1]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_x_7 := toC16 s23_d_7
theorem s23_n_7 : 29 = s23_d_7.length := by decide +kernel
def s23_d_8 := dS 6 [0x402135]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_8 : LevelN true s23_T 8 s23_d_8 := levelStep_fast (nl := 29) (nx := s23_x_7) (dH s23_P 52 44 [0xd1ad1adddd1add1adddd1adddd1adddd7d7d7dd7d1a7d7d7d7d]) s23_cfg s23_l_7 s23_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 9 := lowSearch s23_B s23_l_8 (by decide +kernel)

def s24_T : Nat := 9847402028155338744
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (71777214294589695,4,[0,2,1,4],false) := mkSlice (w := 0) s24_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s24_B s19_B s19_L (by decide +kernel)
def s24_Z : List SliceD := [(71777214294589695,4,[0,2,1,4],false),(12297829382473034410,4,[1,2,3,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[3,4,5,6,7,8,9,10,11,12,13,14,15,19,21,23,27,31],[0,1,2,16,17,18,20,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,524288,2097152,8388608,134217728,2147483648]
def s24_QM : List Nat := [1,2,4,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 2 2 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,1]]
def s24_d_5 := dS 6 [0x402135]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s24_P 2 4 [0x11]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 12299307418158885614
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s25_B s9_B s9_L (by decide +kernel)
def s25_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,3,5,6,7,9,11,13,14,15,16,17,18,19,21,23,25,27,29,31],[0,4,8,10,12,20,22,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,8,32,64,128,512,2048,8192,16384,32768,65536,131072,262144,524288,2097152,8388608,33554432,134217728,536870912,2147483648]
def s25_QM : List Nat := [1,16,256,1024,4096,1048576,4194304,16777216,67108864,268435456,1073741824]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_5 := dS 6 [0x402135]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s25_P 1 1 [0xae]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 12304096693242097344
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (281470681808895,4,[1,3,0,2],false) := mkSlice (w := 0) s26_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s26_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s26_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s26_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (4919131752989213764,3,[2,3,4],false) := mkSlice (w := 2) s26_B s2_B s2_L (by decide +kernel)
def s26_Z : List SliceD := [(281470681808895,4,[1,3,0,2],false),(6148914691236517205,4,[1,2,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(18446462603027742720,4,[0,1,2,3],false),(4919131752989213764,3,[2,3,4],false)]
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
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[6,7,9,10,11,13,14,15,22,23,25,27,29,31],[0,1,2,3,4,5,8,12,16,17,18,19,20,21,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [64,128,512,1024,2048,8192,16384,32768,4194304,8388608,33554432,134217728,536870912,2147483648]
def s26_QM : List Nat := [1,2,4,8,16,32,256,4096,65536,131072,262144,524288,1048576,2097152,16777216,67108864,268435456,1073741824]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 5 5 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[4,0,1,2,3]]
def s26_d_4 := dS 13 [0x3940135602135]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s26_P 5 0 []) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 2 = s26_d_4.length := by decide +kernel
def s26_d_5 := dS 6 [0x402135]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 2) (nx := s26_x_4) (dH s26_P 5 8 [0x41d33e0d2]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 16910993162782108334
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s27_B s13_B s13_L (by decide +kernel)
def s27_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,2,3,5,7,9,11,13,14,15,16,17,18,19,21,23,25,27,29,30,31],[0,4,6,8,10,12,20,22,24,26,28])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,4,8,32,128,512,2048,8192,16384,32768,65536,131072,262144,524288,2097152,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s27_QM : List Nat := [1,16,64,256,1024,4096,1048576,4194304,16777216,67108864,268435456]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_6 := dS 6 [0x402135]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s27_P 1 1 [0x26ee]) s27_cfg (LevelN_nil true s27_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 7 := lowSearch s27_B s27_l_6 (by decide +kernel)

def stop_T : Nat := 12304092295471561264
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,1,9),(4,0,16),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,9,[2,1,5,3,4],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (17361641481138401520,8,[4,5,1,3,0],true) := mkSlice (w := 4) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (12297829382473034410,7,[3,2,1,5,4],false) := mkSlice (w := 1) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (4294967295,6,[3,0,2,4,1],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (14757395258967641292,6,[0,2,5,3,4],false) := mkSlice (w := 2) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18374966859414961920,6,[0,2,1,5,4],false) := mkSlice (w := 8) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (264913582878960,6,[5,0,1,3],true) := mkSlice (w := 4) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (23925738098196565,6,[2,5,1,4],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (47851476196393130,6,[2,5,1,4],false) := mkSlice (w := 1) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (5787213827046133840,6,[4,3,5,1],true) := mkSlice (w := 4) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (17361376567555522560,6,[1,5,3,0],true) := mkSlice (w := 20) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (187647121205930,5,[3,2,1,5],false) := mkSlice (w := 1) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (6124988953138320640,5,[2,1,5,4],false) := mkSlice (w := 8) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (65535,4,[3,2,0,1],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (225176545447116,4,[2,3,0,5],false) := mkSlice (w := 2) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (14757395255531667456,4,[0,2,3,4],false) := mkSlice (w := 34) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (17361641477096079360,4,[0,1,3,4],false) := mkSlice (w := 36) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (365072220245,4,[2,1,5],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (730144440490,4,[2,1,5],false) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (88304527626320,4,[5,3,1],true) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (176609055252640,4,[5,1,3],true) := mkSlice (w := 5) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (23925373025976320,4,[5,1,2],true) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (47850746051952640,4,[5,1,2],true) := mkSlice (w := 17) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (5787125522518507520,4,[3,1,5],true) := mkSlice (w := 20) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (11574251045037015040,4,[5,1,3],true) := mkSlice (w := 21) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (1426085120,3,[2,4,1],false) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (4629771061636907072,3,[5,3,4],false) := mkSlice (w := 6) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (5764695485306654720,3,[4,5,1],true) := mkSlice (w := 12) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (13889101254044418048,3,[0,5,3],false) := mkSlice (w := 22) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (14757170078986272768,3,[0,2,3],false) := mkSlice (w := 50) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (17361376563513262080,3,[0,1,3],false) := mkSlice (w := 52) stop_B s5_B s5_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,9,[2,1,5,3,4],false),(17361641481138401520,8,[4,5,1,3,0],true),(12297829382473034410,7,[3,2,1,5,4],false),(4294967295,6,[3,0,2,4,1],false),(14757395258967641292,6,[0,2,5,3,4],false),(18374966859414961920,6,[0,2,1,5,4],false),(264913582878960,6,[5,0,1,3],true),(23925738098196565,6,[2,5,1,4],false),(47851476196393130,6,[2,5,1,4],false),(5787213827046133840,6,[4,3,5,1],true),(17361376567555522560,6,[1,5,3,0],true),(187647121205930,5,[3,2,1,5],false),(6124988953138320640,5,[2,1,5,4],false),(65535,4,[3,2,0,1],false),(225176545447116,4,[2,3,0,5],false),(14757395255531667456,4,[0,2,3,4],false),(17361641477096079360,4,[0,1,3,4],false),(365072220245,4,[2,1,5],false),(730144440490,4,[2,1,5],false),(88304527626320,4,[5,3,1],true),(176609055252640,4,[5,1,3],true),(23925373025976320,4,[5,1,2],true),(47850746051952640,4,[5,1,2],true),(5787125522518507520,4,[3,1,5],true),(11574251045037015040,4,[5,1,3],true),(1426085120,3,[2,4,1],false),(4629771061636907072,3,[5,3,4],false),(5764695485306654720,3,[4,5,1],true),(13889101254044418048,3,[0,5,3],false),(14757170078986272768,3,[0,2,3],false),(17361376563513262080,3,[0,1,3],false)]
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
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(1,[(2,3,4)]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(1,[(0,2,3)]),(0,[(1,1,3)]),(1,[(1,2,3)]),(1,[(2,2,3)]),(1,[(3,2,3)]),(0,[(0,1,4)]),(0,[(1,1,4)]),(0,[(2,1,4)]),(0,[(3,1,4)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(1,[(0,1,2)]),(0,[(3,1,2)]),(0,[(1,1,2)]),(1,[(1,1,2)]),(1,[(3,1,2)]),(1,[(2,1,2)]),(0,[(0,0,3)]),(0,[(2,0,3)]),(0,[(0,0,4)]),(0,[(2,0,4)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(1,3,4)]),(0,[(3,3,4)]),(1,[(0,1,3)]),(0,[(2,2,3)]),(0,[(1,2,3)]),(1,[(1,1,3)]),(1,[(3,1,3)]),(1,[(2,1,3)]),(0,[(0,2,4)]),(0,[(1,2,4)]),(0,[(3,2,4)]),(0,[(2,2,4)]),(4,[(3,0,3)]),(7,[(0,0,2)]),(7,[(2,0,2)]),(2,[(0,2,3)]),(1,[(2,3,4),(0,1,2)]),(7,[(0,1,2)]),(2,[(1,2,3)]),(1,[(1,1,2),(2,3,4)]),(7,[(1,1,2)]),(2,[(2,2,3)]),(1,[(2,3,4),(3,1,2)]),(7,[(3,1,2)]),(1,[(2,3,4),(2,1,2)]),(2,[(3,2,3)]),(7,[(2,1,2)]),(7,[(0,0,1)]),(7,[(2,0,1)]),(0,[(2,0,1),(0,0,1)]),(0,[(0,0,1),(0,3,5)]),(6,[(0,2,3)]),(21,[(0,1,2)]),(6,[(1,2,3)]),(0,[(0,0,1),(3,3,5)]),(6,[(2,2,3)]),(10,[(2,0,2)]),(0,[(0,0,1),(0,2,5)]),(10,[(0,0,1)]),(6,[(0,0,2)]),(6,[(1,0,2)]),(0,[(0,0,1),(3,2,5)]),(6,[(3,0,2)]),(0,[(0,0,1),(0,1,3)]),(0,[(0,0,1),(2,1,3)]),(0,[(0,0,1),(0,1,2)]),(0,[(0,0,1),(1,1,2)]),(0,[(2,1,2),(0,0,1)]),(0,[(2,0,4),(0,0,1)]),(0,[(0,0,1),(2,0,2)]),(6,[(0,0,3)]),(0,[(0,0,1),(1,2,3)]),(6,[(1,0,3)]),(6,[(3,0,3)]),(0,[(0,0,1),(2,2,3)]),(6,[(2,0,3)]),(0,[(2,0,1),(1,3,5)]),(0,[(2,0,1),(2,3,5)]),(0,[(2,0,1),(1,4,5)]),(0,[(2,0,1),(2,4,5)]),(0,[(2,0,1),(1,2,5)]),(0,[(2,0,1),(2,2,5)]),(0,[(2,0,1),(0,1,3)]),(0,[(2,0,1),(2,1,3)]),(0,[(2,0,1),(0,1,2)]),(0,[(2,0,1),(1,1,2)]),(0,[(2,1,2),(2,0,1)]),(0,[(2,0,1),(1,2,3)]),(0,[(2,0,1),(2,2,3)]),(4,[(2,2,3)]),(0,[(0,1,3),(0,1,2)]),(0,[(0,1,3),(1,1,2)]),(0,[(2,1,2),(0,1,3)]),(0,[(2,1,2),(2,1,3)]),(0,[(3,1,2),(0,1,3)]),(0,[(0,1,3),(0,0,2)]),(21,[(0,0,2)]),(0,[(2,0,2),(0,1,3)]),(0,[(2,1,2),(1,1,3)]),(0,[(1,1,3),(0,0,5)]),(0,[(2,0,2),(1,1,3)]),(0,[(1,1,3),(0,2,5)]),(1,[(1,2,3),(0,1,5)]),(0,[(1,1,3),(3,2,5)]),(0,[(2,1,3),(2,0,5)]),(0,[(2,1,3),(1,4,5)]),(0,[(2,1,3),(2,4,5)]),(0,[(2,1,3),(1,2,5)]),(0,[(2,1,3),(2,2,5)]),(1,[(2,2,3),(2,1,5)]),(0,[(2,1,3),(0,1,4)]),(0,[(2,1,3),(1,1,4)]),(0,[(2,1,4),(2,1,3)]),(0,[(2,1,3),(3,1,4)]),(0,[(2,1,3),(0,1,2)]),(0,[(1,1,2),(2,1,3)]),(5,[(1,2,3)]),(0,[(2,1,3),(3,1,2)]),(0,[(2,1,3),(0,0,4)]),(5,[(2,1,4)]),(0,[(2,0,4),(2,1,3)]),(0,[(2,1,3),(0,0,2)]),(0,[(2,0,2),(2,1,3)]),(0,[(2,1,3),(0,2,4)]),(0,[(2,1,3),(1,2,4)]),(0,[(3,2,4),(2,1,3)]),(0,[(2,2,4),(2,1,3)]),(6,[(3,2,3)]),(0,[(0,1,4),(1,1,4)]),(0,[(0,1,4),(0,1,2)]),(0,[(0,1,4),(1,1,2)]),(0,[(2,1,2),(0,1,4)]),(0,[(3,1,2),(0,1,4)]),(0,[(0,1,4),(1,2,4)]),(0,[(0,1,2),(1,1,4)]),(0,[(2,1,2),(1,1,4)]),(10,[(2,1,2)]),(0,[(2,1,4),(3,1,4)]),(0,[(2,1,4),(0,1,2)]),(0,[(2,1,4),(1,1,2)]),(0,[(2,1,2),(2,1,4)]),(0,[(2,1,4),(3,1,2)]),(0,[(3,2,4),(2,1,4)]),(0,[(3,1,4),(0,1,2)]),(0,[(2,1,2),(3,1,4)]),(0,[(2,1,2),(0,1,2)]),(0,[(0,1,2),(2,0,5)]),(0,[(0,1,2),(1,4,5)]),(0,[(0,1,2),(2,4,5)]),(0,[(3,1,2),(0,1,2)]),(0,[(0,1,2),(1,1,2)]),(0,[(0,1,2),(0,0,3)]),(0,[(2,0,3),(0,1,2)]),(0,[(0,1,2),(0,0,4)]),(0,[(2,0,4),(0,1,2)]),(0,[(2,0,2),(0,1,2)]),(0,[(1,2,3),(3,1,2)]),(0,[(0,1,2),(1,2,4)]),(0,[(3,2,4),(0,1,2)]),(0,[(2,1,2),(1,1,2)]),(0,[(3,1,2),(1,1,2)]),(0,[(0,0,3),(1,1,2)]),(0,[(1,1,2),(2,0,3)]),(0,[(0,0,4),(1,1,2)]),(0,[(2,0,4),(1,1,2)]),(0,[(0,0,2),(1,1,2)]),(0,[(2,0,2),(1,1,2)]),(0,[(1,3,4),(1,1,2)]),(0,[(3,3,4),(1,1,2)]),(0,[(1,1,2),(2,2,3)]),(0,[(1,1,2),(1,2,3)]),(1,[(2,1,3),(1,1,2)]),(0,[(1,1,2),(0,3,5)]),(1,[(1,1,2),(0,3,5)]),(0,[(1,1,2),(3,3,5)]),(0,[(0,2,4),(1,1,2)]),(0,[(1,1,2),(1,2,4)]),(0,[(3,2,4),(1,1,2)]),(0,[(2,2,4),(1,1,2)]),(0,[(1,1,2),(0,4,5)]),(0,[(1,1,2),(3,4,5)]),(0,[(2,1,2),(0,0,5)]),(0,[(2,1,2),(2,0,5)]),(0,[(2,1,2),(1,3,5)]),(0,[(2,1,2),(3,3,5)]),(1,[(3,1,2),(2,3,5)]),(0,[(2,1,2),(0,4,5)]),(0,[(2,1,2),(1,4,5)]),(0,[(2,1,2),(3,4,5)]),(0,[(2,1,2),(2,4,5)]),(0,[(2,1,2),(3,1,2)]),(0,[(2,1,2),(0,0,3)]),(0,[(2,1,2),(2,0,3)]),(0,[(2,1,2),(0,0,4)]),(0,[(2,1,2),(2,0,4)]),(0,[(2,1,2),(0,0,2)]),(0,[(2,1,2),(2,0,2)]),(0,[(2,1,2),(1,3,4)]),(0,[(2,1,2),(3,3,4)]),(0,[(2,1,2),(1,2,3)]),(0,[(2,1,2),(2,2,3)]),(0,[(2,1,2),(0,2,4)]),(0,[(2,1,2),(1,2,4)]),(0,[(2,1,2),(3,2,4)]),(0,[(2,1,2),(2,2,4)]),(0,[(3,1,2),(1,0,5)]),(0,[(3,1,2),(2,0,5)]),(6,[(2,0,2)]),(0,[(3,1,2),(1,3,5)]),(1,[(2,1,2),(2,3,5)]),(0,[(3,1,2),(2,3,5)]),(0,[(3,1,2),(1,4,5)]),(0,[(3,1,2),(2,4,5)]),(0,[(3,1,2),(0,0,3)]),(0,[(2,0,3),(3,1,2)]),(0,[(3,1,2),(0,0,4)]),(0,[(2,0,4),(3,1,2)]),(0,[(3,1,2),(0,0,2)]),(0,[(2,0,2),(3,1,2)]),(1,[(1,1,3),(2,1,2)]),(0,[(2,2,3),(3,1,2)]),(1,[(2,1,3),(2,1,2)]),(0,[(3,1,2),(1,2,4)]),(0,[(3,2,4),(3,1,2)]),(0,[(2,0,3),(1,1,5)]),(7,[(1,0,2)]),(0,[(2,0,3),(2,1,5)]),(10,[(0,0,2)]),(7,[(3,0,2)]),(0,[(2,0,3),(1,4,5)]),(0,[(2,0,3),(2,4,5)]),(0,[(2,0,3),(1,2,5)]),(7,[(1,0,1)]),(0,[(2,0,3),(2,2,5)]),(10,[(0,1,2)]),(7,[(3,0,1)]),(0,[(2,0,4),(2,0,3)]),(0,[(2,0,4),(0,0,2)]),(0,[(0,0,2),(1,1,5)]),(0,[(0,0,2),(2,1,5)]),(0,[(0,0,2),(2,0,2)]),(0,[(2,0,2),(0,1,5)]),(0,[(2,0,2),(1,1,5)]),(0,[(2,0,2),(3,1,5)]),(0,[(2,0,2),(2,1,5)]),(0,[(2,0,2),(1,3,5)]),(0,[(2,0,2),(3,3,5)]),(0,[(2,0,2),(1,2,3)]),(0,[(2,0,2),(2,2,3)]),(0,[(1,2,3),(0,1,5)]),(1,[(1,1,3),(0,2,5)]),(0,[(1,2,3),(3,1,5)]),(0,[(1,2,3),(0,0,5)]),(0,[(2,2,3),(1,1,5)]),(0,[(2,2,3),(2,1,5)]),(1,[(2,1,3),(2,2,5)]),(0,[(2,2,3),(2,0,5)]),(0,[(2,2,3),(1,4,5)]),(0,[(2,2,3),(2,4,5)]),(0,[(0,2,4),(1,2,4)]),(0,[(3,2,4),(2,2,4)]),(12,[(1,1,2)]),(1,[(2,3,4),(0,2,3)]),(2,[(0,2,3),(1,2,3)]),(7,[(0,1,2),(1,1,2)]),(0,[(2,1,2),(1,0,3)]),(1,[(2,3,4),(3,2,3)]),(21,[(2,1,2)]),(1,[(2,3,4),(3,1,3)]),(1,[(2,3,4),(0,1,3)]),(21,[(2,0,2)]),(0,[(2,1,2),(2,0,1),(0,0,1)]),(17,[(0,0,1)]),(0,[(2,1,2),(0,0,1),(0,3,6)]),(0,[(2,0,2),(0,0,1),(0,3,6)]),(8,[(0,0,2)]),(0,[(0,0,1),(3,3,5),(2,1,6)]),(0,[(0,0,1),(3,3,5),(2,0,6)]),(0,[(0,0,1),(3,3,5),(1,4,6)]),(0,[(0,0,1),(3,3,5),(2,4,6)]),(0,[(2,1,2),(0,0,1),(3,3,6)]),(0,[(2,0,4),(0,0,1),(3,3,6)]),(0,[(2,0,2),(0,0,1),(3,3,6)]),(0,[(2,1,2),(0,0,1),(0,1,3)]),(0,[(2,0,2),(0,0,1),(0,1,3)]),(0,[(2,1,3),(0,0,1),(2,0,5)]),(0,[(2,1,3),(0,0,1),(1,4,5)]),(0,[(2,1,3),(0,0,1),(2,4,5)]),(0,[(2,1,2),(2,1,3),(0,0,1)]),(0,[(2,0,4),(2,1,3),(0,0,1)]),(0,[(2,0,2),(2,1,3),(0,0,1)]),(0,[(2,0,4),(0,0,1),(1,1,2)]),(0,[(2,0,2),(0,0,1),(1,1,2)]),(0,[(0,0,1),(1,1,2),(1,2,3)]),(0,[(0,0,1),(1,1,2),(2,2,3)]),(0,[(2,1,2),(0,0,1),(2,0,5)]),(0,[(2,1,2),(2,0,4),(0,0,1)]),(0,[(2,1,2),(2,0,2),(0,0,1)]),(0,[(2,0,2),(0,0,1),(1,1,5)]),(0,[(2,0,2),(0,0,1),(2,1,5)]),(0,[(0,0,1),(2,2,3),(2,1,6)]),(0,[(0,0,1),(2,2,3),(2,0,6)]),(0,[(2,1,2),(2,0,1),(1,3,6)]),(1,[(2,2,3),(0,1,3)]),(0,[(2,1,2),(2,0,1),(2,3,6)]),(0,[(2,1,2),(2,0,1),(1,4,6)]),(0,[(2,1,2),(2,0,1),(2,4,6)]),(17,[(2,0,1)]),(0,[(2,1,2),(2,0,1),(0,1,3)]),(8,[(1,0,2)]),(0,[(2,1,3),(2,0,1),(1,4,5)]),(0,[(2,1,3),(2,0,1),(2,4,5)]),(0,[(2,1,2),(2,1,3),(2,0,1)]),(0,[(2,0,1),(1,1,2),(1,2,3)]),(0,[(2,0,1),(1,1,2),(2,2,3)]),(0,[(2,0,1),(2,2,3),(2,1,6)]),(1,[(0,2,3),(2,1,3)]),(1,[(0,3,4),(0,2,3)]),(17,[(2,0,2)]),(0,[(2,1,2),(0,1,3),(0,1,2)]),(0,[(0,1,3),(0,1,2),(1,1,2)]),(0,[(2,1,2),(3,1,2),(0,1,3)]),(0,[(2,0,2),(0,1,3),(0,0,2)]),(8,[(2,1,2)]),(0,[(2,1,3),(0,1,4),(1,4,5)]),(0,[(2,1,3),(3,1,4),(1,4,5)]),(0,[(3,2,4),(2,1,3),(1,4,6)]),(0,[(2,1,3),(1,4,5),(0,1,6)]),(0,[(1,1,2),(2,1,3),(1,4,6)]),(0,[(2,1,2),(2,1,3),(1,4,6)]),(0,[(2,0,2),(2,1,3),(1,4,6)]),(0,[(2,1,3),(1,4,5),(3,2,6)]),(0,[(2,1,3),(2,4,5),(1,1,4)]),(0,[(2,1,4),(2,1,3),(2,4,6)]),(0,[(2,1,3),(2,4,5),(1,2,4)]),(0,[(2,1,3),(2,4,5),(2,1,6)]),(0,[(1,1,2),(2,1,3),(2,4,6)]),(0,[(2,1,2),(2,1,3),(2,4,6)]),(0,[(2,1,3),(2,4,5),(1,0,6)]),(0,[(2,1,3),(2,4,5),(2,0,6)]),(0,[(2,0,2),(2,1,3),(2,4,6)]),(0,[(2,1,3),(2,4,5),(1,2,6)]),(0,[(2,1,2),(2,1,3),(1,2,6)]),(0,[(2,0,2),(2,1,3),(1,2,6)]),(0,[(2,1,2),(2,1,3),(2,2,6)]),(0,[(2,0,2),(2,1,3),(2,2,6)]),(0,[(2,1,3),(0,1,4),(0,1,2)]),(0,[(2,1,3),(3,1,2),(0,1,4)]),(0,[(2,1,3),(0,1,4),(1,2,4)]),(0,[(2,1,2),(2,1,3),(1,1,4)]),(0,[(2,1,4),(2,1,3),(1,1,2)]),(0,[(2,1,2),(2,1,4),(2,1,3)]),(0,[(3,2,4),(2,1,4),(2,1,3)]),(0,[(2,1,3),(3,1,4),(0,1,2)]),(0,[(2,0,4),(2,1,3),(0,0,2)]),(0,[(2,1,2),(3,1,2),(0,1,4)]),(0,[(2,1,4),(0,1,2),(1,1,2)]),(0,[(2,1,2),(0,1,2),(1,1,2)]),(0,[(2,1,2),(0,1,2),(0,0,3)]),(0,[(0,1,2),(0,0,3),(1,1,2)]),(0,[(2,0,2),(0,1,2),(1,1,2)]),(0,[(0,1,2),(1,1,2),(0,3,6)]),(0,[(0,1,2),(1,1,2),(1,2,4)]),(0,[(2,0,4),(2,0,3),(0,1,2)]),(0,[(1,1,2),(2,0,3),(1,4,6)]),(0,[(1,1,2),(2,0,3),(2,4,6)]),(0,[(2,0,4),(2,0,3),(1,1,2)]),(0,[(2,0,4),(0,0,2),(1,1,2)]),(0,[(2,0,2),(0,0,2),(1,1,2)]),(0,[(1,1,2),(2,0,2),(2,1,6)]),(8,[(0,1,2),(1,1,2)]),(0,[(1,1,2),(1,2,3),(0,1,6)]),(0,[(1,1,2),(2,2,3),(2,1,6)]),(0,[(1,1,2),(2,2,3),(2,0,6)]),(0,[(1,1,2),(2,2,3),(2,5,6)]),(0,[(1,1,2),(3,3,5),(1,4,6)]),(0,[(1,1,2),(3,3,5),(2,4,6)]),(0,[(2,1,2),(0,0,3),(2,0,5)]),(8,[(3,1,2)]),(8,[(3,1,2),(2,0,4)]),(0,[(2,1,2),(3,1,2),(0,0,3)]),(0,[(2,1,2),(3,2,4),(3,1,2)]),(0,[(2,1,2),(2,0,3),(1,4,6)]),(0,[(2,1,2),(2,0,3),(2,4,6)]),(0,[(2,1,2),(2,0,4),(2,0,3)]),(7,[(2,1,2),(2,0,4)]),(0,[(2,0,4),(2,0,3),(3,1,2)]),(0,[(2,0,4),(3,1,2),(0,0,2)]),(0,[(3,1,2),(1,2,3),(0,0,6)]),(1,[(2,2,3),(0,3,4)]),(22,[(2,1,2)]),(22,[(2,0,2)]),(0,[(2,0,4),(2,0,3),(1,1,6)]),(0,[(2,0,3),(2,1,5),(1,2,6)]),(0,[(2,0,3),(2,1,5),(2,2,6)]),(0,[(2,0,4),(2,0,3),(2,1,6)]),(1,[(0,2,3),(1,1,5)]),(6,[(0,2,3),(1,0,4)]),(1,[(0,2,3),(2,1,5)]),(7,[(3,0,2),(2,1,4)]),(10,[(0,0,2),(2,1,4)]),(0,[(2,0,4),(2,0,3),(1,2,6)]),(0,[(2,0,4),(2,0,3),(2,2,6)]),(8,[(2,0,1)]),(1,[(0,1,2),(0,3,5)]),(6,[(0,1,3),(2,2,3)]),(10,[(0,0,2),(0,2,3)]),(6,[(0,2,3),(0,1,3)]),(10,[(2,0,2),(0,2,3)]),(1,[(0,3,4),(0,1,3),(3,0,3)]),(10,[(0,2,3),(0,1,2)]),(1,[(0,3,4),(3,1,3),(0,0,3)]),(6,[(0,1,3),(3,0,3)]),(6,[(0,1,3),(0,2,3),(1,0,5)]),(10,[(0,2,3),(0,0,2),(2,1,5)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,5,9,11,12,13,14,15,16,17,20,21,24,25,27,28,29,31,38,39,41,43,45,46,47,54,55,57,59,61,63],[0,1,2,3,6,7,8,10,18,19,22,23,26,30,32,33,34,35,36,37,40,42,44,48,49,50,51,52,53,56,58,60,62])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16,32,512,2048,4096,8192,16384,32768,65536,131072,1048576,2097152,16777216,33554432,134217728,268435456,536870912,2147483648,274877906944,549755813888,2199023255552,8796093022208,35184372088832,70368744177664,140737488355328,18014398509481984,36028797018963968,144115188075855872,576460752303423488,2305843009213693952,9223372036854775808]
def stop_QM : List Nat := [1,2,4,8,64,128,256,1024,262144,524288,4194304,8388608,67108864,1073741824,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,1099511627776,4398046511104,17592186044416,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,72057594037927936,288230376151711744,1152921504606846976,4611686018427387904]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 454 454 8589934591 31 33 8589934592 (ofL [8589934593,549755813952,35184372092928,2251799813947392,144115188092633088,1073741824,68719476744,4398046511616,281474976743424,18014398511579136,134217728,8589934593,549755813952,35184372092928,2251799813947392,144115188092633088,1073741824,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,7]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[29,25,12,17,21,30,7,28,6,4,3,10,24,26,13,20],[82,27,14,79,300,101,72,8,71,51,87,99,76,50,85,52],[47,98,39,94,22,73,18,97,128,95,66,19,424,86,246,36],[114,245,64,23,31,1,175,61,38,78,294,91,81,111,210,80],[437,65,83,282,40,314,271,435,90,92,158,77,189,198,288,267],[432,293,5,142,208,75,250,289,100,209,266,221,251,143,229,144],[145,265,135,283,35,119,258,281,146,195,115,263,268,269,433,46],[106,303,120,148,264,410,45,48,49,204,213,270,278,109,185,62],[93,125,205,224,57,96,117,138,140,155,290,291,54,147,272,417],[32,33,212,9,58,184,277,292,295,118,247,378,439,63,112,74],[132,257,331,37,59,274,301,444,0,108,279,436,42,68,248,273],[296,297,418,222,442,67,199,445,306,284,298,356,122,154,161,201],[105,124,443,60,259,260,309,316,446,44,69,84,103,206,2,141],[308,357,428,41,43,55,56,70,88,107,166,167,172,231,244,276],[311,447,555,188,215,307,494,515,534,537,618,110,113,126,127,174],[236,238,286,588,645,137,139,214,218,348,368,451,465,471,482,535],[600,15,176,181,207,256,302,454,459,464,513,519,525,528,538,543],[570,573,599,639,646,658,866,16,173,186,196,216,226,228,241,261],[359,367,370,375,376,403,404,414,415,416,421,422,452,460,461,466],[469,472,475,516,520,521,522,523,546,549]]
def stop_d_4 := dS 311 [0x1870d4cd5905184cd02d95d87a1801b502d1803d9502d180cad95180ca50dd959fe182cad95182ca453fd9578182cad9518082cad95cee7a1801b57a1801b50d5182f7a1821b57a180e2f21b5c0d180dad5527d09e0355186cd2e8eb590d180eb07d590d3822d1855180b5dda095180b5dda35180b5de85534d90d18055470d1ae0157c182f5d55180aae255180828add9529e0823d951808693d95]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (dH stop_P 454 4 [0x2ef2fe0e1c5f]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 29 = stop_d_4.length := by decide +kernel
def stop_d_5_0 := dS 1583 [0xaae2156ea29e023564f821e3e5698421e3e7678183c137618f9d2137679402123f1638180cae25628381828956381802ace5628182fa8956408f81b4e56402613f13680e408137618086a13764086a2a1764086a1db760cd086a137656d4f0d21365a086a13765ed480d21361880d213765ed408213648b6d0813764855d081376485a08137656d4252d13656d46a1376d0d408137656d4f821365ed4021361808069e85618080690956484a08137640875d1376470d0865d016a2d408291364021d33f36a2d4b82136a2d4b9d0813648a2d4081368ca2d40813648408124e3640821443f364021243f364083fd137681e4028ad562818086935618080698ad561808069a4e56bc180823d969b2f08213d964086913d961808596935648c3d081376c3d08213d964868e408136a2d4a0d2136499e70d08016470d08137628ea1808356ea1808087d56ea18080f5d56408f818956281808189566c2e21356d87a601367a601350d6786213d96608213d962ed6580136486580b01628618d1356283b658136602164e566088d104d5649d6213766ced013567863c13766f9d213766086a1376680d213764865813764856d613766082913767a2f0213a967c2f0213a9628e602136a2d602136a2d60821367bd6021366082c8d376602c8d3a968c60813762860818956abd6081376a7e6213767862ad13766eae213766c9e21376,0x90d401eb07d61802e8eb07d6481802e8eb690d180e85eb6180e8e5d5eb6281802e8eb63822d182e856381801d2e85690d3822d415690d381805aa690d381806b5690d18035eb638180b5d0956a3d180209561802c5d095640b5d1da09634d1802da096481802da096c0d18020956281802da09638180b5d35638180cc095647d18020956381851d0095640b5d1da3634d1802da3640b5d1e85634d90d4015634d1802e85690d1800955ac180693561806929356c0d1806935624d1802e8561c2f5801356281858b83560a18b8a82360a18b823567941ae02168bd465d0216465d82e021688470d65d0167cea182356ea7b2f0235640fe2f2136c7d18087d25618087d25ead67c421f5d561808cd2f5d564bd1802f5d5640]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 29) (nx := stop_x_4) (dH stop_P 454 51 [0xc2fec2fed01fedcffe3cffed01fe301fe1cfff4fe1cffdaa1ceff4fe1cefdf4fef3fef3fe1dd6e01fe1cefed1caf1c9f1cafd1c9fd43a3a1dcdfedcdfed3a83a7dfe]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 := dS 1082 [0x3f13566b2f1a2135618c2e21356997c4150d56d87c416b567c42189567c18b823567c4df2f23567c18021b56d87a180136d87a18590367a184cd590267a1859021de67a1870d59036470d4cd590161870d590356180263d3d96d8185903d967a18023d96982f402136d8397a18036d87ab4d0136d8391803d967c185923567a185902ca61802cad951802ca5d96185902cad967a18021b57a1859021b61859021bd96d87a7b01367a7b01350d6787b213d967b08213d96c0d10d18035618025fd57dd6c0d401dad5618026fddad56d84ed180356180cc0c356add59e0135659e580135609e5801356add4014dd5627d22e01356fad27d1803564c9d580b0164580b03c16281818d135683d1802ca5682d18021b5682d180ba356283b18581362818c4d5835628458af2f356281858ba3561802164e5618088d104d560a86d0213610d180293565b180cc3565b1801d235674d9841aad7633d9841a7d7633d401db7674d421db7642d2f137549d18213765ed44c2136180271d3d96d818071d3563c2f0271d3561802ca71d56180271d1b564c9d58137618ced013560a18ba23560a18263d3560a45921360a7b021360a2a2f0213633d40fcd1563839e0cc3563839e01d23569947d1802563818235dd56381858e93563818232dd563818a823f1d638186cd2e85690d38180507d61802e8c5d563821d180e5d5646cd21e8eb6,0xd82f402156d7e40125e5674d4f81aad5633d4f81a7d564fd2f21356405]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 29) (nx := stop_x_4) (dH stop_P 467 47 [0x1c5fc4fef2fec4fedf2fedddaadddddd5eaaddddae10ed2c1d3f4c8a2cdaa0011aa3af5fe3cffe01fec2fe33f5fe]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 250 = stop_d_5.length := by decide +kernel
def stop_d_6_0 := dS 1558 [0x28608291357986082137760821371974860813764860813577d86081357756d621357748608013772860821377608a821377d8ab60135728ab60213748ab608013728ab60821376085801357b968602137b96021377b960291357b961a21357b960821377b9ab60213760802913579860213a9760213a91972860213a976a80213a9748608013a9728608213a97b960213a97d86bb013576bb0213776bb08213776bb0213a9760802c8d3578c6080135760806913572878608135760801356c76080189566d92f021377786d3d213776dc2f0213576d3d08213776d3d0213a9760cf2f213572891e60215791e602157728602115e57602115e57768abd602137abd6021377abd60801357689bd602137789bd6213579bd608213579bd60213776bc2f021357492f6021357609f2f213576084be2135748602ad135761d2f021357a7e602135768602ad2137686e9d021372818e621357286e9d21357602ad213776e9d213766e9d0213776e9d21357778602ad135778621325d7760eae2135760821325d77292f60213576c9e0213576021325da97286a1e021576a1e021577286021f4e576021f4e57760b2f021357486d1e02137286d1e021376ea2f021357486021345e7286021345e7286c1e021576c1e021577286021e4e576021e4e5776b8e0801357cde6021357606f2f21357072f602135748600be13572ee6021357,0x62d6e9021576bd6021562808d6021372860213f1d76a80213f1d7a3d6021357486021da37c0d6021357286021da374860213eb72860213eb7286021e8576021e8577286021095760210957724d602135740e6021357602144e3574860c1d13579dd6021357786f821357f2d602135778603c135760f9d213572811e6213579878621377786213719728608a21576a808a2157287868a2157608a03d2157608a2156c728602189576a80218957287862189576003d21895760218956c7608a21fa576021fa895760806a1357608f82135760842d213576f0d02135763cd0213576ed6021357680d021357486081a13574860840d13574865801357486860801372848608135728d86081357]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 250) (nx := stop_x_5) (dH stop_P 454 159 [0x332aa1e234f8fe28fe21daf160fd161fd2acefeeacefeeaea1e3a1d9f2113f7fe322a2ac3fe5afcfc1fcfc5a5af6fed14cfd14df5a5a1d6f08fe3a3a2a2a1d115ad108fef6fef3fe5a5ac2fe5afccffef5fe2a222af6fe1cffd2d3d2dfc210fe3daad1ceff3fedf4fed1dd28dfe8dfecefeeadea2a2a1e9c340ed2aa11334321c9f341eaa1c8fcdfe11dcdfeaaaa11c8f2a2d1c7fdcdfed3323aa228dfe8dfe30e2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 1519 [0x8695d213572822d621357286022a157286021db572835d62135728640d21357286021ca572860211b5783d602135782d6021357283b68621372865813562865821357280a621357280a6021372860b021572860211c572865801357e8d6021cad5728601d2135709d602104d57286088d135728632d2135728602184e5728602194e572860e4d13572864c213574860291357d86029135760ba291357686029213788e602913572861a21357286021653f57286021853f572860e03f1357602174e35760cc13577632d213577601d21357720e6021357602cfd15776021efd57760252d1377606a213776f80213776022a15776021db577603c2137764c2137664c02137764c21357748608b137761a0213774861a2137748640d2137748608b135761a21357767e6021377ac60213774860f91377d8608b1357d860f91377602171d3576021ca57760211b577486862137765813576658213577602921377992f60215776021263f5776a80cc135760d2e2135751e60213576a82137aa7486a8213770a6213560a62135770a6021360a6a8021370a6021357672ea8013578c62135778c60213778c68602137288c621357286a82137728651d01357651da8013579965801357996a821377996021516d72860213d8d7286021311d76a8021311d7602135dd5731e6021357658e901357602132dd5728686e921373ed6021357,0xd8ac6013577c60213577a6021367a6590213760213d96602135d976590213d9736d60213576860cc135768606a2137686f80213768603c21376864c021376861a02137682ed602137ac68602137d86860f9137486860b0217486860211c760b0211c573b658013576580135aa700d65801357658061d1357658b80135758e65801357fad658013576580134dd57662e580135771e658013576c4d5801357aee65801357892f6580135778e65801357e62f65801357392f65801357d86580135765809c13576580ba135788e658013576580b01566580b01357658011c566580131c57486865801376580b021576580211c572860cc13572]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 250) (nx := stop_x_5) (dH stop_P 476 130 [0x5a5add3e134feaaddaaaa116fe32a1dcf2a0eaa2a1e3fc2fe5a5ac4fe5a5a2a1e0f1dcf08fe7e2c108fe1ea08fe03ee2c314e2c0e10eeac4fe6e1c4fec3fe2add15a32ad1aa1e0fd0e10eea1dff2d1def3d20eaa232e78fe2aa1d9f3f8fef7fe11df7feaaaa1fcf5fe1c3fe21135aaa3ac3feea0e1c3fe2e1c3fe1f6fe31d2a0e13a3a1f3fe213]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 1658 [0xd408013572840821dfd377c40821357b94021dfd374080e4d135750e4082137750e40213a9740803fd1357bc43d4028ad57284086913574086913577bc43d406935740806918ad574080691a4e57bc408213d97bc43d45923574085969135748c3d080135728c3d0821357c3d08213577b9c3d021357c3d02135a97c3d080691357c3d0859213574021943f3574021a43f357488ed0801357288ed0821357b98ed021357484a0d08137768e4082135728ab4a0d21374a0d58013574021143f357b918a0d023574a0d02a8d3574a0d02913574a0dbb213774a0d02c8d35718a0dbb0235781e402356a1d4082c8137a1d4080c813788a1d4082137a1d499e080217a1d408021063f7a1d470d080137a1d452e082137a1d4f0d0213748a1d4080137a1d40801326d728a1d4082137a1d40821377b9a1d402137a1d40213a97470d0801357480d02138dd7ab402138dd74bb02138dd728ea4081357ea40813577ea18080356ea408087d157ea40801f5d5778408f81357785a0801357f2d40801357ec784081357408016ad35778c3d080135778a1d4080137180801356c79840801895728408189564bb08018957bc40801895718080189563b685d02157618d0135630e60215644d60215aa7d0d60213576d9d02135761cd02135749d602135748603c135781d61a2135748602f6d35748c92f021357b9640d2135748ac601357,0x40821a8d37740829137618080291357592f40291357402be291357b9ab4029137b9ab41a21374081a2913579c2f02135a97402b3e13a9798402b3e137984022a1a97984021dba974f80213a97980cd0213a97985a0213a97402b3e13575a02135a97062f402135740219a3a9728e40213693d40213a974a02135a977940213a974d3d0213a9798180213a97180213a9197408068d135740806a13a97408f8213a974f0d0213a97480d0213a974021a8d3a97d818bb01357a2d402136402713f13574bbb8213774bb02139b718bbb802357a2d4082136a2d4bb082137484bb081377a2d408213577bd4021367bd4bb021377bd402135740821c8d3774021c8d3a978c40813768c1808013578c4bb081377ac8c408135743d40291357402124e35748bc40813774082124e357b9bc1802357bc81e4023574840801dfd37c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 250) (nx := stop_x_5) (dH stop_P 488 251 [0x77f6fe3a0e14ef078fe53f5fe3a00d31d3f31d4f3a3a04fe135130e7adfe77c2fe0e3ad53a3a0e71f0f77cffe0e3ad7200fd0fe1d71cff3a51ceff4fe77f3fe0e3ad003a3a1fff1b03a1f3f5d3a1fbf73a0bfe001fef11fdf5100d1fcfdd0dd103a2d0dd71fe51f5fd1f2fdd1f3f11d8dfe8dfed13bf13bf7711f1f3a0acfed3a83a11f0f0e2c03a78fe0378fe78fed53a133a2e06fe1eff1dacfe111b1b11acfed0530051edf03a00d3aa6fea6fe48e3a1ecf1ebf81fe81fe1ecad20fe20fed20fe20fe1eaf2a2aeb001fe2a2a01fe01fe3aeb8a0d3a3a2a0077cefe1e9f001e8753a820fe20fe3a2ad3a9c9c3e3a7e01fe1e1fea3a3a0e341ddf3421e8fd1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 := dS 1666 [0x82135728e2d40813572886d082135740868d13577b6d0821357790e40813577408252d137798408252d1379840822a1779840821db774086a1376984086a13774f0d0821377985a0821377408252d13574086a135775a08213577480d21376480d08213772bd40821357e2d40813577485b40813774840863d137748408e1d1377484081fc37748458137648984081377484085c1377d89840813779856d4213774856d4137640806a1377408f8213774f0d0213774084c21377480d021377408219a3770a408a821370a4082135740821b7d377a3d40801357483840813774840801da3793d408213774080691e85740806910957484a0801357284a08213574a082135774a0806913572853d082135740875d0135748408b81377794082c8137887940821377940865d0217794080213dd779470d0801377940807fd13779408f82137794f0d0213779402b13f137487940801377940801326d77940821377192f402139b7480d02139b7ab44c0213728a2d40213728ab4b82137ab402139b74021343f357d8ab1801357ab40806a137ab408f82137ab4f0d02137ab480d0213748ab4081a13728ab4082913728a2d40821372848ab40813728408581357b95a021357b9381802357b94021da37b94a021357b979402137b918b802357b9b92f021357b918029135740295ce13574fb2f0291357b9181a21357b97bd402137,0x4021f3e895798402fa89574025cfa895728421fa895759d021fa895702e021fa89571802fa895618021fa895740806a2a15740806a1db57d0d408f81357408f822a157408f821db57408f86a135740842d22a15740842d6a1357d0d4f0d0135718f0d021357d0d408013574f0d022a1574f0d021db570cdf0d02135743cd022a1575a0806a13575a08f8213575a0842d213575af0d0213575a3cd0213571880d021357bb2f80d0213576ed60d02135760d80d0213573bd40802357e2d40838d1357e2d40813e1357ec40813526d7ec40878d1357ec40853e1357ec408c8135737d4078d135737d438d21357408078d135740838d2135748408f81357485a080135748ec40813574855d0801357481858013574580e1d1357412e5801357408581a1357d8408f813576840806a137684f0d0213768480d02137284086a1357285a0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 250) (nx := stop_x_5) (dH stop_P 517 231 [0x4eb8a3a3a0d5fe3a3a2a0e3ad3a3a6dfe5e3aea2e3aead4fe2affe0d2fed1e104fe2204fe0033d2fe000e3aefe2113214f331e5dc0e05501d3fe101211f13a0e784a4a04fe04fed5504fe04fe0e103a212f3a00d20ffd4feaffe20ef8bfe1d9fddddaefed06fed2fed10d3fe2e5d00f7fed0d0103a1b03ad3a004fed3a100c3fe0e3a1e11b03ad104fe1dd1d6f3e3a08bfedd06fe0500d053a1b03afafe01fcf2d0dfafe11d144f144f1d1fe3a0d1e06fe206f1dacfe111b1b1acfe30055003a1adfe300503a310fe2a04fe1fef1fdf557b7b205fd77bad0fe77f9fe22]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 := dS 1642 [0x4f822a157784f821db57785af821357785a42d21357f0e5a021357f2d18021357f2d40de2f2157f2d4021e53f57f2d4022a157f2d4021db57f2d0cd021357f2d5a021357781803c1357180f9d2135778c72f421357884016ad35728785a21357287886d213572811e182135798784252d1379878422a1779878421db7798785a21377784252d1357785a2135777843c13764f9d213762bd7842135728784a213573821e1802357887879421377879465d0217787940213dd778794f8213779a82f40213718b8003d235781d5a0213578c2f021356c7402723f13575a021356c7f52f4021357381802356c74021c33f3574021da36c74a021356c779402136c718b802356c7402f2f21564f808a2157408a219a5718a808a2157381808a2563840cae2157784f88a2157f2d408a2157ec7848a2157408a216ad571808a03d21571bd408a21571808a2156c74022ce156984022ce1574f80218957403c1895640219a895718a802189572838421895738180289564021da895793d40218957384021ace57784f8218957f2d40218957ec78421895740216ad895718003d2189571bd40218957180218956c7180f3d03d23571bd40f3d2357e7e402136c7180f3d2356c7287859d213574021f3e36c759d021356c71802fa356c798408a2fa57408a25cfa5759d08a21fa5702e08a21fa571808a2fa561808a21fa5776e40218957,0x7941a0213748c82f4021377945ae021374dd2f021326d7794029213779402113f13728b82f402137c62f7940213779408b2137488879401378879401326d7ade7940213779402134de78bd40213575ee79402137482e021357470d02137788470d01357470d021326d74d9e2139b64d9e02139b740e4d139b640013f139b6402a13f13640213d964e9e2139b64e9e02139b741f2f2139b6402fc39b6684043e21374580139b645802139b74097d139b64029a39b644c21376ea4580135726e4021357b72f4021357ea408b1357ea4a82137728ea1802357ea18a8023577cea421357ea1808cd2357c7dea1802357c7d408cd2137ea180235ead74bdea18023574bd40213ead7ea18087d256c7d4087d21574087d215ead7ea1802f5d56408cd21f5d574bd4021f5d57bcea1802357984021e3e5778]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 250) (nx := stop_x_5) (dH stop_P 544 285 [0xe31e06fe816e06fe83acfe06fe135e0dfe1e00eaa9e0dfe1e16fe5e0dfeaaaa71fe71fe001e2c1e0dfeaaaa3e3bfe3a4a003a30e42a3a003a001edf3a231f22cfd3aa8fe22ef343c3cd022ff22df22af340bd0e8efe1ecf5e322ef22df1e48efe6dfe33d3229f35ad4e7dfe1ebf5e4a8fe22af1e37dfea7fe44d0ddd6dfea7fe234bbd226f44227f8a1c5ad4a234234403303034434fffe28fe23224fd100f8fed1e03e51dafd3448efe7dfeea0e06fe3d4a4343a3a344222a030e42a0e32a6e30e6dfefefe0e3ead332a3043a3032a1e8a1e4ab1eaf45e028fe28fe2a43a221fba4d3a447e3a220f43a3a0e4ea4eb8442ad0e45a1eaf3001fe43a3a3442a3a3a3000e3a2a4e3aea4e3aeaeb80e9c2a]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 := dS 1653 [0x57c0d40691357180692da35718069235eb724d4021e857180692e85618069209564a1a021357ac4a02135748684a021374a58013564a580213574a029213574a08b21357484a0213774a0f9213778c4a021357a3d4a021357484a021da37c0d4a021357284a021da37484a0213eb7284a0213eb7284a021e8574a021e8577284a02109574a0210957724d4a02135740e180213571802144e35748180c1d13579dd1802135740c1d29135740703f21357ac53d02135753d0292135718b81a0235757e475d0213788475d01357475d02138de7475d021326d7ac18b802357684b802fc3768475d02137ac684b8213768402ebe13779458b80137458b80139b726e458013571858b803561858b80135778e458013574580ef2f1357484021c5d3740f921c5d3740403f213571802c5d35628458b8135718b802923574b802fc3774b81a21377475d0213774861e40213761e18023564a9e0213570a4b8a821370a4b8213578c4b8213778c18b80235794d40f9235794d4ed2f02357882f94d40235794d4fc2f02357a72f94d402357887940263e1788794021ffd7887a4021378bd402136798bd402137888bd40213779482e021378879465d021779465d02c817887940213dd779402c813dd78879470d01370ed79402137470d65d02167946d2f021378879407fd137470d027fd137d0d79402137462f7940213779402323f137,0xa3d4021e85790d38401507d74021e8c5d573821d401e5d5794d402e856484021e8da7c0d4021e857284021e8da74021e8eb07d7484021e8eb790d401e85eb7401e8e5d5eb7284021e8eb71802e85eb63822d421e85738401d21e8573818023507d790d384015aa790d3818035690d384016b5790d40135eb71802e835eb742e2f021564580109563840b5d10957a3d402109574021c5d095794d402095634d4021da097484021da097c0d40210957284021da0971802da095634d3818023573840b5d13573840cc1095747d4021095738451d01095734d4021da371802da3095734d4021e85790d40109561802e80956ac4069135718069f935624d1802135724d1806923571806be692357458069135728180692357406929135740698b13574069f9137718a8069235724d38180235724ddc02135794d406923]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 250) (nx := stop_x_5) (dH stop_P 562 352 [0x253fd4afb4a25bf35a3dd0e3cbcb33aa225bfd25af259f23fbdc6fed8fe256f20e141dd6fe1d1dd33d8e1253fd0d30e17cfdd4a01fe01fe5a0aee61fed335a3fb250f411d00e13e011db9fe0241f9c2ad0d24bfd24af249f248faad0e1245f3d1d1d148e13ee8fed243f0241f9c9c2ad332add332a242fdd33240f23ff23d8dfb1e323ef3388d40e10e6dfed6dfe6dfe1e39e4d7fe16dfe6dfe3e7a3a3ad8e12123bf03a3a1faf23cf3a0d3a3a03a11d6fe223bf01d3a1e1d6fe2116dfe6dfed7a41e7afcfe337e211a7fea7fe11a7fea7fe0e7afbfe447e22a15a5a3e1fafe2aaa1e2013a3a0e06fe333a3aaa97fe06fe3a1adfe71fe71fe2e2c3a4a03a3ad238f3a2c2c119e3a3e2c03aaa53a03aaa4b01ee3a0d178fe103ad1fe13a8110e3aae13e3a33a3a0dd3a03a303008ee06fe232f3d1dd11e62fe06fe06fe362fe62fe11d206f97fe97fe111e97fe113340e06fe1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 := dS 1647 [0x84022a111d74f8021311d740219a311d7c6e18023511d72818021311d718a8021311d733d984016b574022afcd15762d02d4015662d21d4021572819d18023572802d4016b572821d4216b571802135dd5702d4a8016b5731e1802135718e9020c3571858e9013571802132dd57684e9219a375b18e902357983ed4021373ed1802135762d18e9021574e902fcd157986bd4021576bd18021562808d18021374f80213f1d740219a3f1d728180213f1d718a80213f1d74c6d0291357381885d0235766e180235638180cc356381832d0235747d18023563847d18023573822d182356381801d2356381801d0235738180214e35744d3818235644d3818023573818236dd5638181a02357a3d1802135738a3d1802357a3ddc02135738ac180235738180b02563818021c5638185803564a9e580135738180292357381802c5d357388c18023573818023516d7381851d03569947d4021573818023511d762d3818023573842135dd5738458e913573842132dd57384a8213f1d738180235f1d741a021da37d8c0d401357c0d40ba1357c0d18021357c0d76d40135728402104e37402921da3762d4021da37c0d381802357c0ddc02135794d402da3576840e4d13640e4d1376480d0e4d13576840e4d213741e402136402104e369993d42137793d4021311d74021a33f357403fd213774021933f5645801e8563846cd21e857,0x287b021377402fd21377409cd213772886d02137740ba291377285b1802357285a02137718a80cc1357180d2e2135751e180213574ced013564c9d0213574a82136de61859a80235710d18a8023574eed213760a4ba213570a18213560a76d4213570a40ae213570a4b9d213570a489e213570a4263d13570a6a2f4213570a18213577459a8213777ba8021377390a4021370a40ba21370a64021370a4021b8d370a18021360a40ae021370a4021e33f370a4b9d021370a489e021370a18a8021370a57d4a821370a180213570a57d4213574b9d0213571872ea801357404fd2137768404fd21378c182135778c1a2f021357288c18213572818027ad357451df801357451d019a357281851d013571851da8013579918020c35799185801357995b18023579948e4021579918021516d728180213d8d79]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 250) (nx := stop_x_5) (dH stop_P 608 269 [0x2203a2144226ef2a001dcfd5005537fe37fe3a3e51126df1d7e126cf1d26bf03ab0fe3a8a0d3a3ad3a3aea3e3aea4e3ad3a237f01236f05132a38a10132268f28fe28fe5ad8a8a44baba441e88a4a264f8aba263f1262f1032a08a0e3a8e312261f0448e10ea7fe1e46e3246f6dfe6dfe0e3d3312e6dfe265f7e3245f6dfe6dfe1e323245fbe3a255f40e3aea7e4254f0ea7fe0e4d20e47e16dfe4e18e3a0e13a0e13a224ef1d7feae3a4e1447e10e3a1e13a3a263f7e12c2c3a1e103a3a23cf1eaa25ef24dfea46e3244f330e3aead34b2dd0d261f04d010e2c22249f23bf200115e055aaaa510e05e1aaaa021fcf4a4a1e11e4a11d25cf3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 := dS 1608 [0x5b18020dd357b6d02cfd1577b6d021efd57780e402137733d98402a17798402a1aad7774d98422a17798422a1a7d774022a52d17733d9840137774d9842137740252d1db774022a1db770ed4021377406a22a177406a21db77d0d40213774f8022a1774f8021db775a0252d13775a06a213775af80213779840cc137798432d2137780e402135718022a157718021db5771803c2137741e42137641e44c213649d421376480d4c21377184c02137760d4c21376184c21357740003f2135743ae2137607e40215aa702d40157aa721d42157aa7406a8b1357405be213575a08b21357e2d408b1357952f40213575c2f08b213573b2f408b13574068d8b1357b6d08b2135790e408b1357406a8b1377405be2137748b6d0213774026ce137740263dfc377467d0213774855d02137741a2e1d1377440d21fc377485b1802357485a021377481808b13574026ce135741a25c13779ed41a21377181a2135774068df91377b6d0f921377477d21376477d021377d85b1802357d81808b13575b1809c2357402171d3d97d840171d357180271d3561802171d35739180271d357b4d02171d35746ae21376d8bdd4013774021533f3774b2e0213774021ca71d57402171d1b577b02171d3577b021357de77b021ca5777b0211b577e0e180235640203f21377452e02137744ae213764581371964c4d5813577185813576458ba13577,0x2821d42104d5709d1802104d57402164e562818027ce3572818088d13574088d104d56281832d2135728458b2d13570a42b2d13570a402b2d137281802184e57281802194e5728180e4d135728184c2135740cc19a35722d4219a35768409cd21370a40219a37286886d02137401d219a3574088d19a3574024ce3564024ce9a357406a2913575a02921357e2d40291357481802913574029e1d1357412e0291357d818029135710d402913574c2f029213576840ba2913745802913570a40292137a6e40291357409cd29135786d02921357b986d02135728181a213571802174e35718025ad357718024ad3577180cc135771832d2135771801d21357720e180213573b5b18023575b40cc13575b401d213575b180235aa718068d23560bd5b1802357]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 250) (nx := stop_x_5) (dH stop_P 623 242 [0x281f4280f1dffd3280f1defd242aa78fe2aaaa2a3d9fe3ad5a355fe6a0023d0e03a00e500223232327df327cf27df3a44d39c9c2a27cf3ad1e1be3a21cf27af279f27bfd278fd1279f278fdd21dfd4feaffed2fe0e1aefe10030e42a23aa23aafffe214f00111e0d52e0115e01ddfd0e0550e0d0e3bfe00551eaa0e05537fe37fe28a8a4a4a110e00e3a0004fe212f2a1211f2a1d3fe2a203a551155aaaa110fe10fe3274f3273faad3a3ad00ee3aaaaa3a3aaaaa271f270fdaa3a0055aaaa0e1aad0daa3abe7a3e3a1005537fe37fe00110e0d2e103a3a13a3a111e3a8e103a]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 := dS 1657 [0xd4580135718580ba35649e58021357684c9d5801374580b011964c4d580b015718580b015618580b013574c4d58011c571858011c5618580131c57185828d03567ed5801356185800c3566845803c137684c9d021372ed458013645803ad13574580b021197484580b0164580b0ba1574580ba11c574c4d580135745801ad13577ed580213571828d097d35618097d0c3562818025ad3572818024ad35728180cc1357281895d213572822d182135728418d13562818022a1572818021db572835d182135740d03f13562802d4015aa72821d4215aa7402a3e15aa7402823f1357281840d2135728185902357287b021ca57287b0211b5783d1802135783d39180235783d4021ca5783db4d02135783d7b021357d882d40135782d1802135782d76d4013573982d180235782d4021ca5782d40211b5782d40ba135782db4d02135782d7b0213572810d1802357283b4581362871e4581357284c4d581357281858135628692f458135728458bf2f1357284b9d581357284584d2f1357284aed58135728458ba1357281858213572876d4581357280a18213570a4aed213572868459213728687b0213768402fd2137280a18021370a4aed0213728180b0215728180211c572818020c357281858013572857d45813574580b2d13574b9d58013574aed5801357e8d18021cad57281801d2135728b6e18023572802d40104d57,0x4ed180235618023ad3566840b03c21740b023ad15768403c211c74023ad11c57180b0211c573b18020c35740cc10c35718020c35aa74818020c357d818020c3571809c20c3571801ad235648687ed021374840b0210c740b01ad2157180b020c56180b020c357401ad211c5718020c1c5618020c31c573b1858013574ced580135740c2f580135718580135aa74c9d580135760d58013564ec2f5801357a9d580135645801300e6458d6d135669d5801356add401356add45801357401743f356fad18580135722e5801356422e5801357458061d14dd571862e5801357fad27d40135727d40134dd5727d1858035645801f33f5645801a53f5649e58013563a2f580135618c4d58035645803c135760d58021357d8185801357185809c1357391858035645801ca56458011b5645859013577b580135645801310e61]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 250) (nx := stop_x_5) (dH stop_P 642 321 [0x3a3ad3a9e1313e3a0e7ace3a28af1e3a4b2dbfe3a2a3d10fe229e3a0e5a6e3a7e10e3a10e3a7e1bafe2c126ef3a26ff05e1002c2c0e02e72c2c1e10e4a0e8a2c2c4a28ef2cd28ef11d4a4a2c2c28cf1d0e02e728df72c2c4c8ad28cfd4a3a4a11d3a7e10e3a0e11e4a113e09e1284f3a2c2c0e3a8e2c05510fe1e1447e10e3a2e11e4a113e00e103a3e12c2c3a4a02c2c282f3a3a2c2cae3a28bf26ff2cfe110e0d2e103a0e16e3a8e103a12e3abe1be3a4e12e3a7e128af2cfe551e3f3a03a3a0d00c4fe3a11000e103a3a03a3a0e2c00e3a0e103ee3a7e139c289f00771e1fd00230078fe78fe4a1b1b11013aaaaa288faad0eaadafe2287fdafedd27ef3a04a04a4a01e0fbafe5e0284fd11d5e13a3a0e1d7282f1d3a126bfb0fe13a1238f3a3a17711281f23]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 := dS 1662 [0xe0d4213577c4b8213577c784213577c180213577c57d4213577c433e213577c3918023577cb4d021357d84b2e013577c4021ca571802ca506d67c40211b57180213d1b56d87a40136d87a45901377a44cd5902177a4590211de77a470d590137470d590135783d7a40213783d18590235740263d13d974025c13d97d8459013d977a40213d974a2e0213d9718a2e5902357d8397a40137397a401350d73929d7a402377a402131b77a40ba2137d8394013d9739401350dd9739784213d9739408213d974021ca3d9740ba213d977c459213574592154e357402113d3d9718590213d3571859023506d77a4021ca67a459021ca74021cad964021ca5d97459021cad97185902ca567a40211b67a4590211b740211bd964590211bd971859021b5636d1802135736d39180235736db4d02135736d402113d377c4e3d2135736d4021ca577a40e3d21377c7b0213577b02154e3577a7b021367a7b59021377b0213d967b02135d977b590213d9736d7b021357c0d10d40135710d18026fd35710d1802357dd710d18025fd564025fd157dd710d1802dad564026fd1dad5768180cc13570ed68402137681806a213788684f82137d0d684021376818f8021374f802104e3737e6840213768184c021376860d03c213768467d02137486855d0213768477d02137aca2d402137d868401bad374021043f5641e2f02156d84ed401357,0xa52f3bd402357dfe3bd4023577a438d0213706e438d2135737d413e21357ec382f421357ec45ae21357cfe4021357884078d1357f5e4078d1357ec402134de737d4053e135702d22d40156481803c135779467d02137467d0213e63f74023ce3564023cefc3574f81a213575a1a021357ec41a213572c2f1a02135770e41a21357467d1a2135755d1a02135781d55d02135781d181a2135748a92f02f6d357485b2f02f6d357412e02f6d357481802f6d357402e1df6d3574f840d213575a040d21357ec440d213574860e180235760e402e1d35770e440d21357467d40d2135755d040d21357402c23f1357b955d021357402923f1357b91840d213574c2e21356782f477d02137477d02139b7ac0a2f02135748ac1801357d8d0d401357d8477d01357d8ac1801357d87c4013577c401350d57997c4213577c42136b577c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 250) (nx := stop_x_5) (dH stop_P 660 286 [0x2bbfd402bafd4a4a1e433444c4c4a4a0e4c117afe0b02a02a002a5aabab12a12b8fd1e1dada102b8f1e8fd0e511355a5a2b6f2b7fd1d2b4f1dd11d2b2f2a3f10e4a116ec1fe1c2f288f8e12b2f1c1f0e11c1c1c0f18cfe8cfe44d8e14a62fe1e7fd4a0e62fe0e4a62fedd2acf71fed0dd1d2a7f16fe1d4a71fedd71fe00d34fe2a3fd62fed29bf4a4e06fe3e62fe06fed71fe9e0dfe2e71fe0dfe2a3f01d3a114a4a3e12a2faa3e71feaaaa2a1faaaa2a0f129ff3e8efed288fddd1e8efe9e262fe62fe1162fe62fe1129ef5e129df055aaaa129cf3e7dfed1dd11e7dfe9e2aadd5e134feaadd1eaa116fe297f295fd3a294f296f39e7a296f30e7a1e3d7e7a294f7a30e7a1e4d0d328fe28fedbfe26ef5a06fe14a4a20cf11aa0fdfe10eaa5a5a554a4a1e100e1293f4a4a]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 := dS 457 [0x36e1885d023573b1885d0215746e1832d023577fe418d013571818d0135630e180215644d180215aa774d98401aad5733d98401a7d5733d401db5674d4021db574f80cc13574f832d213574f895d21357d5e38e4021574f9e02125e57d7e4f801357d0d18021357d0d409ae2157d0d4021b4e574f809ae21574f8021b4e57d0d0cd02135733d4f802a1574f802a1aad5774d4f822a1574f822a1a7d57d0d4022a15733d4f80135774d4f8213574f821a7d357d0d4021db57d0d406a13574d9d022a1574d9d06a1357d0d5a0213575ad9d02135741cd03c135749d1802135760d1cd021357]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 250) (nx := stop_x_5) (dH stop_P 700 97 [0x440e33a4a9c9c2a289f1e3a8e01fe1c1c17e31e127bf2bdf8a35acccc27af268f8a2bcf8a35a0e4a279f4a0e28fe88278f01302bffd2bef33d78fe34403321ef43444a2bcf33268f4a2bdf353d11d3533cc080e03455276f344]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ (stop_d_6_3 ++ stop_d_6_4))) ++ ((stop_d_6_5 ++ (stop_d_6_6 ++ stop_d_6_7)) ++ (stop_d_6_8 ++ (stop_d_6_9 ++ stop_d_6_10))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 stop_l_6_4))) (LevelN_append (LevelN_append stop_l_6_5 (LevelN_append stop_l_6_6 stop_l_6_7)) (LevelN_append stop_l_6_8 (LevelN_append stop_l_6_9 stop_l_6_10))))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 1540 = stop_d_6.length := by decide +kernel
def stop_d_7_0 := dS 1658 [0x357286021cb35089878602135087860213519082878621357287860213508786213577786a802135083878602135086003d21357786003d21350881d60213576021356c7786021356c0801e6021357608a215678608a2157602189567860218957786021fa3508786aa2f02135089860802135086080213519084860801357d860801357686080213508286082135728608021350860821357760802135708608a80213508386080213508608021cb3508ab6021357ab6080213508b96021357b96080213508602135a9760802135a9086bb0213576bb080213508bc6080213508608021d5d350878608013576da2f08021350860803f2f213508486d3d0213508686d3d02137286d3d02135086d3d0213776d3d02135708786d3d02135086d3d08021350891e602156602115e56abd60213579bd6021357604be21357602ad213574860213525d0818e60213576e9d021357686021325d72860213525d086021325d7760213525d7087860213525d086080213525d0828632e0213508632e021357082860213d4e50860213d4e5708286fbd02135086fbd021357086a1e021566021f4e5648689d021350828689d0213508689d0213570878689d0213508689d0802135086d1e02135760213545e76c1e021566021e4e566b8e02135748601fd2135083ee6021357605f2f21357600be2135728601fd21350860801fd213508,0xd8602135708609c2135708396021357086862135772860213772860213570866c2f021357083b6a802135086a802135aa08486a80213508d86a802135086a809c2135086a82135776a80213776a802135708686a80213708e6a802135086a802132de5088c60213578c6a80213508286a821357286a802135082820d6021350820d6a8021350860e2e2135760213516d7651d013563b9960215799686021350828996021350899602135708996a802135089920d60215760213d8d5760213511d762d60213576021335e5728602136b5086a802136b5086e90215aa7686e90213508286e902135086e9021357086e9a802135086e90216b5708d6021357602135f1d7483860213508283860213508386021357086021da357602135eb76021e85660210956606921357d7d602135760219ad357486021cb350860c1d21]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1540) (nx := stop_x_6) (dH stop_P 454 1750 [0x2feca23a5a2ad6cfe33a32ca46fedea5a5a1e59feeadeaead2aea2e2a5a2acefe2a2a3a2a2322a5a2a2a1e11f6f11f3fae19a11333e11faf1f8f9a9a33111fff1fdfd2eaa1f5faa1f0f4eaa16a1f9f1f7faad5a2a1f2fea342ead232d1d5a2a1f4f2a1f1f1ecfacfe2d2e25e5a1dd11e21e5a14ee35e4de2a1dd15e41e2a02ee21e1dd2ad28e2a4e7aeaeaacfe1e21d1f0f0e1dd4e6a13fe13fed334431e2d2a2ad3e2313fe13fe334431e2ea2a2ad0e1eaead7e21ebf2a2a7a7a6e2a3e21e8f1e4f1e0f2aea7a7af8fe5e22ad2e2a21e6fea1e20e10e4b34431e2d2a2aea3e21e7f1e5f1e3f1e1fc4fe0e11e7f2e2b34431e2d2a2af8fe7e20e1d1d9e19a0e1dd6a6a1e9a2aa0e9a3eaad11aaaadaad1dff1ddfaa9a9a2eaa20e9aead113aa2addd22ea34dd22d1d24424eaea232232eaea3231d9fc3fea3fe22a2a22aeaea0eaaf7fe1d6f3a1e25e2a1dd11e21e2a14ee35e4de2a1dd15e41e2a02ee21d4fc2fe5a2a84fe21cafd2321d3fcffe1cfff4fe66fe21e6a24baaaa1ceff3fe3a5a2a3a32a2a5a2acefe2e2a3a30e2d1d0e13442e1d2a2a13eaea9e1345e11caf2a1d110e9ad6e11e25e5a1dd11e21e5a14ee35e4de2a1dd15e41e2a02ee2110e7ad1d7a11e2a3e21e2a23fe5e22a1c7fd22cdfe22eaea4e14432e12a2acdfe14e6a1e23442e1d2a2a1eaea6a6a7e2bd2a2a1e7ad7a11e2a1e20eea0e2a7eca2b2a,0xe1bfe1e1ea116a0e1bfe4e1ea02fe0eead7fe238f02feeaea3a3a02feea33ea0e4ea0e3ea0e2eaeafc0eea33ea0e21eea434323235e02fe1bfe1bfeeaea02fe202f23232bfe2bfe02feeaea1eaea23cf237f202f3e13310e43e17c7ceaea2e11e303ee5aeadead1e31e5a06ee3dea2a0eea1e1cdeadea3ea236f35aea0e2a3e5a5e4de2aeadead7e41e2ad0fe2a02ee4dea0e2a0eea3a3adeadea0e5a4ea235f4d0fe2aea3e2a3a3add3eaea3a5a2a2aeaea226f1211f5a2ad2addd2d2b1fefffed22d1d3fe32b2fe5a5a22af229f224f223f220f5a5a121bfd2fe11e59fe1e2adeaead1ea7caffed5a2a228ffefe0e5a2a2a21dffcfe5a5a1e01fe2a2a2e01fe1e5aeaea0e2a0e5ad218f15a2aaffe0efcd02fed02fe1d4fe20cf102feadfe36fe36fefcd5fe5a5ad0e02fe11e02fed5feadfe02fe21cf20ff212f1bfe1bfe0e02fed5fe36fe5a5add2aeafcfcdd0efcdfcd08fe1214f1fafeeaea1fdf1ddf3a3aeaeadd21efeaea08fec5fefbfed205f02fe02fe120ef02fe02fe1bfe1bfe323a5a2af9fe0e6cfecaca3a15fe92fe0e10e08fed08fe1d5e13310e43e17c7c14e08feeaea3e1dd213f15a2ad1efcdd1efe1efefcfdfe3443322321fed29fed3223ddfdfed1bfe1bfefdfe1efe43432323dd3efc10efcdd23231fcf1daf3a3aea2adfcfcd1dd1fe11d1bfe0e1d113443311220e144fe142fe4e1d1dcadd02fe0,0x9fe11d1bfe431e126cf26bfdd1bfe205f44fe44fe10e08fe344332231129fe0e02fe3223d1126bf2a11d1e1b0fe0e5bfe1d0eea269f02fe260f268f1bfe261f9e31e5a0eea6a44e1ae34e5a46a41eaea265f0e5a03ee3eadead5e3de5a02ee32a2a3310e40e5a1e4331e2aeaea4334d2a25cf264f263f344334eaea266f25efd341262f34342a2a0e3d31e2a1e43e5a25af341e144118e43e2ad1139a6e1be43e2a139a3dd9e41e2aeaea425bfbe41e2a1336ade43e2a0eea6a34e1dead1e5aea1e2a31330e5a3e425df34d2add259fc6fe343443eaead341d8fe4343d41e5ad4330e5a3e4331e15a5ad18e33e11e5a4eaea2e1be33e5a149a4dd5a5a5e384fe255f252f5a2abcfe322b9fed266fe253f251f250f24efbbfe3220e6a3a4baaaa24ff24df3a223444e1d11d2a1d119a9a9e1345e1b9fe2a1d110e9ad6e15e301ee5a1dd15e31e5a02ee25e4de2a1dd15e41e2a02ee22e1d7a134434e7af9fe2a0e3afe23fe7e2eaea4e14432e12a2a248f14e6a223445e1d2a1eaea6a6a7e2b2a249f84fed22248fd7a01fe1e7ad7a134431e21eea15fe15fe7eca66fe2b242f34425a2adeab3feea2d22ad241fb4fed22ea3447fe47fe1123ef239f02feadfeeaea5a5a0e1bfedeaadfe240f23bf1bfeea02fe5a5addfcfceaeafcfc1fff1dff3a3a1efc112eeafceaea02fe23ffd6fe02fe3a345a2a3a6cfe1bfe0e13442e10,0x32a2addfefe5aeaea432a2aeaea33adeaea0eaadd3aea0e1d0e11e7cfe2e1dd0e10eead5fe2e13feaaaadc5feeab0feaaaa1eab0fe13aaaadd9aaaaa3a11d1bfed276fd11275f08fe1108fe32a2afcfe145a43432a2a3b0fe11d11d1dd0e126ef4e1266fea37fe37feea21efdeadaaaa26dffbfeeab0fe3a3accfeccfeaaaa1b0fed1126cf1ea2e13eea0ea]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 1701 [0x602135764c021357489860213508486021351908f8d4860213508486021fc350861a0213574861a021350881d48602135086040d21357486040d213508b94860213508ede4860213508486f92f02135084860f91357ac6021357ac60f9213508602bfd135760f92bfd13508d860f91357602113d35760213506d76021ca5660211b5665902135760e3d213573b686021350868602135aa089868602137686021319748686021374868602135086860f92137d8686021350868609c21350860b021566860b021576860b021350860211c566860211c5768602131c508658013566580213576865801357686580213508686097d13572854d60213508283b6021350828602135aa0828602115d350828986021350828602135190828b3d60213508286021314d5082848602135082860f921350828d86021350828609c21350828396021350828686213572868602137286860213508286021cad3508e8d2860213508286021304d50809d286021350817d28602135082860219a3508602921357286029213508b92860213508dde2860213508286e92f02135080bd60213570860210dd3570854d6021357083b6021357086021357aa08602115d357085b6021357089860213779860213570860213719760213571908b3d6021357086021314d5708608b21357608b21357084860213774860213570860f92137760f92135708,0x9de4080213508408021353de0850e4080213508bc4080218ad508bc408021a4e5084080691357bc40806913508bc40859213508c3d08021357bcc3d080213508a5e4021357d8401d5d357284021d5d35084b802d5d357a5e4080213508408021843f35084840801d5d35082840821d5d3508b94021d5d35088ed08021357484a0d08013508284a0d082135084a0d082135708ab4a0d0213508b94a0d02135084a0d02135a9084a0dbb02135084a0d02d5d357a1d40802137a1d408021350840802138dd7408021358dd08ea4080135798784080135087840805c1350828784081357784bb08013508bc78408013508784a0d0801350840801356c7408018956685d02135760f2e213573b54d60215760cc1356632d0213576095d2135722d6021357601d021357602115d5aa744d6021357602136dd576022a1566021db56606a213576f80213576042d21357603c2135735d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1540) (nx := stop_x_6) (dH stop_P 645 1907 [0xfea08fe08feaffe10e1bfe3443322311fcfc08fe08fe3a3a108fe08fed23230e10eea2c5f4e1dd11dd3e127efeaea08fe08fe2e1d108fe1dd08fe08fe127df2a1108fe11ea5e15a5a10e2a3e17c08feeaea2e1299f2b7fd02fe2abfd343443d2aef344334129dfddb7fe9a9ad2a7f0eff6a6a1e9a2b6fe24420edf3223229f2a1fdfc2a6ffcfc0e02fe11fcfc228f342a5f2a2a5a5a43432a2a3a3fedd130f2dd2d4e1dd0e1eaea274f1dea25df3a3a3eea112a3f218f1e1272feadea1ddd02fe270f2aff34d4263fd3342adf3dc6fed02fed4aa6a2251fddd02fed79fe30dffaa326ad02fed02fe02fedfcfc02fe5a5a443322302feaefed27cf02fe212f02fe02fe1bfe1bfe21fe21fe02fed2323227f02fe127cf02feaefe2ac5feaefe02fe20ffd2aaa6a2cffeddd02fe1e5f3aa326aeaea3eaea41d434eaea3dfcdea344343ead276fd9aaaaa3a3aaaadd3a3311242f226f1e9ad2eaadaadaa1ffe0eaa16add1ffeaaaa0e9a0eaa9a9aaaaadaaaadaad11241ffffe1afe3eaa6a6a9a9a23aaead11afe4eaea293fe2eaea323cafe289ffc284ffc02fe02fefc5a5a44332232eea0efc3a3a2323eaea28df2ac5fefceaeafc5a5a0efcdd9fe08fefcfc224ffc220f3a3a1efcc5feaaaafcbafedddc5feaaaa2adbafed9fe275f223ffcfc02fe02fedea1e5a283ffcd02feaaaafcbafe11fcfc1d1fbfe3a3aaaaad02fe1e1,0x344332231e08fe7c7cea2bcfea0e08fe0eea3a3a2eaea30e08fea8fe28af22cf1bfeea2f3f215fdfc2a6fea2a25a5a2a1ebf3322a5a1e1bafe2f2f0e14e2a2f2f02fe2f1f02fe12e2fdafe102fe02fe42fe42fe0e02fe13fe13fedafe5a5a44332231e02fe113223d0e10efc113fe13fe5a5a44332231efc1e1fcfc3a3a2eaea3fcfc02fe0e15a5a2a2a2e5a1e28fe2e1f283f5a2adfcfe3e28fe5a2e2a0e5a223442e11e96fe8cfe96fe10cfe0cfe11dea9e1344e12eabfe112b9fea6e15e301ee5a12bbf281f15e31e5a02ee25e4de2a12baf280f15e41e2a02ee27efe6cfe226cfe6cfed1d2b9fddd1344334e6cfe2227fe5e21dea134430e20e15fe1e3afe131f131f7e22b7f342ddf2ad08fe277f278f342dcf2a7e19a4e1d1d0e12ffe1e10e4b0e1d1d8afe9e19a0e108fe22af3a3a5a5a2e0f2dff5a2c5f1e08fefcd9fe1e1d218f11d1bfe1d9fe5a2aa8fe1bfe1bfe2e1f08fe1108fe11d3e15a5a1e12a2a111e08fefc1d342cdf5a5a45a4342ccf5a5a2a2a2e37e5a12b2fea11e31e5a12ee311d11ea9e12c9f2c4f10e5a1eea42def3e12def32c8f5a6e4de2a12b1fea15e41e2a02ee411d11ea5e132def2e12c7f2c3f10e2a0eea2e13d112c6f2a1dd3e1d1d12b6f2b0f27efea1ea267fea25ffea11d1a8fe08fe1ddddd11d08feeaeaaffe2e1d1d7c7c11eaead1d1d1a8fe08fe108fed08fed08fe11d2b5f27d,0xb304f280d3a3ad0dd001fe0d277adfe136f1e0303f0050e01e8007fa302f1fa3a301f2805c3adcad08b3a01fe01fe8b7e091e01e755202fd1e0d001e01fe8a8ad1e92e1a2e9700d2e7d701fe1e2a002e01fed0fe0e01fed6e3a2fff4111e2a313fe13fe35e41e2a5e4313fe13fe35e41e2a111e2a5e42a3e10e2ad1e40e32fdf46e3de5a2e9f2c2f29cf279f5e31e5a02ee32abf29bf3314415e31e5a6e32e5a144133ea5e31e5a2c1f0eea9e3442a2a2c0fea40eea442a2a3e41330abf0abfea6e4d2aea8e2a2aef29af1e42a2a13315e41e2a7e433d41e10e5a2fcf3e3d111e35a5a330e113fe13fe45e37e5a413fe13fe45e33e5a113e35a5a5e31e205ee5a12bff293f11e25e5a02ee25e4de2a12befdbfe15e41e2a02ee22e12a2a334433e22e8f295f7a234fea7a7a231f5e212e7f294f0e1247f233f0e6a13fe13fe294f334431e2d2a2a231f7e2313fe13fe334431e2ea2a2ad0e1eaea232f7e22f7f7a28fe0e7a0e6bfe5a5a4433e22e6f291f245f7aea7a7a22ef5e22bdfea1e20e10e4b34431e2d2a2aea3e22e5f2a7f290f28ef28ff0e12e5f2e2b34431e2d2a2a22ef7e25a2ab8fe0cfe2a2f7f11ff0b0b0e0cfe20b2abfe5a2ad7ffe311df320b2e4f2a1f288f28cf1bfe1bfe12e4f2e1bfe344332231e1bfe02fe215f29fe29fe232328bf22df0e08fe12f6f215feadea02fe5a2a0bd289f2ad02fe10e1bfe,0x51081ad1dfe1dfe3a2a0e00e5100101d1d81ad00fe00fe3a2ad213ef1a340f0efe0efe1c5a7713df833ff20fe20fe9c2a1e0dd9b9b1e8b1172274e8bf9fe1e8dfed28dfe8dfedd7733cf8dfe336fdd213bf13bf0efe20fe7d13bf13bf335fd0e2add2a2a307f0e2a1dd11e2a1e0bfe2a307f2a2a6e0bfe23a5a2addcaca20e0223e00e21e52e01e20ffe71e4a10fe10fe4e74e01fe505fe6ad220771eca2ca770e21eca0e7177007751e70717332f59fe1331f36fe1330f1efedd0e2ad5e7d712e722da2e3a2e2a32ff31bf08b139f32cf0315f32df319f5311f138f5c500fed327fd318f5310f3ad1313f3a34d5cd317f0d3dd1100fe01316f03ad3d1312f201dfe3dcacad7ca7ca7a7a71eca01fe01fea6fea6fe306f321fdd34430ecabbbb306f15fed3ecaddd31afd318fd1316f1dddd1dd181ad00fe00fe900fe7721e055a6fea6fe0550313f00d30031eca00553eca1e01e51001dfed00ddd0efe0efe0e4770e5ccacad1eca00d0e1ad6e5ce]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 1776 [0x1350840802139b7408021359b08ab40213197d8ab40135728ab402137ab4b80213508ab180213574580135698ab408021308ab4080213190848ab408013748ab40801350828ab408213728ab408213508408021543f35084085801357b99840213508b94025c13508b968402137b94021377b93840213508b94b80213508b94025ce13508b94021a8d3508b940291357b941a21357b940821377b9ab402137b9ab40213508408021a8d35084080291357b940802913508b94081a213508d6e402135a908402a23f135a9089840213a9798402135a90840213a91974025c135a9082840213a974a80213a9738402135a9084b802135a9089ed402135a9086402135a9084021b8d35a9081802135a97d6e4080213508984080213a9084080213a9190848408013a9728408213a97b940213a97d84bb013574bb021377e0d4bb02135084bbb80213508484bb08013508d84bb08013508284bb082135084bb08213774bb0821357084bb0213a974bb02135a908408021c8d35088c408013578c4bb08013508ac4bb08213508b94bb02135084843d4080135082843d408213508b943d4021350843d4bb02135084089d2f021350840802135b63f08d8bc40135728bc40213508bc4021357084021353de748bc408013508d8bc40801350828bc408213508bc4082135708b9bc40213508bc402135a908bc43d402357408021dfd3508,0x484081a13574840840d135748458013574840858013508d89840801350898684080213086840802131908486840801374080210c350828984082135082840825c135082848408135728d84081357284082b2d1350828408219a35082840829135728684082135084080219a350828408029135085b4082135708408263d1357089840821377984082135708408213719740825c1357084840813764840813577d84081357756d42135775b408021350898408021370840802137190848408013772840821377408a821377408a82135708408021b7d350828408a821350828e0d408213508408023e213508408021355de084838408013508d8384080135082838408213508384082135708408021da350817d408021350840802135eb0893d408021350838408021e8508384080210950838408069135084a08021357384a080213508d7d40802135084080219ad35082840821cb350853d0802135748408b801350828408b8213508408b8213570879408021377940802]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1540) (nx := stop_x_6) (dH stop_P 841 1652 [0xe5387f386f557577213f6e3a117382f7381f35cf7d77ba00535afd1367f32200fe2329f2a3a000e75d57baba0efa7700700353f328f4efa212fddd5d0077380f5d007d80e03a3004fe1b03ad0e0204fe03a330a0adada211f36efdddd0004fe04fed372fdd0d1b03ad0030e004fe0e03553e0dadad3fe36dfd04fe3e720ff3a22e0d74e0d00372f0770020ef3a3a4b0020d1b03ad1003d03a1efe2a22a23a2003d02003fc3a1efe43a3a323a23a3a33a3dd07ee3afc5e3a81ad5c5c9377caca2a04fe1ddd346fca55d10e03b3b5e7d2fe3a3e05e720cf3a3e500fdfe3a20e0d78e03e4a10fe10fe55fcfed3e00e7b4e7363f77d70aaaaa0055fbfe0e3a7dd1d323223d35ef10751977b774a08054a08157076b6b6e7327f77d7d347f359f357f7355f55fafe0e3ad775d01e7d7d346f358f0055d1fe3a0055dd1d3221dfe2326f2a3a206f00d2e0770e6b205fd1e06e6bd107354f6b6b157d76b6b54e7d17333f70fafa1e707177011779bfb9b01fe01fe1e140f0e4a2e10fe5c0e10fe1efb0e9b13ff0a0ba06a05fe200a03adaaaa1b03a11fe2e03e14e52e04e1351f141f34df0805c59fe33bf1034cf9b9bfb7140f820fe20fe01fe2a9b0813ff34bf5ba5343f36fe33af1534afd3ad5347f1b7342f3a339fd349f0ba01efe338fca22caca03a32bf0346f1b03a337f22344f77341f733df3a0bfe324f7ddd0dd9d11ca03,0x8f81a1a01fe01fe2a308147f5ba5343f5536fe3b6f1cad3a53baf1b7342f0e3a3b5fd34cf8ca9391f11ca7351081a348f1e1dfe03a2a0e055100101d1372f81a345f2e00fe23a2a32146f1a3b9f0e0efe0e9b1c5a77145f83b8f20fe20fe0efb9c2a2144f144fdd8b8b8dfe8dfe3b4fd0e2add2a2aea0e2a1390f371f11e2a1e0bfeeaea2a2a5e0bfe623a5a2ad2a320bfe0bfe3a7755177007751e70013b3f36fe11e0d5e70011e71e0bfe1e73e0bfe3b1f3a7f0143f0d95311f53a0f5142f00fe5cd3a5f5310f7363f3a3a01fe01fea6fea6feeb3affdeb34431ecaebeb15fed3ecaddddd3a5fd1d1ddd138ff370f181a315f00fe00fe900fe7721e055a6fea6fecaca0550d00d30031eca00553eca1e00e57001dfe39ff00dcfe112cfe2cfe001dae1000e10e4a4e021df39df4a4a31e710fe10fe882e4a8e73a0f7721cf8e3a117711365f0add1d3a3495c5c1d30e10e3ad0e3a12e3a9e13310e413311220e17c3e3a59fe7e3a2fee7c04fe04feddd1ca1d551e721bf3a83e73b1e7d71776b395f771803b3b16b2e732df77d4fe6e3ad70a0a360f7dd771ba5394f0135df7223772a3a3ad0e705e70012e71132cf1e7affe2e3aba01efed04fe375f377f00218f4e3a1170e0373f001e7c5fe3a800aaaa70e0dd0ba01efed322330d0d323220e0238bfd1efe367f31e0aefed1e0d0fafa1e0d00215fd1e52005e7214f3a8,0xe0881e0398f08822df152f4e03ebf1e02e4c775522cf151f1e0991e03ccf000a0a1e0a8fed3e0d112e00e10d071e5b77d91003c9f6c4a80d04a4a01fe2a30804fe04fedd1ca0d551e722af3a81e03b003b3b4e07223772a3a3aba5d536fed04fe04fe3d2fd513d7f10e0395f00229f150f3e00a394f03b2e00e85e0700ba0228f14ff2e0ba0082e00e82e049fed36fe3c1f11e0397f5fafa227f14ef386f1e51efa0ba5394f513bff3c1f00fe1374f72200fe2a3a51e070efa53d0f3a504fe1b7d3a3ad504fe53cffd3a3aebeb3c9f04fe3c8f8bfeebeb226f14dfdddd55d04fed04fe04fed347f14dfd53cbf04fe1d1b7d3a3ad0e504fe7e5d5d52cfe0055fffe14cfd04fe3cafd7108001b1bd00d1b001b3c7f5b3e7351f732ff5e68fe224f6e68fe1e3b3e0d0d00a35ef0d701e68fe5e0d00d05b07000a0a35ef1e68fe223f68fe6e00e900baba3e0d0770e00e7fefe14af3e01e755d2e5d3e5221f0e3a12e72e90e3a81a36cf77377caca2aebeb8bfedd3bafd0aca5d0e0d2cfe6e03bcf03b1f5b1e7220f2e3a5e05e7d5fe3a0e5d386f550e70e52e7d3baf3bef357f703e737fe37fe0e00e721ef0e3a00d0770e5d107001dfe2a3a0010e596b6b7707751e7001577001773bcf149f3bbf08059fe3b7f10d9b714]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := dS 1778 [0x4021356c084025c1356c08384021356c084b8021356c081bd784021350801e1802135798408a2157408a21519728408a21574a808a215738408a21579878408a2150878408a25c1508287848a2157408a03d2157408a2156c79840218957402189519728402189574a8021895738402189579878402189508784025c189508287842189574003d21895740218956c7987840f3d2350878e7e4021350828784f3d21350840f3d03d21350840f3d21356c08402135763f76ee40213574025cfa357284021fa350876e7840213508784021f3e35089878402fa3508784025cfa35082878421fa35087859d0213577859d021fa35084021fa356c08408a21fa574021fa895798408022a150898408021db50840806a13579840806a13508408f821357408f8021350898408f821350840842d213579840842d2135084f0d0213574f0d080213508984f0d021350843cd0213579843cd02135085a08021357985a08021350891d984080235084085cd02135084b9e0213574b9e08021350845d2f02135798408023519084084c02135086ed40213576ed4021351908480d021357480d021351908480d08021350860d0802135760d08021351908408025c351908e2d40801357ec40821357ec408021350840821dce35737d402135737d40802135084021b43f35748984080135084840805c13508484080e1d135084840801fc3508,0xea4a80213508ea1802356ea408cd213508c7d4021357c7dea40213508402135ead7ea402135ead084bdea40213508ea4087d2157ea4021f5d57bcea4021350898784022a150898784021db508784f821357784f8021350898784f82135089878442d213508785a02135798785a021350898f0e40213508f2d402135778f2d4021350898f2d40213508872f402135778403c13577860d02135740f9d21357ec78421357ec784021350840216ad3577840216ad350828987842135082878425c13508287842b2d1350828784219a35082811e4213577840219a35089878421377987842135708784213719778425c1357082838784213508784021da350893d784021350838784021e85083878402109508784a02135738784a02135083821e4021350828784b8213508787940213778794021350878402139b74b8003d21350881d984021350881d4025c1350881d9ed4021350881d64021350881d4021b8d350881d18021357402f6d3561bd4021356c08402623f1356c0898]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1540) (nx := stop_x_6) (dH stop_P 1007 1916 [0xf2407f21c5a3dcf137bf8414f1a411f7409f7729c2a1e03e9f3e6f3dbf3d6f3c6f6c6c07a7a0139cf36bf0e100e290c0c234f154f3daf11dd8410f40ef22154f406f3f2f00fe3eaf00fe3aaf553c5f88d0e00fe0a0a39bf36af0e100fe30cf7a7a0e00fe233f153f3c5f30cf00feca40bf80a37af7a7a00fe00fe04fe11ddd00fe922153f405f1e054e70e12e7232f3a04fe1d7d700fe223a404f3e8f3c4f3331cf00369f33003322300fed7a7a231fd2a22a23d9f39af369fcad7a7a304fedd7d403f30032e72235e7230f2e3a304fed700fe3a402f3f1f0e2a3e5f3d5f2a2a30bf0e2a1393f376f11e2a1e0bfe2a30bf2a2a3e0bfe3d8f1378f5a2ad2addd2d23a3fdf0880eca1e011a6fea6fe0e14a4a002e10054e1055111e010e71e11e71e12e76eca51083c3fca003a2f0551dfe1dfe1e050e722ff3a1001e73322ae3a53fff3a1dfe011e03e7f53d4f53c2f001399f0e3314f4a4a0033223005522efd2a22a257103fefd3d3f399f368f0ca0551e0552a2a00e2a10011e2a1e0bfe002a2a3e0bfe5d00d103ad3e4f3d1f43fe43fe111e4dcdc1eca1e0d00d300eca3f0fd01fe01fe11440ebb309f1eca50e1bd88d380eca309fd3f4f815fe15fecaca50e7caca04e7111e733001eca01fe01fecaca2004a4a0030ecabbbbd15fed1ecadd320021e73eca5e75eca3cbf80d059fed1dc3cafd00c13cef3edf3cdfd59fe1,0xe3a9e13310e413311220e17c5e3a334a4aebeb3e3005e6cd0e4ad004a0e32ecb000e4a0e31e03fe7e0cbcb7e31e01eba240f159f0030d00eba4e01e159f4e04a031e7b3e023ffd2a0030e90e3d1e34a004a004e9b0e1ad3e32ecbeb3424f480d3a3a5a04ad0d03423f30d0423ef159f00ba0e01e71e07b7b0e04a031e7b9e02e9d7fed2a00300d0033ebabe02a00323cfd1e404ebeb0ecc304f3e4d4d2e4001eccd00435f0e42eab6e0400e481e5d557e0abab7e45e0438f0e0303f5023bf158f3e040d1e50e01e158f1e09ae0435f041edb00d6fed2a004d9440e949944d1e4d00d88d1e40e8a1efb2e42eabeb3441cf304f8a0d3a3a2a041efd0d03441bf40d01fe01fe00239f158f2e041af303f503e5001edb4e041ef041edb0095e02e9238fd2a0045e0d0043e57e02a004237fdeb3421e3aeb8000fe0142af342000fe0157f0010200399dd300fe011d0d2e03e14e53e03e23e13e0110e22e52e01e23e1156f1001e2005fe155f155fbb22bbbb2eb4a41ef8000fe3a3a2a00febb01427f4a41df30bb0eb424f41cf32e3a0423f41bf300428f155f155f41afdea0e2a0eea1e30fe1ea426f10e5a1e2acbcb220bfe0bfeea3e2a3a3a422f419fdaeaea200bb0d2bbd2bfed4a004add009e9b3e95ad2a32a3d3236f3add3ad00d1efbdd1e8a3efbd9fbfb5e92ad2a42a4d4235f3add3a3ddf137cf1a415f8412f40ff40a,0x1456f453f10e5a1e2a33220bfe0bfe30bf3e2a464f4aabab25a2add3a476f246ff234428a03ad00feebeb00fe30af246fd3000e3d0e4d332003e00fe0e7a2a2a2eb8000fe00fe444f432f30af23440dddd4e0115e00e11eca1e02ebb00461f1e050e0245fd1e043bf002200e22e00e2a0e0bbbb1e00e5a1e2a33220bfe0bfe03e2a8e02231e1dfe00460f3e0244fd2a002bbbb11443f0e4431f0eca309fdada02e1bd3afe309f343afe2004a4a0030ebb0eca0ebb0e3afed308f4ebb0442f430f3308fba047fedeb45ff463fd47feeb243fd4e50e0eb00fe2a3a449f43af6a226a6a2ebeb242f161f3eeb04feebebddd0004fe04fe161fdebeb011d1b03ad0e0eb1e0d3e5241f160fd4e0550deb1115ff438f0ba047fe45efbbbb0144ff4a436f10450f0eb4a435f8000fe3a2a00fe15ef3434f00efe1c5a0efe15df446f489c2a20fedea0e2a0eea1e82fe1ea44ef10e5a1e2a33220bfe0bfeea3e2a3acbab5a2a3abffed3440efe20fe03afebffe0015bf00fe15af15afd0eebbbbbdddeb33eb0e4ebeb0ebbcaca0eeb0ebb11ebd1eb8000fe01eb44df4a4a41000fe4e0bbbb50e0bbbb1e0300440e00ebbcaca0e01ebb99101003d1b03ad34422da452f3442454f2da3cee09fe1e05e25e51e2de905ee2003ba02bfed00200dba02bfed00ddd002d0ba02bfed00fe003d0deb440f42ef42bf28000fe3a3a2a0200fe03a3a1,0xd48af4a0100243432e81fe41e81fe3ad3ad34431e81fe30ff3a07ee6488f487f485f484f482f3447ff40e30e81fe3a3a247cf3e6d5cd486f4a4a47ef00e52e00b0b00300440e02e0b0e52e00e0b0e2a00dd0481f0344163f3c3cda13e01e0cfe3e53e03e0cfed10483f480f0d1d4a47df340b0b330e0efe30ef33d1e34add4a0e33e40efe0e9b1e33e40e20fe30df44d1e4d00d0e33e420fe0efb1e4d9bfb2347bbbbda0466f323d047af8a1c5a8a2472f2465f4a4428479f09c2a02471f0459f0ebeb1e8247f162f11445f433f2200fe30cf7a7aeb30cfbb44af43cf7aeb2dd0162f478f22eb228a000fe3a477f2246af462f2e2a30bfbbbb]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 := dS 1679 [0x3f2135740f03f2135740e4021357d7d4021357402144e357a62f4021357ac4021cb35084840c1d1357d840c1d13579dd40213579dd40c1d213508402135173f740603fc1d213508d7d40c1d21350840c1d219ad35082840c1d2135084021253f357402921cb35084a80c1d213508f72f40213574853d02135753d0f9213572853d02135753da8021357d7d53d02135753d0219ad35753d0c1d213574b802fc357484b802fc35084b81a0213508475d02135748475d0213508484b80f913508ac4b80213508402ebe135748684b8021308684b80f921308458b801357458b802135084021c5d35728684b82135084b8029a357284b8029a35084b8029213508284f802135084b808b213508484b802137084b80f921370861e40213574b8a8213774b8a821357084b802b7d3578c4b80213508284b8a82135084b80f92cb350894d402356887940213779402c813779465d02167940213dd679470d02137794027fd137794f8021374879402137794021326d7287940213779402137788794021350879402c813508470d0213574f8021357b62f402139b7c7d402139b7402139b8de74043e2139b717d402139b744c02139b788402139b7402c8139b74043e2135757e402139b748402139b7402139b26d740f92139b744c02135768402139b728402139b7402139b774a802139b7ea684021350828ea40213508ea402135708,0x384021e86b5084021e835eb08684021095728402109574021095774a8021095734d3840210950848384021095082838402109508384021095708384d6d0210950838e0d40209574021da09574021095eb734d38402135083b384021095083820d402109508384e9021095084021da3095084021e809574069f9135724d402135724d4069213508402135073f7406be69213508684069213508284069213508406921357084a806921350824d384021350838e0d406923508406921da350840692135eb08406921e8574069210957484a0213574a0f921357684a021357284a0213574a02135774aa802135748384a021350828384a0213508384a021357084a021da3574a02135eb74a021e8564a02109564a069213574021e43f3574021153f35740cc1cb3574021353f357401d21cb3570fe402135744d421cb357407be1356407be2135740a0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1540) (nx := stop_x_6) (dH stop_P 1165 2119 [0xe0a4b7f0a0a4a3f4b7f0a34431e0cfe1e1eb4b5febdd3abf3e0cfe0a0a4b7f0ad0e0a11459f3aaf34431e6addd3a9f113e6a1e0aeb1ebeb4aaf3a7f0b0b880e0a1e734431e0b11debeb38ff0e0b0cfe0cfed43431e0cfe11eb4a8febd4a9f3a6f3e0cfed0e0a4a1f0a6a6a0a0a0034431e6ad4a8fd38ff110e6a9a9ad4ebeb31e9adebebd0e1ebeb3a5f3e9aeb0e0a9a9a4a3f0aeb0e0add81a4a2f81dd4a4a418d21deb180d00197fe0e0a4a1f0e10add315f2e0ad330031e0b117a0000fe3e0b12ee17fe1e51e06bfe6bfe55355440e50e6bfe0e5dd55498f0551e6bfe1e53e00b0b00300440e01e0b497f0b0e52e00e0b0eda5e01e0cfe3e53e03e0cfebe51e3c00496f50e0553a3f3e3c001e56a6a00300440e0492faaaad0e5d51e00e6adada0eaa00491f002b4e01e2b0553a3f003e2b2e505515fe15fed0e5d0e5355440e50e15fe0e5ca51e15fe5e01e3afe1e5000e503e3afe7e5334e51e3c00496f50e0551dfe3e3c1e56bfe6bfe55355440e50e6bfe0e5dd55d0551e6bfe1e53e00e0b7e00e0bd0b0e52e01e0b000e0cfe3e01e0cfe3e53e03e0cfe9e51e3c000a0a055dcfe3e3c11ee14fe100d1e01e4b00300440e01e4bdd00d51e01e4b001e50e6a7e00e6ad6a2e50e01e6a3e02e9a4e51e0d00553e9a5e01e2b055dcfe003e2b3a34d5c04a4a00d5c0311f48bfba0000fe0d05cd48cf310f3a5c00100a1b00,0xe07710e00e6a5e02e188004e6a1e2a3e00b3e2a3322012e02e2a0e16e2a2e1000e7d04e12e03b3f6a6a2e033220d770e01e05fe6e02e1077104e120e01e23e02e1772e01e22e05e10012e06e10e01e7a0011e71e23e97e0bfe4e7f4d6f000b0b497f00b00163f163f0e21e0b00b0b004d5f5c004b3f02003d97fe97fed4e9f4e6f4d4fd3b2f0e0b00d330030e0b3c3c0e0b20023e0b0a0d310169f24e5f0a5d5c3232231e5334e51e3c5e54e4f505523e3c3a0efe0efe4dcfd0dd1d3a0efe0efe4dbf4d8f991990a0ad0495f0d4a4a000e8a110e7d732cf2d9f3add3ad1d10a494f490f7732cf0e748ff733aaaaa1e4b4a4a0033e4bdd848ff8d5e93e4bd4b4b0168fd14cffebeb1e6a492f06a000e21e6a06aeb3004aff55328f00fe553d0aebeb114abf548df717733a3b1f4d3f3a5cdd0d363f10a53a11d10e90e1d2e11e9a3310e43e1d881993e9a9d0e37fe04cef363f111e048cf0e37fe491f037fe37fe3ee6fed100e6fe1e00a0a2b0e02b0e21e2bd0a0d307a0100166f9914ccf3c1e0700d1e79e9de6d00d3003d77d5e67efe7efe45cfebeb3aff15fe15fe4c0f4bef4bcf4b8f33d0e4d31e15feebebca3aff1e15fe0a0ad4b5fddd134431e3afeeb15fe1eeb3b0feb3e3afe4bff4bdfdebeb15e345bfdd3aef13ee34baf6e0a33e0a03ee445afdd3adf02ee401ee0a11d3acf34431e0b11debeb3a9f3e0bd97fe2,0xa7ad119b1e7ad7a11e9b6e7a3b9f9b9b0efe0efe22d5e211fbfb0e10011efb4e7a3b8ffbfb20fe20fe22d3e22e2a1508f503f2a3b7f0e84fe3e2a3322311deaea390f2e2a0e16e2a2e12a11502f1dea8e1d11ea7e15a5a10e2a3e1dd10e2a0eea3e1eaea145ef3b6f1e66feeaea34433223d2a2a390f111e05feea05fe4eaea32eaea3aaaa2aeaeaddd1eea1eaea3b5f3e11fe1e83fe0e10eea3442e1d2a2a105fe6e184fe4fff4fcf5a2a0b6224f6fd266fe4fdf4fbf4faf4f8f6a6226623a16afaaaa4f9f4f7f3a223444e1d11d2a1d116eabe1345e14f6f2a1d113ea1d8e15ecb01ee5a1dd15ecb1e5a07ee25eabde2a1dd15eab1e2a07ee22e1d7a134434e7a3b4f2a0ebffe0e23fe5e23e05e41e77e41e02e34e0ffe2e04e36e031e0ffe1e01ecb7e31e05e41e77e42e04772eab2e45e13e33e0ffe5e33e0110ffe0ffe06e31e05e21e0a1e71e2de905ee21e0a1e71e21e0a1e71e27e97e21e0114e52e1000e7556e10e07a7a6e51e25e93e23e024bfd4e03322011e01efe1efe2a2a00bee19fe5e020031e95fe5e02a00224afd1e077115e50e12e51000a1e14eff42fe1364f0e073e0249fd1e00e10e24e0770e01fe1e70e01fe002e01fe221e700248fd2e03322551e01efe1efe2a2a077113e01e7a7e73e7a77007711e95fe000e75595fe95fe054f1f74f0f776e00e2b49fe49fe004f0f4e04e2b5d500d4eef21fe,0xd173f30e45a1341100110d5d00e1773e01e1d000e43e1d771a1a1e72e1001e524efc0fe3e03221e50e01ec0fe5e02003aa4e52e00e71ee7fe24dfe7fe8e02e11edb04e1e8fe52df0521f4abab2d7a7a0525f0171f52cf089c2a4220d0c0fe52af0bac0fe4f8f422440e7fedaaaa1be7fe4f7f0016ef30e42a1e20e30e2d02d0e1525f004e1d11d1a1d11404e1d224e03e14e52e04e1d523f0521f440eab2d7a7a33016df33abab2d7a7a0d016cfd7a0e3abab0016bf32e42ad130033003d1d4110034e25efbd31efb2e33e49e2d1e29b5e17a00112121515fd0e1d111e0b9fed2e03300e20e51e0332a2a07a7adbb2113e05e7a23e55e05e7a510f0d1103a9bfbd8b4d1f8b8b0343f0dd8bbb7a7a08bdd8b004daf0a0342f3a3a1107a7a3dd50df0d4f6f3239fe3ad1d0e7a5539fe39fed1e1039fe39fe7]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 := dS 1764 [0x44d38402135083842136dd5740213b53f574838402e1d35084838402fc35083841a02135084856e40213508a3d402135738a3d4021350848a3d4021350838ac40213508402313f1357d83840f91350848386840213083840b021573840211c5738458013573845802135082838402b2d350828384029a350838402921350828ec4021350838408b2135084838402137083840f9213708384021c5d3508388c402135083820d4a82135083840213516d0838451d013573b9938402150828993842135089938421357083840213511d0862d3840213508283842136b508384e90215aa0838684e9213508384e9a821350838402135f1d0838e0d40f9235083894d402357484021da37d84021da3508c0d4021357284021da37994021da35084021da36b50848384021da308c0d384021350828384021da30838e0d402da350817d6840213717d402137740e4d135640e4d2135740b03f213574840213eb740f9213eb72840213eb74a80213eb7483840213eb08283840213eb08d893d4021350893d40213779993d4021350893d402136b508403fd21357684021e857284021e8574021e85774a8021e857384021e8507d0848384021e850890d38401e85738401e8e5d5728384021e8508384021e857083821d4021e850838e0d402e8574021e8da574021e85eb7384021e85aa083840213507d0890d3840135799384021e8508,0x62d9840213508402fcd135798402fcd13508984022a16b5084f802136b50840213463f5719d180235662d40261d15702d4016b5621d40216b572819d402135082840261d16b508402135dd5740219a36b5084a80261d16b50831e40213574f8e9021350840be2f21357682f40213574e90210c3508458e901357402132dd5728684e921374e90219a35085b4e90213508984e902137083ed402135762d4e902157984e90216b5086bd40215608d402131972808d40213708d180213579840213f1d740213f1d1972840213f1d74a80213f1d71802135f1d7d72f4021357ace0d40213508402813f1357e0d4029213508572f4021357884023e21350840c03f21357484c6d01357284c6d02135084c6da8021350875e402135775e4c6d0213508402135c63f748d2fc6d021350838485d021350866e40213573840cc135738432d021350847d40213573847d402135083822d42135738401d2135738401d0213508402114e35738402114e350844d38421357]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1540) (nx := stop_x_6) (dH stop_P 1335 1883 [0x33180f544f52cf0180f4fff0e2d543f52bf510f39fed4fef325539fe39fe17ff542f52af017ff4fdf1eaad00112e02e1556f553f4e0552f1e055aaaa9a9a2eaa555f1e5491f5e05e25e51e2d00d3e01e2055d05ee25e51e25e53e2d5055348f051dfe1dfe7e28e52e10e0554e11e53e0252f17ef22e022550e05e50e15511550e1001e5251f17df17df2e022556e011d0e100102e117ef0a540f017ef4fcf1e217df0a53df017df4fbf1e2304a4a35a5a08011550febaaaaeb3baf1eaadeb2eaa54df0aeb0e0ad3442a1d2030ebd3442a1e10e0a4a4a0031e20e0ad7a345f07a00fe00fe3e24a4a114c1e4a8a3e11e4cd4a3e1d4c10e80e8a2e1baba18a8a11eba250feafe8a8a0eba332231eba111eeafe8aba3e1b28a8a3aaaa3e1b3e8a18a1e1b1ee9fe24ffe9fe2e4a8a2e4a2e11e7bba4e1548f53bfd17cf4a244a4a541f035a17bf544f540f01c5a32250dfd23d3536f330e10fe61fe61fe1e34a10fe53ff4a520f30e10fe2e32ecb7e9b1e7a546f0e32e7a179f179f1e34a7a53ef2e7afbfb0e7a2e32ecbeafe542f53df0eafe4faf322332e9fedaaaa0e9fe4f9fd176f8a8a433cbcb331e20e40e2d324e4a4e1d11d80e4ad1131b7e13411d4e150df81d1dd131b3d4e1d22538fdd175f4a442445a242bd4004a4a03035a3d3536f331e10fed1e34a10fe535f4a1e3520f31e10fe2e32ecb3e9bfb174f445a8a8a1e3,0x24a4a0e47efb4a9e4244d4a0e4ab1e1d330e4a2e19b1e18a8a5e30d3035a8a8a3e39b2e1d1e11e32e19b0e16e0202e34e9b7e3020084fe003007a00d561f07b0300229fe50af0a889c9c2a39fe1139fe3bdf256fd0e39fe4a4a00332001e39fe300332a2a2d30549f530fd500f039fe39fe11d1320a5ba551ef542fe509f30a0a24e52e10e511554e19b189f4a08010fe10fe1c2a3083a9b9b4c03a508f4d3f0e19b9b0e92e3d7e11e9b3e3533f011e32ecb111e41e1d5e154cf410e41e11efb2e42eab199565f991170e1d5e154bf4a11532f0110e91d7717c0e1507f0e10e3a4c7519f7714d1f7723a506f020066fe00aa300d55bf5ba5517f5bb55221fe505f0a0113a1b5516f54daf5523a504f3bcf3a4dcf1b03a503f7a0eaa3a4dbf1b5515f5aaaa3a502f33daaaa547f52ff004b16afd0a07b044fe501f023afe0188f566f0e04d4004a4a03035a0e90e3d1e34a004a0e30e1a524f0e8a331e9b0e32ecb187f31ecbfb0d186f16a33185f550f564f9ad4b002054ff1b442ad55af0ba44abab22330184fbad390183f4a1e42a182f4dd00563f4181f0e04dd4a00204a4a035a4ccf3e2557f002545f32252ef022511f7722e64eda881e739fe3bbf255f180f7a7a1e1d391f304a560f8808011d39fe39fed39fe34cf254fdd1e39fe4a4a00332201115fe00caca2a2a200253f17ff551f0ad22d391f11344101b0d1300,0x4dc0fec0fe05fe322330dd7e4a00304e7b5e0566f0552a004a4a0261fd2006a0326a2a3d8aba00eba0e0baba0260fd4e0332203edb0eb5fe2a2a04a0a589f33020030e4a4e022002e39e73e302e7ae36e71e30223002a3d5e0565f5e0114a7e725ffd4a0013e01e91e4a02003de7564f0e72a00225efd1e725df18af6e0592f72e0d1588f0225a5a300d34400332a590f00d05e725cfd000e1b4e8a222e72e8a2a2a01a1a1e0441e1a25bfd2a2a5e758cfd8a8a032ad0035e89e92a00325af0e3d6e3a1e0308a2e72e8a2a2a01e4a03fe03fe006e10e033259f58af3e01172e0331e11e1cd1101ee311e3220e11e1c43a3a2e1330a0a6c6c4e31e4a006c6cd0e4a1e33e4a0e3550e01e52e33e7c6fe587f26e0d56e0563f0e72e4a07700d8fe586fbe35e1c143a4dd562f31c1cbe30e00e0b5e00e0b1e3c2e01e0b7715e51e3c5e50e75113e3c585f51554e00b0b5e00e0b3c3c2e01e0b00103010019e51e3c000e75513e3c2e071e00b0b000e41e03e0b05d717709077001000b0b3e00e0b552e01e0b773c3c3e03e0cfe7e73e0cfe771e0dba3e42a1e1d2e10e314e42efb5e43000e3d1e34a004a0e30e1a526f0e8a1e9b2e32ecb00d302e35a1332e9b569f2e3d332000e10e2525f1e32e9b5e3d4403525f3cbcb44fbfb1e4d449440e9440053bf1e400fbfb40eab3000e4d1e40053af0e400fbfb3e4ab0e0d4a3e42a7e4a,0xba44abab7e42259ef005eccebeb458df4a4a025e4259ef0e4abdd442445a34a039e41e53e03e49e9c159bf3a15e9c0cee27e9c445e2441e1a59df1eba8a8a59cf6e43eba4d9e48a59af8a597f3306ee405ee8d0efb599f0e8a1e42e5a1efb1e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 := dS 1683 [0x2f2135769da802135702d4a80135721d4a802135084021f43f357d8394a80135084a8021ca574a80211b57459a8021350840ae2f213577ba802135710d4a80213508402223f13574a82137aa74a8263d13570891d4a821377484a8213774a8ba21357080a4213560a4213577394a802137084a80ba2137080a4021360a4a8021374a808b2135080a4021357684a80ba21308472ea801357409c21b7d3508404fd213574021b7d3774a804fd213508684021b7d374a2fa80213578c42135778c40213778c40ee2f2135088c4021633f35088c68402137284a8ba213508288c421357284a82b2d13508284a8213774a802921350820d4f8021350848e4021357409e2f2135720d4d6d0215720d40219a3508180e2e2135700d4021516d7402105e516d7180213516d72840217ad350818027ad35698451d01357451d013519728451d01357451da8013571851d013563b9998402150899984022a1508994f80213508e6e402135798e6e4021350840213f53f5799986840213089940210c350899458013579940219a3508995b40213508999840213708994a821377999820d4021508994021516d740213d8d1972840213d8d7180213d8d57c6e40213511d08984021311d79840213511d084021311d197284021311d74a8021311d7180213511d72840218ce350862da8e40215762d1802135762d4021e23f350818021335e57,0x4021fc3570841a2135775b40f921370840f9263d1370867e40213774021bad377ac40213774840f91377d85b40213508d89840213708d8408b1357d840f913775b409c21350898409c213708d83940135708402171d357402171d3570839402171d3508394021357de0896e402135708f8d4021377bdd40213774021ca577394021ca570840211b5773940211b5708459021357087b0213577397b02135708e0e4021357e0e40213570877e402137740213710e710d40213570868421371974868421377684ba2135708458135764582135772839402137082840ba21370828402b2d1370840219a3772840219a3708402921377285b40213508289840213708284025c1370840219a357084a80cc135740d2e2135751e402135740eed213574a803c213508482f402135760da8021357492ea80213508a9da80213574d6da8213574a88ae21357408e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1540) (nx := stop_x_6) (dH stop_P 1440 1827 [0xa0e12e018df20026bfd0e14e037fe37fe0055b0fe18cf1e037fe550e0ccfeccfe55701efa14a4435aff00fe54ef30e6cebeb5a8f0e6c7e3224a4a1e32e6c20021e308e33e03fe3e03e300333e9b4e31e06e1a03eb2a36a226a6a25aef7a0e1c8e31e1c3a3a1346a4ce11e32e70e53e30e8009e32e1c2e00e1c02ee36e1c46a413a3a5a7f356bf31c1cbe3ba05fe6a5b0f3223327e301ee1c1d3a11e3221e31e3a0aee2334a4aebeb6e31a1a0e4a00d004a1e6c0e32ecb2e01e4a0e33e01e03fecbcb7e31e01eba269f5adf2e0330d0e01eba32a2a9e04a03001e7b268f5acf2a00ae33ad3ad2e356af1e301ee1c0bee32a108acc4cc445a15a5f248a23300a5a4f32208a0ecc8a3e4338a8a4e42ecc1e8a3e428a44abab2e06e42e53e04e43590f2a3d8a2208a8a0e04e7267fd1e00e8a114e7108a02a315a3f3220d3442a0e8a9a9a0550f4a0e52e0550f055266f18bf2e8a550e0ccfeccfecc35a5ad58cf08a4e70e5265fd1e030e51e5a0e04e1551e03e15e01155264f5a6f1e01150e01e144118e45e9cd1133a11ce40e05a2f0e41b442a330a0a3e4d1e400ccccd54ff4ab041b442a0e42e0400e4552e02e4001e5263f5a1f26e0d56e054ff0dbdb00262f5a0f5e42d5e45e9c133a3dd568fce405fe6a42201a1a3a3a3e40e9c4eab1e85e43e9c3a3a458ef567f04ee41e9c1336a1e40ba2a44009e45e9c0e3a6a311ce4,0xfd7e0a33220ddb05edb332a2a0119e02e188d005d0f1e05e2b2cfe0e0554e15e02e1881e02e4b6e02e1055104e10e8ababa7b7b0e18a2e4a2e11e7bba4e10dbdb4e033dbdb00d3e04e2b1e01e4dbdb001e2b5e01e2b1edb1e05e2b6e02e11edb04e12e4a8a4a597f4a4a0e7b440e4a0e2b6a6a4a3e2b3e7b8a8a46a8a8a16a6a2b2b5e01e2b1e7b3e05e2b34192f5e4a8a2e4a2e11e7bba4e18e02e11edb04e15c6f102001d4e01e1338830e07e15c5f113442e11e1bfe02fe6e1d104a06a6a2b2b5e05e7a1e05e2b3e037fe37fe04a1e53e0551e191f276f191f0e37fe5c9f190f2e00e10e0110e5d1e12e01e0a275f18ff1e037fe550e0ccfeccfe37fe37fe5cff18ef0e03e1004a6e511d0e14a4a001274f0e1d1d5515e0d110d55010d6e0100d00a3e5d0010a0273fd3e0555c4f3a8a0d0aaaa3ad37fe37fe5c3f0a03a8a008a2e7d7d9e98a003a272fd3add6e3a1e0d0d0d772e03a0d1e04d0f03c0f2e00a00a0770a00271fdd00a000a8e05510e00a0a000a0a000aae0114cff0553bff0a000a270fdd0018e033220d886e022a2a0103a28e04a03001e7b26ffd5a0031a005a5a30e01e7a004a4a0033e25b4f5b5f0e07a7a1dfe3e21e00eaad3e0491f000eaa003bef3eaa5b4f0e07a7a1e1d1e01e102ee02e102a2a104e12e00a1e01e0a026efd1e01e0a4e04cef00357f7726df2e3aaaaa74e02d44fe31e026cf4e3,0xafe3a0e0aaaaa550a0a1e51e00e0abafe197f6e5d3010fe10fe32a9a220803c9f5f0f5e510fe2e7284fd2e0991e785e55f0f50e01e50283f196f5e5d34355332a34195f5f6f10fe5f0f9aaaaa049bf0d4a4a003aaaa551e58fed4e58fe110258fe58fe2a22a2282f3add3aaaaa03aaadaaaa5edf5ecf55d5ebf3a58feaaaa8a03a5eaf3a58feaaaa8a03a11fe0055aaaa49bf03eaa0e5d3e0d04fe1104fe04feaaaad2eaa04fe0ad0e0a8aba3e8a28a8a3aaaa3e1b3e8a18a1e1b1eecfe281fecfeecfed8a8a0eaa0ecfe5e9f5e02003aa4e52e00e71eebfe280febfeebfed000eaa8aebfe5e8f5c6f10a03a5dff02fe43432323aaaa3efc0e15dff15c5ffcfc3e11fe1e85fe3ad2d0eaadd3a5e7ad0e9a000e37a0e47e7a4b4b3e9a3a300a8a03304fe04fe1104fe04fe1e9ad0e0a9a9a04fe04fed0a004e9a3e5d1e0551e9a3a4b00a8a0e0111e51e15d0f3e05e3f52e0d9fe2e3a3ccf3e70e10e0103a25e0f90a6e01e90e0ad0e1004a2e73ccf1e0a2e711d0e91e14a4a00127ef0e1d2e3a90a0a3e53ccf550a0a4e511d1e51e0a27df3e3a8a03ad0eaa3a25dbf0d3aa37fe1eeb0eaad4eeb3c1f1eaad3aaaaa2e5d55aa0e51e7386f770e5727cf0e3ad0ba06a05fe9a20e9a08a03ad22eb10e9a0aebeb26a0111fe3a8e04a031e7b00279fd2a0030e02e7b6e0a0e02231e73e00e7b0278fd2a0020e04c4c4a4a1e8a0277,0xe04fed04fe04fe20b0111fe3a2e0d1e51e01e5d0288fd53a1b5d5aaaa3ad50a53a5e7287f3a55aaaa0e74e50a0a3e51155d5d551eaa3e7d]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 := dS 1705 [0xe402135708401d21357720e40213573b5b402135085b402135aa085b29d4023574068d213570bd5b402135085b40210dd3508402cfd15775b402cfd157084021efd5775b4021efd57084068d2135708b6d02135775bb6d0213570890e4021357080bd98402137089840210dd370840252d13779840252d1379840252d13708984022a177984022a13708984021db779840213db708406a2137798406a2137084f8021377984f80213708985a0213773b984021370898402137aa0840252d135740252d1357084022a15774021db577406a21357084f8021357085a021357791d5b40235745cd2135775b4023719740263d37197403c2137735d4213719744c2137644c213719744c02137760d02137197984023719744c21357760d02135772bd40213572bd402135708e2d402135708ec402135708a9d021357700d5b40235740213c53f57402130de774021300e7769d021357740261d157aa0807e4021357f6e402137740213755e702d401357721d421357798408b213508408b25c1350896e408b21350840103f8b2135089ed408b2135086408b213508408b21b8d35081808b213575b408b213508408b263d1350898408b213708485b402137084840263d1370848408b137748402e1d137084021fc377484021fc370841a0213774841a2137748440d21377485b40213508489840213708484025c1370848408b1357,0x28b6e402135082840261d104d50809d402104d572840217ce3508284088d135728432d2135728a6e40213508286842b2d135082868402b2d130817d402b2d35728402184e5728402194e572840e4d13572844c2135728cb2f0213573b40219a350840219a35aa0891d4029a3574840219a3508d840219a3508409c219a3508409cd213576840219a3728409cd213508286840219a3082886d0213572886d0219a350840219acad3508e8d40219a350840219a304d50809d40219a350885e4029a3572845cd21357984029213508402925c135084840291357d84029135740ba29135786e402921350840ff2f2921350868402921376840292135084bb0292135082840ba29135082886e40213508286840292130840292b2d135084029219a3508b9402b2d13508b940219a3508284021a8d35082841a21357402174e35740215ad3570840214ad3570840cc13577432d213577a0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 1540) (nx := stop_x_6) (dH stop_P 1539 1719 [0xbfe1eaa4e0aaaa37fe0553c3f552f000a003c2f0028ffd199f00aa00600aaaa0e031e5d1e0553eaa3e0553eaa02e0a3e00eaa0037fe1e55e055199f00aa28efd3e02003aa4e53e0551e11fe1e1ffe1e0a45ff3d2f9a9a0e0a330031e9ad88614f113e9a0e0aebebdc615f0a0a3d1fdc00614f04fe04fe0e0aebeb8aba1e8a28a8a3aaaa3e1b1e8a18a1b1b1e11fe9a9a02e7332e21e03e3a8a8a6e020e01e9a7e55e73e9a3e01e9a7e71e9a0332e02e9a5e7d00e71e9a3e02003aa4e52e00e71e11fe9a9a8a8a61bf30a61af4a4a619f8ad1e1b8a8a9a9a6a6a0e1b3e8a1e9a1e1b4a4a3e9a1e3111b1b1e9a8a0e0a9a9a1b1b8a0e0a002e1b1e9a553e0551e9a8a6a1e1b41e8ad3e9a1e8a4a0e8a3e9a7e1b8a6a2e8ad1e9a1e1b1e9a1e8a10e8a1b1b04fe1b5d5d0e04fe3add55d530e3a1b5611f33ad5504fe560ff23ad51efe5513a2a22a225533223fc603f3a5f9f1e3a1efe3a1c1c4433223a3a33ce3afc9e3a1b5d1e58fe23ad5d0e57a7a58fe58fe3aebeb04fedd0a3d0f3a1b03ad7a0eaa3cff3a58fe60af004fe4e71e3b28df3a3e03cefdcaa607faadaad001e04fe11aadaa4d6f04fe04fe1eaa3cdfd3a7a0606f2e04d5f77373f00aaaa770028cf0e3a3e00a0a028bf198f1e0d550e0198f198f3e03ccf7728af3a0e0d50e0d089c9c2a9a220dc03cbf1b03ad7aeb3cafdc04fe601f1e53e0289fd1e01e3b2e0,0x8feefe8aaaaaeefe3aaaa0eefe63ff5e02004aa4e52e00e71eedfe297fedfe0e0edfe4aaaa8aedfe63ef7a611f5fef9a009a9a003e2f3aea05fe2aeaea5a2eaea9aaaaa2aeaea610f60cf5fdf1eea1eaea3e1f3e11fe1e40feeaaaaa3a9aaaaadd3a58fe60ff3e0f3a58fe58fe7a7a00a8a03a3a11fe3eaad60df2eeb3dff296f19df1e3467f3def5eaa1eeb0a0a1638f635f019df62df33dd11dd466f3ddf1eaad0eaa634f0a632f0a62ff0e0ad04fedeb634f3311465f3dcf1eaad0a634f0eaa631f0a62ef0e0ad04fe60efaa04fe04fe60dfaaaa1e0a04fe04fe3dbf04fe3c6fd3c4f295f19cf3dafdd0a19cf62cf0a0aaaebeb3c5f0e0aaaaad3c4f0a0a294f19bf11dd0a0a19bf62bf3311464f3d8f1eaad2eaad0ad0eaa04d04fedeb4a4a8a0e0a1e6aebeb330030e6a58fe58fed8617f1ebeb2e0a463f3d7f3e6a02ebeb0a0a8a0a28a8a3aaaa9e1b3e8a0a0a1e1b5a8a8a2293fd5e020030a4e52e00e72a002dbfed7a618f0a0e04fe617f04fe04fe0a3d6f1e0aebeb5d9f0a43432323aaaa2a456f2a616f604f1e0a5d9f0a0a462f3d5f2a4e1afe3e14e52e1001e3552e02e13e0550eaa1e02eaa0e09aaaaa1e01e51e0aa0e50a1e52cfe461f501e53d4f53c2f291fd00aaaa1e51eaa3bfe001e51e0aa0037feaa0037fe6e5aaaa37fedd3e0aaaa37fed0553d4fd5e3bfe290fae3bfe5e0aaaa3e51e05561ff01e3,0x15a5a0e01e52a9fd3e04222e50e12a2a0e01e52a8fd555f3e078fe222e50e178fe78fe0e01e52a7fd3bfe0e02200221e01e56a6a3e00e55fe1e50e01e05fe05a5a44220d7a200303d662f2a34e10e02a0bdc22010fe2a2a1c1c2205225a5a30e100330033e2665f5ddf07a7a00fe3e20e1deb592f1eeb1e17eeb5ddf651f7a37a7a0663f3a0d1d5dcf1469f3e3f6a6a11fe5dcf5a2a2a5a1e55fe650f2a2a64ff111e05fe6aaa6a255fe033044005a32a45a3f3d2006a0ba26a2a45a3588f4d7a55fe6a492f00dd5e00e1000e31e03e6a55ba5d561df55221fedd1e5628f531e53e02a6fd1e0d01efa3e0d5e510fe10fe3e02a5fd01eba0e0baba1e0ba5224e520252655f5dbfd328f2a4f3eeffe55ba5651f321fed55652f20e7d11003e72a3f8e3a07755ba5d55b7f5505570e0effe5dbf800ba06a05feaa49fe0dd0e57a7a49fe49fe5d5249fe49fe55d21fe7ad1efe374f49fe05fe6aaa3222e01e52a1fd5e529e020035e53e72a00229dfd2003aaaa30a11fe3ad20030a0a23011fe3ad5e0645f00362af4e53e0552a00329cfd3e0629f0e53e05529bfd040020a0a3a11fe1e0644f4e71e529afd3e5299fd1e02e8a222e52e8a2a2a00d3442a9a2d7a7a041e09dd30033442a003e77e7a112e7a003300355223e7a36cf07a7a322d3e2d8a442a0e8a9a9a0e0d30300335a8aba28a8a3aaaabe1b3e8a18a1e1b1eeefe29,0xd06a05fe422440dd3002adfd00d0044670f52e02a2a05fe6ad3222e01e52acfd001ebad00330661f1e50e035a5a0e01e52abfd4e01eba652f49fe20e49fedd1d1e0660f6a6e01e52aafd2e033222e50e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 := dS 1705 [0x21351908d84580135745809c135739458013574580ba135727d45802135084c4d58021350868458013197684c4d580135084580b01564580b01357458011c564580131c5745828d01357458010c357684580213190848684580137684580ba135084580b021574580211c5745828d02135084580210c3508684097d13197428d097d13574097d10c3572840215ad35082840214ad35082840cc135728495d2135728a0e402135082822d421357284022a157284021db5728406a213508285a021357282bd402135082847ae213572835d4213572860d02135728e2d402135082840252d1350828492e021350828a9d02135728d52f40213508fde4021357eee40213572869d0213572840261d15aa082802d4013572821d4213572821d4021350828421cce35765e4021357402a3e135728402a3e13508284021fc350828440d2135728d8394013508284021ca5728394021ca5082840211b57283940211b508284590213508287b02135728397b021350883d402135783d394021350882d40213573982d402135082882d402135082810d40213508bde4021357402fd2135728402fd213508283b684213728684ba2135082845813562845821357280a4213572839684021308286840ba21308280a4021372840b021572840211c572840210c35082845801357284580213508e8d4021cad57284021d23f350828401d21357,0x684021fc3748684021fc3086841a02137682ed402137684021bad37ac68402137d898684021308d86840f913768409c2131908d839684013508f8d68402137684021ca576840211b57684590213508687b0213574ed4021357684021310e710d68402135084023ad1357684023ad1350840b02151976840b021197486840b02176840b0ba2150840211c51976840211c197486840211c76840ba211c50840b0211c574868428d0213083b40210c350840210c35aa084840210c3508d840210c3508409c210c3508401ad21357486840210c30868401ad213508687ed02135740b0210c5740b0210c350840210c1c5740210c31c5083b458013574580135aa791d458013574580135197b3d4580135700d4580135745801314d57458061d135758e45801357fad458013574580134dd57462e580135771e4580135727d4580135745801c43f3574c4d580135791d45802135084580]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 1540) (nx := stop_x_6) (dH stop_P 1656 2340 [0x599fbaba8a8ababa675f2ecb11e6a8aba599f8a8ababa410e6a00baba6a6a3e01e6a006a6a0023e00e6a1e50e01e6abad3002eba1e6a1eba8a8a4a4a5e6a108a8a05fe6aaad226e00a0a02bcfd0e50e01a7fbaba410fe69efbaba18a8a11eba2bbff1fe8a8a0eba332231eba112ef1fe0f1fe6a5f26a1f69af2001e52baff0fe3e03221e50e02ef0febaf0fe6a4f20699f0686f0a0d12201685f5dff102fe02fe1e55fefc5dff34431e55fe1e02fe111e05fea3fedd6a269ff696f2552b9fd49bf3e00e49fe2e50e12a2a0dd0ddaa49fed49fe49fe698f49fe49fe2b8fdd49fe2004a4a00349fe49fe551e49fe1000a22a2a2dddddd02d0a0ba0657f7a7a0e6a001e7a003000e43e7a21e50e02e7a300330035e7a684f5def7a7a2b2b5e6a5def304a551a4f1a4f2b7f1a4f00694f5ce01a3f68bf5cff0d0e0a3e1004a0e0a4a4a004ad11d0e14a4a0012b6f0e1d1d1d1992e066ef110d0d010d08e511d1e12b5fdd5515e5002b4fd007e566df112e510d0e03a8a0d3a3ad5c4f113a655f0d5c3f002b3fd5e066cf0664f0653f770e03a0d0e0baba1e03eba2b2fd0031100eba3e0335a5a6e011552b1fd3e04112e50e12a2a00a005fe6ad4b224b4b2000e95e0114d8f77500394f2b0fdd0013e0d110e0d77010d009955394f755654f7705b7f770552affd00673f003550e05a5a05fe6a6a222e01e52aefd4e0662f0e54400,0x4a0010e03e1004a0a0a9e91e0a2e711d1e90e14a4a0012c7f0e1d6e3a8e4a004a4a004a4ade74a4a004a4a0012c6fd2e10e90a4e1004a3e90e7110e2cd8e1004a2e12e90e7112c77d1e17c1e1d110d0d6bef2cfe5002c5f3a6bdf1e03ccf000e5b110011d00103a3a6bcf6bbf2c0d05e0f80ad1d070e0a7711d0a4e95e4c0a0a771137e72c4f6e3a1e0a2e711d52e91e0a2e71143e92c3f6e3a0a177d777a7a74fe74fe3a711d7274fe74fe77d3a3a112cfe2cfe007e12cfe004e11e74fe000a4e1000e4a1e74fe1e911d8e1000e4a7e7a3e92a1e11c1e1d1105fe6ad3223320a05fe6ad3222e01e52c2fd000eba1a1a00330667f1e50e032a2a00ba2e51eba02c1fd4e06a05fe2441e04a04a4a02c0fd3e0d55e0666f50e0baba18a8a11eba2bffd8a8a32235eba0e15a5a2001e52befd2e033222e50e12a2a03e6f04fe65ef7a61df7a7a00a0a5d9f146af3e5f6a6a0a5d9f34431e55fe65df2a2a393f111e05fe0111e511000e30e0112bdfd3e51e1001e56a6a3e00e55fe1e50e01e05fe3e4f65cfdc628fdcdc0ebeb118a8a10eba18a8a1baba6a6a8a8a1eba1e55fe1eba111e05fe2001e56a6a1e0220e01e6ad550e81e01e6a1e01e56a6a5e00e6a1e5004e6a001e56a6a3e00e55fe1e50e01e05fe6abf4a6aaf0e1b6a9fbad4a8a8a4aba59af6a6a1eba8a8a0eba0e4676f31e6a4a4a1e6a2ebadbaba6a6a18a8a1ba,0xe2a0eeaae1d1711d1e90e0113005a1e131e1d1130030244005a3d2e1002e4a0e711d14e92a1e141e1d112004a4a000e4a2a4d2e4a004a694f4e00a04a4a02ddfd1e02c112e05d5fd00e5b0010d06e4a004a04a2e05e74a4a004a4a02dcfd5e12e04a4a2e01772e2c4e04e13e05e3f00700d10d1e17c3e106e12e4a112e8ad7717c0e1d0e10e010e02e72c2c0a0e0d1e00e2cd00993e72e2c3e0110e0116e7d1e17c3e12e4a12e4a2c2c4a4a5e8a6e4f7d4add4a74e2c74a4a1e72e3a2d8f3a3e4a2c118e3a5e01e76e2f0e72d7fd3e02c114e77c7c00dd0e05b0e00a1e01002c0d0091e05b3e03e76e1f6e3a2d6f3a0e4a4e71e4a0e7114a3e72d5fd4a771693f772c2c71e2c1001e72c2c8e3a11dd171e1d5e1d4a11d01e16d3f0012c2c7c0e1d4e11e70e18e70e17d1e17c3e1692f5e2f0e2c70a0a2c2c6d1f02c4a4a000e2c6d0f002c10e2cd3e2c17701770700d050e2cfe5d4f1d3a5e01e710fe0e72cdfd1e00e4c114e7990e7104c03e4a0e7114a4abe740e72ccfd4a770e10e471e1d5e1d4a11d01e1d0012c2c0e9117c0e1d1e12c2cd02c4a4a000e4c68bf5e0f0d01e2c70e12290e2cd3e2c0e3a4c76b9f33ad770a2cfe113a110e0d3e16ccf02e15e3f002cfe1e103a6cbf6c8f5e2f74fe6bff0e0ad1e0a7e92e0114a2e76bdf1e0a711d5e71e12c9f0e1d2e3a4a002e3a2e0a01004ace0114aae74a4a0012c8fd,0x1e8bfe1d14e7f9e1aa1d3a6c6c0771177002e4f4e3a81e02e3f3a0e14e06c0f74e01170ff2e2cfe1d7e1552e74e5f772e2f6e3a117711365f7d4a30e4ad0050e02e1f1aaf82e00e82e04a4a1e01a9f344a10fe70cf44c4c112e02e12cfe4e04a4a114c1e4a8a3e11e4cd4a3e16d5f4c10e80e8a2e100e1773e01e1d000e43e16d4f77881e72e1686f103a0efe20fe6d3f5c352f1108fe11685f7e15a5a10e2a3e16d2f08fe12e08fefc4e174fe74fed74fe1e1d5e10a113310e42e13311e74fe15fe15fe003e10e2cfe004b4b1e0336d1f2cfe2e0dada3a346d0f7a04a4a09a0e2b4a4a0038e7a80e7a09a9a0e4bd3e7a103a3a708f706f36bff7a5e13e03fe3e05ecb7e30e1d005e16ccf6bef3e00e1002e0f3a97fe06fcf06bdf77883e72e3a0e12e0103a6bcf830d044e04e11e53e0abab7e40e1d001e10e0111e00e1002dff3a80e01a1a1e70e12e0103a36bbf1a40d02e0a010033e7ce0111e4c3e8a0032defd2a0013a97fe74fe0e105a5a3d4b224b4b2d7a2004a00e4a2a3d0a2a0bd4b224b4b210fe2a2a3d82205225a5a3d0e1004a4a0033e207a7a322d3e26fdf3a3a6fcf7a1e103a6fbf6f8f6b9f7a37a7a011d11ea7e15a5a10e2a3e16c4f6b8f1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 := dS 1725 [0x1357477d021357082f40f9213508477d0f92135085a2f0f9213574840f9e1d13508ac402413f13508ac4021433f350848ac401357d84f80213508d8403c1357d8401bad357d8ac4013574f809c21350844c09c213508d840113d3577c4021357d83940113d35087c394021350839402154e350846ae02135745e2f021357d8394013506d08d8bdd4013574b2e0213574021ca13d574021ca506d7402113d1b5740211b506d7d8459013577a4021367a459021377a459021350883d459021350840213d96402135d974590213d9745902135d9084a2e590213508d839459013508397a402137397a4590213083940213d9739402135d908394590213d90845902113d35084590213506d08459021ca574590211b5736d4021357d83940e3d1350836d394021350840e3d2113d350840e3d21ca5740e3d211b574590e3d2135087b02113d3577b0213506d77b021ca567b0211b567b590213577b0e3d21357452e02135744ae02135710d180235610d4026fd135084021357dd710d4021357dd0810d4025fd15710d4021dad574ee40213576840cc135768406a2137684f80213768403c213768403c21319086844c021376860d021319740eed2131976840eed213768403c2135086860d02135768a9d021357684021300e7684d6d21357582f40213576869d021357684021355e702d684013574021833f3574868402e1d1308,0x1ee402135700d4095d2157bee402135743ae0213573b4d6d021574021356de70ee402135744e2f0213579ee4021357402135a63f7402135f63f722d40261d1574bd2f02135746cd02135702d4015aa621d40215aa765e21d40213508402135863f7efe21d402135087ee4021357484f80213508485a0213574860d02135748ec402135084870e40213508f8d402e1d35748403c135748db2f02135791d402fc357467d02135748467d02135084855d0213574855d021fc350895e402fc35748409be13579841a021350841a025c1350856e41a02135084cd2f1a021350841a02e1d1350841a021fc350881d402e1d1350881d4021fc350881d41a2135748402b23f35748402f6d357484021f6d350848eb2f021357984040d2135084040d25c135084860e402135084040d2e1d135084040d21fc3508b9402e1d13508b94021fc3508b9440d21357484021a8d350835d40f921350844c0f921350860d0f92]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 1540) (nx := stop_x_6) (dH stop_P 1812 2066 [0x16a5f5e9f15ecb1e5a07ee25eabde2a16a4f5e8f15eab1e2a07ee21adf6cfe226cfe6cfed1d69ffddd1344334e6cfe220e27fe5e21d5eaf134431e2131f131f1ebffe131f131f9e20a0a5e5f0e100fe00fe2e0a5e5f330031e6a1e00fe113e6a005e4f1e0334e01e2b1e1dfe003e2b43435e98fe3a695f3a5d1f34432e98fe3a07ee6723f7a722f7a721f3471ff4323fe0e7a27a6e6d7ad7a4a4a71ef4e02e9a4e53e0553e9ad17a7a720f034e7ad1e34a7ad1e7a0e42e7a3e33e7ad1e4d007a336e7a3e400e56a6a3e00e6a1e5004e6a0e4a04c4c1e02e9fd000e4c1a1a00330703f05d5f4c00e81e032a2a03e18bfe3e9fd3e8f2e8fd3e0a04fe0a4a4a11deb11d3e8f112e7fd3eeb551fd0a001e11e0d3e7f2e6f1abf709f707f6c2f2cfe6c1f2cfe5500714f1abf0e1003e7f002e5fd1e03bfe003000e1d006e11e06e10e07e16c1f007e15d0f0e00e2cfe503fe56daf55d4f0e2cfe1001005e15a000e2a3e16f0f6d9f00e2a0e04e14c118a3e10e4c0e43e16eef4c10e80e8a4e1771e04b4b0e04400336edf3e72a2a004b4b0e74e04b4b0e04400336ecf3e72a2a0014e74b4b0e00a0a3e00e4b5e72e4b1177003e13000e43e16ebf771a1a1e74e14c4c004b4b0030e0332e05a5a4a4a4b4b4a2e8a4b4b4a4a0e4c440e4a0e4b0e8a1e4b2e4c6eaf4a2e4c5e4a440e4a3e4b0e4c6eaf4a1e4c4a4a3e8a4e4b43fe43fe1,0xe0e10e75fe2e16e75fe1e1d04e1d1e24e03e14e50e04e10efe20fe0efe0e7efe75cf4a75bf752f4a0e0efe20fe20fe1e10fe7efe1b2f1b2f3e7efe162fe62fe4a4ad5e06fe4a62fe62fe4a1b6f112e06fe1e34fe2effae34fe07ee0ad06fe1106fe06fe4a62fe62fe4a1b6f4e06fe112eef5e34feddd06fe16fe16fe751f756f751f134fe0efe20fed0dfe0dfed0d16fe111e0aa00daa0071fe9e0dfe6e0aaaa4e0dfe5e16fe2edfae16fe7e02003aa00d5e55e0555e16fe2ecf16fed0dfeaaaa0dfe0dfe0a751f34fe71fe0071fe04e0dfeaaaa2ebf5e16fe1d0750f16fe1d34fe743f0d74ef749f341b2f20fe10fe7efe1adf0efedd1d0e134fe34fe5e173ef4a11738fd1e1d134fe172df11e34fe72af4e134feaa73df737f1172df34fe729fddaa5aaaaddaa3e16fe5f7f00aa73cfdaaaa736f01eaadaa16fe00aa1e16fe728f0eaa16fe58fe002741f00aa73bf016fe727f116fe73af735faaaa016fe726fdd1d0058fe1d0e100110d1e0efe220efe0efed1d6a1fddd10e0efe334e0efe1e2d3e21e7efe20fe20fe2220fe20fed1d0d0d10e20fe334e20fe1e2d5e200e52eafd2e033221e51e06a6a2a2a0341aff5c8ad730f072ef0d725f2049fe0d1149fe01d00e8ad8a11e8a1e23ea0fe22a0fea0fe5e25e01e23e720e76e2d0223a223442e11e96fe1aef1e96fe11ddbe1344e12eabfe1169ff5eaf8e15ecb01ee5a,0xfed601fd0dc07a0117a00561f7b7b078af329fed88fe004b3f078bf2607fd0dc0e02030d8bfe8bfe022300d29fe344782f777f3dad3a6ccc779f0b227afe002f6fd5e5775f1e01e53e00b0b3e00e0b552e01e0b1e53e0dd3e0782f22552e020d02a0b2f5fd3220d2201e53e00b0b3e00e7afe552e01e2a11eb8a006fe002d3a3ad039fe011d0d0a64fe64fe9c9c2a77df22039fe0d3339fe02c2cd010220b20b1606f0dd3a00d78fed1efe04fed3e02f3fd1e5d002a0b0b220e00e5115500e5150551ae52e101150554e176ff1dfe711f55fcf55fbf0e1d0e3d4a4a0031e21e1dfe5e20e515500e5150551ae52e151151554e1349fe552d42fe1aa3553e02f2fd0e0a0e06e53eaf330d880803e51e28fe3e028fe28fe002e28fe0e20e0555e4a70ff503fe55d54e28fe5e02f1fd80e5881e510fe10fe04e53343553533405531e4a0e43fe1e8cfe0e43fe75fe76df4a3e8cfedd11ddddd34af2f0fddd0e0a4a4a003322bbbb55ca0e12a2a2341b9f4a8cfe8cfe1aef4ad760f75ef743f72ffd72cf0049fe23aaaaa8a058fe002742f3a3a72bf005f1f00221dfe1dfe0e016fe4e01e21e1dfe5e28e01e1bbbb55104e1341b8f4a0cfe0e4a5f0f4a0e28fe0e4a2e10fe761f0e4a1ecc0e6cd00fe0e0a5eef0e100fe00fe2e0a5eef4a4a0031e21e00fe5e24e4a2e14e43fe1e4ad8a4e1223e64fe3e25e64fe16a1f8a4e1d2275f,0x4400ae41e52e01e47700221e51e31e8533f2e02e32e00e1550e6a7e00e6a1e50e01e6a0061cf1e06edb1e2b1edb003e2b1a1a00331a1a001e9b4e31e00e1a4e0533f5e03e9a5e70e9a1e05d3f00e73e9a001e56a6a3e00e6a1e50e06e6a5e05e31edb5e31e5331e04e32e501ee31e52e00e505ee3be73e300795f4c4c1e4a40e8a1e4c1e4331e454cf0e4a3e1a0e0a8a8a13eba8a8a2eba1e6a1eba113e6a1e02b0e06e7b1e2b1e7b003e2b336e4d1e44a4a6abf61af4a05ee405ee8330efb8a446aaf619f3e454cf48a8a0e11efb1e40e8ababa44a4a3e02e9a4e53e03e9a0e8a7b7b46a6a006a6a3e00e6a1e5004e6a3f2f0a078ff781f88fe006fe02e2a0a0a604f2a3f1f0b0b3e2a1e7afe1178ef456f780f393f1e2a1e53e00b4e2a0e7afe552e01e2a3f0f0a078df77ff7a039fe00a078bf77cf2039fe2e0791f0b552e01e53e02f7fd2e02201e8c0e01e53e00b0b3e00e7afe552e01e2a6e10e0713f609f2233d00d330031e21e00fe5e20a078af77bf300b02e2a1712f608f2a3eff0b4e2a1e7afe11789f788f77af778f1e2a0b0b27afe7afe0b00dd550e01e52e00e1000e41e03e0b8bfe8bfe7b0d088fe00229]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 := dS 1127 [0x95d2105e5718095d2135722da8e40215722d18021357418d013561801d02135730e40215644d40215aa744d180213571802136dd579840cc135798432d0213508984095d21350833d98402a15798402a1aad5774d984022a1508984022a1a7d50833d9840135774d9840213508984021a7d35084022a1db57f0e406a2135080ed40213574f0d06a213508406a22a157406a21db573b4f802135084f802135aa0838e4f80213508d5e4f802135084f8021325e5084f9ef80213508d0d4021357d0d4f802135084f0df8021350898d0d402135084f8022a1574f8022a135084f8021db574f80213db5084f806a2135084d9d021357984d9d02135084042d22a1574042d21db574042d6a2135084f8042d2135085a022a1565a021db565a06a213575af80213575a042d21357562f40213578845cd0213508772f402135743d2f02135740cc135197672f403c21350837e4021357480d03c21350841cd02135735d403c21350841cd02135190849d4021357480d4c021350844c03c21350860d03c2135735d60d02135760d4c0213573bd4023563bd40235197438d021357e2d438d021350806ee2d40213508e2d4013e21350837de2d40213508ec40213526d08ec8840213508ec402c8135084078d21357ec4078d213508f5eec40213508ec40253e1350837dec4021350840803f21357afe402135746e2f021357402135d63f7,0x18025ad35636e485d02135081885d021357180f2e213573b485d0215718024ad356180cc135646e432d02135081832d02135740]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 1540) (nx := stop_x_6) (dH stop_P 1942 1455 [0x1e71e020e75e204fe04fed00e00fe0a40ef7a7aeb2e0a1e205ee5a1e0a1e25e5a05ee25e0ade2a1e0a5eab1e2a05ee21e10e0a334431e20e0a62cf7a406f476f7a7a403f5e20a0a62bf0e1478f405f2e0a62bf334431e2d2a2a403f7e20e0a4a4a4431e2476f2a2ad1e1477f404f7e23e515fe15fe80e516fe4e50e15fe2e5111e15fe00103010e15fe5e0bbbb5e00ebbcaca1e02ebb1e01153e70011e71eca0e76eca2e01e4a0e31e53e0cbcb7e30e503fe57a4f1dfe1e0716f5501e7a82e588550e43e7a23e51dfe2e7a0e52cfe53e02c2c51e70012e72233e72f9f4e3a0e52cfe7a4f1e1dfe07d570e1dfe107a2f3a00622f1e02f8fd0e04c4c004400332201dfe0e00e7a2a2a0621f3e7f3a3f003a2f02e52cfe50e00e1dfe0e07a7a6e53e2714f50e0553fef5e2002e26e01e2d5503e20061ff0020e0664e01e20553fef7e29e56e0553fdfce63e1003155d100d1e17e51e0dada9e67efe0e88fe0a0ad1e88fe4a4a00333e88fecaca3f5f3e15fe3fcf0adc15fe15fe79ef3f5f0d0344156fcaca0bfe0bfe15fe15fe3fbf15fe079df3f5fdbbbbdd3faf450f00d0a797f34ca799f5caca15fe15febb3f7fbb1004a4a0030ebbcaca3f6fd3f4f03afe3afe4ebb3f9fbbbb798f3f6f5d50ad34cacabbbb3f8fbb5796f3f6fd15fe15fe01e70011e71eca3e75eca111eba441e0a5e41eba3e43e05e41e7b04ee44e53e03e4,0xe31a1a0e4a001e6c7bef004a0e32ecb629f14307bdf0400235a11eb3040027bcf3a3a5a332e4a63cf37c1f2e30e10fe7c0f4a4a7b2f8a8a4a0e32ecb3e6c7a4a4a1e7a334a4a63bf7a7a7c2f5e34e7a0ecc7b1f8a8a4a0e32ecbd63af7bff7b0f8a35a15a5f248a2d639f59ef8a8a207aff8a35a4a4a330e4a637f359ff7e37c0f31e10fe7adf8a8a4a0e32ecb3e6c636f37bff7acf8a35a14224422eb3040027abf3a3a5a2e3226e41e24eccd31ecc4a4a634f4a444a4ad0ae37a7a6ccc0b27a7f00fe71cf633f1e7a17a0e87a7a337a0e47e7a00fe4e7a0a04fe7a9f0220e10e6c1e0a223e6c0e0a632f7a415f8a7a7a40af5e21e4a221e0a1ecc1e20e0a631f7a414f07a7a409f3e20a443d00fedd40400e4a00344337bbf304d00a5a4f4a4a4307baf33d0a589fd00fe7acf0770f00fe78fe78fe719f630f00fe40bf2fbfd78fe78fe100133d0e4d3322000fe40df00fe00fe0e7a2a2a2413f4b6f630f00fe40dfdd00fe7a7a3a9f3c4f40df00fe0a37af7a7a34427aef7aaf7a9f00fed7a6f00e00fedd0e0a62ff0e1dd47af412f2e0a62ff10e233459ef3d8840af5e2d00fe0add3344334430a0a62ef0e4a22479f411f2e0a62ef4a4a0031e2d55409f5e21e4a0033003410f7a7a0a04fed7a00e00fe03e70012e72233e72faf2e3a104fe7a8f77a7f700fe7723a7a5f8a8a1e0a1e22e8a88d0e11e8a40ff5e25e01e2,0x5e401ee9c16b5f64cf11e4221e41e9c0aee2007c9fba1e42a7c8f0e9c1144584f49c9c313fe13fe32e422d1e41e9cde40e3a13fe13fe32e4223a0e42e3a1142e3ade400e0a1a1a1e31e1a2fffd2a6e07e301ee1c16b4f64bf11e3221e31e1c0aee25e301ee1c71df6b3f64af5d8f2e3582f1e31e1c0aee3007c7f300e35a1c1c66ff649f33581f314412e322d1e31e1cde302e1c1e00e30e7a2e09e34e3a441333a2e3223a0e32e3a6b2f0e3a33a3a00ee34a4a40e3a1e40e3a1e2a0e4a223a6e2a3e41e3a6b1f3a40e3a57ef42e3a7e41330abf0abf3a5e40e23a3a7c5f3a3a8e9c2e4a001e01fe4a4a6b0f9e97004a2e7d701fe1e72a002e9c2fef0e01fed6e3a9c9c678f648f4457df457cf449c9c13315e41e9cde41e15e82e01131e81e12fdf0e1d12e2a000e30e4111e52e012a2a2e01e1552fcf7c3f000e40e51e5a3d1c1c113357af1579f331c1c7e3113fe13fe15e37e1c113fe13fe11e323a3e35e3a111e3578f12e3ade30e4a62af6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ (stop_d_7_6 ++ stop_d_7_7)) ++ (stop_d_7_8 ++ (stop_d_7_9 ++ stop_d_7_10))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))) (LevelN_append (LevelN_append stop_l_7_5 (LevelN_append stop_l_7_6 stop_l_7_7)) (LevelN_append stop_l_7_8 (LevelN_append stop_l_7_9 stop_l_7_10))))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 1597 = stop_d_7.length := by decide +kernel
def stop_d_8_0 := dS 1604 [0x135084b80f9213508684b80213508284b802135084b8021357084b8a802135084b802cb35779402136794021357402139b64021359b7ea402135798784021350891d7840213508784021351908784025c135082878421357287840213508784213577784a80213508387840213508784b802135084003d21357784003d21350881d40213574021356c7784021356c0801e4021357408a215678408a21574021895678402189577840f3d2135084fe40213574021fa357784021fa350898408021350891d4080213508408021351908408025c135084840801357d840801357684080213508284082135728408021350840821357740802135708408a80213508e0d4080213508384080213508408021cb3508408b80213508ab4021357ab4080213508b94021357b94080213508402135a9740802135a9084bb0213574bb08021350843d4080213508bc4021357bc40802135084021d5d357408021d5d35084a0d080213508784080135754d60213573b6021357602135aa7602115d357986021357602135197b3d60213576021314d5748602135760f921357d86021357609c21357396021357686021357286021357602135776a802135720d6021357996021357602136b576e90213573860213576021cb3577860213576080213576d3d02135760213525d7632e02135760213d4e576fbd021357689d021357601fd21357,0x38409c21350838684021350828384021350838402135708384a802135083820d4021350899384021350838402136b508384e9021350838e0d4023574021da357384021da350817d4021357402135eb738402135eb0893d40213574021e856384021e857384021e835084021095638402109573840213095084069213573840692135084a021356384a02135754d4021cb35083b4021cb35084021cb35aa084021cb15d35085fe4021357d7d4021357d7d4021cb3508402135273f740219ad35740219adcb3508fee4021cb35084021d43fcb3508484021cb350840f921cb3508d84021cb3508409c21cb350840c1d2135740c1d21cb3508284021cb35084a8021cb3508994021cb35084e9021cb350838402cb35753d02135653d021cb357484b802]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1597) (nx := stop_x_7) (dH stop_P 454 7480 [0x2aeadead333e2a22ff2e41e2a0cee40e3d3e301ee5adddd2e3d2e33e5ad0e3d8e38e5a2a0cee343435e61d7a134431e61dd13443662e2affe7a7a202f5e62afeae6d0e2d0e2d31e2d2a4e2d0e22a0e20e669fe0e2434322d0e2d0e21e438e211d7a134432a2e2d2e21dea13440e31e21e6ea7a7ad0fe5e62afede22a5a2a5adbbdbb5a2a2a5a9eaceadddead5a5a2a2a5a5aeadeabb2eac1f6facacfe2a1dff2e2a0e57fe1e2af5feeaea2adddeadddead3d5a2a2ad2ad2a5a5abbbb2ea2d6eaac1f6fac2e2a2ea2d0e2a5a2a5adcadca5a2a2a5a5ad2eacd5eacdddddd5a5a2a2a5a5acaddca1f6f3eacdddddddd5a5a1e2a5a5acaca2d2dcaca57fed1eac1edf2a1def2e2a0e56fe1e2ac2fe2acdfe2a2d2a2a2d0e2a32a36e65a5ad2a11e2a1e6d1ddd132a2a31e6d2a2ad0e6d31e2d2a9e2d20e2a0e2d0e2d0e2607ee21e2a2e2332a32a300ee65a5a2e2d7a7ad2a11e2a1e6d2e2d2d1ddd132a2a31e6d2a2ad1e204ee67e3de5a1dd15e32e2a332a2aae37e2a332a2a0bee32a332a2a07ee307ee5a1dd131e2a8e31e2a08ee30e2a2e1be2a3e61dd11e2a1e62e2a222a2a0e2d2e2ad2a8e22e2a222a2a8e252fe52fede2a43434e65a5ad2a11e2a1e61dd134433e6d2a2add0e2d0e2d31e2d49e2d20e2a0e28e62afe5e66e243434e65a5ad2a11e2a3e2d0e2d0e21e438e21e2ad2eadea134433e6ea2a2ad6603ee23e6,0xfed108fed08fed08fe114b27cf27bf27afc6feeab9fe1ea23ffea233fea114bea08fe08fefafe1f2f111e3f0e191fe191fe3dfe3dfe1108fe08fe91fe1eaea91fe3cfeb9fe1d3dd2a1d2add3161212161dddd08fe08feacacd08fe213f13efec6feea61212161ddddd6ad6ad6ad6a02fed02fed02fed02fed02fed02fe6adddd8fe256f247f246f245f23ef236f232f6aa8fe220f6a21df21cf02fe02fed1fe206f1f1f05fec4fe05fe1ddf05fef8fe05fe0e35fe1d9f02fe02fe05fe1d4f05fe1c7f05fe3efed8fe256f3d2ad2ad3d6a6a2d2d6a6add1e02fe1fefd3cfe247f246f05fe05fe2d2d05fe05fed8fe35fe256f2ad3ea2aea3ddddd2d9a9a2ea9a9add9add9ad9ad9afcfcaefeeafcfcddfcddfcddfcdfcdfcdfc9ac6fe3dfeeadeadd24ff24ef24dfead7feea231fea22afea9a21bfeafcfc205ff9fe2d11fe11fe2ea11fe11fe1f0f1eff11fe1e1f1e0f11fe1dcf11fe1daf11fe0e3efef7fefcfc11fe1d3feaea11fe1dd3e12b12b1d1bfe11bfed1bfed1bfe112bb9fe1247f246fddd244f23cf235f230f2b112bd4fe1bfe1bfeadfe3dfed13d2a12ad3161212161dd1e1bfe1faf135fedd2e165fe165fe3cfe3cfe1165fe165fe165fe165fe216121617e301ee5aeadead323bf6e33e5a04ee3d0e3dbe3d2e5aac2e5a2a7e32ad5e401ee2adddd2ad6e41e2a02ee4d0e2ad8e48e2a39e2ad0e2ad08ee406ee,0xae3d2e5aac2e5ad0e3dae35e2a2c0f02ee406ee2ad2e2ad2a29cf287fb0fe253f1e2a234f2e41e2a0cee41e3d0e2a01ee308ee5a1dafe269f13e3d3d4e31e5a0aee3434367e212b5f7a134431e629bf1bafe267f266f134431e6d5fe7a7a20cf07ee6d31e2d2a4e2d0e22a0e2d0e2d0e263fe0e21e42e23343431e27e62a2e2d7a7a2b4f7a134431e6d2e2d229af1284f265f264f134431e621ef7a7afdfe45fe07ee27e300ee5a1283f263f15e31e5a05ee433444e36e5a4433440e36afe0e32a332a2a06ee304ee2a1282f262f131e2a8e35e2a89fe03ee32a5a5a2a5a5ad0bd0b5a2a2a5a2eac2a9f6eac299f298f281f25ff25ef252f5a2a2a5a0b22cffefe0b1eacfcfeac1f3f2a1e6f2e2a0e5afe1e2af6fe2acefe3e5a1e2a5a5a0b0b2d2d0b0bac2a9facddaefeddd1fefd2a2a2d2d0e2a5a5a2a5a3e12a2a0e5a2a9f2eac2a4f5eac2e5a1e2a5a5a3c3c21213c3cacdac297f1280f25df25cf15a2a2a5a3c113c1eac213f1dddd1faf1e12e2a0e4afe1e2a212a2a216112a12a5a5a5e45e2ad0e2a8e4296fd9fe25bf251f5a6e41e2afbfe2a6e4ae5a2a2a5a5aae42e5a2a2a5a5a8e2a332a2a3e303ee2a332a2a8e33e5a295f27ef25af250f30e2a3e32e5a1e2a0dee32a32a35e62eac43eac2e2127df259f132a2a31e61eac5e652feae6d0e2d0e2d31e2d2a3e21e6d0e2d0e21e59fe1dd1d11d0e14b14b1dd08,0x1e72a3a672a763adc7fec7fe3a1b773a1fcfd3add6e3a7fa1e7d77cadd2a972e3bdc7fe3e74e3bdddfe6e70a0e7dc7fe730af309f3e72f4f72d8f5e3a1fbf2e3a0e0a3e1dbdb7b0a0a2e6bd5e6b2e0ad0a4a4adbdb7bd11d1e6b0e0a7b7b0edb0e0a60e0a20e0a6b0a0afa0a0a5e4bfe1faf04ee4bfed6bd6b7ddd77b7b2cdf0e6b0a0a7304fdd74adbdb4a300f112d7f6b2cdf6b6b7782a2a8ca2effdcad6bdfafadfafad1f9f1e4bfe12aca2acad2e7d7e7d7d1e72f3fca70eca2e73ecad7d1e7caca4e70eec3e3a19bfb15e22e8bd5e8b1dd19bfbfb9b1e21e8b6e2de46fe0a0e2d0e2881e21a1a4e28b225c223e46feda2e2d8bd8bdd9b9b2ccf0e8b1dd19bfbfb9bdca7227ca8b2ccf7a7a1f8f5e46fedddd88d0e1ad877d8bd5c5cd0eca0e46fe2ad2adca10ffe7122d0e20a0e22a0e239e22eecd01eeec1d711e7caca2eec2e2d21e75e2da4e2600ee27d7d2e78bd6e7dbe7d3a11e71eca223a2d6fca2e3ad1e3a56fe3a3a1f7f2e3ad5c01fe5cdd0efe0efe2cbf0e5cdddd34431ecadca3a5c2cbf5c5cddcacaddcaca82a2a0ecad5cca8b8bca8b8bcaca059f059f7eca1e0dc7fec7fed81a1a8a8ad5e982e93ac7fec7fed2e7d3ad0e85e9efe1f6f1e9efe6e3a0e9d3e9d1a4e92e83e92c6f7e4de2a1289f26cf15e41e2a01ee4337e48e2ad0e2ad8e2ad9e303ee5a29df288f26bf254f3240f5e31e5a03ee32a2a,0xbd05e7dddfe7365f364f3e735bf734bf0e91e3b5b0e7335f077312f0a3e72fbf79a5e3af9fe6e3a1e07dcfedd77b7b96b6b0e982a2a8ca357fdca307f6b02e6bfafad0a0a70320f074a4a004a2b112b991e6bfafa0fa3e6badfe068f2aca2aca65fe165fe11e0d0e7ca5e700311f1e71eca1e73ecad7d1e7caca4e7ec3e3ad8bd8bdd9b9bca77ca90e8b1334f31ff134436670e276998b8b202f7e92fedddd88d0e1ad8772ecf8bd2e8b2eca6e8b0e92fe2ad2adca7d7d2e78b04e7d4e7ca3e70011e70afe0e72261e7d1e3a1efe3a3ad0fe4e3ad5c01fe01fedd0efe0efe0eca990e5cddcacaddcaca82a2a0eca2d1f5cca2e5c8bca343f333f31ef310f34431eca2e4f276992e5c228b0e5c1eca066f066f7eca4e0ad0e1774a0a0a4e5bd5e5b0a0ad2e0a2e711d1e70e14a4a771200f0e1d6e3a0e0a881e0a1a1a1e0a60e0a20e0ad5b0abe5b91e0a60e0a2a0e0adddd2e7dd6e732df32cf770a0a3e7112daf1e71fff2e3a6b78771a1a0e7ca7d7d776e5b3b773b3b3e3a1e0d00dba00ba9efad00d4e0d0d0efa6e1efe1fefae1efe3b314f0baba2a02a0baba6d202d60fadfa6bd05e1efe1e07fadddfe7baba00efadd7314f07304fba00ba301f2f5f2dff2d9f00fafa1fdf2e1efe7782a2a8ca2f1fdcadfad6b6bd6b6b304fca2a2aca314ffa02a71b1b2a732e02d67276ddd0d0d1b771b05ee3b972e3b77d00d3e0d7d,0x8cdd7222f1f227ddd346f133ff0323f0317f1344332260055dd5eb1fefdfeb1feda6da6cacadca0cca82a2a0eca38afdc01fedcdcdca2edc37df36ff43fe43fe7dcaddca7ca2cff0edc1337f322f4a4a4434ecadcaddca70ecadc2cffdcdc7eca1a80088d00d81a1a8380f037cf036ef36df367f0080e080035ef034df0a33ef33df0316f00a30ff81a1a8303f2f9f2e1f2ddf0e85e6ffefcfeae6ffe1e80e1a00d0d0d0909d000a30ff90341f339fdd00e6ffe0881e1ad002e01fe737bf036cf000e82e1a7735df701fe345f700313f30ef882e1a772fdf2f8f2e6f701fe0e2a5e9ffefbfe1e9ffe59fe2a7759fe2a7759fe1a1a889e1a883e1a7e8ddd02e7377f7e7336f0770a0a3e7114b1e7fafe2e3a6b78771a1a0e7ca7d7339f772e5b3b773b3e3a1e5d55dba55babad2efad5efa0a33cf33bffa315f50a30dfba55ba302f2f7f2e0f2dcffa2ceffa5e36fed1feae36fe3b366f580e5babad5d5d4efa0a30df4efa1e36fe1e0d7366f57dcfeba55ba361f35cf34ff34cf2ceffa91efa344f0a70321f070aba00ba6a2fcf2e5f6a99fafa206f2e36fe05fe35fe05fe35fe7782a2a8ca359fdca32affad2efa6bdcfe6b6b0a6efa3a2a2a3a366ffa5587782e5d77dddddfedddfed1b770e1b93e3bdd4e3bd5e3bd5b70a732efddfeddfe0a30cf30bf2e72f6f72dbf0e99e86fe205f1e86fe6e3a7fa1e7d77cadd2a992e3,0xe03e93cff0e03c5f0e03c0f93b4f92caffa0e90e2bfe90e0a3e1774a9e5b0a0ade90e14a4a771213f0e1d6e3a0e0a881e91a1a1e960e920e9341f5b2e960e92a0e9d3d303ee89d9d3d935e81e5ffe212f00ee5ffed00dde82e7d5e982e94e81e5ffe211f1e5ffe5e1c2e3ad0e9d0e930e93b3f0e98991e1a2e1c0e5a0e91e1ad4d4de1a9d9d3e1a4d941e1a2c9f1a5e4cfed3feae4cfe1e1ad00dde1a7d1e92e1a2e983e95e4cfe20ff1e4cfe6e3ad0e9d0e91e840e93b2f0e92c9f1a992e9c0e2a0e9dbb5c5cd00bb82a2a0ebb1e5cd90efe0efe775c3e9bbbb074f074f3ebbd9d93390e42e91ebbca92bb0e91ebb1e05e29eecde905ee20a0e2d0e2881e21a1a4e2ec2e962e2da2e219bfb122d0e20a0e21efb32e2d5e205ee8b1d919fbfb9b3e8bbbbb92e21e8b5e2da24e30fe1e2de30fed00d82a2a8dd773e8bd99b9b3e98b0e9dd3e30fe20ef1e30fe19d1d9b99dfb991ebb3e98b0e90e30fe23a1fca39cfca38bf0c383f0c382f37ef372f371f369f6c6c2d0f0e0c0a0a340f338f325f324f318f4a4a44332260c2d0f7a7ab2feb2fe20cf1eb2fe0eca88d0e1ad88c39cfd0cd2e0cddd7d7d357fddd272d7d22eff20eb2fe2ad2adcad0eca1e05564fe64fe00e07fe100134431eca00553eca8cca82a2a0eca1e07fed77cadd1ecad77eca2a82a839cf0cdca393fca1e8c1e07359f7d381f5370f5368f03fe03fe00e,0x13e6f3ddf1333d2f0e43c8f31ebb3bdf23b8f1ebb9bb9dbbd0ebbca2cffdcdc1ebb1e0d00dba00ba9efa5e47fe21df6e47fe0a0e00a93d1f003c7f003c2f93b7f9fa2ceffa0e47fe1e980e0babad0d03efa1e47fe6bd00e95e03f4f93ecf0efa2ceffa921cf2e47fe1e03d6f0e03ccf0e06a93bcf9fa0e935fe05fe05fe4e0bb0d00efa0e03a2a2a06b009fa2e982e01e9dd0d0d1b771b3b3b2e9ce3b9e87fe21bf1e87fe3a2e3b5e90a00ee93b3e9000e90e7b7e03f2f0bb1e6bfa00d4fe07bf2a003a1e03d5f0e03cbf0e02b1196b0e9fa00165fe65fe9d99b9b0e9bb8b0e9affe3e82fe193dcf93d4f3993caf49332268b0e91e82fed00d88d0e1ad0e8a1e8bbbbb0e82fe2ad2ad3a5c5cdd90efe0efebbbb995c0e9ddbbbbd0bbbb82a2a0ebb1e5c9bbbb079f079f3ebb3e8f93dbf93390e4990ebbcaca0e98bbb91ebb0e03e1004abe6b0e97b7b0edb0e0a60e0a20e0a2e6b5e0a94e011d1e6b0e0afa03e6b5e38fe218f04ee38fe6b6b4e03bbf0bb1e6b000e90e7b0e9fafa02e9c5fe2e38fe90e00e93d0f0e03c6f0e03c1f1196b9fa1e00e38fe91e0d00d1b771b9e3b01ee9d003a1b773aaefed3add6e3afa99881e91a1a1e9661e9d21e93b2e9661e9dada4e92a0baba2a032e02d60206dd00dba00ba0beefa0a090094e0d9d1efa2caffade2bfe215fae2bfe3e0d00bb8efa2e00e90eba0e91e2bfe214f2bfe0a0,0x6a96a49933e9a5c99ddd1e9448f447f99a9a0e934bfd99a437f0a9a9a422f09a9a1b000e9a41ef779a93e9a082f082f3e9a9444fdd90e2b0e934431e2bd206d5c5c310f6ad0a0a2b2b421f02b4a4a000e2b41df6b6b2b110a0a1e2b425f02e2b081f081f7e2b5e02e700d1e702ee97e6d93e628eda03ee62e34430e6334431e63ebfdd34af01ee6d34d431e6d0ad0ad0a437f0a1e6443340e0a9e60a0ad0ad0a0a4a4a4431e60a0ad0ad0a0a4a4a4431e63eafdd349f0cee6881e0a1a1a1e0a5e6d0e0a80e0ad0e0a90e0a5e643435e6dddd34431e6424fd422fd34431e63e9fdd348f05ee62e43344334433443303ee68541af080d5d5d0d0d2e51e6902090d0d0d0d0d2e01e6055347f11ee643435e62e5c41e5c3e6dddd34430e62e5c2d1f5cae6dae60addddd0ad88d3441a1ad4337e64e5c2d5e60bb0bbeb3fef3f8f3f7feb6c6c0e0c2d0fb4feb4fed5feb4fe13e7f3def13d8f33d3f43cef43c9f3663c4f0e23b9f60c2d0f0c0c0eb4fe0ebb88d0e1ad8001e0cddd0e9d3f2f0eb4fe2ad2ad3a99d23bbf2ddd9920bb1e00e64fe0e0bbbb1e0300440e00ebbcaca0e00ebb3e00ebb0e07fe1e02ebb991ebbd01ebb4e00c0e0bb2e8cd08c3e03f6f000e03fe0e0d05eb3fe21efb3fed0020020093e03d7f0e03cdf00332268c00e7adada6bb00bb0cbb82a2a0ebb1edc3fdf3f5f43fe43fe9dbbd9bb9bb0edc2cff3ebb,0xe32a71e3225e35e731e70ecbbe370ffe70ffe2ca2ca2770ffe0ffed2eecd2eec21eec0a7ddd70ad0ffe0ffe2a72a71e0ffe221eec1e946af9467f2e722ca92eec993eec5e4dfe221f04ee4dfe2d2d1e72201e71e22e7a0010e70ffe0ffe3e7a1e90e24e945ff21e4dfe7e26e066fefa99d7e06a9934ff463f93ebbfe220fbbfebbfe4e0d006226d7700e1dada65e0116b99d5e00e14e0d3e1077100462f1e13cfe7e18e043e77e01eab6e44e0331e43e72e48e033e77e030e73e0442e32e70ecbbe35e02e70011e702ee9ae22afe06ee264e265e22a5a2a5a4eda5a5ad2ad1e2a1eda9d9d92a2a5a1eda92a2a34ef05eeda1e022d0e2d0e21eab5a8e2110011e72a2e2d2e27e93e23e95e2602ee20efe0efe0e5c459f456f44bf0e0b05c34df43af0a0b0b428f00b0b82a2a0e0b1e5c8b0b0b088f088f3e0b0e0efe4431e0bd2d3c3c459fd99333f0e0b41af0b0d0bd4e0b0e0efe459f5c5c28fe5c0e0efe4430e3c0b0bd455f44af0e3c443f9d9310f0a0a3c3c426f53c4a4a2a2a0e3c1e5c0a0a1e3cd51e3c13c3c086f086f7e3c4b4bdd451f0e94b4b990a0a4b4b424f04b4a4a000e4b420f774b94b4b085f085f3e4b2b93390e4991e4bdd90e5c1e9d4b91e4bd99444f0e6a93ecf34cf438f0a6a6a423f06a6aba000e6a41fffafa6a66fe6a6a083f083f3e6a9934431e6ad2d6d5c5c333f2b444f0e6a220433f6ad4e,0xa2a5a1eda3eff2a2a353f07eeda1cbab15e21d7a17aababcb1e21dd1cbababcbdada2e23eef7a7a352fae22afeae2d0e2d0e2d5a1e2d2a4e2d0e22a0e24e69e0115e71eab6e42e0d01e4224e45e72e46e01a002e38a8a35e0ffe3e03ecb6e32e0d01e3225e3d0ffe0ffe0eec2e02e35e02003e4d3e02e48003e4047e791e0d5e07eab7e49e04e3d0020035e18e0ffed0094e05ecb7e31e05e21e0a1e71e2de905ee20e0a881e21a1a4e2dd1e2884e962e2da2e21e021120e1006a6e5226a90094e0226a055351f5e19fe224f9e19fe1e2302a02a0306a6a1e26a6ad18081470f00a01e9fa05e19fe1e24e01e252246cf1e00e20461f21e19fe2e24e00a4e1772e02e2476f22a2e232e08e282e2d6e51e202ee9da4e2608ee24e0a30e0a2a3e0a20e1002b222b2b23e0a4a4a004a0a0ad080e0a2b222b0e0a93e099fa060a0a00222b095fe95fe350fde4efe223fae4efe20e029e0d7e195fe2246bf70014e01e10460f21e4efe7e23e00e21e41e29e71eab6e44e0331e45e72e43e01e325e00e45e203ee71ecbbe38e08becec002eec472f0ec3e00b0e0465f03ebcfefefebcfebcfe4e0d00200200470f00622612e06dada60ffe3e12a2a81e1ecec02eec0e0ffe003d112112110a3e100773c3c0e1443f9d91464f1e14afe7e18e04006e0ffe471f7744e730e0abab6e42e01e0ffe0e40e0ffe4e43e72e4377554a2e736e70,0xd3e01e2055359f05ee22efe22881e21a1a4e2dd1e2881e2425f2262e2da5e22a0302a032e0229a9a229a9a21120e1009a8149ef080d11d00d3e5229a909a9a90600d00d3e0229a055358fde2efe228fae2efe0e1345e1496f8b1d11696d1104e23e2efe0a0e13e24b8f4b2f224a6f01e2493f5529a9a2efe0e2486f0e21e0a5e20e0a4a4ad7a4a1e20e0ad0a4a4add4a1e23f2f7a7a357f05ee20e0a881e21a1a4e2d0e280e2433f2262e2da2e21e8232301ee8dddd0e8332231e85e26fe227fae26fe13d34e29b9bd7a13d9bd9b9b1e21dd13d4b3f33d2e23f1f7a7a356f6e201ee26fed0e2d0e21a4a0f2e2492f20e9b0e20e33e26fe485f2e213d113d7e33e9bd9b9b8b1e9bdd33690e38e226fe26fe1e24a2d1e24a0f31e2440e21e9b2e32ecb1e1a2424de1adddd1e1a42241e1a5e25fe226fae25fe4d415e21d7a11efb1e21dd14a3f44d2d2e23f0f7a7a355f6e201ee25fed0e2d0e284a0f2e2491f20efb0e20e43e25fe484f2e24d411d417e25efb3446d44d448e225fe25fe1e2d0020e3d36e21efb2e42eabfb9bfb9b2bb2bb2fbfbbb1e8bd3e8b21e8b0a7addd7a0ad9b9b1efb1e9b221e8b0e2dddd9bfbfb9bbb22bb1e8b2ecf4e8bbbbb5e23fefffe07ee23fe2e1d7a134434e2d0e7a354f0e8b627e23fed2d2d9b22dfb1e21e8b0e20e8bbbbb23fe0e2483f0e22a5a2a5a4eda5a5ad2ad1e2a1edadddd5a2,0xf0a4c4fba4bdf04b0f04abfba00499ffafa2fcf6a6a1e66fe48df05fe489f6a99344366d0e2d6d8b8b334f110e66fe0e20a0e6a66d220966fe499329964ffe4ffe8b99ddd1e9194e9f1e99a935bf1e83fe22af3e83fe452f9d0a4d4f04ffe04c9f0a4ffe4c3f8a4bcf04aff04aaf0e8a498f772fbf9a9a0e83fe11fe48cf11fe488f3a0e194eef4e3f101e13443611220e1d8b8b166fe11099f099f5e10a0e14cdf0e14c2f4a114aef01e1497f6b6b12e2b2116112113cfe0e148bf0e130e9b9d33e939b9b0e3098f098f1e313d4e3d9b9b0e8b0e92e34a004a0e30e1a4a3f0e8a1e9b2e31ecb1e4d0efbdd390e40044097f097f1e44dbf004c8f884b4f1e40e8a1efb2e42eab14d0e46440e23efb31e44e3661e49d915e43efbd0e90e41e95e4096f096f1e44daf004c7f0e3884b3f1e40e8a1efb2e42eab3d9b9bdd0e3930039b9b13d0e36330e23e9b433095f095f5e34a004a0e30e1a4a2f0e8a1e9b5e41a1a63e32ecb1e0700d1e79e99e600ee95e64d6f0024baf324a8f02495f7721e62eda442f6d64e0a30e0a2a3e0a20e14b24a224b4b21e0ad0e0a4a4ad39fe4a0a0ad0a80e0a4b224b1d0e0a4a4add4a0a0a60a90a0e4b224b3f3f39fe39fe35afde53fe229fae53fe223444e1d11d8b1d116911d4e253fe53fe2e20e10e24b9f4a224a7f4a1f222efe1e1494f39fe39fe24b4b53fe0e2487f0e21e05e25e51e2d,0x33efb3fb3e31e9bfb37733fbfb3309df09df5e34a554a0e31efb0e8a4e9b3efb5e32ecb11d111e94e4f990e109cf09cf3e1d399d43e1dd90e8b0e93e14d5f0e10a114c5f4a114b1f01e149af7714b4b3dfe0e148ef0e1449f0e19914eaf4e6f6a006a3f4f35cfa8fe3e66fe4dcf0a4d7f04cef04cb]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 1718 [0x84840213774840213570840f92137740f92135708d8402135708409c21357083940213570840ba2135708684213577284021377284021357083b4a802135084a802135aa0891d4a802135084a8021351908b3d4a8021350800d4a802135084a8021314d5084a80261d13508484a80213508d84a802135084a809c213508394a802135084a80ba2135084a82135774a80213774a802135708684a80213708e4a802135084a802132de508e72f4a802135084021b7d3574a8021b7d35088c40213578c4a80213508284a821357284a802135089820d4021350820d402135190800d20d4021572820d4021350820d4a8021350840e2e2135740213516d740217ad357451d013563b9940215799984021350899402135190899684021350828994021350899402135708994a802135089920d40215740213d8d5740213511d740218ce35762d40213574021335e5798402136b508402136b5190819d402135740261d16b5728402136b5084a802136b5084e90215aa7984e902135084e9021351908684e90213508284e902135084e9021357084e9a802135084e90216b5708d4021357402135f1d74021053f35748e0d40213508e0d40f921350828e0d40213508e0d4a802135084023e213574021355de74c6d02135754d38402135083b384021350838402135aa0838402115d35084838402135083840f9213508d83840213508,0x6840210c3508458013564580213576845801357684580213508684097d13572854d40213508283b4021350828402135aa0828402115d35082898402135082891d40213508284021351908284025c1350828b3d402135082800d40213508284021314d5082840261d135082848402135082840f921350828d84021350828409c2135082839402135082840ba21350828684213572868402137286840213508284021cad3508e8d2840213508284021304d50809d284021350828402b2d1350817d284021350840219a3572840219a350885e2840213508402921357284029213508b928402135080bd40213570840210dd3570854d4021357083b4021357084021357aa08402115d357085b40213575b40213570840263d1357089840213779840213570891d402135708402137197402135719084025c135708b3d40213570800d4021357084021314d570840261d135708408b21357408b213570]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1597) (nx := stop_x_7) (dH stop_P 1277 7085 [0x6a1e0361f6a6a4e00e6a51bffafa001e6a4e01e6ad770e01e6a466f1e00e916e01e2b077311f003e2b4e00e2b51af6b6b0e0469f02e2b1e07e60e0a4a4a0030e63e30e40e0a5e6d0e0a83e0a93e01e60d0360f99fa090e0a0fee62e4334432e001ee685519f080d6e51e699fa0990a090093e01e605535ff0fee643435e67d2e0afe41e0afe3e69d9d1e71e692e0afe0a7ddd70ad331e4337e60e0afe991e0afe0fee612e40e10a5f0a5f5e18810e41e11efb2e42a2a1e13e42efbd991e40e21e4d11e411e32e9b4ebf33001e30a4f0a4f1e30a000a0e30e1a4a4f0e8a1e9b2e31ecb440e3633220e3d9b9b8b8b0e9bd991e30e21e3dd3e31e414e43efbd4944d4d44e5f3005e40a3f0a3f1e4d4d3e42420a000a884b7f2e4001efb2e42eab0e1443e35e9bd3dd390e34e10a2f0a2f5e10e30e1a11e3211d1121e11e9b2e32ecb9b9b0e8b14fcf4f2f0b000b8b35ef22cf3e84fe4dff0a4d9f04d0f04ccf0a884c0f0e1a4acf8001e8b0b0b0e84fe2a490f2a48af0b0e9b44366d0e2d611d99334f2dada0e2d49ef496f0ddd2209b0e18b8b4fdf8b0e9b442e18b114f1f14e1f0e1d9110a0f0a0f5e10a0e14cff0e18810e1a1e149ff8b12e8b0a11211d112113c3c4afe0e148ff0e19bfbfbd8b8b0e49b9b440038b35df409ff09ff1e44def004caf0e9b2e4002e8b2fdf8b10fe2e42eab149b4e40e9b991e40e20e40e9b1e4,0xa4a003be890e1a4e04e5f034e1a880a2e842e86e1a5ea2fe234f1ea2fe32e2a0030e82a334a4a334a4a6c6c4a530f0e352df6c6c0a0e4a528f4a4e32e6c4be31a1a0e4a001e6cd004a0e324a4ad4a4a3e32ecb5e00e4a0e32e03fe8e003fe03fed01e3221e352bf0e0527f04e32e03fe00ecbbe30e4a01e7533f5e04e4f0e74e0114a3e7233f0abf4a000e4a3001a1a00330d0d77882e7d0032a2a0e0babad5e0baba52af0e0526f3e0ba02eba00232f0aafba006a000eba1a1a00330d00eba0e00eba4001a000eba32a2a1e01e92e0d003d04e73e04e7d6e08a09a3e71e0a9f231f0a9f8a003a0e4a6e04e3f07b7b000e7b1a1a1e04a031e7b000a0e0525f3e0112e7b1edb1e7b1a01e7b230f0a8f2a004a4a0010d1e9d00301ee1a8e95e8d98842e86e1a5ea1fe22ff1ea1fe6e3a0e82a330e85e0ad1101ee80d0e0a3e01131e80e12e322ef0e3d32e5a0037e80a0a0e30e0a20e0a5e81a0e0a90e0a330e5a0e0a00ee824a332033d4a3d0309ee89040901a00d00d3e04e2f033e85a5a335a5a24a4a002e322df0e3d32e5a002e323322ce30cee81e02e31e2330e21e31e85e2da4e2600ee2000afe0afe1e00b2e00b0b4e00e0b51cf0afe00e80e01e0b4e00e0b3c3c2e04e0b519f00d000e0ba0fea0fe700afe0afe00e0afe30031e3c007714e1f3c3c0d0311f3e3c1554a4a2a2a0e3c1e0afe0a0a1e3cd51e3c12e3c1e0,0x8004400330d1e50e032a2a44000eba80042e01e92e0d003d09e755bf3e04e9f0e71e0b2fd7fe0b2f534f3e00e8a08a2e70e8a11fe11fe00dbdb0e0d5e0800441e04c8f031edb0023cf0b1f2a0030a0e0550f2e02b112edb1e7b1edb801edb165fe65fe0d0035e1a5e93e1a1ec8fe23bf1ec8fe2e3a4e9d4e82e1a6e92e038e1a1e30e5a4452cf81a1a3e0a0e1a2e0a2e1a3e0ad1e0a4420e0a09ee1a0d3e0a8090a0a3e01141e1a3e0a442a2a3e4d6fe0e4d42e2a00400ee1a2d442044dd0d0409ee1a901b1b90800d00d3e04e8f041e1a2a2a442a2a442a002e4239f0e4d42e2a002e424422ce40cee1a1d8a12e41e2440e21e41e1a5e2da4e2600ee23e1a549f0041e1a542f00ee1a9009001e1a52ef004e7f041e1a2a004d2e1a238f0e4d42e2a0048e1a44202d445e1a0a01e9fa0441e2a44be1a6e0a4420e0a09ee1a0e0a91e0afa080a0a3e01141e1a3e0a442a2a3e4237f0e4d42e2a0044d411e404e43eccebeb330e452df9e4d4d3e424288d2e4001eccd004c7f0e42eab2e4221e4d3e02e482e0406e47e59e0abab0eee4ae1a953ff912e42e21e1ace2d9e42244220e402ee1a0e40e90e262e2da2e24d03ee402ee1ad3e88a8a53ef8a53bf333e4d5e80bee43e0d006a0d3e57e04e6f0553eb5fe236fb5fe00d2e0330d1e50e032a2a4e01002b0d3edb0097e0d4e04c7f031edb003edefe235fdefe2a000e31e1a4,0xa633220e356cf6c6c0c0c0e6c47e31a1a0e4a001e6cd004a0e35ecb24a4ad4a4a0e3001a02e31e4a1e34e03fe5e01e03fecbcb9e3d01e322332e04e356bf03fe03fe0e8c0e06e35e81e01e33e804ee3571f6e36e1a7e36e8dbe300eba93e01eba0b7f0b7f245f0b7f3e06a056ef056afbaba0efa1e06a05fe05fe3e0330d00eba0e032a2a053af0e00e7b5e04eef07b7b4e04a031e7b000b6f0b6f244f0b6f2a004e4a2b110569f7b7b0e6b1e053df00165fe65fe0885e0a08ee80e30e0a20e0a2e83e0a94e01131e899fa01a3e0a2e3243f0e3d33e5a332a0e0a5a00300ee824a332064a4a0033d09ee899fa0990a090090e0559f0e8004edf033e85a5a335a5a24a4a0030e8d33242f0e3d32e5a002e3233224e32e80e25e30bee89d912e31e21e32e21e87e2da4e265e2d8e21e8d3d2e39d9d0e8334ecf93de85a35a2e3241f0e3dcbcb992e1c567f0037e1a2e04ebf031e1a1ec9fe240f1ec9fe32e2a0030a2e1a38e1a1e30e5a0e44e81e1a4e893e81a88d0e403cccc561f55cf355af5e488d2e4001eccd004c8f0e42eab0a0a44554f553f4e42ecc31e40e21e4dd1e46e0400e42e56e01eab7e4d01e4221e4558f0e0552f04e41e5002e400d00e76e023ff0b4f008004400330d0d771a1a2e732a2a2e00e8a112e70e8a91fe91fe052ff000e56e04eaf05523ef0b3f557f0e0551f2e06a054ef1e50e06a05fe05fe0e0,0xbef7e2b579f0a2e00e0ad01100d1d0e0a11004a2e5d0e0a3e511dddae0a581f2e0abe12fe24ffae12fe5e98a008a6e7d7d1e955bf5e9448f2e9365f9d9d3e04c9f0a585f00a580f077312f0a9579f05e12fe24ef02ee12fe7e01002b0a000a6b00d7003e0a579f4e011447f055364fd6e00a00a0770a005e12fe24df12fe12fe0010a000a1004a2e711d9e94e0a583f1157df2e0a90a0a1ea9feb9fe1ea9fe5e3a2e102ee964e0a0e00e7b3e02e0a7b7b0e00a031e7b000bbf0bbf24bf0bbf0a004e0a2b110d7b7b0e6b3e00edb165fe65fe06e4a004a04a3edb9e01e7b1e0a0e00a041edb003edffe24afdffe2a004ae01e0a0e2b0010104e15e00e16b6b2e023e10e00e0a30e20a0e240e232e20a2e21e0a0017a00d82e2d2e2583f00d3e032e2425f2e2446f207a7a363f5e2da4e2600ee24e02e4a6b00d7e0d3e01e2b2e0a007a7a100d1e13cfe5e10e00a0a000a7b007b1e6b0a6e6b57df057bf0dd4e04eff0445f1e6b307f6b5e44fe249fae44fe3e6b0a0a7b7b1edb7b7b3d202d300a0a4e6bfa05e44fe5e0d4e00a00a1e6b0e0a57bf00248f44fe0a000a5e02b11012e00e6b165fe65fe1e03e1004a6e511d8e0ad2e0a5e5bfe247f6e5bfe2e0a579f2e0d112e55e5bfe0e0ad4e011444f055dcfe94e00a00a0fafa0a246f5bfe5bfe0010a000a93e02b110d6b6b0165fe65fe0330330e6cebeb355af1e6c3e33e4,0xd4f0dd0d0e5335f09579f01e13fe5e0d006ad00d5e50a2e9579f00555e13fe256f13fe1e09a0d2e50e0a3a11fe11fe3e02e7b6e00e0a7b7b0e00a031e7b000c5f0c5f254f0c5f2a002e4a2b110d7b7b0e6b3e0d00165fe65fe06e4a004a04a3edb3e0596f1e0d1e02edb80e00a031edb003ee0fe253fe0fe2a0033e1594f4e02e1055104e13e00e16b6b2e0d3e13e03e16b00d5e0d002ffe2e02e1055100d1e112fe7e103e18a2e4a2e11e7bba5e13e4a112e7bd0010a0a1e7b401e7b12fe0e1d0e10e010edb6e03002edb1e2b1edb003e2b2e02b2b2edbd0e0d0e00a0a1e2bd05e2b3e0110e011edb7e03003edb32e02e11edb00d1e112fe7e12e4a12e4a2b2b1e7bd7b7b6b7b7b1e4a8a4a53bf0d00e4a0e7b440e4a4e2b0a4a4ad4a4a4e7b6a4a7e2b00e0a1e0593f1e05b4e00a00a2e6b0a0a0e0252f0c2f2a000a3e02b11012e05b00165fe65fe2e01e7b59ef6b7e00e7b441e04caf032e6b313f6b0e0251f0c1f2a0031e00e7b11dbdb2e00a0a0edb0e7b0edb7b7b65fe65fe04a2edb1e4a0edb117b7b1e4a74adb0dbdb0e4a0e7b1edb334a587f34e7b3edb0e7b55250f0c0f4adbdb4a4a32a3d0e6b2e158ff113442e11e6bfa110bff0bff9e1d4a11d01e12b2bd0010a11211d1121112fe0e1d0e12b2b6b6b1004a4a000e2b11589f57cf592f58ef0d02b5b589f34431e2b1e6b0e2b0a2b1d2b00e2bfa57cf2b0bef,0xbd553a1b773a261fd3add2e3a2a3a272a722e3a3e5d99dd553e95eaf2e52e3b335f553b3b4e55ccf79a1e90e5991e70e90e3b3e3a260f2e3a08001b1bd00d1b001b3e3bd6e3b5bcf5b3e04f2f044bf2e3b36ef3b367f75e48fe25ffae48fe4e3b335f2e0d5cbf0dd03b5d8f5dd00d0335f01e48fe7e0d000bd00d2e3bd2e55d8f55005bcf0e0593f1e036df505e48fe25ef48fe5e3bfafa5e09a0d0e5d00990e03a11fe11fe078771b1bd77d1b771b4e3b5d4f5e3bdfa3e55caf0ad50a3b5d8f50a0a3e74f1f744af3e3b0a0ad550a312f0a5e3ffe25df00ee3ffe7e51553c0a550a2e5d3e5fa6e50a50a03e0a50e0a550e0a550e0a5e3ffe25cf3ffe0a550a001e1b42e0d003d02e3bd1e7d3e55d1f77e036cf771e0cbf25bf0cbf0e1b991e1b43e00e1b01b4e73a11fe11fe0551e1b1a2e5d773d8e51a71e1b991b1b6e58a79a1e70e56e71e0caf25af0caf8a773a5b8ffa434323234ffe4ffe3e3bd1e3b9a0e15b8f158ff3b3b1e85fe259f3e85feddd99299d2d20ad04ffe0d0a4ffed8ad0d0d0e1b9a9ad002fbf0e85fe11fed11fed3a5b7ffa43433e9a3e3b9a9a3b3bdd1e9a991e9ad0a9a9ad09a9a8a009a0e3b9a5bbf5b5bbf5b7f592f58ef3b3b0d03e9a0c8f0c8f3e9a90a6e01e90e0ad0e1004a2e7d0e0a3e511d9e7cfec6fe1e7cfe2e3a3b3bce0add02ee98a008a6e7d7dce9366f95e13fed8fede13fe2e0d4,0xe04fe372f369f7e1afe267fae1afeddddd0add0a1ffe60af4ffedd04fe04fe5caf0addebeb4c9f0a0e1afed1afe1afe5b1f0a43430add0a232309a60af04ffe0a7a3e7f7a5f7f0a5e2f04fe3e0a5b1f0a0a3f7f371f5e1afe266f1afedd0e0ad1b0a0ad00a0a00d770ad000a1e1afed11fe0a0a3e0d03e9a09a5e51e0594f00553e9a2efe01e9a991e9a1ffe2e09a9a2e5d000e95e9a4d4f0066422f6e060af1afe4ffed4ffe300d9a9a4ffe009a55cbf00d7e54ffe4ffe9ad04d4f00ddd05bdf2ffe3e04ffe4ffe9a3f6f055370f368fdce1ffe265fae1ffe0e9a200200601ee00a0a20200603d04ffe009a9e591e0d1e05bdf2e055d0be1ffe264f1ffe5b0f0a43431e9a0e0a9add0a1afe0a0a1b000e9adc3e6fdc5f6f5e1f0a0ad71e0a5b0f1e0ad00a3f5f36ff7e9a8aba1e1b28a8a34ffe4ffe09a5e1b1e8a18a1b1b3ecafe263fcafe48a1e1b991e1b0a000e1b01e1b2e8a12fe12fe1b1bd11fe1b1b0e030042e0d04e9a009a6e73e02e73e9ad01e9a991e9ad0e0d1e09a9a5e72e9a0020030020039e0202003034ffe4ffe1b1b0e09a7e72e04e71e93fed05e93fe262f93fe8a6a1e1b41e8ad3e9a0e1b9ad8a1e9a991e9ad0a9a9ad00e1b9a9a7e1bd1b1b3b1b1b2e8a4a1e8ad8a8a98a8a0e1b7e9a1e5d55d1b771b1b5e0f2e3b5d5f7e3bfa51e3b1b1b47471b1b372d273d1e95558bf2e74f3f944cf92e3b993e3,0x50a272f4e21fe5b3f3e5d5d51efa330f550efa578f50e21fe5001e5271f0dcf335f3e0d0d0330f550efa0e00e0dcf0321f3e06a0d0e5d006a05fe05fe00efa001e92e0635f00462bf5e53e02e71e0dbf26ef0dbf33e00e8a08a2e72e8a11fe11fe1e01e91e045e0634f00362af01b00ae1b2e06e75ebefe26dfbefe7e010030a07e70a0a0e71e0d9f26cf0d9fd3e09a0d6e79a11fe11fe0e01a01e1b3e0639f00361df006e1b4e00e1b3ee1fe26bfe1fe1a01e1b991b1b3e09a0d0d553b3b0e5d00990e09a11fe11fe00e1b40040085e041e083e0d009a638f00361cf005fdf9e791e0d3e0596f02e77eaafeb0feaafe7e0d3e010030a00a008e1b6e00e1b5ebdfe269fbdfe1dd11614f2e2602f1e215e3f7a17a5d7f7a5d3fd2e295b2f91955df9531f92e297a7a36af6e2ce40fe9a9a0e22efe0e2881e21a1a4e2d0e280e29a9a0e90e23e40feda2e295b2fd99d3e99a4ffe0612f04ffe007a995eff5ecf5ddf771e911e9374f1e40fe268f1e40fe1e9a4d4f04ffe01afe1afe4ffed1bd0d0d0e8ad775ccf1e90e40fe11fed11fed9a96a49939a2e90e9a611f09a00299a1afe1afe9a9a422f09a9a1b000e9a58fe995eef5ebf5dcf0e7d79a1e9595f5e9373f2e9a0d3f0d3f3e9adebebd4ffe3ebeb9a9a4ffe9a4ffe9a04feebeb5edf04fe5d6f04fe5d2f9a4ffe4ffe9a0a0aebeb55cfeb530f9a4ffe4ffe9a3f8feb04f,0xe27af24fe24fe00100d0e0d0e06a0d0dd00efa1e06a05fe05fe4e04b11064cf7700e191fe91fe058af8e0baba004eba6e00eba3ee3fe279fe3fe00678f001eba4003065af1e50e035a5a0e01e5278f0e3f00d0040e040659f1e50e042a2a0551f1e06a0d2e5d006a05fe05fe00eba5e0d006a0d3e57e0553ee2fe277fe2fe001eba400673f0040658f1e50e042a2a0e01e5276f0e1f001ebad0030657f1e50e035a5a0526f1e06a0d0d55fafa0e5d006a05fe05fe041e00a000aba001e6ad56add5b6f57af4f7f6a6a4f4f00a3fcf37af3e6a9a5b6f344366cf6a01e6a26a79fe647f49fe49fe645f2b57af1e6a001e5275f0dff4d4f3e0d6a0222e50e00e0dff04cef00d0e0d0e079fe0d55fafa0e5d0021fe21fe00d05fe01e6a1dd12219fe0e230e240e2322d7e211d7a17ad7ad82e2d2e2d179fe5b5f5aff1573f55ef53cf532f32e2433f2e2450f23f9f7a7a376f5e2da24e79fe00ee20a000aba00ba2e5649f5d1d5b4f100a044df4f6f44ff3fbf379fdd3e79fe274f79fe5b5f5aff5b4fdddd1e6a220656f6a0646f7a7a644f110e79fe2001e56a6a3e01e6ad6a1e50e01e6a423f2e06a6a2e5d02e6a2001e5d55dba55babad2efad5efad0efa951efababa4545baba352d253dfa330f5dd55b3f5578fba55ba520f4f5f468f44ef1efa32af4efa0ad5e21fe273f06ee21fe2e5d6e5d56a0e5d1e5378f5375f2efa0a,0xe56a6a2e06a6a1e51e01e6a0e0300440e00e6a1e50e04e6ad00d000e6a3e0baba0e06a1e55e055d05eb6fe282fb6fe0030020020032e033222e50e12a2a0bad0eba6a0a00baba6a6a1ebadbabafa0eba4a8a8a4aba53ef0d6add6a00eba3e6a8a8a0eba0e4674f34e6ad6a0d6ad4eba4a4a1e6a1e55e037cf50281f0ebf3e06a0d0e5642f0e0d000dcf0dcf05fe05fe03b3e00b0663f0652f550e81e00b2a2a09006eface50a50a00e0a1e50e0a550e0a280f0eaf0a550a3b3e53c112e53b550e12a2a15e5696f55e037bf50d9fe0e9f1e00eba0ba552e06a05fe05fe0e00eba4400330662f0651f550e81e032a2a44003eba400ae5ba56a0e5755ba50eba55ba27ef0e8fba556a770eba1a1a55335661f34eba1a551a550eba4a4a32a2a3d1efa6a1680f5b8f1fafa27df3ea3fe0a000adbad0d0d0eba6a6ad002fcf0ea3fe05fed05fed6a3b5b8f344332231efa0e12a2a0e2649fdd0ddd2206a6afafa0a000aba006a0efa6a684f67ff5b7f57cffafa0d06a6a0e6f0e6f3e6a9a5b7f34431e6a650ffa64af2efa0e6ad6a0d6ad0e6a6b57cf1e6a0d0e0a3e1004a6e511d5e24fe27cf6e24feae0add7e0a0e92e066ef112e51e24fe591f0ad08a008a2e7d7d1e9533f6e91e24fe27bf6e24fe09ee92e066df4d5f065ff65df064df648f77336f00e0a1e24fe58df9d1e00a0a000a0a000a0e90a4e011451f055377f1e24f,0x9d0e9d0e95baf0e91e5b2e7c0e90ad1d070e0a3e711d0a4e91e5b0e0a3e7114b3e928bf6e3a0a0ad0e7d0e7d9d92e5b1e95b9f9983e3a4e0ad0e1004abe5b0a01ee95ea4fe28af1ea4fe6e3a0e0a881e91a1a1e9d0e9d0e9341f5b2e91c0e92a0e93e01e5289f0f3f1e06a0d1e52e06a05fe05fe3e033112e50e12a2a063af4e02eba685f2e00eba0f2f0f2f288f0f2f1e06a0d0d55fafa0e5670f0e0d000e1f0e1f05fe05fe0e00eba1a1a00330666f1e50e032a2a00eba4001a000eba5e0d006a06a0f3e5d1e0676f5e0553ee4fe287fe4fe80040040031e08004400330665f1e50e032a2a3e01eba003eba0a0a4e00eba1e0f0fdafe0f0f3e0641f003112e50e12a2a006a1e0a5b1f13fef37ef0eff0effbafe0eff0a0adba0a0ad00a0a00d550a44df000a24fe24fe0a0ad05fe0a0a1afe1afe5b1f34433223654f7a7a338f0e1dada2607f0ad06a1e01e56a6a2e06a6a2e5655f0e0d02e6a4e01e6a664f22e50e04e6a20019fe000e6a3e00a0a0e06a1e5d1e0668f1e01e5d05eb7fe284fb7fe6002002000e6a1ffe3e06600e23e50e1dada00e0a6a0a0aba001e6ad50e0a5b0f0a0a4f4f00a3fdf37df2e6a0a0a5b0f34431e6a61bf0ad653fdcdc337f111e6a06ababa18a8a1baba0edf0edf283f0edf0a000eba02ebad00ba24fe24febabad05febaba8a8a0eba332231eba0e12a2a20eba44044d0eba0e06a0e53e0,0x1e0a2ffe1e1004a0a3e1d1711d16e9d11e60fe0e160fe60fe1e1dd99dd991e4b3e96c1f6baf996b7f7a0e92e10add0a0add0adddd9683f67af5baf90a955ff9535f94f9f9454f0a385f5b0adddddddd5b99339f5e7c28efae7c74c70a0add0a4c774c0a0a385f0e5b0a0e5bd0e5bd0e5bd0e5bd5b5b682f679f5b9f90a2e74f8f9453f92e5b339f4e5b0a0a37474737372d273d990e5b991e5b5e7c28df08ee7c4e0ad0e1004a0abe916bff1e0a2e711d1e95e7c28cfae7c0e0add1e9dd1e]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 := dS 1624 [0x357a9d0213563b00d402157402130de5740213500e74d6d021357408ae213578ee402135740213563f57282f402135743e2f02135769d02135640261d15aa7f6e402135740213555e702d40135621d40213574021cce3574898402135084891d40213508484021351908484025c1350848402e1d13508f8d48402135084021fc357484021fc350895e484021350841a0213574841a021350881d48402135084040d21357484040d213508b9484021350891d40f921350840f921351908862f40f92135084021bad35740f921bad35084840f91357ac4021357ac40f9213508402bfd135740f92bfd13508d89840213508d84021351908d840f9135798409c213508409c21351908d839401357402113d35739402113d3508f8d402135740213506d73940213506d08bdd40213574021ca56394021ca5740211b563940211b5745902135739459021350840e3d213573940e3d2135087b021356397b02135777e402135740213510e710d4021357402afd13573b684021350868402135aa08986840213791d68402135086840213197684021351908b3d684021350800d6840213508684021314d5086840261d1350848684021374868402135086840f92137d8684021350868409c2135083968402135086840ba21350840b021566840b021576840b021350840211c566840211c5768402131c50868428d021350840210c357,0x485d02135740f2e213573b54d40215740214ad35740cc1356432d0213574095d21357a0e402135722d4021357401d021357402115d5aa740213663f5744d4021357402136dd573b984021350898402135aa084022a156984022a157984022a135084021db56984021db579840213db508406a2135798406a2135084f8021357984f802135084042d21357984042d2135085a021356985a02135791d98402357409be2135745cd021357407ae213571fe40213519084021753f35190854d40213519083b402135190840213519aa08402115d3519089840235197403c21357403c2135190835d402135735d402135190844c02135744c02135190860d02135660d021351974025c35197e2d4021357ec40213574021dce3574021f23f357402135963f7492e02135740ce2f21]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1597) (nx := stop_x_7) (dH stop_P 1768 6455 [0xaf06cef77882e732a2a2e00e4c114e7191fe91fe00e4c401e4c9000e4ad3e71e4a0e7114c4c4a4a6e7295f0fef4a770e4a0e4c1a1a773376e9f36cdf775e4c9771a7731e732a2a3115b5bd0e5b0e1680f0e10fdf0fdf3e18810e1a3e16ccf5b12e5b3b3e1d0e10a11d4a11d01e14b4bd0017c0e1d0e1911211d112114b4b5b5b4b4b5b5b0a0a4b4bd04b4a4a000e4b11684f67ff5bbf589f0d04b4b0fcf0fcf3e4b6b589f336f4f0e46f0f31e4b6cbf5b6bef2e5b0e4b97a0d7ad0e4b3b5bbf1e4b0a3d37e8967df90a34fbf9303ee81e22fe294f00ee22fe0e0ad0e1d1e0a711d0abe92e0114a5e71e1293f00ee22fe0e0a30e96e4f0e96c6f6bdf1e9884e91a6eff995e22fe2e0a01004e4cce0114a5e71e22fedbfe22fe4a0012e0a6eff01e9306e3f06c5f77882e740035a5a00e1a0a0a4d4de1a967cf90a1e1a94faf941e1a5e1cfe291fae1cfe4e0ad0e1004a4ad1e0a2e711d0a01ee95e1cfe290fae1cfe0e0a86eff9940e96e2f0e96c4f6bcf1e91a1a4e95e1cfe8e0a01004a4a004a7e79e05e1cfe28ff1cfe000e4cd04e9406e1f06c3f771a1a2e742a2a00a1e1d112e91e0a2ffe1e1004a0e1774b0e94b4b0f9f0f9f5e13390e42e91e4b6c2f6bbf996b8f74fe1e924e1dd0e0a30e20a0e240e232e20a2e21e0ad7a17ad7ad82e2d2e2967bf919560f9536f92e24b4b92e297a7a37ff5e2da24e60fe1e2de60fe,0xafe2e0ada5e0a2ffe0a0ad2e0ad00ee0a61e0a110e01003e13000e43e16def6d0f00e07fe0e02e12ffe3e00e1771e02e4b5a9f3e00a0a11004b2cfe701f00dd2cfe00703f4b114b04d5f00d3e0114b02cfe2cfe381fd6e2ffe29afae2ffedd06f6f006f2f0030e14b4b6c8f6c0f06b9f2cfe01ffe5bdf03e2ffe6e01e0a2e1700d10013e05bdf0e0d01e2ffe5e15abf1e06f7f0e06f3f03e16ddf6cff00e8c0e04e1010e4c118a5e10e4c0e43e16dcf4c10e80e8a1e13e4a111e4c2e8a7c0e1d0e1991e4c411e4c004b0012e74e04b4b00300440e01e4b6dbf77882e71e4b0a0e0d1e04b4b2e7d000e93e4b991e4bd01e4b3e01e10e013e75e0d1e17c5e13002002003003000e43e16daf77881e72e14a4a4b4b0e4a10a0e4ad1e4a4b4b3e4cd4c4c5b4c4c4a4a5e8a3e4b0e4a0e4c440e4a4e4b94a4ad4a4a0e4b6d9f4c4a0e81e8a1e4b4c004c5e5b2e04fcf0456f1e5b380f71e67fe299fae67fe886f5f006f1f04c4c6eef06e7f06bff5e5b3b5bcf1e3a2e0d701f0dd00e0ad0e0336f01e67fed6b1e00a0a000a0e5b0e0a005bcf2e01e67fe298f67fe008001a1a0e00b06ebf0385f5b00e81e00b2a2a4e04b11012e0191fe91fe06b001774a4a704f5e5b4e0ad115b0a0a2e711455f1e70a0ad2e0a1ecbfe297f1ecbfe1e3a1e12e3a889e0a1e5b2e0a4e5b3b3e0a00d0e0d02e7702f75e0296f0fff000e4c44003306e,0xadd68efddddd0ad0efe0efe1e20fe0efe0efe15fe15febe5c0e25e27fe29ff07ee27fed0e5c1e25c5cd1d68dfddd1344334e5c0e27e27fed2d2d0efe22d20fe220e5c1e272ff0e2972ff227fe0e272af0e21e02003afe2008a9e0afe99d0e90a0e940e9a0fea0fe3e0afe394e0afe7e921e92e0afe1e95e31fe29ef04ee31fed0e0afe221d5cdf134431e21e0afe220afe0afe0e27e31fed002d8a22d0220e0afe25c72ff2d3e231fe0e2729f0e22a5a2a5a5eda9eac6fdf690f5c4f599f5a2a2a5a1eda1eac07eeda15a2a15e22eacab3eac2e2168ff5c3f15a2a2a5a1e21eac9e259fe59feae2d0e2d0e2d5a1e2d2a3e21edad0e2d0e21e61e0a7e6be0c0e0a5c0f0a4a4a4431e61e0c0aee6881e0a1a1a1e0a3e67e0cd0e0a90e0a5e62e4334432e001ee605ee8c90688f090d06fbf005bff3e01e61e8c0fee643435e69e8b6faf689f5bef598f34433e63e8bae6dae60ad688f7add0a7a88d3441a1ad4333e67e8b8e61e05e699d0e90a0e91e4331e606eeec6e96e63eec0fee62e4a002e4c685f3e0106f106f29df106f000e4c1a1a003306edf06e0f4c00e81e032a2a2e04b110d4c4c0e5b3e0191fe91fe05acf006e4a004a4a004a5e77e03ee5fe29cfe5fe5adf1e080044003306ecf06dff77882e732a2a014b14a4a705f8bfe4a4b114b4a561feb4a4b114beb8bfeeb382f1e8afe29bf7e8afeebeb13e0a3ae0a1,0x696f5d1f59ef801ee42e113f4e4757f755f10fe750f74ff10fe886e1a749f73ff10fe734f2fdf10fe410eeab3e84e0a43fe43fe0e75fe3e0a20e175fe75fe0e43fe6bfe6bfe8edcddedc0e0a4a4a75fe75fe4a0a0ad0a90e0a6bfe226bfe1edcde54fe2a3fae54fe223442e11edcd4edc0e1dd3e154fe54fe2e20e10e274df4a2274bf75fe2207fe110edc2739f2732f254fe0e272ef0e21e05e29e8c701f005cbf3e01e21e8c05ee207fe22881e21a1a4e28c22d0e290e262e2da5e24064fe64fe4032e03e07fe0cfe0cfe21120e10064fe05ee07fe9068ef090d7e0220cfe1e07fede41fe2a2fae41fe0e1344e13e07fed0e07fe0e168df5cdf3e13e41fe0a0e13e274cf64fe2274af0220e07fe2738f00241fe0e272df0e21e0a5e22e0cd5e0c0e0a5caf0a4a4acccc4a1e21e0c05ee20e0a881e21a1a4e20c22d0e290e262e2da2e21e8232301ee8700f695f5c9f59df0e8332231e85e33fe2a1fae33fe0e82e1de82e21694f5c8f11e81e21e86e201ee33fed0e2d0e24e1a0e3737f0e2731f0e233fe2e272cf2e21e1a2424de1a6fff693f5c7f59cf1e1a42241e1a5e32fe2a0fae32fe0e1a2e1de1a2e21692f5c6f11e1a1e21e1a6e201ee32fed0e2d0e24e80e4736f0e2730f0e232fe2e272bf2e220fe0efe20fe0efe215fe215fe220fe20fe0efe2e5cd5e5c6fef691f5c5f59bf0efe20fe20fe0efe15fe1e24e5cd,0xee51e0a0e3c551151554e14e54a4a2e520e1512e3c0e50e0a3c3c0e8c0e240e232e20a5e22e575bf01ee8c707f155daf5103fe5503fe92e2d2e21e8c5e2da4e2600ee26e52e4a01ee51e3c2e0a55115d11d1551d1e13ffe5e1080e0a3e1008be0a5d8f4e011459f075ef1e0a5e70fe2a9fae70fe1e80e1a00d1101e81e00e70fe00e50a0a550aba55baba75ef2efa75af5efa0a706f0a55d9f50a0aba55ba522f4fff473f458f3efa5e42fe2a8fae42fe3efa95d9f51eba4545baba3d252d355efa0e0a5e42fece50a50ad51e0a1e50e0a50e0a2a7f42fe0a552e0a3b4e53c112e59550e12a2a10e00a0a000a1b000e1bfa00e3b0e940e930e920e93902ee3b2e90a9e93e3b5e5cfe2a6f04ee5cfe52e0a3b5e5113c00ee50a50afa0e50e0a770e1550e0a50e0a2a5f5cfe2a5510a550a6c0e4034a4a0c0c1e4705f5d6f6ccccc383f3e40e6c2e4002e0c74ff0c4ad004caf0e42eab146c4e40e6c46c1e40e20e40e6c1e46e0400e42e8cd3e51e47e0abab7e403fe03fe0e40e03fe442e03e4331e02e40e82e1a4a4a004a6e82e1a5574ff4ad54a704f005d4f0080e1a0e04fdf028fe0d55313f4a5ea5fe2a4f1ea5fe1c2a554a2a001c0e1a88ae1abe84a4a334a4a1e6c0e4a3e3444a4a5d2f3cc3ccccbe32ecc554e6c3ecc0e3d774a0e32ecb5e50e4a0e35e51a51e322332e53e30e4755d703f5350550ecbbe3889e4702f,0xb0bd00bdc389f3e0b0e43fe443788f0b01e0b20b0c3c761f77af778f76ef76cf1e0b1e53e02b3f11df3e0d0b0220e52e00e11df007fe008001a1a0e00c0d52e02dfe2dfe00d2a01e0b16ccc13e0c30e21ecc322d8e205ee0c70bf1698f5e8f5dff16ccccc6c92e2d2e245ef21e0c5e2da24e7ffe00ee26c6c0a0edc80081e00e0c13e0c70af5e7f0503f0d505f45df0c388fdd3e7ffe2b2f7ffe0e6ccccc6c1e0b220780f0b011779f777f76df76bf0e7ffe21e53e00b0b3e01e0bd0b552e01e0b8c2e00e0bd51e02e0b23e0d00d7b007b9e6b709f0642f05def5e6f4e0504f045cf3e6b9709f05e6b7b7b1edb7b7b302d203d5e6bfa32ff05e29fe2b1f04ee29fe006b6b1e05e5f1e0387f6b05b00885e0503f00b2e6b0a0a0e02b0f2e29fe3e0d0d06b0776f0e032ff009000e29fe01e53e02aff09fe3e0d0d0e5d0090e00e09fe0fa008001a1a0e0d0b00dd005e0f50e02dfe2dfe00d2a0118f118f3e0d00d8a008a01ee5b0a0e940e930e920e9394e5b7c7c0e9697f9e93e5b2e95e2dfe2aef04ee2dfe005b5b002e5b5e0d00b2e5b385f5b0e05e4f1e0386f5b0e02adf2e2dfe3e0d0d05b06b0e090076af000e2dfe01e53e02acf118f3e0d0d0e532ff0e0d000e118f03b3e00b0d0652f50e00b2a2a090050e1ae51e10b0b1150554e12e54a4a2e58c0e1512e3c4e54e17e507fe4e52e100d11d150551d1e13ffe7e100,0xe65e1a12ee61e01e6de1a99d0e90a05e1a5e64e1a2e95a4f03e1a3e63e1a12ee600ee3ce1a1e05e31e1a06ee32201ee35e1ad0e398e320dee309ee1a3e0ad098e31e1a1aee3ae1a1e09e33e1a07ee30a0e3d02ee36e1a01ee3de1a1e09e33e1a0a0e3d02ee36e1a0fee31e1a1edade1a710f6a1f5fef5a2f1e1a1eda1e1a05eeda33be40a2e801ee1a793f4e8d1e44a4a6a0f5fdf4a2e4792f5e80bee40e82e0a3e6de80e0a5fbf0a0a1e81e61e807ee67e81e0a5e65e8d0e0a90e0a5e600ee8be607ee89069bf090d070ff005faf3e01e61e80fee60e8d885e670ef69ff5f9f5a1f0e8541f8805ee608ee8d881e601ee88a69ef69df5f8f8a5a0f1e8540f0e83e61e807ee60a8a69bfdd8a0ad4e8540f0e85e65e88e61e099d0e90a05e8de603ee8069cf1e93e85e62e90fee66c0a0a0b0a0a0e0c0a0a5e2f0c38bf11ff11ff2b5f11ff0a0a880a0e1a0a0a001e0cd000a2dfe2dfe0a0ad2a0a0a0e6c44332231177ef3e7f771f338f2dada2dc0adc0e00b1e53e00b0b2e00e0b77ff550e82e01e0b4e01e0b785f20e52e03e0b8c8c003e07fe5e00a0a0e00b2e8c787f1e57e0d05eb8fe2b4fb8fe5e8c07fe07fe5e06600e20e52e02dada043fe1e0a0b0a0a8000e0b0edc10edc0a0a5e1f0d00adc38af3e0b0e43fe4431e0b0c0a0c1177df3e6f770f337f1e0b43fe43fe000a0edc8000e0b0edc761f3edc70cf5e9f506f0,0x1dfe1dfe39bf971af02b2b6642df00a0304040302b2b1e22b2bd01e1dfe398fd0e25e14fe2b6f04ee14fe3e0220e021dfe00d01e21e060df00229002ffe00664e01e2055397f007b5f01e14fe7e22a5a2a5a4eda5a5a78bf2a766f1e2a1eda715f6a9f608f5a8f5a2a2a5a1eda404f2a2a395f05eeda1eab2e25a2e01e27eda2a2e2d6e51e2d2e2d0719f0060bf3e01e2055394f60aee2666e0dd6e0a9e51e69e01e6055393fda08ee643435e61edc0adcdc41edc3e60a6a8f605f0a34431e61edc392fdc07ee63edc0a0a331e4338e6dd9d9d38efd5e643435e60a78afd0a34431e60a0a4f4f604f0a0a31e433e6402f401fdd391f390f07ee60a0afa4f4f9604f0a0a331e4335e6dd8d8d38efd8e60e00e0afa0e90a0e91e43301ee60a000a1e782e9d91e61e90a0041e95e62e938ff90fee64e80bee403ee81e0a3e4d494e41e80dee4220eee407ee892e4d2e05e41e817ee4de88a6a6f8a5a7f9e41e80a0e4d02ee46e819ee45e87e4d0e90a00ee44e82e95e47e910ee41e81edade8714f6a5f603f5a6f1e81eda1e805eeda1e37e81e01e31e801ee30a2e36e879df6e30e1a6e31e1a4e8d6e33e0a0e1a2e0a5e1abe609ee1a0e0a600f1e0ad090a0a2e01e61e1a0fee600ee1abe609ee1a906a3f090d0713f005fff3e01e61e1a0fee60d1e1a1e601ee1a712f0e05a5f0574f4e1a3e63e1a0a06a3f0d00a03574f6e1a5,0xe2d0e21e69e56e0553a1fde607ee0a01ee67b4f0a661e54e664fe64fe77ff2e07fe41e07fe2e60e07fe211e07fe331e4338e6155134431e61e07fe91d59539ff10fee61e05e6100130031e60655f0613f0030e0333e60d03a0f90202efe00a0331e4335e6d0818039ff112ee61e07e610011e71e69919fe0e90a0e91e4334e60e980e9d996abf5e9332e62e912ee6001e22e00e21e43e55e00eab7e432e03e41e51e02e40e01e21e043e02e25e38e03fe8e00ecbbe35e05e11e53e0abab7e41e33e41e51e02e4001a01e32e01e0a1e36e03fe4e00ecb9e3661e31e43e0633220e3d550e8c2e05e33e461e06e483e021e46440e0a2e47e59e03eab9e46e0442e07e18e03fe6e00ecbbe36604ee51e00e0a60af4e05539cf06ee20e608ee0a1e52553c25503fe03fe787f2e8c75cf2e8c23e8c3c3c1e8c03fe03fe45451e03fe221e8c0e271cf716f5610f55aaf03fe5503fe3c223c405f2e8c9dd595398fd5e51fe2b8f04ee51fe3e5220e57a7a1e22e57a7a8c8c7e53e27bcf227b8f71bf50e055397f7b7f21e51fe7e21e02004b2004b700768f2e7224b06aaf6e925e95e50fe2b7fae50fe0a0e960e930e940e94b4b0e20e9d0e983e95e50fe3e0220e02700d1e22e060ff00227b6f01e50fe3e214fe0e060e02ffe3e01e2d5503e21e02002b2002b1dfe00767f1dfe00758f2b222b71af0668f060ef609f60cf4e01e22b0,0xee21e487e5f2e27e0f20ecc0e27d3f0e27cdf0e276fe2e27c9f2e28e0a8e24ecc4a4a623f4a444a4a444a9e22e3d36e21ecc7d2f0020e42eab0a6ccc0a0a0b20a2cccc0b1e0c0a3e0c27e0c0a0a6c6c1ecc1e6c221e0c0e271ef0a6aef622f617f0a6ccccc6c0b220b1e0c3aff0c9dd7a97a3a8fd5e5efe2bbf04ee5efe0a0e20e11e0c334431e20e0a621f0c3aef40af7a7a3a6f4e20e0bd6c22dcc1e21e0c0e20e0c7d1f27ccf25efe0e27c8f0e20add0a0a6a20a26a26a0a78df00fe0a00fe75df00fe759f6a226a0a71df0a44df620f616f0a0a577f565f545f539f6a1e26a410f40ff00fe00fe3adf3acf6643bf0afa44df9620f616f0a0a3d4d4d3d6a6a1e26a6add1e00fe3a8fd0e25e17fe2baf04ee17fe0a22e0a61ff0e140ef3abf1e0a1afe1afe61ff334431e2d0c0c3a6f6e20e6add22dd1e2d00fe00fe1e27cbf0e297cbf217fe0e27c7f0e20e00a0a000a2009a0a000a2e7220e9afa0e960e940e930e91e260e980e9d2e90a3e025e93aaf1e95e5dfe2b9f04ee5dfe023e0a1afe1afeeb4a4a4431e240af0c0cd0a0aebeb0e140df3a9f6e20e9ad8a22d01e2d772433f7cbf2d3e25dfe0e27c6f0e20a5a2a0a4eda5a5a78cf2a0a1e2a1eda0a6adf615f0a5a2a2a5a1eda40cf2a2a3a3f05eeda2e0a7e20e0a4a4aabab4a1e20e0a61ef0a4a4aabab4a1e240bf7a7a3a2f0aeedad5a1e2d2a4e2d0e22a0e2d,0x22e4a0041e1a796fce1a06b1f1e91a1a4e950ff1e93e1a2a004d2e1a2c2f0e4d6e3a0a0e980e9396e1a60e920e9d1a96e1a2e40e2a0e92e4a004de1a0676f063bf001e1a0e050ef50df47ef043e1a907b7b800a05e1a4424a20445e1a1e2a002e42c1f0e4d42e2a0042a2a442a2a440e3d1a85e1a2e0a405ee86e07f2f0e8001131e8be80fe2c0f1e80fe32e2a0030e422be3222e30cee81e031e28e31e81e2da4e2604ee20e8d00a0a003de80a0e00a0a1e80e350af509f47cf033e80a002e32bff0e3d32e5a0030a0afa0900a0a3e81e32028a335e82e31e5a3399fa0e90a0a9e80a00322e93309ee81e90a5e90e3508f1e93e80a0032a2e93e32bef0e3d6e3a0a2e30331e6c4a4a61df567f9e31a1a0e4a001e6c7dff000a0e30e5a0e0a4e3d6c6c0c0c0e6cd3d1e31e44e4a4e400e42ecc4a4a444a4a61cf44a7e42e384a4a2e4001ecc7def000a0e42eab232305ee80a6b0f619f0a32235e81e77fe2bdf00ee77fe0a25e0a2e31e0a2e7ad6cd6c6c0e0a626f0a0a0e233dd3412f7a7a3b1f06ee2332e21a7e5f227e1f20e6c0e27d5f0e27cef0e277fe2e27caf2e22e0a3e21e4a3e33e6cd6c6c0c6c6c4a4a625f3566f546f33ddae32e0a7e5f33e20e41e6c7d4f8a8a20e32ecb0e1a0a0a424de1a0a6aff618f0a1e1a42241e1a5e76fe2bcfae76fe2e0a7e21e0a1ecc1e20e0a624f0a4a4a444a1e2411f7a7a3b0f06,0x7fef0e1a0a0a004de1a0a0e00a0a1e1a0e0515f043e1a0a0afa0900a0a5e1a442d20445e1a1e0a002e42c8f0e4d42e2a0042a2a442a2a440e00a0a004de1a99fa0e90a0a4e1a0e920e9444e1a2e90a0a1a1a5e93e1a1e0a002e42c7f0e4d42e2a2e922e91e0a7e82e01131e81e0a2c6f1e12bf32e2a002e38e1ad3e1a0e5a0e403ee87f3f1a881e3233224e31e82e34e20bee816b5f63ff12e31e2330e21e31e87e2da4e265e2d8e21e87eff37c1f3de871ff6b4f63ef5aef0e833513f480f31e85a35a2e32c5f0e3d32e5a35a31e07eef003de80670f063df001e80e3512f031e890dbdb1a00a03e81e32d20335e81e5a002e32c4f0e3d32e5a0035a5a335a5a331e07edf00337a0f03ee8991a0e90a00e892e81e920e9334e8996b3f4e90e87e91e5a0030e8d332c3f0e3d32e5a2e922e93e4226e4ae1a16b2f63cf15e41e1a06ee21e344220e402ee1a4422440e262e2da2e]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 := dS 10 [0x40215ad357]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1597) (nx := stop_x_7) (dH stop_P 2050 37 [0xe41e3227e4222e40cee1a0a6b6f640f0a2e41e24e41e1a5e2da4e265e2d8e2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 451 = stop_d_8.length := by decide +kernel
def stop_d_9 := dS 303 [0x54d40213573b4021357402135aa7402115d35798402135791d40213574021351974025c1357b3d402135700d40213574021314d5740261d135748402135740f921357d84021357409c2135739402135740ba21357684021357284021357402135774a802135720d4021357994021357402136b574e9021357e0d40213573840213574021cb3574b80213577840213574080213576021356]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 451) (nx := stop_x_8) (dH stop_P 454 2140 [0xe1ad0e1ad5e1ad4d4d2e1a62e1ad06ee1a9d9d883e1a26df89254f941e1a01ee72fef5fe1e72fe42e2a9940e8d88d3d301ee8dddd2e8d83253f22cf33e8d0e8d3e860e8d8e80e1a5e99fec2fe1e99fe32e5a300bf3886894fe0e843435e60afed0afed34431e69d9d94436252f2e690afe91f8f05ee6d0e6d0e680e61a3e6d0e6bc0e669fe7e6dddd18fe618fe618fe618fe68bd8bd8bd8bd618fe18fe6dddddddd6d6a8fe18fe66214f8b8b1f7f5e2afecffe01ee2afeddd18feddd18fed8dd1a18fed1add818fe69fea8fe18fedd1e8b1ebf18fe0e63e2afed94fed0e2afeddddd9ddd9dd891ad1a98d18fe618fe618fe618fe6a8fe2afe18feecdecdecdecdececd1fe9ececdd618fe18fe69d9d9d9d2e6d18fe6fefe69ec91f6f5e69fedd7e69fe1cff1e69fedada6da6dada6dada643435e65cd5cd34431e6dddd34432e6d6213f5c5c1f5fdd1e6dd1e680e61a3e6d0e6bc0e62afe8e62e022f02ee61a81a8dddd81a1a89ebc9ddd9d881a1a889d9d2ebc1e6fbc5e57fe1cefae57feddd9ddd9d8d81a1ad1ad1a886dd9dd69bc1e6f1ebc3e57fe59fe59fe1a81a8dddd81a1a88d2ebcd5ebcdddddd881a1a88dddd1e6f3ebcdddddddd881e1a886ddddd6dbcd1ebc5e56fef4fe02ee56fe59fe59feddddd6d6d6d6acdacdacdacdacdac6dddddddd6dd6dacacdd94fed94fed94fed94fe0e6efedacac94fed94fed94fe,0x1a2e80e6ddd1fe18fedd1ebf18fe0e52fe6dadad94fedda661a81a85e65ebc0e61ebcd0e6d0e6880e1a0e61ebc662faf2daf2aef29ef81a1a81e61ebc66d6d9e62e035f02ee60add0ad0addd0adddd0add5bd0a5bd5bd5bd5bd2d9f2d8f2d7f2adf929af0a9284f9271f925af9226f95b5b1fef5e3dfef7feae3dfe3cfe29af0ad8dd1a9d1add896dd7fe9dd69dddd5b5bbcbcd5bd2fe93efe2adf95e3dfeddddddddddddfadfadfadfadfadfadddd2acf2abfdbfe291f28df283f276f270f267f259f22fffffe218fc5fefafa1fdf1fcf5e35fec3feae35fe3efe2acf2abf8d1ad1ad8d6d24ffddd6ddd1efa1f2fd3cfedbfe291f5e35fe2acf35fe2abf1ad891a98ddddddd69d6fe96ddddddddddd3b3bd3fe93b3bdd3bdd3bdd3bd3bd3bd3bd2adf3dfe9d9dd29df29cf29bf9282f926ff9c6fe9224faefe93b91fbf1fafde3efe1d6fae3efe0add0a0add0adddd6bd6b0a6bd6bd6bd6bd29af0adbfe291fddd28cf281f275f26ef266fd8fe22ef223f215f6b6b1f9f3dfed0a8d1a0a1ad80a6db9fe0add60add1e6bacfe0a35fedd5e3cfef6fe02ee3cfe60a1e8d3d33d01ee89d9d1a280f1e833256f933e87e8ffe1d4f1e8ffe32e5a993d0e8d3e860e8d0e8d2e8bc2e80e1a60e894fe0e81ad1e1ad4d401ee1adddd1ad2e1a4255f22df41e1a5e9afe1d3f1e9afe42e2a42a4d0e1ad3e1a60e1ad8e1a0e860e1a94fe2,0x6f0e83318fe18fe61e87e89fe1dff1e89fe62e5a6da6d0e8d3e81a7e8d0e8d0e82afe2afe1e8d94fe1e81ad1e1a1e61a602ee1a303f2e2f2baf2a5f28ef2e1a1e61e1a05ee6d0e6d1e1a0e67e1ad0e6d8e61a1ad0e1ad5e1a18fe618fe6883e1a604ee1a302f2e1f2b9f2a4fd2e1ad1e1a3318fe18fe61e1a1e6afed1ade6afe1def1e6afe62e2a62a60e8d881e62e866d0e8d1e80e601ee8d0e8bc2e8301f2e0f2b8f2a3f0e8277f883e6d8d4e80dee61a881a88dddd81a1a82ebc329f6ebc300f2fff2dff2b5f2b4f2a2f81a1a8269f25ef235f228f1ebc200fbc5e5afe1ddfae5afe2e81e1a886d31cfddd6dbc329fbcddd3feddd1f2fd3e5afe59fe59fe1a881a80a0add0a81a1a0e8329f2ebc322f5ebc2e81e1a886d319f0add60abcdbc2fef0a2def2b3f2b2f0a81a1a8268f25df234f227f1ebcd2fe0addddacfe0a5e4afe1dcf03ee4afe59fe881e1ad4d45e8d6e831ff1e82fdf2ddf2b1f2a1f82e1a425cf233f41e81fff85e9cfef8fe1e9cfe42e2a42a481a1a881a1a2e81a1a881a1a2e81a1a881a1a881a1a880e1a881e1ad3d303ee1a881a1a882e1a881a1a3e82fcf2dcf2b0f2a0f81e1a3325bf232f32e81e1a0e85e9bfe1daf1e9bfe32e81e1a882a2a32a31a81a818fe618fe681a1a62ebcd6ebc662fbf2dbf2aff29ff81a1a8618fe18fe61ebc5e52fe1d9f01ee52feddd18feddd18fed8d81a1ad1ad,0xe1a60e1ada0e1ad3e8379f3dcfe3334df03ee830af2eaf2c7f2aaf8287f0e833261f240f31e87e90fe1e4f1e90fe32e5a35a31a2e860e8d0e8d2e8bc2e8d0e8d0e860e8da2e85e1a37df88d2e1a61a378f4361f41e1a343f06ee1ad2e1ad1a309f2e9f2c6f2a9f1e1a274f84260f23ff41e1a01ee73fe1e3f1e73fe42e2a42a41e8d0e1a2e80a3360f33e868d08ee80a2e8f2c5f0a3e8d8d883325ff23ef31e8de7bfec4fe1e7bfe32e5a35a30add0a369f6635ff18fe6618fe618fe60a33df0c0a0c324f0c321f618fe18fe6308f0a2e7f2c1f2c0f0a290fdafe27af273f618fe18fe621cf0c0cf9fe7e45fe1e1f9e45fe1e6d8dd1a18fed1add818fe63fe35ff18fedd1e0c319f18feddd7fe18feddb9fe18fe3e45feddad0e45fe4343d7e607fe33cf07fe32ef34431e6307f2e6f2bff2a8f34431e621bf07fe07feadfe05ee663fe6680e61a3e6d0e680e6d0e6dbe61ad818fe1a18fe8ddddd35ff45fe18fed18fe66356f6618fe618fe68c8c31cf18fe8c8cdd8c33bf8c32df8c323f8c320f618fe18fe6dd24ff18fed6fe18fedd306f305f2e5f2bef2bdf2a7f28ffbafe279f272f618fe18fe6d4fe8c8c202fdd03ee63fe1e0f1e63fedada6da6da6da643431e6d3e645fe6680e61a3e60a33afdc0a34433e6d68660a0a2e4f2bcf0a34433e6d6d0e6affedcdcd0fe0dee61e818fe618fe68600ee8304f2e3f2bbf2a,0x385f2e1a0a0a4363f4de1a0a2ebf2c8f0a1e1a4262f241f41e1a5e9dfe1e5f1e9dfe42e2a42a482e1a60e1ad8e1ad0e1ad]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 33 = stop_d_9.length := by decide +kernel
def stop_d_10 := dS 7 [0x4021356]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 33) (nx := stop_x_9) (dH stop_P 454 44 [0xddddddddddddbcdbcdbcdbcdbcdbcddddddddddddddbcbcd5e6efedbe]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 12304092295471561264
def wit : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [14, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 16]⟩, ⟨.or, [17, 15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 4) (p1 := 6) (p2 := 14) (p3 := 30) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129889__k13

theorem PEqualNP.Outside.V_meta_129889__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12304092295471561264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12304092295471561264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129889__k13.upper, PEqualNP.Outside.V_meta_129889__k13.lower⟩
