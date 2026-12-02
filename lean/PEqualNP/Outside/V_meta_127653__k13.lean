import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127653__k13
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
def w1 : Nat := 18374966859414961920
def w2 : Nat := 14757395258967641292
def w3 : Nat := 18446462603027742720
def w4 : Nat := 18446744069414584320
def w5 : Nat := 12297829382473034410
def w6 : Nat := 9838263505978427528
def w7 : Nat := 14699973487531969536
def w8 : Nat := 17294086455919964160
def w9 : Nat := 8102099357864587376
def w10 : Nat := 4278255360
def w11 : Nat := 264913582878960
def w12 : Nat := 8574984534393648896
def w13 : Nat := 18374966855136706560
def w14 : Nat := 18446686903399861248
def w15 : Nat := 18446612720724707464
def w16 : Nat := 13835269164735971328
def w17 : Nat := 13889313184910721216
def w18 : Nat := 18413248040372076424
def w19 : Nat := 3435973836
def w20 : Nat := 18374966858357981184
def w21 : Nat := 11574427654092267680
def w22 : Nat := 9799982325021313024
def w23 : Nat := 4042322160
def w24 : Nat := 17908837185407744136
def w25 : Nat := 18374966859163299840
def w26 : Nat := 18446744073456906480
def w27 : Nat := 47851476196393130
def w28 : Nat := 10304393179985645312
def w29 : Nat := 17940362863843014904
def w30 : Nat := 12297641735351828480
def w31 : Nat := 17361587673788104704
def w32 : Nat := 1080880403494997760
def w33 : Nat := 9259542123273814144
def w34 : Nat := 17361376567555522560
def w35 : Nat := 10342674360942759816
def w36 : Nat := 12249977906276641280
def w37 : Nat := 3526372316402430192
def w38 : Nat := 18446744072635858944
def w39 : Nat := 18446744072648442048
def w40 : Nat := 14738254668489084040
def w41 : Nat := 2497847057451721386
def w42 : Nat := 14719114078010526788
def w43 : Nat := 3422604288
def w44 : Nat := 57421771435671756
def w45 : Nat := 4919131752989213764
def w46 : Nat := 9151454082924314368
def w47 : Nat := 723401728380766730
def w48 : Nat := 864704322795998208
def w49 : Nat := 123626338676848
def w50 : Nat := 67555025218437360
def w51 : Nat := 922126094231669964
def w52 : Nat := 8070573679429316608
def w53 : Nat := 5497853135693827148
def w54 : Nat := 17361517854799724672
def w55 : Nat := 17870556004450629632
def w56 : Nat := 38281180957114504
def w57 : Nat := 768438411859724970
def w58 : Nat := 3472328296227680304
def w59 : Nat := 8138128704647753968
def w60 : Nat := 6872211557990727680
def w61 : Nat := 18226345803934399728
def w62 : Nat := 18446744071705233544
def w63 : Nat := 18446744072850558156
def w64 : Nat := 9838387132317104376
def w65 : Nat := 11529495424217972480
def w66 : Nat := 14757170082422194176
def w67 : Nat := 18229723555195321596
def w68 : Nat := 18374966857418442752
def w69 : Nat := 868082074056920076
def w70 : Nat := 3074316605982386858
def w71 : Nat := 5787213827046133840
def w72 : Nat := 9869789184413698296
def w73 : Nat := 17325612134355234928
def w74 : Nat := 18374966857284222976
def w75 : Nat := 18374966858559310848
def w76 : Nat := 6124988953138320640
def w77 : Nat := 5476460711041321984
def w78 : Nat := 14123503939001304064
def w79 : Nat := 17216961135462248174
def w80 : Nat := 18446673709260324864
def w81 : Nat := 18446744072837188608
def w82 : Nat := 2459565876494606882
def w83 : Nat := 4557430887737720832
def w84 : Nat := 14703351238792891404
def w85 : Nat := 18446742978492890880
def w86 : Nat := 4243651824
def w87 : Nat := 57421771637001420
def w88 : Nat := 8608480567613223024
def w89 : Nat := 11596945995831746800
def w90 : Nat := 17072280789786094828
def w91 : Nat := 17654379923751630080
def w92 : Nat := 2863311530
def w93 : Nat := 3038287259199220266
def w94 : Nat := 3689292520605548544
def w95 : Nat := 11574251045037015040
def w96 : Nat := 11577242446809702570
def w97 : Nat := 14142644529479861316
def w98 : Nat := 17361640450346237952
def w99 : Nat := 18374966856562791680
def w100 : Nat := 280375465148160
def w101 : Nat := 9291067801709084912
def w102 : Nat := 9946914504871414282
def w103 : Nat := 11529390970613309440
def w104 : Nat := 11721359833942368938
def w105 : Nat := 14178673876263027908
def w106 : Nat := 14699973487330639872
def w107 : Nat := 14700027294882266352
def w108 : Nat := 15010726603536781392
def w109 : Nat := 17316604797659443280
def w110 : Nat := 17330115802703130752
def w111 : Nat := 18085043209519168250
def w112 : Nat := 18229445395933298688
def w113 : Nat := 18446620417306103688
def w114 : Nat := 18446744069430313200
def w115 : Nat := 1996519168
def w116 : Nat := 4026593280
def w117 : Nat := 71776119077928960
def w118 : Nat := 578721382704613384
def w119 : Nat := 1374442311598145536
def w120 : Nat := 3746713415867891712
def w121 : Nat := 4611474907899887616
def w122 : Nat := 9838263507974946696
def w123 : Nat := 11719107999768421026
def w124 : Nat := 12610271374108307200
def w125 : Nat := 13835269165792952064
def w126 : Nat := 17072020291429597184
def w127 : Nat := 17361640450346221568
def w128 : Nat := 17721934948970067440
def w129 : Nat := 18062513142518968320
def w130 : Nat := 18398892596454801472
def w131 : Nat := 18410996204067389568
def w132 : Nat := 18413248040119890048
def w133 : Nat := 18442521884633399280
def w134 : Nat := 18446619833190551296
def w135 : Nat := 18446742978492858368
def w136 : Nat := 18446742978492874752
def w137 : Nat := 18446744069425725610
def w138 : Nat := 18446744071570489472
def w139 : Nat := 2290649224
def w140 : Nat := 4293984240
def w141 : Nat := 57421772710759628
def w142 : Nat := 504410854964332288
def w143 : Nat := 1085086035472220160
def w144 : Nat := 1152640029898506240
def w145 : Nat := 5497769246392582144
def w146 : Nat := 5787390436101386480
def w147 : Nat := 6845575888801652480
def w148 : Nat := 8390334132129920112
def w149 : Nat := 8574984534276206592
def w150 : Nat := 8608349214746279936
def w151 : Nat := 9261793957447762056
def w152 : Nat := 12297829379620864170
def w153 : Nat := 12731870419501494448
def w154 : Nat := 12898506148373639936
def w155 : Nat := 12948693356635160576
def w156 : Nat := 13328606475597691128
def w157 : Nat := 13853283838127554624
def w158 : Nat := 13892690936171643084
def w159 : Nat := 14754017507706719424
def w160 : Nat := 14757395258765525184
def w161 : Nat := 16927600444109941482
def w162 : Nat := 17506321826814554866
def w163 : Nat := 17798497310884296448
def w164 : Nat := 18374686483949813760
def w165 : Nat := 18374966857133225728
def w166 : Nat := 18408462892500316272
def w167 : Nat := 18413248039516425352
def w168 : Nat := 18446744069427953868
def w169 : Nat := 2852170240
def w170 : Nat := 3427060804
def w171 : Nat := 4287168392
def w172 : Nat := 53807350296816
def w173 : Nat := 54044020174749888
def w174 : Nat := 71776120134893568
def w175 : Nat := 614750729487779976
def w176 : Nat := 865830239882972164
def w177 : Nat := 932259348014435568
def w178 : Nat := 3026465129785993728
def w179 : Nat := 4391076639198428400
def w180 : Nat := 4611404544524353536
def w181 : Nat := 6148820867675914240
def w182 : Nat := 8140380538821701880
def w183 : Nat := 8140943497365188858
def w184 : Nat := 8646761748569813232
def w185 : Nat := 9223512776490647552
def w186 : Nat := 9277556796665397440
def w187 : Nat := 9799982325138755328
def w188 : Nat := 10088217099286645760
def w189 : Nat := 10344644715592319104
def w190 : Nat := 12150897202622933152
def w191 : Nat := 12297829382304604320
def w192 : Nat := 12948869965690413216
def w193 : Nat := 13871298511519137920
def w194 : Nat := 14717988160923552832
def w195 : Nat := 14757395255545037004
def w196 : Nat := 14757395256676992068
def w197 : Nat := 14757395258954271744
def w198 : Nat := 14902075604643794638
def w199 : Nat := 15046755950319947984
def w200 : Nat := 15348501729628968192
def w201 : Nat := 15914838024376868060
def w202 : Nat := 17072196900484849824
def w203 : Nat := 17293822573129236480
def w204 : Nat := 17294086455114645504
def w205 : Nat := 17307597460963651632
def w206 : Nat := 17361641477111808240
def w207 : Nat := 17510262536618963712
def w208 : Nat := 17651002172490708212
def w209 : Nat := 17723287416992023552
def w210 : Nat := 18374966859163287552
def w211 : Nat := 18389041707765399552
def w212 : Nat := 18398892597261168720
def w213 : Nat := 18413248040254634120
def w214 : Nat := 18446612136609155072
def w215 : Nat := 18446678107306836992
def w216 : Nat := 18446686954939468812
def w217 : Nat := 18446742975070273536
def w218 : Nat := 18446744072640053312
def w219 : Nat := 18446744073441177600
def w220 : Nat := 18446744073456893952
def w221 : Nat := 18446744073692839680
def w222 : Nat := 251662080
def w223 : Nat := 1056980736
def w224 : Nat := 2694881440
def w225 : Nat := 3233857728
def w226 : Nat := 225176545447116
def w227 : Nat := 264363827064944
def w228 : Nat := 21392425927593036
def w229 : Nat := 38404807295791352
def w230 : Nat := 47851476901046954
def w231 : Nat := 57421773717407948
def w232 : Nat := 67555026023756016
def w233 : Nat := 67555027902832880
def w234 : Nat := 71777214290460864
def w235 : Nat := 633891319966337228
def w236 : Nat := 723578337436019370
def w237 : Nat := 868082898690641100
def w238 : Nat := 868152717679021132
def w239 : Nat := 904111420840086668
def w240 : Nat := 913681716079365294
def w241 : Nat := 2353729670319055018
def w242 : Nat := 2459528347070365696
def w243 : Nat := 3508357643010846896
def w244 : Nat := 3617008641903833650
def w245 : Nat := 3674993371882992384
def w246 : Nat := 3746770586126266608
def w247 : Nat := 4539697694678990592
def w248 : Nat := 4577978875636105096
def w249 : Nat := 4593460234523639978
def w250 : Nat := 4669178159680995532
def w251 : Nat := 4919281870686178508
def w252 : Nat := 5479838462302243852
def w253 : Nat := 5495601301519879236
def w254 : Nat := 5497994422938029260
def w255 : Nat := 5533882482476993740
def w256 : Nat := 5711777382218878788
def w257 : Nat := 5764695485306654720
def w258 : Nat := 5832250510525092080
def w259 : Nat := 6076574518398440532
def w260 : Nat := 8101975731525910528
def w261 : Nat := 8102099360012103792
def w262 : Nat := 8108854860386431112
def w263 : Nat := 8606510212828919664
def w264 : Nat := 8608480567723325184
def w265 : Nat := 9187145329881861120
def w266 : Nat := 9259542125404553088
def w267 : Nat := 9259665749612490992
def w268 : Nat := 9271364252687040682
def w269 : Nat := 9280934547926319308
def w270 : Nat := 9838113388281462784
def w271 : Nat := 9838263503696691336
def w272 : Nat := 9982943851654580874
def w273 : Nat := 10127624197330734220
def w274 : Nat := 12152963597288865792
def w275 : Nat := 12153149036796881064
def w276 : Nat := 12249977905571987456
def w277 : Nat := 12249977906108866560
def w278 : Nat := 12297829380191298218
def w279 : Nat := 12297829381891459072
def w280 : Nat := 12297829382305259690
def w281 : Nat := 12587190073825341102
def w282 : Nat := 13455272147882261178
def w283 : Nat := 13527405908887011328
def w284 : Nat := 13546696325004757128
def w285 : Nat := 13835322972086268144
def w286 : Nat := 13889313185967701952
def w287 : Nat := 14141518612392887360
def w288 : Nat := 14177547959176053952
def w289 : Nat := 14468034567615334600
def w290 : Nat := 14719114077808934976
def w291 : Nat := 14757170958595522764
def w292 : Nat := 14846905667382070794
def w293 : Nat := 14916149568230969088
def w294 : Nat := 15948897016039395408
def w295 : Nat := 16204198715729174752
def w296 : Nat := 16717616907389298688
def w297 : Nat := 16861734294521965056
def w298 : Nat := 17005851681654631424
def w299 : Nat := 17072245467975044300
def w300 : Nat := 17216923606038006988
def w301 : Nat := 17361641478443520080
def w302 : Nat := 17361641481122672640
def w303 : Nat := 17361641481390063600
def w304 : Nat := 17363893315312349432
def w305 : Nat := 17365740013811105928
def w306 : Nat := 17548543717576078216
def w307 : Nat := 17678035916428738560
def w308 : Nat := 17831932359981121536
def w309 : Nat := 17867965555054986240
def w310 : Nat := 18062524867779689130
def w311 : Nat := 18190263199556750336
def w312 : Nat := 18229446478265057532
def w313 : Nat := 18229722472863562752
def w314 : Nat := 18374966856730566400
def w315 : Nat := 18374966857821102080
def w316 : Nat := 18374967735588290508
def w317 : Nat := 18379189047433150464
def w318 : Nat := 18389322302022021168
def w319 : Nat := 18392700052473692160
def w320 : Nat := 18397485201154441040
def w321 : Nat := 18406492054414688256
def w322 : Nat := 18406492537850232688
def w323 : Nat := 18410996205141147776
def w324 : Nat := 18429010878532731072
def w325 : Nat := 18432387754677305088
def w326 : Nat := 18442390561713326208
def w327 : Nat := 18442520853589573632
def w328 : Nat := 18442520853841248000
def w329 : Nat := 18446744069423497352
def w330 : Nat := 18446744072109465760
def w331 : Nat := 18446744072649228492
def w332 : Nat := 18446744073448517744
def w333 : Nat := 18446744073456877696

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
def s0_P : List (List Nat) := [[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s0_d_2 : List (List Nat) := [[w6,w79,w0],[w5,w2,w162],[w5,w2,w199],[w5,w2,w208],[w5,w153,w2],[w5,w90,w0],[w53,w5,w0],[w5,w289,w0],[w244,w5,w0],[w47,w71,w2],[w2,w161,w0],[w93,w2,w0],[w275,w2,w0],[w259,w2,w0],[w69,w58,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 15 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w6,w5,w2,w0],[w5,w2,w79,w0],[w82,w5,w2,w0],[w45,w5,w2,w0],[w21,w5,w2,w0],[w5,w2,w0,w111],[w47,w5,w2,w0],[w71,w5,w2,w0],[w5,w17,w2,w0],[w5,w2,w0,w67],[w69,w5,w2,w0],[w58,w5,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 15) (nx := s0_x_2) (decHints s0_P 17 [12734510242861429262,28423090]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 12 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w5,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 12) (nx := s0_x_3) (decHints s0_P 12 [204618808509216]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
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
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w5,w153],[w161,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w5,w79,w0],[w45,w5,w0],[w5,w17,w0],[w58,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w5,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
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
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w6,w21],[w47,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w6,w5,w0],[w82,w5,w0],[w21,w5,w2],[w47,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 4 [4112]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w5,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 3182967604875373612
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32]
def s3_QM : List Nat := [1,2,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w2,w295],[w201,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w2,w79,w0],[w82,w2,w0],[w21,w2,w0],[w71,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w5,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [12816]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 3327647950551526958
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32]
def s4_QM : List Nat := [1,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w5,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 4485090715960753726
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,16,32]
def s5_QM : List Nat := [1,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w2,w162],[w198,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w2,w79,w0],[w82,w2,w0],[w2,w0,w111],[w47,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w5,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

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
def s6_P : List (List Nat) := [[0,1,2,3,4]]
def s6_d_1 : List (List Nat) := [[w5,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w5,w17,w2],[w5,w17,w0],[w5,w17],[w69,w5,w2],[w58,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 1 [14]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 5 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w5,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 5) (nx := s6_x_2) (decHints s6_P 5 [274960]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 7957419012188434030
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,32,64]
def s7_QM : List Nat := [1,16,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 7 5 3 8 4681 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1 : List (List Nat) := [[w5,w105],[w123,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w21,w5,w2],[w47,w5,w2],[w5,w17,w2],[w69,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 2 [16]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w5,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [12816]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 9114861777597660798
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,16,32,64]
def s8_QM : List Nat := [1,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 3 6 2 4 1365 4095 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,5,10,1,2,3,4,6,7,8,9,11,12,13,14]]
def s8_d_2 : List (List Nat) := [[w6,w79,w0],[w5,w2,w162],[w5,w2,w199],[w5,w2,w208],[w5,w153,w2],[w21,w2,w111],[w5,w198,w0],[w5,w105,w0],[w5,w201,w0],[w273,w5,w0],[w5,w17,w67],[w281,w2,w0],[w123,w2,w0],[w282,w2,w0],[w272,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 15 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w6,w5,w2,w0],[w5,w2,w79,w0],[w82,w5,w2,w0],[w45,w5,w2,w0],[w21,w5,w2,w0],[w5,w2,w0,w111],[w47,w5,w2,w0],[w71,w5,w2,w0],[w5,w17,w2,w0],[w5,w2,w0,w67],[w69,w5,w2,w0],[w58,w5,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 15) (nx := s8_x_2) (decHints s8_P 17 [802390081202897678,3877659]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 12 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w5,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 12) (nx := s8_x_3) (decHints s8_P 12 [196441185604656]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 12442509728149187756
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,8,32,128]
def s9_QM : List Nat := [1,2,16,64]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 4369 65535 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_2 : List (List Nat) := [[w5,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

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
def s10_d_5 : List (List Nat) := [[w5,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [3582]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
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
def s11_d_3 : List (List Nat) := [[w5,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 1079191527864536826
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,16,32,64,128,512,1024,2048]
def s12_QM : List Nat := [1,4,256,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w5,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [110]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 1080317444951510782
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
def s13_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s13_QM : List Nat := [1,256,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w5,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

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
def s14_d_5 : List (List Nat) := [[w5,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [3070]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 1796963670810433776
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s15_B s3_B s3_L (by decide +kernel)
def s15_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false),(12297829382473034410,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false)]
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
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(2,[(2,0,1)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(1,[(2,0,1)]),(1,[(1,0,1)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[4,5,6,7,11,12],[0,1,2,3,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [16,32,64,128,2048,4096]
def s15_QM : List Nat := [1,2,4,8,256,512,1024,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 11 11 1023 6 10 1024 1127000493261825 1152921504606846975 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[1,2,0,6,9,11,13,4,5,7,8,12,17,3,15,27],[14,16,18,19,10,20,21,22,23,24,25,26,28]]
def s15_d_1 : List (List Nat) := [[w296,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_1 : LevelN true s15_T 1 s15_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 0) rfl rfl (by decide +kernel)
def s15_x_1 := toC16 s15_d_1
theorem s15_n_1 : 1 = s15_d_1.length := rfl
def s15_d_2 : List (List Nat) := [[w79,w0,w55],[w77,w36,w0],[w178,w7,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 1) (nx := s15_x_1) (decHints s15_P 1 [5]) s15_cfg s15_l_1 s15_n_1 rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
theorem s15_n_2 : 3 = s15_d_2.length := rfl
def s15_d_3 : List (List Nat) := [[w5,w2,w0,w55],[w21,w5,w298,w0],[w77,w5,w0,w1],[w5,w154,w0,w1],[w53,w36,w0,w1],[w17,w2,w297,w0],[w178,w2,w0,w1],[w2,w200,w0,w1],[w93,w7,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 3) (nx := s15_x_2) (decHints s15_P 7 [27448249141]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 9 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w33,w5,w2,w0,w1],[w5,w2,w0,w29,w1],[w118,w5,w2,w0,w1],[w9,w5,w2,w0,w1],[w6,w21,w2,w0,w1],[w6,w5,w17,w0,w1],[w47,w21,w2,w0,w1],[w21,w5,w90,w0,w1],[w53,w21,w5,w0,w1],[w53,w5,w2,w0,w1],[w53,w5,w0,w1],[w5,w105,w2,w0,w1],[w17,w2,w161,w0,w1],[w93,w5,w2,w0,w1],[w93,w17,w2,w0,w1],[w93,w2,w0,w1],[w69,w5,w17,w0,w1],[w123,w5,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 9) (nx := s15_x_3) (decHints s15_P 33 [3678879127345142595,482803543149252788,292117248795]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 18 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w6,w5,w2,w0,w1],[w21,w5,w2,w0,w1],[w47,w5,w2,w0,w1],[w5,w17,w2,w0,w1],[w69,w5,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 18) (nx := s15_x_4) (decHints s15_P 113 [3108094364303560193,3104862691910488288,13523055198753587633,504879110358705920,9378747096168930167,986385627335367472,16234237604509055979,13836774481803682448,5452242463631479985,106721]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 5 = s15_d_5.length := rfl
def s15_d_6 : List (List Nat) := [[w5,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 5) (nx := s15_x_5) (decHints s15_P 20 [12826817026778136837,2116107029]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_l_6 (by decide +kernel)

def s16_T : Nat := 2013139751509433328
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3689348814741910323,4,[2,3,0],false) := mkSlice (w := 0) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (6148914691236517205,3,[2,3,1],false) := mkSlice (w := 0) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s16_B s9_B s9_L (by decide +kernel)
def s16_Z : List SliceD := [(3689348814741910323,4,[2,3,0],false),(14757395258967641292,4,[0,2,3],false),(6148914691236517205,3,[2,3,1],false),(18374966859414961920,3,[2,1,0],true)]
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
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(1,0,1)]),(0,[(2,0,2)]),(1,[(3,0,2)]),(0,[(2,1,2)]),(1,[(3,0,2),(1,1,3)]),(0,[(2,1,2),(2,0,3)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[4,5,6,7,8,9,11,12],[0,1,2,3,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [16,32,64,128,256,512,2048,4096]
def s16_QM : List Nat := [1,2,4,8,1024,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 10 10 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,2,3,1,10,11,6,7,8,9,12,13,4,5,14,15],[16]]
def s16_d_2 : List (List Nat) := [[w79,w128,w1],[w45,w89,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [152]) s16_cfg (LevelN_nil true s16_T 1) rfl rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 2 = s16_d_2.length := rfl
def s16_d_3 : List (List Nat) := [[w5,w2,w128,w1],[w89,w5,w2,w1],[w76,w2,w128,w1],[w76,w89,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 2) (nx := s16_x_2) (decHints s16_P 4 [38996]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 4 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w5,w2,w0,w111,w1],[w71,w5,w2,w0,w1],[w36,w2,w0,w1],[w76,w5,w2,w0,w1],[w76,w2,w0,w1],[w5,w2,w8,w0,w1],[w32,w5,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 4) (nx := s16_x_3) (decHints s16_P 21 [8526492831758494491,146314864241]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 7 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w5,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 7) (nx := s16_x_4) (decHints s16_P 21 [797877454353859342,100202848903227]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 2015954544226868218
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) s17_B s8_B s8_L (by decide +kernel)
def s17_Z : List SliceD := [(3689348814741910323,5,[0,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,4,5,6,7,8,9,11,12],[0,2,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,16,32,64,128,256,512,2048,4096]
def s17_QM : List Nat := [1,4,1024,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_5 : List (List Nat) := [[w5,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [3070]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 2929636260306233512
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s18_B s7_B s7_L (by decide +kernel)
def s18_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,5,7,11,13],[0,1,2,4,6,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,32,128,2048,8192]
def s18_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w5,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [142]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 3080509149960743616
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (12297829382473034410,4,[3,1,2],false) := mkSlice (w := 1) s19_B s6_B s6_L (by decide +kernel)
def s19_Z : List SliceD := [(12297829382473034410,4,[3,1,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [64,128,512,2048,8192]
def s19_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w5,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [94]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 3092331279373970154
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s20_B s4_B s4_L (by decide +kernel)
def s20_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,32,64,128,512,2048,8192]
def s20_QM : List Nat := [1,4,16,256,1024,4096,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_3 : List (List Nat) := [[w5,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 3233633873789201632
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s21_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s21_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s21_B s4_B s4_L (by decide +kernel)
def s21_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[2,1,3],false),(18374966859414961920,4,[0,1,2],false),(17361641481138401520,3,[0,1,3],false)]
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
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,0,1)]),(1,[(0,1,2)]),(0,[(0,0,2)]),(0,[(0,0,1),(0,0,2)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [32,64,128,1024,2048,8192]
def s21_QM : List Nat := [1,2,4,8,16,256,512,4096,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 8 8 1023 6 10 1024 1127000493261825 1152921504606846975 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,2,5,1,6,8,10,3,9,4,7]]
def s21_d_3 : List (List Nat) := [[w5,w17,w7,w0],[w5,w2,w293,w0],[w58,w5,w7,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 3 [674]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 3 = s21_d_3.length := rfl
def s21_d_4 : List (List Nat) := [[w5,w17,w2,w0,w1],[w58,w5,w2,w0,w1],[w5,w7,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 3) (nx := s21_x_3) (decHints s21_P 21 [2598053782834141443,6623524]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 3 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w5,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 3) (nx := s21_x_4) (decHints s21_P 15 [7027714515300909838,1505]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 3380566053639302890
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s22_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s22_B s4_B s4_L (by decide +kernel)
def s22_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(17361641481138401520,3,[0,1,3],false),(18374966859414961920,3,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192]
def s22_QM : List Nat := [1,4,16,256,4096,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 4 4 127 9 7 128 72624976668147841 9223372036854775807 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,1,2,3,4]]
def s22_d_4 : List (List Nat) := [[w5,w2,w8,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [2]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 1 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w5,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 1) (nx := s22_x_4) (decHints s22_P 7 [9433637294]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 4538571777592016636
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s23_B s8_B s8_L (by decide +kernel)
def s23_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,4,5,6,7,9,10,11,12,13],[0,1,8,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,4096,8192]
def s23_QM : List Nat := [1,2,256,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_5 : List (List Nat) := [[w5,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [3582]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 7992322441884626666
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s24_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s24_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s24_B s7_B s7_L (by decide +kernel)
def s24_Z : List SliceD := [(14757395258967641292,5,[0,2,3],false),(17361641481138401520,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,0,1)]),(2,[(0,0,2)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(1,[(0,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(1,[(2,0,2)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,5,6,7,9,10,11,13,14],[0,2,4,8,12,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192,16384]
def s24_QM : List Nat := [1,4,16,256,4096,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 11 11 63 10 6 64 18300341342965825 1152921504606846975 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[1,2,0,4,11,7,12,3,5,6,8,14,9,13,21,15],[19,16,17,18,26,10,20,22,23,24,25,27,28]]
def s24_d_1 : List (List Nat) := [[w5,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_1 : LevelN true s24_T 1 s24_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 0) rfl rfl (by decide +kernel)
def s24_x_1 := toC16 s24_d_1
theorem s24_n_1 : 1 = s24_d_1.length := rfl
def s24_d_2 : List (List Nat) := [[w188,w5,w17],[w186,w5,w7],[w5,w97,w133]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_2 : LevelN true s24_T 2 s24_d_2 := levelStep_fast (nl := 1) (nx := s24_x_1) (decHints s24_P 1 [4]) s24_cfg s24_l_1 s24_n_1 rfl (by decide +kernel)
def s24_x_2 := toC16 s24_d_2
theorem s24_n_2 : 3 = s24_d_2.length := rfl
def s24_d_3 : List (List Nat) := [[w71,w5,w194,w0],[w188,w5,w2,w0],[w250,w5,w2,w0],[w5,w124,w17,w2],[w76,w5,w288,w1],[w186,w5,w2,w1],[w252,w5,w2,w1],[w89,w5,w7,w2],[w5,w97,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 3) (nx := s24_x_2) (decHints s24_P 7 [728126531]) s24_cfg s24_l_2 s24_n_2 rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 9 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[w71,w21,w5,w2,w1],[w103,w5,w2,w0,w1],[w147,w5,w2,w0,w1],[w257,w5,w2,w0,w1],[w71,w5,w2,w0,w320],[w71,w5,w124,w2,w0],[w5,w124,w2,w0,w1],[w5,w124,w2,w0],[w71,w5,w2,w8,w1],[w258,w5,w2,w0,w1],[w76,w36,w5,w2,w0],[w76,w5,w2,w128,w1],[w76,w89,w5,w2,w1],[w89,w5,w2,w0,w1],[w89,w5,w2,w1],[w76,w5,w2,w8,w0],[w5,w2,w0,w310,w1],[w57,w5,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 9) (nx := s24_x_3) (decHints s24_P 32 [1516353396313234992,4086936055156265041,45903884800]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 18 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w21,w5,w2,w0,w1],[w71,w5,w2,w0,w1],[w36,w5,w2,w0,w1],[w76,w5,w2,w0,w1],[w5,w2,w8,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 18) (nx := s24_x_4) (decHints s24_P 108 [1009563974606399232,12702440682200461428,1010085578631156912,29592878994655240,1518010576907877307,16995193066480083617,11173688021687024635,1989207506259020897,89510218074628530]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 5 = s24_d_5.length := rfl
def s24_d_6 : List (List Nat) := [[w5,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 5) (nx := s24_x_5) (decHints s24_P 15 [13394280410123338798,260]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 7 := lowSearch s24_B s24_l_6 (by decide +kernel)

def s25_T : Nat := 9845019008500271264
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [32,128,2048,32768]
def s25_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 4095 4 12 4096 68736258049 281474976710655 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := []
def s25_d_3 : List (List Nat) := [[w5,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 12172289627275438316
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := fun _ h => by cases h
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s26_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := []
def s26_d_3 : List (List Nat) := [[w5,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 12316407014408104684
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s27_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := []
def s27_d_3 : List (List Nat) := [[w5,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 272696235419815880
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s28_B s14_B s14_L (by decide +kernel)
def s28_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,6,7,8,9,10,11,14,15,19,22,23,24,25],[0,1,2,4,5,12,13,16,17,18,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [8,64,128,256,512,1024,2048,16384,32768,524288,4194304,8388608,16777216,33554432]
def s28_QM : List Nat := [1,2,4,16,32,4096,8192,65536,131072,262144,1048576,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_6 : List (List Nat) := [[w5,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [8702]) s28_cfg (LevelN_nil true s28_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T : Nat := 272748737100054408
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,18,22),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (6148914691236517205,7,[1,2,3,4],false) := mkSlice (w := 0) s29_B s15_B s15_L (by decide +kernel)
def s29_Z : List SliceD := [(6148914691236517205,7,[1,2,3,4],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[3,7,8,9,10,11,12,13,14,15,19,22,23,24,25],[0,1,2,4,5,6,16,17,18,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [8,128,256,512,1024,2048,4096,8192,16384,32768,524288,4194304,8388608,16777216,33554432]
def s29_QM : List Nat := [1,2,4,16,32,64,65536,131072,262144,1048576,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_7 : List (List Nat) := [[w5,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 1 [7678]) s29_cfg (LevelN_nil true s29_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 8 := lowSearch s29_B s29_l_7 (by decide +kernel)

def s30_T : Nat := 274719061937487752
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,16,20),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (1085102592571150095,6,[0,3,4,1],false) := mkSlice (w := 0) s30_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s30_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s30_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (723401728380766730,5,[1,3,4],false) := mkSlice (w := 1) s30_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (71777214294589695,4,[1,4,0,2],false) := mkSlice (w := 0) s30_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s30_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s30_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s30_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (1229782938247303441,3,[3,4,2],false) := mkSlice (w := 0) s30_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_9 : SliceProp true s30_R s30_T (2459565876494606882,3,[3,4,2],false) := mkSlice (w := 1) s30_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_10 : SliceProp true s30_R s30_T (6148820867675914240,3,[3,2,1],true) := mkSlice (w := 16) s30_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_11 : SliceProp true s30_R s30_T (12297641735351828480,3,[3,2,1],true) := mkSlice (w := 17) s30_B s9_B s9_L (by decide +kernel)
def s30_Z : List SliceD := [(1085102592571150095,6,[0,3,4,1],false),(6148914691236517205,6,[1,2,3,4],false),(12297829382473034410,6,[1,2,3,4],false),(723401728380766730,5,[1,3,4],false),(71777214294589695,4,[1,4,0,2],false),(868082074056920076,4,[0,3,4],false),(5787213827046133840,4,[1,3,4],false),(13889313184910721216,4,[0,3,4],false),(1229782938247303441,3,[3,4,2],false),(2459565876494606882,3,[3,4,2],false),(6148820867675914240,3,[3,2,1],true),(12297641735351828480,3,[3,2,1],true)]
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
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(1,[(0,0,3)]),(1,[(0,2,3)]),(2,[(0,2,3)]),(0,[(0,1,2)]),(0,[(3,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(2,[(3,2,3)]),(1,[(3,2,3)]),(3,[(0,0,2)]),(2,[(3,1,3),(0,2,3)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[3,7,8,9,10,11,12,13,14,15,16,17,18,19,22,23,24,25],[0,1,2,4,5,6,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [8,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,4194304,8388608,16777216,33554432]
def s30_QM : List Nat := [1,2,4,16,32,64,1048576,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 23 23 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[5,3,8,4,1,10,6,0,9,7,23,25,24,26,27,30],[16,19,20,28,2,11,21,29,32,13,14,15,31,33,36,37],[12,17,18,22,34,35,38]]
def s30_d_3 : List (List Nat) := [[w44,w5,w112,w85]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 1 = s30_d_3.length := rfl
def s30_d_4 : List (List Nat) := [[w44,w5,w112,w1,w3],[w44,w5,w67,w3,w85],[w100,w44,w5,w67,w3],[w5,w2,w112,w1,w85],[w117,w5,w2,w112,w1],[w5,w2,w313,w1,w3],[w5,w2,w312,w1,w3],[w5,w2,w0,w211,w85]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 1) (nx := s30_x_3) (decHints s30_P 2 [234]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 8 = s30_d_4.length := rfl
def s30_d_5 : List (List Nat) := [[w44,w5,w67,w1,w3],[w5,w2,w112,w1,w3],[w5,w2,w67,w164,w1,w3],[w5,w2,w67,w1,w3,w85],[w100,w5,w2,w67,w1,w3],[w117,w5,w2,w67,w1,w3],[w120,w5,w2,w0,w1,w3],[w5,w7,w2,w0,w3,w85],[w5,w2,w0,w1,w211,w3],[w44,w5,w2,w0,w3,w85],[w100,w44,w5,w2,w0,w3],[w5,w2,w0,w1,w325,w3],[w5,w2,w0,w1,w316,w3],[w143,w5,w2,w164,w1,w3],[w117,w143,w5,w2,w1,w3],[w5,w291,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 8) (nx := s30_x_4) (decHints s30_P 83 [800244526377468130,724523992089017088,3106112789882284830,4260699689009156235,339089800505090081,7029099850537938971,365309535010]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 16 = s30_d_5.length := rfl
def s30_d_6 : List (List Nat) := [[w5,w2,w67,w1,w3],[w5,w7,w2,w0,w1,w3],[w44,w5,w2,w0,w1,w3],[w5,w66,w2,w0,w1,w3],[w226,w5,w2,w0,w1,w3],[w143,w5,w2,w1,w3],[w5,w2,w0,w164,w1,w3],[w5,w2,w0,w1,w3,w85],[w100,w5,w2,w0,w1,w3],[w117,w5,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 16) (nx := s30_x_5) (decHints s30_P 342 [11880520204198746592,10032659921645975520,227487856614183700,3594095932005703728,234488533819373824,2882334707358392352,13330691044267393064,414367734162342605,13987624098321302144,4911457006099759913,13987624098321404130,2162290943563006762,1216022897301532185,651076008329220102,1512060812992973065,868046817325233171,12746097393437508098,5854932041058170165,2318708080209118529,13057402437726700880,16155049790058804053,1022320647537934896,5963746925843032917,2614252590925680181,13166189077204435456,3802645265345066934,1333]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_x_6 := toC16 s30_d_6
theorem s30_n_6 : 10 = s30_d_6.length := rfl
def s30_d_7 : List (List Nat) := [[w5,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := levelStep_fast (nl := 10) (nx := s30_x_6) (decHints s30_P 31 [5310558266039317220,3098670173884413710,12809570741677130672,13]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 8 := lowSearch s30_B s30_l_7 (by decide +kernel)

def s31_T : Nat := 1079455067057880746
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,2,10),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s31_B s22_B s22_L (by decide +kernel)
def s31_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,5,7,9,10,11,12,13,14,15,17,19,20,21,22,23,25,26,27],[0,2,4,6,8,16,18,24,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,8,32,128,512,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,33554432,67108864,134217728]
def s31_QM : List Nat := [1,4,16,64,256,65536,262144,16777216,268435456,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_6 : List (List Nat) := [[w5,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 1 [8190]) s31_cfg (LevelN_nil true s31_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 7 := lowSearch s31_B s31_l_6 (by decide +kernel)

def s32_T : Nat := 1781437535830470656
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,8,12),(3,4,12),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (18374966859414961920,7,[0,1,2,4],false) := mkSlice (w := 8) s32_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (12297829382473034410,6,[1,2,4,3],false) := mkSlice (w := 1) s32_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s32_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s32_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (3689348814741910323,5,[2,4,3,0],false) := mkSlice (w := 0) s32_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (18374686483949813760,5,[0,1,2],false) := mkSlice (w := 24) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (71777214294589695,4,[4,0,2,1],false) := mkSlice (w := 0) s32_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_7 : SliceProp true s32_R s32_T (6148914691236517205,4,[2,3,4,1],false) := mkSlice (w := 0) s32_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_8 : SliceProp true s32_R s32_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_9 : SliceProp true s32_R s32_T (3472328296227680304,4,[3,4,0],false) := mkSlice (w := 4) s32_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_10 : SliceProp true s32_R s32_T (9838263505978427528,4,[4,2,3],false) := mkSlice (w := 3) s32_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_11 : SliceProp true s32_R s32_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s32_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_12 : SliceProp true s32_R s32_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s32_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_13 : SliceProp true s32_R s32_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s32_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_14 : SliceProp true s32_R s32_T (71776119077928960,3,[0,2,1],false) := mkSlice (w := 16) s32_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_15 : SliceProp true s32_R s32_T (5787213827046133840,3,[3,4,1],false) := mkSlice (w := 4) s32_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_16 : SliceProp true s32_R s32_T (12297641735351828480,3,[1,2,3],false) := mkSlice (w := 17) s32_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_17 : SliceProp true s32_R s32_T (17361376567555522560,3,[3,1,0],true) := mkSlice (w := 20) s32_B s9_B s9_L (by decide +kernel)
def s32_Z : List SliceD := [(18374966859414961920,7,[0,1,2,4],false),(12297829382473034410,6,[1,2,4,3],false),(17361641481138401520,6,[0,1,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(3689348814741910323,5,[2,4,3,0],false),(18374686483949813760,5,[0,1,2],false),(71777214294589695,4,[4,0,2,1],false),(6148914691236517205,4,[2,3,4,1],false),(2459565876494606882,4,[2,3,4],false),(3472328296227680304,4,[3,4,0],false),(9838263505978427528,4,[4,2,3],false),(12249977906276641280,4,[1,2,4],false),(13889313184910721216,4,[0,3,4],false),(14699973487531969536,4,[0,2,4],false),(71776119077928960,3,[0,2,1],false),(5787213827046133840,3,[3,4,1],false),(12297641735351828480,3,[1,2,3],false),(17361376567555522560,3,[3,1,0],true)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_17
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(0,[(0,0,1)]),(0,[(0,0,2)]),(3,[(0,0,2)]),(2,[(0,0,3)]),(0,[(0,1,2)]),(1,[(0,1,3)]),(1,[(0,1,2)]),(0,[(0,0,1),(0,0,3)]),(0,[(0,0,2),(1,1,4)]),(3,[(0,0,2),(1,1,4)]),(0,[(0,0,2),(2,1,4)]),(3,[(0,0,2),(2,1,4)]),(5,[(0,0,2)]),(9,[(2,1,2)]),(2,[(3,0,3)]),(10,[(0,1,2)]),(0,[(0,0,3),(0,1,4)]),(3,[(0,0,1)]),(12,[(0,0,2)]),(3,[(2,0,1)]),(9,[(0,1,2)]),(0,[(0,0,3),(2,1,4)]),(0,[(3,1,2),(0,0,3)]),(3,[(3,1,2),(0,2,3)]),(1,[(0,0,2),(0,1,3)]),(1,[(0,0,2),(0,1,2)]),(3,[(0,2,3),(2,0,4)]),(2,[(0,2,3)]),(2,[(3,2,3)]),(1,[(0,1,2),(0,1,3)]),(5,[(0,0,2),(2,1,3)]),(1,[(0,0,2),(0,1,2),(0,1,3)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[12,13,14,15,19,20,21,23,27,28],[0,1,2,3,4,5,6,7,8,9,10,11,16,17,18,22,24,25,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [4096,8192,16384,32768,524288,1048576,2097152,8388608,134217728,268435456]
def s32_QM : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,2048,65536,131072,262144,4194304,16777216,33554432,67108864,536870912,1073741824,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 50 50 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[9,10,5,15,4,3,1,12,8,14,23,36,20,0,13,16],[38,17,2,33,19,50,7,21,30,51,63,28,56,24,27,29],[53,55,57,59,64,77,6,18,31,32,47,52,54,58,60,61],[62,65,73,75,79,11,48,69,72,76,78,80,85,44,71,74],[81,83,84,22,41,46,49,66,67,68,70,82,25,26,34,35],[37,39,40,42,43,45,86,87]]
def s32_d_3 : List (List Nat) := [[w119,w65,w30,w0],[w65,w283,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 1 [189]) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
theorem s32_n_3 : 2 = s32_d_3.length := rfl
def s32_d_4 : List (List Nat) := [[w65,w5,w90,w0,w3],[w60,w5,w126,w0,w1],[w274,w126,w0,w1,w3],[w60,w5,w155,w0,w1],[w53,w65,w5,w0,w3],[w145,w65,w5,w0,w3],[w145,w60,w30,w0,w1],[w119,w65,w5,w0,w3],[w119,w60,w30,w0,w1],[w60,w65,w30,w2,w0],[w6,w65,w2,w0,w3],[w45,w65,w2,w0,w3],[w5,w2,w8,w34,w129],[w30,w2,w8,w34,w129],[w57,w5,w66,w8,w34],[w95,w5,w66,w8,w34]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 2) (nx := s32_x_3) (decHints s32_P 12 [16937664079998948273,114]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 16 = s32_d_4.length := rfl
def s32_d_5 : List (List Nat) := [[w60,w5,w90,w0,w1,w3],[w21,w5,w126,w0,w1,w3],[w30,w90,w0,w1,w3],[w5,w126,w0,w1,w3],[w21,w5,w155,w0,w1,w3],[w53,w60,w5,w0,w1,w3],[w5,w155,w0,w1,w3],[w53,w30,w0,w1,w3],[w65,w21,w5,w2,w0,w3],[w145,w60,w5,w0,w1,w3],[w119,w60,w5,w0,w1,w3],[w60,w65,w5,w2,w0,w3],[w65,w5,w2,w0,w3],[w60,w30,w2,w0,w1],[w21,w5,w202,w0,w1,w3],[w5,w202,w0,w1,w3],[w21,w5,w192,w0,w1,w3],[w5,w192,w0,w1,w3],[w5,w2,w8,w0,w129,w3],[w30,w5,w2,w8,w34],[w30,w299,w0,w1,w3],[w254,w30,w0,w1,w3],[w146,w30,w2,w34,w1],[w58,w30,w2,w8,w3],[w30,w2,w8,w0,w129,w3],[w30,w2,w8,w34],[w58,w5,w2,w203,w8,w3],[w144,w58,w5,w2,w8,w3],[w57,w5,w66,w8,w0,w3],[w5,w66,w8,w34],[w95,w5,w66,w34,w0,w1],[w57,w94,w5,w8,w0,w3],[w5,w2,w8,w0,w307,w3],[w57,w5,w2,w8,w34,w3],[w144,w5,w2,w8,w34],[w95,w5,w2,w8,w34,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 16) (nx := s32_x_4) (decHints s32_P 228 [16950424107817873665,16229865650780357345,1178900839356112499,14419972180233208156,13656533778239992084,10533211696849230956,5565795625419439212,4093122330736267753,5481408587316125726,242350102539628545,3941656810321283888,9461079729487602172,2369820615286858723,13092167220186165426,10663175585833922741,818412343564973747,14339496887577611099,13165949827671465481,7875396199486894326,232737762894215730,30749768730804768]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_x_5 := toC16 s32_d_5
theorem s32_n_5 : 36 = s32_d_5.length := rfl
def s32_d_6 : List (List Nat) := [[w6,w30,w2,w0,w1,w3],[w82,w30,w2,w0,w1,w3],[w21,w5,w90,w0,w1,w3],[w5,w90,w0,w1,w3],[w53,w21,w5,w0,w1,w3],[w53,w5,w0,w1,w3],[w95,w5,w2,w0,w1,w3],[w60,w21,w5,w2,w0,w1,w3],[w60,w5,w2,w0,w1,w3],[w21,w30,w2,w0,w1,w3],[w21,w5,w66,w0,w1,w3],[w94,w21,w5,w0,w1,w3],[w146,w5,w2,w0,w1,w3],[w30,w5,w2,w8,w0,w3],[w30,w5,w2,w34,w0,w1],[w270,w30,w2,w0,w1,w3],[w30,w2,w300,w0,w1,w3],[w242,w30,w2,w0,w1,w3],[w251,w30,w2,w0,w1,w3],[w95,w30,w2,w0,w1,w3],[w146,w30,w2,w0,w1,w3],[w30,w17,w2,w0,w1,w3],[w58,w30,w2,w0,w1,w3],[w30,w2,w8,w0,w3],[w30,w2,w34,w0,w1],[w181,w2,w8,w0,w3],[w58,w5,w2,w8,w3],[w94,w5,w66,w0,w1],[w5,w66,w8,w0,w3],[w5,w66,w34,w0,w1],[w94,w5,w8,w0,w3],[w103,w5,w2,w8,w0,w3],[w57,w5,w2,w8,w0,w3],[w5,w2,w203,w8,w0,w3],[w144,w5,w2,w8,w0,w3],[w5,w2,w8,w34,w3],[w95,w5,w2,w34,w0,w1,w3],[w236,w5,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 36) (nx := s32_x_5) (decHints s32_P 1036 [1303818583986736664,1295826935751987480,9227963674236819473,9301359851714216161,16149399746083062024,12915252941110849810,16246487927142486042,207461618043391488,8103954240170114576,130850740228042864,1640238461607489808,10232477493798383872,9331876798553776156,220134336230377440,16369513393610165808,3286238015398142384,1274807526322121579,1153204164206038017,14066390649526213564,16263618773665627597,3481370686542167744,12836122589408579896,3459610017243943741,15031905057523833617,6132736260344716806,2162024724091297819,1233427616354799377,1153233031937073883,76654858368151835,16378238346253745203,247735589245346994,4193470279131062515,12943962026744101434,72151201996807720,12768482488150405390,2545974295240294710,16254092365685400269,17884657451427631408,1491604174626022209,16190811612990484747,1806527373090428080,16363018987821535624,1266118817415901457,1492414735030883173,1288956443391394609,15794702455608123151,3522293073138659763,1239373127724636222,3523137497799546163,1384914819758246670,3534012380080050993,9286758105123698707,12915782063261856033,806672888468802325,12871883916013680051,15038586990703784117,12908198584424054311,14642067443962567472,818260243357359411,2561752939916636939,14545654358411747890,143597033670756029,3353782447933237472,18363249389786270589,1165887212458938256,16185893215865397470,8479571814923809,10517794847059741138,8479635001975264,1010899820613601746,928427650896165049,4192854789769605634,4183345125614828243,247713582738893195,2178055509270069923,4239312205876170298,2496018071070765583,4479197267531624560,2318826553677066793,10512154287472284160,535966224159404258,18188749240713412553,8576831724322630866,1129875752114718576,17525404751951760903,3602914959336476416,3678995654288410914]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_x_6 := toC16 s32_d_6
theorem s32_n_6 : 38 = s32_d_6.length := rfl
def s32_d_7 : List (List Nat) := [[w6,w5,w2,w0,w1,w3],[w82,w5,w2,w0,w1,w3],[w21,w5,w2,w0,w1,w3],[w30,w5,w2,w0,w1,w3],[w30,w2,w0,w1,w3],[w181,w2,w0,w1,w3],[w5,w17,w2,w0,w1,w3],[w58,w5,w2,w0,w1,w3],[w5,w66,w2,w0,w1,w3],[w5,w66,w0,w1,w3],[w94,w5,w2,w0,w1,w3],[w94,w5,w0,w1,w3],[w5,w2,w8,w0,w3],[w5,w2,w34,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := levelStep_fast (nl := 38) (nx := s32_x_6) (decHints s32_P 724 [4631869182387021382,1028243763378793230,3345262916431398465,9079659545688663723,1288048246880739020,1517176593031302680,7977816979436488718,4720920385795687454,2178342571534743313,2089975620968908294,11181201593037907652,6608217838456642347,7549411788388183420,5552960124891619358,554078027243355003,13495069356917661339,3108252701762978588,16937592560889768891,16582507587772661990,9331882297803400736,11264033711317325185,14835135416662152677,3526571525544070091,2869424434007886795,9333110332014523678,16324744996770095393,9359716445306773073,1734747330365686020,1028806716747230792,17861411241894284869,434035529572367232,75999403369882670,16221407378363384078,4629775184870383058,7930508746730766400,9287658851268828731,1519209652051526788,1027399333273681477,2370020283171214402,11388131341561503972,5900419215747727845,15157644254882563134,1289442712106312207,1015299896075752974,4858609246801426,4685785436728153057,4904890947052126482,16221491213707118373,8164281502203474290,2310105906346533153,142515331934840094,10205763547387922362,3445514301257838704,8138609322715254640,2235879413629652859,8868375051558629835,16519473484932479744,144728721805374466,1010462379953462608,16501224365104244658,1986560]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_x_7 := toC16 s32_d_7
theorem s32_n_7 : 14 = s32_d_7.length := rfl
def s32_d_8 : List (List Nat) := [[w5,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_8 : LevelN true s32_T 8 s32_d_8 := levelStep_fast (nl := 14) (nx := s32_x_7) (decHints s32_P 40 [13126699570508510891,13236579334969187426,15264204105810360263,8887783160372646580,7723]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 9 := lowSearch s32_B s32_l_8 (by decide +kernel)

def s33_T : Nat := 1926127399154154154
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,20,22),(2,8,12),(3,4,12),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (3689348814741910323,7,[0,2,3,4],false) := mkSlice (w := 0) s33_B s24_B s24_L (by decide +kernel)
def s33_Z : List SliceD := [(3689348814741910323,7,[0,2,3,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,3,5,7,9,11,12,13,14,15,17,19,20,21,23,25,27,28],[0,2,4,6,8,10,16,18,22,24,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,8,32,128,512,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,8388608,33554432,134217728,268435456]
def s33_QM : List Nat := [1,4,16,64,256,1024,65536,262144,4194304,16777216,67108864,536870912,1073741824,2147483648]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_7 : List (List Nat) := [[w5,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 1 [8702]) s33_cfg (LevelN_nil true s33_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 8 := lowSearch s33_B s33_l_7 (by decide +kernel)

def s34_T : Nat := 3237222404865191072
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (12297829382473034410,7,[2,1,3,4],false) := mkSlice (w := 1) s34_B s24_B s24_L (by decide +kernel)
def s34_Z : List SliceD := [(12297829382473034410,7,[2,1,3,4],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[5,7,10,11,13,14,15,18,19,21,22,23,26,27,29],[0,1,2,3,4,6,8,9,12,16,17,20,24,25,28,30,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [32,128,1024,2048,8192,16384,32768,262144,524288,2097152,4194304,8388608,67108864,134217728,536870912]
def s34_QM : List Nat := [1,2,4,8,16,64,256,512,4096,65536,131072,1048576,16777216,33554432,268435456,1073741824,2147483648]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_7 : List (List Nat) := [[w5,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 1 [7678]) s34_cfg (LevelN_nil true s34_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 8 := lowSearch s34_B s34_l_7 (by decide +kernel)

def s35_T : Nat := 12153223769227848864
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (1085102592571150095,4,[1,0,3,4],false) := mkSlice (w := 0) s35_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (14757395258967641292,4,[0,3,2,4],false) := mkSlice (w := 2) s35_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s35_B s26_B s26_L (by decide +kernel)
def s35_Z : List SliceD := [(1085102592571150095,4,[1,0,3,4],false),(14757395258967641292,4,[0,3,2,4],false),(18374966859414961920,4,[0,1,2,4],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_2
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[5,7,10,11,13,14,15,19,21,23,27,29,31],[0,1,2,3,4,6,8,9,12,16,17,18,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [32,128,1024,2048,8192,16384,32768,524288,2097152,8388608,134217728,536870912,2147483648]
def s35_QM : List Nat := [1,2,4,8,16,64,256,512,4096,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 3 3 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[1,0,2,3,4]]
def s35_d_4 : List (List Nat) := [[w47,w5,w2,w1,w3],[w100,w5,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 0 []) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
def s35_x_4 := toC16 s35_d_4
theorem s35_n_4 : 2 = s35_d_4.length := rfl
def s35_d_5 : List (List Nat) := [[w5,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 2) (nx := s35_x_4) (decHints s35_P 6 [69328945]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 6 := lowSearch s35_B s35_l_5 (by decide +kernel)

def stop_T : Nat := 8140380057986681992
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,11,15),(3,2,10),(4,4,20),(5,10,42)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (281470681808895,9,[2,5,1,0,3],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (4294967295,8,[4,1,2,0,3],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (12297829382473034410,8,[4,2,5,1,3],false) := mkSlice (w := 1) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (14757395258967641292,8,[4,2,5,0,3],false) := mkSlice (w := 2) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18446462603027742720,8,[2,5,1,0,3],false) := mkSlice (w := 16) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (17361641481138401520,7,[4,5,1,3,0],false) := mkSlice (w := 4) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (4294901760,7,[2,1,0,3],false) := mkSlice (w := 16) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (187647121205930,7,[5,2,1,3],false) := mkSlice (w := 1) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (6148914691236517205,6,[2,3,4,1,5],false) := mkSlice (w := 0) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (3435973836,6,[4,0,3,2],false) := mkSlice (w := 2) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (4042322160,6,[4,1,0,3],false) := mkSlice (w := 4) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (225176545447116,6,[2,5,0,3],false) := mkSlice (w := 2) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (264913582878960,6,[5,1,3,0],false) := mkSlice (w := 4) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (280375465148160,6,[2,5,1,0],false) := mkSlice (w := 8) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (12249977906276641280,6,[4,2,5,1],false) := mkSlice (w := 9) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (14757170082422194176,6,[2,5,0,3],false) := mkSlice (w := 18) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (65535,5,[1,3,0,2],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (281470681743360,5,[2,0,1,3],false) := mkSlice (w := 32) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (11574427654092267680,5,[4,5,1,3],false) := mkSlice (w := 5) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (3435921408,5,[0,2,3],false) := mkSlice (w := 18) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (186916976765440,5,[2,5,1],false) := mkSlice (w := 9) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (16557098929935,4,[1,0,3,5],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (4919131752989213764,4,[2,3,4,5],false) := mkSlice (w := 2) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (6124988953138320640,4,[2,1,4,5],false) := mkSlice (w := 8) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (17294086455919964160,4,[5,4,1,0],false) := mkSlice (w := 12) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (18446462598732840960,4,[2,0,1,3],false) := mkSlice (w := 48) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (52428,4,[3,0,2],false) := mkSlice (w := 2) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (2852170240,4,[4,1,2],false) := mkSlice (w := 9) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (2863267840,4,[1,2,3],false) := mkSlice (w := 17) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (3233857728,4,[4,0,3],false) := mkSlice (w := 6) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (4278190080,4,[1,2,0],false) := mkSlice (w := 24) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (176609055252640,4,[5,1,3],false) := mkSlice (w := 5) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (187647121162240,4,[2,1,3],false) := mkSlice (w := 33) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (225176545394688,4,[2,0,3],false) := mkSlice (w := 34) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (264913582817280,4,[3,0,1],false) := mkSlice (w := 36) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (11574427651397386240,4,[4,1,3],false) := mkSlice (w := 37) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (12249790989299875840,4,[2,5,1],false) := mkSlice (w := 25) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (13889313181676863488,4,[4,0,3],false) := mkSlice (w := 38) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (2694881440,3,[4,1,3],false) := mkSlice (w := 5) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (4026593280,3,[4,1,0],false) := mkSlice (w := 12) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (13245679143948,3,[0,3,5],false) := mkSlice (w := 2) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (93458488382720,3,[2,1,5],false) := mkSlice (w := 8) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (224300372118528,3,[0,5,2],true) := mkSlice (w := 10) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (263882790727680,3,[5,1,0],false) := mkSlice (w := 12) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (868068828377776128,3,[0,3,5],false) := mkSlice (w := 18) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (12297641732488560640,3,[2,1,3],false) := mkSlice (w := 49) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (14699749187159851008,3,[0,5,2],true) := mkSlice (w := 26) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (18374966859414961920,7,[4,2,5,1,0],false) := mkSlice (w := 8) stop_B s28_B s28_L (by decide +kernel)
def stop_Z : List SliceD := [(281470681808895,9,[2,5,1,0,3],false),(4294967295,8,[4,1,2,0,3],false),(12297829382473034410,8,[4,2,5,1,3],false),(14757395258967641292,8,[4,2,5,0,3],false),(18446462603027742720,8,[2,5,1,0,3],false),(17361641481138401520,7,[4,5,1,3,0],false),(4294901760,7,[2,1,0,3],false),(187647121205930,7,[5,2,1,3],false),(6148914691236517205,6,[2,3,4,1,5],false),(3435973836,6,[4,0,3,2],false),(4042322160,6,[4,1,0,3],false),(225176545447116,6,[2,5,0,3],false),(264913582878960,6,[5,1,3,0],false),(280375465148160,6,[2,5,1,0],false),(12249977906276641280,6,[4,2,5,1],false),(14757170082422194176,6,[2,5,0,3],false),(65535,5,[1,3,0,2],false),(281470681743360,5,[2,0,1,3],false),(11574427654092267680,5,[4,5,1,3],false),(3435921408,5,[0,2,3],false),(186916976765440,5,[2,5,1],false),(16557098929935,4,[1,0,3,5],false),(4919131752989213764,4,[2,3,4,5],false),(6124988953138320640,4,[2,1,4,5],false),(17294086455919964160,4,[5,4,1,0],false),(18446462598732840960,4,[2,0,1,3],false),(52428,4,[3,0,2],false),(2852170240,4,[4,1,2],false),(2863267840,4,[1,2,3],false),(3233857728,4,[4,0,3],false),(4278190080,4,[1,2,0],false),(176609055252640,4,[5,1,3],false),(187647121162240,4,[2,1,3],false),(225176545394688,4,[2,0,3],false),(264913582817280,4,[3,0,1],false),(11574427651397386240,4,[4,1,3],false),(12249790989299875840,4,[2,5,1],false),(13889313181676863488,4,[4,0,3],false),(2694881440,3,[4,1,3],false),(4026593280,3,[4,1,0],false),(13245679143948,3,[0,3,5],false),(93458488382720,3,[2,1,5],false),(224300372118528,3,[0,5,2],true),(263882790727680,3,[5,1,0],false),(868068828377776128,3,[0,3,5],false),(12297641732488560640,3,[2,1,3],false),(14699749187159851008,3,[0,5,2],true),(18374966859414961920,7,[4,2,5,1,0],false)]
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
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(0,[(0,2,3)]),(3,[(0,1,3)]),(3,[(0,3,4)]),(3,[(2,3,4)]),(2,[(0,1,3)]),(0,[(0,0,2)]),(0,[(0,2,4)]),(0,[(3,1,2)]),(3,[(0,1,4)]),(0,[(0,0,4)]),(3,[(2,1,4)]),(0,[(3,0,4)]),(3,[(1,1,2)]),(0,[(0,1,4)]),(0,[(3,1,4)]),(3,[(3,2,4)]),(2,[(2,1,3)]),(7,[(0,1,2)]),(0,[(0,2,3),(2,0,5)]),(14,[(2,1,3)]),(3,[(2,1,3)]),(3,[(3,3,4)]),(8,[(2,3,4)]),(4,[(0,0,4)]),(4,[(3,0,4)]),(8,[(2,0,2)]),(0,[(0,2,3),(0,0,5)]),(0,[(0,2,3),(1,0,5)]),(0,[(0,2,3),(0,4,5)]),(1,[(0,1,3),(0,4,5)]),(3,[(1,3,4)]),(1,[(0,1,3),(2,4,5)]),(0,[(0,2,3),(2,4,5)]),(0,[(0,2,4),(0,2,3)]),(0,[(3,1,2),(0,2,3)]),(0,[(0,0,4),(0,2,3)]),(0,[(3,0,4),(0,2,3)]),(0,[(0,1,4),(0,2,3)]),(0,[(3,1,4),(0,2,3)]),(4,[(0,0,3)]),(4,[(3,0,3)]),(47,[(0,1,3)]),(14,[(0,1,3)]),(14,[(3,1,3)]),(3,[(3,0,1),(0,3,4)]),(10,[(0,2,3)]),(11,[(3,0,3)]),(15,[(3,0,3)]),(2,[(0,1,3),(2,2,5)]),(0,[(0,0,2),(0,0,4)]),(1,[(0,1,4),(0,3,5)]),(1,[(0,1,4),(2,3,5)]),(0,[(0,2,4),(0,0,5)]),(0,[(0,2,4),(3,0,5)]),(0,[(0,2,4),(2,0,5)]),(0,[(0,0,4),(0,2,4)]),(0,[(0,1,4),(0,2,4)]),(0,[(3,1,2),(0,0,4)]),(0,[(0,0,4),(0,2,5)]),(0,[(0,0,4),(2,2,5)]),(0,[(0,0,4),(1,1,5)]),(0,[(0,0,4),(3,1,5)]),(3,[(1,1,3),(1,0,3)]),(19,[(1,0,1)]),(35,[(1,0,1)]),(20,[(2,0,2)]),(2,[(2,1,3),(3,0,5)]),(2,[(2,1,3),(1,0,3)]),(19,[(3,0,1)]),(3,[(2,1,3),(2,4,5)]),(3,[(2,1,3),(2,3,4)]),(3,[(3,3,4),(1,0,3)]),(3,[(3,0,1),(3,3,4)]),(6,[(0,1,2),(0,3,4)]),(1,[(0,1,3),(0,4,5),(0,1,4)]),(1,[(0,1,3),(0,1,4),(2,3,6)]),(14,[(1,1,3)]),(3,[(0,1,3),(1,3,4)]),(12,[(0,1,3)]),(4,[(0,2,3),(2,4,5)]),(37,[(1,0,1)]),(0,[(0,2,4),(0,2,3),(1,0,6)]),(0,[(0,2,3),(2,0,5),(2,4,6)]),(3,[(2,1,3),(1,3,4)]),(0,[(0,2,3),(0,2,4),(2,0,5)]),(0,[(3,1,2),(0,2,3),(2,0,6)]),(3,[(2,1,3),(1,1,2)]),(0,[(0,2,3),(0,1,4),(2,0,5)]),(0,[(3,1,4),(0,2,3),(2,0,6)]),(9,[(0,1,2)]),(0,[(3,1,2),(0,2,3),(0,4,6)]),(3,[(0,3,4),(1,1,2)]),(3,[(3,2,4),(0,3,4)]),(6,[(0,1,2),(1,3,4)]),(0,[(3,1,2),(0,2,3),(1,4,6)]),(3,[(1,3,4),(1,1,2)]),(0,[(3,1,2),(0,2,3),(3,4,6)]),(6,[(0,1,2),(3,3,4)]),(3,[(2,3,4),(1,1,2)]),(6,[(0,1,2),(2,3,4)]),(1,[(0,1,3),(2,4,5),(0,1,4)]),(0,[(0,2,4),(0,2,3),(2,4,6)]),(9,[(3,1,2)]),(0,[(3,1,2),(0,2,3),(2,4,6)]),(3,[(3,3,4),(1,1,2)]),(3,[(3,2,4),(3,3,4)]),(6,[(0,1,2),(0,0,3)]),(6,[(2,0,3),(0,1,2)]),(6,[(3,0,3),(0,1,2)]),(30,[(0,0,2)]),(1,[(0,1,3),(0,1,4),(1,5,6)]),(0,[(0,2,4),(0,0,5),(0,2,3)]),(0,[(0,2,4),(3,0,5),(0,2,3)]),(0,[(0,2,4),(0,0,4),(0,2,3)]),(0,[(0,2,4),(0,1,4),(0,2,3)]),(0,[(3,1,2),(0,0,4),(0,2,3)]),(0,[(3,1,2),(2,0,4),(0,2,3)]),(0,[(0,2,3),(0,0,4),(1,5,6)]),(6,[(0,0,2),(0,1,3)]),(12,[(0,1,2)]),(6,[(3,0,2),(0,1,3)]),(6,[(3,2,3),(0,1,3)]),(14,[(0,1,3),(1,2,4)]),(19,[(0,1,2)]),(13,[(0,0,2)]),(15,[(3,2,3)]),(6,[(0,1,3),(0,2,4)]),(0,[(0,2,4),(0,1,4),(0,0,5)]),(6,[(0,1,3),(3,0,4)]),(37,[(1,0,2)]),(6,[(3,0,3),(0,1,3)]),(0,[(0,2,4),(0,0,4),(2,2,6)]),(7,[(0,1,3),(0,2,4)]),(19,[(0,0,1)]),(6,[(3,0,2),(0,1,2),(0,1,3)]),(6,[(0,1,2),(3,2,3),(0,1,3)]),(6,[(0,1,2),(0,3,4),(0,1,3)]),(12,[(0,1,3),(0,1,2)]),(6,[(0,1,2),(3,0,4),(0,1,3)]),(12,[(3,0,2),(0,1,3)]),(3,[(2,1,3),(1,3,4),(1,1,2)]),(3,[(2,3,4),(2,1,3),(1,1,2)]),(9,[(2,1,2)]),(13,[(3,1,2),(0,2,3)]),(34,[(0,1,2)]),(6,[(0,1,2),(2,3,4),(0,1,3)]),(6,[(0,1,2),(0,1,3),(3,0,5)]),(6,[(3,0,3),(0,1,2),(0,1,3)]),(10,[(0,1,2),(1,0,4)]),(10,[(0,1,3),(1,0,4)]),(13,[(0,0,2),(1,1,4)]),(29,[(2,0,2)]),(10,[(0,1,2),(0,1,3),(1,0,5)]),(10,[(0,1,2),(0,1,3),(1,0,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,7,10,11,14,19,20,21,22,23,26,27,28,29,30,35,39,44,45,46,51,52,53,54,55,60,61,62],[0,1,2,4,5,6,8,9,12,13,15,16,17,18,24,25,31,32,33,34,36,37,38,40,41,42,43,47,48,49,50,56,57,58,59,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,128,1024,2048,16384,524288,1048576,2097152,4194304,8388608,67108864,134217728,268435456,536870912,1073741824,34359738368,549755813888,17592186044416,35184372088832,70368744177664,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,1152921504606846976,2305843009213693952,4611686018427387904]
def stop_QM : List Nat := [1,2,4,16,32,64,256,512,4096,8192,32768,65536,131072,262144,16777216,33554432,2147483648,4294967296,8589934592,17179869184,68719476736,137438953472,274877906944,1099511627776,2199023255552,4398046511104,8796093022208,140737488355328,281474976710656,562949953421312,1125899906842624,72057594037927936,144115188075855872,288230376151711744,576460752303423488,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 201 201 68719476735 28 36 68719476736 (ofL [68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[29,14,35,20,9,40,8,37,15,19,7,27,23,42,5,33],[3,31,41,2,44,10,66,6,24,55,36,170,89,72,49,125],[46,50,68,69,94,13,18,184,11,166,115,65,48,127,169,176],[120,136,21,63,0,172,67,90,112,57,78,110,216,51,62,205],[1,12,147,211,99,203,209,239,265,148,156,202,206,212,224,266],[267,270,204,208,213,214,215,217,218,219,264,269,284,287,319,34],[64,201,210,230,240,241,249,250,251,253,263,268,273,278,291,295],[301,331,332,4,59,180,207,225,226,237,254,258,260,277,280,289],[293,309,330,32,56,116,196,220,221,222,223,228,229,231,232,238],[242,244,246,248,252,255,256,257,259,261,271,274,275,279,281,285],[286,288,290,305,307,308,316,317,325,333,334,337,338,340,349,362],[364,365,612,28,77,79,117,119,158,233,235,243,262,272,276,283],[296,297,298,300,304,310,311,312,315,318,322,323,326,329,339,341],[346,348,350,351,360,126,146,183,199,234,247,282,294,302,313,320],[321,324,328,336,344,345,347,352,354,355,356,357,358,363,366,376],[377,380,382,520,521,522,529,531,535,606,22,45,76,98,109,153],[171,173,186,227,236,245,292,299,303,306,314]]
def stop_d_3 : List (List Nat) := [[w6,w7,w127,w74],[w141,w6,w127,w1],[w9,w25,w167,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 3 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w5,w2,w127,w74,w1],[w6,w7,w0,w74,w14],[w6,w7,w0,w74,w135],[w141,w6,w0,w1,w135],[w6,w2,w127,w74,w1],[w6,w7,w31,w55,w4],[w28,w0,w167,w3,w4],[w9,w25,w18,w3,w63],[w9,w16,w40,w13,w3],[w9,w40,w31,w1,w4],[w9,w6,w7,w20,w3],[w9,w6,w0,w311,w13],[w9,w267,w6,w7,w13],[w9,w6,w7,w0,w321],[w9,w6,w285,w7,w13],[w9,w6,w7,w0,w217],[w9,w6,w75,w25,w3],[w6,w0,w25,w167,w3],[w6,w0,w75,w132,w3],[w6,w0,w75,w166,w3],[w6,w7,w0,w323,w3],[w6,w7,w0,w308,w13],[w6,w16,w7,w0,w217],[w10,w6,w7,w8,w31],[w6,w7,w31,w24,w4],[w35,w7,w31,w1,w4],[w6,w7,w31,w0,w210],[w284,w7,w0,w24,w4],[w87,w5,w17,w98,w1],[w9,w2,w20,w18,w3],[w5,w2,w98,w20,w328]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 3) (nx := stop_x_3) (decHints stop_P 15 [3030749857695528495,187263961661415666]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 31 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w5,w2,w0,w74,w1,w135],[w5,w7,w8,w29,w15,w4],[w49,w183,w2,w0,w1,w4],[w5,w7,w0,w24,w15,w4],[w77,w6,w0,w1,w14,w4],[w77,w6,w7,w0,w13,w3],[w6,w78,w0,w1,w215,w4],[w6,w7,w0,w91,w14,w4],[w6,w78,w0,w1,w14,w4],[w6,w7,w0,w209,w1,w4],[w6,w42,w0,w1,w3,w218],[w59,w6,w7,w0,w13,w3],[w6,w7,w108,w0,w13,w3],[w6,w5,w7,w0,w20,w3],[w6,w5,w7,w8,w31,w4],[w6,w7,w0,w24,w3,w4],[w46,w7,w40,w0,w3,w4],[w46,w6,w7,w0,w14,w4],[w11,w46,w6,w7,w0,w4],[w46,w6,w0,w75,w3,w4],[w6,w7,w0,w1,w14,w138],[w6,w7,w0,w74,w3],[w141,w6,w0,w74,w1,w3],[w6,w2,w0,w74,w1,w135],[w33,w40,w0,w1,w14,w4],[w33,w7,w40,w0,w13,w3],[w265,w6,w7,w0,w1,w4],[w6,w7,w0,w131,w3],[w228,w6,w0,w1,w131,w3],[w6,w7,w110,w29,w3,w4],[w12,w7,w0,w29,w15,w4],[w6,w7,w8,w29,w15,w4],[w6,w7,w0,w55,w15,w4],[w6,w7,w8,w29,w14,w4],[w6,w7,w31,w29,w1,w4],[w6,w7,w0,w55,w14,w4],[w6,w7,w0,w163,w14,w4],[w6,w7,w0,w309,w1,w4],[w52,w6,w7,w0,w13,w3],[w10,w52,w6,w7,w0,w3],[w52,w7,w40,w0,w3,w4],[w49,w28,w2,w0,w18,w4],[w35,w2,w0,w1,w134,w4],[w28,w2,w0,w18,w15,w4],[w262,w28,w2,w0,w3,w4],[w28,w2,w0,w18,w134,w4],[w28,w0,w18,w3,w4,w63],[w19,w28,w0,w18,w3,w4],[w11,w28,w2,w0,w18,w4],[w6,w28,w7,w0,w13,w3],[w229,w9,w2,w0,w1,w4],[w49,w182,w2,w0,w1,w4],[w19,w23,w9,w1,w18,w3],[w9,w2,w25,w18,w3,w4],[w19,w23,w56,w9,w1,w3],[w9,w16,w40,w1,w3,w4],[w9,w40,w0,w1,w14,w4],[w9,w7,w40,w8,w3,w4],[w9,w7,w40,w0,w13,w3],[w9,w6,w7,w1,w3,w38],[w9,w6,w16,w7,w13,w3],[w48,w9,w6,w1,w14,w4],[w9,w6,w7,w31,w1,w4],[w9,w6,w7,w8,w13,w3],[w10,w9,w6,w7,w8,w3],[w9,w6,w7,w25,w3,w4],[w260,w9,w6,w7,w0,w13],[w9,w150,w6,w7,w0,w13],[w120,w9,w6,w7,w0,w13],[w9,w6,w25,w1,w3,w63],[w10,w22,w2,w0,w24,w3],[w35,w2,w0,w1,w214,w4],[w19,w6,w0,w68,w18,w3],[w248,w6,w7,w0,w3,w4],[w6,w7,w0,w18,w3,w38],[w6,w7,w0,w306,w3,w4],[w6,w7,w31,w0,w18,w4],[w6,w64,w7,w0,w18,w4],[w6,w7,w0,w132,w3,w4],[w6,w0,w25,w18,w3,w63],[w6,w0,w1,w132,w3,w63],[w6,w73,w75,w3,w4],[w6,w0,w1,w166,w3,w63],[w12,w7,w0,w24,w3,w4],[w12,w35,w7,w0,w3,w4],[w101,w7,w40,w0,w3,w4],[w19,w12,w6,w0,w68,w3],[w10,w12,w6,w7,w0,w14],[w10,w11,w12,w6,w7,w0],[w12,w6,w7,w0,w3,w38],[w86,w12,w6,w7,w0,w3],[w12,w6,w7,w31,w0,w4],[w12,w6,w64,w7,w0,w4],[w12,w6,w7,w107,w0,w4],[w149,w6,w7,w0,w3,w4],[w12,w6,w0,w25,w3,w63],[w6,w7,w0,w1,w15,w38],[w10,w6,w7,w8,w0,w15],[w6,w7,w0,w24,w15,w4],[w6,w7,w8,w54,w4],[w72,w7,w0,w15,w4],[w35,w7,w0,w1,w15,w4],[w35,w2,w54,w1,w4],[w6,w16,w40,w0,w13,w3],[w6,w40,w31,w0,w1,w4],[w6,w193,w7,w0,w13,w3],[w6,w7,w0,w1,w80,w38],[w6,w16,w7,w0,w20,w3],[w6,w7,w0,w1,w14,w38],[w6,w7,w0,w20,w1,w3],[w6,w7,w0,w20,w3],[w150,w6,w16,w7,w0,w13],[w180,w6,w16,w7,w0,w13],[w120,w6,w16,w7,w0,w13],[w148,w6,w0,w1,w14,w4],[w148,w6,w7,w8,w3,w4],[w86,w6,w0,w1,w14],[w177,w6,w7,w8,w3,w4],[w151,w7,w0,w1,w14,w4],[w6,w156,w7,w8,w3,w4],[w6,w156,w7,w0,w13,w3],[w6,w7,w8,w31,w1,w4],[w10,w6,w7,w8,w0,w14],[w6,w7,w0,w24,w14,w4],[w6,w7,w8,w31,w4],[w6,w72,w7,w0,w14,w4],[w35,w7,w0,w1,w14,w4],[w32,w6,w7,w31,w1,w4],[w6,w7,w31,w0,w1,w220],[w10,w6,w7,w31,w0,w1],[w6,w7,w0,w24,w13,w3],[w10,w6,w7,w0,w24,w3],[w6,w7,w8,w34,w24,w4],[w150,w6,w7,w0,w24,w4],[w120,w6,w7,w0,w24,w4],[w6,w7,w34,w0,w24,w4],[w11,w6,w7,w0,w24,w4],[w11,w6,w72,w7,w0,w4],[w35,w7,w0,w1,w113,w4],[w10,w6,w64,w7,w0,w1],[w6,w7,w0,w213,w3,w4],[w6,w0,w24,w75,w3,w4],[w6,w72,w0,w75,w3,w4],[w35,w2,w54,w1,w113,w4],[w6,w0,w75,w25,w1,w3],[w6,w0,w75,w25,w3],[w6,w2,w0,w1,w130,w3],[w46,w5,w2,w0,w20,w3],[w46,w5,w125,w2,w0,w3],[w9,w5,w2,w20,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 31) (nx := stop_x_4) (decHints stop_P 261 [13516163235925997103,1977678504436732706,5449627629661397518,13165164794726019570,8909229339990816433,4013239036339175168,16698677892883738911,1090013987174331377,1733651725009744699,13488839929626688271,2274865504106445091,17370297999578757434,2236482517865340801,13054578907840238072,1043440980952674992,5995796396976180789,12885598667904890805,5708082947478893031,2453418411922569485,337983141128732912,14175524802486644928,3141598929025489392,10618425508014836843,14122232015393779907,6417158144407208757,13023740750964014901,13056039987891982164,13888291743696793751,2521351193776]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w87,w5,w17,w0,w1,w136],[w5,w17,w2,w98,w20,w1],[w5,w2,w0,w20,w1,w327],[w5,w2,w204,w34,w20,w1],[w5,w2,w98,w20,w1,w39],[w12,w5,w2,w0,w20,w3],[w9,w6,w2,w20,w1,w3],[w6,w2,w0,w20,w18,w3],[w12,w6,w2,w0,w20,w3],[w87,w6,w0,w20,w1,w3],[w87,w5,w7,w0,w20,w3],[w5,w2,w98,w0,w20,w1],[w5,w2,w98,w20,w1],[w51,w5,w7,w0,w20,w3],[w10,w5,w7,w2,w8,w31],[w5,w7,w2,w31,w0,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 31) (nx := stop_x_4) (decHints stop_P 39 [886524540171654649,2486822689767215116,14919313190667993280,16488346296995548400,10220092338672]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 166 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w46,w5,w7,w2,w0,w3,w4],[w11,w46,w5,w2,w0,w1,w4],[w5,w2,w0,w74,w1,w3],[w5,w2,w0,w1,w131,w3],[w12,w5,w2,w0,w55,w3,w4],[w5,w7,w0,w29,w1,w15,w4],[w5,w2,w8,w29,w1,w15,w4],[w5,w2,w54,w29,w1,w4],[w5,w2,w0,w55,w1,w15,w4],[w6,w5,w7,w8,w29,w3,w4],[w6,w5,w7,w0,w55,w3,w4],[w52,w6,w5,w7,w0,w3,w4],[w12,w28,w5,w2,w0,w3,w4],[w28,w5,w2,w0,w1,w15,w4],[w32,w9,w5,w2,w1,w15,w4],[w9,w5,w2,w54,w1,w4],[w10,w9,w5,w2,w0,w1,w15],[w9,w6,w5,w7,w8,w3,w4],[w9,w6,w5,w7,w0,w13,w3],[w49,w28,w5,w2,w0,w1,w4],[w241,w28,w2,w0,w1,w3,w4],[w28,w5,w2,w0,w1,w134,w4],[w11,w28,w5,w2,w0,w1,w4],[w49,w27,w9,w2,w0,w1,w4],[w49,w32,w9,w5,w2,w1,w4],[w10,w49,w9,w5,w2,w0,w1],[w9,w183,w2,w0,w1,w3,w4],[w11,w27,w9,w2,w0,w1,w4],[w27,w9,w2,w1,w3,w4,w26],[w23,w27,w9,w2,w1,w3,w4],[w9,w189,w5,w2,w1,w3,w4],[w9,w5,w2,w25,w1,w3,w4],[w59,w5,w2,w1,w3,w4,w26],[w184,w5,w2,w0,w1,w3,w4],[w12,w5,w2,w0,w68,w3,w4],[w12,w6,w5,w7,w0,w14,w4],[w11,w12,w6,w5,w7,w0,w4],[w12,w64,w5,w2,w0,w1,w4],[w149,w5,w2,w0,w1,w3,w4],[w12,w5,w2,w0,w25,w3,w4],[w6,w5,w7,w8,w0,w15,w4],[w5,w2,w0,w24,w1,w15,w4],[w35,w5,w2,w0,w1,w15,w4],[w6,w5,w7,w0,w68,w3,w4],[w6,w154,w0,w1,w3,w4],[w53,w6,w0,w13,w1,w3],[w77,w6,w7,w0,w1,w3,w4],[w6,w21,w7,w0,w1,w14,w4],[w11,w6,w21,w7,w0,w1,w4],[w6,w21,w7,w0,w13,w3],[w6,w78,w0,w1,w3,w4],[w6,w7,w0,w91,w3,w4],[w6,w78,w7,w0,w1,w3,w4],[w47,w6,w7,w0,w1,w14,w4],[w6,w157,w42,w0,w1,w3,w4],[w176,w6,w42,w0,w1,w3,w4],[w170,w6,w42,w0,w1,w3,w4],[w11,w6,w42,w0,w1,w4],[w6,w42,w0,w1,w3,w4,w26],[w23,w6,w42,w0,w1,w3,w4],[w6,w2,w0,w1,w212,w3,w4],[w27,w88,w2,w0,w1,w3,w4],[w6,w7,w0,w99,w3,w4],[w59,w6,w7,w0,w1,w3,w4],[w22,w6,w7,w0,w1,w14,w4],[w22,w6,w0,w1,w3,w4,w81],[w43,w22,w6,w0,w1,w3,w4],[w22,w6,w7,w8,w0,w3,w4],[w11,w22,w6,w7,w0,w1,w4],[w22,w6,w7,w0,w13,w3],[w6,w7,w108,w0,w1,w3,w4],[w43,w41,w6,w0,w1,w3,w4],[w41,w6,w7,w8,w0,w3,w4],[w41,w6,w7,w0,w13,w3],[w6,w5,w7,w0,w1,w3,w38],[w6,w5,w16,w7,w0,w13,w3],[w6,w5,w0,w61,w1,w14,w4],[w6,w5,w7,w8,w61,w3,w4],[w86,w6,w5,w7,w0,w1,w3],[w48,w6,w5,w0,w1,w14,w4],[w37,w6,w5,w7,w8,w3,w4],[w37,w6,w5,w7,w0,w13,w3],[w6,w5,w7,w8,w0,w14,w4],[w6,w5,w7,w31,w0,w1,w4],[w6,w5,w7,w0,w24,w3,w4],[w57,w6,w7,w8,w0,w3,w4],[w11,w6,w5,w7,w8,w0,w4],[w6,w64,w5,w7,w0,w1,w4],[w6,w5,w7,w107,w0,w1,w4],[w6,w5,w7,w0,w25,w3,w4],[w6,w2,w0,w24,w1,w3,w4],[w5,w7,w2,w0,w24,w3,w4],[w6,w97,w8,w0,w1,w3,w4],[w35,w5,w2,w0,w1,w113,w4],[w10,w6,w64,w5,w2,w0,w1],[w187,w5,w2,w0,w1,w3,w4],[w46,w6,w7,w2,w0,w3,w4],[w46,w6,w7,w0,w3,w4],[w46,w6,w0,w1,w3,w4,w63],[w19,w46,w6,w0,w1,w3,w4],[w11,w46,w6,w2,w0,w1,w4],[w6,w7,w0,w1,w3,w138],[w6,w2,w0,w74,w1,w3],[w19,w33,w0,w1,w18,w3,w4],[w11,w33,w2,w0,w1,w18,w4],[w33,w7,w40,w0,w1,w3,w4],[w33,w6,w7,w0,w1,w14,w4],[w11,w33,w6,w7,w0,w1,w4],[w33,w6,w7,w0,w13,w3],[w6,w2,w0,w1,w131,w3],[w266,w6,w2,w0,w1,w3],[w6,w7,w0,w29,w18,w3,w4],[w6,w2,w110,w29,w1,w3,w4],[w6,w2,w0,w55,w18,w3,w4],[w12,w2,w0,w29,w1,w15,w4],[w12,w6,w7,w0,w29,w3,w4],[w12,w6,w2,w0,w55,w3,w4],[w6,w7,w0,w29,w1,w15,w4],[w6,w2,w8,w29,w1,w15,w4],[w6,w2,w54,w29,w1,w4],[w6,w2,w0,w55,w1,w15,w4],[w6,w16,w7,w29,w1,w3,w4],[w6,w7,w0,w29,w1,w14,w4],[w6,w7,w8,w29,w1,w3,w4],[w6,w7,w8,w29,w3,w4],[w6,w7,w0,w55,w1,w3,w4],[w6,w7,w0,w55,w3,w4],[w6,w7,w0,w163,w3,w4],[w118,w6,w7,w0,w1,w14,w4],[w52,w6,w7,w0,w1,w3,w4],[w52,w6,w7,w0,w3,w4],[w19,w52,w6,w0,w1,w3,w4],[w52,w6,w2,w0,w13,w1,w3],[w10,w52,w6,w2,w0,w1,w3],[w9,w6,w194,w0,w1,w3,w4],[w49,w6,w28,w2,w0,w1,w4],[w9,w28,w2,w0,w18,w3,w4],[w28,w35,w2,w0,w1,w3,w4],[w6,w28,w2,w0,w18,w3,w4],[w28,w2,w0,w18,w3,w4],[w12,w6,w28,w2,w0,w3,w4],[w6,w28,w2,w0,w1,w15,w4],[w6,w28,w2,w0,w1,w134,w4],[w6,w28,w7,w0,w1,w3,w4],[w19,w6,w28,w0,w1,w3,w4],[w11,w6,w28,w2,w0,w1,w4],[w6,w28,w2,w0,w13,w1,w3],[w10,w6,w28,w2,w0,w1,w3],[w9,w6,w2,w54,w1,w4],[w49,w9,w2,w0,w1,w18,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 848 [2172829463107083008,556826920235611695,13236925860330799608,11054945633558025910,4048773655082897019,2186875519926515323,8904627703461018491,12712389819734629891,8884653150570773311,2787975151327326915,2265858170104611598,2860774669787555760,2673821023993885106,1016408005421439806,7728443284256727264,16150651482325856543,12876269738176217362,11812943897833837041,12965864296521211395,17294700095353446523,12750676670434640769,16101204854825873531,3180662156077102512,2536124736396604411,13200526260041822131,3978176157925109760,2447068143944794131,4326599818705363187,11191533503135846672,2169784209376857139,3581214293458092059,7868265422773100089,10516870268976930669,7615286274060511,1288875818627303711,14065509580174733745,1953466137377387973,17546931288799973809,1232594525812294412,12969155233793676059,10860064600785362751,1221778278598667051,16156680952502204539,123995568424948144,8922179388135375280,5694274921544163195,2513556149402394668,6134549020363907511,2483705469484079991,9101523605546787255,13975262438122005022,15128506989245021247,9485702590324772083,1949497921576837836,26741978241769233,13636674388002714398,4539658227169299969,12686106887618168762,4550606042716702193,800263191633377210,3391125930289328359,2734056278668288568,16715025763248646867,6155131184113317939,8863348015951997819,13726825960028666668,9217165479691879127,391867047815126271,125202072676909919,16714284224278823728,16179249885974823116,8927242776445260208,4485368690300715488,18162942236643161183,11740886311615133074,18162771068215204795,6866998999660041618,7348668086420372949,13537105778976952797,16986223048040357819,6847995583842438144,6848901052426648375,11218663417034460040,12746729919366611699,8887145208137365847,17637608031469829205,5901]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w49,w56,w9,w2,w0,w1,w4],[w49,w9,w6,w7,w0,w1,w4],[w49,w32,w9,w6,w2,w1,w4],[w10,w49,w9,w6,w2,w0,w1],[w9,w2,w0,w1,w18,w15,w4],[w9,w6,w7,w0,w18,w3,w4],[w19,w9,w0,w1,w18,w3,w4],[w11,w9,w2,w0,w1,w18,w4],[w9,w2,w1,w18,w3,w4,w26],[w23,w9,w2,w1,w18,w3,w4],[w9,w182,w2,w0,w1,w3,w4],[w19,w56,w9,w0,w1,w3,w4],[w11,w56,w9,w2,w0,w1,w4],[w56,w9,w2,w1,w3,w4,w26],[w23,w56,w9,w2,w1,w3,w4],[w9,w12,w6,w7,w0,w3,w4],[w9,w6,w7,w0,w1,w15,w4],[w32,w9,w6,w2,w1,w15,w4],[w10,w9,w6,w2,w0,w1,w15],[w9,w7,w40,w0,w1,w3,w4],[w9,w6,w16,w7,w1,w3,w4],[w48,w9,w6,w7,w1,w3,w4],[w9,w6,w7,w0,w1,w14,w4],[w9,w6,w7,w8,w1,w3,w4],[w9,w6,w7,w8,w3,w4],[w32,w9,w6,w7,w1,w3,w4],[w11,w9,w6,w7,w0,w1,w4],[w9,w6,w7,w1,w3,w4,w26],[w23,w9,w6,w7,w1,w3,w4],[w9,w6,w7,w0,w13,w1,w3],[w9,w6,w7,w0,w13,w3],[w10,w9,w6,w7,w0,w1,w3],[w19,w9,w6,w8,w1,w3,w4],[w19,w23,w9,w6,w1,w3],[w9,w6,w2,w8,w13,w1,w3],[w10,w9,w6,w2,w8,w1,w3],[w9,w6,w189,w2,w1,w3,w4],[w9,w6,w2,w25,w1,w3,w4],[w19,w59,w6,w0,w1,w3,w4],[w32,w59,w6,w2,w1,w3,w4],[w59,w6,w2,w1,w3,w4,w26],[w59,w6,w2,w0,w13,w1,w3],[w10,w59,w6,w2,w0,w1,w3],[w19,w23,w22,w6,w0,w1,w3],[w19,w10,w22,w6,w0,w1,w3],[w22,w2,w0,w24,w1,w3,w4],[w10,w22,w6,w2,w8,w0,w3],[w22,w35,w2,w0,w1,w3,w4],[w10,w11,w22,w6,w2,w0,w1],[w184,w6,w2,w0,w1,w3,w4],[w43,w10,w22,w6,w0,w1,w3],[w6,w7,w0,w18,w15,w4],[w171,w6,w2,w0,w1,w15],[w6,w7,w0,w18,w3,w4,w62],[w19,w6,w0,w1,w18,w3,w62],[w6,w2,w0,w68,w18,w3,w4],[w6,w16,w7,w0,w18,w3,w4],[w48,w6,w7,w0,w18,w3,w4],[w6,w7,w0,w18,w14,w4],[w43,w6,w7,w0,w18,w3,w4],[w6,w7,w110,w0,w3,w4],[w11,w6,w7,w0,w18,w4],[w6,w7,w0,w18,w3,w4,w26],[w23,w6,w7,w0,w18,w3,w4],[w19,w6,w110,w0,w1,w3,w4],[w19,w23,w6,w0,w1,w18,w3],[w6,w64,w2,w0,w1,w18,w4],[w88,w2,w0,w1,w18,w3,w4],[w6,w2,w0,w25,w18,w3,w4],[w6,w2,w0,w1,w132,w3,w4],[w19,w6,w73,w0,w1,w3,w4],[w11,w6,w2,w73,w1,w4],[w6,w2,w73,w1,w3,w4,w26],[w6,w73,w1,w3,w4,w63],[w19,w6,w2,w73,w1,w3,w4],[w19,w6,w73,w1,w3,w4],[w227,w6,w2,w73,w1,w4],[w6,w2,w73,w1,w3,w4,w332],[w19,w23,w56,w6,w0,w1,w3],[w6,w2,w0,w1,w166,w3,w4],[w56,w88,w2,w0,w1,w3,w4],[w12,w2,w0,w24,w1,w3,w4],[w52,w12,w6,w7,w0,w3,w4],[w12,w35,w2,w0,w1,w3,w4],[w142,w12,w6,w7,w0,w3,w4],[w101,w6,w7,w0,w3,w4],[w19,w101,w6,w0,w1,w3,w4],[w12,w6,w2,w0,w68,w3,w4],[w115,w12,w6,w7,w0,w3,w4],[w115,w19,w12,w6,w0,w1,w3],[w12,w6,w7,w0,w15,w4],[w12,w6,w7,w0,w3,w4,w62],[w19,w12,w6,w0,w1,w3,w62],[w12,w6,w7,w0,w1,w14,w4],[w12,w6,w0,w1,w3,w4,w81],[w43,w12,w6,w0,w1,w3,w4],[w12,w6,w7,w8,w0,w3,w4],[w32,w12,w6,w7,w0,w3,w4],[w11,w12,w6,w7,w0,w1,w4],[w12,w6,w7,w0,w13,w3],[w10,w12,w6,w7,w0,w3,w4],[w10,w12,w6,w7,w0,w3],[w12,w6,w7,w40,w0,w3,w4],[w12,w7,w40,w0,w3,w4],[w12,w6,w16,w7,w0,w3,w4],[w12,w6,w7,w0,w61,w3,w4],[w48,w12,w6,w7,w0,w3,w4],[w37,w12,w6,w7,w0,w3,w4],[w12,w6,w7,w0,w14,w4],[w12,w6,w7,w0,w3,w4,w81],[w43,w12,w6,w7,w0,w3,w4],[w11,w12,w6,w7,w0,w4],[w12,w6,w7,w0,w3,w4,w26],[w23,w12,w6,w7,w0,w3,w4],[w19,w23,w12,w6,w0,w1,w3],[w19,w10,w12,w6,w0,w1,w3],[w12,w6,w2,w8,w0,w13,w3],[w12,w6,w64,w2,w0,w1,w4],[w10,w11,w12,w6,w2,w0,w1],[w149,w6,w2,w0,w1,w3,w4],[w12,w6,w2,w0,w25,w3,w4],[w43,w10,w12,w6,w0,w1,w3],[w6,w16,w7,w0,w1,w15,w4],[w48,w6,w7,w0,w1,w15,w4],[w6,w7,w8,w0,w1,w15,w4],[w6,w7,w8,w0,w15,w4],[w50,w6,w7,w0,w15,w4],[w32,w6,w7,w0,w1,w15,w4],[w6,w7,w54,w0,w1,w4],[w10,w6,w7,w0,w1,w15],[w6,w2,w0,w24,w1,w15,w4],[w6,w2,w8,w54,w1,w4],[w10,w6,w2,w8,w0,w1,w15],[w6,w159,w0,w1,w15,w4],[w6,w2,w0,w1,w326,w4],[w140,w6,w2,w0,w1,w15],[w72,w2,w0,w1,w15,w4],[w6,w84,w0,w1,w15,w4],[w6,w2,w0,w1,w15,w114],[w6,w35,w2,w0,w1,w15,w4],[w35,w2,w0,w1,w15,w4],[w6,w2,w0,w305,w1,w4],[w32,w6,w2,w54,w1,w4],[w238,w6,w54,w0,w1,w4],[w6,w2,w54,w0,w1,w333],[w10,w6,w2,w54,w0,w1],[w43,w10,w6,w0,w1,w15],[w6,w7,w0,w68,w1,w3,w4],[w6,w7,w0,w68,w3,w4],[w19,w6,w0,w68,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 1151 [6322142710622305583,3200713256961773045,2814174475019058419,16352717514426488187,17506612913595616047,1004421077344542690,3718665779972272331,4014673725661580792,6857680011018730387,5695750733492975292,12910414471102195185,14929321821372121913,58827306914492703,6606867743265330475,9276046691345848757,18559902391950531,13526909128642981922,121926128882479611,15416835259499880238,1035550836339514299,10599555210050272270,144153262408061170,11215649926279987758,14776234725613482773,5437567968412128804,10602031770687132168,13333786774558298144,12866572337708137396,12846184654108720374,1023936571944703696,5418843243523060635,4540206835012330315,17580653207157346817,17311752919851207446,2662642289988396000,18148114461713728299,5959277534994566915,5828502562079880491,1095838344849073139,2805745867247803454,2318985330534972209,1006984091816223472,17469220302595498235,17365511685556973622,3833672644460620885,17658063482516773787,6128003887036847370,6192729523244174988,17671620451137948427,6435679191927436272,1364625906651953759,15307546494626713903,7998486404835316026,2309882293269934517,3389803901026894338,3875796293665689138,16189731728048370271,7417640651064487713,5789112476391424011,12473641611469893935,1463401657934217779,8192077412237901838,1094851584217652784,868617693872222455,12731746562749773583,1950396307150474768,6634084912833193715,12760227864857623251,4238363339437321010,17802638280071640943,12479478609461975859,15216424556531777763,1153215120848916026,12658867540194471179,242068845045365457,16069127147363611711,17494350606703273360,6409187710586520148,14343695442910245121,4157300797686643513,10307749100763704187,14448455472100658423,17993456695861950901,6633297846319297928,12634037562267371955,12880540655726211506,3941629553150211767,10338955288296069461,16398484305076648792,10931213696563884464,5995834095588659091,12746607576096930574,4014835353333422423,6791348745130429246,16378267153707773276,3698567567091152821,5425604127964991387,9706160259838894933,3254681322891655091,1006471837782854670,7724533709116484924,8887059589795375995,13814712407839951902,13166189083216155991,6155103371311826871,6247589357272257899,12746729936979196825,6320121856021157207,3255393876333541305,8897872304042245017,5412925677713731817,15657659737652379407,17294428868219900050,13591584408159865801,10132851175845209812,15123665921898269454,4477903843850711046,78702685]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w6,w7,w0,w165,w3,w4],[w6,w16,w40,w0,w1,w3,w4],[w6,w40,w0,w1,w14,w4],[w6,w193,w7,w0,w1,w3,w4],[w6,w7,w40,w8,w0,w3,w4],[w6,w7,w40,w0,w13,w3],[w6,w16,w7,w0,w1,w80,w4],[w6,w16,w7,w0,w1,w3,w38],[w6,w7,w0,w1,w3,w38],[w121,w6,w16,w7,w0,w1,w3],[w6,w16,w7,w0,w1,w14,w4],[w11,w6,w16,w7,w0,w1,w4],[w6,w16,w7,w0,w13,w1,w3],[w6,w16,w7,w0,w13,w3],[w10,w6,w16,w7,w0,w1,w3],[w148,w6,w7,w0,w1,w3,w4],[w6,w0,w61,w1,w14,w4],[w6,w7,w8,w61,w3,w4],[w86,w6,w7,w0,w1,w3],[w151,w7,w0,w1,w3,w4],[w48,w6,w7,w0,w1,w14,w4],[w48,w6,w0,w1,w14,w4],[w6,w156,w7,w0,w1,w3,w4],[w37,w6,w7,w8,w3,w4],[w37,w6,w7,w0,w13,w3],[w6,w7,w8,w0,w1,w14,w4],[w6,w7,w8,w0,w14,w4],[w50,w6,w7,w0,w14,w4],[w32,w6,w7,w0,w1,w14,w4],[w6,w7,w31,w0,w1,w4],[w10,w6,w7,w0,w1,w14],[w6,w7,w0,w24,w1,w3,w4],[w11,w6,w7,w8,w0,w1,w4],[w6,w7,w8,w0,w13,w3],[w10,w6,w7,w8,w0,w3],[w6,w7,w8,w0,w24,w3,w4],[w6,w7,w0,w24,w3,w4],[w175,w6,w7,w8,w0,w3,w4],[w11,w6,w7,w8,w0,w4],[w6,w72,w7,w0,w3,w4],[w11,w50,w6,w7,w0,w4],[w6,w35,w7,w0,w1,w3,w4],[w35,w7,w0,w1,w3,w4],[w6,w64,w7,w0,w1,w4],[w6,w7,w107,w0,w1,w4],[w10,w11,w6,w7,w0,w1],[w88,w6,w7,w0,w1,w3,w4],[w6,w106,w7,w0,w1,w3,w4],[w6,w7,w0,w25,w1,w3,w4],[w6,w7,w0,w25,w3,w4],[w19,w6,w0,w24,w1,w3,w4],[w19,w6,w72,w0,w1,w3,w4],[w19,w6,w122,w0,w1,w3],[w6,w7,w2,w0,w24,w3,w4],[w44,w6,w2,w0,w24,w3,w4],[w245,w6,w0,w24,w1,w3,w4],[w6,w0,w24,w1,w3,w4,w63],[w11,w6,w2,w0,w24,w1,w4],[w6,w2,w0,w24,w13,w1,w3],[w10,w6,w2,w0,w24,w1,w3],[w6,w72,w7,w2,w0,w3,w4],[w6,w72,w0,w1,w3,w4,w63],[w11,w6,w72,w2,w0,w1,w4],[w6,w84,w0,w1,w216,w4],[w11,w6,w84,w0,w1,w4],[w6,w35,w2,w0,w1,w113,w4],[w52,w35,w2,w0,w1,w3,w4],[w35,w2,w0,w1,w113,w4],[w10,w6,w64,w2,w0,w1],[w187,w6,w2,w0,w1,w3,w4],[w6,w2,w0,w1,w213,w3,w4],[w6,w0,w25,w1,w3,w63],[w43,w6,w122,w0,w1,w3],[w10,w261,w6,w2,w1,w3],[w11,w21,w42,w2,w0,w1,w4],[w185,w5,w7,w2,w0,w13,w3],[w41,w77,w2,w0,w1,w3,w4],[w77,w5,w2,w0,w1,w14,w4],[w77,w5,w7,w2,w0,w13,w3],[w41,w21,w2,w0,w1,w14,w4],[w41,w21,w7,w2,w0,w13,w3],[w5,w78,w2,w0,w1,w215,w4],[w5,w7,w2,w0,w91,w14,w4],[w5,w78,w2,w0,w1,w14,w4],[w5,w7,w2,w0,w209,w1,w4],[w27,w36,w2,w0,w1,w3,w39],[w36,w5,w2,w0,w20,w1,w3],[w59,w42,w2,w0,w1,w3,w4],[w5,w42,w2,w0,w1,w3,w218],[w5,w290,w2,w0,w1,w3,w4],[w27,w33,w2,w0,w1,w3,w39],[w27,w83,w33,w2,w0,w1,w3],[w5,w17,w2,w0,w1,w130,w3],[w27,w5,w2,w0,w1,w130,w3],[w5,w2,w0,w1,w130,w3],[w27,w5,w2,w0,w20,w1,w3],[w249,w5,w17,w2,w0,w1,w3],[w46,w5,w2,w0,w1,w3,w39],[w83,w46,w5,w2,w0,w1,w3],[w33,w5,w2,w0,w20,w1,w3],[w33,w5,w125,w2,w0,w1,w3],[w70,w5,w2,w0,w1,w3,w39],[w70,w83,w5,w2,w0,w1,w3],[w5,w16,w2,w0,w20,w1,w3],[w5,w2,w0,w1,w319,w3],[w5,w16,w125,w2,w0,w1,w3],[w70,w5,w2,w0,w1,w80,w4],[w70,w5,w2,w0,w1,w3,w38],[w70,w121,w5,w2,w0,w1,w3],[w5,w2,w0,w1,w80,w38],[w10,w5,w16,w2,w0,w1,w80],[w5,w2,w0,w20,w1,w3],[w87,w5,w17,w0,w20,w1,w3],[w5,w17,w2,w0,w20,w1,w136],[w174,w5,w17,w2,w0,w20,w1],[w5,w2,w8,w34,w1,w39],[w5,w2,w8,w0,w20,w1,w3],[w5,w2,w0,w1,w317,w3],[w5,w2,w34,w0,w20,w1],[w11,w5,w2,w0,w20,w1],[w5,w2,w0,w20,w1,w136,w39],[w6,w5,w2,w0,w20,w1,w3],[w6,w2,w0,w20,w1,w3],[w45,w2,w0,w20,w1,w3],[w276,w5,w2,w0,w20,w1,w3],[w230,w5,w2,w0,w20,w1,w3],[w5,w106,w2,w0,w20,w1,w3],[w87,w5,w2,w0,w20,w1,w3],[w5,w7,w2,w0,w20,w1,w3],[w5,w7,w2,w0,w20,w3],[w44,w5,w2,w0,w20,w3],[w5,w2,w204,w0,w20,w1,w3],[w232,w5,w2,w0,w20,w1,w3],[w5,w2,w0,w20,w1,w136],[w174,w5,w2,w0,w20,w1],[w48,w59,w5,w2,w1,w3,w4],[w59,w5,w7,w2,w0,w13,w3],[w12,w22,w5,w2,w0,w14,w4],[w22,w5,w2,w0,w1,w3,w38],[w86,w22,w5,w2,w0,w1,w3],[w22,w5,w2,w31,w0,w1,w4],[w22,w5,w107,w2,w0,w1,w4],[w5,w7,w2,w108,w0,w13,w3],[w41,w5,w2,w0,w1,w3,w38],[w41,w5,w2,w31,w0,w1,w4],[w5,w2,w294,w0,w1,w3,w4],[w70,w5,w2,w0,w1,w14,w4],[w70,w5,w7,w2,w0,w13,w3],[w51,w5,w7,w0,w1,w80,w4],[w51,w5,w7,w0,w1,w3,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 1211 [868614193310014225,504433431197065851,4147546031006282011,16414542356878967795,9228213373499650739,194223206522744947,14798779949266475856,17522136926227730741,3519859919755608300,11284953889778144043,17315099149905532659,10337715454070956710,8453296866004436150,504606532096537783,7276912966439591824,47551709157273801,6845974524894190393,751819847490924750,3724211431770295183,2166177596237876739,15632701394605641220,13386583469625903983,13295156875292228018,17631841800307288962,372493334971362246,305685329645349675,2162490621274300958,3106923759621057323,3670680480324264491,17511981102262378619,14707645819297700658,14756529831210172643,11199162653451007161,6639662376966474907,6102196027073430465,3099982545244459232,12889349412848250645,13099760425575879474,11277541417925083826,11199027989318267691,13302377348704353951,13085639855583115698,12910468943444301561,5997020861655278473,17914063414204046837,13289889463895272407,4309704046856893247,5961865143343922559,17695381042576787861,10902984451904335864,5560594682140136222,3428250107733020217,12760671604999188737,3517063970653168625,16370023004429791968,8356271061845872129,3130075927943280943,17367379290925117599,17488250789933737446,9259272127113191274,14390500109786869768,5787265366167506012,3581859105687687392,1868997372869293375,17308788420313710387,5112163933069771543,919753586380685999,7748569468719341040,3110673367058664555,16847065265883368499,17491895975482566640,9814356823099869210,16152488880132375225,17519628394092374001,9224079109791350852,5328918353190854771,8408432574563664959,1161936430743193312,2170930780709072655,2918334915383593739,573736021040107266,698228397682587199,2175659871877324555,6684244954343138133,13237041596024881934,5480367523434512305,15258441056331299247,17856666638325845490,9264607558164755324,14235655178828138995,405054240604599472,1083972496777153312,12733679635276113087,14773789313659498743,4680906993179572487,4269149577870021040,18108811034507737935,180408838737834866,13470301678439543007,7633613523186090722,17568739885039451936,17958086681664621673,16111029854916313357,14875623727976464,11063637862548627490,14560383658136390989,6133347167976033776,16068944685473026528,12682734709084390848,5425593698758818052,17315001386787605935,16930121860850256962,5407973177766642869,17419655009156591842,17337153086661883421,2450603663732477864,2315495673949111776,7052524797569577152,2243422956928168137,5407747846475321098,4405165900443295216,986089358407812832,9581495120390309040,17349131634529082892,14174005803115875371,17632921092734891184,2286583296558378818,6828357216309563442,14202947708943671291,360192]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w51,w5,w16,w7,w0,w13,w3],[w51,w5,w7,w0,w1,w14,w4],[w51,w5,w7,w0,w13,w3],[w5,w7,w2,w0,w1,w80,w38],[w5,w16,w7,w2,w0,w20,w3],[w5,w7,w2,w0,w1,w14,w38],[w5,w2,w0,w1,w14,w38],[w179,w5,w16,w2,w1,w3,w4],[w179,w5,w2,w1,w3,w4],[w10,w5,w16,w2,w0,w1,w14],[w190,w5,w2,w0,w1,w14,w4],[w5,w2,w31,w61,w1,w4],[w86,w5,w2,w0,w1,w14],[w177,w5,w7,w2,w8,w3,w4],[w104,w5,w2,w0,w1,w14,w4],[w104,w7,w2,w0,w1,w14,w4],[w104,w2,w0,w1,w14,w4],[w5,w158,w7,w0,w1,w14,w4],[w102,w5,w2,w0,w1,w14,w4],[w102,w5,w7,w2,w0,w13,w3],[w37,w5,w2,w31,w1,w4],[w172,w102,w5,w2,w0,w1,w4],[w5,w7,w2,w8,w31,w1,w4],[w10,w5,w7,w2,w8,w0,w14],[w5,w7,w2,w8,w31,w4],[w96,w7,w2,w0,w1,w14,w4],[w32,w5,w7,w2,w31,w1,w4],[w237,w5,w7,w31,w0,w1,w4],[w5,w7,w2,w31,w0,w1,w220],[w10,w5,w7,w2,w31,w0,w1],[w96,w2,w0,w1,w14,w4],[w11,w5,w97,w2,w0,w1,w4],[w5,w2,w8,w34,w1,w38],[w5,w2,w0,w20,w25,w1,w3],[w5,w2,w0,w75,w25,w1,w3],[w5,w2,w0,w75,w25,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 166) (nx := stop_x_5) (decHints stop_P 208 [14101348710920745648,2368625308615160240,751833220822015499,5407792151126607231,3100494543863960907,3117322969393688668,9420210238438266155,11036963220980151640,3164952105155997903,5570307285788331663,13038821373400575212,6437946595751465016,13273050353045810014,12823577248110473423,6004852488662275829,10038298372824556853,17946381960842245509,17959217642964601641,14183196968169976692,2306376432005365694,17297200664194393424,900163156012220586,75]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 486 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w46,w5,w2,w0,w1,w3,w4],[w5,w2,w0,w1,w3,w138],[w11,w33,w5,w2,w0,w1,w4],[w33,w5,w2,w0,w13,w1,w3],[w10,w33,w5,w2,w0,w1,w3],[w12,w5,w2,w0,w29,w1,w3,w4],[w5,w2,w0,w29,w1,w15,w4],[w6,w5,w7,w0,w29,w1,w3,w4],[w6,w5,w2,w8,w29,w1,w3,w4],[w6,w5,w2,w0,w55,w1,w3,w4],[w52,w6,w5,w2,w0,w1,w3,w4],[w6,w28,w5,w2,w0,w1,w3,w4],[w49,w9,w6,w5,w2,w0,w1,w4],[w9,w12,w5,w2,w0,w1,w3,w4],[w9,w5,w2,w0,w1,w15,w4],[w9,w6,w5,w7,w0,w1,w3,w4],[w9,w6,w5,w2,w8,w1,w3,w4],[w32,w9,w6,w5,w2,w1,w3,w4],[w11,w9,w6,w5,w2,w0,w1,w4],[w9,w6,w5,w2,w1,w3,w4,w26],[w23,w9,w6,w5,w2,w1,w3,w4],[w9,w6,w5,w2,w0,w13,w1,w3],[w10,w9,w6,w5,w2,w0,w1,w3],[w52,w5,w2,w0,w1,w3,w4],[w9,w28,w5,w2,w0,w1,w3,w4],[w28,w5,w2,w0,w1,w3,w4],[w49,w9,w5,w2,w0,w1,w4],[w27,w9,w2,w0,w1,w3,w4],[w9,w5,w2,w8,w1,w3,w4],[w32,w9,w5,w2,w1,w3,w4],[w11,w9,w5,w2,w0,w1,w4],[w9,w5,w2,w1,w3,w4,w26],[w23,w9,w5,w2,w1,w3,w4],[w9,w5,w2,w0,w13,w1,w3],[w10,w9,w5,w2,w0,w1,w3],[w59,w5,w2,w0,w1,w3,w4],[w11,w22,w5,w2,w0,w1,w4],[w22,w5,w2,w0,w1,w3,w4,w26],[w23,w22,w5,w2,w0,w1,w3,w4],[w12,w5,w2,w0,w1,w15,w4],[w12,w5,w2,w0,w1,w3,w4,w62],[w12,w6,w5,w7,w0,w3,w4],[w19,w12,w6,w5,w0,w1,w3,w4],[w11,w12,w6,w5,w2,w0,w1,w4],[w52,w12,w5,w2,w0,w1,w3,w4],[w142,w12,w5,w2,w0,w1,w3,w4],[w101,w5,w2,w0,w1,w3,w4],[w115,w12,w5,w2,w0,w1,w3,w4],[w11,w12,w5,w2,w0,w1,w4],[w12,w5,w2,w0,w1,w3,w4,w26],[w23,w12,w5,w2,w0,w1,w3,w4],[w6,w5,w7,w0,w1,w15,w4],[w6,w5,w2,w8,w0,w1,w15,w4],[w32,w6,w5,w2,w0,w1,w15,w4],[w6,w5,w2,w54,w0,w1,w4],[w10,w6,w5,w2,w0,w1,w15],[w6,w5,w7,w0,w1,w3,w4,w62],[w6,w5,w2,w0,w68,w1,w3,w4],[w5,w2,w0,w68,w1,w3,w4],[w5,w2,w0,w165,w1,w3,w4],[w53,w6,w0,w1,w3,w4],[w147,w6,w2,w0,w1,w3,w4],[w6,w21,w7,w0,w1,w3,w4],[w11,w6,w21,w2,w0,w1,w4],[w6,w21,w2,w0,w13,w1,w3],[w10,w6,w21,w2,w0,w1,w3],[w6,w105,w0,w1,w3,w4],[w6,w2,w0,w91,w1,w3,w4],[w47,w6,w7,w0,w1,w3,w4],[w19,w6,w36,w0,w1,w3,w4],[w11,w6,w36,w2,w0,w1,w4],[w6,w36,w2,w0,w1,w3,w4,w26],[w23,w6,w36,w2,w0,w1,w3,w4],[w6,w42,w0,w1,w3,w4],[w6,w2,w109,w0,w1,w3,w4],[w6,w2,w0,w1,w3,w137],[w19,w27,w6,w0,w1,w3,w4],[w11,w27,w6,w2,w0,w1,w4],[w27,w6,w2,w0,w1,w3,w4,w26],[w23,w27,w6,w2,w0,w1,w3,w4],[w6,w196,w0,w1,w3,w4],[w6,w2,w0,w99,w1,w3,w4],[w92,w6,w7,w0,w1,w3,w4],[w22,w6,w7,w0,w1,w3,w4],[w41,w6,w7,w0,w1,w3,w4],[w6,w5,w16,w7,w0,w1,w3,w4],[w6,w5,w7,w0,w61,w1,w3,w4],[w48,w6,w5,w7,w0,w1,w3,w4],[w37,w6,w5,w7,w0,w1,w3,w4],[w6,w5,w7,w0,w1,w14,w4],[w6,w5,w7,w0,w1,w3,w4,w81],[w43,w6,w5,w7,w0,w1,w3,w4],[w6,w5,w7,w8,w0,w3,w4],[w11,w6,w5,w7,w0,w1,w4],[w6,w5,w7,w0,w1,w3,w4,w26],[w23,w6,w5,w7,w0,w1,w3,w4],[w6,w5,w7,w0,w13,w3],[w6,w5,w2,w0,w24,w1,w3,w4],[w5,w2,w0,w24,w1,w3,w4],[w57,w6,w2,w8,w0,w1,w3,w4],[w11,w6,w5,w2,w8,w0,w1,w4],[w6,w35,w5,w2,w0,w1,w3,w4],[w35,w5,w2,w0,w1,w3,w4],[w6,w64,w5,w2,w0,w1,w4],[w10,w11,w6,w5,w2,w0,w1],[w88,w6,w5,w2,w0,w1,w3,w4],[w88,w5,w2,w0,w1,w3,w4],[w6,w5,w2,w0,w25,w1,w3,w4],[w10,w6,w152,w2,w0,w1,w3],[w46,w6,w2,w0,w1,w3,w4],[w6,w2,w0,w1,w3,w138],[w33,w2,w0,w1,w18,w3,w4],[w33,w6,w7,w0,w1,w3,w4],[w19,w33,w6,w0,w1,w3,w4],[w11,w33,w6,w2,w0,w1,w4],[w33,w6,w2,w0,w13,w1,w3],[w10,w33,w6,w2,w0,w1,w3],[w6,w2,w0,w29,w1,w18,w3,w4],[w12,w6,w2,w0,w29,w1,w3,w4],[w6,w2,w0,w29,w1,w15,w4],[w6,w7,w0,w29,w1,w3,w4],[w6,w2,w8,w29,w1,w3,w4],[w6,w2,w0,w55,w1,w3,w4],[w6,w2,w0,w163,w1,w3,w4],[w118,w6,w7,w0,w1,w3,w4],[w52,w6,w2,w0,w1,w3,w4],[w9,w6,w2,w0,w1,w322,w3,w4],[w9,w6,w28,w2,w0,w1,w3,w4],[w6,w28,w2,w0,w1,w3,w4],[w49,w9,w6,w2,w0,w1,w4],[w9,w6,w2,w0,w1,w18,w3,w4],[w9,w2,w0,w1,w18,w3,w4],[w56,w9,w2,w0,w1,w3,w4],[w9,w12,w6,w2,w0,w1,w3,w4],[w9,w6,w2,w0,w1,w15,w4],[w9,w6,w7,w0,w1,w3,w4],[w19,w9,w6,w0,w1,w3,w4],[w9,w6,w2,w8,w1,w3,w4],[w32,w9,w6,w2,w1,w3,w4],[w11,w9,w6,w2,w0,w1,w4],[w9,w6,w2,w1,w3,w4,w26],[w23,w9,w6,w2,w1,w3,w4],[w9,w6,w2,w0,w13,w1,w3],[w10,w9,w6,w2,w0,w1,w3],[w59,w6,w2,w0,w1,w3,w4],[w19,w22,w6,w0,w1,w3,w4],[w22,w6,w2,w8,w0,w1,w3,w4],[w32,w22,w6,w2,w0,w1,w3,w4],[w11,w22,w6,w2,w0,w1,w4],[w22,w6,w2,w0,w1,w3,w4,w26]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 486) (nx := stop_x_6) (decHints stop_P 4343 [5766050090886173120,153599575833740134,13065441900857418182,63613766115000823,2337491834888031776,2314887600992690208,4061730158473333584,360866336160110645,3181195140387697461,8210091807963480096,12747750120755413472,10379510499115825,1955158190258330402,3580618006767669698,367887941061575283,1037717954134865424,4392899058947319403,4568405878327444331,1084922766193768123,9707565533250171120,17730091257737689400,17811472660667961842,7091959904785150336,17586516214519395062,12862546760951819184,1158022943711695117,9655838384682302384,6368011169896807347,1585554231714176812,3344404653062961439,3700304350349244547,13158226508404459608,17359605689022805609,14537559901686314417,2486851344682500607,13142366700397599515,17511690854507920217,2329170620287445937,145839635275169797,13344975083990418946,16204496936162425857,1958463439243916304,12746611916828382471,6610076233869002811,5754850065767971614,17357079007856715276,5707562662389356244,13424951351547072142,13518570183015616747,6248041959979701691,6651640392314280069,17397650907065587196,15276146150473786673,2742136610205633782,3602276876231448162,17320806490268236671,6980971998469435157,13070964902065426709,12734978126025481147,12759788807237275137,6350281220768920374,3820633604584978488,26776269834220787,144392724569776208,17455391499013194335,16150717642383040565,2369037380394026322,15977383598655387872,12889331821315082547,16285053501671607227,12833869160718085637,4151544333136015643,1021105984866746919,6606786589265846278,13143016786755082291,13525972096868476267,3705213140677192587,153178209025844012,433026842660889388,7319756907599882736,7041015976110009955,3919036113007222326,18157241796426412262,16282753466500251875,3682574435278197168,1274830069757451008,1274829938260816155,153141087147604431,153192431260306464,6993596730305620994,12974696069636798751,6133904896067043391,22766832310247430,13962656108651486293,13288856629618368769,2306406817927988022,16404344196593111045,12685530880524142578,16393104855456125681,3581260764483883507,4048227760375476659,4192738064457087288,13138678189397653627,13416001421381972985,13238440189957803879,12923197364666348022,13267441204679895863,10934669215949346742,8897799151412111390,9361046815567589205,8897872307637746539,1966913112283525353,1024913716528493339,10872747169444585243,16398612172297580771,4693313849521248176,13105333125909648991,1184924029100892340,16285581569592665695,4476613360249475089,16285028567502194131,8223855504299002624,4072166795772391536,1009336328395030539,135861102243226130,153278938922222050,13165479672351425026,2306441147338584150,4978726326501926,1594573481333432609,4733584616523371361,1953170332553765120,4472912198165537203,5918721604899504611,13042920332210155313,16151562148863366838,2532432702496322385,16146777000138437088,17303357747362791857,1216005098970153333,2810349659030948911,1950369800996839438,1311167483215872627,7928840229248434721,7744814130753572143,3896710990596698592,13693580676682674608,12682611814598312419,4818116590891010,1288085570718832113,4557361561356802817,2378482249432765408,792827306732888081,9561390499083980428,802215907641393336,216950371769711404,3459657506479022131,2464315758137574670,1166347782833877043,16221509427336973056,3145185885171364706,3101605960654961503,356315563807655410,16392558047409860787,5787216842382663953,2314340108105556245,7072390925328257282,2483210044068540897,3594279195005632023,2530477830700167971,801939861501837874,796609378059815714,10091159437803801480,12901442988678361614,3184291357073261446,2666184096810590259,428618357301256962,15415825038324214835,2418258589428744450,3387292894520942515,2345918035096821800,2332425590185345062,3316743307102978337,76598578975605225,8073559360093120006,8102101216222189424,1156879751268345649,826141662379274766,16425456266684401419,2466002576862817809,1958520566058152727,4049214885437841152,4337443310857056286,3531936047387889905,16240535994448941103,1013580327327686913,12905938904380015075,14056085357103098642,12745476093140472597,8014157465800257985,17460191879808388929,1160539088475067427,1274576909129134512,12625555350392734129,12915496020719625088,4048242655813897778,1024627130542668088,4148804272604352409,13337148278406651683,4035701453628654628,18660439587181042,17811492424966762257,1518063888413372369,508927730486941039,3679780160245219076,3713331087216272128,2531902614970844408,2532644908475609315,2453906750478224175,1153398831048765999,16288958034021412610,4675281778290793984,1015032923416637470,4818112281972847,10309074765775651041,4121640344201392131,4630826948257505294,824404687640158036,6176420752351752449,72580804017982896,990141076141358031,990141153226010641,6005184339209753935,2518123679700081627,18303253537199525632,7714245801241852672,7721055128135524403,9706075387728698882,2203491653546417771,14044115257945960936,10990594117812274866,3405840140225102841,3975843594514068,3616953580117958194,14844546054043337522,10360587478912539663,6846120152160133176,1006887719222565731,8570949742979345377,2814998330320036354,2316875169888538670,1311164184477572640,153597402410582561,4072210981942132763,1036327123204309019,12805861413338867227,1969189820337999089,4468325509262008859,16286994305941252855,144686317643958016,2370902061271527861,16580953890551027314,17415999262265118193,12684827910560920096,1953154992703964919,1953362787855966433,1045313920559067361,4619411940650791707,12682613855239458587,8887047353894175969,123372908594707055,10090529233022493246,10092154193475209995,11022776554879994699,9969421609695579788,148056822575289221,2163705865091371090,2164664807938399746,121599077023592455,10498764916614105743,12682613601739152142,517357944020271585,16150522283968018208,1959542002527440417,4475171144939450601,17310412191927349479,153398571179438588,14338176816211055024,11198676452124565297,4081333548071966966,17753206485557438712,8863353101190188082,1005643252147220495,5425592388439026340,851426736715137273,10306503134221368463,9286151883103142159,1870366959131897344,9224269242906919391,2337614501237435912,7705905580307666528,229705434244451695,8069594095352293134,4746541063207672572,175767792325475847,950007741367588448,16156808515387595582,18315858282555310196,34605685393187026,121599534457618568,1963014951333273115,5836686279725604987,6606818051918286606,16529326977490598843,5698732476157228016,7282111550137826106,12616849703362927440,9151690042103035400,18137015752996925697,9286252135993817895,5899492680368455697,17303396229461249671,1005809802220818330,6241913190284107544,69022896122807605,6901074793099843717,17843071237095886329,7052460842753676681,1176458877529251777,10230768636392831792,575259769407209552,11519376272621993915,13514474253367905783,16983284373568336525,17825774111425277952,17768422322751628953,6994625388828559031,13257330158741470134,15977570020863491003,1178742119982428863,17654158619827281680,17526239993557064507,13022625088903931165,6228108189928896148,13819781163195014043,14534584918031670777,12876072908916509119,1519471695845071634,10137465543462984433,13317832253045698616,18139302682533305131,8205338678862667579,1005835294383480307,6301062987645264440,12042051180286571711,2157342941817565663,14042258832143925207,9286328907394924296,2441034049758999732,18178763124269170720,17645375047992639711,6200917986356758557,13070965348238578961,2159038274471574459,16102340054045746551,7353817097641521537,2158126650307399904,5478380438742377238,6004295034317178047,17524919357562768460,13770865131823161433,32053310334431234,145102407901183052,434400535755842015,3316198396129866207,16168034676890934775,11092401096739709042,16081803903093028479,16641609980696789121,11513790444353597201,18211355324473981753,15500816793450479839,8214690927615013344,12754213800482311794,3999442115214929777,12713691581876383635,17831862945250671547,1224997683641317243,16515643553852317952,1039124685559825280,2158728482087968597,17906839160335848808,2238571666617833501,17296286234079119061,13900514505719044125,13837521934340109496,6744155778925506744,13267025951484408271,17553712277236076381,17354654093652969501,17299273322866892964,5488880050413266973,23893676907004613,3687378279140422341,16072887152336187180,174399594631839617,6717823489595535366]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w23,w22,w6,w2,w0,w1,w3,w4],[w22,w6,w2,w0,w13,w1,w3],[w10,w22,w6,w2,w0,w1,w3,w4],[w10,w22,w6,w2,w0,w1,w3],[w6,w2,w0,w1,w18,w15,w4],[w6,w2,w0,w1,w18,w3,w4,w62],[w6,w7,w0,w18,w3,w4],[w19,w6,w0,w1,w18,w3,w4],[w6,w2,w110,w0,w1,w3,w4],[w11,w6,w2,w0,w1,w18,w4],[w6,w2,w0,w1,w18,w3,w4,w26],[w23,w6,w2,w0,w1,w18,w3,w4],[w171,w6,w2,w0,w1,w3],[w6,w2,w304,w1,w3,w4],[w6,w2,w73,w0,w1,w3,w4],[w6,w2,w73,w1,w3,w4],[w6,w2,w0,w1,w3,w329],[w19,w56,w6,w0,w1,w3,w4],[w11,w56,w6,w2,w0,w1,w4],[w56,w6,w2,w0,w1,w3,w4,w26],[w23,w56,w6,w2,w0,w1,w3,w4],[w52,w12,w6,w2,w0,w1,w3,w4],[w142,w12,w6,w2,w0,w1,w3,w4],[w101,w6,w2,w0,w1,w3,w4],[w115,w12,w6,w2,w0,w1,w3,w4],[w12,w6,w2,w0,w1,w15,w4],[w12,w6,w2,w0,w1,w3,w4,w62],[w12,w6,w7,w0,w1,w3,w4],[w12,w6,w7,w0,w3,w4],[w19,w12,w6,w0,w1,w3,w4],[w12,w6,w2,w8,w0,w1,w3,w4],[w32,w12,w6,w2,w0,w1,w3,w4],[w11,w12,w6,w2,w0,w1,w4],[w12,w6,w2,w0,w1,w3,w4,w26],[w23,w12,w6,w2,w0,w1,w3,w4],[w12,w6,w2,w0,w13,w1,w3],[w10,w12,w6,w2,w0,w1,w3,w4],[w10,w12,w6,w2,w0,w1,w3],[w6,w7,w0,w1,w15,w4],[w6,w2,w8,w0,w1,w15,w4],[w6,w2,w0,w1,w133,w15,w4],[w50,w6,w2,w0,w1,w15,w4],[w32,w6,w2,w0,w1,w15,w4],[w6,w2,w54,w0,w1,w4],[w10,w6,w2,w0,w1,w15],[w6,w7,w0,w1,w3,w4,w62],[w19,w6,w0,w1,w3,w62],[w6,w2,w0,w68,w1,w3,w4],[w6,w2,w0,w165,w1,w3,w4],[w139,w6,w7,w0,w1,w3,w4],[w6,w7,w40,w0,w1,w3,w4],[w6,w16,w7,w0,w1,w3,w4],[w6,w7,w0,w61,w1,w3,w4],[w48,w6,w7,w0,w1,w3,w4],[w37,w6,w7,w0,w1,w3,w4],[w6,w7,w0,w1,w14,w4],[w6,w7,w0,w1,w3,w4,w81],[w6,w0,w1,w3,w4,w81],[w43,w6,w7,w0,w1,w3,w4],[w43,w6,w0,w1,w3,w4],[w6,w7,w8,w0,w1,w3,w4],[w6,w7,w8,w0,w3,w4],[w50,w6,w7,w0,w3,w4],[w32,w6,w7,w0,w1,w3,w4],[w11,w6,w7,w0,w1,w4],[w6,w7,w0,w1,w3,w4,w26],[w23,w6,w7,w0,w1,w3,w4],[w6,w7,w0,w13,w1,w3],[w6,w7,w0,w13,w3],[w10,w6,w7,w0,w1,w3,w4],[w10,w6,w7,w0,w1,w3],[w19,w6,w8,w0,w1,w3,w4],[w19,w50,w6,w0,w1,w3,w4],[w19,w23,w6,w0,w1,w3],[w19,w10,w6,w0,w1,w3],[w6,w2,w8,w0,w24,w1,w3,w4],[w6,w2,w0,w24,w1,w3,w4],[w175,w6,w2,w8,w0,w1,w3,w4],[w11,w6,w2,w8,w0,w1,w4],[w6,w2,w8,w0,w13,w1,w3],[w10,w6,w2,w8,w0,w1,w3],[w263,w6,w2,w0,w1,w3,w4],[w6,w159,w0,w1,w3,w4],[w140,w6,w2,w0,w1,w3],[w6,w72,w2,w0,w1,w3,w4],[w6,w84,w0,w1,w3,w4],[w6,w2,w0,w1,w3,w114],[w11,w50,w6,w2,w0,w1,w4],[w6,w35,w2,w0,w1,w3,w4],[w35,w2,w0,w1,w3,w4],[w151,w2,w0,w1,w3,w4],[w6,w64,w2,w0,w1,w4],[w10,w11,w6,w2,w0,w1],[w88,w6,w2,w0,w1,w3,w4],[w6,w2,w0,w25,w1,w3,w4],[w264,w6,w2,w0,w1,w3,w4],[w6,w197,w0,w1,w3,w4],[w6,w122,w2,w0,w1,w3,w4],[w10,w6,w122,w2,w0,w1,w3],[w10,w271,w6,w2,w0,w1,w3],[w43,w10,w6,w0,w1,w3],[w11,w45,w2,w8,w0,w1,w4],[w256,w2,w0,w1,w3,w4],[w10,w11,w45,w2,w0,w1],[w45,w2,w0,w25,w1,w3,w4],[w5,w154,w2,w0,w1,w3,w4],[w27,w53,w2,w0,w1,w3,w4],[w53,w5,w2,w0,w13,w1,w3],[w255,w5,w2,w0,w1,w3,w4],[w11,w103,w5,w2,w0,w1,w4],[w269,w5,w2,w0,w1,w3,w4],[w5,w2,w0,w315,w1,w3,w4],[w5,w2,w0,w314,w1,w3,w4],[w21,w42,w2,w0,w1,w3,w4],[w27,w21,w17,w2,w0,w1,w3,w4],[w11,w27,w21,w2,w0,w1,w4],[w185,w5,w7,w2,w0,w1,w3,w4],[w77,w5,w7,w2,w0,w1,w3,w4],[w41,w21,w7,w2,w0,w1,w3,w4],[w21,w5,w7,w2,w0,w1,w14,w4],[w11,w21,w5,w7,w2,w0,w1,w4],[w21,w5,w7,w2,w0,w13,w3],[w5,w78,w2,w0,w1,w3,w4],[w5,w78,w2,w0,w91,w1,w3,w4],[w235,w5,w2,w0,w1,w3,w4],[w5,w7,w2,w0,w91,w3,w4],[w5,w2,w292,w0,w1,w3,w4],[w5,w78,w7,w2,w0,w1,w3,w4],[w47,w5,w7,w2,w0,w1,w14,w4],[w36,w5,w17,w2,w0,w1,w3,w39],[w36,w5,w2,w0,w1,w3,w39],[w83,w36,w5,w17,w2,w0,w1,w3],[w11,w36,w5,w17,w2,w0,w1,w4],[w36,w5,w160,w2,w0,w1,w3,w4],[w22,w42,w2,w0,w1,w3,w4],[w5,w157,w42,w2,w0,w1,w3,w4],[w5,w157,w2,w0,w1,w3,w4],[w176,w5,w42,w2,w0,w1,w3,w4],[w243,w5,w2,w0,w1,w3,w4],[w170,w5,w42,w2,w0,w1,w3,w4],[w11,w5,w42,w2,w0,w1,w4],[w5,w42,w2,w0,w1,w3,w4,w26],[w23,w5,w42,w2,w0,w1,w3,w4],[w239,w5,w2,w0,w1,w3,w4],[w5,w2,w109,w67,w1,w3,w4],[w58,w5,w2,w109,w1,w3,w4],[w11,w5,w2,w109,w0,w1,w4],[w11,w5,w2,w0,w1,w137],[w27,w33,w17,w2,w0,w1,w3,w4],[w27,w5,w17,w2,w0,w1,w3,w39]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 486) (nx := stop_x_6) (decHints stop_P 5055 [1910053291669783042,530589684984716078,13101272460120764699,1645456341543362065,159263560767182367,2450962310478826242,2604729310354345456,15816887190294671536,1277194764115721749,3580839858680705459,3600660832092020497,6633298735842129422,9476482062558502387,13237419857491844956,4148721503736673087,164695791848256691,2312195845945397727,12617899721405563408,12746076578999532575,13227598819359268336,16083223713185078770,13443771738639710609,2157755414938246928,13732002862432564169,16357602986816642576,793198731186974993,16192904389347816112,18266846138935064512,17296935913033259293,729003407110559757,12826263882910342667,5779226702842167840,2157593796259042223,76580955312427449,1239912876297290211,3705111551086272991,14098502016994900079,3467951634566471477,208013331155252672,11664155229964149536,2161306566498262514,18100248695708713274,16069662735362621698,2819941829173182625,2481731000384807198,2814243518761082391,8296529781490704754,3905498376867683858,16149363661362094094,5993834121138462737,1250344784940126288,1162495516364439824,16092322570393740062,3594187387649611681,16374544970920551267,16112223570576232625,4296960840267029153,1289012528592592373,6981532913240253966,16317072780755629602,3319964859465064817,801652837730950672,4326564146516267266,16094209137958718219,5425442333034330785,13006268180682645680,1004497230615855280,854027998931771384,4050227237705440267,3481102410034969388,2522920285122006531,3184937683137856295,963544959262507235,2157225331417129439,1805380096348225514,169254511861309363,11460286597063112319,17661743302226721716,1945594252015643421,2670077470518260191,2820664406130582866,13065190686965477381,13068071664221887985,2159406799364666705,12817098433058992747,13024895808130727480,17526122006817486433,1974562289883506392,11486164706351755743,144693649230919611,8987810443911168528,526657294573444593,3319283775360315824,14636119879736090907,18094898917762866675,3544827546057170705,13969903450305531665,16076451837003963891,17416459755767198129,508687386024299293,13969914263317372699,1997049226783890933,1094860358037484479,2159211157856842174,13970056221668007804,1098332659756437306,1142821376866873598,8139108564928958263,1096361583300297183,17370401492681232190,12733866122766445341,12954821695872463856,2932370161192450180,1007573813590461442,11486727717138849641,17497012305519312859,12817051437850820025,433420745934233440,1945576659724475893,15122924093884645855,11532732392941005300,3184891698684383237,13969915484242391747,15123010564089890814,16076443763482951717,17516700033419706305,2157454977252065961,12686199314876391709,18235389562455530241,16140335029428493083,4403941073502541200,12691183319998242609,17303392820562878304,18243270618967391261,1006785272610488898,1112126329041583497,1013786081517220272,1246404120098501403,1949559855968493043,2158099390318886543,2202510473145987881,16743447858845962719,15123014010077253171,16109043676568482620,10596551567234469841,3683532388276605726,3718621965408148982,2160551204571691163,13027140436539382733,12914557483101042825,17640489045712673625,6637797546568924701,1005930235491655155,16427859532268674038,11039316865818951602,16076458923709647667,17992787072479606753,3718627551073242653,11177434629674229579,4220118708529208819,12546453269025995187,14448891640612119007,5480463789905785657,14067357699195133819,14541791003389926900,8884539608473669113,3294679959939703263,5499836028394427128,2202796450882499759,2159527006375467093,6378602889375745533,6455345045596255611,6764933634269045215,1088623103447045529,5412924270169928895,3250207176491092781,1022795616401612571,17524044030564758249,16793674491530264093,12330280262161283378,2820462360843535545,523234541462234898,17811487969849415943,2830573051298529053,144748644786897408,10511274124406431746,1010128933374261445,153159779854975490,1308416796706939369,13102855738980429840,16100387020362314164,16079857172118106865,9643088741259039985,6702044541369928462,825256113403490930,8498819280768364555,4072136002201735719,32213607675723803,1040339257940566391,8684969719353798881,8078210549003088695,331329523179654660,1235989602975486068,1240115808384172511,3653284281429979615,16071977126348714463,12898356740951640305,1869520543374260274,12618520529621685699,17421878148906162961,13970017738671906808,194411305952419319,3735719298356605710,2159439866152033776,17428649267633537263,12945097288570879,17438745902568151963,12971175068177543213,12745234410694778354,12877201867061005826,4912870852911640066,4674885947647594752,1009565737350459616,16935996521412890119,229692927092109536,17911342689567121950,70102640115031069,17999409540091666475,508354570118822157,1059102381459910129,4072019543004878110,14610204045083346800,8264862743019041461,6641449749673093975,15055581727423467051,718727722401128235,10511187191401411231,3524273545397002041,206932482601380110,10440204315816598517,16083462774595968830,10513689811426734098,14697833736517990430,16080982844439128211,504527065675701441,16150594654170721936,522498441485758064,11056925988884708,3359036468609368562,2314886161136492619,10385338124663267842,162765104543186974,8070645245901021742,5130575828434683648,13970070515206530335,12891835889483205533,10899246578156981140,153440293411569737,815699091460775968,1017896179388768011,9009536287507008,2368908951845726466,17416566408389672974,17370453474884890484,12683521092738874141,77163589369070258,1022350169606200880,1359806793927430879,11465584379959406870,3312699752061990161,2158646366876988833,1005318447107257207,17316587195888791562,16112538074882269229,1186417717775286018,17510126194045506318,1359893616603105805,13920047075219604235,1014174042389610721,5766047969182802176,362381501495631667,535943955294925648,16155324514180214835,17415436332781612528,3462899837428580491,17387254742702567432,17294579302911642653,16154693557417804731,3310963772129574928,8108787788527233042,46991149772058375,2158289776908891583,12930768091340572,1359808303049235456,4471250754852695541,17303392865110931721,13401619566059038493,13330710069898227828,193659331793657972,17316954027902146942,13564060788351533,8133624555256154120,153369159791546592,10435368003917541855,10799667571922108491,7777718428554956297,3178963961818186816,193655895820745011,1288045132261491172,10593363529627472607,3522150478763791376,454601531207327505,17514097647367429616,15000909825269766669,117338991475301952,306255289178256158,8205631372496254787,13969935223485236992,8225617530244776851,4617056545512977442,803623637245374481,4472605774360507428,3801564949537322779,8588415002020290035,13767754525969563947,2167113426422406685,3312609594804539411,5548278468656991346,9820958808529346783,17294017045760958539,2585103767118602060,13268412690759553026,2327103213527939264,2567297704777605152,16149925719074275504,2158315099719393321,11664052683786018568,9080581822921645565,2378498746169317781,2316046485711629825,153125559468945952,13267026159623217678,165277019450313483,16072874181336769026,13190467855412389906,2160744716517994719,72420492767780619,17947652936062083807,16128003776507261485,2512808540818642722,3310183124682412302,333511928325529586,5511175787779602865,3311555665902579941,17659422477618851042,1657384999409725741,16072906285949776304,5621421369970332033,136038179959549425,1017814675480379678,229104898846191620,15572869726131416859,15848572191965584881,8134346520698814945,12818122048023826435,3580661733294880817,2162059878447779329,7926585268821504481,18302943354029932033,17524035212784042242,71495941179534877,4026744946363291105,5911321884098835,16073684478456766001,1739197748306058258,16235482558277803825,5798104022604706609,4840792565736150272,229701242558284003,2166264487187000819,3594277153221391104,2163736014225284595,63621054254288913,16213523838383882497,14075212432358313473,199059080983282516,8084489325198115630,3594102497922261472,13727498527897039328,14619211516799220667,16162411138175081972,1046579897659663609,8349921296592679756,13200859455167133664,16162411139088381126,14679114304900378102,16590700542710122164,12731641563329880072,16730317491187200438,5497887353696192177,16811125912511831852,7731608427816492673,9233187576903985996,17719812184827791710,155135761281815341,3665816907145029408,2968875885878775449,2158138473472591630,8575700464244482141,3665667782054830128,152563324264068282,5475526253507370766,16068886617752002304,17785242054970795137,525598408780495389,17429038507449573182,512851291221836589,8142525916316632862,16213556922530404096,8494196962351002033,153138026164131584,16285547376832245767,16225914411058004225,2170772463932211457,2356715766705490807,504527403617422119,12687045873105383441,801210974398261104,15217090435836749607,17343563864755347058,31841994465299440,801201700390048071,536739844398194866,12916623774190078727,795860747929980560,2387239996333169435,5251992309819655246,795757375614259748,5445399367042781663,3471765936371393099,247138594406400595,1224418219370471456,2307780546289074657,3634412725269962754,2162539261375684146,2171052787876627203,2162323771609858016,14939008549477425666,2454463308859510314,201855306804770947,7088914307336241190,166073316257092113,8498331156600656494,5793318129049084896,9813906679728760320,14795851813389083139,23171306633351397,12840644690126627381,27584608385241089,2427442062665418806,2315538619753882034,72464924559220256,12686112387733402594,513990969017445920,12936646975411091207,17295544544704471040,3594154244438974715,802227933029544671,17522929116412785515,16298775730880393218,7043756837372240432,9591365402482809627,12845075351801618211,17384703119580212726,3110750753479935021,17547700091168637663,3399129555773643277,3310905146176638475,3310460404950491188,16145405961407758676,1951771944111705584,4818628263440077552,121727895254863494,16148607636012548016,1185537534537730102,4818673484707524622,1945611311714000951,1045595692151693536,121846712353436459,3110839515862982456,4818718847592317663,815157554332300281,1004314265519801055,2306504455889093288,1020701791335645407,2522109251194405599,17730126448758384767,1250931838870275117,852356797093508374,5981079639947240747,13961692109345017909,3101677239077197329,1226475534344577110,3110648481518409008,7734568469649105072,357406163148849379,2328366703537479475,2408685837421256706,2319269330399014384,366293504344805120,3699009260501340496,15842271909818728992,2387560973921029669,2762221883790406161,12876887767078986066,369860327635037746,3603477845351027205,3324187740008295971,2170926480958357031,3314441379399209184,4818593413359207685,2863]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w27,w5,w2,w0,w1,w3,w39],[w27,w83,w5,w17,w2,w0,w1,w3],[w11,w27,w5,w17,w2,w0,w1,w4],[w240,w5,w2,w0,w1,w3,w4],[w5,w2,w0,w1,w212,w3,w4],[w27,w5,w160,w2,w0,w1,w3,w4],[w231,w5,w2,w0,w1,w3,w4],[w5,w7,w2,w0,w99,w3,w4],[w233,w5,w2,w0,w1,w3,w4],[w5,w2,w8,w0,w99,w3,w4],[w10,w5,w2,w0,w99,w3],[w46,w5,w17,w2,w0,w1,w3,w4],[w33,w5,w2,w0,w1,w3,w39],[w83,w33,w5,w2,w0,w1,w3],[w5,w2,w200,w0,w1,w3,w4],[w70,w5,w17,w2,w0,w1,w3,w4],[w51,w5,w17,w0,w1,w3,w4],[w5,w16,w2,w0,w1,w3,w39],[w83,w5,w16,w2,w0,w1,w3],[w70,w5,w16,w2,w0,w1,w3,w4],[w51,w5,w16,w0,w1,w3,w4],[w37,w5,w16,w2,w1,w3,w4],[w5,w16,w2,w0,w1,w80,w4],[w180,w5,w16,w2,w0,w1,w4],[w5,w16,w2,w0,w1,w3,w38],[w5,w2,w0,w1,w3,w38],[w121,w5,w16,w2,w0,w1,w3],[w5,w16,w2,w34,w0,w1,w4],[w11,w5,w16,w2,w0,w1,w4],[w5,w16,w2,w0,w13,w1,w3],[w10,w5,w16,w2,w0,w1,w3],[w5,w17,w84,w0,w1,w3,w4],[w173,w5,w2,w0,w1,w3,w39],[w268,w2,w0,w1,w3,w4],[w223,w5,w2,w0,w1,w3],[w5,w17,w2,w0,w20,w1,w3],[w5,w2,w0,w20,w1,w3,w4],[w5,w2,w8,w0,w1,w3,w39],[w50,w5,w2,w0,w1,w3,w39],[w5,w2,w34,w0,w1,w39],[w11,w5,w2,w0,w1,w39],[w5,w2,w0,w20,w1,w3,w39],[w5,w2,w0,w20,w1,w3],[w234,w5,w2,w0,w1,w3,w39],[w5,w125,w17,w2,w0,w1,w3],[w57,w5,w17,w2,w0,w1,w3,w4],[w5,w2,w0,w1,w324,w3],[w5,w286,w2,w0,w1,w3],[w10,w5,w2,w0,w207,w1,w3],[w59,w5,w7,w2,w0,w1,w3,w4],[w12,w22,w5,w7,w2,w0,w3,w4],[w22,w5,w7,w2,w0,w1,w214,w4],[w22,w5,w16,w2,w0,w1,w3,w4],[w22,w5,w2,w0,w61,w1,w3,w4],[w48,w22,w5,w2,w0,w1,w3,w4],[w37,w22,w5,w2,w0,w1,w3,w4],[w22,w5,w7,w2,w0,w1,w14,w4],[w22,w5,w2,w0,w1,w14,w4],[w22,w5,w2,w0,w1,w3,w4,w81],[w43,w22,w5,w2,w0,w1,w3,w4],[w22,w5,w7,w2,w8,w0,w3,w4],[w11,w22,w5,w7,w2,w0,w1,w4],[w22,w5,w7,w2,w0,w13,w3],[w5,w7,w2,w108,w0,w1,w3,w4],[w41,w5,w16,w2,w0,w1,w3,w4],[w48,w41,w5,w2,w0,w1,w3,w4],[w41,w5,w2,w0,w1,w14,w4],[w43,w41,w5,w2,w0,w1,w3,w4],[w41,w5,w7,w2,w8,w0,w3,w4],[w41,w5,w7,w2,w0,w13,w3],[w5,w2,w108,w0,w1,w3,w4],[w11,w41,w5,w2,w0,w1,w4],[w41,w5,w2,w0,w1,w3,w4,w26],[w23,w41,w5,w2,w0,w1,w3,w4],[w70,w5,w7,w2,w0,w1,w3,w4],[w51,w5,w16,w7,w0,w1,w3,w4],[w51,w5,w7,w0,w1,w3,w4],[w5,w16,w7,w2,w0,w1,w80,w4],[w5,w16,w7,w2,w0,w1,w3,w38],[w5,w7,w2,w0,w1,w3,w38],[w121,w5,w16,w7,w2,w0,w1,w3],[w5,w16,w2,w61,w1,w3,w4],[w5,w16,w7,w2,w0,w1,w14,w4],[w5,w16,w2,w0,w1,w14,w4],[w11,w5,w16,w7,w2,w0,w1,w4],[w5,w16,w7,w2,w0,w13,w1,w3],[w5,w16,w7,w2,w0,w13,w3],[w10,w5,w16,w7,w2,w0,w1,w3],[w190,w5,w7,w2,w0,w1,w3,w4],[w5,w2,w0,w61,w1,w14,w4],[w5,w7,w2,w8,w61,w3,w4],[w86,w5,w7,w2,w0,w1,w3],[w104,w5,w7,w2,w0,w1,w3,w4],[w104,w7,w2,w0,w1,w3,w4],[w5,w158,w7,w0,w1,w3,w4],[w48,w37,w5,w2,w1,w3,w4],[w48,w5,w7,w2,w0,w1,w14,w4],[w48,w5,w2,w0,w1,w14,w4],[w102,w5,w7,w2,w0,w1,w3,w4],[w37,w5,w2,w0,w1,w14,w4],[w37,w5,w7,w2,w8,w3,w4],[w37,w5,w7,w2,w0,w13,w3],[w37,w102,w5,w2,w0,w1,w3,w4],[w172,w37,w5,w2,w0,w1,w4],[w37,w5,w2,w8,w1,w3,w4],[w32,w37,w5,w2,w1,w3,w4],[w11,w37,w5,w2,w0,w1,w4],[w37,w5,w2,w0,w13,w1,w3],[w10,w37,w5,w2,w0,w1,w3],[w5,w7,w2,w8,w0,w1,w14,w4],[w5,w7,w2,w8,w0,w14,w4],[w50,w5,w7,w2,w0,w14,w4],[w32,w5,w7,w2,w0,w1,w14,w4],[w5,w7,w2,w31,w0,w1,w4],[w10,w5,w7,w2,w0,w1,w14],[w279,w5,w7,w2,w0,w1,w3,w4],[w278,w5,w7,w2,w0,w1,w3,w4],[w11,w5,w7,w2,w8,w0,w1,w4],[w5,w7,w2,w8,w0,w13,w3],[w10,w5,w7,w2,w8,w0,w3],[w57,w5,w7,w2,w8,w0,w3,w4],[w51,w5,w7,w8,w0,w3,w4],[w11,w5,w7,w2,w8,w0,w4],[w11,w50,w5,w7,w2,w0,w4],[w96,w7,w2,w0,w1,w3,w4],[w5,w7,w107,w2,w0,w1,w4],[w10,w11,w5,w7,w2,w0,w1],[w191,w5,w7,w2,w0,w1,w3,w4],[w5,w106,w7,w2,w0,w1,w3,w4],[w5,w106,w2,w0,w1,w3,w4],[w246,w5,w2,w0,w1,w3,w4],[w5,w7,w2,w0,w25,w1,w3,w4],[w5,w7,w2,w0,w25,w3,w4],[w11,w5,w2,w205,w0,w1,w4],[w11,w5,w2,w0,w1,w168],[w11,w44,w5,w2,w8,w0,w4],[w5,w2,w0,w1,w318,w3,w4],[w44,w5,w2,w0,w25,w3,w4],[w5,w97,w2,w8,w0,w1,w3,w4],[w57,w5,w16,w2,w0,w1,w3,w4],[w5,w97,w2,w0,w1,w3,w4],[w11,w57,w5,w2,w0,w1,w4],[w70,w5,w2,w8,w0,w1,w3,w4],[w5,w2,w8,w0,w1,w3,w38],[w5,w16,w2,w8,w0,w13,w1,w3],[w10,w5,w16,w2,w8,w0,w1,w3],[w11,w51,w5,w2,w0,w1,w4],[w51,w5,w2,w0,w13,w1,w3],[w10,w51,w5,w2,w0,w1,w3],[w10,w11,w5,w2,w8,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 486) (nx := stop_x_6) (decHints stop_P 3112 [1004304438634627807,16150569710425997849,10439120932720422384,5971577574334074401,3310796658565111588,9160932980468943621,1225260663821172776,12836704040452838704,16442061835335524141,1161401007279836592,1017814286869859088,1586080904739097376,2306529136424784130,826129104468195459,4476348716494664423,154118604728574071,4504920119509175,6138969389547941905,1019351900062016003,2314869030942503435,5625597582206173728,3306047975669503714,1161427198216890142,5971602878980293120,6040831292076990471,381414369098355423,16077304499645046795,2308467401770928210,10440880151373500496,17658035658382242021,16169635796368773855,6219472216820779063,16163947606374503135,11902435847263551568,1033873329981771778,5768076340486669643,13055357383563104991,1033873329981771778,13786326970063130847,6128837667057970679,280646003960571136,17667058066822733392,17947090072131716581,7124426697307661869,1102910747318781267,2674734612067169625,16072872097791107807,3311642025262994018,784189345782767813,144680358611715870,13021316105260507650,2666661004178879060,5766039284485581808,1215706200068382800,9607027928335536128,373238040120079189,3834095866005573712,5787127909794003029,1274830349722997216,3310148684730866688,17359419655625109701,5674326625271952220,3133862612133065696,3877333830371061767,360308723771529075,377495701061428526,2165478113614827013,1152365153307123773,4602804026520312699,12704619768903137264,153124588588233188,17356940094431485726,13856184088087545133,7124516512750059008,2315433026948312566,3696063865378307586,144680465937211616,1010281869223002656,604290834799395301,16163946957609774576,16187676420835647056,2162258120814026833,5428162501214601698,3312644392831980256,6435805358788305078,7124421923058138633,5796097673574628876,276044811148813023,18330458946571812158,2306413853082187309,2467166047634027231,16077290489783198269,17686443896837440370,337901011300542253,17336375801669349451,7124495599918945837,14173356644090785547,13507103745865362928,11049546630846006228,4412967021457638357,13763012558374957280,12745446378126917134,1607786501641932288,2202788113246191794,16149505707068162016,147247361882632207,16150504246515467374,1688973495748338289,5516456030691344,8277439228686118993,15072159094300563900,12469973081325789498,5769118187667961395,12736024574399223195,9430269318270203339,14352391743928140032,4238790618336357276,12746079117335655091,10512500139862445769,12791031143811599179,1162988766402155327,7877341263765157392,17020158794546873601,3187562493210275320,301164898525442095,7850626740395368192,2264485064254546835,3949495713438436886,1222150525205835117,4048170573937060624,1279220768357462370,12879946057897426870,3311038060144713273,3653970567820796740,17299116893419843763,12754212003500993299,3470917348065406978,16073636184498187038,3112746895316751682,6944662102831018703,6138425011273224278,13072632236053897731,2328366711120773942,445349226994606082,2314902654690012656,3310622665083982080,16069599971013262200,1007261363947305346,12806973861152545650,5959024616466877953,15804734240467377920,15841462201775528923,4164003227399822832,16072319805656302303,13727779850417016049,8277607516408076036,17428773805114973999,3311553444689729405,5428162125654608649,13022005835053719591,504516605386370548,1006843829456663007,10583192699003424929,16173189048139177730,11297330216217730933,12737634587196448748,3110613619629547321,17634329687769193627,16072315288402204973,15780616252697359506,16130487602200772720,14253624724533806450,13961590050723737073,3310673629908318449,9430256333047591096,1049553246901952271,12136416918020319,3310150390697221900,5273137607470854192,6426058007873983951,12877201867060605035,9451695739724443122,3164920218584325251,9451710369177703135,3141589736778904363,4551779778392181547,364231574901939970,3675088126557039403,2500069736568604128,5621248829071229551,482134438199627307,1954868087919346352,484579921422869088,16148501489895810598,14669033143842764468,14042253591355768526,16180290085131783886,3310148697698918418,508354535759080649,3098567666616365744,16112658106670964779,12876558517027847314,18356922687889739254,12878551983180454189,13022599200109083058,11213009434689359764,5875381573577883,15649430044893805569,15649431679453552507,9454607271878932611,13059923878518274181,5840606740461727218,13068323376923096371,3310447752062371154,13345057597442744553,206884862641781138,194414409794367501,16544828848621314398,3311829488905442608,6417875039440659722,1154347433986829913,194411273297146709,3653319462281732139,2667596856981549280,1977086481383948994,3687214454344260369,12961565520934048441,1232579413146025474,3653562820677599515,17358890698511297427,9451696113743290413,16072249954835137247,13384419776974615202,11212603567776695097,11063149151255016235,4047392140650478005,1359853138749917619,3311083831182433840,11225554091982232650,11736154897186263288,3314563026414931445,13295209801105537880,3121931240732571023,10583268628672733164,9622057349545891167,10926541170191926779,11736191112943644149,1215759249701809813,16077354513260057502,16110751986249544850,1153365263360406178,792933070995790690,6247283554362962528,233536625690357235,207447475218288151,16130519488792636302,1009337578233400706,1015403693126836275,12684107022646500343,16361874000896994802,1179295650799268722,5765422928442223360,1033222900215909877,3461881487588012083,13065802350063539936,1009650959971079858,7088912310463553283,16083726528717717938,1432177914398323874,12863088681346601696,16722478910712230578,16827747746968273586,13747285726395401009,1010899817425735314,2538116071428139929,8072454057767170851,1973181532315267296,9285019604571568255,12682525090719140979,8084888281722080781,13393812039042326560,3312237012402799410,854276720491094098,27635058528626432,987098060134146059,3471765622237464686,4026275104842523392,2441834073383100976,2163665160862959406,144680345676153603,3665986179881361966,143553755904750304,12835382113876543543,8133651276690304512,13668443583941640304,802761233651142141,7305333264187678822,4072099657646695964,2065513903770501664,11736100095171683100,2504038776783896618,2700846964104438542,2442358514199627054,2502363073790217730,42271766865339103,3098489037436683259,383742052115365808,1977095349874270939,12683149466649959185,5624295407620066525,15788231726343527943,2194265883755479063,3328162461124716507,3706586140644455218,3280386]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w5,w84,w2,w0,w1,w216,w4],[w11,w5,w84,w2,w0,w1,w4],[w11,w5,w2,w0,w1,w114],[w253,w2,w0,w1,w3,w4],[w10,w96,w2,w0,w1,w3],[w5,w2,w0,w1,w3,w331],[w10,w5,w2,w0,w25,w1,w3],[w10,w5,w2,w0,w25,w3],[w277,w5,w2,w0,w25,w1,w3,w4],[w5,w106,w2,w0,w25,w1,w3,w4],[w87,w5,w2,w0,w1,w3,w4],[w5,w2,w0,w25,w1,w3,w63],[w116,w5,w2,w0,w25,w1,w3],[w10,w280,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 486) (nx := stop_x_6) (decHints stop_P 379 [3595313087065838307,5900575733958269262,217677280888902453,16154417579425997603,16366966154098520125,495958969631059489,144680345676219166,423951901065879042,2513045838539460862,8278194466815344686,2162257983579431424,2450257406236754177,18304285291342529056,4479358110130916114,8206141340197630944,2314885461835804784,2356702795175374850,1009120914834587694,16171898500097798882,153157711028056177,147253340590616610,1254095107148656832,13177655897711578550,54938129818672653,8642629983573893154,1012926045095124736,1019824195600777291,2306654449367384551,1017821410487181314,506381210252403200,5407498250089529858,11]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 464 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w33,w5,w2,w0,w1,w3,w4],[w6,w5,w2,w0,w29,w1,w3,w4],[w9,w6,w5,w2,w0,w1,w3,w4],[w9,w5,w2,w0,w1,w3,w4],[w22,w5,w2,w0,w1,w3,w4],[w12,w6,w5,w2,w0,w1,w3,w4],[w12,w5,w2,w0,w1,w3,w4],[w6,w5,w2,w0,w1,w15,w4],[w6,w5,w2,w0,w1,w3,w4,w62],[w5,w2,w0,w1,w3,w4,w62],[w139,w5,w2,w0,w1,w3,w4],[w6,w21,w2,w0,w1,w3,w4],[w47,w6,w2,w0,w1,w3,w4],[w6,w36,w2,w0,w1,w3,w4],[w27,w6,w2,w0,w1,w3,w4],[w92,w6,w2,w0,w1,w3,w4],[w6,w5,w7,w0,w1,w3,w4],[w19,w6,w5,w0,w1,w3,w4],[w6,w5,w2,w8,w0,w1,w3,w4],[w32,w6,w5,w2,w0,w1,w3,w4],[w11,w6,w5,w2,w0,w1,w4],[w6,w5,w2,w0,w1,w3,w4,w26],[w23,w6,w5,w2,w0,w1,w3,w4],[w6,w5,w2,w0,w13,w1,w3],[w10,w6,w5,w2,w0,w1,w3,w4],[w10,w6,w5,w2,w0,w1,w3],[w33,w6,w2,w0,w1,w3,w4],[w6,w2,w0,w29,w1,w3,w4],[w118,w6,w2,w0,w1,w3,w4],[w9,w6,w2,w0,w1,w3,w4],[w22,w6,w2,w0,w1,w3,w4],[w6,w2,w0,w1,w18,w3,w4],[w56,w6,w2,w0,w1,w3,w4],[w12,w6,w2,w0,w1,w3,w4],[w6,w2,w0,w1,w15,w4],[w6,w2,w0,w1,w3,w4,w62],[w139,w6,w2,w0,w1,w3,w4],[w6,w7,w0,w1,w3,w4],[w19,w6,w0,w1,w3,w4],[w6,w2,w8,w0,w1,w3,w4],[w6,w2,w0,w1,w133,w3,w4],[w50,w6,w2,w0,w1,w3,w4],[w32,w6,w2,w0,w1,w3,w4],[w11,w6,w2,w0,w1,w4],[w6,w2,w0,w1,w3,w4,w26],[w23,w6,w2,w0,w1,w3,w4],[w6,w2,w0,w13,w1,w3],[w6,w2,w0,w1,w3,w4,w221],[w10,w6,w2,w0,w1,w3,w4],[w10,w6,w2,w0,w1,w3],[w45,w2,w8,w0,w1,w3,w4],[w32,w45,w2,w0,w1,w3,w4],[w11,w45,w2,w0,w1,w4],[w45,w2,w0,w1,w3,w4,w26],[w23,w45,w2,w0,w1,w3,w4],[w45,w2,w0,w13,w1,w3],[w10,w45,w2,w0,w1,w3,w4],[w10,w45,w2,w0,w1,w3],[w53,w5,w2,w0,w1,w3,w4],[w103,w5,w2,w0,w1,w3,w4],[w147,w5,w2,w0,w1,w3,w4],[w5,w2,w0,w1,w3,w4,w330],[w224,w5,w2,w0,w1,w3,w4],[w27,w21,w2,w0,w1,w3,w4],[w21,w5,w17,w2,w0,w1,w3,w4],[w21,w5,w7,w2,w0,w1,w3,w4],[w21,w5,w2,w8,w0,w1,w3,w4],[w11,w21,w5,w2,w0,w1,w4],[w21,w5,w2,w0,w13,w1,w3],[w10,w21,w5,w2,w0,w1,w3],[w5,w105,w2,w0,w1,w3,w4],[w5,w2,w0,w91,w1,w3,w4],[w47,w5,w7,w2,w0,w1,w3,w4],[w10,w47,w5,w2,w0,w1,w3],[w169,w5,w2,w0,w1,w3,w4],[w36,w5,w17,w2,w0,w1,w3,w4],[w69,w36,w5,w2,w0,w1,w3,w4],[w19,w36,w5,w2,w0,w1,w3,w4],[w11,w36,w5,w2,w0,w1,w4],[w36,w5,w2,w0,w1,w3,w4,w26],[w23,w36,w5,w2,w0,w1,w3,w4],[w5,w42,w2,w0,w1,w3,w4],[w5,w2,w109,w0,w1,w3,w4],[w5,w2,w0,w1,w3,w4,w137],[w5,w2,w0,w1,w3,w137],[w27,w5,w17,w2,w0,w1,w3,w4],[w27,w69,w5,w2,w0,w1,w3,w4],[w19,w27,w5,w2,w0,w1,w3,w4],[w11,w27,w5,w2,w0,w1,w4],[w27,w5,w2,w0,w1,w3,w4,w26],[w23,w27,w5,w2,w0,w1,w3,w4],[w5,w196,w2,w0,w1,w3,w4],[w5,w2,w301,w0,w1,w3,w4],[w5,w2,w0,w99,w1,w3,w4],[w92,w5,w7,w2,w0,w1,w3,w4],[w92,w5,w2,w8,w0,w1,w3,w4],[w92,w10,w5,w2,w0,w1,w3],[w33,w5,w17,w2,w0,w1,w3,w4],[w93,w5,w2,w0,w1,w3,w4],[w5,w16,w17,w2,w0,w1,w3,w4],[w5,w16,w2,w0,w1,w3,w4],[w173,w5,w17,w2,w0,w1,w3,w4],[w247,w5,w2,w0,w1,w3,w4],[w5,w17,w2,w0,w1,w3,w39],[w5,w2,w0,w1,w3,w4,w39],[w5,w2,w0,w1,w3,w39],[w225,w5,w2,w0,w1,w3,w4],[w83,w5,w17,w2,w0,w1,w3],[w5,w17,w2,w8,w0,w1,w3,w4],[w50,w5,w17,w2,w0,w1,w3,w4],[w11,w5,w17,w2,w0,w1,w4],[w5,w17,w2,w0,w13,w1,w3],[w10,w5,w17,w2,w0,w1,w3],[w123,w5,w2,w0,w1,w3,w4],[w5,w2,w0,w207,w1,w3,w4],[w10,w69,w5,w2,w0,w1,w3],[w22,w5,w7,w2,w0,w1,w3,w4],[w41,w5,w7,w2,w0,w1,w3,w4],[w41,w5,w2,w0,w1,w3,w4],[w5,w16,w7,w2,w0,w1,w3,w4],[w5,w7,w2,w0,w61,w1,w3,w4],[w48,w5,w7,w2,w0,w1,w3,w4],[w37,w5,w7,w2,w0,w1,w3,w4],[w37,w5,w2,w0,w1,w3,w4],[w5,w7,w2,w0,w1,w14,w4],[w5,w7,w2,w0,w1,w3,w4,w81],[w5,w2,w0,w1,w3,w4,w81],[w43,w5,w7,w2,w0,w1,w3,w4],[w43,w5,w2,w0,w1,w3,w4],[w5,w7,w2,w8,w0,w1,w3,w4],[w5,w7,w2,w8,w0,w3,w4],[w50,w5,w7,w2,w0,w3,w4],[w32,w5,w7,w2,w0,w1,w3,w4],[w11,w5,w7,w2,w0,w1,w4],[w5,w7,w2,w0,w1,w3,w4,w26],[w23,w5,w7,w2,w0,w1,w3,w4],[w5,w7,w2,w0,w13,w1,w3],[w5,w7,w2,w0,w13,w3],[w10,w5,w7,w2,w0,w1,w3,w4],[w10,w5,w7,w2,w0,w1,w3],[w5,w2,w205,w0,w1,w3,w4],[w5,w2,w0,w1,w3,w4,w168],[w5,w2,w0,w1,w3,w168],[w44,w5,w2,w8,w0,w3,w4],[w11,w44,w5,w2,w0,w1,w4],[w44,w5,w2,w0,w1,w3,w4,w26],[w23,w44,w5,w2,w0,w1,w3,w4],[w44,w5,w2,w0,w13,w3],[w19,w5,w2,w8,w0,w1,w3,w4],[w19,w50,w5,w2,w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 464) (nx := stop_x_7) (decHints stop_P 10301 [7016905537856717542,7407133569910990383,7224308173315131050,16582520897741655854,130636282827947016,5978476265778372637,3410060352956725200,2450029606072158165,15015066282751954528,7728013571723287400,6947565532292800758,13140097325641153542,7765912292886777877,12758141420387944124,796967869519715093,12141857015208554286,411435307106320388,6582879150519979281,9989215004387243617,7764458929343990047,965637251190906894,6944658793482840863,15460028901554182358,15017488860304543080,15131003082119379931,5757004742735568653,13095295756200336239,1036264811348892613,4594781564485967741,10157830166762543069,15438372662769732555,13548622109636019712,14320439389109935046,13622210247065517163,6880706433969359824,17856787355242888449,15551184532193468453,69790601298038992,4279458573325832226,7835338019734396150,16240333088503540254,801143883565350991,4485336953462144060,3510521875156721419,12782307948735893683,9845257669085978133,2261122988875457098,3920716861219627370,1589231980970127203,1591483802303467030,3499151849388342294,14942404465703917151,17416465803613254138,13419798675093283321,1711720468873091904,16365544214118532862,17429808040005583025,9083968461237957554,12966116346518627083,10588215821651276006,7055675028981834218,6983500731955962602,6983500731955962090,16725984086420809898,9970845601637791889,4278300456876370206,17729372524209136104,16578047068146853538,7088773867952686659,7209810066409677410,16484847272775991566,1019415647492616482,12151029574750183460,7089334747226443368,5072256476817547874,16433687696916223067,4900514674967200784,13347264272944729666,2390671585995656080,4936686823500824846,7065694476819635782,16611560628848517390,17171915604215884449,833698103820419586,16592077063538491577,7052969497143414290,7353848635401856206,7642162227693183457,2247046753835443982,1247532418624789761,117553051671142048,4820574129091648783,7353838464462636774,11666163747818267105,352985100098473578,4788316776849686,16185970733603488234,6998208373657280929,10260573371647485409,16240228071102341473,1252248502623330659,1025707041359994428,13471939848177759775,1290982853353351408,2167429756937651742,1256238283177881452,16228992965887793726,7197040220314670145,801257970991922785,17431778364750761580,9083957600943389219,17590607619845677546,7053031126520096310,16590726726490677423,16433996727603585298,11646841526371225977,13249943176903660609,3845878441972564465,17384383153962522104,16281342652269584658,4675159592997552880,8008232944798331105,4843752207587296502,2167725743701697343,5012299626371319859,9524575066459832801,1244141267371236931,12734141252382237924,16466565175573219568,7057389234602239008,2458558306158178530,2179786209241343460,9287585594874584130,15814661109868200164,15213016059131686095,1582975819984908535,2176998797445378529,17429323212693504544,1374492957885732488,6120932091848496912,4766119616593338897,7183544131877273825,7350912787955232518,76635986498295312,16214084878953119905,16249815189986455552,16149406065560076081,3545143251119964433,3675184746194862337,4505305626798723328,2198014453776312970,12727439461618157696,4485352295573175043,11529745013675548446,1053858458109911070,1053858402810113887,36169650339187369,17449546413917536776,14191092770967666822,11079682675015890416,16439304538729156299,17074900336624296033,2950385676679681776,1586989189970405106,4759816893820700176,119048651913035838,7349953793760470049,1157713590308970976,756780732875302401,18338390841401549028,17360454748356676544,17428970298792802692,10312753394010616339,1446234099453931077,16861001045308807966,12955672576211686884,16271772502976437820,16228968926002864384,3320999091695259952,4702049588572198372,2170929300656742718,16439306399602053734,16231283293826449442,16361238329008717856,4688498055937396288,4904755563776254177,4774977669317476833,4765949785821815842,16244777473345784610,4692223811786007794,2598325326015832865,6849471327921721118,1449615800124882107,1014310570760085294,16231891415878365459,15196867057530643249,17732379163071276529,7369764887817479848,459884363059214583,12618274763132433382,15051061848324447491,4674543015213125377,4674484981007447305,8575072456743518649,6921203622888210944,5402702031170268815,747041213782030006,64948176263840004,2162010398309355407,12983319216894632106,2163621458790845942,16575046662450720263,2191144045352719888,4494704857038513834,12731641885402119776,10186587232617869750,17410723636093125633,15047264655381722141,11590162414636685984,6919324430606919488,17797785266650609158,7449183405307982038,15027099980617792768,17347036736354368779,15047545623823732743,16070144252885011712,8607819179922097745,6921580594970233263,16611560656615419662,16577209330488470177,1365404093334296081,2178673235627621393,16084218017700103583,17843012079606360896,2066902576224391049,4269657851966874079,7966807224965873887,3897799375282501183,10948451883126320815,11647400502724391198,1051573684826882785,3321230861387477439,17969889227489353264,4747217188964862791,6994621359174655508,16237710993423035409,11664754378786433009,1459696201425690138,9106668643901695502,1039217838363057772,2157755414755701215,12930361364256437015,4934956103879589392,16069320243085703804,11749441117116630385,16100849144289540123,17740512422493124465,7259656782511957750,17575244590409492467,3523997557059462941,16103865054289689724,16072968784330169713,1737809471834242929,16074052819062297597,18247036689885033345,12641395106774999274,17503405523010371438,16107439123071522845,2159618818117072513,16725966494539577496,4774352834585894545,7608369736819570182,14419954142250689721,4905007016782462180,1028865847746692871,5124605894984859762,10512553208900492791,16588714963784837162,2158937333212177920,7234656898996365048,4652745348508280390,10512537946300024766,10511140889730081822,12670584734610416033,16115882712693281528,5827438393951796081,2158360145812381504,10511200448295329577,1005295102912040517,2159636410319893509,2160480834469093273,17575611995701318089,2158420017170351373,17586811714284936970,5340689965044214301,16434448920539931103,9151592588735225331,10862408651432221168,15572871647883925656,10410666407030026468,11664074822689837279,16472511511820536136,18059961605853078656,367594691528473117,2157536135322341263,1005318013315560407,4677925060097830949,10511323593785127392,16937480762973663516,6498940613305179632,16213310633050519640,166878593410871296,85904706858786293,3963724153669722591,16081815706510822928,6773663944603283633,4702568467510920417,14850584656642840544,135464359848698282,2157471740493738463,17086116309476892987,1015630017512911327,1459695535705759258,9808262959041873166,2157766361818267875,16073013781431771609,2158072155477182369,27025104572702827,16096393431306711519,3958259107891633,16159102508973809899,1254801836196553026,16111660597789013951,10511241015826789200,16082355372638994718,1657606219779408720,9223909333471363552,15632251628833112298,1665761899430706944,10511263956458238431,15716982778006865935,12816979092807818736,16103170907148919819,3355324517824985441,17321090870027961419,18006528333879495453,10584587105106257043,75912340145562654,3317475074462990606,16456277147397670920,580412457240037128,17749212995174809664,10484906835313983369,18222718708246399790,10440470817518422557,823892731136959518,16073851685330820592,11404329075937456769,17934478557404373471,11026026707224226333,8205894094987260992,1289171032168339200,4891223993641545238,4702569429583610238,16244798593595290081,16258309410970132738,873125903879717250,2730493220208535410,4046653731254705671,17370772850029837850,5120105362201196573,1120904914132749895,3463677448021806659,3545537177154787591,8377620126142373441,13970010746129596895,4148675362247734339,1286615175591817441,16085089983004967391,1558772347399599440,1295380779118038849,3727606074368384823,1059760975821988145,3594412439627688788,9476597330537013296,2175306875671822499,567768026338942768,4473694968653680691,2162011361998029024,77737688465268872,16213343495675317729,16869929918971195394,11567497739091050625,589420284325399178,4124737627685334536,6782949088949968370,16438157194430399044,2203073864517157007,1009096320759374308,589419639313015873,640654780377597000,4613953254588481794,359801857704731712,2180279942037522400,1447314497740025410,4686329883361928222,2440988786396577345,4819311757684249618,16257504139985039329,1459801858194407969,1459801858240496702,3616975517778199070,3594226852980526865,2792758650645386292,1310091272104313313,2157807035185512512,135741998513693324,16168527397513188964,2748930535209444897,130636416230098464,153159779352446213,16333462866650117422,7233922712866004992,16609528408411193823,5755988730123273888,12835454527026307664,3327247389084032528,16301643471454877665,2406859386387579456,10309916179817179178,2441828485120327185,2172953277080084766,2748926541539967094,1215992128793108518,9253972782117344,2450523621718782635,1315070890993517088,1020821828639877952,16285313263229591328,64882872152140544,1036503522318771726,1038095587265700193,7953363702221514346,3316627377348281952,12733134108123857410,16213556796662153396,63346292107066208,1616257636736331489,2170663698654164454,17431778364747723242,8628834616880413,16429149119808017926,299530216685051936,17447754269469972032,16163595058881240349,16096149077408931873,2157895705869575121,4072166734369509965,15066331986624857972,360379096542343921,11760676396552282017,15122860293636497930,364810867607343895,2315733258578420000,5827940360860341506,2452829713654173776,13468596474189188624,2451844087610146902,2371745666177114592,2170737369977504223,11592442092872399360,16081803004429328190,12339302237426878417,4629825699807559906,1056978123753266674,1086248095046820160,6775913764975828509,1360140078261542385,12335379242168627998,1648931085093835568,4774449963395572242,2238890508382953762,16365537760923246100,72163276336799249,2778163650937028878,4616207510354142758,16186183420372393456,13118810852210761856,14979258170005200390,44224534443662848,2076686163205283611,3473131699888653086,45849235715973179,2318820202400186850,16203139962552455170,16221413704844778993,3675081335398854916,3319171629689213408,8434665945590010592,1153203040013036083,2441267855490088979,1302070325936136704,3522387622901071904,16222776684046065867,2458420245772181002,6944566436838834720,3523528026646122087,2170822849820991718,1720971069765857761,1609593235551937150,377176726843688464,1591461856269378128,1020154234860092476,3410062866325978172,2441477805332958117,17564640807203561951,1298727474269642578,16301946605871960321,3072070357539934480,16285055560175508254,15784593052091648080,1181670216332198114,16288154333388738849,2355991907682791698,9861772814670561340,12817915189009719307,3508903012343680544,18116850599942893112,4209496738646518379,13969900169257172794,3594438811849859116,2569934888185585568,16408036151029522238,3666548264865531889,2355387411731788323,6927099973946368512,16296540375682711906,5628919756948381872,2387201512601435170,6981418515994126859,14006500531142529286,12829366716065701667,2355395864227359279,4540226608531825152,1300218819759509025,16214918846734015985,7934762275646021107,3100976691384148447,838482771442262495,16627302103057900208,1204368481288666641,2157421850638017310,1289012528728367054,395786755577352559,3450284139648785909,2453087621611462133,16285220960279781643,17428704188247900337,1662710310825239329,2819784559999192830,16293478154728056622,3324536339940041230,18308134269524781603,8225576444000085762,1360701843099038177,126471583156020094,30537964616159248,2432041127609632108,1591528916235852839,2373909236127896079,1280929681130856988,5700977389203071425,795851933572079090,2053392894004044396,1304058032970334492,2306524708237848578,2738429495879435534,15785413728543318241,2792762464305638178,2511616776830376718,6995797766656012305,3039844034100994226,1017816178666184882,13979185467386267659,16288163195273749750,3711928226574114994,3524748385963450922,3462769186074458910,16082389605040643888,3395135990720766449,3038278555456779042,3034902412182868447,9159817800128257822,2464364149556638248,202131949919275827,801113430219755040,16078045287567925504,2742165167195748849,2499249237830800918,801958540325806700,76810761979177514,7791809139005333515,18095657988851371506,16005212536522351266,2170823776077225986,12745762050761752587,4687755859278384672,2306421627265435201,2594148152796128806,1216173157765918900,828864691519402251,289360940414091274,8719162439947783684,796644681871919504,2381843589507335168,12826850414779572516,504596720596951040,1018131415069502983,2306160905549254186,12691179896945385504,17366478301258514912,63251753334726922,14924349725631176459,148068078593126881,2229808551108402955,3540161533557486366,18383115352958185018,8218518632683217457,16216055381498060978,4963281511443796146,11603243458344588431,8074409066344167737,12682717166904219441,2355578189520772640,2535229580641178112,8102099841357803795,1013347343369568481,2180341779384120096,18383114398993359026,2612691283434680546,2606987635270435118,16230447358469676564,2043455906583158785,992288251693772277,2157803793029138183,17429018863798968383,8421766684869660717,72389650862179840,580404712843575598,2748926567257082382,16171110085109551072,23151514173497457,15011908089795334149,8102217987513470990,3310673836652910816,7310714867540877408,12686286869219766556,11176898405341355710,15762421372691707653,9622134315318316558,15000917516077772277,4679290522322349554,5971861414364492256,16193806265806180432,17830334623794273362,16934972907501060299,9822366937782607621,6043848382815340293,1359838619364098320,77089461221658117,72354488263860225,16177177161940140334,14546868632597618848,16148954011491234273,16148954011491234127,16150717573799075953,10543576667661409783,1359821031469977090,16159725325801688581,18304901434528321791,148058045598261760,1009344136597278209,1009097768164000258,589419656511622657,185758093948829454,5415000067631341344,4542231097294987922,16071678969984387337,3312692276102892306,16225894110386643153,12691952835601830623,1163863913316519940,10660829699743211536,16149504811171981280,1309978909096927265,9079453524461220576,17794249846311543263,505211634351469837,11520367140991404814,2512767799296073360,16145687311278989346,17429018728771489874,3311603724452929837,4469128086177505360,2474461915051413509,1058434977403830556,9822597438993532206,6043848382815340293,3310673836116020752,9745232407534035121,578763173373937698,9079870419471565288,17933377635973587423,16199779864384954555,74062005624889490,10232716143902982414,149426946701468383,1728829262742290689,16069037251361324551,8071026116904748066,292583519331295234,13979216261875312385,4900514705613921313,10912282851681553399,8102099373191741488,14525428723449098352,16145653222745443841,1019517901098852641,16285124005216649766,16150474385048870400,2315659793967940050,390523796389495328,66405013886395051,1327912243286781618,16150473872912528077,1062481238831459154,5544701047401451,12947852983201169723,6365937398168894211,387588521786744842,2306441165599089323,1009369412517371950,2337933497334890978,16286461969182040578,16285141816177642384,8102609186320162816,12691709036884684912,275246578661177748,17544923686872690160,2166362270760927789,3311237622562625067,2512923027635888018,16297950710563279820,12696456530756678115,3311009061238738448,1383413321372348707,1455470821418865329,3320889124948402974,17501372010118541164,1640073543925060397,3101605990800241331,3665767429368722143,11758321173326578457,16095970683194007777,477634658199018290,1144304500463773222,14321642404058359488,12953247470168445110,9083969574119091696,17434329096617062883,6265005378931298861,16072800332334358507,16153051854165422146,232233410775670576,4818697956875256543,451168115572720645,11201628703478773035,8111252931907961567,3312695858684669959,4818581408645356436,2500239061340663291,15289140208115581487,16169099071703920897,16080994633033515697,89516424345861698,17594986164990447105,9224269242907771616,3098567661597232648,3310161191765073963,16069102865046757141,38281610093527890,7146635030795771955,16202544398430398194,3312028108594283186,5047965387541421141,11284945402670902123,16173884150194925792,1247794028048613392,17327321974711726772,17488690918288245293,193843853506861341,5971539095942615775,12715637986525622968,5971539254238184114,3310161305510030169,5971514839683574693,1061371018186069355,12274013181481931022,2810428174321448325,427258127917580327,6465398555554855760,12694256261438375792,5824612224135922946,5971579961448197104,445276176155749903,2512735294737014647,3977486797568617981,9477885415949561731,4048243285678281183,3312189577006496056,16092819413545200516,1022572774112278098,3596139936973610650,3690187463740825219,16746122809044760447,17956389585566572177,12894419200127497773,3311350317865713442,16789542587289661830,4818889482970043058,8103152688387342347,1157443675794459024,38595006196646787,1216537187653255650,18085043236770018,2314851445437898756,63613485935886880,3976109436699168,2315413230900625986,10821570560965226026,8290571662507929824,16077906604266320104,12991074988362508338,5446174563202238272,16664445294339170928,1216612945812363073,1009406513015546386,16087670039199121890,2451895537283107473,9253765815223008,2306406105231663140,16288957873986215568,11392860073273201664,195130346756290027,16082650393901969467,153155605696033378,90881078139465963,1186419101574169313,1374506507601588270,2045442857663389441,5758724254804816607,6823493303344692917,85903749634469361,5899789956176535921,4130609346716642800,459612600907521947,16205690843372212343,4060086383985840179,1005259351931254528,3976118885632921702,3539463036615015952,2130730308764698593,16390836778300670718,230493028565939968,207450579172535795,16941983529193385457,1239947784988188907,1288085570718853904,3111426462349914158,1005241897185242096,1013310883029443444,9455326109681845040,9224753439843737390,3310295296259948771,2576953945335152419,17886046990051580664,1022443571648691485,3311766271971377887,63998184316395765,16082624946674786110,3976105870378270834,306012996199800576,12754553882315629023,2337486493006253568,16169943497375085024,17149900927065326259,3310294357494522009,576513736915878295,176168318553649160,1011061475023849326,16070408273926237199,10714882984696086945,10232372830049263691,3034850546196471961,149427633895026657,8514619704290078,4890977610815648001,16074156586601156672,1445817122288442210,16073682288814326848,17611594736192131890,111778499898980893,12983299250274255105,1050185217044832000,4629771077209689587,4900084651548160736,4890924873064256576,3463391289004196868,530884491544420638,2828333011677941872,1665839341383197298,3750957535000491123,8377329384514773315,16375441319091716276,3450137874220940817,17488166183151873520,3990997471852566061,3761699846335226827,3310676919558790932,936219518418424631,12686271680416321205,16397064047393104142,136020652232699909,3494250015472692723,4747108471598563587,2307008500162887744,2314852545503039490,279504797903495200,2594603626426035732,215630787810373155,1450849797490688551,16225954279833350942,1291193970070839619,361130328097620240,16361035250374271056,8277387546343206915,4051003464999633676,9800364411142015038,2162633948410285616,8277373341554650611,3993461548319291,224620548459791075,233627738704835358,16144009530081021497,16145424318437793428,792870126717964304,8133669160866590977,508924480855146672,2162027852529140483,1013438421872480295,12732275040582643936,810087212093361664,16232064902389930720,289459689765396803,1316181664177599278,1318994085383642625,477908235395924481,9861772680282250784,17294017045760958684,1225016679749181250,1318992917972525536,801079854127776257,2162293029312966880,2729193872669400834,2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w19,w23,w5,w2,w0,w1,w3],[w19,w10,w5,w2,w0,w1,w3],[w103,w5,w2,w8,w0,w1,w3,w4],[w57,w5,w2,w8,w0,w1,w3,w4],[w57,w5,w2,w0,w1,w3,w4],[w5,w16,w2,w8,w0,w1,w3,w4],[w51,w5,w2,w8,w0,w1,w3,w4],[w51,w5,w2,w0,w1,w3,w4],[w5,w2,w8,w0,w1,w3,w4,w219],[w5,w2,w0,w1,w3,w4,w219],[w116,w5,w2,w8,w0,w1,w3,w4],[w116,w5,w2,w0,w1,w3,w4],[w11,w5,w2,w8,w0,w1,w4],[w5,w2,w8,w0,w13,w1,w3],[w10,w5,w2,w8,w0,w1,w3,w4],[w10,w5,w2,w8,w0,w1,w3],[w5,w159,w2,w0,w1,w3,w4],[w140,w5,w2,w0,w1,w3],[w5,w84,w2,w0,w1,w3,w4],[w5,w2,w0,w1,w3,w4,w114],[w5,w2,w0,w1,w3,w114],[w11,w50,w5,w2,w0,w1,w4],[w96,w5,w2,w0,w1,w3,w4],[w96,w2,w0,w1,w3,w4],[w5,w158,w2,w0,w1,w3,w4],[w10,w32,w5,w2,w0,w1,w3],[w10,w11,w5,w2,w0,w1],[w191,w5,w2,w0,w1,w3,w4],[w5,w160,w2,w0,w1,w3,w4],[w10,w5,w2,w0,w1,w3,w26],[w5,w2,w0,w25,w1,w3,w4],[w23,w10,w5,w2,w0,w1,w3],[w5,w197,w2,w0,w1,w3,w4],[w5,w2,w302,w0,w1,w3,w4],[w152,w5,w2,w0,w1,w3,w4],[w5,w195,w2,w0,w1,w3,w4],[w5,w2,w206,w0,w1,w3,w4],[w169,w10,w5,w2,w0,w1,w3],[w10,w152,w5,w2,w0,w1,w3],[w43,w10,w5,w2,w0,w1,w3],[w10,w5,w195,w2,w0,w1,w3],[w116,w10,w5,w2,w0,w1,w3],[w10,w5,w2,w0,w303,w1,w3],[w222,w10,w5,w2,w0,w1,w3],[w10,w5,w2,w206,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 464) (nx := stop_x_7) (decHints stop_P 3121 [2337333160475378144,7928765123169101280,1153521739255121378,2314870068634190113,1301541263006368260,207799048661517312,2453901183457299970,135671600702041640,2323928052450487840,366232549095252000,5774179747267600720,1300998117349806817,1022895530237276643,2266118757289365813,153155582612799518,16072807339099494543,2117501048204406914,1013505769651507726,64763494361927218,7137763272969549318,7125082764379972366,2287584665922441185,3683399902474396446,2465686909272383282,16076740511803502931,15361203631735853186,231185792504246496,16956240635625660197,8078982750617059157,6167132086996156423,16506215349783724767,12760123673751391744,15842271851536667955,15784657875472478437,8575386954162397919,13067863781089336064,13384511527136354541,5902830291212173662,2821223921444271419,5766274292483091200,8095705995669134285,18356303608673071111,3316063207750112301,9430344818866062597,9812763431335702023,4478556532220551031,12691274761203904801,12708511841144995872,17595317501361655338,4263413580325631501,508396250088546305,1017850928742534688,506381210252021281,144152573391143438,1297599780110737922,12685315287294153216,1018622834645143082,2454776429815212720,2675384517078681344,5912786989050130979,2353980788457754626,16333181649541878277,63738817942786577,32055371954709006,517353345503985890,144680338932041479,12733118714656989218,2472513579059425364,12922485005855229291,2158700874760416054,14708181665330626778,3602895243283782434,16091374384905847346,17739109809841375106,3314899112661540656,2498176184024433122,16213216072852734687,6354007195047170056,16179232228931408607,1166485153252564759,26514585979387918,2175239586623172779,3506949626038102832,16159955474035400211,2531023755627135523,2481888498024542483,12961993094020989207,12687733284442014720,2821260942663418138,2453092083295105202,18022826481697861899,13005480278107394017,3310552714124471805,6787243364181991878,3650218020252623841,12816964169098133985,76000296804904449,18302913650606605070,72389651347923207,2157507904369856878,1288150508441239595,12899206603268435984,16213041250735743235,16956299991736782849,17357750382250250720,176326497425143853,16213500777964166926,3675220068006036224,16213487721405144880,1153168896619130881,1157953342533406830,515382890087854128,9572485939855904,1153519642724139522,3467228417163661342,16077308808638169570,3594279489497863601,3311028848190170910,4187839831521551064,7736679485380103736,3593905702238880288,17452062099440960223,7718593136991328301,153161021098439168,3687888649676780334,7070091910435582432,2749413616516211168,16168204266622821902,6980976213481360913,3463289966793130001,16150473550435901488,16095902452121869842,6989637761303054769,3310955112744247825,266522034919444503,3545142401691792129,153139442094287617,16145425420007632992,15997466640314540487,16177176362037076203,3311518203855318516,7737449995494744117,2441267855554015712,135686341066236416,148481207318938337,3522379099283063300,63332355947765963,1166485149066489360,16222003254909853954,10512090317989268257,3715719932303581726,2157913319451160523,3312153924818035308,1009424964391482167,7066743755178631266,9676674612466194,2440966528739312098,3310955096064271918,157070391783764039,7713376632150434306,432382947860590603,17428689635482927406,16169943555507824938,10661393062014541840,8133626134430588896,2314865747126264032,2450243943915380750,640074157706912033,506381210252026369,2315415367110893680,10583213630913912834,3612205763861339937,16115846160477855794,17437981470804151729,2453074684366174509,3315247626272317963,16130486933510197983,680852265370650002,1010126190288232203,4251419740775813855,266750332829413377,12817309411672341307,770175701809158966,822751526893063713,1814371081222403599,12322518122940149234,2378149093182603298,135678644013105665,2490528714639544848,2368928756409819696,2306091500768988674,2314973836693594222,9083964531027345952,7930841009695170036,16246487198069752080,1432177804390374913,1161964851384290832,1161386509119729680,16213082912489213456,2450083546185732104,5625805382108582880,2170737369976873440,153178608467247360,8461970606923778,207730742071005218,2742171158655869442,18307746107513245714,16293515344815919617,2770244277004017169,12826291458680104561,1017850910230055712,3982330089708839031,4616771749335762823,1009936890436731616,536059227727208484,8224703225736396864,1360650528121888992,8215164327632703714,31648825674310144,1018132236955820039,81366196953812515,16150472184400228866,794053052549169696,1018132241049452770,18383114379612065316,2408902300784537826,3594187160023014945,2513331716389724446,16288148903438655838,2463717702126527040,16221451153787938033,4477107161555607089,10512039788849013025,4944429290196427467,4603307868524783906,11046061206093984880,2603718447632343563,12747202840406461991,2172745097050288416,2842301956727288331,16659069107897136926,8594909569692940176,10426527098623652980,1018990135519092921,3522537161774280231,18313657170717210338,813756576537372418,1009899239177585378,2306091500752210722,517357475719024654,16285139880797012482,801678120859074736,13334630950343021072,1228954993388728844,2323893181276545552,2967293342617837680,3324554697363754528,12835505357997351392,495958969631055396,2450523376448898846,8566421858152022560,1018180920947030498,2731184839765503521,2958340548821328926,2064669346574]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 195 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w6,w5,w2,w0,w1,w3,w4],[w6,w2,w0,w1,w3,w4],[w45,w2,w0,w1,w3,w4],[w21,w5,w2,w0,w1,w3,w4],[w47,w5,w2,w0,w1,w3,w4],[w36,w5,w2,w0,w1,w3,w4],[w27,w5,w2,w0,w1,w3,w4],[w92,w5,w2,w0,w1,w3,w4],[w5,w17,w2,w0,w1,w3,w4],[w69,w5,w2,w0,w1,w3,w4],[w5,w7,w2,w0,w1,w3,w4],[w44,w5,w2,w0,w1,w3,w4],[w19,w5,w2,w0,w1,w3,w4],[w5,w2,w8,w0,w1,w3,w4],[w5,w2,w0,w1,w133,w3,w4],[w50,w5,w2,w0,w1,w3,w4],[w32,w5,w2,w0,w1,w3,w4],[w11,w5,w2,w0,w1,w4],[w5,w2,w0,w1,w3,w4,w26],[w23,w5,w2,w0,w1,w3,w4],[w5,w2,w0,w13,w1,w3],[w5,w2,w0,w1,w3,w4,w221],[w10,w5,w2,w0,w1,w3,w4],[w10,w5,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 195) (nx := stop_x_8) (decHints stop_P 1768 [12690971084167273355,1243264466541296483,12114588262256942870,17658449048176846911,16768325589754392496,2237879042775233969,13483511802250717369,10034275855587057896,13975485175219425038,5697583449156591195,5715038191687245484,11660941208026300906,17392626852112010014,10009811469127016322,4583807841210109823,13905397887336864590,18016920100400607067,6894154125001945613,12896163060131596871,10041773224519945263,16903681884064472030,2208072233015501553,12820130000631084532,6585876489972528056,2166600173382098876,7030044553770852284,13107922564012560175,14776150449764690099,12820091249221557195,2210072338615837146,12820266735054331967,13308675754588963578,17561142824953145523,10320876041057242101,12998490802081173154,10057092895866579635,1242745264931552046,11795230553927707137,12370014482162400030,1779356291454925489,1247231108137554959,1447320203453086478,11424402969250066190,1423787552274901169,16229886686953335326,3959595408777223841,10022956590334863883,12745480452166758625,16239594227666718227,10038791979437855473,12767295864920652575,2168133779562363624,11664617046720688618,807260814538198814,17765373084069401066,3417052389973537920,8026908820517403327,2200956891420106257,12341884479691337999,6409154564977673204,5384814958287170321,11630815482810941930,18216788571404603166,17560587245216041760,15861947745241894688,12949454705548988296,84144547902845413,10305443219389664719,5363586422560229113,7276662182893696271,4270272255239032635,9861839419717957880,15889899806177948892,18227115198935786420,1418931004673571675,9509415740529020731,1025601417775816251,3439664836730152372,13018687489820183490,14451430958322529205,5384814540553628493,1382579765449391215,3340340470350830475,4720295974876943391,6049653005206242289,7705834042359526831,9817721222901534299,17410710182766181832,6799103009485714461,8354483245550134705,14947315578564365935,16725740692390928205,9167623601670059024,10022955452432139282,17357219370542127889,16258242601676593993,17590522834963471857,6562560210722773840,17909353100789608878,9358844717153180842,4961986222938341601,6576861055204149263,3022166293155714804,6603544673072190484,12839300471994523422,9861799542792334010,9164362668984886492,9669474538827152051,9861837132279758008,17358140583938483420,7052587477958733793,10024643175583388913,12327226029347902751,17707790071265057009,4268116078492761867,14896129731731083243,12934315778455699130,17912217234839375386,11490404435971721364,1418997496693530105,10735114005820160782,4299719639396077371,1549144928245529515,12370426080916141695,3319684748353315569,12330482337402806751,1721414350588326174,17590523855596792526,12326641480431165776,1257031022600053022,17429388923341214961,5833320486215296797,4268190821412591089,15758634689578136045,12442341529529055742,12950861266043251771,4299720126866789306,16085515440617664827,4277027919414293873,4268020565721168731,4288544203474188623,17586059200792603166,4256949890737803204,4258911745950270177,12421192393831640862,4256940554203111083,1929479879198223419,12327688821628645804,17874401991098804254,5740831957055699075,4296504288609986045,18071725646752130810,13306721788629826488,5124519900062927754,1066134009567488827,18141707455715521983,13580318542646885363,4272432481938685131,16406910564384272863,14649281986384109041,8205342652868325604,5324298955821265851,7777974615800499771,1217011194890417076,11797807780729764532,12950861301507698235,8002521719022285562,12325871395932494665,12367142625560147071,8502601544047966222,8046590286696411716,5384814348824952611,13022990150135397291,12342289896088849228,12370046410001460027,12340404712317338683,17518803241243492110,4731893630584832505,5516659617975639217,7633902080661578923,6337879327699061444,13599388942895721233,13597725231966632636,16250659935968217932,14649279269108478127,16238623594003763940,12342885247534943409,16229616330592949419,3321990540660367683,1256235822159612696,6575993372175960862,12342099557947061684,1027807934936755003,17357344348551559883,1923367302734753731,18208366328336730926,12975215724439474536,14624367717919279948,3521757369218890932,13811356204116261565,4740914629545032374,12983538269179131083,2158774391461649916,2159337341946367848,9358383397392736136,15274746197139582139,17393447458294406191,1097455313847771398,14055471825325897459,14177069101294075066,14611295448092315130,117530]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 24 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w5,w2,w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 24) (nx := stop_x_9) (decHints stop_P 60 [18018773859423090223,4578773206022720369,10038797046497532091,17705672530888013855,13390813394523609984,2279373061870014709,11372136520809910523,2206008437083600143,17518990448592745743,2006352]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 8140380057986681992
def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [10, 3]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 1]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [14, 9]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [16, 13]⟩, ⟨.or, [17, 15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 10) (p1 := 42) (p2 := 46) (p3 := 47) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127653__k13

theorem PEqualNP.Outside.V_meta_127653__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8140380057986681992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8140380057986681992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127653__k13.upper, PEqualNP.Outside.V_meta_127653__k13.lower⟩
