import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127505__k13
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
def w1 : Nat := 14757395258967641292
def w2 : Nat := 18374966859414961920
def w3 : Nat := 18446462603027742720
def w4 : Nat := 18446744072277895850
def w5 : Nat := 18446744069414584320
def w6 : Nat := 18446744073456906480
def w7 : Nat := 12297829382473034410
def w8 : Nat := 281470681787050
def w9 : Nat := 18229723555195321596
def w10 : Nat := 18229723554925833452
def w11 : Nat := 18446744073423220462
def w12 : Nat := 17216961135462248174
def w13 : Nat := 17361641479790960800
def w14 : Nat := 3689348814455579170
def w15 : Nat := 281470681805040
def w16 : Nat := 71777214289019050
def w17 : Nat := 3472328296227680304
def w18 : Nat := 1085102592486935050
def w19 : Nat := 18374966857988876800
def w20 : Nat := 18446744072850558156
def w21 : Nat := 18229723553780508840
def w22 : Nat := 4042322160
def w23 : Nat := 18374966859163299840
def w24 : Nat := 1085102592318504960
def w25 : Nat := 4008636142
def w26 : Nat := 3689348814691381296
def w27 : Nat := 5787213827046133840
def w28 : Nat := 18085043209519168250
def w29 : Nat := 1347440720
def w30 : Nat := 18446744072109465760
def w31 : Nat := 18446744070223048752
def w32 : Nat := 18446744073625336570
def w33 : Nat := 14974415777465028302
def w34 : Nat := 281470681804526
def w35 : Nat := 71777214293606640
def w36 : Nat := 18432388630850633676
def w37 : Nat := 280375465126400
def w38 : Nat := 18158790778715962368
def w39 : Nat := 18446739679958006784
def w40 : Nat := 1095216660650
def w41 : Nat := 17361641480868913376
def w42 : Nat := 18446742978492890880
def w43 : Nat := 14974415776319703690
def w44 : Nat := 18446744070762025040
def w45 : Nat := 287953294971241130
def w46 : Nat := 18446744073187418336
def w47 : Nat := 18158790778721467476
def w48 : Nat := 4244438268
def w49 : Nat := 18446462601596108800
def w50 : Nat := 217020518497387010
def w51 : Nat := 18446744073659022588
def w52 : Nat := 280375465148160
def w53 : Nat := 2863311530
def w54 : Nat := 1085102592554307086
def w55 : Nat := 17216698429492559872
def w56 : Nat := 18158790778447522816
def w57 : Nat := 18442521884633399280
def w58 : Nat := 1414812756
def w59 : Nat := 1085102593665945680
def w60 : Nat := 6148914691152302160
def w61 : Nat := 18374403900871474942
def w62 : Nat := 18446462602775122000
def w63 : Nat := 14757451553103998702
def w64 : Nat := 70932776479359228
def w65 : Nat := 14757395259776105724
def w66 : Nat := 18374966859129744896
def w67 : Nat := 18446462602775101440
def w68 : Nat := 281470681807610
def w69 : Nat := 6076574518398440532
def w70 : Nat := 17361658038237330170
def w71 : Nat := 723401728380766730
def w72 : Nat := 18370463191067066096
def w73 : Nat := 18374966859168542800
def w74 : Nat := 18446462603027763280
def w75 : Nat := 281470681784480
def w76 : Nat := 868082074056920076
def w77 : Nat := 868082075134872652
def w78 : Nat := 13889313184910721216
def w79 : Nat := 16204198715729174752
def w80 : Nat := 17361641481104715502
def w81 : Nat := 1012762419733073422
def w82 : Nat := 3472328295958192160
def w83 : Nat := 18446744072547383994
def w84 : Nat := 4210752250
def w85 : Nat := 71777214293475566
def w86 : Nat := 1085102593834375770
def w87 : Nat := 4919131752989213764
def w88 : Nat := 11574427654092267680
def w89 : Nat := 12659530246579202730
def w90 : Nat := 18446739679958002688
def w91 : Nat := 18446742977061235200
def w92 : Nat := 9838263505978427528
def w93 : Nat := 16927600444109941482
def w94 : Nat := 18446742978240245840
def w95 : Nat := 2459565876494606882
def w96 : Nat := 17072280789786094828
def w97 : Nat := 17940362863843014904
def w98 : Nat := 18432107379212156928
def w99 : Nat := 3689348814725067314
def w100 : Nat := 6148914689804861440
def w101 : Nat := 17361376567555543120
def w102 : Nat := 1080880403494997760
def w103 : Nat := 18446687779573189836
def w104 : Nat := 4393751544490
def w105 : Nat := 13527612320434006698
def w106 : Nat := 15914838024376868060
def w107 : Nat := 17149969068787297792
def w108 : Nat := 1095216660720
def w109 : Nat := 280375465144320
def w110 : Nat := 281470681808124
def w111 : Nat := 70932776478310636
def w112 : Nat := 1084258154755919628
def w113 : Nat := 3689348814152405008
def w114 : Nat := 17361641481374203646
def w115 : Nat := 18085043208171727530
def w116 : Nat := 18374403900601986798
def w117 : Nat := 18446739679958006868
def w118 : Nat := 18446742978206559812
def w119 : Nat := 14757395259237129436
def w120 : Nat := 18446463697958094062
def w121 : Nat := 18446742978492869120
def w122 : Nat := 66992066674950382
def w123 : Nat := 1224997790627664128
def w124 : Nat := 3038287259199220266
def w125 : Nat := 3689348813882916864
def w126 : Nat := 5497853135693827148
def w127 : Nat := 8102099357864587376
def w128 : Nat := 14974415773995368448
def w129 : Nat := 17361641477096079360
def w130 : Nat := 18229722472863562836
def w131 : Nat := 18374403899456662186
def w132 : Nat := 18446739678526351360
def w133 : Nat := 18446744073456865360
def w134 : Nat := 70932777888666876
def w135 : Nat := 1085102596360827120
def w136 : Nat := 3688504376926679856
def w137 : Nat := 4340410370284600380
def w138 : Nat := 6510615555426900570
def w139 : Nat := 7378697629483820646
def w140 : Nat := 13527612320703494842
def w141 : Nat := 17578661999635788530
def w142 : Nat := 18229723550950883328
def w143 : Nat := 18229723554386857164
def w144 : Nat := 18374966857989532170
def w145 : Nat := 18446744069684072464
def w146 : Nat := 808464432
def w147 : Nat := 281470681755696
def w148 : Nat := 281470681791162
def w149 : Nat := 281470681800928
def w150 : Nat := 281470850214570
def w151 : Nat := 1157442765409226768
def w152 : Nat := 1229782938230460432
def w153 : Nat := 3472331607647466034
def w154 : Nat := 3674993371882992384
def w155 : Nat := 14974415777431342284
def w156 : Nat := 16208139425533583598
def w157 : Nat := 17213020425657839328
def w158 : Nat := 17361641479959390890
def w159 : Nat := 17723342345244569840
def w160 : Nat := 18158790777306654720
def w161 : Nat := 18158790778717010960
def w162 : Nat := 18374966857821102080
def w163 : Nat := 18374966858894860288
def w164 : Nat := 18375811295804041730
def w165 : Nat := 18388477864458649392
def w166 : Nat := 18441958926089912302
def w167 : Nat := 18446462603027764308
def w168 : Nat := 18446740762289761516
def w169 : Nat := 18446742978240245760
def w170 : Nat := 18446744073389534444
def w171 : Nat := 18446744073709529770
def w172 : Nat := 3435973836
def w173 : Nat := 4278124286
def w174 : Nat := 70932776473854120
def w175 : Nat := 1085102593632259662
def w176 : Nat := 3472556784192895674
def w177 : Nat := 3617008641903833650
def w178 : Nat := 6148914690074349584
def w179 : Nat := 8319119875789312080
def w180 : Nat := 11719107999768421026
def w181 : Nat := 12153149036796881064
def w182 : Nat := 12297829383820475130
def w183 : Nat := 12659530243715891200
def w184 : Nat := 12731870419501494448
def w185 : Nat := 13455272147882261178
def w186 : Nat := 14178673876263027908
def w187 : Nat := 14468034567615334600
def w188 : Nat := 14757395259035013328
def w189 : Nat := 14757395259540303598
def w190 : Nat := 14973571339666640844
def w191 : Nat := 17216961135226446048
def w192 : Nat := 18374966859331074560
def w193 : Nat := 18422818335611355050
def w194 : Nat := 18446462602977236052
def w195 : Nat := 18446739679957985280
def w196 : Nat := 18446742978492887040
def w197 : Nat := 18446744070829397076
def w198 : Nat := 1426085120
def w199 : Nat := 3469659854
def w200 : Nat := 3705461980
def w201 : Nat := 3974950124
def w202 : Nat := 4278255360
def w203 : Nat := 4294966272
def w204 : Nat := 278159262018796
def w205 : Nat := 280375465143808
def w206 : Nat := 281251638476748
def w207 : Nat := 281406257299440
def w208 : Nat := 281470681804012
def w209 : Nat := 4203355644554990
def w210 : Nat := 67555025218437360
def w211 : Nat := 70932777619178732
def w212 : Nat := 71777215635804400
def w213 : Nat := 216176080967439104
def w214 : Nat := 217020518463700992
def w215 : Nat := 217020518733189136
def w216 : Nat := 217020519844827730
def w217 : Nat := 217021600829145770
def w218 : Nat := 287948901219696640
def w219 : Nat := 578721382704613384
def w220 : Nat := 795741901202000394
def w221 : Nat := 1084821113299406606
def w222 : Nat := 1229501458975559952
def w223 : Nat := 2314885530818453536
def w224 : Nat := 2531906049315840546
def w225 : Nat := 3544668469048913968
def w226 : Nat := 4629771061636907072
def w227 : Nat := 6076574518128952388
def w228 : Nat := 6124988953138320640
def w229 : Nat := 6148914690950186052
def w230 : Nat := 9982943851654580874
def w231 : Nat := 10127624197330734220
def w232 : Nat := 11574427655439708400
def w233 : Nat := 12153149038211693820
def w234 : Nat := 12249977906276641280
def w235 : Nat := 12659530246646574766
def w236 : Nat := 14757395256609620032
def w237 : Nat := 14757395258765525184
def w238 : Nat := 14902075604643794638
def w239 : Nat := 15046755950319947984
def w240 : Nat := 15987178196928613580
def w241 : Nat := 17289019829028581358
def w242 : Nat := 17289301307138157226
def w243 : Nat := 17289301308283481838
def w244 : Nat := 17348130476094714048
def w245 : Nat := 17365582190942810366
def w246 : Nat := 17433700174704734704
def w247 : Nat := 17506321826814554866
def w248 : Nat := 17578661999602102512
def w249 : Nat := 18157383382340401914
def w250 : Nat := 18158790778451979332
def w251 : Nat := 18229670572478749916
def w252 : Nat := 18229722472594074624
def w253 : Nat := 18229722472594074692
def w254 : Nat := 18229726866615107326
def w255 : Nat := 18370182884321394688
def w256 : Nat := 18374966858072764160
def w257 : Nat := 18374966859370134612
def w258 : Nat := 18442240478376099840
def w259 : Nat := 18446462602741415936
def w260 : Nat := 18446739679667219456
def w261 : Nat := 18446739679705358336
def w262 : Nat := 18446739679705362512
def w263 : Nat := 18446739679958002756
def w264 : Nat := 18446744073120046300
def w265 : Nat := 18446744073692708606
def w266 : Nat := 18446744073709486080
def w267 : Nat := 18446744073709498416
def w268 : Nat := 202116108
def w269 : Nat := 251662080
def w270 : Nat := 269488144
def w271 : Nat := 4294954188
def w272 : Nat := 4294962176
def w273 : Nat := 4294962412
def w274 : Nat := 1095216660718
def w275 : Nat := 1096564101370
def w276 : Nat := 4393751548144
def w277 : Nat := 187647121205930
def w278 : Nat := 262705969688302
def w279 : Nat := 280376812567120
def w280 : Nat := 281470917603054
def w281 : Nat := 281472029225200
def w282 : Nat := 57421771435671756
def w283 : Nat := 70932776679640300
def w284 : Nat := 71777214294262010
def w285 : Nat := 71777214294393084
def w286 : Nat := 71777214528360174
def w287 : Nat := 71777215636459770
def w288 : Nat := 144680345676153346
def w289 : Nat := 217020519272165424
def w290 : Nat := 217020519642711622
def w291 : Nat := 217020522708139260
def w292 : Nat := 287953294970716834
def w293 : Nat := 287953295210713328
def w294 : Nat := 287953296116565742
def w295 : Nat := 289360691352306692
def w296 : Nat := 361700864106168320
def w297 : Nat := 1085102592520621068
def w298 : Nat := 1085102592587993104
def w299 : Nat := 1085102593733317716
def w300 : Nat := 1085102593868061788
def w301 : Nat := 1229764104815706096
def w302 : Nat := 1229782937960972288
def w303 : Nat := 1291989857302614510
def w304 : Nat := 3472275313511108624
def w305 : Nat := 3544386989794013488
def w306 : Nat := 3616445683360346672
def w307 : Nat := 3689348814421893152
def w308 : Nat := 4485090715960753726
def w309 : Nat := 4629771061906395216
def w310 : Nat := 4919131753258701908
def w311 : Nat := 5859553999867367504
def w312 : Nat := 6148913226652668928
def w313 : Nat := 6148914691219674196
def w314 : Nat := 6872316419533068890
def w315 : Nat := 8463800220892803120
def w316 : Nat := 9259542123273814144
def w317 : Nat := 12297829383618359022
def w318 : Nat := 12297829383887847166
def w319 : Nat := 12297923206033615530
def w320 : Nat := 12320347724212513530
def w321 : Nat := 12370169555294268074
def w322 : Nat := 12587190073825341102
def w323 : Nat := 12658122850304700330
def w324 : Nat := 12731870419232006304
def w325 : Nat := 13599952493558414524
def w326 : Nat := 13889313185180209360
def w327 : Nat := 13889313185719185648
def w328 : Nat := 14754017507706719424
def w329 : Nat := 14757395257856002698
def w330 : Nat := 14757395259809791742
def w331 : Nat := 14974415777397656266
def w332 : Nat := 14974415777498714320
def w333 : Nat := 14974415777700830428
def w334 : Nat := 15770157678700714714
def w335 : Nat := 15987178197198101724
def w336 : Nat := 16638239752757634790
def w337 : Nat := 17072280790055582972
def w338 : Nat := 17207390840222969548
def w339 : Nat := 17216961135394876138
def w340 : Nat := 17216961135731736318
def w341 : Nat := 17289301307710819532
def w342 : Nat := 17294086455919964160
def w343 : Nat := 17361641480329937088
def w344 : Nat := 17361656943020669520
def w345 : Nat := 17420189169661047232
def w346 : Nat := 17433981653959635184
def w347 : Nat := 17577817561837401072
def w348 : Nat := 17651002172490708212
def w349 : Nat := 17723342345311941876
def w350 : Nat := 18158790778448309260
def w351 : Nat := 18229445395933320276
def w352 : Nat := 18229446478265079036
def w353 : Nat := 18229723554723717344
def w354 : Nat := 18302063728016555260
def w355 : Nat := 18302908165580189184
def w356 : Nat := 18302908165848628736
def w357 : Nat := 18316419170892316208
def w358 : Nat := 18374123533996261376
def w359 : Nat := 18374966859336317520
def w360 : Nat := 18374966859364629504
def w361 : Nat := 18374966859420204880
def w362 : Nat := 18375811296949366342
def w363 : Nat := 18375811296979382288
def w364 : Nat := 18429010879589711808
def w365 : Nat := 18442240684534530096
def w366 : Nat := 18445899635894321148
def w367 : Nat := 18446462602977214464
def w368 : Nat := 18446463696812772010
def w369 : Nat := 18446463697991782640
def w370 : Nat := 18446463698160210170
def w371 : Nat := 18446650250148948650
def w372 : Nat := 18446739678357921792
def w373 : Nat := 18446739679906688000
def w374 : Nat := 18446739679958002700
def w375 : Nat := 18446742977061235210
def w376 : Nat := 18446742978408675920
def w377 : Nat := 18446744069414628010
def w378 : Nat := 18446744069650386446
def w379 : Nat := 18446744069953560608
def w380 : Nat := 18446744070223040528
def w381 : Nat := 18446744070223049266
def w382 : Nat := 18446744070256734770
def w383 : Nat := 18446744073456909050
def w384 : Nat := 18446744073709547760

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
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w28,w9],[w71,w76]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w1,w0,w28],[w71,w1,w0],[w7,w0,w9],[w76,w7,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 4 [4112]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w7,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 1591483802437686806
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,4],[0,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,16]
def s1_QM : List Nat := [1,8,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,4,3,1,5,6,2,22,8,12,25,32,57,29,7,13],[15,16,26,41,49,54,55,19,24,27,33,34,35,37,50,51],[9,10,11,14,20,31,39,40,42,52,53,56,76,78,85,86],[17,18,21,23,28,30,36,38,45,46,47,48,58,59,60,43],[44,61,63,64,65,68,69,77,79,80,81,82,89,90,91,92],[62,66,67,70,71,72,73,74,75,83,84,87,88,93,94]]
def s1_d_1 : List (List Nat) := [[w12,w97],[w336,w0],[w139,w127],[w93,w9],[w96,w28],[w1,w334],[w7,w325],[w126,w138],[w124,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 9 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w7,w1,w0],[w92,w12,w0],[w95,w1,w97],[w87,w7,w97],[w124,w1,w0],[w126,w7,w0],[w127,w7,w1],[w92,w12,w97],[w12,w0,w97],[w7,w12,w97],[w1,w12,w97],[w12,w97],[w7,w1,w97],[w219,w12,w0],[w127,w92,w12],[w139,w7,w0],[w139,w1,w0],[w139,w92,w0],[w139,w12,w0],[w12,w28,w9],[w187,w12,w0],[w1,w79,w28],[w1,w93,w0],[w181,w12,w0],[w7,w79,w9],[w7,w96,w0],[w223,w1,w28],[w71,w1,w239],[w95,w186,w0],[w226,w7,w9],[w76,w7,w184],[w87,w180,w0],[w88,w1,w28],[w71,w96,w0],[w27,w7,w96],[w88,w96,w28],[w1,w96,w28],[w7,w96,w28],[w96,w0,w28],[w96,w28],[w126,w88,w28],[w138,w7,w1],[w138,w1,w0],[w138,w88,w1],[w138,w1,w28],[w181,w1,w28],[w7,w187,w9],[w17,w231,w7],[w27,w230,w1],[w7,w93,w9],[w76,w93,w0],[w17,w1,w93],[w78,w93,w9],[w1,w93,w9],[w93,w0,w9],[w93,w9],[w124,w78,w9],[w7,w78,w9],[w137,w7,w1],[w137,w7,w0],[w137,w7,w78],[w137,w7,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 9) (nx := s1_x_1) (decHints s1_P 36 [1297617239760962350,1419673888372175937,35031753810]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 62 = s1_d_2.length := by decide +kernel
def s1_d_3 : List (List Nat) := [[w95,w92,w1,w0],[w95,w7,w1,w0],[w87,w92,w7,w0],[w87,w7,w1,w0],[w316,w7,w1,w0],[w92,w7,w1,w97],[w7,w1,w0,w97],[w7,w1,w97],[w219,w7,w1,w0],[w127,w92,w7,w1],[w127,w7,w1,w0],[w127,w7,w1],[w92,w7,w12,w0],[w92,w1,w12,w0],[w92,w12,w0],[w95,w7,w12,w0],[w87,w1,w12,w0],[w1,w12,w0,w28],[w71,w1,w12,w0],[w7,w12,w0,w9],[w76,w7,w12,w0],[w7,w1,w79,w0],[w7,w1,w0,w61],[w81,w7,w1,w0],[w151,w7,w1,w0],[w92,w7,w1,w0],[w7,w1,w12,w0],[w223,w7,w1,w0],[w7,w1,w0,w247],[w288,w7,w1,w0],[w7,w1,w239,w0],[w95,w87,w7,w0],[w95,w87,w1,w0],[w95,w1,w0,w28],[w71,w95,w1,w0],[w226,w7,w1,w0],[w7,w1,w0,w348],[w295,w7,w1,w0],[w7,w184,w1,w0],[w87,w7,w0,w9],[w76,w87,w7,w0],[w71,w88,w1,w0],[w71,w7,w1,w0],[w88,w7,w96,w0],[w7,w1,w96,w0],[w7,w96,w0],[w126,w88,w7,w0],[w126,w7,w1,w0],[w126,w7,w0],[w27,w88,w7,w1],[w27,w7,w1,w0],[w88,w7,w1,w28],[w88,w1,w0,w28],[w88,w1,w28],[w71,w7,w1,w28],[w27,w1,w0,w28],[w7,w1,w28,w9],[w17,w7,w1,w28],[w7,w187,w1,w0],[w177,w7,w1,w0],[w88,w7,w1,w0],[w7,w1,w238,w0],[w7,w186,w1,w0],[w7,w1,w0,w28],[w71,w27,w7,w1],[w71,w27,w1,w0],[w7,w1,w106,w0],[w231,w7,w1,w0],[w27,w7,w1,w9],[w17,w27,w7,w1],[w7,w1,w93,w0],[w78,w1,w93,w0],[w1,w93,w0],[w124,w7,w1,w0],[w124,w78,w1,w0],[w124,w1,w0],[w76,w7,w78,w0],[w76,w7,w1,w0],[w17,w7,w78,w1],[w17,w7,w1,w0],[w7,w78,w1,w9],[w7,w78,w0,w9],[w7,w78,w9],[w181,w7,w1,w0],[w69,w7,w1,w0],[w76,w7,w1,w9],[w17,w7,w0,w9],[w7,w322,w1,w0],[w180,w7,w1,w0],[w7,w78,w1,w0],[w7,w1,w0,w9],[w76,w17,w7,w1],[w76,w17,w7,w0],[w7,w185,w1,w0],[w230,w7,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 62) (nx := s1_x_2) (decHints s1_P 177 [14428216426049504816,14247358747602568901,5439367271251625653,13022014959939421068,6474953432404703452,15094776618592746035,12514450834746736313,3223763747470291120,867801415139704013,8916209293947931436,14627885152348671948,13019582838821481949,5962719574864141584,18225025439934435343,4331056391343881131,12830661952900743600,11965836553854107337,1705808843604089049,269521832057627]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 95 = s1_d_3.length := by decide +kernel
def s1_d_4 : List (List Nat) := [[w92,w7,w1,w0],[w7,w1,w12,w0],[w95,w7,w1,w0],[w87,w7,w1,w0],[w88,w7,w1,w0],[w7,w1,w0,w28],[w71,w7,w1,w0],[w27,w7,w1,w0],[w7,w78,w1,w0],[w7,w1,w0,w9],[w76,w7,w1,w0],[w17,w7,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 95) (nx := s1_x_3) (decHints s1_P 186 [8965642678939231792,7735931041206551737,9051332943730300594,13393344332984858839,7713816289333676754,14318857657306097275,17586307817903210682,14533133580817390928,14967108324150920387,12743977258167815876,10064379826359701745,1129086234464846607,13335018835996100311,11201012706894967035,11599319361922904847,12824597600684415759,17499878869766896671,12885308844489445328,2246027513483549644,1102604562559131903,3399095083969082589,15909460598087348689,15790463293085316049,17415735512722101039,72512458010032]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
def s1_x_4 := toC16 s1_d_4
theorem s1_n_4 : 12 = s1_d_4.length := rfl
def s1_d_5 : List (List Nat) := [[w7,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 12) (nx := s1_x_4) (decHints s1_P 12 [8965642678939231792]) s1_cfg s1_l_4 s1_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 1880844493789993498
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,8,16]
def s2_QM : List Nat := [1,4,32,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w7,w184],[w93,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w7,w12,w0],[w87,w7,w0],[w7,w78,w0],[w17,w7,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w7,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 2170205185142300190
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,16]
def s3_QM : List Nat := [1,32,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3,4]]
def s3_d_1 : List (List Nat) := [[w12,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w7,w12,w0],[w1,w12,w0],[w12,w0],[w95,w1,w0],[w87,w7,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 1 [14]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 5 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w7,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 5) (nx := s3_x_2) (decHints s3_P 5 [274960]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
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
def s4_d_2 : List (List Nat) := [[w7,w1,w0]]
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
def s5_d_1 : List (List Nat) := [[w1,w247],[w238,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w1,w12,w0],[w95,w1,w0],[w1,w0,w28],[w71,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w7,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 7957419012188434030
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32,64]
def s6_QM : List Nat := [1,16,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1 : List (List Nat) := [[w7,w186],[w180,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w88,w7,w1],[w71,w7,w1],[w7,w78,w1],[w76,w7,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [16]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w7,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [12816]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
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
def s7_d_2 : List (List Nat) := [[w7,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 13744632839234567870
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,16,32,128]
def s8_QM : List Nat := [1,64]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 3 6 2 4 1365 4095 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w27,w12],[w87,w28]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w7,w12,w0],[w87,w7,w0],[w7,w1,w28],[w27,w7,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 4 [272]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w7,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [12816]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 8444378152304670
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
def s9_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,4],[0,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,16]
def s9_QM : List Nat := [1,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 4095 4 12 4096 68736258049 281474976710655 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 : List (List Nat) := [[w7,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [158]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 88947449870942524
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,6,[1,2,3],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,6,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,4,5,8],[0,1,6,7,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,16,32,256]
def s10_QM : List Nat := [1,2,64,128,512,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_6 : List (List Nat) := [[w7,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [3582]) s10_cfg (LevelN_nil true s10_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 89510408414429502
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,6,[1,2,3],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,6,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,4,5,8],[0,6,7,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,16,32,256]
def s11_QM : List Nat := [1,64,128,512,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_6 : List (List Nat) := [[w7,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [3070]) s11_cfg (LevelN_nil true s11_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 7 := lowSearch s11_B s11_l_6 (by decide +kernel)

def s12_T : Nat := 241509215155913562
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,4,[3,0,2],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s12_B s4_B s4_L (by decide +kernel)
def s12_Z : List SliceD := [(3689348814741910323,4,[3,0,2],false),(6148914691236517205,4,[2,1,3],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,3,[0,3,1],false)]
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
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(1,0,2)]),(0,[(1,0,1)]),(2,[(1,1,2)]),(2,[(1,0,2),(1,1,2)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,16,64,256,512]
def s12_QM : List Nat := [1,4,32,128,1024,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 8 8 1023 6 10 1024 1127000493261825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,5,4,8,9,2,3,10,6,7]]
def s12_d_3 : List (List Nat) := [[w1,w0,w193,w57],[w102,w1,w0,w193],[w323,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 3 [554]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 3 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w1,w0,w2,w193],[w7,w1,w0,w2,w57],[w102,w7,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 3) (nx := s12_x_3) (decHints s12_P 21 [666837597922665251,5439875]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 3 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w7,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 3) (nx := s12_x_4) (decHints s12_P 16 [7340972949509497134,34647]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 283168147373949934
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s13_B s5_B s5_L (by decide +kernel)
def s13_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,32,64,128,256,512]
def s13_QM : List Nat := [1,16,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w7,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [110]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 501596062246897398
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (71777214294589695,4,[2,0,1],false) := mkSlice (w := 0) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (12297829382473034410,3,[3,1,2],true) := mkSlice (w := 1) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (14757395258967641292,3,[3,0,2],true) := mkSlice (w := 2) s14_B s7_B s7_L (by decide +kernel)
def s14_Z : List SliceD := [(71777214294589695,4,[2,0,1],false),(18374966859414961920,4,[0,1,2],false),(3689348814741910323,3,[0,2,3],false),(6148914691236517205,3,[1,2,3],false),(12297829382473034410,3,[3,1,2],true),(14757395258967641292,3,[3,0,2],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_5
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(1,0,1)]),(1,[(1,0,2)]),(0,[(3,0,1)]),(1,[(2,0,2)]),(0,[(1,0,2)]),(1,[(1,1,2)]),(0,[(3,0,2)]),(1,[(2,1,2)]),(1,[(1,0,2),(1,1,2)]),(0,[(3,0,2),(1,0,1)]),(0,[(3,0,1),(1,0,2)]),(1,[(2,0,2),(2,1,2)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,4,5,6,7,9,10],[0,3,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,16,32,64,128,512,1024]
def s14_QM : List Nat := [1,8,256,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 18 18 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[2,3,4,5,0,18,19,20,21,1,6,7,8,9,10,11],[12,13,14,15,16,17]]
def s14_d_3 : List (List Nat) := [[w0,w28,w9,w2],[w76,w0,w28,w2],[w71,w0,w9,w2],[w71,w76,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 4 [2879097723]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 4 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w1,w0,w28,w2],[w71,w1,w0,w2],[w7,w0,w9,w2],[w76,w7,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 4) (nx := s14_x_3) (decHints s14_P 32 [13290423844414820709,217075153400976049,112572512]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 4 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w7,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 4) (nx := s14_x_4) (decHints s14_P 28 [3468089635498950944,1286309153880071]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 503847896420845310
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s15_B s4_B s4_L (by decide +kernel)
def s15_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false),(3689348814741910323,3,[0,2,3],false),(6148914691236517205,3,[1,2,3],false)]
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
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,4,5,6,7,9,10],[0,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,16,32,64,128,512,1024]
def s15_QM : List Nat := [1,256,2048,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 4 4 127 9 7 128 72624976668147841 9223372036854775807 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,3,2,4]]
def s15_d_4 : List (List Nat) := [[w7,w1,w12,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [2]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 1 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w7,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 1) (nx := s15_x_4) (decHints s15_P 17 [1432164550794424899,122910]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 552262331160725418
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (1085102592571150095,4,[3,0,1],false) := mkSlice (w := 0) s16_B s6_B s6_L (by decide +kernel)
def s16_Z : List SliceD := [(1085102592571150095,4,[3,0,1],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,32,128,256,512,1024]
def s16_QM : List Nat := [1,4,16,64,2048,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w7,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [110]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 1638772320090592958
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (18374966859414961920,6,[0,1,2],false) := mkSlice (w := 8) s17_B s1_B s1_L (by decide +kernel)
def s17_Z : List SliceD := [(18374966859414961920,6,[0,1,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,4,5,7,9,10,12],[0,6,8,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,16,32,128,512,1024,4096]
def s17_QM : List Nat := [1,64,256,2048,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_6 : List (List Nat) := [[w7,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [2558]) s17_cfg (LevelN_nil true s17_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 2012576792965946350
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s18_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (3689348814741910323,4,[3,0,2],false) := mkSlice (w := 0) s18_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s18_B s7_B s7_L (by decide +kernel)
def s18_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(3689348814741910323,4,[3,0,2],false),(17361641481138401520,4,[0,1,3],false),(18374966859414961920,3,[2,1,0],true)]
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
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(1,0,1)]),(2,[(1,0,1)]),(0,[(3,0,2)]),(0,[(3,0,2),(1,0,1)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,5,6,7,8,9,11,12],[0,4,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,32,64,128,256,512,2048,4096]
def s18_QM : List Nat := [1,16,1024,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 8 8 63 10 6 64 18300341342965825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,5,4,8,9,2,3,10,6,7]]
def s18_d_3 : List (List Nat) := [[w234,w12,w0,w2],[w228,w12,w0,w2],[w7,w338,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 3 [2594]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 3 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[w7,w12,w0,w2],[w234,w7,w1,w0,w2],[w228,w7,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 3) (nx := s18_x_3) (decHints s18_P 22 [108704545335554833,9765442]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 3 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w7,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 3) (nx := s18_x_4) (decHints s18_P 20 [610044655833060369,26541678878]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 2301374525774766064
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (3689348814741910323,4,[2,3,0],false) := mkSlice (w := 0) s19_B s6_B s6_L (by decide +kernel)
def s19_Z : List SliceD := [(3689348814741910323,4,[2,3,0],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[4,5,6,7,8,9,10,11,12],[0,1,2,3,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [16,32,64,128,256,512,1024,2048,4096]
def s19_QM : List Nat := [1,2,4,8,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w7,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [190]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 4539134736135503614
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s20_B s6_B s6_L (by decide +kernel)
def s20_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def s20_QM : List Nat := [1,256,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 15 12 4 16 18764998447377 281474976710655 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w7,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [110]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 12154274953883855020
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,8,32,128,2048,8192,32768]
def s21_QM : List Nat := [1,2,16,64,256,512,1024,4096,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := []
def s21_d_3 : List (List Nat) := [[w7,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 12298392341016521388
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s22_B s7_B s7_L (by decide +kernel)
def s22_Z : List SliceD := [(71777214294589695,3,[0,1,2],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,32,128,512,2048,8192,32768]
def s22_QM : List Nat := [1,2,16,64,256,1024,4096,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_3 : List (List Nat) := [[w7,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 16918030148870662856
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s23_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := []
def s23_d_3 : List (List Nat) := [[w7,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 17213583384201326306
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (71777214294589695,3,[2,0,1],false) := mkSlice (w := 0) s24_B s7_B s7_L (by decide +kernel)
def s24_Z : List SliceD := [(71777214294589695,3,[2,0,1],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768]
def s24_QM : List Nat := [1,4,8,16,256,4096]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_3 : List (List Nat) := [[w7,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 17293523497376477182
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s25_B s8_B s8_L (by decide +kernel)
def s25_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,13,14,15],[0,12])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,8192,16384,32768]
def s25_QM : List Nat := [1,4096]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 3 14 2 4 89478485 268435455 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := [[w7,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 1 [190]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 850996230292986
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (3689348814741910323,7,[0,4,2,3],false) := mkSlice (w := 0) s26_B s11_B s11_L (by decide +kernel)
def s26_Z : List SliceD := [(3689348814741910323,7,[0,4,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,4,5,6,7,8,10,16,17],[0,2,9,11,12,13,14,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,8,16,32,64,128,256,1024,65536,131072]
def s26_QM : List Nat := [1,4,512,2048,4096,8192,16384,32768,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_7 : List (List Nat) := [[w7,w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 1 [8702]) s26_cfg (LevelN_nil true s26_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T : Nat := 8725440812220350
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (71777214294589695,6,[0,1,4,2],false) := mkSlice (w := 0) s27_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s27_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s27_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (281470681808895,5,[0,3,1,2],false) := mkSlice (w := 0) s27_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s27_B s9_B s9_L (by decide +kernel)
def s27_Z : List SliceD := [(71777214294589695,6,[0,1,4,2],false),(3689348814741910323,6,[0,2,3,4],false),(6148914691236517205,6,[1,2,3,4],false),(281470681808895,5,[0,3,1,2],false),(18446462603027742720,5,[0,1,2,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_4
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,2,3,4,5,7,8,9,10,11,12,13,14,15,17,18,19,20],[0,6,16,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,4,8,16,32,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,1048576]
def s27_QM : List Nat := [1,64,65536,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 5 5 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[1,2,0,3,4]]
def s27_d_7 : List (List Nat) := [[w7,w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 23 [4468944274474270976,8483025136537090]) s27_cfg (LevelN_nil true s27_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 8 := lowSearch s27_B s27_l_7 (by decide +kernel)

def s28_T : Nat := 8838312552785510
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,17,21),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (71777214294589695,7,[4,1,0,2],false) := mkSlice (w := 0) s28_B s17_B s17_L (by decide +kernel)
def s28_Z : List SliceD := [(71777214294589695,7,[4,1,0,2],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,2,5,6,9,10,13,14,16,17,18,19,20],[0,3,4,7,8,11,12,15,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,4,32,64,512,1024,8192,16384,65536,131072,262144,524288,1048576]
def s28_QM : List Nat := [1,8,16,128,256,2048,4096,32768,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_7 : List (List Nat) := [[w7,w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [7678]) s28_cfg (LevelN_nil true s28_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 8 := lowSearch s28_B s28_l_7 (by decide +kernel)

def s29_T : Nat := 16993484787179388
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s29_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (12297829382473034410,6,[1,4,2,3],false) := mkSlice (w := 1) s29_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (71777214294589695,5,[0,4,1,2],false) := mkSlice (w := 0) s29_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (3689348814741910323,5,[2,0,4,3],false) := mkSlice (w := 0) s29_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (14757395258967641292,4,[4,2,0,3],true) := mkSlice (w := 2) s29_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (1095216660735,4,[1,2,0],false) := mkSlice (w := 0) s29_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (56294136361779,4,[2,3,0],false) := mkSlice (w := 0) s29_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_7 : SliceProp true s29_R s29_T (23925738098196565,4,[1,2,4],false) := mkSlice (w := 0) s29_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_8 : SliceProp true s29_R s29_T (2459565876494606882,4,[2,4,3],false) := mkSlice (w := 1) s29_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_9 : SliceProp true s29_R s29_T (6148820867675914240,4,[1,2,3],false) := mkSlice (w := 16) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_10 : SliceProp true s29_R s29_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_11 : SliceProp true s29_R s29_T (361700864190383365,3,[1,3,4],false) := mkSlice (w := 0) s29_B s4_B s4_L (by decide +kernel)
def s29_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false),(12297829382473034410,6,[1,4,2,3],false),(71777214294589695,5,[0,4,1,2],false),(3689348814741910323,5,[2,0,4,3],false),(14757395258967641292,4,[4,2,0,3],true),(1095216660735,4,[1,2,0],false),(56294136361779,4,[2,3,0],false),(23925738098196565,4,[1,2,4],false),(2459565876494606882,4,[2,4,3],false),(6148820867675914240,4,[1,2,3],false),(12297641735351828480,4,[1,2,3],false),(361700864190383365,3,[1,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_11
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(0,[(1,0,1)]),(1,[(1,0,3)]),(1,[(1,2,3)]),(1,[(1,0,3),(1,2,3)]),(0,[(1,0,2),(3,3,4)]),(1,[(1,0,3),(3,1,4)]),(9,[(1,0,2)]),(0,[(1,1,2),(3,3,4)]),(0,[(1,0,2),(3,3,4),(1,1,2)]),(0,[(1,0,2),(1,1,2),(3,3,5)]),(9,[(1,0,2),(1,1,2)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[2,3,4,5,6,8,9,10,11,12,14,18,19,20,21],[0,1,7,13,15,16,17,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [4,8,16,32,64,256,512,1024,2048,4096,16384,262144,524288,1048576,2097152]
def s29_QM : List Nat := [1,2,128,8192,32768,65536,131072,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 23 23 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[6,2,7,4,0,5,1,8,11,3,9,23,25,24,26,13],[15,27,12,14,16,17,28,29,10,18,19,20,21,22,30,31]]
def s29_d_3 : List (List Nat) := [[w7,w0,w36,w365]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 1 [44]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 1 = s29_d_3.length := rfl
def s29_d_4 : List (List Nat) := [[w7,w244,w36,w57,w3],[w112,w7,w36,w57,w3],[w206,w7,w0,w36,w57],[w207,w7,w0,w36,w57]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 1) (nx := s29_x_3) (decHints s29_P 6 [7516982050]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 4 = s29_d_4.length := rfl
def s29_d_5 : List (List Nat) := [[w64,w7,w1,w0,w2,w3],[w7,w1,w0,w2,w165,w3],[w7,w1,w0,w36,w57,w3],[w112,w7,w1,w0,w2,w3],[w7,w0,w36,w57,w3],[w7,w244,w0,w2,w36,w3],[w112,w7,w0,w2,w36,w3],[w206,w7,w0,w2,w36],[w207,w7,w1,w0,w2,w57]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 4) (nx := s29_x_4) (decHints s29_P 62 [6565721891519202096,6129727894699320754,12756199907330733312,16207236366952638256,12659865194042407344,15323]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 9 = s29_d_5.length := rfl
def s29_d_6 : List (List Nat) := [[w7,w1,w0,w9,w2,w3],[w17,w7,w1,w0,w2,w3],[w7,w1,w0,w2,w36,w3],[w7,w0,w2,w36,w3],[w282,w7,w0,w2,w3],[w7,w1,w0,w2,w57,w3],[w210,w7,w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 9) (nx := s29_x_5) (decHints s29_P 209 [3666043777559775099,7214204800673383216,8655356851083150150,3779086542060925152,3665983083160757300,6774455317891768368,2458425223458982403,7714949993291100723,1432238194538819809,2162165442959183361,6773942970977710818,2695600374630887906,16249289834153554203,2596981340223575376,16286511691750125634,93533665043841]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_x_6 := toC16 s29_d_6
theorem s29_n_6 : 7 = s29_d_6.length := rfl
def s29_d_7 : List (List Nat) := [[w7,w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := levelStep_fast (nl := 7) (nx := s29_x_6) (decHints s29_P 33 [3139212411236402814,13479432638969393593,111680291275]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 8 := lowSearch s29_B s29_l_7 (by decide +kernel)

def s30_T : Nat := 89772916815622142
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (6148914691236517205,7,[1,2,3,4],false) := mkSlice (w := 0) s30_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (18446462603027742720,7,[0,1,2,3],false) := mkSlice (w := 16) s30_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (3689348814741910323,6,[0,2,4,3],false) := mkSlice (w := 0) s30_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (6148820867675914240,6,[1,2,3],false) := mkSlice (w := 16) s30_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s30_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (17361641481138401520,4,[4,3,1,0],true) := mkSlice (w := 4) s30_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (18374966859414961920,4,[4,2,0,1],true) := mkSlice (w := 8) s30_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (56294136361779,4,[0,2,3],false) := mkSlice (w := 0) s30_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (93823560602965,4,[1,2,3],false) := mkSlice (w := 0) s30_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_9 : SliceProp true s30_R s30_T (23925738098196565,4,[1,2,4],false) := mkSlice (w := 0) s30_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_10 : SliceProp true s30_R s30_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s30_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_11 : SliceProp true s30_R s30_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s30_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_12 : SliceProp true s30_R s30_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s30_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_13 : SliceProp true s30_R s30_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s30_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_14 : SliceProp true s30_R s30_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s30_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_15 : SliceProp true s30_R s30_T (3674993371882992384,3,[4,2,0],true) := mkSlice (w := 8) s30_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_16 : SliceProp true s30_R s30_T (5787213827046133840,3,[4,3,1],true) := mkSlice (w := 4) s30_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_17 : SliceProp true s30_R s30_T (6124988953138320640,3,[4,2,1],true) := mkSlice (w := 8) s30_B s7_B s7_L (by decide +kernel)
def s30_Z : List SliceD := [(6148914691236517205,7,[1,2,3,4],false),(18446462603027742720,7,[0,1,2,3],false),(3689348814741910323,6,[0,2,4,3],false),(6148820867675914240,6,[1,2,3],false),(71777214294589695,5,[0,1,2,4],false),(17361641481138401520,4,[4,3,1,0],true),(18374966859414961920,4,[4,2,0,1],true),(56294136361779,4,[0,2,3],false),(93823560602965,4,[1,2,3],false),(23925738098196565,4,[1,2,4],false),(71776119077928960,4,[0,1,2],false),(217020518514230019,4,[0,3,4],false),(361700864190383365,4,[1,3,4],false),(1085086035472220160,4,[0,1,3],false),(3689292520605548544,4,[0,2,3],false),(3674993371882992384,3,[4,2,0],true),(5787213827046133840,3,[4,3,1],true),(6124988953138320640,3,[4,2,1],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_17
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(0,[(1,0,1)]),(0,[(1,0,2)]),(1,[(1,1,3)]),(0,[(1,1,2)]),(1,[(1,2,3)]),(1,[(3,1,2),(1,0,1)]),(1,[(1,1,3),(1,0,1)]),(2,[(1,0,1)]),(1,[(1,0,1),(1,2,4)]),(0,[(2,0,1)]),(1,[(1,0,1),(3,2,4)]),(2,[(0,0,3)]),(1,[(1,0,1),(0,3,4)]),(1,[(1,0,1),(1,3,4)]),(1,[(1,0,1),(3,3,4)]),(2,[(3,0,3)]),(1,[(1,0,1),(2,3,4)]),(11,[(0,0,2)]),(1,[(1,0,1),(1,2,3)]),(1,[(3,2,3),(1,0,1)]),(1,[(1,1,3),(3,2,4)]),(11,[(0,1,2)]),(13,[(1,0,1)]),(1,[(1,1,3),(1,0,1),(1,2,5)]),(1,[(1,1,3),(1,0,1),(3,2,5)]),(1,[(1,1,3),(1,0,1),(0,3,5)]),(1,[(1,1,3),(1,0,1),(3,3,5)]),(10,[(1,0,1)]),(1,[(1,1,3),(1,2,3),(1,0,1)]),(0,[(1,0,2),(2,0,3)]),(1,[(1,0,1),(3,2,4),(1,2,4)]),(2,[(0,0,3),(1,0,1)]),(2,[(3,0,3),(1,0,1)]),(2,[(0,0,2),(1,0,1)]),(0,[(0,0,3),(3,0,1)]),(1,[(1,2,3),(1,0,1),(1,2,5)]),(7,[(1,0,1)]),(12,[(0,0,2)]),(0,[(0,0,3),(3,0,2)]),(0,[(0,0,3),(1,0,2)]),(3,[(1,0,1),(1,0,2),(1,1,2)]),(12,[(2,0,2)]),(2,[(0,2,3),(3,0,3)]),(0,[(0,0,2),(1,0,2),(2,0,3)]),(8,[(3,0,1)]),(9,[(2,0,2)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,13,14,15,17,18,19,20,21,24],[0,12,16,22,23,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,8192,16384,32768,131072,262144,524288,1048576,2097152,16777216]
def s30_QM : List Nat := [1,4096,65536,4194304,8388608,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 64 64 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[11,7,9,15,4,3,2,12,0,19,17,45,13,14,6,64],[21,1,10,26,35,18,66,65,67,68,28,69,71,72,74,78],[80,82,8,70,73,75,76,77,79,83,84,85,86,88,89,16],[81,90,31,39,40,54,87,95,98,101,102,22,29,33,34,91],[93,94,97,99,100,103,24,25,30,32,36,37,43,62,92,96],[104,107,110,111,5,20,23,27,38,41,42,44,46,47,48,49],[50,51,52,53,55,56,57,58,59,60,61,63,105,106,108,109],[112,113]]
def s30_d_2 : List (List Nat) := [[w209,w72,w36]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_2 : LevelN true s30_T 2 s30_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 1) rfl rfl (by decide +kernel)
def s30_x_2 := toC16 s30_d_2
theorem s30_n_2 : 1 = s30_d_2.length := rfl
def s30_d_3 : List (List Nat) := [[w55,w12,w72,w36],[w12,w255,w72,w36],[w12,w72,w98,w36],[w156,w55,w0,w36],[w12,w72,w364,w3],[w209,w1,w72,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 1) (nx := s30_x_2) (decHints s30_P 3 [78659403]) s30_cfg s30_l_2 s30_n_2 rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 6 = s30_d_3.length := rfl
def s30_d_4 : List (List Nat) := [[w55,w12,w0,w2,w165],[w81,w308,w12,w2,w3],[w81,w17,w55,w12,w2],[w12,w0,w357,w2,w3],[w17,w12,w72,w2,w3],[w221,w17,w12,w2,w3],[w305,w12,w0,w2,w3],[w17,w12,w246,w2,w3],[w17,w55,w12,w2,w57],[w17,w157,w12,w2,w3],[w12,w61,w36,w57,w3],[w12,w0,w61,w2,w98],[w12,w0,w345,w2,w3],[w81,w12,w0,w2,w98],[w12,w0,w72,w36,w3],[w12,w72,w36,w3],[w107,w55,w12,w0,w36],[w107,w12,w0,w98,w36],[w12,w0,w245,w36,w3],[w122,w55,w12,w0,w36],[w55,w12,w0,w36,w57],[w102,w55,w12,w0,w36],[w157,w12,w0,w36,w3],[w156,w12,w0,w36,w3],[w102,w12,w0,w98,w36],[w112,w12,w0,w2,w98],[w1,w157,w61,w2,w3],[w78,w12,w72,w2,w3],[w328,w12,w72,w2,w3],[w306,w12,w72,w2,w3],[w1,w12,w72,w36,w3],[w1,w55,w12,w72,w2],[w1,w12,w255,w72,w2],[w303,w1,w12,w0,w3],[w136,w55,w12,w0,w2],[w301,w1,w12,w0,w2],[w190,w55,w12,w0,w2],[w1,w55,w241,w0,w2],[w1,w156,w55,w0,w2],[w278,w136,w12,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 6) (nx := s30_x_3) (decHints s30_P 36 [3394254116895121837,12734966695785181453,12767055266170731444,14749886137145147069,3504]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 40 = s30_d_4.length := rfl
def s30_d_5 : List (List Nat) := [[w12,w0,w2,w165,w3],[w81,w17,w12,w2,w3],[w17,w107,w12,w0,w2,w3],[w17,w12,w0,w2,w166,w3],[w122,w17,w12,w0,w2,w3],[w123,w17,w12,w0,w2,w3],[w17,w55,w12,w0,w2],[w17,w12,w2,w57,w3],[w12,w0,w61,w2,w36,w3],[w81,w12,w0,w2,w36,w3],[w107,w12,w0,w36,w3],[w122,w12,w0,w36,w3],[w55,w12,w0,w2,w36],[w12,w0,w36,w57,w3],[w102,w12,w0,w36,w3],[w112,w12,w0,w2,w36,w3],[w12,w0,w2,w98,w36],[w12,w0,w2,w98],[w81,w1,w12,w61,w2,w3],[w1,w107,w0,w61,w2,w3],[w123,w1,w0,w61,w2,w3],[w1,w55,w12,w0,w61,w2],[w1,w12,w61,w2,w57,w3],[w1,w12,w0,w358,w61,w2],[w81,w1,w107,w0,w2,w3],[w81,w123,w1,w0,w2,w3],[w81,w1,w55,w12,w0,w2],[w1,w12,w0,w72,w2,w3],[w1,w12,w72,w2,w3],[w1,w107,w12,w0,w166,w3],[w1,w107,w55,w12,w0,w2],[w1,w55,w12,w0,w2,w166],[w221,w1,w12,w0,w2,w3],[w1,w12,w0,w245,w2,w3],[w122,w123,w1,w12,w0,w3],[w122,w1,w55,w12,w0,w2],[w1,w12,w0,w246,w2,w3],[w123,w1,w55,w12,w0,w2],[w1,w55,w12,w0,w2,w57],[w102,w1,w55,w12,w0,w2],[w136,w12,w0,w2,w3],[w1,w157,w12,w0,w2,w3],[w222,w1,w12,w0,w2,w3],[w190,w12,w0,w2,w3],[w1,w12,w241,w0,w2,w3],[w1,w156,w12,w0,w2,w3],[w102,w7,w1,w0,w98,w36],[w112,w7,w1,w0,w2,w98],[w222,w7,w1,w0,w2,w3],[w136,w7,w12,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 40) (nx := s30_x_4) (decHints s30_P 341 [1084436309220346658,12830115266668212236,10101609333528731662,5409198159507947968,698844890596028827,3536170807467819790,14029049504629399409,13993472331809039146,1294152751245045188,2526801101116743517,13885689651235139564,13914356693057494725,2319600180300815619,16153235467826770656,1009002922965520656,807125247747019731,14470960690354508499,1521672085900418250,8299975808819868427,8283860598000714799,15143405892294647179,18097486565425216218,1497181567649037077,3297304482826809893,17441106484138127538,2358249701093676400,17028575350750195904,15131017766443204636,2368856920681877277,15691115114961903106,1233425690220384545,13627982551311235343,146385219069]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 50 = s30_d_5.length := by decide +kernel
def s30_d_6 : List (List Nat) := [[w17,w12,w0,w2,w3],[w12,w0,w2,w36,w3],[w1,w12,w0,w61,w2,w3],[w81,w1,w12,w0,w2,w3],[w1,w107,w12,w0,w2,w3],[w1,w12,w0,w2,w166,w3],[w122,w1,w12,w0,w2,w3],[w123,w1,w12,w0,w2,w3],[w1,w55,w12,w0,w2],[w1,w12,w0,w2,w57,w3],[w102,w1,w12,w0,w2,w3],[w7,w1,w9,w2,w57,w3],[w7,w1,w0,w2,w366,w3],[w7,w1,w0,w2,w165,w3],[w17,w7,w1,w2,w57,w3],[w7,w1,w0,w36,w57,w3],[w102,w7,w1,w0,w36,w3],[w112,w7,w1,w0,w2,w36,w3],[w112,w7,w1,w0,w2,w3],[w7,w1,w0,w2,w98,w36],[w7,w1,w0,w2,w98],[w7,w1,w0,w347,w2,w3],[w154,w7,w1,w0,w57,w3],[w136,w7,w1,w0,w2,w3],[w7,w1,w0,w2,w258,w57],[w7,w1,w0,w2,w258],[w320,w1,w0,w2,w3],[w7,w1,w190,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 50) (nx := s30_x_5) (decHints s30_P 717 [2162112670388486880,3137901520502894795,12760351530089652011,14092821006150275762,17488246741300513066,13516030366384560,1309158868525428956,1274785543914347534,12515801190826096,12745132798276010123,2536242372772889064,9277960681833173437,8076450718363861984,30416546237821408,2342575626741693741,2576640610002739824,2252065909140033778,17500637773128794659,15794736387215909456,1018698689170956857,3710178026318757325,2309827640180421905,3612261917029502722,15939049356434093035,10443903169356333298,1090452898931876354,2584999180878618818,6778778507388202450,16236287804488560149,1138672906424867253,16150085258276617944,17316889627482849729,18433865713391246832,6003600669521535216,2539785962459766805,1009370525192954943,8902677451637954,292174796959981058,15146168578693137438,8166491847242482436,1536217885773399216,1395554860606438919,16159443915995390257,1228975687049732144,16162295434998710291,3736877217110491200,2162375764956119536,3521899571356708355,1373063745442791840,3666354453286952755,14590714882075115797,16247636687769449383,16158991192374124549,16150717782948926225,16155067117030413123,3593962595552416534,3544647617030824752,16236350829478601499,11761849835052126643,16167385770706874337,2531075630212199207,1009371336665067555,36649322969858]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_x_6 := toC16 s30_d_6
theorem s30_n_6 : 28 = s30_d_6.length := rfl
def s30_d_7 : List (List Nat) := [[w1,w12,w0,w2,w3],[w7,w1,w0,w9,w2,w3],[w17,w7,w1,w0,w2,w3],[w7,w1,w0,w2,w36,w3],[w154,w7,w1,w0,w2,w3],[w7,w1,w342,w0,w2,w3],[w7,w1,w0,w2,w57,w3],[w210,w7,w1,w0,w2,w3],[w102,w7,w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := levelStep_fast (nl := 28) (nx := s30_x_6) (decHints s30_P 458 [386866148629734942,3193554341209365435,281015740563980773,16599893295181269038,1576448987968333315,1010229101992853728,7497938186347944721,1009947664376143456,16671768026412027397,1274994877038128645,16792111429343471968,6919286064024709506,14127162768429696612,8864990413866643461,2216018697516015632,9516481641744514044,4903645964973171748,136798029549212384,5061484277051687456,12701278859237393920,4469830799212822791,5827728835782537700,6557773624873324768,2619695697548916636,13212254568730822471,14100853999066438517,13632409007149929485,208291757644775856,1097545374803013659,6125161253909107408,16179214676056211771,530862965802272186,289072610233775118,9287584496163730462,16166590055312323584,176698120187743808,14136238970922862448,19140826725630981,129951079172]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_x_7 := toC16 s30_d_7
theorem s30_n_7 : 9 = s30_d_7.length := rfl
def s30_d_8 : List (List Nat) := [[w7,w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_8 : LevelN true s30_T 8 s30_d_8 := levelStep_fast (nl := 9) (nx := s30_x_7) (decHints s30_P 22 [15810931901636037390,13963622604358774454,386738]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 9 := lowSearch s30_B s30_l_8 (by decide +kernel)

def s31_T : Nat := 168884616698527658
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,17,21),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (1085102592571150095,6,[0,3,1,4],false) := mkSlice (w := 0) s31_B s18_B s18_L (by decide +kernel)
def s31_Z : List SliceD := [(1085102592571150095,6,[0,3,1,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,14,15,16,17,18,20,22,25],[0,2,4,6,19,21,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,8,32,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,1048576,4194304,33554432]
def s31_QM : List Nat := [1,4,16,64,524288,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_6 : List (List Nat) := [[w7,w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 1 [9982]) s31_cfg (LevelN_nil true s31_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 7 := lowSearch s31_B s31_l_6 (by decide +kernel)

def s32_T : Nat := 17213016027611327200
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
def s32_Z : List SliceD := []
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := fun _ h => by cases h
def s32_C : List (Nat × List (Nat × Nat × Nat)) := []
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[5,6,7,9,11,13,14,15,21,22,23,25,26,27,29,30,31],[0,1,2,3,4,8,10,12,16,17,18,19,20,24,28])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [32,64,128,512,2048,8192,16384,32768,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s32_QM : List Nat := [1,2,4,8,16,256,1024,4096,65536,131072,262144,524288,1048576,16777216,268435456]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 0 0 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := []
def s32_d_4 : List (List Nat) := [[w7,w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 17213020434247773922
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s33_B s24_B s24_L (by decide +kernel)
def s33_Z : List SliceD := [(281470681808895,4,[0,1,2,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15,21,22,23,25,26,27,29,30,31],[0,2,3,4,8,12,16,17,18,19,20,24,28])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s33_QM : List Nat := [1,4,8,16,256,4096,65536,131072,262144,524288,1048576,16777216,268435456]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_4 : List (List Nat) := [[w7,w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 1 [0]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def stop_T : Nat := 4394256834238
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13),(4,5,21),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (281470681808895,9,[0,5,1,2,3],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (71777214294589695,8,[0,1,2,5,4],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (3689348814741910323,8,[3,0,2,5,4],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (6148914691236517205,8,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18374966859414961920,8,[0,4,1,2,5],false) := mkSlice (w := 8) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (4294967295,7,[0,4,3,1,2],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (93823560602965,7,[5,2,1,3],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (6124988953138320640,7,[4,1,2,5],false) := mkSlice (w := 8) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (65535,6,[0,1,3,2],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (16711935,6,[0,1,4,2],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (14355442858917939,6,[2,0,5,4],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (23925738098196565,6,[2,1,5,4],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (3674993371882992384,6,[0,4,2,5],false) := mkSlice (w := 8) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (93458488382720,6,[1,2,5],false) := mkSlice (w := 8) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (12297829382473034410,5,[2,5,4,3,1],true) := mkSlice (w := 1) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (14757395258967641292,5,[2,5,4,3,0],true) := mkSlice (w := 2) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (858993459,5,[3,4,0,2],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (1095216660735,5,[0,5,1,2],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (16557098929935,5,[0,5,1,3],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (361700864190383365,5,[1,3,4,5],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (1080880403494997760,5,[0,1,4,5],false) := mkSlice (w := 8) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (1229782938247303441,5,[2,3,4,5],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (4042322160,4,[1,0,3,4],true) := mkSlice (w := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (225176545447116,4,[3,2,5,0],true) := mkSlice (w := 2) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (264913582878960,4,[3,1,0,5],true) := mkSlice (w := 4) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (57421771435671756,4,[4,2,5,0],true) := mkSlice (w := 2) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (67555025218437360,4,[4,1,0,5],true) := mkSlice (w := 4) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (2459565876494606882,4,[4,2,3,5],true) := mkSlice (w := 1) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (4919131752989213764,4,[2,5,3,4],true) := mkSlice (w := 2) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (5787213827046133840,4,[1,5,3,4],true) := mkSlice (w := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (255,4,[0,1,2],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (13107,4,[0,2,3],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (65280,4,[0,1,2],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (3342387,4,[0,2,4],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (16711680,4,[0,1,2],false) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (4278190080,4,[0,1,2],false) := mkSlice (w := 24) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (365072220245,4,[5,1,2],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (5519032976645,4,[5,1,3],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (16492674420480,4,[0,1,5],false) := mkSlice (w := 8) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (18764712120593,4,[5,2,3],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (14355223815585792,4,[0,2,5],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (23925373025976320,4,[1,2,5],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (360293467831665920,4,[1,4,5],false) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (1224997790627664128,4,[2,4,5],false) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (3674937296789962752,4,[0,2,5],false) := mkSlice (w := 24) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (61680,3,[3,1,0],true) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (15728880,3,[4,1,0],true) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (75058848482372,3,[3,2,5],true) := mkSlice (w := 2) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (88304527626320,3,[3,1,5],true) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (844437815230467,3,[0,5,4],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (4785147619639313,3,[2,5,4],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (19140590478557252,3,[4,2,5],true) := mkSlice (w := 2) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (22518341739479120,3,[4,1,5],true) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53 : SliceProp true stop_R stop_T (216176080698999552,3,[0,5,4],false) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54 : SliceProp true stop_R stop_T (280375465148160,7,[0,5,1,2],false) := mkSlice (w := 8) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55 : SliceProp true stop_R stop_T (56075093029632,4,[5,0,2],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
def stop_Z : List SliceD := [(281470681808895,9,[0,5,1,2,3],false),(71777214294589695,8,[0,1,2,5,4],false),(3689348814741910323,8,[3,0,2,5,4],false),(6148914691236517205,8,[1,2,3,4,5],false),(18374966859414961920,8,[0,4,1,2,5],false),(4294967295,7,[0,4,3,1,2],false),(93823560602965,7,[5,2,1,3],false),(6124988953138320640,7,[4,1,2,5],false),(65535,6,[0,1,3,2],false),(16711935,6,[0,1,4,2],false),(14355442858917939,6,[2,0,5,4],false),(23925738098196565,6,[2,1,5,4],false),(3674993371882992384,6,[0,4,2,5],false),(93458488382720,6,[1,2,5],false),(12297829382473034410,5,[2,5,4,3,1],true),(14757395258967641292,5,[2,5,4,3,0],true),(858993459,5,[3,4,0,2],false),(1095216660735,5,[0,5,1,2],false),(16557098929935,5,[0,5,1,3],false),(361700864190383365,5,[1,3,4,5],false),(1080880403494997760,5,[0,1,4,5],false),(1229782938247303441,5,[2,3,4,5],false),(4042322160,4,[1,0,3,4],true),(225176545447116,4,[3,2,5,0],true),(264913582878960,4,[3,1,0,5],true),(57421771435671756,4,[4,2,5,0],true),(67555025218437360,4,[4,1,0,5],true),(2459565876494606882,4,[4,2,3,5],true),(4919131752989213764,4,[2,5,3,4],true),(5787213827046133840,4,[1,5,3,4],true),(255,4,[0,1,2],false),(13107,4,[0,2,3],false),(65280,4,[0,1,2],false),(3342387,4,[0,2,4],false),(16711680,4,[0,1,2],false),(4278190080,4,[0,1,2],false),(365072220245,4,[5,1,2],false),(5519032976645,4,[5,1,3],false),(16492674420480,4,[0,1,5],false),(18764712120593,4,[5,2,3],false),(14355223815585792,4,[0,2,5],false),(23925373025976320,4,[1,2,5],false),(360293467831665920,4,[1,4,5],false),(1224997790627664128,4,[2,4,5],false),(3674937296789962752,4,[0,2,5],false),(61680,3,[3,1,0],true),(15728880,3,[4,1,0],true),(75058848482372,3,[3,2,5],true),(88304527626320,3,[3,1,5],true),(844437815230467,3,[0,5,4],false),(4785147619639313,3,[2,5,4],false),(19140590478557252,3,[4,2,5],true),(22518341739479120,3,[4,1,5],true),(216176080698999552,3,[0,5,4],false),(280375465148160,7,[0,5,1,2],false),(56075093029632,4,[5,0,2],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_51
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_52
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_53
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_54
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_55
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(52,[]),(53,[]),(2,[(1,1,2)]),(2,[(3,1,2)]),(2,[(1,1,3)]),(0,[(1,0,1)]),(2,[(2,1,3)]),(3,[(1,0,1)]),(0,[(1,2,3)]),(0,[(3,2,3)]),(3,[(1,0,4)]),(0,[(1,1,2)]),(3,[(3,0,4)]),(0,[(3,1,3)]),(2,[(1,2,3)]),(3,[(1,1,4)]),(4,[(1,3,4)]),(0,[(1,1,3)]),(2,[(2,2,3)]),(3,[(3,1,4)]),(5,[(1,0,3)]),(0,[(1,0,2),(1,2,3)]),(7,[(1,1,2)]),(0,[(2,1,2),(1,0,2)]),(6,[(1,1,2)]),(7,[(1,1,3)]),(6,[(1,0,2)]),(4,[(1,0,2),(1,3,4)]),(0,[(1,0,2),(1,1,3)]),(7,[(1,2,3)]),(0,[(1,0,1),(1,3,5)]),(0,[(1,0,1),(2,3,5)]),(6,[(1,0,1)]),(5,[(3,0,4)]),(0,[(2,1,2),(3,0,3)]),(0,[(1,0,1),(3,2,5)]),(7,[(3,1,3)]),(2,[(1,1,3),(1,2,3)]),(7,[(3,2,3)]),(2,[(1,1,3),(0,2,5)]),(5,[(0,0,4)]),(0,[(1,0,1),(0,3,5)]),(2,[(1,1,3),(3,2,5)]),(0,[(1,0,1),(3,3,5)]),(2,[(1,1,3),(3,4,5)]),(0,[(1,2,3),(1,0,1)]),(0,[(3,2,3),(1,0,1)]),(1,[(1,0,3),(1,1,5)]),(0,[(1,0,1),(1,2,5)]),(0,[(1,0,1),(1,1,3)]),(1,[(1,0,3),(0,2,5)]),(1,[(1,0,3),(2,2,5)]),(0,[(1,0,1),(0,4,5)]),(2,[(1,1,3),(3,0,5)]),(0,[(1,2,3),(1,1,2)]),(0,[(1,2,3),(1,1,3)]),(0,[(3,1,3),(1,2,3)]),(0,[(1,2,3),(0,4,5)]),(0,[(1,2,3),(3,4,5)]),(12,[(1,2,3)]),(0,[(3,2,3),(1,1,3)]),(0,[(1,1,3),(1,2,5)]),(0,[(1,1,3),(3,2,5)]),(0,[(1,1,3),(0,4,5)]),(0,[(1,1,3),(3,4,5)]),(2,[(1,2,3),(3,4,5)]),(5,[(1,0,3),(3,0,4)]),(0,[(2,1,2),(3,0,3),(1,0,2)]),(0,[(1,0,2),(1,0,1),(3,2,6)]),(5,[(1,0,3),(0,0,4)]),(5,[(2,0,1),(1,0,3)]),(9,[(1,0,1)]),(7,[(1,1,2),(0,3,4)]),(7,[(1,1,3),(3,2,4)]),(7,[(1,2,3),(3,1,4)]),(5,[(3,1,4),(1,0,3)]),(9,[(3,0,3)]),(6,[(2,0,2)]),(0,[(3,0,3),(1,0,1),(3,3,6)]),(7,[(1,1,2),(1,1,3)]),(7,[(1,1,2),(1,2,3)]),(0,[(1,2,3),(1,0,1),(0,4,6)]),(0,[(3,2,3),(1,0,1),(0,4,6)]),(7,[(3,1,3),(1,1,3)]),(7,[(1,1,3),(1,2,3)]),(7,[(3,2,3),(1,1,3)]),(6,[(1,0,2),(0,0,3)]),(34,[(1,0,1)]),(7,[(1,1,3),(3,0,3)]),(7,[(3,1,3),(1,2,3)]),(7,[(3,2,3),(3,1,3)]),(6,[(2,0,2),(0,0,3)]),(7,[(3,1,3),(3,0,3)]),(9,[(0,0,3)]),(0,[(1,1,3),(1,0,1),(0,3,6)]),(7,[(3,2,3),(1,2,3)]),(0,[(1,1,3),(1,0,1),(3,3,6)]),(2,[(1,1,3),(0,2,5),(1,2,3)]),(2,[(1,1,3),(3,2,5),(1,2,3)]),(0,[(1,0,1),(1,1,3),(0,4,5)]),(7,[(1,2,3),(3,0,3)]),(2,[(1,1,3),(3,4,5),(1,2,3)]),(2,[(1,1,3),(1,2,3),(3,4,6)]),(7,[(1,2,3),(3,0,4)]),(3,[(3,3,4),(3,1,4)]),(0,[(1,0,1),(0,3,5),(0,4,5)]),(7,[(3,0,3),(0,2,3)]),(6,[(1,0,1),(0,0,3)]),(6,[(3,0,1),(0,0,3)]),(7,[(2,2,3),(3,0,3)]),(0,[(1,0,1),(3,3,5),(0,4,5)]),(7,[(3,0,3),(3,2,3)]),(7,[(3,0,3),(1,1,4)]),(7,[(3,0,3),(1,2,4)]),(2,[(1,1,3),(3,4,5),(0,0,6)]),(0,[(1,2,3),(1,0,1),(1,2,6)]),(0,[(1,2,3),(1,0,1),(1,1,3)]),(2,[(3,0,2),(1,1,3)]),(0,[(1,2,3),(1,0,1),(3,4,6)]),(0,[(3,2,3),(1,0,1),(1,1,3)]),(0,[(3,2,3),(1,0,1),(3,4,6)]),(0,[(1,0,1),(3,2,5),(1,2,5)]),(0,[(1,0,1),(1,2,5),(1,1,3)]),(0,[(1,0,1),(0,3,5),(1,2,5)]),(9,[(0,0,3),(1,0,1)]),(9,[(3,0,3),(1,0,1)]),(0,[(1,0,1),(1,2,5),(0,4,5)]),(0,[(1,0,1),(1,2,5),(3,4,5)]),(0,[(1,0,1),(1,2,5),(0,4,6)]),(0,[(1,0,1),(1,2,5),(3,4,6)]),(4,[(1,0,4),(1,2,5),(3,1,6)]),(0,[(1,0,1),(3,2,5),(1,1,3)]),(0,[(1,0,1),(3,2,5),(0,3,5)]),(34,[(2,0,1)]),(0,[(1,0,1),(3,2,5),(0,4,5)]),(0,[(1,0,1),(3,2,5),(3,4,5)]),(2,[(1,1,3),(3,0,5),(1,2,3)]),(2,[(1,1,3),(1,2,3),(3,0,6)]),(0,[(1,0,1),(1,1,3),(3,2,6)]),(0,[(1,0,1),(1,1,3),(3,4,5)]),(0,[(1,0,1),(1,1,3),(0,4,6)]),(0,[(1,0,1),(1,1,3),(3,4,6)]),(5,[(0,0,4),(1,3,5)]),(38,[(1,0,2)]),(0,[(1,0,1),(0,3,5),(1,3,5)]),(0,[(1,0,1),(1,3,5),(0,4,5)]),(0,[(1,0,1),(1,3,5),(3,4,5)]),(0,[(1,0,1),(2,3,5),(3,3,5)]),(0,[(1,0,1),(2,3,5),(0,4,5)]),(0,[(1,0,1),(3,3,5),(3,4,5)]),(40,[(1,0,2)]),(0,[(3,2,3),(1,1,3),(0,4,6)]),(8,[(3,0,3)]),(0,[(1,1,3),(3,2,5),(0,4,5)]),(0,[(1,1,3),(3,4,5),(3,2,5)]),(7,[(2,1,3),(3,0,3)]),(6,[(3,0,2),(0,0,3)]),(7,[(1,1,2),(1,1,3),(1,2,3)]),(37,[(0,0,2)]),(13,[(2,0,2)]),(7,[(3,1,3),(3,0,3),(1,1,5)]),(42,[(3,1,2)]),(13,[(2,1,2)]),(13,[(1,1,2)]),(7,[(3,2,3),(3,0,3),(1,2,5)]),(54,[(1,2,3),(1,0,1),(1,2,5)]),(2,[(3,0,2),(1,2,3),(1,1,3)]),(54,[(1,2,3),(1,0,1),(1,1,3)]),(12,[(1,0,3)]),(54,[(1,0,1),(1,2,3)]),(54,[(1,1,2),(1,0,1),(3,2,5)]),(35,[(2,0,1)]),(13,[(3,0,2),(1,0,2)]),(35,[(1,0,1)]),(54,[(1,1,3),(1,0,1),(1,2,5)]),(54,[(2,1,3),(1,0,1),(1,2,5)]),(39,[(0,0,2)]),(0,[(1,0,1),(0,4,5),(2,2,5)]),(10,[(1,1,2),(0,3,4)]),(12,[(1,0,3),(0,1,4)]),(43,[(3,1,2)]),(54,[(1,1,3),(1,0,1),(3,2,5)]),(54,[(2,1,3),(1,0,1),(3,2,5)]),(54,[(1,0,1),(3,3,4),(1,1,3)]),(40,[(1,0,2),(1,1,2)]),(9,[(0,0,3),(1,1,4)]),(30,[(1,0,1)]),(13,[(1,0,1),(1,0,2),(1,1,2)]),(12,[(1,0,3),(1,2,3)]),(13,[(1,1,2),(2,0,3)]),(30,[(3,0,1)]),(54,[(1,0,1),(1,2,4),(3,1,5)]),(6,[(2,0,3),(0,0,1),(1,0,1)]),(8,[(0,2,3),(3,0,3)]),(13,[(1,1,2),(0,1,2)]),(55,[(1,0,1)]),(37,[(2,0,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,3,4,5,7,9,10,11,12,17,18,19,20,25,26,27,28,32,33,34,35,36,37,38,39,40,41],[0,6,8,13,14,15,16,21,22,23,24,29,30,31,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,8,16,32,128,512,1024,2048,4096,131072,262144,524288,1048576,33554432,67108864,134217728,268435456,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552]
def stop_QM : List Nat := [1,64,256,8192,16384,32768,65536,2097152,4194304,8388608,16777216,536870912,1073741824,2147483648,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 249 249 68719476735 28 36 68719476736 (ofL [68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[19,22,16,37,14,9,41,34,42,33,29,21,6,5,7,27],[8,45,31,15,139,46,13,10,35,49,2,3,81,237,56,39],[77,67,28,89,43,185,12,84,48,195,59,66,40,74,96,91],[153,20,71,145,30,64,78,23,149,188,95,55,85,225,94,72],[150,70,76,105,202,90,146,194,82,52,88,262,92,111,128,132],[250,60,215,263,87,101,117,32,209,249,260,280,282,255,83,147],[179,253,256,258,259,0,252,281,283,284,287,344,273,294,69,118],[148,223,257,264,265,274,275,341,63,73,123,187,251,254,261,266],[267,277,288,289,320,25,156,269,271,272,276,278,301,356,358,366],[367,1,11,57,93,114,268,270,292,302,333,349,383,432,433,436],[65,100,131,154,303,304,316,319,323,324,348,350,352,360,368,373],[374,386,389,390,419,44,53,61,141,239,285,290,307,311,336,346],[347,365,371,382,391,396,51,129,136,174,279,286,291,293,295,298],[299,312,334,337,351,353,354,361,377,399,404,406,409,417,418,435],[573,18,62,80,296,300,305,306,313,315,317,318,322,325,327,328],[329,330,331,332,340,342,343,345,357,359,363,364,372,376,379,384],[387,388,392,395,397,398,400,413,422,426,434]]
def stop_d_2 : List (List Nat) := [[w10,w262,w4],[w45,w10,w262]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [39835]) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
theorem stop_n_2 : 2 = stop_d_2.length := rfl
def stop_d_3 : List (List Nat) := [[w9,w39,w4,w46],[w45,w9,w3,w46],[w58,w39,w11,w6],[w104,w9,w11,w6],[w8,w47,w11,w6],[w9,w117,w11,w6],[w47,w117,w11,w6],[w34,w47,w11,w6],[w15,w47,w11,w6],[w8,w161,w11,w6],[w9,w23,w62,w11],[w8,w9,w120,w6],[w8,w130,w11,w6],[w8,w9,w118,w6],[w8,w9,w94,w11],[w63,w130,w4,w6],[w63,w9,w94,w4],[w14,w63,w0,w94],[w0,w10,w261,w4],[w10,w132,w4,w6],[w104,w10,w4,w6],[w10,w261,w4,w6],[w276,w10,w4,w6],[w45,w10,w49,w6],[w8,w45,w10,w6],[w218,w45,w10,w6],[w104,w45,w10,w6],[w45,w10,w67,w6],[w15,w45,w10,w6],[w10,w260,w4,w6],[w10,w373,w4,w6],[w8,w10,w164,w6],[w217,w10,w3,w6],[w8,w10,w91,w6],[w15,w10,w169,w4],[w10,w263,w4,w6],[w10,w374,w4,w6],[w292,w10,w3,w6],[w8,w253,w4,w6],[w8,w10,w94,w4],[w15,w10,w368,w6],[w0,w10,w372,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 2) (nx := stop_x_2) (decHints stop_P 12 [16104606158684217243,13051321639905114096,153]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 42 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w38,w9,w3,w4,w46],[w9,w19,w3,w4,w46],[w9,w163,w3,w4,w46],[w8,w9,w2,w4,w46],[w149,w9,w2,w4,w46],[w79,w9,w39,w5,w4],[w45,w79,w9,w3,w5],[w25,w22,w8,w9,w2],[w25,w0,w9,w39,w4],[w25,w8,w0,w21,w2],[w25,w8,w0,w10,w2],[w25,w69,w0,w39,w5],[w7,w9,w39,w5,w46],[w8,w10,w2,w4,w6],[w15,w10,w2,w4,w6],[w68,w10,w2,w4,w6],[w7,w10,w90,w4,w6],[w45,w7,w10,w3,w6],[w7,w0,w10,w132,w5],[w104,w7,w0,w10,w5],[w47,w3,w4,w20,w6],[w9,w2,w74,w11,w6],[w0,w47,w3,w11,w6],[w47,w3,w5,w11,w6],[w9,w39,w4,w11,w6],[w45,w9,w3,w11,w6],[w58,w38,w3,w11,w6],[w8,w38,w9,w11,w6],[w8,w64,w9,w11,w6],[w8,w21,w2,w11,w6],[w9,w2,w167,w11,w6],[w16,w50,w3,w11,w6],[w8,w50,w2,w11,w6],[w16,w10,w3,w11,w6],[w8,w10,w2,w11,w6],[w34,w10,w2,w4,w6],[w8,w9,w42,w11,w6],[w52,w8,w9,w11,w6],[w8,w9,w19,w11,w6],[w47,w3,w4,w11,w6],[w8,w16,w9,w11,w6],[w47,w9,w3,w11,w6],[w47,w3,w11,w6],[w9,w73,w3,w11,w6],[w34,w16,w9,w11,w6],[w15,w16,w9,w11,w6],[w8,w9,w66,w11,w6],[w9,w66,w3,w4,w46],[w161,w3,w4,w11,w6],[w8,w85,w9,w11,w6],[w8,w9,w23,w11,w6],[w9,w23,w3,w4,w46],[w8,w35,w9,w11,w6],[w37,w8,w9,w11,w6],[w40,w8,w9,w11,w6],[w75,w9,w2,w11,w6],[w9,w2,w62,w11,w6],[w8,w9,w2,w46,w11],[w34,w9,w2,w4,w46],[w150,w9,w2,w11,w6],[w15,w9,w2,w4,w46],[w22,w47,w3,w5,w11],[w8,w80,w0,w9,w2],[w24,w0,w47,w3,w11],[w41,w47,w3,w5,w11],[w41,w9,w39,w5,w4],[w45,w41,w9,w3,w5],[w54,w47,w3,w5,w11],[w0,w21,w39,w5,w11],[w58,w0,w39,w5,w11],[w104,w0,w9,w5,w11],[w0,w21,w195,w5,w11],[w294,w0,w21,w3,w5],[w0,w21,w362,w3,w5],[w25,w34,w0,w21,w2],[w8,w0,w47,w5,w11],[w0,w9,w117,w5,w11],[w0,w47,w117,w5,w11],[w34,w0,w47,w5,w11],[w8,w0,w161,w5,w11],[w8,w0,w9,w120,w5],[w8,w0,w130,w5,w11],[w8,w0,w9,w118,w5],[w26,w47,w3,w4,w6],[w1,w21,w39,w4,w6],[w58,w1,w39,w4,w6],[w1,w9,w132,w4,w6],[w104,w1,w9,w4,w6],[w45,w1,w21,w3,w6],[w58,w45,w1,w3,w6],[w1,w21,w195,w4,w6],[w1,w9,w117,w4,w6],[w1,w47,w117,w4,w6],[w8,w1,w47,w4,w6],[w15,w1,w47,w4,w6],[w1,w9,w23,w62,w4],[w40,w63,w9,w4,w6],[w8,w1,w130,w4,w6],[w8,w1,w9,w91,w6],[w8,w1,w9,w94,w4],[w63,w0,w130,w5,w4],[w8,w1,w0,w91,w31],[w1,w43,w3,w91,w6],[w1,w43,w19,w49,w6],[w8,w17,w1,w91,w6],[w8,w17,w1,w94,w4],[w15,w17,w1,w169,w4],[w176,w1,w0,w91,w5],[w16,w14,w80,w0,w3],[w8,w14,w80,w0,w2],[w8,w14,w0,w120,w5],[w8,w14,w0,w118,w5],[w1,w0,w23,w62,w11],[w280,w1,w0,w23,w4],[w8,w1,w0,w120,w6],[w8,w1,w0,w118,w6],[w8,w1,w0,w94,w11],[w237,w0,w2,w62,w11],[w8,w1,w41,w114,w2],[w1,w0,w70,w118,w5],[w40,w153,w0,w5,w11],[w16,w14,w10,w3,w6],[w8,w14,w10,w2,w6],[w216,w1,w2,w3,w30],[w16,w14,w33,w3,w6],[w8,w14,w33,w2,w6],[w150,w1,w188,w0,w2],[w14,w1,w0,w23,w62],[w40,w14,w63,w0,w6],[w8,w14,w1,w0,w94],[w75,w10,w2,w4,w6],[w208,w10,w2,w4,w6],[w150,w10,w2,w5,w6],[w110,w10,w2,w4,w6],[w8,w18,w10,w2,w6],[w0,w10,w90,w4,w6],[w45,w0,w10,w3,w6],[w10,w103,w42,w4,w6],[w1,w10,w90,w4,w6],[w45,w1,w10,w3,w6],[w13,w10,w90,w4,w6],[w45,w13,w10,w3,w6],[w10,w3,w90,w4,w6],[w10,w90,w4,w6],[w45,w10,w3,w4,w6],[w45,w10,w3,w6],[w293,w10,w3,w4,w6],[w56,w10,w49,w4,w6],[w8,w56,w10,w4,w6],[w56,w10,w67,w4,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 42) (nx := stop_x_3) (decHints stop_P 175 [17993322941622910495,16842652788955147233,18239545484818257136,17388288012363705522,16203841068839377842,3424477240016038334,11090097493930616054,18338502645056074255,17811710078103624819,10590266763341699955,3818805763070883995,1006887800198524959,14536809925416449006,3392610995588293113,3430373965282081211,2248696713227467191,9155238941760787136,9155240041092664111,17826082400152727515,8664806902510202739,1042653141173269327,17994607435942328623,5741039441088846721,15347246929807347349,11815634800993748216,17320796846258715455,17653986960533639140]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w15,w56,w10,w4,w6],[w10,w164,w3,w4,w6],[w10,w363,w3,w4,w6],[w8,w111,w10,w4,w6],[w15,w111,w10,w4,w6],[w10,w168,w42,w4,w6],[w16,w50,w10,w3,w6],[w8,w50,w10,w2,w6],[w252,w10,w3,w4,w6],[w8,w10,w42,w4,w6],[w15,w10,w42,w4,w6],[w10,w3,w91,w4,w6],[w10,w3,w169,w4,w6],[w52,w8,w10,w4,w6],[w52,w15,w10,w4,w6],[w211,w10,w3,w4,w6],[w10,w3,w121,w4,w6],[w10,w19,w49,w4,w6],[w8,w10,w19,w4,w6],[w10,w19,w67,w4,w6],[w15,w10,w19,w4,w6],[w250,w10,w3,w4,w6],[w10,w73,w3,w4,w6],[w8,w16,w10,w4,w6],[w15,w16,w10,w4,w6],[w283,w10,w3,w4,w6],[w10,w3,w196,w4,w6],[w10,w23,w49,w4,w6],[w8,w10,w23,w4,w6],[w10,w23,w67,w4,w6],[w15,w10,w23,w4,w6],[w350,w10,w3,w4,w6],[w10,w144,w3,w4,w6],[w8,w35,w10,w4,w6],[w15,w35,w10,w4,w6],[w281,w10,w2,w4,w6],[w37,w8,w10,w4,w6],[w40,w8,w10,w4,w6],[w150,w10,w2,w4,w6],[w109,w15,w10,w4,w6],[w108,w15,w10,w4,w6],[w8,w1,w13,w91,w6],[w8,w1,w13,w94,w4],[w15,w1,w13,w169,w4],[w33,w103,w42,w4,w6],[w18,w1,w23,w62,w4],[w8,w18,w1,w91,w6],[w8,w18,w1,w94,w4],[w1,w63,w0,w94,w4],[w0,w10,w90,w30,w4],[w45,w0,w10,w3,w30],[w272,w0,w10,w90,w4],[w0,w10,w132,w5,w4],[w104,w0,w10,w5,w4],[w45,w0,w10,w49,w5],[w8,w45,w0,w10,w5],[w218,w45,w0,w10,w5],[w104,w45,w0,w10,w5],[w0,w10,w260,w5,w4],[w8,w0,w10,w164,w5],[w217,w0,w10,w3,w5],[w8,w0,w10,w91,w5],[w0,w10,w263,w5,w4],[w8,w0,w253,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 42) (nx := stop_x_3) (decHints stop_P 59 [1021194446116814159,14785056980306426927,14847803686505348814,14479318878086820063,17379376663013357566,5724409184628789108,16203745821605048183,5743763808639840972,4583437302334028220,16352904236258756091,62201]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ stop_d_4_1)
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 stop_l_4_1)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 214 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w9,w2,w3,w5,w4,w46],[w9,w2,w3,w4,w46],[w79,w38,w9,w3,w5,w4],[w79,w9,w19,w3,w5,w4],[w8,w79,w9,w2,w5,w4],[w25,w9,w2,w3,w4,w6],[w25,w22,w9,w2,w3,w4],[w25,w0,w21,w2,w3,w5],[w25,w8,w0,w9,w2,w5],[w25,w0,w38,w9,w3,w4],[w25,w0,w21,w2,w3,w4],[w25,w50,w0,w2,w3,w4],[w25,w0,w9,w19,w3,w4],[w25,w8,w0,w9,w2,w4],[w12,w21,w2,w3,w5,w6],[w8,w12,w9,w2,w5,w6],[w12,w21,w2,w3,w4,w6],[w8,w12,w9,w2,w4,w6],[w22,w8,w12,w9,w2,w5],[w12,w0,w9,w39,w5,w4],[w45,w12,w0,w9,w3,w5],[w12,w0,w21,w2,w49,w5],[w8,w12,w0,w21,w2,w5],[w16,w50,w12,w0,w3,w5],[w8,w50,w12,w0,w2,w5],[w25,w8,w14,w0,w2,w5],[w8,w14,w12,w0,w2,w6],[w8,w24,w14,w12,w0,w2],[w37,w8,w14,w12,w0,w5],[w1,w0,w19,w3,w4,w46],[w1,w0,w163,w3,w4,w46],[w8,w1,w0,w2,w4,w46],[w149,w1,w0,w2,w4,w46],[w25,w26,w0,w2,w3,w4],[w25,w15,w1,w0,w2,w4],[w25,w65,w0,w2,w3,w4],[w25,w22,w8,w1,w0,w2],[w8,w1,w0,w114,w2,w4],[w25,w0,w10,w2,w3,w4],[w25,w8,w1,w13,w0,w2],[w25,w37,w8,w1,w0,w4],[w8,w26,w12,w0,w2,w5],[w12,w10,w2,w3,w4,w6],[w8,w65,w12,w0,w2,w5],[w8,w12,w0,w10,w2,w5],[w25,w69,w0,w38,w3,w5],[w69,w12,w0,w39,w5],[w7,w38,w9,w3,w5,w46],[w7,w9,w163,w3,w5,w46],[w149,w7,w9,w2,w5,w46],[w7,w79,w9,w39,w5],[w25,w7,w0,w9,w39,w5],[w22,w7,w12,w9,w39,w5],[w48,w7,w12,w0,w39,w5],[w84,w37,w8,w1,w0,w4],[w37,w8,w1,w0,w44,w4],[w69,w1,w0,w39,w5,w4],[w45,w69,w1,w0,w3,w5],[w8,w7,w9,w2,w20,w6],[w8,w7,w9,w2,w11,w6],[w7,w1,w0,w9,w132,w5],[w7,w1,w0,w2,w194,w5],[w53,w48,w8,w1,w0,w2],[w53,w8,w1,w0,w21,w2],[w58,w189,w0,w2,w3,w5],[w134,w7,w1,w0,w49,w5],[w148,w1,w0,w2,w31,w4],[w68,w17,w1,w2,w4,w6],[w8,w7,w1,w80,w0,w2],[w7,w10,w19,w3,w5,w6],[w8,w7,w10,w2,w5,w6],[w10,w2,w3,w4,w6],[w7,w56,w10,w3,w5,w6],[w7,w10,w23,w3,w5,w6],[w15,w7,w10,w2,w5,w6],[w10,w2,w3,w4,w6,w32],[w86,w1,w2,w3,w4,w6],[w68,w1,w13,w2,w4,w6],[w60,w10,w2,w3,w4,w6],[w10,w116,w2,w3,w4,w6],[w227,w10,w2,w3,w4,w6],[w7,w56,w10,w3,w4,w6],[w7,w10,w19,w3,w4,w6],[w7,w10,w23,w3,w4,w6],[w8,w7,w10,w2,w4,w6],[w15,w7,w10,w2,w4,w6],[w0,w10,w355,w3,w5,w4],[w8,w0,w10,w116,w2,w5],[w7,w0,w10,w90,w5,w4],[w45,w7,w0,w10,w3,w5],[w8,w7,w0,w56,w10,w5],[w8,w7,w0,w10,w19,w5],[w0,w10,w19,w3,w5,w4],[w8,w319,w0,w10,w2,w5],[w37,w8,w7,w0,w10,w5],[w8,w0,w10,w2,w5,w4],[w0,w56,w10,w3,w5,w4],[w7,w0,w10,w90,w5],[w8,w0,w9,w2,w31,w4],[w9,w2,w3,w4,w83,w6],[w8,w17,w9,w2,w4,w6],[w21,w2,w3,w4,w20,w6],[w16,w9,w3,w4,w20,w6],[w8,w9,w2,w4,w20,w6],[w0,w47,w3,w5,w4,w20],[w29,w9,w2,w3,w11,w6],[w0,w21,w2,w3,w11,w6],[w16,w0,w9,w3,w11,w6],[w8,w0,w9,w2,w11,w6],[w21,w2,w3,w5,w11,w6],[w16,w9,w3,w5,w11,w6],[w8,w9,w2,w5,w11,w6],[w38,w9,w3,w4,w11,w6],[w64,w9,w3,w4,w11,w6],[w21,w9,w2,w3,w11,w6],[w21,w2,w3,w4,w11,w6],[w58,w9,w2,w3,w11,w6],[w50,w2,w3,w4,w11,w6],[w10,w9,w2,w3,w4,w6],[w10,w2,w3,w4,w11,w6],[w9,w3,w42,w4,w11,w6],[w52,w9,w3,w4,w11,w6],[w9,w19,w3,w4,w11,w6],[w16,w9,w3,w4,w11,w6],[w16,w9,w3,w11,w6],[w9,w66,w3,w4,w11,w6],[w85,w9,w3,w4,w11,w6],[w9,w23,w3,w4,w11,w6],[w35,w9,w3,w4,w11,w6],[w9,w2,w49,w4,w11,w6],[w9,w2,w3,w11,w6,w171],[w8,w9,w2,w3,w11,w6],[w8,w9,w2,w4,w11,w6],[w8,w9,w2,w11,w6],[w9,w2,w259,w4,w11,w6],[w34,w9,w2,w4,w11,w6],[w9,w2,w67,w4,w11,w6],[w15,w9,w2,w4,w11,w6],[w9,w2,w3,w30,w11,w6],[w9,w2,w3,w4,w46,w11],[w9,w2,w3,w4,w46,w6],[w22,w21,w2,w3,w5,w11],[w22,w16,w9,w3,w5,w11],[w22,w8,w9,w2,w5,w11],[w80,w0,w9,w2,w3,w4],[w24,w0,w21,w2,w3,w11],[w16,w24,w0,w9,w3,w11],[w8,w24,w0,w9,w2,w11],[w0,w9,w2,w74,w5,w11],[w16,w41,w9,w3,w5,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 214) (nx := stop_x_4) (decHints stop_P 391 [17546393056384880159,17451207754950833074,11201287006919012177,9437778557416193915,11201289782653852509,9358126798023385679,5497503610770173725,17739594264583927071,4399446393342851442,13744357034473984761,18311613944096939470,5758938866036763444,16995717706634149314,17201287610147856142,7858215989155720033,4158895983819605740,14423960343222889576,2237775001489109890,10965306591304450760,11038211826146426638,10042839125054175481,2246341519941278559,12884430072044380864,17853665130559369822,15344239880573886326,1437976189349023643,18005953500721445439,6868264111950854353,17307062561699516912,4408886326457806018,2303577938185535023,17090196356920244541,9236767727694065645,17334089785752747647,15419515444700020505,16715652088854453147,3213821645238563487,10293295667593060333,12318928079812134047,17577001754845303289,2260193458396159463,17994045037288155581,3424142194070269701,17849939538357107131,13136889732195397542,11473473902801310457,16203754418818996724,18316029034177134398,16715026377026408233,4576213275510059487,15127785422044995058,1798003845351721583,3593851968905513647,15465124697254507990,15778849888280311262,156]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w41,w9,w66,w3,w5,w4],[w8,w41,w9,w2,w5,w11],[w34,w41,w9,w2,w5,w4],[w25,w41,w9,w2,w3,w4],[w41,w38,w9,w3,w5,w4],[w41,w9,w19,w3,w5,w4],[w8,w41,w9,w2,w5,w4],[w16,w54,w9,w3,w5,w11],[w8,w54,w9,w2,w5,w11],[w25,w54,w9,w2,w3,w4],[w0,w9,w39,w5,w4,w11],[w45,w0,w9,w3,w5,w11],[w0,w38,w21,w3,w5,w11],[w58,w0,w38,w3,w5,w11],[w0,w38,w10,w3,w5,w4],[w8,w0,w38,w9,w5,w11],[w64,w0,w21,w3,w5,w11],[w8,w64,w0,w9,w5,w11],[w0,w21,w19,w3,w5,w11],[w16,w0,w21,w3,w5,w11],[w0,w21,w2,w49,w5,w11],[w8,w0,w21,w2,w5,w11],[w0,w160,w21,w3,w5,w11],[w174,w0,w21,w3,w5,w11],[w290,w0,w21,w2,w3,w5],[w0,w21,w3,w42,w5,w11],[w52,w0,w21,w3,w5,w11],[w0,w21,w66,w3,w5,w11],[w85,w0,w21,w3,w5,w11],[w0,w21,w2,w259,w5,w11],[w34,w0,w21,w2,w5,w11],[w25,w0,w21,w2,w3,w11],[w0,w9,w2,w167,w5,w11],[w16,w50,w0,w3,w5,w11],[w8,w50,w0,w2,w5,w11],[w16,w0,w10,w3,w5,w11],[w0,w10,w66,w3,w5,w4],[w8,w0,w10,w2,w5,w11],[w34,w0,w10,w2,w5,w4],[w8,w0,w9,w19,w5,w11],[w0,w47,w3,w5,w4,w11],[w8,w16,w0,w9,w5,w11],[w0,w47,w9,w3,w5,w11],[w0,w47,w3,w5,w11],[w34,w16,w0,w9,w5,w11],[w8,w0,w9,w66,w5,w11],[w25,w0,w9,w66,w3,w4],[w0,w161,w3,w5,w4,w11],[w8,w85,w0,w9,w5,w11],[w37,w8,w0,w9,w5,w11],[w40,w8,w0,w9,w5,w11],[w25,w8,w0,w9,w2,w11],[w25,w34,w0,w9,w2,w4],[w1,w9,w2,w74,w4,w6],[w1,w0,w47,w3,w4,w6],[w1,w47,w3,w5,w4,w6],[w16,w26,w9,w3,w4,w6],[w8,w26,w9,w2,w4,w6],[w1,w9,w39,w4,w6],[w45,w1,w9,w3,w4,w6],[w1,w38,w21,w3,w4,w6],[w58,w1,w38,w3,w4,w6],[w8,w1,w38,w9,w4,w6],[w64,w1,w21,w3,w4,w6],[w8,w64,w1,w9,w4,w6],[w21,w10,w2,w3,w4,w6],[w1,w160,w21,w3,w4,w6],[w174,w1,w21,w3,w4,w6],[w1,w21,w3,w42,w4,w6],[w52,w1,w21,w3,w4,w6],[w1,w21,w19,w3,w4,w6],[w16,w1,w21,w3,w4,w6],[w1,w21,w23,w3,w4,w6],[w35,w1,w21,w3,w4,w6],[w1,w21,w2,w49,w4,w6],[w8,w1,w21,w2,w4,w6],[w1,w21,w2,w67,w4,w6],[w15,w1,w21,w2,w4,w6],[w1,w9,w2,w167,w4,w6],[w16,w50,w1,w3,w4,w6],[w8,w50,w1,w2,w4,w6],[w1,w9,w3,w121,w4,w6],[w1,w9,w19,w49,w4,w6],[w8,w1,w9,w19,w4,w6],[w1,w47,w9,w3,w4,w6],[w1,w47,w3,w4,w6],[w1,w9,w73,w3,w4,w6],[w8,w16,w1,w9,w4,w6],[w15,w16,w1,w9,w4,w6],[w8,w1,w9,w23,w4,w6],[w8,w35,w1,w9,w4,w6],[w8,w63,w9,w2,w4,w6],[w37,w8,w1,w9,w4,w6],[w40,w8,w1,w9,w4,w6],[w75,w1,w9,w2,w4,w6],[w1,w9,w2,w62,w4,w6],[w9,w2,w3,w4,w170,w6],[w22,w1,w47,w3,w5,w4],[w299,w1,w0,w2,w3,w4],[w24,w1,w0,w47,w3,w4],[w1,w0,w21,w39,w5,w4],[w58,w1,w0,w39,w5,w4],[w203,w1,w0,w9,w39,w4],[w1,w0,w9,w132,w5,w4],[w104,w1,w0,w9,w5,w4],[w45,w1,w0,w21,w3,w5],[w58,w45,w1,w0,w3,w5],[w1,w0,w257,w3,w5,w4],[w1,w0,w2,w194,w5,w4],[w0,w160,w10,w3,w5,w4],[w1,w0,w21,w195,w5,w4],[w134,w1,w0,w49,w5,w4],[w8,w134,w1,w0,w5,w4],[w1,w0,w9,w117,w5,w4],[w1,w0,w47,w117,w5,w4],[w8,w1,w0,w47,w5,w4],[w40,w63,w0,w9,w5,w4],[w40,w1,w0,w254,w5,w4],[w8,w1,w0,w352,w5,w4],[w8,w1,w0,w130,w5,w4],[w68,w1,w0,w2,w31,w4],[w147,w1,w0,w42,w31,w4],[w8,w1,w0,w42,w31,w4],[w1,w0,w3,w91,w31,w4],[w52,w8,w1,w0,w31,w4],[w1,w0,w3,w121,w31,w4],[w1,w0,w19,w49,w31,w4],[w8,w1,w0,w19,w31,w4],[w8,w16,w1,w0,w31,w4],[w37,w8,w1,w0,w31,w4],[w40,w8,w1,w0,w31,w4],[w1,w332,w2,w3,w4,w6],[w82,w1,w19,w3,w4,w6],[w82,w1,w23,w3,w4,w6],[w8,w82,w1,w2,w4,w6],[w15,w82,w1,w2,w4,w6],[w148,w17,w1,w2,w4,w6],[w1,w0,w3,w91,w5,w83],[w1,w43,w3,w42,w4,w6],[w52,w1,w43,w3,w4,w6],[w1,w43,w19,w3,w4,w6],[w16,w1,w43,w3,w4,w6],[w1,w43,w23,w3,w4,w6],[w35,w1,w43,w3,w4,w6],[w1,w43,w2,w49,w4,w6],[w8,w1,w43,w2,w4,w6],[w1,w43,w2,w67,w4,w6],[w15,w1,w43,w2,w4,w6],[w1,w43,w2,w3,w30,w6],[w1,w43,w0,w3,w91,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 214) (nx := stop_x_4) (decHints stop_P 326 [3593839455280757167,14540838636303149818,13889095728319370228,11816442079058314994,12968598293569523375,17996190351859302591,2159844920254291812,17941619459616784148,13920516701503551899,13776479345023111922,8042599870935627001,17491709340315744718,7635345052536819668,17359606632718728623,11257866369042586893,16112106638079672220,11478542698707269921,13240420169758276020,15490616007437620985,1007767816247999583,10466202362824249103,11487545714527557305,12938828663970420407,17915218109178967734,17981183772236457245,5899568156886398273,14289772820103641330,12346793428921166978,10749113001137788728,2264030164151301944,15547260455717146488,4754040926915997561,17356620038883184120,15050764406500356320,18068368097823012187,15050990191793650957,284359803035167739,8988927557103482271,17622556736627898205,8822436186065694552,17590778858577558447,17954856240797934365,11460532720105381882,11469605007866994167,16110775674996071928,7214201152335508305,14695368368608734271,572097104030163055,2234333808419663084,11094081058069149544]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w1,w43,w0,w19,w49,w5],[w17,w1,w3,w121,w4,w6],[w17,w1,w19,w49,w4,w6],[w8,w17,w1,w19,w4,w6],[w17,w1,w19,w67,w4,w6],[w15,w17,w1,w19,w4,w6],[w17,w1,w73,w3,w4,w6],[w8,w16,w17,w1,w4,w6],[w15,w16,w17,w1,w4,w6],[w17,w1,w3,w196,w4,w6],[w17,w1,w23,w49,w4,w6],[w8,w17,w1,w23,w4,w6],[w17,w1,w23,w67,w4,w6],[w15,w17,w1,w23,w4,w6],[w17,w1,w144,w3,w4,w6],[w8,w35,w17,w1,w4,w6],[w15,w35,w17,w1,w4,w6],[w37,w8,w17,w1,w4,w6],[w40,w8,w17,w1,w4,w6],[w75,w17,w1,w2,w4,w6],[w109,w15,w17,w1,w4,w6],[w108,w15,w17,w1,w4,w6],[w40,w176,w1,w0,w5,w4],[w8,w1,w0,w2,w380,w4],[w16,w14,w0,w3,w20,w6],[w8,w14,w0,w2,w20,w6],[w10,w2,w3,w4,w20,w6],[w16,w14,w0,w3,w11,w6],[w8,w14,w0,w2,w11,w6],[w14,w80,w0,w2,w3,w4],[w16,w24,w14,w0,w3,w11],[w8,w24,w14,w0,w2,w11],[w37,w8,w14,w0,w5,w11],[w40,w8,w14,w0,w5,w11],[w16,w26,w0,w3,w5,w11],[w8,w26,w0,w2,w5,w11],[w1,w0,w73,w3,w5,w11],[w1,w0,w2,w62,w5,w11],[w16,w26,w0,w3,w11,w6],[w8,w26,w0,w2,w11,w6],[w59,w1,w0,w2,w3,w11],[w16,w1,w13,w3,w11,w6],[w8,w1,w13,w2,w11,w6],[w34,w1,w13,w2,w4,w6],[w1,w0,w2,w74,w11,w6],[w16,w18,w1,w3,w11,w6],[w8,w18,w1,w2,w11,w6],[w34,w18,w1,w2,w4,w6],[w16,w1,w41,w3,w11,w6],[w1,w41,w66,w3,w4,w6],[w8,w1,w41,w2,w11,w6],[w34,w1,w41,w2,w4,w6],[w298,w1,w2,w3,w4,w6],[w1,w41,w19,w3,w4,w6],[w1,w41,w23,w3,w4,w6],[w8,w1,w41,w2,w4,w6],[w15,w1,w41,w2,w4,w6],[w16,w54,w1,w3,w11,w6],[w85,w54,w1,w3,w4,w6],[w8,w54,w1,w2,w11,w6],[w34,w54,w1,w2,w4,w6],[w16,w54,w1,w3,w4,w6],[w8,w54,w1,w2,w4,w6],[w8,w1,w0,w19,w11,w6],[w8,w16,w1,w0,w11,w6],[w1,w0,w73,w3,w11,w6],[w34,w16,w1,w0,w11,w6],[w15,w16,w1,w0,w11,w6],[w8,w1,w0,w66,w11,w6],[w1,w0,w66,w3,w4,w46],[w8,w85,w1,w0,w11,w6],[w286,w1,w0,w3,w4,w6],[w8,w1,w0,w23,w11,w6],[w1,w0,w23,w67,w4,w11],[w1,w0,w23,w3,w4,w46],[w8,w35,w1,w0,w11,w6],[w37,w8,w1,w0,w11,w6],[w40,w8,w1,w0,w11,w6],[w75,w1,w0,w2,w11,w6],[w1,w0,w2,w62,w11,w6],[w8,w1,w0,w2,w46,w11],[w34,w1,w0,w2,w4,w46],[w15,w1,w0,w2,w30,w11],[w15,w1,w0,w2,w4,w46],[w16,w65,w0,w3,w5,w11],[w8,w65,w0,w2,w5,w11],[w16,w1,w80,w0,w3,w11],[w85,w1,w80,w0,w3,w4],[w8,w1,w80,w0,w2,w11],[w34,w1,w80,w0,w2,w4],[w16,w1,w80,w0,w3,w4],[w8,w1,w80,w0,w2,w4],[w8,w1,w80,w0,w2],[w175,w0,w10,w2,w3,w5],[w175,w1,w0,w2,w3,w30],[w25,w34,w1,w13,w0,w2],[w29,w0,w103,w42,w5,w11],[w25,w8,w1,w41,w0,w2],[w1,w41,w114,w2,w3,w4],[w8,w1,w0,w120,w5,w4],[w8,w1,w0,w118,w5,w4],[w40,w1,w0,w70,w5,w11],[w8,w153,w0,w2,w5,w11],[w8,w0,w251,w2,w5,w11],[w8,w1,w0,w2,w11,w133],[w8,w1,w0,w120,w5,w11],[w8,w1,w0,w120,w5],[w25,w37,w8,w1,w0,w11],[w8,w1,w0,w118,w5,w11],[w8,w1,w0,w118,w5],[w8,w1,w0,w114,w2,w11],[w25,w205,w34,w1,w0,w4],[w34,w1,w0,w114,w2,w4],[w14,w10,w2,w3,w4,w6],[w16,w14,w0,w10,w3,w5],[w8,w14,w0,w10,w2,w5],[w16,w82,w14,w1,w3,w6],[w8,w82,w14,w1,w2,w6],[w13,w141,w10,w2,w3,w5],[w216,w1,w13,w2,w3,w5],[w1,w13,w141,w2,w3,w30],[w14,w33,w2,w3,w4,w6],[w16,w14,w33,w0,w3,w5],[w8,w14,w33,w0,w2,w5],[w16,w50,w14,w1,w3,w6],[w8,w50,w14,w1,w2,w6],[w14,w1,w0,w73,w3,w5],[w14,w1,w0,w2,w62,w5],[w1,w188,w0,w2,w67,w4],[w59,w14,w1,w0,w2,w3],[w16,w14,w1,w13,w3,w6],[w8,w14,w1,w13,w2,w6],[w14,w1,w0,w2,w74,w6],[w16,w18,w14,w1,w3,w6],[w8,w18,w14,w1,w2,w6],[w8,w14,w1,w0,w19,w6],[w8,w16,w14,w1,w0,w6],[w14,w1,w0,w73,w3,w6],[w15,w16,w14,w1,w0,w6],[w8,w14,w1,w0,w23,w6],[w14,w1,w0,w23,w67,w4],[w8,w35,w14,w1,w0,w6],[w8,w14,w63,w0,w2,w6],[w37,w8,w14,w1,w0,w6],[w40,w8,w14,w1,w0,w6],[w75,w14,w1,w0,w2,w6],[w14,w1,w0,w2,w62,w6],[w15,w14,w1,w0,w2,w30],[w40,w14,w63,w0,w5,w4],[w40,w14,w63,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 214) (nx := stop_x_4) (decHints stop_P 194 [11523845575690645887,2735714801107319290,15849116912080323317,8906353914403353439,17307269588522823983,14037209671622799298,17508921141108867570,4551435946076534863,13974915152545266162,17776254046749837817,18154396488400086557,10878930568625323615,18207993869897497199,17442401727979416344,17442295263387672352,12830644519493046235,11203683913898781111,17955664761675898779,9192121403501514581,12786246107461287778,6627532508607015927,15050919986093209871,10446584086618700211,13335013334055885723,13380422760148176377,4543559957450984953,12858303926364172767,14950957845651093748,17617896974912911297,3435217304873859415,8715153433505427772,11469817095220884607,12406566834552643069,48653329043623694]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w40,w14,w1,w0,w70,w5],[w8,w14,w1,w0,w2,w133],[w0,w10,w23,w3,w5,w4],[w15,w0,w10,w2,w5,w4],[w10,w2,w3,w30,w4,w6],[w56,w10,w3,w5,w4,w6],[w111,w10,w3,w5,w4,w6],[w10,w2,w3,w4,w170,w6],[w201,w10,w2,w3,w4,w6],[w10,w3,w42,w5,w4,w6],[w52,w10,w3,w5,w4,w6],[w202,w10,w2,w3,w4,w6],[w10,w19,w3,w5,w4,w6],[w16,w10,w3,w5,w4,w6],[w10,w23,w3,w5,w4,w6],[w35,w10,w3,w5,w4,w6],[w10,w2,w3,w4,w6,w266],[w10,w2,w49,w5,w4,w6],[w8,w10,w2,w5,w4,w6],[w10,w2,w67,w5,w4,w6],[w15,w10,w2,w5,w4,w6],[w59,w1,w2,w3,w30,w4],[w75,w1,w13,w2,w4,w6],[w1,w13,w73,w3,w5,w4],[w18,w1,w73,w3,w5,w4],[w10,w2,w3,w4,w6,w51],[w300,w1,w2,w3,w4,w6],[w110,w1,w13,w2,w4,w6],[w1,w0,w257,w3,w4,w6],[w1,w0,w2,w194,w4,w6],[w215,w1,w2,w3,w4,w6],[w26,w10,w2,w3,w4,w6],[w26,w33,w2,w3,w4,w6],[w26,w1,w0,w23,w67,w4],[w18,w10,w2,w3,w4,w6],[w0,w56,w10,w3,w4,w6],[w0,w10,w19,w3,w4,w6],[w0,w10,w23,w3,w4,w6],[w8,w0,w10,w2,w4,w6],[w15,w0,w10,w2,w4,w6],[w15,w59,w1,w0,w2,w4],[w18,w59,w1,w2,w3,w4],[w8,w59,w1,w0,w2,w4],[w8,w18,w1,w13,w2,w6],[w154,w10,w2,w3,w4,w6],[w10,w2,w3,w103,w4,w6],[w1,w56,w10,w3,w4,w6],[w111,w1,w10,w3,w4,w6],[w1,w10,w3,w42,w4,w6],[w52,w1,w10,w3,w4,w6],[w1,w10,w19,w3,w4,w6],[w16,w1,w10,w3,w4,w6],[w1,w10,w23,w3,w4,w6],[w35,w1,w10,w3,w4,w6],[w1,w10,w2,w49,w4,w6],[w8,w1,w10,w2,w4,w6],[w1,w10,w2,w67,w4,w6],[w15,w1,w10,w2,w4,w6],[w59,w10,w2,w3,w4,w6],[w13,w56,w10,w3,w4,w6],[w13,w10,w19,w3,w4,w6],[w13,w10,w23,w3,w4,w6],[w8,w13,w10,w2,w4,w6],[w15,w13,w10,w2,w4,w6],[w56,w10,w2,w3,w4,w6],[w56,w10,w3,w4,w6],[w111,w10,w3,w4,w6],[w213,w10,w2,w3,w4,w6],[w10,w2,w3,w168,w4,w6],[w204,w10,w2,w3,w4,w6],[w50,w10,w2,w3,w4,w6],[w353,w10,w2,w3,w4,w6],[w215,w10,w2,w3,w4,w6],[w10,w3,w42,w4,w6],[w52,w10,w3,w4,w6],[w10,w19,w2,w3,w4,w6],[w10,w19,w3,w4,w6],[w198,w10,w2,w3,w4,w6],[w16,w10,w3,w4,w6],[w10,w23,w2,w3,w4,w6],[w10,w23,w3,w4,w6],[w269,w10,w2,w3,w4,w6],[w35,w10,w3,w4,w6],[w10,w2,w49,w4,w6],[w10,w2,w3,w4,w6,w171],[w8,w10,w2,w3,w4,w6],[w8,w10,w2,w4,w6],[w10,w2,w67,w4,w6],[w10,w2,w3,w4,w6,w384],[w15,w10,w2,w3,w4,w6],[w15,w10,w2,w4,w6],[w77,w59,w2,w3,w4,w6],[w77,w13,w19,w3,w4,w6],[w77,w13,w23,w3,w4,w6],[w8,w77,w13,w2,w4,w6],[w15,w77,w13,w2,w4,w6],[w59,w1,w13,w23,w3,w4],[w15,w59,w1,w13,w2,w4],[w59,w1,w13,w19,w3,w4],[w8,w59,w1,w13,w2,w4],[w1,w333,w2,w3,w4,w6],[w16,w59,w1,w3,w4,w6],[w35,w59,w1,w3,w4,w6],[w8,w59,w1,w2,w4,w6],[w15,w59,w1,w2,w4,w6],[w1,w13,w3,w121,w4,w6],[w1,w13,w19,w49,w4,w6],[w8,w1,w13,w19,w4,w6],[w1,w13,w19,w67,w4,w6],[w15,w1,w13,w19,w4,w6],[w1,w13,w73,w3,w4,w6],[w8,w16,w1,w13,w4,w6],[w15,w16,w1,w13,w4,w6],[w1,w13,w3,w196,w4,w6],[w1,w13,w23,w49,w4,w6],[w8,w1,w13,w23,w4,w6],[w1,w13,w23,w67,w4,w6],[w15,w1,w13,w23,w4,w6],[w1,w13,w144,w3,w4,w6],[w8,w35,w1,w13,w4,w6],[w15,w35,w1,w13,w4,w6],[w37,w8,w1,w13,w4,w6],[w40,w8,w1,w13,w4,w6],[w109,w15,w1,w13,w4,w6],[w108,w15,w1,w13,w4,w6],[w18,w1,w2,w74,w4,w6],[w29,w8,w18,w1,w2,w6],[w29,w1,w33,w2,w3,w6],[w33,w2,w3,w103,w4,w6],[w1,w33,w3,w42,w4,w6],[w52,w1,w33,w3,w4,w6],[w1,w33,w19,w3,w4,w6],[w16,w1,w33,w3,w4,w6],[w1,w33,w23,w3,w4,w6],[w35,w1,w33,w3,w4,w6],[w1,w33,w2,w49,w4,w6],[w8,w1,w33,w2,w4,w6],[w1,w33,w2,w67,w4,w6],[w15,w1,w33,w2,w4,w6],[w1,w33,w2,w3,w30,w6],[w18,w1,w3,w121,w4,w6],[w18,w1,w19,w49,w4,w6],[w8,w18,w1,w19,w4,w6],[w18,w1,w73,w3,w4,w6],[w8,w16,w18,w1,w4,w6],[w15,w16,w18,w1,w4,w6],[w8,w18,w1,w23,w4,w6],[w8,w35,w18,w1,w4,w6],[w37,w8,w18,w1,w4,w6],[w40,w8,w18,w1,w4,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 214) (nx := stop_x_4) (decHints stop_P 309 [16340131713202124844,3657700444464870275,10320047186581249929,9358283150541031672,14945179348325362817,17966439407455399157,8718176651779890962,3657327002165154023,14397894702112713772,17494938499803902690,16860016428140435852,1809876115780453064,3186611191364575212,10511169018679971743,16086751407602666229,1942046626059356049,17018130550563181023,14492007371639630904,10511376370142596339,3094150925347488463,16072928345881834415,6493619107897578657,18360559869873746223,11664193421144783389,13411155430634341065,9451979033261416927,14481920505148252639,17053147651067281090,4525783288242893283,9421565067151749151,8019490131603395039,17478997493990355764,13411154331599679442,18357709143641223791,9363928234437954077,4381750615655708716,1023389668033868255,8799463571766247071,17302596861793509855,3094150925293576065,15924382631460336559,8764532065421291743,18132019780801920719,16130237957526243869,16089952734071422881,17356669518182480049,16103378990749580998,9186131439427385265,2158402614741915636,12817203986346074059,126]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w75,w18,w1,w2,w4,w6],[w18,w1,w2,w62,w4,w6],[w8,w18,w1,w2,w30,w6],[w75,w18,w1,w2,w30,w6],[w8,w212,w1,w0,w4,w6],[w1,w0,w19,w62,w4,w6],[w8,w1,w0,w73,w4,w6],[w15,w1,w0,w73,w4,w6],[w1,w0,w23,w62,w4,w6],[w1,w0,w23,w62,w4],[w8,w1,w0,w144,w4,w6],[w40,w1,w63,w0,w4,w6],[w8,w1,w0,w369,w4,w6],[w37,w1,w0,w62,w4,w6],[w8,w1,w0,w94,w4,w6],[w8,w1,w0,w94,w4],[w237,w1,w0,w2,w62,w4],[w268,w1,w0,w2,w62,w4],[w15,w1,w0,w375,w4,w6],[w22,w56,w10,w3,w5,w4],[w22,w10,w19,w3,w5,w4],[w22,w8,w10,w2,w5,w4],[w24,w0,w56,w10,w3,w4],[w24,w0,w10,w19,w3,w4],[w8,w24,w0,w10,w2,w4],[w24,w86,w1,w2,w3,w4],[w0,w10,w103,w42,w5,w4],[w271,w0,w10,w2,w3,w4],[w1,w0,w10,w90,w5,w4],[w45,w1,w0,w10,w3,w5],[w75,w0,w10,w2,w5,w4],[w10,w2,w3,w30,w4,w32],[w0,w56,w10,w3,w30,w4],[w0,w10,w162,w3,w30,w4],[w0,w10,w19,w3,w30,w4],[w75,w0,w10,w2,w30,w4],[w8,w0,w10,w2,w30,w4],[w8,w18,w0,w10,w2,w5],[w86,w10,w2,w3,w5,w4],[w13,w0,w10,w90,w5,w4],[w45,w13,w0,w10,w3,w5],[w8,w0,w10,w2,w5,w32],[w68,w0,w10,w2,w5,w4],[w0,w10,w3,w90,w5,w4],[w0,w10,w90,w5,w4],[w45,w0,w10,w3,w5,w4],[w45,w0,w10,w3,w5],[w0,w56,w10,w49,w5,w4],[w8,w0,w56,w10,w5,w4],[w0,w10,w164,w3,w5,w4],[w8,w111,w0,w10,w5,w4],[w0,w10,w168,w42,w5,w4],[w273,w0,w10,w2,w3,w4],[w208,w0,w10,w2,w5,w4],[w16,w50,w0,w10,w3,w5],[w8,w50,w0,w10,w2,w5],[w0,w252,w10,w3,w5,w4],[w8,w0,w10,w42,w5,w4],[w0,w10,w3,w91,w5,w4],[w52,w8,w0,w10,w5,w4],[w211,w0,w10,w3,w5,w4],[w0,w10,w3,w121,w5,w4],[w0,w10,w19,w49,w5,w4],[w8,w0,w10,w19,w5,w4],[w0,w250,w10,w3,w5,w4],[w8,w16,w0,w10,w5,w4],[w37,w8,w0,w10,w5,w4],[w40,w8,w0,w10,w5,w4],[w77,w0,w162,w3,w30,w4],[w77,w0,w19,w3,w30,w4],[w75,w77,w0,w2,w30,w4],[w8,w77,w0,w2,w30,w4],[w86,w1,w2,w3,w30,w4],[w8,w86,w1,w0,w2,w5],[w86,w1,w3,w42,w5,w4],[w52,w86,w1,w3,w5,w4],[w40,w1,w13,w70,w5,w4],[w8,w1,w13,w2,w4,w133],[w8,w1,w0,w370,w5,w4],[w8,w1,w0,w376,w5,w4],[w279,w8,w1,w0,w5,w4],[w275,w8,w1,w0,w5,w4],[w33,w0,w103,w42,w5,w4],[w40,w18,w1,w70,w5,w4],[w8,w18,w1,w2,w4,w133],[w1,w0,w344,w70,w5,w4],[w40,w153,w1,w0,w5,w4],[w8,w1,w0,w2,w381,w4],[w48,w7,w0,w39,w20],[w48,w7,w1,w39,w6],[w9,w131,w116,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 214) (nx := stop_x_4) (decHints stop_P 192 [4575321625787675103,16135305043422871232,17358681720500440241,8998438182827588381,8583711335214738462,7564815882284166174,12817133617528074719,16340862043531736686,3199790076710879729,13969932964003116495,3661083640485125616,873127687332426703,13961685558397206316,17493335108520740850,17492507810324163708,17922341644001033245,17708681060199386141,10096498351686642717,2174297566693392863,2158844762535099023,18144892312360701772,11468730888907369501,16090003327423791823,17494111664691525009,16126297319143357469,18199573777310677649,12612926689905731869,1122185489727233522,16135304501722406137,5490422578063801537,6454064945582289375,11086830303391955349,527979]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := ((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ (stop_d_5_3 ++ stop_d_5_4)))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 (LevelN_append stop_l_5_3 stop_l_5_4)))
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 691 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w25,w27,w106,w0,w2,w3,w5],[w113,w27,w12,w0,w2,w3,w5],[w236,w12,w0,w2,w3,w5,w44],[w113,w12,w0,w2,w3,w5,w44],[w1,w0,w2,w3,w5,w44,w11],[w25,w1,w0,w2,w3,w5,w44],[w29,w25,w1,w0,w2,w3,w5],[w27,w0,w9,w2,w3,w5,w11],[w25,w27,w0,w9,w2,w3,w5],[w179,w12,w0,w2,w3,w5],[w26,w27,w12,w0,w2,w3,w5],[w15,w27,w1,w12,w0,w2,w5],[w79,w9,w2,w3,w5,w4],[w25,w0,w9,w2,w3,w5,w4],[w25,w0,w9,w2,w3,w4],[w12,w9,w2,w3,w5,w4,w6],[w12,w9,w2,w3,w4,w6],[w22,w12,w9,w2,w3,w5,w4],[w12,w0,w38,w9,w3,w5,w4],[w12,w0,w21,w2,w3,w5,w4],[w12,w0,w21,w2,w3,w5],[w50,w12,w0,w2,w3,w5,w4],[w12,w0,w9,w19,w3,w5,w4],[w8,w12,w0,w9,w2,w5,w4],[w8,w12,w0,w9,w2,w5],[w25,w14,w0,w2,w3,w5,w4],[w25,w14,w0,w2,w3,w4],[w14,w12,w0,w2,w3,w4,w6],[w24,w14,w12,w0,w2,w3,w4],[w14,w12,w13,w0,w2,w3,w5],[w8,w14,w12,w0,w2,w5],[w1,w0,w2,w3,w5,w4,w46],[w1,w0,w2,w3,w4,w46],[w1,w79,w0,w19,w3,w5,w4],[w8,w1,w79,w0,w2,w5,w4],[w173,w1,w0,w2,w3,w4],[w8,w81,w1,w0,w2,w5,w4],[w1,w0,w2,w3,w5,w145,w4],[w1,w0,w2,w3,w145,w4],[w25,w1,w0,w2,w3,w4,w6],[w25,w22,w1,w0,w2,w3,w4],[w25,w1,w13,w0,w2,w3,w5],[w25,w8,w1,w0,w2,w5,w4],[w25,w8,w1,w0,w2,w5],[w1,w0,w114,w2,w3,w4],[w25,w1,w13,w0,w2,w3,w4],[w25,w18,w1,w0,w2,w3,w4],[w25,w1,w0,w19,w3,w4],[w25,w8,w1,w0,w2,w4],[w26,w12,w0,w2,w3,w5,w4],[w1,w12,w13,w2,w3,w5,w6],[w8,w1,w12,w0,w2,w5,w6],[w15,w1,w12,w0,w2,w5,w4],[w26,w12,w0,w2,w3,w4,w6],[w1,w191,w0,w2,w3,w4,w6],[w152,w1,w0,w2,w3,w4,w6],[w1,w12,w13,w2,w3,w4,w6],[w18,w1,w12,w2,w3,w4,w6],[w1,w12,w0,w19,w3,w4,w6],[w1,w12,w0,w23,w3,w4,w6],[w8,w1,w12,w0,w2,w4,w6],[w15,w1,w12,w0,w2,w4,w6],[w65,w12,w0,w2,w3,w5,w4],[w22,w8,w1,w12,w0,w2,w5],[w8,w24,w1,w12,w0,w2,w4],[w12,w0,w10,w2,w3,w5,w4],[w8,w1,w12,w13,w0,w2,w5],[w8,w18,w1,w12,w0,w2,w5],[w37,w8,w1,w12,w0,w5,w4],[w25,w69,w0,w9,w2,w3,w5],[w69,w12,w0,w38,w3,w5],[w7,w9,w2,w3,w5,w46],[w7,w79,w38,w9,w3,w5],[w7,w9,w2,w3,w5,w11,w6],[w22,w7,w9,w2,w3,w5,w11],[w25,w7,w9,w2,w3,w5,w6],[w25,w22,w7,w9,w2,w3,w5],[w25,w7,w0,w38,w9,w3,w5],[w22,w7,w12,w38,w9,w3,w5],[w7,w12,w0,w9,w39,w5],[w48,w7,w12,w0,w38,w3,w5],[w12,w0,w9,w131,w2,w3,w5],[w7,w1,w0,w163,w3,w5,w46],[w149,w7,w1,w0,w2,w5,w46],[w1,w0,w2,w3,w5,w145,w83],[w15,w7,w1,w0,w2,w5,w11],[w34,w7,w1,w41,w0,w2,w5],[w34,w54,w7,w1,w0,w2,w5],[w25,w60,w1,w0,w2,w3,w5],[w25,w26,w7,w0,w2,w3,w5],[w25,w15,w7,w1,w0,w2,w5],[w25,w7,w65,w0,w2,w3,w5],[w26,w60,w12,w0,w2,w3,w5],[w60,w1,w12,w0,w23,w3,w5],[w15,w60,w1,w12,w0,w2,w5],[w15,w26,w7,w12,w0,w2,w5],[w15,w7,w1,w191,w0,w2,w5],[w15,w152,w7,w1,w0,w2,w5],[w84,w1,w0,w2,w3,w4,w20],[w8,w1,w0,w28,w2,w4,w6],[w8,w24,w1,w0,w28,w2,w4],[w84,w18,w1,w2,w3,w4],[w84,w8,w1,w0,w2,w5,w4],[w84,w1,w0,w19,w3,w4],[w84,w8,w1,w0,w2,w4],[w37,w8,w1,w0,w28,w5,w4],[w106,w0,w2,w3,w5,w4,w20],[w1,w0,w2,w3,w5,w4,w264],[w53,w200,w1,w0,w2,w3,w5],[w1,w0,w2,w3,w44,w4,w20],[w113,w1,w0,w2,w3,w5,w4],[w14,w1,w0,w2,w3,w5,w44],[w1,w13,w2,w3,w5,w44,w4],[w18,w1,w2,w3,w5,w44,w4],[w8,w1,w0,w2,w5,w44,w4],[w113,w1,w0,w2,w3,w44,w4],[w1,w13,w2,w3,w44,w4],[w18,w1,w2,w3,w44,w4],[w1,w0,w19,w3,w44,w4],[w8,w1,w0,w2,w44,w4],[w99,w1,w0,w2,w3,w5,w44],[w317,w1,w0,w2,w3,w5,w44],[w172,w113,w7,w0,w2,w3,w5],[w1,w339,w0,w2,w3,w5,w44],[w140,w1,w0,w2,w3,w5,w44],[w14,w27,w0,w2,w3,w5,w20],[w15,w27,w1,w0,w2,w5,w4],[w8,w27,w1,w0,w2,w4,w6],[w8,w24,w27,w1,w0,w2,w4],[w8,w18,w27,w1,w0,w2,w5],[w27,w1,w33,w0,w2,w3,w5],[w18,w314,w1,w2,w3,w5,w4],[w37,w8,w27,w1,w0,w5,w4],[w179,w1,w12,w0,w2,w3,w5],[w69,w1,w0,w38,w3,w5,w4],[w1,w0,w2,w3,w5,w197,w4],[w1,w0,w2,w3,w197,w4],[w7,w9,w2,w3,w4,w20,w6],[w7,w0,w21,w2,w3,w5,w20],[w8,w7,w0,w9,w2,w5,w20],[w7,w9,w2,w3,w4,w11,w6],[w7,w0,w21,w2,w3,w5,w11],[w8,w7,w0,w9,w2,w5,w11],[w7,w1,w21,w2,w3,w5,w6],[w8,w7,w1,w9,w2,w5,w6],[w7,w1,w21,w2,w3,w4,w6],[w8,w7,w1,w9,w2,w4,w6],[w22,w8,w7,w1,w9,w2,w5],[w7,w1,w0,w9,w39,w5,w4],[w45,w7,w1,w0,w9,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 691) (nx := stop_x_5) (decHints stop_P 838 [11246068891711089162,12744917681307693211,994666868720951297,5692640080880250897,17356981762037592961,8356929588820061988,11083147130840423947,5714026629377772620,10426483550062954947,2936531946151510514,15856804025730120203,18307093848287515642,18014414608359270977,9436753113035749666,10588489109709239802,5748277026237267789,18046755894112202941,16985315475157871489,3392334562534091616,3395026610216456043,4599571895460831078,2097945680389075409,17632919923300125772,13237952831347314563,2254932022732262951,2181084457673734559,1004314861795901344,7275482073407639528,7007402303664722143,5743209098556782518,16163964469314445823,3472056479690126129,3415142468820143151,16459366911189648118,1009989679658845377,17850519681268772881,17866394547136826322,11815116333198478112,3919477167729205147,4574333472146670715,1294770494959499191,2350715851145702144,14924682905894465291,11173029694216579993,13024661468355621961,17993204852755007988,13019940915748331396,17297841624557308340,13382515794042298130,17425261193124055284,18021710591038660775,4969231866506161120,17343469531886582591,9175227435054397666,11523571186243269839,5711886624086354785,17748437346581171047,11991012017692063620,14897549281047776235,369262119334132221,17907214477879188208,12587566039685435933,16980973782541881102,688183978837254108,10533640880856797186,9847956416549736120,7977823187051608299,6853666342851954396,13180871013513878987,11072940667424922734,14545613330387656668,6894651402957219325,2161604168688516798,15808936251633555602,91351325251908352,11664620108431692079,5071971565541797425,1022568399733055262,12746328451680540404,3759946041966171899,6133425288610329667,8011420918336249668,3334762366398696954,14757369026605744659,18053552532871379888,5606349431244631994,5555456356704321566,2238076961288043813,2159391425773641213,9508521410150642499,15875432314062344029,17822141493049414735,14541521467405461941,2113065595765702333,13947575934344]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w8,w7,w1,w0,w2,w5,w51],[w53,w48,w1,w0,w2,w3,w4],[w48,w8,w7,w1,w0,w2,w5],[w7,w1,w0,w21,w2,w49,w5],[w8,w7,w1,w0,w21,w2,w5],[w58,w53,w1,w0,w2,w3,w5],[w16,w50,w7,w1,w0,w3,w5],[w8,w50,w7,w1,w0,w2,w5],[w134,w7,w1,w0,w3,w5,w4],[w8,w7,w1,w0,w2,w5,w31],[w1,w0,w2,w3,w31,w4,w83],[w178,w1,w0,w2,w3,w31,w4],[w7,w1,w0,w19,w3,w31,w4],[w8,w7,w1,w0,w2,w31,w4],[w7,w1,w43,w2,w3,w4,w6],[w7,w1,w43,w0,w19,w3,w5],[w8,w7,w1,w43,w0,w2,w5],[w1,w43,w242,w0,w2,w3,w5],[w7,w1,w43,w2,w3,w5,w6],[w8,w17,w7,w1,w2,w5,w6],[w17,w1,w2,w3,w4,w6,w32],[w17,w60,w1,w2,w3,w4,w6],[w17,w7,w1,w19,w3,w4,w6],[w17,w7,w1,w23,w3,w4,w6],[w8,w17,w7,w1,w2,w4,w6],[w15,w17,w7,w1,w2,w4,w6],[w8,w14,w7,w0,w2,w5,w20],[w8,w7,w1,w0,w2,w20,w6],[w8,w7,w1,w0,w2,w11,w6],[w34,w7,w1,w0,w2,w4,w6],[w7,w1,w80,w0,w2,w3,w4],[w8,w24,w7,w1,w0,w2,w11],[w34,w7,w1,w13,w0,w2,w5],[w34,w18,w7,w1,w0,w2,w5],[w8,w54,w7,w1,w0,w2,w5],[w37,w8,w7,w1,w0,w5,w11],[w8,w14,w7,w1,w0,w2,w6],[w8,w24,w14,w7,w1,w0,w2],[w8,w14,w7,w63,w0,w2,w5],[w37,w8,w14,w7,w1,w0,w5],[w15,w14,w7,w1,w0,w2,w5],[w15,w60,w1,w0,w2,w5,w4],[w8,w26,w7,w1,w0,w2,w5],[w7,w10,w2,w3,w5,w4,w6],[w8,w7,w1,w13,w2,w5,w6],[w7,w1,w10,w2,w3,w5,w6],[w7,w10,w2,w3,w5,w6],[w15,w7,w1,w13,w2,w5,w6],[w8,w18,w7,w1,w2,w5,w6],[w7,w1,w33,w2,w3,w5,w6],[w99,w1,w0,w2,w3,w4,w6],[w1,w13,w2,w3,w4,w6,w32],[w8,w1,w0,w2,w4,w6,w32],[w68,w1,w0,w2,w4,w6],[w60,w1,w13,w2,w3,w4,w6],[w8,w60,w1,w0,w2,w4,w6],[w140,w1,w0,w2,w3,w4,w6],[w7,w1,w10,w2,w3,w4,w6],[w7,w10,w2,w3,w4,w6],[w59,w7,w1,w2,w3,w4,w6],[w7,w1,w13,w19,w3,w4,w6],[w7,w1,w13,w23,w3,w4,w6],[w8,w7,w1,w13,w2,w4,w6],[w15,w7,w1,w13,w2,w4,w6],[w7,w1,w33,w2,w3,w4,w6],[w8,w18,w7,w1,w2,w4,w6],[w8,w7,w1,w0,w19,w4,w6],[w8,w7,w1,w0,w23,w4,w6],[w37,w8,w7,w1,w0,w4,w6],[w8,w7,w1,w65,w0,w2,w5],[w22,w8,w18,w7,w1,w2,w5],[w22,w7,w1,w33,w2,w3,w5],[w8,w7,w1,w0,w10,w2,w5],[w0,w10,w116,w2,w3,w5,w4],[w227,w0,w10,w2,w3,w5,w4],[w100,w0,w10,w2,w3,w5,w4],[w7,w0,w56,w10,w3,w5,w4],[w7,w0,w10,w19,w3,w5,w4],[w7,w0,w10,w19,w3,w5],[w8,w7,w0,w10,w2,w5,w4],[w8,w7,w0,w10,w2,w5],[w86,w7,w1,w2,w3,w5],[w8,w7,w1,w13,w0,w19,w5],[w8,w7,w1,w13,w70,w2,w5],[w37,w8,w7,w1,w13,w0,w5],[w0,w10,w2,w3,w5,w4],[w7,w0,w56,w10,w3,w5],[w37,w8,w7,w1,w0,w5,w32],[w18,w86,w7,w1,w2,w3,w5],[w29,w37,w8,w7,w1,w0,w5],[w8,w18,w89,w1,w0,w2,w5],[w16,w7,w1,w33,w0,w3,w5],[w8,w7,w1,w33,w0,w2,w5],[w8,w18,w7,w1,w0,w19,w5],[w8,w18,w7,w1,w70,w2,w5],[w8,w18,w7,w1,w101,w2,w5],[w37,w8,w18,w7,w1,w0,w5],[w89,w1,w33,w0,w2,w3,w5],[w0,w9,w2,w3,w31,w4],[w0,w9,w2,w3,w5,w4,w83],[w17,w9,w2,w3,w4,w6],[w8,w17,w0,w9,w2,w5,w4],[w9,w2,w3,w4,w20,w6],[w0,w21,w2,w3,w5,w4,w20],[w16,w0,w9,w3,w5,w4,w20],[w8,w0,w9,w2,w5,w4,w20],[w0,w9,w2,w3,w4,w11,w6],[w9,w2,w3,w5,w4,w11,w6],[w9,w2,w3,w4,w11,w6],[w22,w9,w2,w3,w5,w4,w11],[w24,w0,w9,w2,w3,w4,w11],[w13,w0,w9,w2,w3,w5,w11],[w29,w0,w9,w2,w3,w5,w11],[w41,w9,w2,w3,w5,w4,w11],[w41,w9,w2,w3,w5,w4],[w54,w9,w2,w3,w5,w4,w11],[w0,w38,w9,w3,w5,w4,w11],[w64,w0,w9,w3,w5,w4,w11],[w0,w21,w9,w2,w3,w5,w11],[w0,w21,w2,w3,w5,w4,w11],[w0,w21,w2,w3,w5,w11],[w58,w0,w9,w2,w3,w5,w11],[w50,w0,w2,w3,w5,w4,w11],[w0,w10,w9,w2,w3,w5,w4],[w0,w10,w2,w3,w5,w4,w11],[w0,w9,w19,w3,w5,w4,w11],[w16,w0,w9,w3,w5,w4,w11],[w16,w0,w9,w3,w5,w11],[w0,w9,w66,w3,w5,w4,w11],[w85,w0,w9,w3,w5,w4,w11],[w8,w0,w9,w2,w5,w4,w11],[w8,w0,w9,w2,w5,w11],[w34,w0,w9,w2,w5,w4,w11],[w25,w0,w9,w2,w3,w4,w11],[w1,w13,w9,w2,w3,w4,w6],[w29,w1,w9,w2,w3,w4,w6],[w1,w0,w21,w2,w3,w4,w6],[w58,w1,w0,w2,w3,w4,w6],[w16,w1,w0,w9,w3,w4,w6],[w8,w1,w0,w9,w2,w4,w6],[w1,w21,w2,w3,w5,w4,w6],[w16,w1,w9,w3,w5,w4,w6],[w8,w1,w9,w2,w5,w4,w6],[w26,w9,w2,w3,w4,w6],[w1,w38,w9,w3,w4,w6],[w64,w1,w9,w3,w4,w6],[w1,w21,w9,w2,w3,w4,w6],[w1,w21,w2,w3,w4,w6],[w58,w1,w9,w2,w3,w4,w6],[w50,w1,w2,w3,w4,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 691) (nx := stop_x_5) (decHints stop_P 925 [10315758948306853363,17642002403114141170,5214516591516672873,18307000629609582159,66132915848586013,6724142813173059062,1798576977938519311,18086367070513208819,16086028772312398004,5552374632452944080,2517482569954883,18090744676549917711,16069007280762641862,60503383600234817,1175709154545171215,2158219085184694209,16651845001467392868,1603808235267088688,11533784553598334734,17315197478069989500,17348129854393974875,9781593569499017446,17429064646634211519,1006105503488065403,11517382581639145005,4746771556376208434,17922008263486812047,13801734121304684891,18219754647850813942,13775682196079129885,16999822778620153529,17996373061073555679,6705292218967481613,3730936729867358003,17596412966779179487,2142578026783067035,3714553801894268678,17359383148998396991,18221195653204015307,17784961131243891528,1031202129055067405,12912119271969575135,1112125291462456202,1184219209042955792,17802189814795439937,11095065951538909447,77168953306086161,1106090735801880703,17577562124185966584,10411438272596369887,5703807550119425522,11970004033296392690,6875009607257405881,10107749461233980916,2267828983269105138,2158771543370355197,4393949592701554551,1655231017142481375,6697457923160667343,13838244403462601631,2519710772314503432,17341143320633663372,5551546323472912268,14923537164588087151,10511185817943125238,5908193866152484337,17550421316485635840,10511132081399027997,12626156001155423735,14492015779889356273,17829636781325024463,729012463537268253,2160480835214491548,17559300695567421433,17537544246219890583,17699673923693084469,16082626543953353692,13411155432976545953,2159247160199913951,17766694061612158442,8009357676265457949,10628368467745632755,2158146678664712013,17487371385381531483,3816433307742638019,2806779964850418143,8573104031962828280,15050936624927072014,5187793990470694649,11212567769609206159,2159987153151446937,17075936702769175739,15789053709520008367,16106967797069689311,2159398848041028513,8019255044816887767,2272943382321890291,12808764058353908144,9868090316202227639,16102934909997873103,8906723811915316881,2160797493488807803,17640385525124120571,6565682703459096861,10511132408135004639,3452605046452723186,2159983660145373695,9859037039685487660,17849104389183102208,5841228218909269945,6637734173743611928,15816007503009963912,2157597367682464783,15095878948050542444,16222237372751226869,7715084104864544434,10455610049275937247,13969900622671997841,16076656458738348314,10456727075144211649,17402219796059876177,16098976801302226461,17374819052736618177,18141026248484975189,15658748851854109725,2098112130557402381,1120571086473387861,6709788202082573809,17929357320005276127,16122075204156366109,15933165118533151953,1517451167820844923,1100550794326267150,7715208349678483125,505401823]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w1,w9,w19,w3,w4,w6],[w16,w1,w9,w3,w4,w6],[w1,w9,w23,w3,w4,w6],[w35,w1,w9,w3,w4,w6],[w8,w1,w9,w2,w4,w6],[w15,w1,w9,w2,w4,w6],[w1,w9,w2,w3,w30,w4,w6],[w22,w1,w21,w2,w3,w5,w4],[w22,w16,w1,w9,w3,w5,w4],[w22,w8,w1,w9,w2,w5,w4],[w24,w1,w0,w21,w2,w3,w4],[w58,w24,w1,w0,w2,w3,w4],[w16,w24,w1,w0,w9,w3,w4],[w8,w24,w1,w0,w9,w2,w4],[w1,w0,w9,w2,w74,w5,w4],[w1,w0,w9,w39,w5,w4],[w45,w1,w0,w9,w3,w5,w4],[w1,w0,w38,w21,w3,w5,w4],[w58,w1,w0,w38,w3,w5,w4],[w8,w1,w0,w38,w9,w5,w4],[w64,w1,w0,w21,w3,w5,w4],[w58,w64,w1,w0,w3,w5,w4],[w8,w64,w1,w0,w9,w5,w4],[w16,w1,w0,w3,w5,w4,w51],[w8,w1,w0,w2,w5,w4,w51],[w48,w16,w1,w0,w3,w5,w4],[w48,w8,w1,w0,w2,w5,w4],[w0,w21,w10,w2,w3,w5,w4],[w1,w0,w160,w21,w3,w5,w4],[w174,w1,w0,w21,w3,w5,w4],[w1,w0,w21,w3,w42,w5,w4],[w52,w1,w0,w21,w3,w5,w4],[w1,w0,w21,w19,w3,w5,w4],[w16,w1,w0,w21,w3,w5,w4],[w1,w0,w21,w2,w49,w5,w4],[w8,w1,w0,w21,w2,w5,w4],[w1,w0,w9,w2,w167,w5,w4],[w58,w1,w0,w3,w42,w5,w4],[w58,w52,w1,w0,w3,w5,w4],[w16,w50,w1,w0,w3,w5,w4],[w8,w50,w1,w0,w2,w5,w4],[w134,w1,w0,w3,w5,w4],[w8,w1,w0,w9,w19,w5,w4],[w1,w0,w47,w9,w3,w5,w4],[w1,w0,w47,w3,w5,w4],[w8,w16,w1,w0,w9,w5,w4],[w8,w63,w0,w9,w2,w5,w4],[w8,w1,w0,w254,w2,w5,w4],[w8,w1,w0,w351,w2,w5,w4],[w37,w8,w1,w0,w9,w5,w4],[w40,w8,w1,w0,w9,w5,w4],[w1,w43,w0,w2,w3,w31,w4],[w17,w1,w0,w19,w3,w31,w4],[w8,w17,w1,w0,w2,w31,w4],[w16,w1,w0,w3,w5,w31,w4],[w8,w1,w0,w2,w5,w31,w4],[w1,w0,w2,w3,w31,w4,w32],[w18,w1,w0,w2,w3,w31,w4],[w1,w0,w3,w42,w31,w4],[w52,w1,w0,w3,w31,w4],[w1,w0,w19,w3,w31,w4],[w16,w1,w0,w3,w31,w4],[w1,w0,w2,w3,w31,w4,w267],[w147,w1,w0,w2,w3,w31,w4],[w1,w0,w2,w49,w31,w4],[w1,w0,w2,w3,w31,w4,w171],[w8,w1,w0,w2,w3,w31,w4],[w8,w1,w0,w2,w31,w4],[w1,w0,w2,w3,w379,w31,w4],[w146,w8,w1,w0,w2,w5,w4],[w1,w128,w0,w2,w3,w4,w83],[w1,w128,w43,w0,w2,w3,w4],[w8,w17,w1,w128,w0,w2,w4],[w82,w1,w2,w3,w5,w4,w6],[w82,w1,w2,w3,w4,w6],[w82,w1,w0,w19,w3,w5,w4],[w8,w82,w1,w0,w2,w5,w4],[w17,w1,w2,w3,w4,w83,w6],[w148,w17,w1,w0,w2,w5,w4],[w1,w0,w2,w3,w4,w83,w6],[w24,w1,w0,w2,w3,w4,w83],[w1,w0,w3,w42,w5,w4,w83],[w52,w1,w0,w3,w5,w4,w83],[w17,w1,w43,w2,w3,w4,w6],[w1,w43,w0,w2,w3,w4,w6],[w1,w43,w2,w3,w5,w4,w6],[w1,w43,w2,w3,w4,w6],[w22,w1,w43,w2,w3,w5,w4],[w24,w1,w43,w0,w2,w3,w4],[w1,w43,w0,w3,w42,w5,w4],[w52,w1,w43,w0,w3,w5,w4],[w1,w43,w0,w19,w3,w5,w4],[w16,w1,w43,w0,w3,w5,w4],[w1,w43,w0,w2,w49,w5,w4],[w8,w1,w43,w0,w2,w5,w4],[w15,w17,w1,w0,w2,w5,w4],[w18,w17,w1,w2,w3,w4,w6],[w17,w1,w0,w19,w3,w4,w6],[w17,w1,w0,w23,w3,w4,w6],[w8,w17,w1,w0,w2,w4,w6],[w15,w17,w1,w0,w2,w4,w6],[w16,w17,w1,w3,w5,w4,w6],[w35,w17,w1,w3,w5,w4,w6],[w8,w17,w1,w2,w5,w4,w6],[w15,w17,w1,w2,w5,w4,w6],[w17,w1,w19,w3,w4,w6],[w16,w17,w1,w3,w4,w6],[w17,w1,w23,w3,w4,w6],[w35,w17,w1,w3,w4,w6],[w8,w17,w1,w2,w4,w6],[w15,w17,w1,w2,w4,w6],[w17,w1,w2,w3,w30,w4,w6],[w22,w8,w17,w1,w2,w5,w4],[w8,w24,w17,w1,w0,w2,w4],[w68,w17,w1,w0,w2,w5,w4],[w8,w17,w1,w0,w19,w5,w4],[w8,w16,w17,w1,w0,w5,w4],[w8,w176,w1,w0,w2,w5,w4],[w8,w304,w1,w0,w2,w5,w4],[w37,w8,w17,w1,w0,w5,w4],[w40,w8,w17,w1,w0,w5,w4],[w14,w0,w2,w3,w4,w20,w6],[w14,w13,w0,w2,w3,w5,w20],[w29,w14,w0,w2,w3,w5,w20],[w16,w14,w0,w3,w5,w4,w20],[w16,w14,w0,w3,w5,w20],[w8,w14,w0,w2,w5,w4,w20],[w8,w14,w0,w2,w5,w20],[w26,w0,w2,w3,w4,w20,w6],[w1,w13,w2,w3,w4,w20,w6],[w18,w1,w2,w3,w4,w20,w6],[w16,w1,w0,w3,w4,w20,w6],[w35,w1,w0,w3,w4,w20,w6],[w8,w1,w0,w2,w4,w20,w6],[w15,w1,w0,w2,w4,w20,w6],[w0,w10,w2,w3,w5,w4,w20],[w99,w0,w2,w3,w5,w4,w20],[w119,w0,w2,w3,w5,w4,w20],[w14,w0,w2,w3,w4,w11,w6],[w24,w14,w0,w2,w3,w4,w11],[w14,w13,w0,w2,w3,w5,w11],[w16,w14,w0,w3,w5,w11],[w8,w14,w0,w2,w5,w11],[w26,w0,w2,w3,w5,w4,w11],[w1,w13,w2,w3,w5,w11,w6],[w1,w41,w2,w3,w5,w4,w6],[w16,w1,w0,w3,w5,w11,w6],[w8,w1,w0,w2,w5,w11,w6],[w15,w1,w0,w2,w5,w4,w11],[w26,w0,w2,w3,w4,w11,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 691) (nx := stop_x_5) (decHints stop_P 1009 [13067664469440174777,2158731333350684506,17429457960918030606,2158037996139130397,10673457509532032830,2089345346678243833,16102475460724577407,18145248458819106513,1836938665392041501,2159210031061504719,7717271976706892157,17777600096621879775,15784551128749419329,16098976792729055457,16102441995094530529,16275863350009527265,2158860773129854461,16108282887682953175,12474399205092720065,16275778284581540319,13164437196805905910,13406637178144824822,16073759447485212657,17372602438368763089,1264822150304562717,999203042307995915,15676765449224149119,17895758864320003317,2247047690998783773,18000847555060927732,11055095396887317533,11068754941250015663,12966390378028295837,16095616550329851382,16081665740970522353,2160252137636755441,13339092330103299983,17428718480900473311,16125452902157594008,2160023437708229825,6393946117365686143,13303283517000382635,13969895692935341757,13771434246846668687,14924349524358527926,16094209177120797912,13082708419056468433,9952378126660915082,16085649960206586335,16080942768286726561,7862708459643885009,17311761624522004467,17771128722089265693,15435766037577988637,17469328660444724681,8057466635503267101,17428911994968947590,7125221736634519455,4476008147031421407,16116685615960960504,2159390121123511504,13970110029086384043,1089295935846751733,1006121378626335199,9808890556567213533,16275880539070848955,17775177712385666550,5777544839557431341,7773739674953752799,17510803870454252255,928268310069788717,10797196459635658992,8877458042422222648,10389227647265899491,4524209094680305544,16092938938058202926,16153845627229871106,6836139369614313574,4036033857876524741,9886348131317243742,12695076715362857053,6409520651798916595,17306768231347195485,5832288532518731830,670997869103535568,17524089849123897397,1359867465084449069,1359901012136222517,1150376216247010291,3312374397848729749,9596615794432634737,13498248884909990771,1086791463117783907,1359807813514514677,13920058081751936505,18379999187484611295,16078464133361500717,3702808880696197922,1359861971821335263,17750131850496308826,5921669541581275437,13406637227608563511,5871294200334621369,17515307604427583857,9910336056553222445,17952156814862131935,3312565264837026349,11007129509714589874,3314310825949064685,3311292377013227986,16072935432414796241,3310483134506467106,9453864346980996387,18359361567663354137,3312244912319906605,17546919095791968099,157051023435193606,3312435868670458747,16102412857268953026,1024624851323582770,8872704750775138065,3665879716614823803,4076640429415804402,1658132865616458463,16105485760071596911,13164916696674172674,1360065630662781883,3665763030877265776,17300352428823207787,1006485349728444250,6144669028967558349,17962971725635234988,1057297251812043098,8927029415398558587,17371214091363896139,17401769429248094105,16103483907981959981,301160933288337202,3310185505966080735,1006918988250406708,5415284658521825038,3759925433928313243,16092537897513950276,13022637088104232514,4912848038047036599,3312189576772730692,10677460504079839108,17975042564306165439,12862179578163105618,16112607899484993977,3448457758048369792,8990361313320308781,1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w1,w13,w0,w2,w3,w11,w6],[w1,w13,w2,w3,w4,w11,w6],[w29,w1,w0,w2,w3,w11,w6],[w18,w1,w2,w3,w4,w11,w6],[w1,w41,w2,w3,w4,w11,w6],[w1,w41,w2,w3,w4,w6],[w54,w1,w2,w3,w4,w11,w6],[w54,w1,w2,w3,w4,w6],[w1,w0,w19,w3,w4,w11,w6],[w16,w1,w0,w3,w4,w11,w6],[w16,w1,w0,w3,w11,w6],[w1,w0,w66,w3,w4,w11,w6],[w85,w1,w0,w3,w4,w11,w6],[w1,w0,w23,w3,w4,w11,w6],[w35,w1,w0,w3,w4,w11,w6],[w8,w1,w0,w2,w4,w11,w6],[w8,w1,w0,w2,w11,w6],[w34,w1,w0,w2,w4,w11,w6],[w34,w1,w0,w2,w4,w6],[w15,w1,w0,w2,w4,w11,w6],[w1,w0,w2,w3,w30,w11,w6],[w1,w0,w2,w3,w4,w46,w11],[w1,w0,w2,w3,w4,w46,w6],[w65,w0,w2,w3,w5,w4,w11],[w22,w1,w13,w2,w3,w5,w11],[w22,w16,w1,w0,w3,w5,w11],[w22,w8,w1,w0,w2,w5,w11],[w1,w158,w0,w2,w3,w4,w11],[w1,w80,w0,w2,w3,w4,w11],[w1,w80,w0,w2,w3,w4],[w24,w1,w13,w0,w2,w3,w11],[w29,w24,w1,w0,w2,w3,w11],[w16,w24,w1,w0,w3,w4,w11],[w16,w24,w1,w0,w3,w11],[w85,w24,w1,w0,w3,w4,w11],[w8,w24,w1,w0,w2,w4,w11],[w8,w24,w1,w0,w2,w11],[w34,w24,w1,w0,w2,w4,w11],[w1,w13,w0,w19,w3,w5,w11],[w16,w1,w13,w0,w3,w5,w11],[w8,w1,w13,w0,w2,w5,w11],[w34,w1,w13,w0,w2,w5,w4],[w13,w0,w10,w2,w3,w5,w11],[w1,w13,w0,w2,w3,w30,w11],[w175,w1,w13,w0,w2,w3,w5],[w1,w13,w0,w66,w3,w5,w11],[w85,w1,w13,w0,w3,w5,w11],[w34,w1,w13,w0,w2,w5,w11],[w25,w1,w13,w0,w2,w3,w11],[w1,w0,w2,w74,w5,w11],[w29,w0,w2,w3,w103,w5,w11],[w29,w1,w0,w3,w42,w5,w11],[w29,w52,w1,w0,w3,w5,w11],[w16,w18,w1,w0,w3,w5,w11],[w8,w18,w1,w0,w2,w5,w11],[w34,w18,w1,w0,w2,w5,w4],[w16,w1,w41,w0,w3,w5,w11],[w1,w41,w0,w66,w3,w5,w4],[w8,w1,w41,w0,w2,w5,w11],[w34,w1,w41,w0,w2,w5,w4],[w25,w1,w41,w0,w2,w3,w4],[w1,w41,w0,w19,w3,w5,w4],[w8,w1,w41,w0,w2,w5,w4],[w16,w54,w1,w0,w3,w5,w11],[w85,w54,w1,w0,w3,w5,w4],[w8,w54,w1,w0,w2,w5,w11],[w34,w54,w1,w0,w2,w5,w4],[w25,w54,w1,w0,w2,w3,w4],[w16,w54,w1,w0,w3,w5,w4],[w8,w54,w1,w0,w2,w5,w4],[w8,w1,w0,w19,w5,w11],[w8,w16,w1,w0,w5,w11],[w34,w16,w1,w0,w5,w11],[w8,w1,w0,w66,w5,w11],[w25,w1,w0,w66,w3,w4],[w8,w85,w1,w0,w5,w11],[w37,w8,w1,w0,w5,w4,w11],[w40,w8,w1,w0,w5,w4,w11],[w8,w1,w0,w70,w2,w5,w11],[w8,w1,w101,w0,w2,w5,w11],[w37,w8,w1,w0,w5,w11],[w40,w8,w1,w0,w5,w11],[w25,w8,w1,w0,w2,w5,w11],[w25,w8,w1,w0,w2,w11],[w205,w34,w1,w0,w5,w4,w11],[w274,w34,w1,w0,w5,w4,w11],[w25,w34,w1,w0,w2,w5,w4],[w25,w34,w1,w0,w2,w4],[w1,w0,w114,w2,w3,w4,w11],[w14,w0,w10,w2,w3,w5,w4],[w82,w14,w1,w2,w3,w4,w6],[w16,w82,w14,w1,w0,w3,w5],[w8,w82,w14,w1,w0,w2,w5],[w1,w13,w141,w2,w3,w5],[w14,w33,w0,w2,w3,w5,w4],[w50,w14,w1,w2,w3,w4,w6],[w16,w50,w14,w1,w0,w3,w5],[w8,w50,w14,w1,w0,w2,w5],[w14,w1,w13,w2,w3,w5,w6],[w16,w14,w1,w0,w3,w5,w6],[w8,w14,w1,w0,w2,w5,w6],[w15,w14,w1,w0,w2,w5,w4],[w307,w1,w0,w2,w3,w4,w6],[w1,w188,w0,w2,w3,w4,w6],[w14,w1,w13,w0,w2,w3,w6],[w14,w1,w13,w2,w3,w4,w6],[w29,w14,w1,w0,w2,w3,w6],[w18,w14,w1,w2,w3,w4,w6],[w14,w1,w0,w19,w3,w4,w6],[w16,w14,w1,w0,w3,w4,w6],[w16,w14,w1,w0,w3,w6],[w14,w1,w0,w23,w3,w4,w6],[w35,w14,w1,w0,w3,w4,w6],[w8,w14,w1,w0,w2,w4,w6],[w8,w14,w1,w0,w2,w6],[w15,w14,w1,w0,w2,w4,w6],[w14,w1,w0,w2,w3,w30,w6],[w22,w14,w1,w13,w2,w3,w5],[w22,w16,w14,w1,w0,w3,w5],[w22,w8,w14,w1,w0,w2,w5],[w14,w1,w158,w0,w2,w3,w4],[w24,w14,w1,w13,w0,w2,w3],[w29,w24,w14,w1,w0,w2,w3],[w16,w24,w14,w1,w0,w3,w4],[w16,w24,w14,w1,w0,w3],[w8,w24,w14,w1,w0,w2,w4],[w8,w24,w14,w1,w0,w2],[w14,w1,w13,w0,w19,w3,w5],[w16,w14,w1,w13,w0,w3,w5],[w8,w14,w1,w13,w0,w2,w5],[w14,w13,w0,w10,w2,w3,w5],[w14,w1,w13,w0,w2,w3,w30],[w14,w1,w0,w2,w74,w5],[w29,w14,w1,w0,w3,w42,w5],[w29,w52,w14,w1,w0,w3,w5],[w16,w18,w14,w1,w0,w3,w5],[w8,w18,w14,w1,w0,w2,w5],[w8,w14,w1,w0,w19,w5],[w8,w16,w14,w1,w0,w5],[w8,w14,w63,w0,w2,w5,w4],[w37,w8,w14,w1,w0,w5,w4],[w40,w8,w14,w1,w0,w5,w4],[w8,w14,w63,w0,w2,w5],[w8,w14,w1,w0,w70,w2,w5],[w8,w14,w1,w101,w0,w2,w5],[w37,w8,w14,w1,w0,w5],[w40,w8,w14,w1,w0,w5],[w35,w26,w1,w0,w3,w5,w4],[w15,w26,w1,w0,w2,w5,w4],[w16,w26,w1,w0,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 691) (nx := stop_x_5) (decHints stop_P 1227 [3311569833955700210,373222574210452964,17418217677187317135,16087696462722358597,16074331430116045650,17542978468364285266,238937710551467309,9967274337963470864,3311206952197640927,3313169739022622677,1087106897601028085,13164320847191036181,7124530856922577590,17125963624851906067,12708978351786876909,4818574721904922522,16203711963180903934,11278647049682562546,3318587294704655759,18362973244207242639,17144395635501596453,17442357991470809823,16112161127446798112,3310955926435787488,12350328085564660870,3311772580644255981,3312528496494750630,14437656131635699701,16095177990809267449,16586185045202304098,18066428438925671311,9641563246227822809,17384703105737553841,16124344563960640557,15813654377676010338,1670257022886490045,16084375136139113183,13102616803286570098,4818672467561535929,12709966792768469436,3313350663297955767,6722844198576512982,16075086464511069427,8414539257986381666,373226429612258094,17757051057259959007,2112996812804011821,3312242356739662559,10365300057462075783,1689658328653624779,8277486797393259761,5838775151666323253,13290930878595608056,16355511301389021184,12046558974847840991,17814079551031958859,14352402152644682797,2598549694631998175,4818608040438235615,8932658935927669010,17441060567510081294,17811165990077060141,11322317610352389625,18009101722705327095,4818739019872450349,14352397595169394163,12718974020708594191,8924852497919782391,8277470280272252571,13382366829647244797,16084520374276206071,11515524604661661298,13534641172817770844,5429966723760795127,17474775228362186614,3311134045529443085,14174456801667505960,14936238681768865271,13381519102602163385,11177442697626705732,11188055841764483316,11075161683519207772,12929635678261159673,18227284711337962999,5401035509073751289,8026872443936046751,3312315555938890932,2158827169477686389,17377230281927483161,3310869063826110509,5971580004062740328,16088831447541941242,16071932862562651218,5426647194973785682,7124546305091154799,2378253971136759616,3311443530242535199,13021091993635025958,13381519089585832425,5312475572205828532,17591334699114542235,13022353894985911072,1090140914825083316,1099458418694658882,5425635913422140594,2373976953829215131,13023479794890290356,13358484931000711604,4948237292513479097,1005509547124437471,13022643966918805838,2158520868395032825,13127417094419991547,17907120615754625551,17892612400995065357,16092198993708133133,18162443639334171600,1124695039477973727,3312874779673374194,3314230270862523352,873125348455128056,16092537923651090703,7969974058630099314,13055824445937128159,16203703638192681193,18071179184274415095,1007040167776576557,13420616163080772494,13025416035024249081,10236102041690393415,5448030960469537915,12744996665059454452,12745076209088059829,8891950704998594996,6426061300514659147,1005590105891226700,5311068544721437838,2411728113102237172,16099024162593094080,8731906363208545682,16091632579263369951,11080986897482119570,13587229431353761611,1493949190717174967,12682656817005276657,17955287196156757686,6907851757099983583,16112914795050184180,3310606281016278930,16090014544311672586,6555053226775806626,14720628887104980217,12396454820058116831,3310526354441700927,16103233954665926762,76765302856612002,18132300971756131039,17364933345882616109,8803957016594554360,14817651593934709471,16129639316343747929,16134759181803059680,15105881949148729410,11389033456393780958,16129625852697617119,1790175968957952178,15122895331639079647,13415652243417607679,3872127946868957919,5417261675605897951,17848573924648268511,3039360832264541229,12889156429665819997,7002524243739749872,17356900120426851825,16090353413896507351,11736117894468933810,12541948005842707446,10991820806865376831,14142111603471936782,13459790041305539578,10931435722641406775,11080986895912472395,10342848548260258527,14669032460422870972,306446868221464759,11249618697414032064,17915199331506970847,17633757079569934893,12442403075766598189,5452816452668836676,7204550700855763679,4567974129268909899,11181864203934626998,17672933100159478852,17316229714061732621,12889054383149114413,3313183428705012554,4567770199870123067,13523373428776499910,16117447088759680187,5417261675615728962,10446873734323871404,12446592550335853279,18071474612109238030,8371620540932971309]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w8,w26,w1,w0,w2,w5,w4],[w22,w8,w1,w0,w2,w4,w6],[w0,w10,w2,w3,w5,w4,w6],[w15,w1,w13,w0,w2,w5,w4],[w1,w10,w2,w3,w5,w4,w6],[w13,w10,w2,w3,w5,w4,w6],[w10,w2,w3,w5,w4,w6],[w77,w13,w2,w3,w5,w4,w6],[w1,w13,w2,w3,w30,w4,w6],[w59,w1,w13,w2,w3,w5,w4],[w16,w1,w13,w3,w5,w4,w6],[w35,w1,w13,w3,w5,w4,w6],[w8,w1,w13,w2,w5,w4,w6],[w15,w1,w13,w2,w5,w4,w6],[w29,w15,w1,w0,w2,w5,w4],[w1,w33,w2,w3,w5,w4,w6],[w16,w18,w1,w3,w5,w4,w6],[w8,w18,w1,w2,w5,w4,w6],[w1,w0,w73,w3,w5,w4,w6],[w1,w0,w73,w3,w5,w4],[w1,w0,w2,w62,w5,w4,w6],[w15,w1,w0,w2,w5,w30,w4],[w1,w13,w2,w3,w4,w6,w51],[w16,w1,w0,w3,w4,w6,w51],[w8,w1,w0,w2,w4,w6,w51],[w110,w1,w0,w2,w4,w6],[w1,w0,w2,w3,w30,w4,w51],[w329,w1,w0,w2,w3,w4,w6],[w26,w1,w13,w2,w3,w4,w6],[w18,w26,w1,w2,w3,w4,w6],[w26,w1,w0,w19,w3,w4,w6],[w16,w26,w1,w0,w3,w4,w6],[w26,w1,w0,w23,w3,w4,w6],[w35,w26,w1,w0,w3,w4,w6],[w8,w26,w1,w0,w2,w4,w6],[w15,w26,w1,w0,w2,w4,w6],[w26,w1,w0,w2,w3,w30,w4],[w1,w0,w10,w2,w3,w4,w6],[w0,w10,w2,w3,w4,w6],[w59,w1,w0,w2,w3,w4,w6],[w59,w1,w0,w2,w3,w4],[w18,w1,w13,w2,w3,w4,w6],[w18,w1,w13,w2,w3,w6],[w1,w13,w0,w19,w3,w4,w6],[w1,w13,w0,w23,w3,w4,w6],[w8,w1,w13,w0,w2,w4,w6],[w15,w1,w13,w0,w2,w4,w6],[w1,w13,w10,w2,w3,w4,w6],[w1,w10,w2,w3,w4,w6],[w13,w10,w2,w3,w4,w6],[w10,w2,w3,w4,w6],[w77,w13,w2,w3,w4,w6],[w59,w1,w13,w2,w3,w4,w6],[w59,w1,w13,w2,w3,w4],[w59,w1,w2,w3,w4,w6],[w1,w13,w19,w3,w4,w6],[w16,w1,w13,w3,w4,w6],[w1,w13,w23,w3,w4,w6],[w35,w1,w13,w3,w4,w6],[w8,w1,w13,w2,w4,w6],[w15,w1,w13,w2,w4,w6],[w1,w119,w0,w2,w3,w4,w6],[w1,w0,w2,w74,w4,w6],[w29,w18,w1,w2,w3,w4,w6],[w29,w18,w1,w2,w3,w6],[w29,w1,w0,w19,w3,w4,w6],[w29,w1,w0,w23,w3,w4,w6],[w29,w8,w1,w0,w2,w4,w6],[w29,w15,w1,w0,w2,w4,w6],[w1,w33,w0,w2,w3,w4,w6],[w16,w18,w1,w0,w3,w4,w6],[w8,w18,w1,w0,w2,w4,w6],[w18,w1,w33,w2,w3,w4,w6],[w1,w33,w2,w3,w4,w6],[w18,w1,w19,w3,w4,w6],[w16,w18,w1,w3,w4,w6],[w18,w1,w23,w3,w4,w6],[w35,w18,w1,w3,w4,w6],[w8,w18,w1,w2,w4,w6],[w15,w18,w1,w2,w4,w6],[w18,w1,w2,w3,w30,w4,w6],[w18,w1,w2,w3,w30,w6],[w212,w1,w0,w3,w4,w6],[w8,w1,w0,w19,w4,w6],[w15,w1,w0,w19,w4,w6],[w1,w0,w19,w3,w30,w4,w6],[w1,w0,w73,w3,w4,w6],[w8,w16,w1,w0,w4,w6],[w15,w16,w1,w0,w4,w6],[w8,w1,w0,w23,w4,w6],[w15,w1,w0,w23,w4,w6],[w1,w0,w23,w3,w30,w4,w6],[w1,w0,w144,w3,w4,w6],[w8,w35,w1,w0,w4,w6],[w15,w35,w1,w0,w4,w6],[w8,w1,w63,w0,w2,w4,w6],[w8,w1,w0,w70,w2,w4,w6],[w8,w1,w101,w0,w2,w4,w6],[w37,w8,w1,w0,w4,w6],[w40,w8,w1,w0,w4,w6],[w75,w1,w0,w2,w4,w6],[w8,w1,w0,w2,w4,w6,w383],[w8,w1,w0,w2,w62,w4,w6],[w1,w0,w2,w62,w4,w6],[w8,w1,w0,w2,w30,w4,w6],[w109,w15,w1,w0,w4,w6],[w108,w15,w1,w0,w4,w6],[w15,w1,w0,w2,w30,w4,w6],[w15,w1,w0,w2,w30,w4],[w1,w0,w2,w3,w4,w170,w6],[w1,w0,w162,w3,w30,w4,w6],[w75,w1,w0,w2,w30,w4,w6],[w16,w1,w65,w0,w3,w5,w4],[w8,w1,w65,w0,w2,w5,w4],[w22,w1,w10,w2,w3,w5,w4],[w22,w10,w2,w3,w5,w4],[w22,w8,w1,w13,w2,w5,w4],[w22,w1,w33,w2,w3,w5,w4],[w22,w16,w18,w1,w3,w5,w4],[w22,w8,w18,w1,w2,w5,w4],[w8,w1,w158,w0,w2,w4],[w24,w1,w0,w10,w2,w3,w4],[w24,w0,w10,w2,w3,w4],[w24,w1,w13,w2,w3,w4,w32],[w8,w24,w1,w13,w0,w2,w4],[w24,w99,w1,w0,w2,w3,w4],[w16,w24,w1,w0,w3,w4,w32],[w8,w24,w1,w0,w2,w4,w32],[w24,w1,w119,w0,w2,w3,w4],[w29,w24,w18,w1,w2,w3,w4],[w29,w8,w24,w1,w0,w2,w4],[w24,w1,w33,w0,w2,w3,w4],[w8,w24,w18,w1,w0,w2,w4],[w1,w0,w10,w2,w3,w30,w4],[w154,w0,w10,w2,w3,w5,w4],[w0,w10,w2,w3,w103,w5,w4],[w125,w0,w10,w2,w3,w5,w4],[w1,w0,w56,w10,w3,w5,w4],[w111,w1,w0,w10,w3,w5,w4],[w1,w0,w10,w3,w42,w5,w4],[w52,w1,w0,w10,w3,w5,w4],[w1,w0,w10,w19,w3,w5,w4],[w16,w1,w0,w10,w3,w5,w4],[w1,w0,w10,w2,w49,w5,w4],[w8,w1,w0,w10,w2,w5,w4],[w0,w10,w2,w3,w5,w30,w4],[w0,w10,w2,w3,w30,w4],[w18,w0,w10,w2,w3,w5,w4],[w13,w10,w2,w3,w5,w4,w32],[w13,w0,w56,w10,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 691) (nx := stop_x_5) (decHints stop_P 1586 [3313539919724601181,13741290873442744539,18293396148480700775,16123151627584542144,3183477653448290498,3311485892294853343,14042090334696771420,12406847163845062135,18213365862855618035,16211883330841336877,15194883438276690161,949679104560695504,3313160089555358431,18171447792975688108,4408444676971652529,13555709209651240773,18280607466776702461,6161423897261452589,7905920221014121435,15194948527531451190,9020138776499030229,13221316359647642105,17399779266585850237,9661929684759309613,11325972567943020899,12347107858412393183,17373115147081604952,17924853689023515949,558639872545375277,15012169387200075103,16072906178858321933,17526018731670441426,16347846805930179885,3598657646013636401,17645121963080998712,16347800594043360301,3311802549349249844,16084794421420560349,3310674810553505506,2274567262099864061,16347887556580263955,17901577818713501173,15924878713024495149,4456561279626305416,16131165086563925981,6476985149006140626,16131082251540508149,3313772876434110930,17500986150488301534,4552561923280809456,3472416603654910687,17500811327904230896,9868195508510471046,17500899288880721395,3314071942701460987,16082358529933833199,4463352965724893393,9453123778257280800,4463999882851779551,16107128325868347232,16107972751221717251,18303718763714808835,3536415328843329597,4701180978862887903,14992043334161470431,16070267338956033805,9312872769726395923,3312982325340659512,17549142221848305503,3810853554668683581,4467029729849982451,17356898756671496177,17303919598912916493,2585009071386255153,949682431849139698,8087893128337305072,12355437772427170783,15286306966017925035,7079083723719235720,17029667658938131423,10296037517320293768,11736350040045192159,18356711524064528503,18315571391084929597,17875877294010594015,18092049394186928429,16072934585119530801,4467328799855213859,10196488066511426819,1763314301889737439,17015511981507207041,3737780149164389343,16082123316553184053,3312700849695619570,16102490922847231825,2467407532173555426,18312726397735805919,8304063990593954621,3311538665853932255,1359982899965976495,17520092996462253942,16069756044235997757,5971496861633151795,9456978690381065713,13763127401276453744,9995378955930780402,4463399287540366835,7626595886395765155,13747262513330556331,8482868407742214390,16073348037367151375,16347845707901159987,12369996311965154806,16802355230921143263,364641304970130703,3737938478918524674,1458586028648644094,17601157184164611039,16114792019571725373,17679120818725633587,18066950971986768957,17677168093834478653,13453430480186912578,16137310034888442618,16079308576371736273,1007473569892792994,305673316314898366,12352084126119064849,2169965222316127279,17414200688253514155,4464950797514380349,6043817771936113124,17461545462572431024,7939273846478025789,18132300469244492559,16128584314905400381,13193633617122557507,4463466813362927286,4466076710266671444,3434912785262371268,1392702360798492340,13165904143721971184,77779312611246842,9833798170801894736,9996501694745957803,16275838895161945720,14568569075107245554,12747320264138940279,10439113547309113213,4465171845761182591,10189019763299560322,7689539545777855157,17753998637416178143,17952437794527570477,2272159985286489149,17037670581802450423,13748840845304943583,8448187440349167309,17681941112097792479,8625587330874333741,13748846584880068283,16275874079636419053,18027337986979540471,7430789594921771999,4465692723000029927,7124416631507378085,4467047323080011261,8175842808195770324,1667226802803141390,1591866299205563359,1617345780379881869,17931942469766609585,7307239314452648765,12351890241745809909,15847282443215075430,18005918490438794679,16080997405199123245,16698146167011013171,8844426528670079760,17357210780062375697,3313208827087548785,15976464762592616251,17647314997870010165,11317120712813518705,7146645131249401335,17596653683052999391,8722897327980278845,4467381572860350687,13972261676696985350,16101263656924212350,4464531640008176242,16275760778024744709,7723096610712006141,12747180626089795447,16101453947888655229,16275859362822409811,7196606166866255678,2683565812662812145,6043688615230255987,3707407243451645433,15813074935935350327,17777803342143867830,16099134377844336497,16674145973496052018,7713555615065718258,16099079450501016439,3992009423089170994,1257057193368948494,17830559126848221670,1666163771634191149,6399742085846408689,16387111110459844779,7905863803313401328,15740889488017312955,4054996655487905885,4613484678661684723,4558475219341015823,3706712612811978613,41923008144465335,17548385758342505439,16118654260223186493,1024460648529508707,7713087122565889463,4554563140183253727,16069137619304086581,1132160459717081058,1135171040692289020,7196706291213807100,3311190528365879134,18222373037999470270,10583455798032457261,18138000306501201399,5455599873096343366,4464055468591919839,17357036789824422134,8970186892477728573,17546995976969117491,3310673866400155453,4463194634071177437,8011326224848621687,49785436573823967]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w50,w13,w0,w10,w2,w3,w5],[w13,w0,w10,w19,w3,w5,w4],[w8,w13,w0,w10,w2,w5,w4],[w0,w10,w2,w3,w5,w4,w32],[w0,w56,w10,w2,w3,w5,w4],[w0,w56,w10,w3,w5,w4],[w111,w0,w10,w3,w5,w4],[w213,w0,w10,w2,w3,w5,w4],[w0,w10,w2,w3,w168,w5,w4],[w204,w0,w10,w2,w3,w5,w4],[w0,w10,w2,w3,w5,w4,w170],[w201,w0,w10,w2,w3,w5,w4],[w50,w0,w10,w2,w3,w5,w4],[w0,w10,w3,w42,w5,w4],[w52,w0,w10,w3,w5,w4],[w202,w0,w10,w2,w3,w5,w4],[w0,w10,w19,w2,w3,w5,w4],[w0,w10,w19,w3,w5,w4],[w198,w0,w10,w2,w3,w5,w4],[w16,w0,w10,w3,w5,w4],[w0,w10,w2,w3,w5,w4,w266],[w0,w10,w2,w49,w5,w4],[w0,w10,w2,w3,w5,w4,w171],[w8,w0,w10,w2,w3,w5,w4],[w8,w0,w10,w2,w5,w4],[w77,w0,w2,w3,w5,w30,w4],[w77,w0,w2,w3,w30,w4],[w77,w13,w0,w19,w3,w5,w4],[w8,w77,w13,w0,w2,w5,w4],[w75,w1,w13,w0,w2,w5,w4],[w1,w13,w2,w3,w30,w4,w32],[w1,w13,w0,w162,w3,w30,w4],[w1,w13,w0,w19,w3,w30,w4],[w75,w1,w13,w0,w2,w30,w4],[w8,w1,w13,w0,w2,w30,w4],[w8,w18,w1,w13,w0,w2,w5],[w1,w33,w13,w0,w2,w3,w5],[w86,w1,w0,w2,w3,w5,w4],[w8,w1,w13,w0,w2,w5,w32],[w68,w1,w13,w0,w2,w5,w4],[w99,w1,w13,w0,w2,w3,w5],[w86,w1,w0,w2,w3,w5],[w86,w1,w13,w2,w3,w5,w4],[w86,w1,w2,w3,w5,w4],[w8,w1,w13,w0,w19,w5,w4],[w8,w16,w1,w13,w0,w5,w4],[w8,w1,w13,w70,w2,w5,w4],[w8,w1,w101,w13,w2,w5,w4],[w37,w8,w1,w13,w0,w5,w4],[w40,w8,w1,w13,w0,w5,w4],[w99,w1,w0,w3,w42,w5,w4],[w52,w99,w1,w0,w3,w5,w4],[w287,w1,w0,w3,w5,w4],[w1,w0,w359,w3,w5,w4],[w84,w1,w0,w192,w3,w4],[w37,w8,w1,w0,w5,w4,w32],[w40,w8,w1,w0,w5,w4,w32],[w84,w68,w1,w0,w2,w4],[w1,w119,w0,w3,w42,w5,w4],[w52,w1,w119,w0,w3,w5,w4],[w1,w0,w256,w3,w44,w4],[w1,w0,w2,w74,w5,w44,w4],[w1,w0,w2,w74,w44,w4],[w18,w1,w0,w2,w74,w5,w4],[w29,w8,w18,w1,w0,w2,w5],[w29,w1,w33,w0,w2,w3,w5],[w18,w86,w1,w2,w3,w5,w4],[w29,w37,w8,w1,w0,w5,w4],[w29,w40,w8,w1,w0,w5,w4],[w199,w18,w1,w0,w2,w3,w4],[w33,w0,w2,w3,w103,w5,w4],[w1,w128,w33,w0,w2,w3,w4],[w199,w1,w33,w0,w2,w3,w4],[w1,w33,w0,w3,w42,w5,w4],[w52,w1,w33,w0,w3,w5,w4],[w1,w33,w0,w19,w3,w5,w4],[w16,w1,w33,w0,w3,w5,w4],[w1,w33,w0,w2,w49,w5,w4],[w8,w1,w33,w0,w2,w5,w4],[w8,w18,w1,w0,w19,w5,w4],[w8,w16,w18,w1,w0,w5,w4],[w8,w18,w1,w70,w2,w5,w4],[w8,w18,w1,w101,w2,w5,w4],[w37,w8,w18,w1,w0,w5,w4],[w40,w8,w18,w1,w0,w5,w4],[w40,w1,w63,w0,w5,w4],[w1,w101,w0,w70,w2,w5,w4],[w40,w1,w0,w70,w5,w4],[w8,w153,w1,w0,w2,w5,w4],[w8,w1,w0,w251,w2,w5,w4],[w8,w1,w101,w0,w2,w4,w133],[w8,w1,w0,w2,w4,w133],[w53,w1,w0,w9,w39,w5],[w53,w48,w189,w0,w2,w3,w5],[w53,w15,w17,w1,w2,w5,w6],[w53,w15,w26,w1,w0,w2,w5],[w233,w7,w12,w0,w2,w3,w5],[w15,w17,w100,w7,w1,w2,w6],[w7,w1,w0,w61,w39,w5],[w69,w7,w1,w0,w39,w5],[w17,w7,w0,w9,w39,w5],[w7,w0,w9,w39,w5,w20],[w48,w7,w0,w38,w3,w20],[w7,w1,w9,w39,w5,w6],[w48,w7,w1,w38,w3,w6],[w1,w9,w131,w2,w3,w6],[w22,w7,w1,w9,w39,w5],[w312,w7,w1,w0,w9,w39,w5],[w7,w1,w0,w39,w5,w51],[w48,w7,w1,w0,w39,w5],[w203,w7,w1,w0,w9,w39,w5],[w0,w9,w131,w116,w2,w3,w5],[w291,w7,w1,w0,w2,w3],[w48,w7,w1,w0,w2,w3,w377],[w48,w7,w189,w0,w2,w3,w5],[w148,w7,w1,w0,w2,w5,w31],[w147,w7,w1,w0,w42,w5,w31],[w7,w1,w331,w2,w3,w5,w6],[w68,w17,w7,w1,w2,w5,w6],[w15,w17,w7,w1,w23,w5,w6],[w15,w35,w17,w7,w1,w5,w6],[w109,w15,w17,w7,w1,w5,w6],[w108,w15,w17,w7,w1,w5,w6],[w35,w26,w7,w0,w3,w5,w20],[w15,w26,w7,w0,w2,w5,w20],[w105,w0,w10,w2,w3,w5],[w26,w1,w0,w115,w2,w3,w6],[w15,w1,w0,w115,w2,w6],[w135,w26,w7,w1,w0,w2,w3],[w15,w135,w7,w1,w0,w2],[w289,w135,w7,w1,w0,w2,w3],[w68,w26,w7,w1,w0,w2,w5],[w15,w99,w7,w1,w0,w2,w5],[w15,w7,w140,w1,w0,w2,w5],[w15,w26,w7,w1,w0,w23,w5],[w15,w35,w26,w7,w1,w0,w5],[w109,w15,w26,w7,w1,w0,w5],[w108,w15,w26,w7,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 691) (nx := stop_x_5) (decHints stop_P 911 [14083846302766128973,4464602008489242098,10263597095557783446,13886636092712417324,3237294251067650754,4463850644617097951,16662741252264157127,593905134611690463,16107383741256664031,9862652225344471683,3310922842526441452,4466461984761831423,14034024580972555352,14106082621686776514,8664346257062134962,4464407393903084511,9909009021788959552,4465471329527841667,4522391993753745592,4360574116336754476,3241797850692858563,16129710170233570271,10655508188427898499,16072927916488575104,10101002409421345171,8664362523166311391,17562963192203960300,593898173561293869,284831752389780460,3184114767602376499,14428964225453997560,3311047960757353971,7196489687509425950,7439377535065275894,4464315417979093983,9886290953014337416,16083231682583367923,8736406611500696979,10850261307346206195,17850179709136475103,17827798150198563133,690140429674290477,9861393728977138655,15759618185851297772,13040024553075760952,8688533671922225887,18108806142475959119,11978997486036217389,14588248854506715307,17394233767159741948,3674958051297813533,4465763092767653360,4466326041629286310,8523916881353106633,17850944188518376415,14885486717676003901,4845300804719558142,4466888993215975647,1036763864834314057,2241749472132761668,1446800381736019011,18416308981730667371,11808257963077897229,7740301349862899392,4914342950118625507,4914342950470737987,18056021085831422019,46792990955377469,18359609272090862559,630749628402182717,4196786627983117840,3905645480307126449,6715956987860082508,5315928911114395548,3310783302406714335,4464882815930255114,17602950242915805076,17599493921621105213,17758999411945545951,1005120276560020797,1114518806197134891,3313157149335351529,13335036432456683328,17503199572233895419,206985322828360253,13487711899046526452,5349710743937163110,4465217735457749879,15815659888797677450,12889258350427190247,1041919070892324732,11370962798820210395,7739045901825043230,15890661494521616789,7767915973330037724,7734570300362628430,13157660000604580715,18356045273037129326,13676217569347627833,16995718427869511358,11055048367614415337,11076874548208934507,6443375210605636045,7752200575124477625,4464959597963221337,14827739749415688602,12891953118778089373,4465718795737463254,13360890714780964266,4464959565835672086,1349459144215730602,7753261328293689662,7740539394172825833,6248602343562078699,13118596240108336537,16819553273721248870,13359565917094590929,10779006535413230438,17972576827730880853,11068227176400939493,8554565062432258411,16999885993869177311,16086488273878870921,16078745652570421250,1006891926698194226,3182919112396240828,8587822942015818635,439990]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5)))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 888 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w27,w106,w12,w0,w2,w3,w5],[w27,w1,w0,w61,w2,w3,w5],[w27,w1,w12,w0,w2,w3,w5,w44],[w1,w12,w0,w2,w3,w5,w44],[w29,w1,w12,w0,w2,w3,w5],[w27,w183,w1,w12,w0,w2,w3,w5],[w27,w12,w0,w9,w2,w3,w5],[w125,w27,w12,w0,w2,w3,w5],[w81,w27,w1,w0,w2,w3,w5],[w27,w1,w0,w2,w3,w5,w11],[w25,w27,w1,w0,w2,w3,w5],[w27,w1,w12,w0,w2,w3,w5,w6],[w24,w27,w1,w12,w0,w2,w3,w5],[w12,w0,w9,w2,w3,w5,w4],[w14,w12,w0,w2,w3,w5,w4],[w1,w79,w0,w2,w3,w5,w4],[w1,w0,w61,w2,w3,w5,w4],[w81,w1,w0,w2,w3,w5,w4],[w151,w1,w0,w2,w3,w5,w4],[w25,w1,w0,w2,w3,w5,w4],[w25,w1,w0,w2,w3,w4],[w1,w12,w0,w2,w3,w5,w4,w6],[w1,w12,w0,w2,w3,w4,w6],[w22,w1,w12,w0,w2,w3,w5,w4],[w24,w1,w12,w0,w2,w3,w4],[w1,w12,w13,w0,w2,w3,w5,w4],[w1,w12,w13,w0,w2,w3,w5],[w18,w1,w12,w0,w2,w3,w5,w4],[w1,w12,w0,w19,w3,w5,w4],[w8,w1,w12,w0,w2,w5,w4],[w8,w1,w12,w0,w2,w5],[w69,w12,w0,w9,w2,w3,w5],[w7,w79,w9,w2,w3,w5],[w7,w0,w9,w2,w3,w5,w11],[w25,w7,w0,w9,w2,w3,w5],[w7,w12,w9,w2,w3,w5,w6],[w22,w7,w12,w9,w2,w3,w5],[w7,w12,w0,w38,w9,w3,w5],[w7,w12,w0,w142,w9,w2,w3,w5],[w48,w7,w12,w0,w9,w2,w3,w5],[w7,w12,w0,w248,w2,w3,w5],[w7,w1,w0,w2,w3,w5,w46],[w173,w7,w1,w12,w0,w2,w3,w5],[w69,w1,w0,w61,w2,w3,w5],[w7,w1,w0,w356,w61,w3,w5],[w7,w1,w0,w2,w3,w5,w265],[w173,w7,w1,w0,w2,w3,w5],[w7,w1,w0,w2,w3,w5,w378],[w7,w1,w12,w0,w2,w3,w5,w145],[w7,w1,w0,w2,w3,w5,w145],[w54,w7,w1,w12,w0,w2,w3,w5],[w34,w7,w1,w12,w0,w2,w5],[w14,w7,w0,w2,w3,w5,w11],[w7,w1,w0,w2,w3,w5,w11,w6],[w22,w7,w1,w0,w2,w3,w5,w11],[w7,w1,w41,w0,w2,w3,w5,w11],[w54,w7,w1,w0,w2,w3,w5,w11],[w54,w7,w1,w0,w2,w3,w5],[w7,w1,w0,w66,w3,w5,w11],[w34,w7,w1,w0,w2,w5,w11],[w34,w7,w1,w0,w2,w5],[w7,w1,w0,w114,w2,w3,w5],[w25,w7,w1,w0,w2,w3,w5,w6],[w25,w22,w7,w1,w0,w2,w3,w5],[w7,w1,w12,w0,w346,w2,w3,w5],[w1,w12,w0,w115,w2,w3,w5],[w7,w12,w0,w143,w2,w3,w5],[w7,w1,w0,w116,w2,w3,w5],[w60,w1,w12,w0,w2,w3,w5,w6],[w60,w1,w12,w0,w2,w3,w5],[w26,w7,w12,w0,w2,w3,w5,w6],[w26,w7,w12,w0,w2,w3,w5],[w7,w1,w191,w0,w2,w3,w5,w6],[w152,w7,w1,w0,w2,w3,w5,w6],[w152,w7,w1,w0,w2,w3,w5],[w7,w1,w12,w0,w23,w3,w5,w6],[w15,w7,w1,w12,w0,w2,w5,w6],[w15,w7,w1,w12,w0,w2,w5],[w7,w65,w12,w0,w2,w3,w5],[w7,w1,w340,w0,w2,w3,w5],[w89,w1,w12,w0,w2,w3,w5],[w7,w1,w243,w0,w2,w3,w5],[w1,w0,w28,w2,w3,w5,w44],[w27,w1,w0,w28,w2,w3,w5,w20],[w27,w1,w0,w2,w3,w5,w32],[w177,w1,w0,w2,w3,w5,w4],[w1,w0,w28,w2,w3,w5,w4,w20],[w1,w0,w28,w2,w3,w4,w6],[w24,w1,w0,w28,w2,w3,w4],[w1,w13,w28,w2,w3,w5,w4],[w18,w1,w28,w2,w3,w5,w4],[w84,w1,w0,w2,w3,w5,w4],[w84,w1,w0,w2,w3,w4],[w1,w0,w28,w19,w3,w5,w4],[w8,w1,w0,w28,w2,w5,w4],[w69,w1,w0,w28,w2,w3,w5],[w7,w1,w0,w2,w3,w5,w382],[w7,w1,w0,w2,w3,w5,w20,w32],[w84,w7,w1,w0,w2,w3,w5,w20],[w105,w1,w0,w28,w2,w3,w5],[w7,w1,w0,w249,w2,w3,w5],[w60,w1,w0,w28,w2,w3,w5],[w26,w7,w1,w0,w28,w2,w3,w5],[w15,w7,w1,w0,w28,w2,w5],[w89,w1,w0,w28,w2,w3,w5],[w7,w1,w155,w0,w28,w2,w3,w5],[w68,w7,w1,w0,w28,w2,w5],[w60,w1,w0,w2,w3,w5,w32],[w99,w7,w1,w0,w2,w3,w5],[w18,w7,w1,w2,w3,w5,w32],[w7,w1,w0,w192,w3,w5,w32],[w68,w7,w1,w0,w2,w5,w32],[w68,w7,w1,w0,w2,w5],[w7,w1,w330,w0,w2,w3,w5],[w172,w84,w7,w1,w0,w2,w3,w5],[w27,w7,w106,w0,w2,w3,w5,w20],[w1,w106,w0,w2,w3,w5,w4],[w7,w106,w0,w2,w3,w5,w20],[w7,w1,w0,w2,w3,w5,w264],[w200,w7,w1,w0,w2,w3,w5],[w27,w1,w0,w2,w3,w5,w44,w4],[w27,w1,w0,w2,w3,w44,w4],[w113,w27,w7,w1,w0,w2,w3,w5],[w1,w0,w2,w3,w5,w44,w4],[w1,w0,w2,w3,w44,w4],[w1,w0,w2,w3,w5,w44,w32],[w7,w1,w0,w2,w3,w5,w44,w20],[w172,w7,w1,w0,w2,w3,w5,w44],[w7,w236,w1,w0,w2,w3,w5,w44],[w113,w7,w1,w0,w2,w3,w5,w44],[w113,w7,w1,w0,w2,w3,w5],[w7,w1,w119,w0,w2,w3,w5],[w7,w1,w0,w2,w74,w5],[w29,w7,w1,w0,w2,w3,w5,w20],[w27,w89,w1,w0,w2,w3,w5],[w27,w183,w1,w0,w2,w3,w4],[w27,w7,w1,w341,w0,w2,w3,w5],[w27,w1,w0,w9,w2,w3,w5,w4],[w27,w1,w0,w2,w3,w5,w4,w20],[w14,w27,w1,w0,w2,w3,w5],[w27,w1,w0,w2,w3,w5,w4,w6],[w27,w1,w0,w2,w3,w4,w6],[w24,w27,w1,w0,w2,w3,w4],[w27,w1,w13,w2,w3,w5,w4],[w18,w27,w1,w0,w2,w3,w5,w4],[w18,w27,w1,w0,w2,w3,w5],[w18,w27,w1,w2,w3,w5,w4],[w27,w1,w0,w19,w3,w5,w4],[w8,w27,w1,w0,w2,w5,w4],[w27,w7,w0,w9,w2,w3,w5,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 888) (nx := stop_x_6) (decHints stop_P 3886 [3317467416997068976,3738537493948740520,12264196864568594656,14600670753519087777,5702752589394526657,1307440473865122337,7366547363325674146,4268020474167960288,9808284463923015904,3459379415769631539,16143998065029686979,3096912754421936,8500720908677412655,9437930681052902314,16621098118933398522,15837964379713745073,4895659859711881681,13841656086869065483,3463285774371262479,17635328409753240611,14174155340307833954,1244202152301476821,12831330430712796612,17456146840933108512,14180086731188079585,11244093487272895732,14998329006202161996,17416473851812842407,17296921041356680433,13884599574266383156,2171791342349447347,6120403184952247290,13114115042992551417,15345750944558005327,4604069594271591816,7610062246313725441,13492683262833401382,1098983196463145536,4967739340991434239,792827871206338783,12889360339115712944,14046778915268265219,9308715030161662464,1536009077059015411,1013891974875558833,5095456020963077679,5853287602592022558,2382979307893010785,14177332798164168974,338017327621196468,716074196988345102,16150471488617582383,122172372029817649,13117667072412815394,2314584264129163696,2598328635771485074,644723894387359502,14537875961914307119,6852773185943468841,11461110337541114669,9363179209709183154,3008600311584567474,12829360198526323723,5497905145558184944,10719914263796924283,8907165981503748940,1118011056393569356,2482882807935942900,12626846258227843339,4587128288968044986,5732181602752826537,8311539351937218767,799792502449908535,13470491664588402865,17420362940453931760,18214019105241711389,2490209168016499485,181538505148338192,16171336305301678584,76672184876606113,12682666754585090181,11753829532642113943,16943650153670508210,16930032313917639501,16135046749195608544,40335644206041456,11461098860571722672,147248918070243333,4302901439735347696,16486286898572906299,7258493378578617072,1028320834098578756,4675785052271483125,12989989239552857188,7259326640100735735,12989459377815418038,12998787055382138692,5269738341565576267,5989209042055355150,4743534433169767855,7367156832063409076,7049958036087981691,8885069264283883037,13526108292361830205,12037542256976574055,4415696199349486668,12644818832734379852,3315347978251364858,17919838361668729482,12425200125407333131,71510805424368398,670893408221266767,12818274275423025166,8943640783550606254,8992981078918084399,10019786911782173756,1047990771942918912,13608990424578400973,49540360973627880,13204285324301897227,2236894061159779312,3170093379720282608,5497938360516624863,15898304450151599138,17419645090220490666,12627981895120587750,13988384999727619086,721139671481888205,8002338325283793666,2537935892979330045,16888756763104092978,16116336140681594609,17922790115474317633,14829131173445919773,13810752993676276927,13740676041226502053,53673950493776384,766216391807119904,738866164408492042,2512070236812820720,17307067070384876235,12731686381495247042,17692447477517650720,3581262995052017019,2324104148212101915,4835657653690370,16249235125222945761,1472138390042554752,4256272555715912075,1015023028743025585,1513508679432016128,2174979333214548283,1297847094678001841,1156879793723089154,1276226595560639504,4760943120557818894,4471897537710590448,13056847951754857355,11529778209480194899,4929390205022241312,13134260550509478118,4956410095346617160,12845475908020364364,8935672223576406196,14829547065176259652,2431733486054322660,8788694639478902923,8002914304842727696,10027462622946283789,2356213964545634369,13650656397192020107,111182688312899830,76590975322140897,10046241116872643601,11003500353572586948,4966142972331079865,1215774896565112235,15615304533073486913,15297554253217250524,5443527362438544715,7174028546689764235,7225538302455792740,5063814772687419574,8902344630738503238,10050780356143527563,1157740010019467750,148946377929437200,99390438172123394,17298607712506265617,2674560827555515252,1009105611829787081,13800421909767064321,4468697847229464642,4972015632857137666,2319426238929822552,16149961599426364208,2314852279149496409,4759744115383525944,2161976551868997680,1959940309147469140,1280135798806753762,1307243167011162815,11592384489890775588,1244106979182494906,8999865653047101940,18221125248234888255,3026571850575032323,2275153173877057163,10020927303007918018,16089838631515214303,12281047679475761712,1028104729454836303,1965288335980110346,2160844752906625026,3521714838997562947,1973738679845581074,286857823779172831,4028091592957041855,1582574499741989686,4571399577217442614,1392139474663531281,2949911082275746016,11238926393330402784,12770824593107587123,6783584541720318737,13340401930799920128,8882039943498567207,5279481132171861539,1020268390952002171,123358286438531344,80503346604519458,2377919157812343566,16145651083898848433,145434718043964338,21172518886703620,2162308368110200207,1157442765409345553,3684190854546723040,85006677487720619,72407247658950926,12336238993199923457,4616999153623396152,1216045859582525920,72197301034029569,16149926818517268148,4749959220957202,9805235024814627057,9214534106878151345,12989702814270873632,4906663265028779524,4878722524825969544,5455454836709960619,4995707495436801094,12986989634528195854,5166538874539930693,504243845501502644,11471894432857867075,3683455511890799097,2162010468104855568,2934294032655856385,3725949495224077089,2379971792588636190,2310423089861632288,5843616307127525632,7719471124963859121,5843614099515380075,7740315577898701745,5031446277316624,1397858692573040691,1374461213748892430,149428170498572334,2368911000494735646,1014266702046826547,3320018314860891667,1636690217024749824,13042723661113516062,8954317152993891251,14829592208666807115,2168121143042564113,12760018381038543104,1229727986869175990,2167097197774070113,12760410857730558740,1239024484641528602,3536244087782981219,16587059888719479619,100836293307840273,1521654904677990750,2378800077334458683,2158033736984895776,6031363346715134774,11691663813785040483,7052355671600198362,12865509480676476867,12735296632241791016,2315035699533456880,5432365050741771725,4273953438361993482,10077917673614095675,725818475095763595,217028245345405454,4847055452690726954,17633034731111227616,18356428398157318965,14551695588128358242,2054148037753822993,4378374263601970008,1233440664388330444,13601746671289148128,338971398148606772,10304975205835147786,4377993378397134918,3587192239119968796,7797979195552025658,1233424936531451970,3396663401330600811,11010449479348742,5693059522338533418,17439203477783454897,10035298747568672690,7157261822827997696,12091812591167341110,338861571503093946,3835724730477546286,17150217568150856222,8410273422195969543,14018331464785869280,720857698991978331,4758619267774680578,722486905293258762,144399974556896770,4758618860545061934,13213463652614582496,17303452032717156627,4952451817234440229,17634337681081106708,1102071242300541896,8498758492757215487,16150085149682168635,9052323281472868512,10236457243008802826,750986235717940138,217022747786742302,981565782594552321,292178240463757344,302940965793215518,9993780734745118400,77633681386577395,742093242056638766,4689448289599091726,12970400197805842676,12998607290100304196,16433164747248104539,12341236260684907857,1100069141437201332,5423244061129524669,18155213288795489460,12996049618829853567,16476170696869752052,879003443442480]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w27,w1,w0,w2,w3,w5,w20,w11],[w179,w7,w1,w0,w2,w3,w5],[w27,w105,w1,w0,w2,w3,w5],[w26,w27,w7,w1,w0,w2,w3,w5],[w15,w27,w7,w1,w0,w2,w5],[w27,w7,w1,w155,w0,w2,w3,w5],[w69,w1,w0,w9,w2,w3,w5,w4],[w69,w1,w0,w2,w3,w5,w4],[w7,w0,w9,w2,w3,w5,w4,w20],[w7,w0,w9,w2,w3,w5,w4,w11],[w7,w1,w9,w2,w3,w5,w4,w6],[w7,w1,w9,w2,w3,w4,w6],[w22,w7,w1,w9,w2,w3,w5,w4],[w7,w1,w0,w38,w9,w3,w5,w4],[w7,w1,w0,w2,w3,w5,w4,w51],[w48,w7,w1,w0,w2,w3,w5,w4],[w7,w1,w0,w21,w2,w3,w5,w4],[w7,w1,w0,w21,w2,w3,w5],[w58,w7,w1,w0,w2,w3,w5],[w50,w7,w1,w0,w2,w3,w5,w4],[w50,w7,w1,w0,w2,w3,w5],[w7,w1,w0,w9,w19,w3,w5,w4],[w8,w7,w1,w0,w9,w2,w5,w4],[w8,w7,w1,w0,w9,w2,w5],[w185,w1,w0,w2,w3,w5,w4],[w7,w1,w0,w2,w3,w5,w31,w4],[w7,w1,w0,w2,w3,w31,w4],[w7,w1,w0,w2,w3,w5,w83],[w7,w1,w43,w0,w2,w3,w5,w4],[w7,w1,w43,w0,w2,w3,w5],[w17,w7,w1,w2,w3,w5,w4,w6],[w17,w7,w1,w2,w3,w4,w6],[w17,w7,w1,w0,w19,w3,w5,w4],[w8,w17,w7,w1,w0,w2,w5,w4],[w8,w17,w7,w1,w0,w2,w5],[w14,w7,w0,w2,w3,w5,w4,w20],[w14,w7,w0,w2,w3,w5,w20],[w7,w1,w0,w2,w3,w4,w20,w6],[w7,w1,w13,w0,w2,w3,w5,w20],[w18,w7,w1,w0,w2,w3,w5,w20],[w8,w7,w1,w0,w2,w5,w4,w20],[w8,w7,w1,w0,w2,w5,w20],[w7,w1,w0,w2,w3,w4,w11,w6],[w24,w7,w1,w0,w2,w3,w4,w11],[w7,w1,w13,w0,w2,w3,w5,w11],[w18,w7,w1,w0,w2,w3,w5,w11],[w54,w7,w1,w0,w2,w3,w5,w4],[w7,w1,w0,w19,w3,w5,w11],[w8,w7,w1,w0,w2,w5,w11],[w34,w7,w1,w0,w2,w5,w4],[w14,w7,w1,w0,w2,w3,w4,w6],[w24,w14,w7,w1,w0,w2,w3,w4],[w14,w7,w1,w13,w0,w2,w3,w5],[w18,w14,w7,w1,w0,w2,w3,w5],[w14,w7,w1,w0,w19,w3,w5],[w8,w14,w7,w1,w0,w2,w5],[w7,w1,w0,w141,w2,w3,w5],[w14,w7,w1,w0,w2,w3,w5,w6],[w22,w14,w7,w1,w0,w2,w3,w5],[w60,w1,w0,w2,w3,w5,w4,w6],[w60,w1,w0,w2,w3,w5,w4],[w26,w7,w1,w0,w2,w3,w5,w4],[w7,w1,w13,w2,w3,w5,w4,w6],[w7,w1,w13,w2,w3,w5,w6],[w18,w7,w1,w2,w3,w5,w4,w6],[w18,w7,w1,w2,w3,w5,w6],[w8,w7,w1,w0,w2,w5,w4,w6],[w8,w7,w1,w0,w2,w5,w6],[w15,w7,w1,w0,w2,w5,w4,w6],[w15,w7,w1,w0,w2,w5,w4],[w1,w0,w2,w3,w4,w6,w32],[w60,w1,w0,w2,w3,w4,w6],[w26,w7,w1,w0,w2,w3,w4,w6],[w7,w1,w13,w2,w3,w4,w6],[w18,w7,w1,w2,w3,w4,w6],[w7,w1,w0,w19,w3,w4,w6],[w7,w1,w0,w23,w3,w4,w6],[w8,w7,w1,w0,w2,w4,w6],[w15,w7,w1,w0,w2,w4,w6],[w182,w1,w0,w2,w3,w5,w4],[w7,w1,w65,w0,w2,w3,w5,w4],[w22,w18,w7,w1,w2,w3,w5,w4],[w22,w18,w7,w1,w2,w3,w5],[w22,w8,w7,w1,w0,w2,w5,w4],[w22,w8,w7,w1,w0,w2,w5],[w8,w24,w7,w1,w0,w2,w4],[w7,w1,w0,w10,w2,w3,w5,w4],[w7,w0,w10,w2,w3,w5,w4],[w7,w1,w13,w2,w3,w5,w32],[w7,w1,w13,w0,w19,w3,w5,w4],[w7,w1,w13,w0,w19,w3,w5],[w8,w7,w1,w13,w0,w2,w5,w4],[w8,w7,w1,w13,w0,w2,w5],[w7,w1,w0,w10,w2,w3,w5],[w7,w0,w10,w2,w3,w5],[w7,w1,w0,w19,w3,w5,w32],[w8,w7,w1,w0,w2,w5,w32],[w68,w7,w1,w0,w2,w5,w4],[w7,w1,w0,w2,w74,w5,w4],[w29,w18,w7,w1,w2,w3,w5],[w29,w7,w1,w0,w19,w3,w5],[w29,w8,w7,w1,w0,w2,w5],[w18,w89,w1,w0,w2,w3,w5,w4],[w7,w1,w33,w0,w2,w3,w5,w4],[w18,w7,w1,w0,w19,w3,w5,w4],[w18,w7,w1,w0,w19,w3,w5],[w8,w18,w7,w1,w0,w2,w5,w4],[w8,w18,w7,w1,w0,w2,w5],[w18,w89,w1,w0,w2,w3,w5],[w18,w7,w1,w33,w0,w2,w3,w5],[w7,w1,w33,w0,w2,w3,w5],[w8,w7,w1,w0,w19,w5,w4],[w8,w7,w1,w0,w19,w5],[w8,w7,w1,w63,w0,w2,w5,w4],[w8,w7,w1,w0,w70,w2,w5,w4],[w8,w7,w1,w101,w0,w2,w5,w4],[w37,w8,w7,w1,w0,w5,w4],[w8,w7,w1,w0,w70,w2,w5],[w8,w7,w1,w101,w0,w2,w5],[w37,w8,w7,w1,w0,w5],[w17,w0,w9,w2,w3,w5,w4],[w0,w9,w2,w3,w5,w4,w20],[w0,w9,w2,w3,w5,w4,w11],[w1,w0,w9,w2,w3,w4,w6],[w1,w9,w2,w3,w5,w4,w6],[w1,w9,w2,w3,w4,w6],[w22,w1,w9,w2,w3,w5,w4],[w24,w1,w0,w9,w2,w3,w4],[w1,w13,w0,w9,w2,w3,w5,w4],[w29,w1,w0,w9,w2,w3,w5,w4],[w1,w0,w38,w9,w3,w5,w4],[w64,w1,w0,w9,w3,w5,w4],[w1,w0,w2,w3,w5,w4,w51],[w48,w1,w0,w2,w3,w5,w4],[w1,w0,w21,w9,w2,w3,w5,w4],[w1,w0,w21,w2,w3,w5,w4],[w1,w0,w2,w3,w5,w4,w265],[w58,w1,w0,w9,w2,w3,w5,w4],[w58,w1,w0,w2,w3,w5,w4],[w50,w1,w0,w2,w3,w5,w4],[w1,w0,w9,w19,w3,w5,w4],[w16,w1,w0,w9,w3,w5,w4],[w8,w1,w0,w9,w2,w5,w4],[w17,w1,w0,w2,w3,w5,w31,w4],[w17,w1,w0,w2,w3,w31,w4],[w1,w0,w2,w3,w5,w31,w4],[w1,w0,w2,w3,w31,w4],[w146,w1,w0,w2,w3,w5,w4],[w17,w1,w128,w0,w2,w3,w4],[w82,w1,w0,w2,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 888) (nx := stop_x_6) (decHints stop_P 4266 [4688247991616926178,4297843756003626506,9437450945104669237,15857439337400439210,802919526432838364,1221138810634093835,2301603297766978596,4225382446171988483,11790674116410959414,8205298019476640673,12871289951775369783,2368976009418600360,5545095825648235778,4766005851838317023,8522379807533707,14628075273756753020,8643107149184990140,8573251739526886384,17483580955002769357,10527110412388764775,4579213695350452767,11160195446466161321,9151491576436600266,2160173499670243527,4755255697810500264,2616485893347728554,18054711630521095920,13460005436796266836,12820374551939226867,12949293657979134422,1154065271852624375,1809875009944669956,17349851422535244639,18352515216423512967,8133282252840886199,16942561503138348732,1058394775726399746,14961523174281252530,4268263711940783799,1291327968184067637,4916588585779470338,1491997916664316757,153381562747952961,1120168220473341243,1156007514070821795,1419673889810682082,6780910310432052561,3261648723281668971,16967626012973906511,16497562124016986948,4438569077672516413,789330128499599567,2117766974126325533,8138355534755586518,12919544148581955343,2158548805913349684,13522053166947536792,410269431956354747,4612533763437363713,10034022169893150944,288826329510654432,2345300120295127188,121315921934451424,628445670831939342,14492006956721451806,2386912201641312992,12987066671602720907,17428965883499527731,1150984111676055500,3527127888943844867,3835724730473810720,3094011633789427742,3821917827136786944,9259436619575643904,5340689268490645552,2158224568880324403,4270603220157330298,17935899926002897375,4734159966044707357,2158142707935867316,2106135540328690681,3967440588245245238,15398802312640314126,158663052728941873,11664177315473597564,10027466559717433929,8906246459693875426,10088671724095726203,12748830860782799648,2308940000794038784,12978174950275481870,3754836029796744001,8878594939336111540,13236991329392352014,5430034345466711873,8880710568404520539,540162732603192950,11664107126338738426,16081687823744958652,4759024880609417600,11664104142702424715,2806739544529046319,1919677079393141280,14164787761970543284,16835849902558057541,1007315689107203312,5063377815018445224,18228799667855676566,4950664883243614431,15310914735257146557,17634324504246160971,11664246197728290573,13023077945427571774,7224253319903331531,7225539919803205171,11664194685346137700,5063777661774585724,17652421848420168804,2308951650665958284,15007962637711855362,5413520674246365700,1336173947050308235,5441548712780839681,6104184771074283691,11046187464444427067,13159378332516552523,12817098627840340833,3796693775122560181,3765936471890217755,1971287685799653195,5423670473424942515,17635127796532821135,2158557445050026952,1157893800940489626,16252084817152262160,7719172055145623889,832122494713397867,1157560472874633547,2241136793422547723,4950020637448782275,4770547118714659330,5422861790501432428,1009339356806190250,8945449629458825284,43661571072692875,4074933763991421215,1293061244916052447,17350994906022021903,1081459860112988957,144373701948265265,2159111188200364560,7732980460029018619,1530971045779996961,1959067905587614750,17704806004136134067,13526239872345422621,13194195502563537729,2259624817469809521,12652896087782569402,2158559712790703347,8536025928633120667,1592606546040970102,15812678280664522225,1953264051715927478,16073742576812170806,12745580240229525361,3547332038908148215,1339804619200216673,2157341942740688370,14607063330988101676,16098992182661304593,16075230626670777281,12031969900778407105,82043588595163394,16126451404186188318,11659273854627259841,16068962949672074442,8974800984998344641,9260211023815575498,17306240385008283696,703088245551881245,17526534063555360014,13969947018453892125,2160067627546959677,12443340354922830588,7759080571737711887,4827313291856517649,10344784427948694698,2188203084752916929,4299561310420301596,6170459121902369564,17680586280030668661,16102917302924966157,12948345624744489425,16546535755789236867,12277271810997462945,6533810325742247375,14038247652253326789,17846193479661707181,1005377899544140705,14723144578258187145,14823366162836868189,14068152307445095292,8799462816707637692,15861101156353417695,17424954016735763955,1984132447387748621,14828799373419420620,9726195325660445901,3576721748520509722,13969948858912844385,7686396480263875134,1157445858054124394,2306139886178074640,2490209407866180320,4076110653930094608,4083372887352070623,2157243110793794015,4734180478594388333,2157473927490486708,2158036877494302557,6582914890421547853,4219650420562257715,3869497471460762483,17848676567986933339,13038043744278630362,18348191940347854239,5551304324765135686,2159685722006626336,16084864532479194508,15122815771218937809,15122856664204052489,2160234542794923786,13312280670944616604,15933169035034966206,18239014243267392232,16087667384470487264,4270450403780538593,12345409726620598500,2161042685879370207,9531933861609007902,17936579912835590984,4268097742633164061,16958320045673113221,1963214917503323528,1966926375164985780,2170158110753160539,16084073027574075615,12675677967328686817,16083363573289131582,16365294619398715345,3869491144127036337,9574737873966182879,2164189321634112286,12950165967094985183,18303528333576627027,986816006747971328,16942033722295580686,13971044020840557451,5423542607164851265,5456190852014404779,16275845520394962107,4957420031895473654,7234185401174017228,4748558050102917956,5062351947221054491,5423542375138136902,4446288985107665834,217021623042311171,3692393916783658030,16148575533324846662,5354217977107324400,5207485303601967168,14176130154526678044,724499995512293441,3797461435325137899,17531602293168519966,16375338116130508317,1129068287373607424,1115802132144846522,18429256350397302963,4304911265653972900,16212412495522249540,12951474977010219076,13455154021264999754,6608587929339778116,1006249626832288571,4842972362061359914,14852295705373947124,16099239688910643423,1008773193443180001,4273711213447082810,13133704923866849099,13041139411274394555,18108971520883968847,17428684292315151133,81934597588128272,2159113942965698830,4393193275403631631,14811085366598550287,3919068132043460625,7862705239919472816,7236075268925214157,16457919147828077668,2159226560844154032,7236075606039807006,5063842394252665956,5424136352648545862,7443171116578589469,13237382084896614174,13503394629569223489,1960650096108586011,7917855009058210228,1964048667353815995,17517652563812858676,16626088394890866205,7395156258919791538,15521425688352484255,4403947254451141873,10240612577683840503,2188999434022412767,5433385432129052895,13167238563564964637,3703707178225775473,7125621624219558685,10369029838872130491,16653780419764707793,17294369984430083589,17765844490661661,2307234850151281425,5845707648323678738,1653347871627087381,8898864346536476898,17357502032648925663,16122638154646658845,2161430815007702257,16069128102238613759,207152359463055874,3311556258382453652,207025042788376416,5628931099043311097,8794957917642042864,15000917991950648031,17299135341340263135,2390832040557574669,2268824862954332383,2936362522531409392,14551657063162704012,1635223494290710808,5846259536588247775,8155439968695386389,13165906414956260849,1878809645516140026,2476731240499253185,1536028613208306316,12767125372405971726,1359966799012769313,15072975873826824476,2590097055453192721,17428803185073137961,3312610937529994283,3313155458561079777,2512752867328872706,3310482373994491377,11592056503814672706,17663926531231113112,2512892193614723393,11592119764922315031,3312574407641796088,3312029295313910674,2333196595520266146,17428686468693429792,2512765029008625964,3312324008432204572,2306373575396950242,6129648540759154720,17450869642034526225,1382035090577763825,16069582539608743803,1005730841575603953,3665810064423327846,2261139065214576563,206899608655827331,4258454650211131795,5993711563745130169,3310536250093560171,13049638980066652531,17357296145314010806,2512760212518027309,10605399747505598736,11651707198503071217,3665817375499948258,6554905356442620252,1274846516884871955,3547452230357492288,10930819179615490401,17522934093520776697,17654918860775603442,3311890510101353005,16275732173767709075,16090602183303646500,2314935203458315778,17447753858460095199,1454083370741908013,7157261811029326677,16083530682659353142,3311908102935016514,8133438314868039540,1519195677459879100,1590081913001546673,3264267593643529239,16104922821315276281,2385274887937585954,4916588581484503115,17640390503637074773,16105204271469893661,5423142797545902130,12948378003990093598,5553502540707221779,2512746019129843473,13565650954927939092,12365390244388023798,16112385134869475817,4818740247096366370,4818668625938791262,16081678447880614981,15253941363636303232,16070301366298530738,9908175562550931794,3312414572521053966,17985142158595907536,16096478578847224109,17706878005301607714,5062854526791303981,2679072922211200500,7229085971723247496,13209866282686829279,4417782696300033975,16086081128929489375,5425497508856852754,17952157154164740831,8539719836683461165,12635811633561788347,17602392670665387509,1091329059069088813,13835630635089228023,3472416603706957304,2308185926786810400,9895216741431938048,630625035855670771,6031772916800160258,3905245067567036731,16159392516920965046,10557010106348599488,14018624556137392050,2451519516736751624,16105968677883817456,17981053828163673938,3311032129933547053,16093100841332765494,16106611657876125282,12745224191866943842,1946690568298104067,1011729777164497376,217022739197248002,2314863827256828639,15433259268662233280,361326872549520592,1081462052170498819,3675207973336178435,25486126248671]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w17,w1,w0,w2,w3,w5,w4,w83],[w1,w0,w2,w3,w5,w4,w83],[w270,w1,w0,w2,w3,w5,w4],[w17,w1,w43,w0,w2,w3,w5,w4],[w1,w43,w0,w2,w3,w5,w4],[w17,w1,w0,w2,w3,w5,w4,w6],[w17,w1,w0,w2,w3,w4,w6],[w17,w1,w2,w3,w5,w4,w6],[w17,w1,w2,w3,w4,w6],[w22,w17,w1,w2,w3,w5,w4],[w24,w17,w1,w0,w2,w3,w4],[w17,w1,w0,w2,w3,w5,w4,w32],[w18,w17,w1,w0,w2,w3,w5,w4],[w17,w1,w0,w19,w3,w5,w4],[w16,w17,w1,w0,w3,w5,w4],[w8,w17,w1,w0,w2,w5,w4],[w14,w0,w2,w3,w5,w4,w20],[w1,w0,w2,w3,w4,w20,w6],[w1,w13,w0,w2,w3,w5,w4,w20],[w1,w0,w2,w3,w5,w4,w20,w32],[w29,w1,w0,w2,w3,w5,w4,w20],[w18,w1,w0,w2,w3,w5,w4,w20],[w16,w1,w0,w3,w5,w4,w20],[w8,w1,w0,w2,w5,w4,w20],[w14,w0,w2,w3,w5,w4,w11],[w1,w0,w2,w3,w5,w4,w11,w6],[w1,w0,w2,w3,w4,w11,w6],[w22,w1,w0,w2,w3,w5,w4,w11],[w24,w1,w0,w2,w3,w4,w11],[w1,w13,w0,w2,w3,w5,w4,w11],[w1,w13,w0,w2,w3,w5,w11],[w29,w1,w0,w2,w3,w5,w11],[w18,w1,w0,w2,w3,w5,w4,w11],[w1,w41,w0,w2,w3,w5,w4,w11],[w1,w41,w0,w2,w3,w5,w4],[w54,w1,w0,w2,w3,w5,w4,w11],[w54,w1,w0,w2,w3,w5,w4],[w1,w0,w19,w3,w5,w4,w11],[w16,w1,w0,w3,w5,w4,w11],[w16,w1,w0,w3,w5,w11],[w1,w0,w66,w3,w5,w4,w11],[w85,w1,w0,w3,w5,w4,w11],[w8,w1,w0,w2,w5,w4,w11],[w8,w1,w0,w2,w5,w11],[w34,w1,w0,w2,w5,w4,w11],[w34,w1,w0,w2,w5,w4],[w25,w1,w0,w2,w3,w5,w4,w11],[w25,w1,w0,w2,w3,w4,w11],[w82,w14,w1,w0,w2,w3,w5,w4],[w1,w0,w141,w2,w3,w5,w4],[w50,w14,w1,w0,w2,w3,w5,w4],[w326,w1,w0,w2,w3,w5,w4],[w14,w1,w0,w2,w3,w5,w4,w6],[w14,w1,w0,w2,w3,w4,w6],[w22,w14,w1,w0,w2,w3,w5,w4],[w24,w14,w1,w0,w2,w3,w4],[w14,w1,w13,w0,w2,w3,w5,w4],[w14,w1,w13,w0,w2,w3,w5],[w29,w14,w1,w0,w2,w3,w5],[w18,w14,w1,w0,w2,w3,w5,w4],[w14,w1,w0,w19,w3,w5,w4],[w16,w14,w1,w0,w3,w5,w4],[w16,w14,w1,w0,w3,w5],[w8,w14,w1,w0,w2,w5,w4],[w8,w14,w1,w0,w2,w5],[w26,w1,w0,w2,w3,w5,w4,w6],[w26,w1,w0,w2,w3,w5,w4],[w22,w1,w0,w2,w3,w4,w6],[w1,w13,w0,w2,w3,w5,w4,w6],[w1,w13,w2,w3,w5,w4,w6],[w29,w1,w0,w2,w3,w5,w4,w6],[w18,w1,w2,w3,w5,w4,w6],[w16,w1,w0,w3,w5,w4,w6],[w35,w1,w0,w3,w5,w4,w6],[w8,w1,w0,w2,w5,w4,w6],[w15,w1,w0,w2,w5,w4,w6],[w15,w1,w0,w2,w5,w4],[w1,w0,w2,w3,w5,w30,w4,w6],[w1,w0,w2,w3,w4,w6,w51],[w26,w1,w0,w2,w3,w4,w6],[w1,w13,w0,w2,w3,w4,w6],[w1,w13,w2,w3,w4,w6],[w29,w1,w0,w2,w3,w4,w6],[w18,w1,w0,w2,w3,w4,w6],[w18,w1,w2,w3,w4,w6],[w1,w0,w19,w3,w4,w6],[w16,w1,w0,w3,w4,w6],[w1,w0,w23,w3,w4,w6],[w35,w1,w0,w3,w4,w6],[w8,w1,w0,w2,w4,w6],[w15,w1,w0,w2,w4,w6],[w1,w0,w2,w3,w30,w4,w6],[w1,w65,w0,w2,w3,w5,w4],[w22,w1,w13,w2,w3,w5,w4],[w22,w18,w1,w2,w3,w5,w4],[w22,w16,w1,w0,w3,w5,w4],[w22,w8,w1,w0,w2,w5,w4],[w1,w158,w0,w2,w3,w4],[w24,w1,w13,w0,w2,w3,w4],[w24,w1,w0,w2,w3,w4,w32],[w29,w24,w1,w0,w2,w3,w4],[w24,w18,w1,w0,w2,w3,w4],[w16,w24,w1,w0,w3,w4],[w8,w24,w1,w0,w2,w4],[w1,w13,w0,w10,w2,w3,w5,w4],[w1,w0,w10,w2,w3,w5,w4],[w13,w0,w10,w2,w3,w5,w4],[w0,w10,w2,w3,w5,w4],[w77,w13,w0,w2,w3,w5,w4],[w29,w1,w13,w2,w3,w5,w4],[w1,w13,w0,w2,w3,w5,w30,w4],[w1,w13,w0,w2,w3,w30,w4],[w18,w1,w13,w0,w2,w3,w5,w4],[w18,w1,w13,w0,w2,w3,w5],[w1,w13,w0,w2,w3,w5,w4,w32],[w1,w13,w0,w2,w3,w5,w32],[w1,w13,w2,w3,w5,w4,w32],[w1,w13,w0,w19,w3,w5,w4],[w16,w1,w13,w0,w3,w5,w4],[w8,w1,w13,w0,w2,w5,w4],[w99,w1,w0,w2,w3,w5,w4],[w29,w1,w0,w2,w3,w5,w32],[w18,w1,w2,w3,w5,w4,w32],[w1,w0,w19,w3,w5,w4,w32],[w16,w1,w0,w3,w5,w4,w32],[w1,w0,w192,w3,w5,w4,w32],[w284,w1,w0,w3,w5,w4,w32],[w8,w1,w0,w2,w5,w4,w32],[w68,w1,w0,w2,w5,w4,w32],[w68,w1,w0,w2,w5,w4],[w84,w1,w0,w2,w3,w4,w32],[w1,w119,w0,w2,w3,w5,w4],[w29,w1,w0,w361,w3,w5,w4],[w29,w1,w0,w256,w3,w5,w4],[w29,w1,w0,w2,w74,w5,w4],[w1,w0,w2,w74,w5,w4],[w29,w1,w0,w2,w3,w5,w44,w4],[w29,w1,w0,w2,w3,w44,w4],[w29,w18,w1,w0,w2,w3,w5,w4],[w29,w18,w1,w0,w2,w3,w5],[w29,w18,w1,w2,w3,w5,w4],[w29,w1,w0,w19,w3,w5,w4],[w29,w16,w1,w0,w3,w5,w4],[w29,w8,w1,w0,w2,w5,w4],[w18,w1,w33,w0,w2,w3,w5,w4],[w1,w33,w0,w2,w3,w5,w4],[w18,w1,w0,w19,w3,w5,w4],[w16,w18,w1,w0,w3,w5,w4],[w8,w18,w1,w0,w2,w5,w4],[w8,w1,w0,w19,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 888) (nx := stop_x_6) (decHints stop_P 5815 [17297027504215880159,248506363526962992,17632175605593338335,17366177054682203949,4923652958469449517,8386619173320766523,6124960618316608992,17505666581236052736,16086862491479564352,9740707516772120658,76615014153335026,3198364110074131381,12046558850052915634,969082916401017567,589407995103227376,253009892748657375,16084766598155504654,217022739196740738,13844638593462858463,218433378623545096,17524075159697850115,9430318233555593261,13237576908557967160,16133633227709006343,16110106120988535410,8873071117659511426,13970403736044733151,3483543453814431224,176449583846536967,10556968277911302879,14018624556137392050,10644836035463084088,16113741888352060127,11592038472760262802,10583382218430352891,1005351711052717874,684346130092449722,3819625063316849182,17548614353588068832,16180310361587603757,3310198710184501280,9886247809641738327,17514249717639884275,17295142503518013847,1052353036637300013,10749518070834485653,4644019724505984505,7506930596821085684,9842195733512990201,13275354449367695583,9428453549661949571,3313333070835975950,9806638715808090150,16116181811884199817,9913231788706664322,3313403439124504424,4417782690021040073,5971592149185481547,11974500087792741882,4906440852382769887,4416710849644954335,10583397749112364814,9884827867820928498,2861955448036758239,17503571939363578443,16077454504661874989,11736115076102222242,1018954979618729459,16078514022619487729,13093465649666993810,2310917954908859893,5932692764127222574,3869342144237511391,13097040298787075506,16081407448130326048,7651037448484802450,17823941507483115597,8456685477355983448,733508406329171803,11736134734008422916,17959049348976711111,16072948588815679261,6386912778437652898,13230938124177321464,10643634587069433243,13194239979954877499,13094070212215306161,16085219531809993909,8888885403918382242,7452814700064929199,15543078224438057851,11025620352074494387,3314546930740737209,1008138772341251851,4806149250555528410,14142343927023329054,12618507998521343815,12889061009224109964,10503937143165627893,12889156404097769308,17924345221321880825,17577805308261015325,10158482429244395151,10347489832796660447,16126033449791252734,16139544202373365170,3183466330889130178,15633052998475616034,16092983107789913487,16076861306687739586,3310408026685307074,8319765409029087148,3314244551618380511,17344997975765295852,3394920206460508973,10097865169749216028,15195091395275719691,3878407992737919235,2797543684678255863,3310672998548624095,3310720968030321554,1157615517210697483,6688654400211249531,1043669481671907417,13094132341582779103,206921976120310583,17514258989727042859,17501796422628199213,3738796905740133901,15158603913784255199,796561904225083172,5590952807598366943,17994613647141352159,18001695900440489517,12889226464583450157,1004612585359486453,16347941500591595514,16071371122598874617,5027640395132316642,2751433620733270798,1005627353300148801,5423447433401261851,17586920289417768436,4769063858866220589,3311505618838236658,17500883675556012011,12695070789644187313,1318746355945975282,3311257190711407327,16100137716169963599,14988628400335030258,3481347580728893188,2315413995675123760,4611900283259056144,716880724718646064,16070200315739299616,12623013697798664706,16099189089373446059,16213293953463483890,12745505885805417392,17371244749375279360,16117093799903177773,207061130293985266,16089406820012723868,5256509189166961602,17624208878915680948,13023020605754786944,14144028834033591371,3312759580338091189,5328871841080495056,17603211044879812623,4912914803105680429,5980765870912238303,12827341651920048884,5315475557067307851,3408763745366262940,9291745564118017477,9293601108957987551,16825722540169073967,3398860887212946416,16094789710196478437,4917699882004747474,5978901193330193119,16844311289000117551,16437744675067014640,17622072941232387216,4941769165829852973,4464363847985749065,10900475390340423488,16090055542184998036,17674733375690491312,17632918212327440685,16103796894824548851,17500782013365222866,13501859802565702731,5315475557175282612,4465041814479127708,12759506414871018368,12987612464798086324,18069250141129465668,2246720361534057773,17625681832736060127,279025818305564733,11478509644566262882,12746265241174794049,279112745737630905,279112794899347898,15326285800916105660,4416691193029668339,5439008369916332861,17992921608151079803,3312320270221428749,16103567344672104331,13615190108242051026,4917998935827134903,18231661320975712479,17311267097359409109,13005063378883843039,11190208446818495985,3313737690023781451,17602023234472173326,279019427394281261,16089054370460890211,5433421710409810195,7473290818140665462,4416691252359808027,4951625016421010294,9062051105478239412,7130006644543321979,6633359935058377575,11284272714374754530,12829366921342026719,3324794567604957360,2356730334457107167,17635583747950687268,4955313032537603885,14142714462374480324,8926202580909202505,1306628691543213252,16070166248089195487,5410815327439025427,5417290168070877712,1590636745682588639,13165906278333095954,15704325764382593508,16114229062868676084,1009374423687232275,30518045549023291,12913141608469237794,7791761915302425476,2940449094453275936,16136672210671440863,16090144318852415251,17739098739004985250,9822423552389889521,16069145002699355957,10101471568560964131,2584920011054309273,7079083723714608627,2584920011054309154,2584927913891583991,8867019372856753657,12745136634146840334,13465520854463036919,5407569778209603056,3737727372484665104,3692373952859999778,12923225370351678175,16078425911608883127,4463605421587690547,9456979670549651299,1431868360790455263,12980463926011682596,10019940946183142900,2653267909605602271,2307164077768657697,13033297334403675103,12745058362623378612,3737719056315399672,233621017483951604,13308382687207371743,17364126119245259956,17358209093309566539,17631771619818030119,16070037493711327805,802363378833166659,17457042193657409869,13453571994281063485,4275242519999757140,16111385633855170902,1102143493774817843,13349863316747760824,17316142590541386676,13313816927500802544,16112001173200532667,5272358316030603682,13489370926239196127,357104124426056884,11264696689099754315,17364131224897690699,17364137504260815260,17365615850937061276,6641452604597268729,5713855431906300895,13385741225395811504,17978644044800129427,5735351247928531328,16110006978522092000,355871881391214899,16090064310922255209,16088066762745968451,13021678747264528754,16090036948380113771,4950497087346488226,13561428657716339679,4890710923330581684,4890710222608577716,8884224699883309301,15326832842403302171,14646796345721879235,14790911533940751866,12889103653105956794,13552421218803381203,5439023477240937156,15326827829413056283,3312314735414990003,17334600897644022602,4467311205948328205,8904529022297563090,17375459936875293868,13710047509366987309,12949258640605593079,15141256053904532307,14000334387809398858,4465231429841287976,72354470784647701,76562439222657281,2683568209557397520,17439837865002336273,4063951042773975056,4464566823085691871,7124559636712382309,16073907643359367678,16077981880179094962,11906938050004846931,15604270256429789455,1097844628791836152,12753441939994517307,13915841460001723359,9448289299832616785,1226736053280652787,1302086890805137781,13164392210300342817,16219219254953356054,1013982677337290416,9351011172508507674,17420963237658341605,16123218668633929277,12889124943096142466,4465815107747790327,18110063779291428613,13555656472706487869,15842392143265135549,13940700522777118085,13271529008646963585,17372949683061272049,2041220603191616573,13481171126938463006,8651761306071406353,8194047795501947678,15072970912514832155,6583605344658555615,13091766141288231647,6043649673352527348,12854363868405753266,8506867431094317285,12849859747181738971,13193138389684329281,3310664892924237238,9170418532429098938,1689379709943919585,1270537462018567607,13147965808541328351,8480673263085359463,1259630716308052758,1564351504597680863,1585898152969559931,4989414103192636951,7455170813557554673,14200432302358425015,7367310335259932145,10487777503107617248,13164833250845092625,9301363770414463670,6562608418991288769,13958412240708114193,13874483391915487249,16084451418202759704,2505758344873898275,12334788466027917708,1008437840969863820,16078666773584666603,4467399168747241136,12744948617479184135,5133539185884872190,16070659722063475679,15947578264457848691,580404854589697520,4465446432169722629,3178961001756262551,1292734569878118144,17549810726903996211,4463877533178521405,9502357985285103368,10229414113646083539,16131114378890284424,7196714006138969266,3483543455055871447,4591206491022636807,8664352304378953205,4465551787580657539,4465558190952077448,18090743665747613864,18090744765261870000,10754030228066071472,148200831785812447,3460259857284772080,12808255324076082143,2585025701486865905,10655245405037541381,4465364376587669249,401910208678279225,5872941447706964510,5832407885912486257,1635276270914952977,123635660671091051,7740299184677360607,9889331597240688555,17983962996964162833,13048352272288950589,4464957391793138458,5827976436810768295,17671961846366875563,17658591246560488272,7774969912351482429,18065826240305296703,10655308887914166589,10655423336529394364,16092477151836894910,11808274470156025747,4463369200732880368,10746397588834213641,10921763356716466911,13362811185027479965,12819387755547320218,4466084857025871354,10439113432125909801,11329435926039113303,11333939545939349727,16094244352304845023,9409109657612695203,14448049539208715292,16509101737506708609,17904691377218526336,9430413195096330541,3314328405181972991,16105503382147620684,8349653394989701411,4465532326010149760,6670921184889543832,13555795274726383374,15851278689972665853,2034251105478491167,9430281583276426168,17972625390820732407,4463376890316033069,17369945518554305815,1410716413271725885,16504582066988225503,13189932761856954821,868625003801993078,18132582239015321823,9481167248642001469,17422268693232076828,14419431471767362573,9380419134797004273,17779575496289476481,16130501856725031693,9400102115034921763,1737127077261053361,12808482992324252639,13897945628895196861,1241617983377682705,16102441731321985083,4268839786912379315,4465053341523894135,4465235327911714651,6742502144208756107,9060599412832109279,16095227548958646109,15664609522976947235,16102580728330927605,4464124822535667315,1034694583970422601,9961396916913323511,16878925944560696823,2003042033580225503,12760798599331484639,13492212165047711157,6614780110299193207,9430284881811238670,17901665297597279737,1760874735114120237,4465066905073827313,16074917031451025399,15806013974809088163,1277401577966927287,12961301719737950123,16118996549083554077,17375977179004740754,13131916792213535789,922325061689663243,16078166369957925855,15178220472970058067,9654378352099463671,16096364950323993733,3724973554261163171,12961091712875715532,7161212430804974789,1279551001392362463,2450570822602317852,1202991159921848656,17848262163366093076,1085913830604680253,5493811261989717003,238694344869207808,6646736394053026334,14114070196074438912,13165906136850190614,12684603714837429754,9608853958240221315,16734043861094546311,5561374696470304881,14114146371689853919,5412050337309377015,6582938457439650783,1991142656534603638,16132507337732070212,13218684890719843730,17709243743215107573,5931942211585805373,3692373820249879090,16393917649037307360,17298873384030715378,13564262275274039472,16159828031129453058,14717183109635264640,80435731856438016,14717184054758871614,6900604981396311568,3518401388236771665,16073611916851877297,13267043759152892275,1178588534916075533,5998226062319681807,17546902877828411616,2368985698832235837,1663262086095229919,13165907183713455619,13267135920754893050,15814521133341445565,10462670660589176549,15195071672934438808,13292501010144812956,13978533394427142029,16554078972906536375,17850513961650987510,8871658689153147693,3737842543069418207,16130836074515873272,3347814853778469075,15221592670335193307,593906445056818674,16162750756864448653,10177558452163347664,15267006792559022925,293823925470491865,4464566824582640130,15267110643891953432,3835725191610348890,16073950504591041382,4467240838841105619,15195178394131357693,16419842973388275748,13564274794068590066,9502425055474105840,7943769225839971842,4463973107498888696,206899543522883726,4463120215596616970,9502442647780056885,847767174708977411,13708382100322444255,16420087124160472031,13903473233583398718,3313540121414988767,9457345864357043972,13903561194494817247,17572904175160737272,16085437160524865416,4466713070555577331,1013296584298722271,9286507426056368205,5615994091158384768,9601094073601622032,16083199016627897311,16150436236798165508,16162082073783290354,17502077769113416512,672126039907893325,1009937573210816799,16069041261738644447,16204864014786691332,9007899656583513008,16072796281688158333,5618346423053452548,649889677941094512,1717051186288197696,11551156396260750303,15095504238239829488,16083199481288396295,2160607277353319139,4075065730868174636,1237942361661441247,17369822741490762975,135445611369464141,5786549700465147376,5617133661693199327,424547887704235809,4465569581435320654,16070864343306992015,6031363632380375522,4268128552001169083,4465557464484763862,5384291778958429639,10439212604081437364,9600359054240206333,16109327349154614984,16081841864725535475,1025560380635892531,4466255675027064152,9517478119464822936,1504010195774610280,17632498628384869878,5476163815385013821,16347810658509849823,6587565271471570419,6619233657116230879,16133932359161798491,4464689971512343891,16113965178391158748,76580105501930260,2451280043860800437,16088067169319981572,17635820025593852353,13241115867311214925,3534767916341874180,13164603631107841555,572260678354670662,12325860606957865236,16089870653961539060,14359240033137085204,16089985172496493377,13929057624726292160,10359368880497136820,4952635438346072292,5409267665619966791,1280225944562385121,4715657048349164603,14143192552422301457,2167372802705110289,4745411582294584132,13768876119546742801,4921109769760223046,351013855691923275,13494038343016320589,12991371213657656244,5409187207165789878,12326758330505707745,8508428129790074289,7428254821877114038,3310449954610486113,4921049794418013817,8148350789578331723,4933155116755584223,1491272099867553207,4914280350077551793,1388376976675626776,3311236451549655315,6031363346715134954,17456271336819275363,16073995721075845181,337852495586177572,13887746711322908686,16443560195562668481,16748725607796225,3624820589737476211,16149419205186597952,8503037447335773360,370666545219640112,1009338700324162372,3919091025556222687,13028401299290634059,8084014522168458740,7083581948589736927,13277867921544537955,1009288195138270781,2072822269531507871,9225218118136410592,5616833376317603868,5423462170757365842,351032289430553312,46925115621613820,4083375273640235999,5620515283237545183,10655257096469237233,2399848113218203649,4463371106742301412,5170378096124157997,3599657348000645150,5457153592207873247,2971800369716654879,3600839967346279199,5425453126327471688,5457153619369690260,5423610400740744220,1139679296039175304,13525516254423829325,16088045340439569483,4464391333478267428,16461305299497901897,5618175474428613680,2168927284802482608,1085702848976497579,6031363342156774899,5617609613657454179,4463104824305191922,14114185840693600105,9389436796482174454,17452819729972475103,8958589795024450381,4275122945661991292,12949356065839625531,10655268965546940010,12333685874003864251,13129364185407950763,17431762159888212218,3809933936554908685,18138102038519885299,16107216098645726624,4465200142156165362,9948306707557113622,7532047036800955524,17957223369274406427,17633482306177966925,13502993162425029453,5700250201331988155,17969257294926557627,16107473657292332845,4465534397264556643,16088868735242526557,8553737910938891828,7450772820019602614,16090222571927875815,5437172184583202962,8522004516094098932,1503936694693361511,13478840985610744899,230]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w8,w16,w1,w0,w5,w4],[w8,w1,w63,w0,w2,w5,w4],[w8,w1,w0,w70,w2,w5,w4],[w8,w1,w101,w0,w2,w5,w4],[w37,w8,w1,w0,w5,w4],[w40,w8,w1,w0,w5,w4],[w53,w0,w9,w2,w3,w5,w20],[w53,w1,w9,w2,w3,w5,w6],[w53,w22,w1,w9,w2,w3,w5],[w53,w1,w0,w38,w9,w3,w5],[w53,w1,w0,w2,w3,w5,w51],[w53,w48,w1,w0,w2,w3,w5],[w53,w1,w0,w2,w3,w5,w31],[w53,w17,w1,w2,w3,w5,w6],[w53,w26,w1,w0,w2,w3,w5,w6],[w53,w26,w1,w0,w2,w3,w5],[w53,w15,w1,w0,w2,w5,w6],[w53,w15,w1,w0,w2,w5],[w53,w1,w65,w0,w2,w3,w5],[w7,w240,w0,w9,w2,w3,w5],[w7,w1,w0,w354,w2,w3,w5],[w7,w1,w159,w9,w2,w3,w5],[w17,w7,w1,w159,w2,w3,w5],[w225,w7,w1,w0,w159,w2,w3,w5],[w225,w7,w1,w0,w2,w3,w5],[w7,w1,w337,w0,w2,w3,w5],[w232,w7,w1,w9,w2,w3,w5],[w233,w7,w1,w0,w2,w3,w5],[w100,w7,w1,w9,w2,w3,w6],[w315,w7,w1,w0,w2,w3,w5],[w100,w7,w1,w0,w2,w3,w31],[w17,w100,w7,w1,w2,w3,w6],[w26,w100,w7,w1,w0,w2,w3,w6],[w15,w100,w7,w1,w0,w2,w6],[w7,w1,w0,w38,w61,w3,w5],[w69,w7,w1,w0,w38,w3,w5],[w7,w1,w0,w2,w3,w5,w197],[w7,w0,w9,w2,w3,w5,w31],[w17,w7,w9,w2,w3,w5,w6],[w17,w7,w0,w38,w9,w3,w5],[w229,w7,w0,w9,w2,w3,w5],[w7,w9,w2,w3,w5,w20,w6],[w22,w7,w9,w2,w3,w5,w20],[w7,w0,w38,w9,w3,w5,w20],[w64,w7,w0,w9,w3,w5,w20],[w7,w0,w142,w9,w2,w3,w20],[w48,w7,w0,w9,w2,w3,w20],[w7,w0,w143,w9,w2,w3,w5],[w1,w0,w115,w9,w2,w3,w5],[w26,w7,w0,w9,w2,w3,w5],[w22,w7,w1,w9,w2,w3,w6],[w48,w7,w1,w0,w2,w3,w6],[w15,w7,w1,w0,w9,w2,w5],[w26,w7,w9,w2,w3,w5,w6],[w7,w1,w38,w9,w3,w5,w6],[w64,w7,w1,w9,w3,w5,w6],[w7,w1,w142,w9,w2,w3,w6],[w48,w7,w1,w9,w2,w3,w6],[w7,w1,w9,w23,w3,w5,w6],[w35,w7,w1,w9,w3,w5,w6],[w15,w7,w1,w9,w2,w5,w6],[w22,w7,w1,w38,w9,w3,w5],[w22,w64,w7,w1,w9,w3,w5],[w89,w1,w0,w9,w2,w3,w5],[w7,w155,w0,w9,w2,w3,w5],[w48,w24,w7,w1,w0,w2,w3],[w7,w1,w0,w9,w39,w5],[w7,w1,w0,w38,w3,w5,w51],[w48,w7,w1,w0,w38,w3,w5],[w64,w7,w1,w0,w3,w5,w51],[w48,w64,w7,w1,w0,w3,w5],[w7,w1,w0,w9,w131,w2,w3,w5],[w1,w0,w9,w131,w2,w3,w5],[w7,w1,w0,w142,w2,w3,w51],[w48,w7,w1,w0,w2,w3,w51],[w110,w7,w1,w0,w9,w2,w5],[w313,w7,w1,w0,w2,w3,w5],[w26,w7,w0,w2,w3,w5,w51],[w7,w1,w0,w3,w42,w5,w51],[w52,w7,w1,w0,w3,w5,w51],[w7,w1,w0,w360,w3,w5,w51],[w285,w7,w1,w0,w3,w5,w51],[w7,w1,w0,w2,w367,w5,w51],[w110,w7,w1,w0,w2,w5,w51],[w110,w7,w1,w0,w2,w5],[w48,w214,w7,w1,w0,w2,w3],[w7,w318,w1,w0,w2,w3,w5],[w48,w7,w1,w0,w2,w3,w371,w5],[w48,w277,w7,w1,w0,w2,w3,w5],[w53,w48,w7,w1,w0,w2,w3,w5],[w48,w7,w1,w0,w3,w42,w5],[w48,w52,w7,w1,w0,w3,w5],[w321,w1,w0,w9,w2,w3,w5],[w7,w1,w0,w2,w3,w5,w31,w83],[w178,w7,w1,w0,w2,w3,w5,w31],[w178,w7,w1,w0,w2,w3,w5],[w7,w1,w0,w3,w42,w5,w31],[w52,w7,w1,w0,w3,w5,w31],[w7,w1,w0,w2,w3,w5,w31,w267],[w147,w7,w1,w0,w2,w3,w5,w31],[w17,w1,w242,w0,w2,w3,w5],[w17,w7,w1,w0,w23,w3,w5,w6],[w15,w17,w7,w1,w0,w2,w5,w6],[w15,w17,w7,w1,w0,w2,w5],[w17,w7,w1,w2,w3,w5,w6,w32],[w17,w60,w7,w1,w2,w3,w5,w6],[w17,w7,w1,w23,w3,w5,w6],[w35,w17,w7,w1,w3,w5,w6],[w15,w17,w7,w1,w2,w5,w6],[w17,w89,w1,w0,w2,w3,w5],[w7,w1,w41,w0,w2,w3,w5,w20],[w54,w7,w1,w0,w2,w3,w5,w20],[w34,w7,w1,w0,w2,w5,w20],[w7,w1,w0,w349,w2,w3,w5],[w60,w7,w1,w0,w2,w3,w5,w20],[w26,w7,w0,w2,w3,w5,w20,w6],[w26,w7,w0,w2,w3,w5,w20],[w22,w7,w1,w0,w2,w3,w20,w6],[w35,w7,w1,w0,w3,w5,w20,w6],[w15,w7,w1,w0,w2,w5,w20,w6],[w15,w7,w1,w0,w2,w5,w20],[w7,w182,w1,w0,w2,w3,w5,w20],[w7,w65,w0,w2,w3,w5,w20],[w110,w7,w1,w0,w2,w5,w20],[w7,w235,w1,w0,w2,w3,w5],[w235,w1,w0,w2,w3,w5],[w220,w7,w1,w0,w2,w3,w5],[w324,w105,w1,w0,w2,w3,w5],[w105,w1,w0,w249,w2,w3,w5],[w220,w105,w1,w0,w2,w3,w5],[w309,w105,w1,w0,w2,w3,w5],[w311,w7,w1,w0,w2,w3,w5],[w1,w0,w115,w116,w2,w3,w5],[w1,w0,w115,w2,w3,w6],[w7,w0,w143,w116,w2,w3,w5],[w26,w7,w1,w129,w0,w2,w3,w6],[w135,w7,w1,w0,w2,w3,w6],[w135,w7,w1,w0,w2,w3],[w15,w7,w1,w129,w0,w2,w6],[w26,w7,w1,w0,w2,w3,w5,w32],[w99,w7,w1,w0,w2,w3,w5,w6],[w7,w1,w0,w23,w3,w5,w32],[w15,w7,w1,w0,w2,w5,w32],[w68,w7,w1,w0,w2,w5,w6],[w26,w60,w7,w1,w0,w2,w3,w5],[w60,w7,w1,w0,w23,w3,w5],[w15,w60,w7,w1,w0,w2,w5],[w7,w1,w335,w0,w2,w3,w5],[w7,w1,w0,w23,w3,w5,w51],[w35,w7,w1,w0,w3,w5,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 888) (nx := stop_x_6) (decHints stop_P 3663 [8410431947451906935,13495896905179051995,2196555638710684430,5447435753268371275,5422901158772952027,9059170832310682591,13507225418923827163,5616524258888168974,7367103036971792323,10681964662558178679,13343595114949114127,1979080710712686439,16076473511062027547,3809877121446670515,9094138869610504061,17531937979744865131,4463602298789626847,8536631227427190555,4733766382368030135,17785645078394139060,5617309124753019725,16113947617441827588,13215667661126396739,1979090478529007089,16101129389875086350,8602787571867448852,13478840985932166774,1042150614948542139,3312695928145121211,4465041814305499081,8954246174491611056,16100735839893143031,2191622303774539284,8536405377211135607,7521257144561297255,16379019443562565111,17946768779605665654,17431139674236089645,17946774412481257360,5421761643805639741,5620233810161299687,2866471955516940210,8133875937839342204,3036155889563214114,1536029709791144609,135556262645606158,1306046099585106510,11607652226187714901,13347288644332689690,11736769218663960054,1555908051788169890,7016910667736396053,14926130793774321682,3547452230357484075,178903401254490465,3692393014728638990,631152667799540661,4076655834954740994,10525231225118213343,558556639825653983,13043022797591444604,1018130184636945331,11606798723976964475,1708347358545409815,8148725100429200881,3919088483765919153,1239024745076634385,1289772301287505507,2657148398384263543,3544679343601099232,2309823320951037473,8133875945892347936,2381880839683799842,99414797242684690,5315319096127522,10930842187022271970,2450556345844244704,2379097013940663040,159424047966650912,3315280486139498016,16290385252429455394,161568844279579441,230285074343469582,1419003464591089729,1019859565226759699,11529512089398377249,8872778328970436610,4274443941373287961,2535773026308207931,238726185780127936,5616984012406653472,18019244544461906052,16246811380595941793,12791596793886481058,6993645556060306099,11916830727790306529,17922671451729980248,13900948466773895878,13422098929414811319,9358283161851121342,12727348746372842657,3726066634723434664,2513042805530838582,16155294638072258576,1154031869887512866,1736324573832622638,16099184597947518485,2441103972266064708,8872789986630494558,2431700115723020281,16285546295140947281,1018115310540658611,17357438121756593697,2315169551657276118,1259901220610880000,16099121345344706955,4962753583272008772,7733130335899439389,12745629917589999979,2408907590853013014,1648908430214541586,13164627201902267897,2368930796485623302,2171070584175285522,16149943594923458611,2391747337586544675,2162308372146828062,3316539067887391137,1373058373512987138,9288816136164146,12837142509212737201,13166186745754949302,1373060985808566950,766423220190537310,2657652842569015314,17413749663758117739,1805408048962990381,8172645301451880121,10800002312807773153,2512745714596670289,4473958862195622160,16286509331961340363,1836098716911669778,2170377275422349870,13164609609718320633,10454863401420725782,4474060239546716385,13166582808821805333,1734310465343758742,1674799467848407310,11686261653237361515,1689379253874532113,1770969351920162654,16099121275691146929,4474394498679017812,7718633272896828696,1009371475189836305,1662705363831821282,9042513190433250,2387594865557103106,10930568485747693947,13168169866643635385,7402023188930936502,5616500960819208171,5619863632807262501,12992318374161738036,11293281408344116171,7776342840065674745,16099212316468931563,7741325382823678292,5617874762298251677,1921160509308623173,7751505929624490337,11319443281593717983,1536042695096931857,1635230328384708993,1805408063939612182,10457152584851211487,10860062227626778475,1635054654555033937,1806982616594452923,7716551693157133082,16252099188193931489,1061196126259145712,5616306555002402052,16943110580453171813,8168155029863469377,3326325051396529697,2168900439304646177,7053036599316623394,1270321491097647889,12326746209416962427,5350313741953327579,14573958732569593413,7740318458931457485,16698717858623370209,3906788283181872816,13144716308243244726,13355804403251772262,11055103172954135478,6995982921961453491,7726797720687581713,1831675395848608209,12784327466585006357,13407552411771777307,12761461553572285975,8893319611567291163,7016856209262514481,16578153066716572433,8508115607523255828,1689164770237198694,8452678232187999766,9817854922855138,1159134929394602242,16938060272179548417,5617115745575891808,17776759897332974229,7400321814036173751,8893319977641409294,11047868077210037070,3718061461938596661,12207884851920417638,4476895849135477154,16291514030673171793,6115669027327023025,5341339847080488458,2162646210835652098,16426085757751594500,16391791705717422005,1046723309819106182,3312742056723691142,16113379572696081158,5617223345393513314,16143748731968173749,144150510695370880,17906725732251533838,3573656846203707917,15119460493308886813,2240045694596488753,2240454173452529979,5616984446127628091,8598798073561407701,2202421706907162897,5619297026376974559,10990508085081376997,16120685411899115281,6115714631154041234,3559214823700396175,9952383119880843539,17673496274386387679,5620022703831090253,5800882750785336309,3467808959570653232,2452405713134889139,7449489843119196961,5412895437330079975,8603959656185311463,1017848847261516107,683142105309321237,17952934568782742026,5828242191737890381,12835296393921505141,144429826560889384,17402582821496303093,1991399569352088513,1710724745892519803,4007975963007772465,3544580825421386107,10019981476108920673,2306408236155228386,8536043619398393888,8867841728563426830,8896693257536778465,2640416308580164578,4848763819683618846,4691095125366022214,10488971365473471050,16824209187662403505,111182688312909344,1233988709008900321,17922006622216597012,13669907158862087757,13464311265735695197,14989124459787593664,1445115130316454104,6564754368643600910,12861179609790620017,2716076645857235480,2384293932138828305,13003111324904072267,5651813000875813,2307144904834072799,11826455045519746050,2368930653658719249,4620763871739699768,3683421351873889365,16078170778543400416,1536822165653816676,3316449085368776785,2368933949028205058,2441885481274761784,16174200828102390558,3604960936229920801,1373933478266098003,2982754122132382943,215611142952800736,8592364376100590162,7268631773873902355,16103502246478290456,8943055885272418916,18221125248234873163,1895753285330122317,6996853755761571505,1881962668414931297,1252388941670060411,1252395908312445355,4689110655640380179,8819419235677982193,293256342878119137,11887973716902675488,11648110416136376682,11754304932204429080,2147595159102479580,15827391900875204529,10024433442721184278,153197861515887690,14825933124783003813,1843855580453757213,10439732480894397372,2448288731037789035,1286647483465117921]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w15,w7,w1,w0,w2,w5,w51],[w110,w7,w1,w0,w2,w5,w6],[w7,w140,w1,w0,w2,w3,w5,w6],[w22,w26,w7,w1,w0,w2,w3,w6],[w26,w7,w1,w0,w23,w3,w5,w6],[w26,w7,w1,w0,w23,w3,w5],[w35,w26,w7,w1,w0,w3,w5,w6],[w35,w26,w7,w1,w0,w3,w5],[w15,w26,w7,w1,w0,w2,w5,w6],[w15,w26,w7,w1,w0,w2,w5],[w22,w26,w7,w1,w0,w2,w3,w5],[w7,w140,w1,w0,w2,w3,w5],[w22,w15,w7,w1,w0,w2,w5],[w22,w7,w1,w0,w23,w3,w6],[w22,w15,w7,w1,w0,w2,w6],[w15,w7,w1,w0,w23,w5,w6],[w15,w7,w1,w0,w23,w5],[w15,w35,w7,w1,w0,w5,w6],[w15,w35,w7,w1,w0,w5],[w109,w15,w7,w1,w0,w5,w6],[w108,w15,w7,w1,w0,w5,w6],[w109,w15,w7,w1,w0,w5],[w108,w15,w7,w1,w0,w5],[w310,w7,w1,w0,w2,w3,w5],[w7,w1,w65,w0,w3,w42,w5],[w52,w7,w1,w65,w0,w3,w5],[w224,w7,w1,w0,w2,w3,w5],[w89,w1,w243,w0,w2,w3,w5],[w224,w89,w1,w0,w2,w3,w5],[w89,w1,w0,w2,w3,w5,w32]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 888) (nx := stop_x_6) (decHints stop_P 773 [18019237561917729643,2139679389114229169,17411785947760521585,8913170811705206333,12786025102136806161,9293606936244509,18383939862391394210,1674768522506585677,15442277702142390497,10772918246724057334,11119133017852242776,1772689880798269710,16135286893182402041,17951905269491797604,1008367472377588749,1636907522512198375,16446567633061278088,12835019579228844255,17357232770336797175,7725462740497585741,5616841191839817579,13670167676892516294,16118928695039750509,17538388114677825347,12746330506506801329,76566352051324868,16116711814158567493,1374463287664442992,8580217190157783827,9318477197980409363,16226998689377386773,3320051309778506593,1991680765625165591,17370909693846360417,16578272596468422221,6994906155055997206,16581428219675631918,16651606491901556497,16076268984046021392,18398575680773234595,7739257969293857191,8554424190935657319,15829513573697153809,12787722315868396459,11608775684502723258,9156284174635482545,16099012363916401434,4465280124225221744,7268646917959481259,7743928898998940112,12930080181614719463,17860356291528406902,16099203626672044861,8576909737372799332,1037829018590766955,720125033731287837,16606432393849660957,6805456592089179767,4704592428815117825,4013520336941236448,7502493637803211643,10778100047145317766,6188958736746166421,76600784957080985,2468553143145945733,4767477050037217706,11821429728429457634,5207569712592435490,162738144832206659,2378485162085732369,10930766967738114596,12760018335349932292,6562829978425185974,235345681]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4)))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4)))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 630 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w27,w1,w12,w0,w2,w3,w5],[w1,w12,w0,w2,w3,w5,w4],[w7,w12,w0,w9,w2,w3,w5],[w125,w7,w12,w0,w2,w3,w5],[w7,w1,w79,w0,w2,w3,w5],[w7,w1,w12,w0,w61,w2,w3,w5],[w7,w1,w0,w61,w2,w3,w5],[w81,w7,w1,w0,w2,w3,w5],[w151,w7,w1,w12,w0,w2,w3,w5],[w151,w7,w1,w0,w2,w3,w5],[w7,w1,w12,w0,w2,w3,w5,w11],[w7,w1,w0,w2,w3,w5,w11],[w25,w7,w1,w0,w2,w3,w5],[w302,w7,w1,w12,w0,w2,w3,w5],[w7,w1,w12,w129,w0,w2,w3,w5],[w7,w1,w12,w0,w2,w3,w5,w6],[w22,w7,w1,w12,w0,w2,w3,w5],[w24,w7,w1,w12,w0,w2,w3,w5],[w27,w1,w0,w28,w2,w3,w5],[w1,w0,w28,w2,w3,w5,w4],[w7,w1,w0,w28,w9,w2,w3,w5],[w7,w1,w0,w28,w61,w2,w3,w5],[w177,w7,w1,w0,w2,w3,w5],[w7,w1,w0,w28,w2,w3,w5,w20],[w125,w7,w1,w0,w28,w2,w3,w5],[w7,w1,w0,w28,w2,w3,w5,w6],[w24,w7,w1,w0,w28,w2,w3,w5],[w7,w1,w0,w28,w2,w3,w5,w32],[w7,w1,w0,w2,w3,w5,w32],[w84,w7,w1,w0,w2,w3,w5],[w296,w7,w1,w0,w28,w2,w3,w5],[w27,w7,w1,w106,w0,w2,w3,w5],[w7,w1,w106,w0,w2,w3,w5],[w27,w7,w1,w0,w2,w3,w5,w44],[w7,w1,w0,w2,w3,w5,w44],[w29,w7,w1,w0,w2,w3,w5],[w27,w7,w183,w1,w0,w2,w3,w5],[w27,w1,w0,w2,w3,w5,w4],[w27,w7,w1,w0,w9,w2,w3,w5],[w27,w7,w1,w0,w2,w3,w5,w20],[w125,w27,w7,w1,w0,w2,w3,w5],[w27,w7,w1,w0,w2,w3,w5,w6],[w24,w27,w7,w1,w0,w2,w3,w5],[w7,w1,w0,w9,w2,w3,w5,w4],[w17,w7,w1,w0,w2,w3,w5,w4],[w7,w1,w0,w2,w3,w5,w4,w20],[w7,w1,w0,w2,w3,w5,w4,w11],[w14,w7,w1,w0,w2,w3,w5,w4],[w14,w7,w1,w0,w2,w3,w5],[w7,w1,w0,w2,w3,w5,w4,w6],[w7,w1,w0,w2,w3,w4,w6],[w22,w7,w1,w0,w2,w3,w5,w4],[w24,w7,w1,w0,w2,w3,w4],[w7,w1,w13,w0,w2,w3,w5,w4],[w7,w1,w13,w0,w2,w3,w5],[w7,w1,w0,w2,w3,w5,w4,w32],[w29,w7,w1,w0,w2,w3,w5,w4],[w18,w7,w1,w0,w2,w3,w5,w4],[w18,w7,w1,w0,w2,w3,w5],[w7,w1,w0,w19,w3,w5,w4],[w8,w7,w1,w0,w2,w5,w4],[w8,w7,w1,w0,w2,w5],[w1,w0,w9,w2,w3,w5,w4],[w17,w1,w0,w2,w3,w5,w4],[w1,w0,w2,w3,w5,w4,w20],[w1,w0,w2,w3,w5,w4,w11],[w14,w1,w0,w2,w3,w5,w4],[w1,w0,w2,w3,w5,w4,w6],[w1,w0,w2,w3,w4,w6],[w22,w1,w0,w2,w3,w5,w4],[w24,w1,w0,w2,w3,w4],[w1,w13,w0,w2,w3,w5,w4],[w1,w0,w2,w3,w5,w4,w32],[w29,w1,w0,w2,w3,w5,w4],[w18,w1,w0,w2,w3,w5,w4],[w1,w0,w19,w3,w5,w4],[w16,w1,w0,w3,w5,w4],[w8,w1,w0,w2,w5,w4],[w53,w1,w0,w9,w2,w3,w5],[w53,w17,w1,w0,w2,w3,w5],[w53,w1,w0,w2,w3,w5,w20],[w53,w1,w0,w2,w3,w5,w6],[w53,w22,w1,w0,w2,w3,w5],[w7,w1,w240,w0,w2,w3,w5],[w7,w1,w0,w159,w2,w3,w5],[w232,w7,w1,w0,w2,w3,w5],[w100,w7,w1,w0,w9,w2,w3,w5],[w17,w100,w7,w1,w0,w2,w3,w5],[w100,w7,w1,w0,w2,w3,w6],[w7,w1,w0,w9,w61,w2,w3,w5],[w69,w7,w1,w0,w9,w2,w3,w5],[w69,w7,w1,w0,w2,w3,w5],[w17,w7,w0,w9,w2,w3,w5],[w7,w0,w9,w2,w3,w5,w20],[w7,w1,w129,w0,w9,w2,w3,w5],[w7,w1,w0,w9,w2,w3,w5,w6],[w7,w1,w9,w2,w3,w5,w6],[w22,w7,w1,w0,w9,w2,w3,w5],[w22,w7,w1,w9,w2,w3,w5],[w24,w7,w1,w0,w9,w2,w3,w5],[w7,w1,w0,w38,w9,w3,w5],[w64,w7,w1,w0,w9,w3,w5],[w7,w1,w0,w142,w9,w2,w3,w5],[w7,w1,w0,w9,w2,w3,w5,w51],[w7,w1,w0,w2,w3,w5,w51],[w48,w7,w1,w0,w9,w2,w3,w5],[w48,w7,w1,w0,w2,w3,w5],[w214,w7,w1,w0,w9,w2,w3,w5],[w7,w185,w1,w0,w2,w3,w5],[w17,w7,w1,w0,w2,w3,w5,w31],[w7,w1,w0,w2,w3,w5,w31],[w146,w7,w1,w0,w2,w3,w5],[w17,w7,w1,w128,w0,w2,w3,w5],[w17,w7,w1,w0,w2,w3,w5,w6],[w17,w7,w1,w2,w3,w5,w6],[w22,w17,w7,w1,w2,w3,w5],[w24,w17,w7,w1,w0,w2,w3,w5],[w7,w1,w0,w2,w3,w5,w20,w11],[w229,w7,w1,w0,w2,w3,w5],[w7,w1,w0,w2,w3,w5,w20,w6],[w22,w7,w1,w0,w2,w3,w5,w20],[w7,w1,w343,w0,w2,w3,w5],[w7,w1,w0,w2,w3,w5,w20,w51],[w146,w7,w1,w0,w2,w3,w5,w20],[w297,w7,w1,w0,w2,w3,w5],[w7,w105,w1,w0,w2,w3,w5],[w105,w1,w0,w2,w3,w5],[w7,w1,w0,w248,w2,w3,w5],[w7,w327,w1,w0,w2,w3,w5],[w7,w1,w0,w115,w2,w3,w5],[w1,w0,w115,w2,w3,w5],[w7,w1,w0,w143,w2,w3,w5],[w7,w0,w143,w2,w3,w5],[w7,w1,w129,w0,w2,w3,w6],[w7,w1,w0,w2,w3,w5,w6,w32],[w60,w7,w1,w0,w2,w3,w5,w6],[w60,w7,w1,w0,w2,w3,w5],[w7,w1,w0,w2,w3,w5,w6,w51],[w26,w7,w1,w0,w2,w3,w5,w6],[w26,w7,w1,w0,w2,w3,w5],[w22,w7,w1,w0,w2,w3,w5,w6],[w22,w7,w1,w0,w2,w3,w6],[w7,w1,w0,w23,w3,w5,w6],[w35,w7,w1,w0,w3,w5,w6],[w15,w7,w1,w0,w2,w5,w6],[w15,w7,w1,w0,w2,w5],[w7,w182,w1,w0,w2,w3,w5],[w22,w7,w1,w65,w0,w2,w3,w5],[w7,w1,w65,w0,w2,w3,w5],[w22,w24,w7,w1,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 630) (nx := stop_x_7) (decHints stop_P 11759 [67570547734675376,67570509085126907,4475239078082444283,875094909528249584,4223164821336078,8282929020758867515,12714770814740676784,17345665919726236131,1089591703710708882,14186815892727378767,1963071419902456771,16415536821438397502,4559963941370056624,1972078922896306361,17343559818370134622,3110856203470393269,12818285443023572540,4552664049503904225,13785345785778381809,1967575391965262817,1079472048988774286,18229475087882260416,13550147929418744240,18162964249574359243,14712979267801317407,13961090399176011967,849980473735125775,12767576351803751999,14630998985025508080,9155307460556284912,13599874702907526063,1149249059530984237,18144074977626093748,14752610111373429731,2598485841678361595,2598448458282806539,2904611693258321163,14680816468795388943,18104738847932871371,13199959298516257598,12974301875950185420,15038662291596619019,13599968772806609706,1083972827134757835,13604006746431111412,17586312364194515900,16126180862882263616,1093192441533287232,1949970794457219316,12752819790609780656,49541451590146817,266803772340964399,12745304524937015355,11385857284215155457,2191831241927368301,4615979285420376240,16144274366358664203,51985668774604976,4662363886725373451,14645900275538244619,13132985468389178315,12685246875026715681,6916680556598066176,18162948011037096973,2161938656736839999,10019254677709490955,11574266485082393355,13597105243302174880,15903401309499112268,17594175835870740924,8138535396229902627,12803765450622971437,1948668515573543088,12731678002456034059,12732714857319677888,800248800818081980,793390963605048107,8354370825772269744,17343374262585196720,16190456100815941700,1007128504905107978,13914452550845615233,1135101045579448548,5484200187966585867,796576422337380784,12732485663090278576,12685265798092077240,4662363886761754800,12961637002150986763,12745304528254602755,1143961644559175169,13308339968001725680,626203417356843184,17636912900471680414,4662285409163627626,12732310224208871604,12731879249954257072,12973534293605040312,4662419732286409536,13027590237909434411,4734439049626694588,809537476295412763,9436179521755364366,13637098111795315723,8858778121621974795,14105468849353335364,13886220258483880115,12953408831563545555,16555618417504220096,10880238361417340097,12662697469625280242,6655234807148430540,14646749197529560514,5486734349843577692,13672114056261778715,12695096851216740831,1948663543264174257,792830006365522715,4255350796309639647,814037843437096459,3426688718986746638,16191780830748651705,852011426084009459,1116342178865192030,7634321694081018308,5497807301142373570,4326628560979364674,2002759587291519728,810846149437142092,13026856195228491956,4662363886761746608,13898306422476682251,3593606429452141764,16150043538275479562,9371428630718771233,52757883850383995,13237686161315782667,12698758979042588087,8897705626778142220,17585992630373589024,14794260964623036268,13833637503630575302,1084538127040696320,939916364205624062,11571150898626005771,10013946578292102410,16071987150268083035,4664052613245874497,2344959989083730367,13722410387359338016,10011981022695830460,2157997774945693467,1010546903578959972,17590497953423015819,12698758970428481611,144693560184866316,17321109015571214464,17586381668947525879,12913426988144910400,16156666646576427701,2355422582471145505,804749331962923787,12732286662063637003,2746011853079145504,10614840346357587995,9592081416420221,7876982669047468586,12836021688625116525,16148639460478812674,16406860085149596663,9214387621312192945,12818286746343110128,164732414077239777,4746532193321596831,122072502230521023,4103062591390330939,1154088215025065744,64088394879422943,1099634776864722459,3098524150115594253,1957732332178830379,16263030120622471998,12745204811161451510,1009108544990748160,12732204998720358923,2350962611533691904,1991633072670765786,2251240358251928426,13105487139192435717,4629771060744224944,12949040206368227392,228910903953988419,16198055893917564030,1012394083130335328,12733611810764087339,12733013929043210424,9566177001720033464,13766197889187662878,4637850125849264376,6655347231040409920,795745224013626813,13644723507530801312,2318044240609500093,6638939766479883072,1998783751386782909,5901027635825597,501043062284879297,1973618634510218283,12757481328183286550,10019254675612634896,13599968223042777355,7722284863972269003,572341997031186539,16184231379117150209,73466072746819856,13915562857318113371,13213304240751713798,3580672941579385619,12817431388036798449,13168544964481759728,3582115678492044034,148865670768886193,16166516391200817438,5719358235240095760,12732814159365272576,289360691416272388,4284599327402492990,4835530866719146932,16171304777442091487,1098948953778484720,12686924234140969997,1390434654771607684,12980486880353367183,1157442765422589104,3525491139521532176,18210886593627086721,12809284948325616619,4736958992528248595,16197744163919174470,796585599568839091,16154659026096077024,17996107025565614512,17694381128129306819,3679871989545042427,13853270688202879041,12984361765222924358,289389279661284865,13105531050938729476,13848745466978306816,11664571456050301444,1084508655440495903,12912306370210766336,12753080353297245361,1139340404772048832,18162948011037097006,53975992124573327,12734122253675442352,626016889297481912,13597158926368882624,10023672159629923256,6884644056950596790,3503976618973983925,8138799296727261232,1096361762427949779,11574498022834040839,94342086142210096,11664366044447891262,16174942743542239071,3581236071653364531,17295729949901504736,3472394089218359419,1039210558009034432,14563352568764221952,14713760083540486662,1093520877989983180,2157429099940534769,11530062812651179943,7868556008864352768,14326450493877656604,14714305466683075761,16171513338304085187,4273353856106569206,2158101686494814267,17295722532471693527,16633165833167691874,16145673737638452785,14559576720315072059,217028245344881158,2662155244043897358,2157417756210820064,13174070946937485848,10325381974595842865,4251874893302681350,16262513763576688654,14926932412777573120,3120133689442322417,3670663491540398123,12703361455142672116,1102076739848352227,4253314820338566321,9797439159594058672,1107682987900604656,16264978375212892639,7933968410129654707,12745199100389886415,2350931991610392752,16163965923675275504,18072679225791375345,11797002673371262976,13407481842617695035,10019647934540231598,796005783840535647,6610648030007573707,11538270112590192427,17298082766675861387,6655464557428804352,12462592393230589760,17343379470970581007,720873912074701568,7040170494683502026,18019166003454326299,1220721862413790140,1085631439495044596,13141985553159334400,16192895529235034289,13094063895068003504,3386982702603243762,1220769140295270647,5827377476603415469,11592301316183231990,193901765537575072,612339963680389082,837863740001349918,3720151278505071071,1962342082906815085,11530219860698833338,11460286668281087680,3582283322493635503,723406126429635002,238456644572154378,3675114182433378110,14106115142172528578,10660374084785271071,16123079463275862800,2340741993606602690,1008999878060134336,9880326595334869471,11578957775463559471,11577507656887038383,12948644654539202464,2160829705281215315,729019716695960553,17559432345964134218,14648553709216148887,2265578602114108348,15921810038683037942,5692684197995590112,361326875466903557,11105305630280260355,2165896352652536576,145171587324944863,144728728499914798,2157377103204122800,16126039232356671450,16410144853671591841,16094772291160712947,12818847513045225281,12826501009034490544,10511157720860836417,12875987806628565543,3119586956979403552,17622404051108130603,13092541150029537160,12879270587629526197,2159390118729431891,12804262271158786955,2369086965351072191,5027244538769195972,5027636429954860124,13644847201721905710,10019168044612271164,12817133617473656308,291803648361176570,12817039806287426015,4270456181182809166,2158558224348136372,13969961652006951931,3110646054354542768,12631194260065137330,3106188635556525315,4360033937978863643,5453097931486608420,12829431171166063533,13885670564316240592,17420450283522187075,2158548805562084381,6637730503669129036,17632946105662327627,7790652006352046993,3108243177992097291,5406768995766108683,13308220014964752863,13311713282591274172,4335596126583088305,841340941224643355,17631791255613750283,13022950791509117804,4326636173126661312,12952550168530324284,12952550168548389824,11081609513515921184,10096492350314979148,13900676481008910815,14263503409941945380,16551262408871953004,207929480107993857,16087334013589789548,15716984011670551233,16081895922120027947,6683868563770489025,16069092716721845685,18166951396700454337,5959869461001458143,6030571809944785589,6571512010435664955,12885325325033386766,4403946154244552113,11825164110314918367,14321680971400011884,9153214643461425350,3868686002285888776,7782235735472914636,2160069121954094586,16869904394582204525,12817117257281001605,15122993592477284553,778010897445594375,13389729045613977072,15122898210743922914,14459577489990387082,14108966179075574833,7789939677414083244,1067879778213562907,12753382636865467120,3098951740158578176,122074242362761324,217022726848777807,8007603675741563694,194182777355231017,16515577372441960254,16275778284520959363,12694242047803723267,15140545468553224881,9939581825818039287,64458753374619600,63813126667481947,2157842538510491690,11574427652137546411,3338105599545051648,5628925259963644431,193656639483585520,167159912457044400,3315497083704168206,16070499193254248735,13483212892291512033,3481347443336011755,194411255252910512,635535158924049789,16105771532665353230,7892233362329172193,2165072396696810467,10804240922466716479,12744656915592508384,16942033715681360640,266803170837377503,12817274286491174158,17014028608955351473,5098605972981428704,7802139373696631916,16081869138826380996,5407486922451106753,15230973862505037994,4966940373328645191,3725667953732295752,4737753682198940868,17861292743479899163,12948376741594852637,12682683966537682947,4629819440889594289,4630509933450773216,3670960658197464139,3950902912994899075,12686645587182044212,15182392092788727281,809230601756023559,13410424582980220228,17861082046772916914,2158371363773250864,15712915755225370520,16248280473983770583,13969938431000654064,16275900330510770084,17506018693441953952,16104623752362327456,11599600875909122289,2160023440628707283,11723639427512262831,16127141710387466283,3889433533160074737,6489932510283717228,12766475360668733875,563087425937419777,3472416602767357904,1004489640273500112,1440585881661442209,218998532113609183,4187817620350564867,15211489243528490968,13334660851414839615,16409585483571261667,1025537463454415696,16090046125018332091,7255833337077740705,12817047403482168139,13483308625557179214,16072883977573481318,17649076926173542625,6165179365645565725,2214396996023805371,17428911994914452580,6564988151447741375,17747384322036013851,3471701505843007533,1016412707399056230,11308786860807822141,6781219333205593627,13087987506859416411,2158832032775087860,18094887421938977659,7762998958178481108,16275953106835070811,2160287320482117042,16091112931690673342,7329251446046456305,7258483124700388854,6981063616335912635,206994071382906397,4475289085862403941,4399484148241252239,6587565271239876047,13167323981031191007,13093569274342874613,206950225617771371,4333521053523624903,4334717798719431618,16301970898013862946,16073934971568574864,16076727929562593794,17433484726544313602,4257398164250755373,13237508342233095981,3310474624805287697,5849598338435772721,9308367665268921055,17498659467386491615,10579568047393674765,1359855721253101458,16075051277448084268,14777118613172629856,153188839835549935,8102849865067805573,17378825894099616179,2462888532112319199,4768731648654192114,8227496398744265439,16085767781269119711,4333520830014301954,3494934306625872434,3313280294755102768,16081829660780060610,3545141048640474914,10962647759406370296,2536335321850896274,3630146654196409211,17447191535571591391,12745850098439847981,5993713732300775906,17488235903123263019,3312171984551109421,17357615331689029507,6581203960666927405,3112795682501734629,16551259366982040334,2428103349397302770,2428041300055077554,2955169754536587836,6980364071753366588,2576688165849873443,6553795479029944078,18147637726184160316,3314142309885833062,3310500727180419059,16088034295997980452,16088901721030260034,16106048706848966418,6658283319719614786,14149265780370478530,17698094164227257797,16085552010925298733,7420756522279616066,17594990277535491828,17589765958049747679,1526146807077385318,6860440120038937311,12627005166382820859,17632756783664460741,5449687564365554989,4319220000114627295,5408420682658198859,3107970627689165339,13996101059100262882,16301945651596508195,1148691941649216448,3310844542950800287,3310907885148626837,5425682161784250309,2274873091735638751,7124574322017509273,16136677906032161969,8874263566797894242,10518472814132246815,1301167928006435551,13992114644989969119,16072831790606340690,3665686772702164530,2527327610003971886,6574788588173929970,17429696242666842942,1973384891162662445,1032931048557404895,17502442991916486187,16085466246730339885,13092726838041755234,1971439939113824946,16094557865101695835,3128923305188126834,17373523065906061099,17925223401366073808,12839191667808378925,11670433141740085983,3312625343336831884,5129029068974427301,12820093766393928789,6709789993085644277,13362988816046453471,6177284310821523682,6589574517520757471,13651218733237826271,8277512716891955701,16114431121451775422,14254419602798673778,1742313752602997174,6125654912733949424,6558845360969855035,729349519953801651,17366356470464049435,2676596280846897197,17439114174996886107,12707803915275515181,1021057272432996405,6140708605049449968,9430307073967580507,3311750305954259636,9091538341629845592,2512777706964681439,4818611574273287471,16077387905715330849,3312822897481742210,6609082987304408488,16129692583042670382,2652781671160348290,16070007711600841439,3918377452313042690,17642625999901612383,5563121958236671249,2967292596616778463,1947107206843663151,17551336073621368947,16073894283733322029,10583275703224153986,7124416447077945302,7434873862419328505,16102670981296303600,16071538234025179026,17885644458120049298,17899009128134807189,9682984985109161485,6859298038733312735,1012345505242650105,13020404258751582539,9452477052668146874,3311311984561271115,2025139420965577841,1572282996639079617,9884828967335636465,10583211265504154335,15056040221170728223,11736287285090524174,3311741229929186368,11736164146809095466,5552881289642578867,15056022582008467700,18235023152785716251,13767757801682065965,3311042155576438265,2512736612719993065,9586297912303822007,3312462413017227999,16103643972088386986,3310622584243424418,16088123531382153178,12703248470754000530,3797430825698413444,17603182211772899147,9259670411601527853,536737279158267952,17593643930668101903,16071990271174240557,17875054163343716786,4806149450491262477,3535100510332968836,1010128888140153647,3310545046233866017,2094166327465021345,15109957952623845621,12118607274851508191,12761824193066117931,1123074792771628530,1126167152914460947,3529189191658232506,7124466965470458097,1017762925803150000,1833774040560988895,6426067683322856159,18027345889707070175,17383609904873386719,13407070053114948512,15131528605556777210,3312694933544891119,13517433219899586993,5864495518429712869,6517517170068929310,12889031851151384334,3339525636023332338,13224272730492579387,16409917353530417019,3312414848305336150,6345487409955650355,9294377259553912847,17662760629967151839,17674427295602824749,16076212378376583213,13500590696371712946,12889144781966597934,16946473493606120828,8125302675135475191,4454392031684441947,3311755117932589791,3314441377342504387,13210797084591996165,16658251396832525243,10583397749065351903,11181862498918346236,8915635085155744603,18161610891818360763,18203567016475869360,12699303209348399232,13333892627511839488,800565351358182592,3463285765950812383,2576867139761672240,4264209219853233657,1960878889927659835,2793040003479835314,2492781361873388331,1134911232216671099,12745240685446183742,16153019914991373825,3509161182123196594,16180358103875760651,795768457495985712,13096667555618818908,14030314508542872400,802204464269275829,802215924468559346,12731872000133434194,2187375385357889714,2450622499646479915,4255375955425844053,2716263357609128530,13981080621389914651,217585683546947590,486670930294522547,3310183946478709920,2441710922475131532,11253915692710097163,410677833603138271,13065754714542441307,1032365436721368661,13092442533898427451,14042042610021152177,1009563879519038971,266803141030036191,3098506290625643790,3626050870132793088,7927180125049596722,795833298177971499,50597329074064220,5815566910758783778,804784286187870987,2453314104111869483,2356985741689168395,2315609630403899570,12842874293216854751,3106091923066791203,6565773327999904539,16334808028905614110,30399761343343621,3472363619052684993,15194881445362578096,14041960520344268832,5925943205632609071,5788538267769352786,12694287268085871365,1960565250634699442,194413114973953627,10233834977659409694,266803141029450463,12817274286491174158,193707423820357122,3626050870167396142,9080101629656443698,14105940521894761771,18089590726042198195,6714286648519946528,12838632436999041579,8875665238887624994,12826819103981043762,17442635635908152064,4268026741334900013,10579714336726847925,3110612990875869664,1946404977364706016,156265893711442432,2102600621468289852,2368948597735039456,3461811119344103904,8492223931003571,486916929785703211,4506911131381250,3085773896485302538,13631817807088526629,3113588623095956816,6582910006358398222,18163036722469664179,49551751108751680,3247341695725670718,8138340073144701663,1376914089850908179,11607763251073529615,14636136599982373643,13415865001365355146,1213140932122772216,1008999880599920636,17499558377493106556,3967569716551806253,14798625031079246571,863463940277973183,12995764836805902347,15195042562205697697,13835322694719156047,4629717734311067839,13404115470831861824,3509641883866893056,3503976435992760075,3967439470241816624,16172693928334776365,18302878335153389496,17861552297256083203,9308428043143880237,2069425894959735576,8940063817528230371,14925174887897939147,8971220999049521079,17477083638291088095,1707352565162851885,6786345531597726059,16348008519413342242,1708297896840664406,17371149997267056311,12878855532407070253,6980505528235494162,3223384073809296570,13308743518755010738,856492268079526440,12550951756817633216,9585551196794891,219744547263022607,9804711391003804163,1218842909507001909,79379100680065185,2174658134265571841,17405017415645597952,7716831834941869613,6129648536732631553,1347334088642643985,1237129882155278094,12352013867225844493,7057487793347146187,17352933405904431921,11160195446457838306,18055457687935364554,2504810272647000109,3310375361134973663,16078549030095983134,801936550115747042,1536275989933514509,8554332083687972779,5705481365579030305,12829384432800174770,1007036162862276498,1251769769599859638,17848464042087341995,1087604876421215757,49785976177700342,16145422325298242062,72621724572704791,1300945315054027009,12759455519203660117,16288147666171200306,15988586891242963200,73763078171660032,13339081761104101611,2368932723869680351,2729989662108756264,16105247815893591567,1347164988765444594,6980469887328267041,16114444854920577596,17500744111853021938,12732433509024576043,9438157420559913250,11533764826031140018,2368928649270452010,6489547516619530270,3310728652687244051,14672903283043675087,17395940453397895883,11662894966759349549,16114181694069535083,3313730894481265858,1291603880626277166,12811365161833258955,17357272184262537500,14752861707868118829,17500942032350000059,1006187055607311549,1521478760391205334,7716108664555107039,1786672021347279211,14476273427277802673,14673528829716995019,11795258461818788540,2390833957431335469,12891777240706781914,13250398842185889980,17357296880323730380,1996978782014091053,1995629057550475487,1226068783452331039,16069673539114572831,16946977241024111107,16347822603335035665,10245110951438917818,2453161014795046946,9394773865729810209,10454351317328145586,278978087563779103,11606034176992784932,12745621330173366289,10452328147119693592,12754262291635958495,16073699179860421399,12811451673013527811,7715055325379920156,1270763527621066225,8912378332586053546,2720983016374521074,1328630034044547338,2932559314282031282,1923485658258443038,2448020999838806395,11035993937693705183,12344713017936442770,12861008554295025467,12804121987676762551,6985628646073687910,1295665664782304223,12835274474528969216,8426482752808295602,17375205253076399631,1306353829110395232,2302148172888092145,2408044475008809649,7710512146978955025,3098108292582402923,81634406366781953,4299595233052471217,17373504637958323025,16944247557080305725,16103635865443101457,16797848796082860563,2793040190228402911,8874257933347648018,12820368668410384162,16078394025775819543,4465689832168856818,2317022509134936929,3310761178328808954,3154808978505798335,1885356994218212530,1248926333351944865,2386381665081606649,7137628030883599327,1135998346120404960,3521903832605786638,148072120205816032,806341195284876094,3596192720755624828,9286438022114631710,16069441758868549760,13308178546929040914,15047335651583363880,136107139062242816,3472416612296953102,157056035663257072,15194907385689875167,4463083515113500681,2369701601046945681,946374376254087181,940445336640556322,144129482535501952,12771637012461695184,4288995402272816633,4463545670672037977,18077569935891707601,220118989537534048,3310163181082516238,2171618100702011426,16150807838245927392,3472363827147644962,3318893299479093472,2314852278645960178,3660063248126640642,85008951420182578,2314864515055159310,16191054162700480002,12865412090426228948,3603493242320455688,1048415995325971635,4468173221295682531,396463005776404237,937560165597802611,15716982364355723296,946564896789537247,2584796611937354463,3637546376413568771,508335221530219490,2584945893254303225,17519982379142187397,17325593165639386893,9080046309752205885,216263905766531085,9371443417550029438,2918963892458762882,9384921218957845298,3660063243565408736,3472363827149201458,152576079823904800,13375303161396527136,12837707421739526071,2643484493281634488,16108121952441502603,6392060019857668643,6568703134326822283,2584938073067051915,4333026556173291051,63826916045620450,1019517917959794914,12973534292906140187,16095341749017512768,16820425304427078626,2371562576353028017,6846076383490502494,3252688595452998158,18078112257170877937,2717277370416357949,12889866329062063602,1386532425799181653,16086395126424951740,233607610006106675,4463260752858124770,2680731536591458115,145027722156041534,10876243815611310338,2717093506070811168,2450870733343774030,2473924643319189536,2585101988422099803,712182277974655664,12745240685446183742,1009507813774462465,831770833537868771,16108072021211095420,12868951146299797283,13586117126614493368,6596466733302200498,1120004489573534587,2932046456769514278,8888795842516169695,2453662111898491787,5631954409353250992,2934140765727141920,17812826288333928626,2451332702820008765,8867065458997649933,11608624113599492322,10407786284599384730,8906218051621859729,2466859048414093545,2158540388316785931,6560353021923232537,2173869020542973364,17584236716607406306,6583787980595362822,1020947240977806363,6567696467102535200,3108017770078283186,2500256517781279275,3737745539423449778,15221599615308742138,4333058962084966885,2172338499811091394,13065552933207519717,2500256605240692309,765922055479947474,12818901769706866417,945985866213040613,2675367779570352653,16297157825102240549,2381941401716069713,13047180000227406514,16335155842759987637,3110616137081364992,16153014375545514786,5827750139906777331,16153019888919654624,3626050870171336736,2729234172991365682,12876392435492475733,16150155254937215010,16154658363904417883,147333793652277936,9214397973862360352,121843690465452112,12830284013514009358,13703873272975860402,12849422859465781250,3472363629580264229,5787172937681203888,13065552759543050288,2500256605240692309,8008490999043781120,2450805942313426955,3315259429592498720,1019415376735391970,360886171926027811,1019271606213739269,6151391184630255141,1458588899803719003,194411454945841184,361697590852387371,5931841799234192131,2370401200016401842,16095304502699240235,3617043963090698307,3764440704139260434,9648176405128954847,16076180873366671667,11700092376172271057,7223194448579256081,1183058141021860370,1280906585746386448,5859554481722115039,16075230658310642712,11834880863797066051,156220931258258912,5623354545047558309,15122995318482907055,16115780532521142950,12257870464086750243,2075064377451540684,14745661115686206970,2734811785293646906,3086923855738578028,12987155644787374592,11691823351488787875,17295067219474178156,4625249869819723783,9561328944876863967,15149533772452213192,721423706961809227,9351755673509152826,11606746967216766147,12829930760928561681,1635115699846504216,17599488548446396946,9301363717661895441,1635107316189082049,16075230626670793695,17297814770717430355,12740697712526046525,946731418481856034,16104060762874388000,3312893265135400546,12987809331320683709,16302451006844563725,10435165808687100429,4463670029289760249,6043718960551092805,4463664893129997813,8867207199707094901,4465974200237947487,6043685601781473205,9240815447326521532,6390623413396867853,17417871204918997535,940445398620223141,948211472848003211,2448033081140551548,2157922946754525564,2498422435509100492,2932559196075515787,3396803883424068235,11959230890952856077,17954536556906134111,2493067550147633061,1161930907951725435,604290675798708240,2503632179698532702,3108293056648175393,1247869510488502816,1373933455149283349,16153051793231533023,3857422007573278799,373240577389619998,16092264388071972912,6043603183576620627,8799569753836253103,14352397780099864250,18041846983801065813,2584808844003230781,5866949592453627376,16126017267096664341,7733051462384481619,5901190993462496881,1536024699448794705,8133337191355718741,4464883009200722147,10008473869668835078,9606490370041039016,9349785210204512028,14600980177187642961,16133633231462407329,1279369335065587058,16105275985569630779,1635404004726322723,17418834778302526431,6043678134031680829,1244979181986378120,12784429706524066136,5120014138043399094,17466049276142861233,8554490098043926077,7196600152781974379,7740305352886810292,12330753248698885553,17569068914146519569,18083973339472190749,4463466135172529197,16076478291262464404,13218695962184062962,17415967538618544637,18095200879720996785,8190666161463989565,12823223620836015601,7196584079945063189,18283125875905281520,18254178989035693629,4569780751908140349,4464868659720205747,7368416093300700790,2189754232431667999,3311860062125940571,18095461301238062028,4464675481189753405,17705580720404766515,411645839376899891,342060330074965502,3521903832605786638,16150155018446680288,1491874409737297537,16146303070370675680,72340173056253991,1157721977172082177,2391747308604645616,17919879137893351953,12683472526124195899,3472416612303650302,14041943824779779568,12865420878452809773,171403225175565096,4288466265999342352,1306520421613548369,1157442765716517133,7196639383792066576,17487479791315157562,16288959858791695421,12838393311372782337,16155030142476025346,15021397]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w7,w89,w1,w0,w2,w3,w5],[w89,w1,w0,w2,w3,w5],[w7,w1,w155,w0,w2,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 630) (nx := stop_x_7) (decHints stop_P 220 [14997687172734255330,1031349536813653767,6572353137006349904,7778875590709029664,9054139605736373754,12924105748638983424,2675184555760202273,217585662645394213,3107735923318598403,18186625058098324011,17428902236772292157,2173868515552204539,2677429419876998946,16551262023207508773,12830286625681124129,13772075979246805682,6890363093067636774,16338828520092228382,1018044447089959509,16310646027766271520,16293560687627477424,6468461245779]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 153 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w7,w1,w12,w0,w2,w3,w5],[w7,w1,w0,w28,w2,w3,w5],[w27,w7,w1,w0,w2,w3,w5],[w7,w1,w0,w2,w3,w5,w4],[w1,w0,w2,w3,w5,w4],[w53,w1,w0,w2,w3,w5],[w100,w7,w1,w0,w2,w3,w5],[w7,w1,w0,w9,w2,w3,w5],[w17,w7,w1,w0,w2,w3,w5],[w7,w1,w0,w2,w3,w5,w20],[w125,w7,w1,w0,w2,w3,w5],[w7,w1,w129,w0,w2,w3,w5],[w7,w1,w0,w2,w3,w5,w6],[w22,w7,w1,w0,w2,w3,w5],[w24,w7,w1,w0,w2,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 153) (nx := stop_x_8) (decHints stop_P 1134 [2246746660024360699,16195422413426573518,12776707724369744370,17721578495839286767,17343976950752807858,17561328506182778738,7346413333009612813,3101751932427579163,3099025539435985199,4576774458871324219,2169360885302904057,888599737233538572,1007767281814167422,3521571900964405347,17429407624592297910,13924957484605203213,738310932775809248,5704659819972246335,16263271825389151487,888599742004716467,69857523599081392,12708625290017770747,3168280340916540146,888603173355195404,71827799878442926,17820463289401992112,10304765576546373376,16263030091136737024,881595073134911681,1012194946419744526,872306398519495739,3101867623752407822,1954064339695394620,18425284577816685342,2440839946082131769,11477971971140084665,17973837462705515253,10361373373672869798,6864363190377243057,16092238861185704886,11474090978011301425,12954708899104273350,3593657184067187377,6853163289290666954,13833645660305065464,13768662917400949424,12803989236325537521,17561008185143940018,9651691952803879723,16196705538165291103,16085725581899329631,3106950609590024752,1954064346930607551,4475218466143415070,6848896464368377403,18090444633266959032,4285721377083690539,876800041629391710,2178397460892611086,2169360884767071771,12961835690355534635,18092366801842319843,935890003044596750,5899448313936237023,2304941395669720051,18170051285324267462,13564629854516540351,17274329872843669439,13771552448655903923,17795287046265177083,14104084771075289035,7058934792426555387,9163587130182999835,12853051363942181361,2286926722521522674,13871914629670371814,13575520667641839536,7706134389485449275,17487507898828262527,18098781570869411637,17350100844334473246,4104115195602399431,12735068070091886331,18041946826987044620,14410336517158138107,18144083486767349707,12674527582838529735,17847707859774305527,15776741902104637395,5039747538188236719,18157200820754120479,13636895253598288575,14685309021573002991,2158208469618130107,12247415109826259735,4592769229876883919,3155822859940789437,4304539417600379851,17419148391211679531,1079689620324290259,8583286391371926571,3169175120024182315,1021149369148296974,3106124519605742395,13488051065023507291,14751628184235200751,16336168650482170827,14685307028490743731,13532386567546846395,585192947952499893,14928209136917201586,3315408747948458675,13813915227027866885,12879575712675601906,5776920965342540479,16336085536158407454,12876269333120201648,361696318716961461,6570236773567672411,13895513873431014206,14141548367039996918,5328521105697102678,3128865738005607839,14323222624845875359,13764109668792093936,4674560214964236508,17489079149310726356,12247116952915086647,4674548864702741261,12818158625931660788,3136747791050142389,6571865884736838446,17753076467256481067,4270553725677552653,13092726858711283663,1971226381733540849,12114112908887323455,10155630390356146047,11311511722306626288,14627940902720448496,6264982943977978733,9185075727780742511,15195251729138463736,18063704300339528966,17694441657320861707,8024102641788055648,6985489700347401973,6266036525170774059,9797439337755530992,6156234828904320811,13092723558565918063,14981772484708315829,2157473470286521019,12916089724217469721,6561229333526196450,9026605695823973931,6565775052203358162,3154475432639408926,16551262344478913054,3326786126442783409,1656637164272335]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 15 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w7,w1,w0,w2,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 15) (nx := stop_x_9) (decHints stop_P 56 [887755376383893499,14294157211548565839,3437074216800527088,18118825391625138374,13141498490221737791,18123329025626317567,4615613477709805871,2248702623087785567,62881018086916592,8623418171680244]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18446739679452717377
def wit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [13, 11]⟩, ⟨.or, [13, 4]⟩, ⟨.and, [15, 8]⟩, ⟨.not, [14]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 6) (p3 := 7) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127505__k13

theorem PEqualNP.Outside.V_meta_127505__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446739679452717377 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446739679452717377 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127505__k13.upper, PEqualNP.Outside.V_meta_127505__k13.lower⟩
