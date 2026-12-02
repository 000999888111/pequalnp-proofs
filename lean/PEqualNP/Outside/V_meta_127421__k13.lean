import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127421__k13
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
def WT : Nat := 0xffffffffff88ff88ffffffff2222aaaaffffffff00770000ffffffaaffffffaaffffffaaffff0000ffffffaaffaaffaaffffbabababababaffffaaaaffffeeeeffff7700ffff7700ffff555550505050ffff5540ffff5540ffff3722ffff3722ffff00ccffff00ccffff00aa00aa00aaffff0000ffaa0000ffff0000bbbb0000fffafffafafafafafffafffa00000000fffafff05050f0f0fffaff5050505050fffa0000fffa0000fff8fff8fff8fff8fff8fff870707070fff0f0f0fff0f0f0ffe0ffe0ffe0ffe0ffd8ffd850505050ffccffccff00ff00ffccff88ffccff88ffccff00cccc0000ffccff0000000000ffccccccffccccccffbbffbbff00ff00ffbbffbbf0b0f0b0ffbbff00ffbbff00ffbb8888ffbb8888ffaaffffff00ff00ffaafffff0a0f0f0ffaaffaaffa0ffa0ffaaffaaff22ff22ffaaffaaff00ffaaffaaffaa00aa00aaffaaffaa0000ffaaffaaff00aaaa0000ffaaff0033223300ffaa550055005500ffaa0000ffff0000ffaa0000aaaa0000ffaa000000000000ffa0ffaaffa0ffaaffa0ffa0ffaaffaaff88ffccff88ffccff88ff88ffccffccff88ff88f080f080ff88ff8888888888ff77ff77ff00ff00ff770000ff770000ff55ff0055550000ff55000055550000ff44ff44ff00ff00ff44ff4444444444ff44ff00ff44ff00ff444444ff444444ff33f030ff33f030ff22ff22ffaaffaaff00ffaaffaaffaaff00ff00ffccff00ff00ff003300ff00fcfffcfcfcfffcfcfc00fcfcfc00fcfcfbfbfbfbf0f0f0f0fafffafafafffafafafff0f0fafff0f0fafafffff0f0f0f0fac8fa00fac8fa00fa50fa50fa50fa50f8f8f0f0f8f8f0f0f5f0f5f0f5f0f5f0f3f3fffff0f0f0f0f2f2fafaf2f2fafaf0f50000f0f50000f0f0fff0f0f0fff0f0aaf0aaf0aaf0aaf0a0f0a0ffaaffaaeeeecccceeeecccceeeeaaaacccc0000eeee0000aaaa0000eeeaeeeaeeeaeeeaeecceecceecceecceeccaa00eeccaa00eeaaeeeeeeaaeeeeeeaacc00eeaacc00eeaa0000eeaa0000ee00eeeeee00eeeeececececececececeaeaeeeeeaeaeeeeeaeaeaeaeeeeeeeee0e0e0e0e0e0e0e0dddd5555cccc0000dddd555500000000dd88ddccdd88ddccdd880000dd880000dd55cc00dd55cc00dd550000dd550000dd00dd00dd00dd00dd005500dd005500dcdcdcdcdcdcdcdcd0d0d0d0d0d0d0d0cfcccfcccfcccfcccececececececececece0a0acece0a0acceecceecceecceeccee00aaccee00aacccccccccc88cc88cccccccc8888cccccccc8888cccc8888cccc00cccccc00cccccc0000eeeeaaaacccc0000c0c00000cccc000088880000cc88cc88cccccccccc88cc8888888888cc44cccccc44cccccc44cc4444444444cc444444cc444444cc440000cc440000c4c40000c4c40000c0cc0000c0cc0000c0c4c0c4c0c4c0c4bfbfaaaabbbbaaaabbbfaaaabbbfaaaabbbbffffbabafafabbbbbbbbb0b0b0b0bbbbbbbb44444444bbbb0000ffff0000bbbb000033330000bb44bb44bb44bb44afaf0000aaaa0000afaeafaeafaeafaeafaaafaa00000000afaa0f00afaa0f00afaa0000afaa0000af8caf00af8caf00aafaaafafafafafaaaeeaaaaaaeeaaaaaaee0000aaee0000aaecaaecaaecaaecaaaf0000aaaf0000aaaaffffa0a0f0f0aaaaffff55550000aaaaeeeeeeeeeeeeaaaaaaaaaa00aa00aaaaaaaaa0a0a0a0aaaaaaaa22222222aaaaaaaa00aa00aaaaaaaaaa0000aaaaaaaa0000ffaa0000aaaa0000eeeeccccaaaa0000eeee0000aaaa0000afaf0000aaaa000055550000aaaa000000aa0000aaa0fff0aaa0fff0aaa0eee0aaa0eee0aa88aa88aa88aa88aa55ff00aa55ff00aa550000aa550000aa00aaaaaa00aaaaa2a2a2a2a2a2a2a2a0e0a0e0a0e0a0e0a0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0a0a0aaaaaaaa88dd000088dd000088aa88aa88aa88aa8888cccccccccccc8888cccccc88cccc8888aaaa8888aaaa888888cc888888cc88888888ffff888888888888cccc88888888888888cc88cc88880000ffff000088880000cccc0000777777777722772277447700774477007700ff007700ff0077003300770033006666aaaa6666aaaa5f5f0000555500005f550f005f550f005f5500005f55000055dd000055dd000055aa000055aa0000555f0000555f000055550000ff55000055550000ddddcccc55550000dddd0000555500005f5f00005555000050500000554455445544554455000000ff00ff00505500005055000050505050fafafafa50405000504050004f4f44444f4f44444f444f444f444f444c4c44444c4c44444c444c444c444c44454405004544050044ff000044ff000044cc444444cc444444cc000044cc00004444cccccc44cccc44444444ff44ff4444444444cccc444444444444cc44cc44444444444c4c4c4c4444444444cc44cc4444444440404040444444440044004444440000ffff000044440000cccccccc44440000cccc00004444000055445500404440444044404440404444404044443f2a3f2a332233223f2a33223f2a33223b3b00003b3b000033ccff0033ccff0033bb000033bb000033aa33aa33aa33aa3333ffffcccc00003333ffff2222aaaa33332222223322223330fff03330fff033223322332233222a2a2a2a2a2a2a2a22aa22aa22aa22aa22222222aaaaaaaa151500001515000011550000115500000f0a0f000f0a0f000f050f000f050f000f040f040f040f040c0c00000c0c00000a5f0a0a0a5f0a0a0a0a0e0e0a0a0e0e0555000005550000050405040504050400ff00f000ff00f000ff00aa00ff00aa00fc00f000fc00f000f500f000f500f000cc0000cccc000000aaffaa00aaffaa00aa000000aa00000088cccc0088cccc008800880088008800700070f0f0f0f000550000ccddcccc005000f0f0f0f0f000500050505050500044444400444444004400444444444400440000004400000000ffaa0000ffaa0000fefe0000fefe0000f8f80000f8f80000cccc4444cccc0000cccc00cccccc0000aaaa8888aaaa00005544554455440000505050505050000044444444444400000000fff8fff800000000ffccffcc00000000ffc8ffc800000000ff88ffccffffffffcccc0000ffffffffaaaa0000ffffffff44444444ffffaaaaffaaaaaaffff0000ffffff88fffafff0f0f0f0f0ffccffc0ffccffc0ffcc7700ffcc7700ffcc0000ffcc0000ffbb5500ffbb5500ff88ff00ff88ff00ff55ff5500000000ff50ff50ff50ff50ff50ff5050505050ff00ffccffccffccff00ffccff00ffccfefe0000fefe0000fcf0fcf0fcf0fcf0faeafaeafaeafaeafac8fac8fac8fac8f8f80000f8f80000f4f4f4f4f4f4f4f4f0f00000ffff0000f0c0f0c0f0c0f0c0f0a0ffaaf0a0ffaadddd000055550000cfcc0f00cfcc0f00ccdd000000550000cccccccccc00cc00cccccccc0000ccccccccc0c0ccccc0c0cccc000044440000cccc000000000000ccc8ccc8ccc8ccc8cc88cc00cc88cc00cc888888cc888888cc880000cc880000cc44cc00cc44cc00cc000000cc000000c8c8ccccc8c8ccccbfbfaaaabfbfaaaabbff0000bbff0000b0b0b0b0b0b0b0b0afaf0000afaf0000aaaaffff000000008f888f888f888f888c8c88888c8c88888c888c888c888c8888cccccc88cccccc88888888ff88ff88888888888c8c8c8c777777777700770077770000333300005555ffff5050f0f055555555aaaaaaaa555550505555505055550000ff55ff00555500001111000055550000005500005555000000000000545454545454545450555050505550504c4c4c4c4c4c4c4c44444444000000003f3f00003f3f00003f3f000033330000333f0000333f00003333ffff0000000033330000ffff0000333033303330333033223322ffaaffaa22770000227700000f0c0f0c0f0c0f0c0504050005040500050005000500050000ee00ee00ee00ee00aaaaaa00aaaaaa00aa00aaffaaffaa00aa00aaaaaaaaaa005500005555000000500050fafafafa00500050f0f0f0f00044cccc0044cccc00370000003700000000fff00000fff00000fcfc0000fcfc0000cccc8888cccc00000000cccc0000ffffffff88888888ffffffff55550000ffffffff00440044fffff0f0fffff0f0fff8fff8f0f0f0f0ffc8ff00ffc8ff00ffc80000ffc80000ffbbaaaaffbbaaaaffaaffaa55005500ff888888ff888888ff22ffaaff22ffaafefef0f0fefef0f0f2f2f2f2f2f2f2f2f0fcf0fcf0fcf0fceeaaeeaaeeaaeeaaeaeaeaeaeaeaeaeadd88dd8800000000ccccccccc0c0c0c0cccccccc00cc00cccccc000000cc0000cc00cccccc00ccccc0c0ccccc0c0ccccbbbbbbbb00000000bb00bb00bb00bb00afafafafaaaaaaaaaabb0000aabb0000aaaaeeeeaaaaeeeeaaaa0000ffaaff00aa22aa22aa22aa22aa00ff00aa00ff00a8a8a8a8a8a8a8a888888888cc88cc885555ffff000000005500ffaa5500ffaa5050fafa5050fafa44cc44cc44cc44cc44004400440044003333ffff3030f0f03232fafa3232fafa0f080f080f080f080a0e0a0e0a0e0a0e05050000050500000404040404040404005500550000000000550000ffffffaa0000ff000000ff000000eeee0000eeee00000000555500000000000044444444ffffff00ff00ff00ffff0000aaaa0000ffff000000770000fffafffa50505050ffc8ffc800000000ffc0ffc0ffc0ffc0ffbbffbb00000000ffaaffff00000000ffaaffaaf0a0f0a0ff55ff55ff00ff00ff0aff0aff0aff0afefefefefefefefefaaafaaafaaafaaaf5f5f0f0f5f5f0f0f5f50000f5f50000f050f050f050f050eeeeeeeeaaaaaaaaee00ee00ee00ee00ddddc8c8ddddc8c8ccffccccccffcccccccccccc00440044cccc0000ffccff00c8c80000c8c80000c4c4c4c4c4c4c4c4c0ccc0ccc0ccc0ccc0c0c0c0ccccccccaaaaffaaaaaaffaaaaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a08f8f88888f8f8888888800008888000077777777707070707777777700000000555555005555550055000000550000000f0c0f000f0c0f0000f000f000f000f000cccccc00cccccc00cc00cccccccccc0000cccc0000cccc00000000fffafffa00000000ffccff00ffffffffffaaffaaffffffff50505050ffffaaaabbbbaaaaffff888888888888ffff0000ffffffaaffff0000f0f00000fffafffafffafffaffaaffaa33223322ffaa332233223322ff440000ff440000fcfc0000fcfc0000f5a0f5a0f5a0f5a0f500f500f500f500f0fff0f0f0fff0f0cccccccc44444444ccc0ccc0ccc0ccc0cc88cccccc88cccc88cc888888cc888855005500ff00ff0033ff000033ff000033770000337700003322ffaa3322ffaa3300ff003300ff00ffffffff00550000ffff444444444444ffff0000ff000000fff00000fff00000ffeaffeaffeaffeaff00ff0055005500fcfcf0f0fcfcf0f0cccc888888888888cccc444444444444afaaafaaafaaafaaaabf0000aabf0000aaaaaaaaffffaaaa88ff888888ff888855ff000055ff000055aa55aa55aa55aa22222222222222220000cccccc88ccccfafafafaf0f0f0f0fafa0000fafa0000cccccccc88888888cccc888888cc8888c8dd0000c8dd0000afafaaaaafafaaaa55550000ffff00005550555050505050333300003333000000ff0000ffff000000cc000000cc000000550000ffff0000ffffff00ffffff00ffff5500ffff5500ffff000033330000ff00ff00ffaaffaaeeee0000eeee0000ddccddccddccddccaaaa0000ffff000088dd888888dd888855405540554055400f0a0f0a0f0a0f0a0000ffaaffaaffaaffaaaaaaffaaaaaaffaa5500ffaa5500ff44ff44ff44ff44faf0faf0faf0faf0f0ff0000f0ff0000f0faf0faf0faf0fac0c0c0c0c0c0c0c0aaaaaaaaeeeeeeee33003300330033000f0f0f0f0000000000ff00ff0000000000440044ccccccccfffafffaf0f0f0f0fff0fff0f0f0f0f0f0f0f0f0fafafafacc44cc44cc44cc445555555555005500ffffaaaaffffaaaaffaaffaaaaaaaaaa55555555505050505050f0f05050f0f037223722372237222222aaaa2222aaaa0077000000770000ffffaaaaaaffaaaaffaaff0000000000ff00ff00000000007722772277227722323232323232323200000000aaaaaaaaffbb0000ffbb0000cc00cc00cc00cc00aa00aa00aa00aa0088cc000088cc0000555055505550555044444444cccccccc30303030303030300c0c0c0c0c0c0c0cff880000ff880000ff330000ff33000088ff000088ff00005500ff005500ff000a0a0a0a0a0a0a0affff000055550000ff550000ff550000fcfcfcfcfcfcfcfcfafaf0f0fafaf0f088888888cccccccc0f0f00000f0f000055445500554455003737000037370000ffccffccffccffccffaaffaaff00ff00ddcc5500ddcc5500dd88dd88dd88dd8870707070707070704444000044440000ff88ff8800000000ff55ff00ff55ff00eeeeaaaaeeeeaaaa00000000ffaaff0000000000ffff000000000000ccccccccaaaaaaaa000000000044004400440044ffffaaaaaaaaaaaaaaeeaaeeaaeeaaeeaaaaaaaaffaaffaa00aa00aa00aa00aabbbb0000bbbb0000cccccccc000000000000aaaaaaaaaaaa7777000077770000ffffffffff00ff00ffccff00ffccff0000000000ff88ff887700770077007700ffff000000ff0000aaffaaaaaaffaaaaeeeeeeeeeeeeeeeeff000000ff0000008888cccc8888ccccffc8ffc8ffc8ffc80f000f000f000f000000ccccccccccccffffffffaaaaaaaaf8f8f8f8f8f8f8f85555555500000000ffff000000550000fffffffff0f0f0f0cc88cc88cc88cc8888cc88cc88cc88cc4444cccc4444ccccffff000000000000fff0fff0fff0fff000cc00cc00cc00ccffaaff00ffaaff00aaff0000aaff000000000000ff00ff00ffaa0000ffaa0000aaaa0000aaaa0000c8c8c8c8c8c8c8c80055000000550000ffaaffaa00000000ff88ff88ff88ff8800000000ffaaffaa00ff000000ff00005500550055005500cccc0000cccc0000505050505050505055550000555500004444444444444444fafafafafafafafa8888888888888888ffaaffaaffaaffaaff00ff00ff00ff00ffffffff00000000f0f0f0f0f0f0f0f0ffff0000ffff0000ccccccccccccccccaaaaaaaaaaaaaaaa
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
def s0_d_2 := dS 88 [0xbccc036dd133c9d133c3e1331bad336c381340d0330b8334dd0330cce3308ed1301dfd301fbe301ead371a33]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s0_P 0 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 15 = s0_d_2.length := by decide +kernel
def s0_d_3 := dS 74 [0xcc0134bc01340133c40a1d1343801346c0134013084d6d013418013493d0134011a3470134]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 15) (nx := s0_x_2) (dH s0_P 0 18 [0x2ddddd1ddddddddd0d]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 12 = s0_d_3.length := by decide +kernel
def s0_d_4 := dS 4 [0x133]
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
def s1_d_1 := dS 10 [0xbad3208ed2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s1_P 0 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := by decide +kernel
def s1_d_2 := dS 21 [0xcc0330a1d331803301a33]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (dH s1_P 0 2 [0xdd]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := by decide +kernel
def s1_d_3 := dS 4 [0x133]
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
def s2_d_1 := dS 10 [0xce3219ce2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s2_P 0 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := by decide +kernel
def s2_d_2 := dS 22 [0x38133d6d13393d13311a33]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (dH s2_P 0 2 [0xdd]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := by decide +kernel
def s2_d_3 := dS 4 [0x133]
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
def s3_d_2 := dS 4 [0x133]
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
def s4_d_1 := dS 10 [0xdbe321ead2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s4_P 0 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := by decide +kernel
def s4_d_2 := dS 21 [0x6c1331308393d13311a33]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (dH s4_P 0 2 [0xdd]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := by decide +kernel
def s4_d_3 := dS 4 [0x133]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (dH s4_P 0 4 [0xdddd]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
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
def s5_d_1 := dS 10 [0x28e12027d2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s5_P 0 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := by decide +kernel
def s5_d_2 := dS 22 [0xbc0130a1d136c013d6d013]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (dH s5_P 0 2 [0xdd]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := by decide +kernel
def s5_d_3 := dS 4 [0x133]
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
def s6_d_1 := dS 10 [0x6dd1240d02]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s6_P 0 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := by decide +kernel
def s6_d_2 := dS 20 [0xcc013013c33801301083]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (dH s6_P 0 2 [0xdd]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := by decide +kernel
def s6_d_3 := dS 4 [0x133]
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
def s7_d_2 := dS 4 [0x133]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s7_P 0 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 13599952493558414524
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,16,32,128]
def s8_QM : List Nat := [1,2,64]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 7 5 3 8 4681 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_1 := dS 9 [0x4dd329b12]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s8_P 0 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := by decide +kernel
def s8_d_2 := dS 20 [0x38133d6d133181337133]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (dH s8_P 0 2 [0xdd]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := by decide +kernel
def s8_d_3 := dS 4 [0x133]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (dH s8_P 0 4 [0xdddd]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 12948046500200494
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,32]
def s9_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 4095 4 12 4096 68736258049 281474976710655 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 := dS 5 [0x1354]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s9_P 0 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 110339874523447688
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (1085102592571150095,5,[0,1,3],false) := mkSlice (w := 0) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(1085102592571150095,5,[0,1,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,128,256]
def s10_QM : List Nat := [1,2,4,16,32,64,512,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 8191 3 13 8192 67117057 549755813887 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_5 := dS 5 [0x1354]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s10_P 1 1 [0xeee]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 119910169762726314
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,32,128,256]
def s11_QM : List Nat := [1,4,16,64,512,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 := dS 5 [0x1354]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s11_P 1 1 [0xbe]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 211109453807616750
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,32,64,128,512]
def s12_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 := dS 5 [0x1354]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s12_P 0 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 254457261656114056
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (1085102592571150095,4,[0,3,1],false) := mkSlice (w := 0) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceD := [(1085102592571150095,4,[0,3,1],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,128,256,512]
def s13_QM : List Nat := [1,2,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 4095 4 12 4096 68736258049 281474976710655 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 := dS 5 [0x1354]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s13_P 1 1 [0x6e]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 549447538443290528
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(14757395258967641292,5,[0,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[5,7,8,9,10],[0,1,2,3,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [32,128,256,512,1024]
def s14_QM : List Nat := [1,2,4,8,16,64,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_5 := dS 5 [0x1354]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s14_P 1 1 [0xeee]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 790393795055717112
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
def s15_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,16,32,64,128,512,2048]
def s15_QM : List Nat := [1,2,4,256,1024,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 := dS 5 [0x1354]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s15_P 1 1 [0x6e]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 1772193494897006744
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,4,7,11,12],[0,1,2,5,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,16,128,2048,4096]
def s16_QM : List Nat := [1,2,4,32,64,256,512,1024,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_5 := dS 5 [0x1354]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s16_P 1 1 [0xeee]) s16_cfg (LevelN_nil true s16_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 1925881177268951738
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
def s17_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,4,5,7,9,11,12],[0,2,6,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,16,32,128,512,2048,4096]
def s17_QM : List Nat := [1,4,64,256,1024,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 := dS 5 [0x1354]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s17_P 1 1 [0x6e]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 1945021767747508990
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (6148914691236517205,3,[2,1,3],false) := mkSlice (w := 0) s18_B s3_B s3_L (by decide +kernel)
def s18_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(18374966859414961920,4,[0,1,2],false),(6148914691236517205,3,[2,1,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(1,0,1)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,4,5,6,7,9,11,12],[0,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,16,32,64,128,512,2048,4096]
def s18_QM : List Nat := [1,256,1024,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 4 4 63 10 6 64 18300341342965825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,2,3,4]]
def s18_d_3 := dS 15 [0x87d1a341a30854]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s18_P 4 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 2 = s18_d_3.length := by decide +kernel
def s18_d_4 := dS 20 [0x3801355013085501a354]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 2) (nx := s18_x_3) (dH s18_P 4 8 [0x43d322d0e]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 3 = s18_d_4.length := by decide +kernel
def s18_d_5 := dS 5 [0x1354]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 3) (nx := s18_x_4) (dH s18_P 4 14 [0x1e15e01e1d2d20e0d0e]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 3083886901221665484
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (12297829382473034410,4,[3,1,2],false) := mkSlice (w := 1) s19_B s5_B s5_L (by decide +kernel)
def s19_Z : List SliceD := [(12297829382473034410,4,[3,1,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,6,7,9,11,13],[0,1,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,8,64,128,512,2048,8192]
def s19_QM : List Nat := [1,2,16,32,256,1024,4096,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 := dS 5 [0x1354]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s19_P 1 1 [0x6e]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 9870352142957185274
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s20_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3 := dS 5 [0x1354]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s20_P 0 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 10014469530089851642
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,8,16,32,64,128,512,2048,32768]
def s21_QM : List Nat := [1,4,256,1024,4096,8192,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := []
def s21_d_3 := dS 5 [0x1354]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s21_P 0 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 12172289627275438316
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s22_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_3 := dS 5 [0x1354]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s22_P 0 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 12316407014408104684
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s23_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := []
def s23_d_3 := dS 5 [0x1354]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s23_P 0 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 12461650318627745008
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s24_B s2_B s2_L (by decide +kernel)
def s24_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[4,5,6,7,10,11,13,15],[0,1,2,3,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [16,32,64,128,1024,2048,8192,32768]
def s24_QM : List Nat := [1,2,4,8,256,512,4096,16384]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 := dS 5 [0x1354]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s24_P 1 1 [0x6e]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 12609708415564820222
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192,32768]
def s25_QM : List Nat := [1,256,4096,16384]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 15 12 4 16 18764998447377 281474976710655 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := []
def s25_d_3 := dS 5 [0x1354]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s25_P 0 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 12681204150587666428
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s26_B s8_B s8_L (by decide +kernel)
def s26_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,3,4,5,6,7,8,9,10,11,13,15],[0,1,12,14])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,8,16,32,64,128,256,512,1024,2048,8192,32768]
def s26_QM : List Nat := [1,2,4096,16384]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 15 12 4 16 18764998447377 281474976710655 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 := dS 5 [0x1354]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s26_P 1 1 [0x6e]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 16918030148870662856
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s27_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := []
def s27_d_3 := dS 5 [0x1354]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s27_P 0 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 2146933892685984
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,17,19),(2,1,5),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s28_B s14_B s14_L (by decide +kernel)
def s28_Z : List SliceD := [(71777214294589695,6,[0,1,2,4],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[5,7,13,15,16,17,18],[0,1,2,3,4,6,8,9,10,11,12,14,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [32,128,8192,32768,65536,131072,262144]
def s28_QM : List Nat := [1,2,4,8,16,64,256,512,1024,2048,4096,16384,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_6 := dS 6 [0x13525]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s28_P 1 1 [0x24ee]) s28_cfg (LevelN_nil true s28_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T : Nat := 2871555005232042
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,17,21),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (3689348814741910323,4,[0,3,2,4],false) := mkSlice (w := 0) s29_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (12297829382473034410,4,[4,3,1,2],true) := mkSlice (w := 1) s29_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (16557098929935,3,[0,3,1],false) := mkSlice (w := 0) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (264913582878960,3,[0,3,1],false) := mkSlice (w := 4) s29_B s3_B s3_L (by decide +kernel)
def s29_Z : List SliceD := [(3689348814741910323,4,[0,3,2,4],false),(12297829382473034410,4,[4,3,1,2],true),(16557098929935,3,[0,3,1],false),(264913582878960,3,[0,3,1],false)]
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
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,3,5,7,8,9,12,13,17,19],[0,2,4,6,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,8,32,128,256,512,4096,8192,131072,524288]
def s29_QM : List Nat := [1,4,16,64,1024,2048,16384,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 4 4 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[1,2,3,0,4]]
def s29_d_3 := dS 8 [0xca81d324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s29_P 4 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 1 = s29_d_3.length := by decide +kernel
def s29_d_4 := dS 15 [0x81d03525ca13525]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 1) (nx := s29_x_3) (dH s29_P 4 2 [0x4d]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 2 = s29_d_4.length := by decide +kernel
def s29_d_5 := dS 6 [0x13525]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 2) (nx := s29_x_4) (dH s29_P 4 9 [0xe10e2d3d0e0]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 110489408104860040
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s30_B s16_B s16_L (by decide +kernel)
def s30_Z : List SliceD := [(1085102592571150095,6,[0,1,3,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[3,7,8,11,15,19,23,24],[0,1,2,4,5,6,9,10,12,13,14,16,17,18,20,21,22,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [8,128,256,2048,32768,524288,8388608,16777216]
def s30_QM : List Nat := [1,2,4,16,32,64,512,1024,4096,8192,16384,65536,131072,262144,1048576,2097152,4194304,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_6 := dS 6 [0x13525]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s30_P 1 1 [0x24ee]) s30_cfg (LevelN_nil true s30_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 7 := lowSearch s30_B s30_l_6 (by decide +kernel)

def s31_T : Nat := 120101501965873070
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s31_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s31_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s31_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (6148914691236517205,4,[3,1,4,2],false) := mkSlice (w := 0) s31_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SliceProp true s31_R s31_T (14757395258967641292,4,[4,3,2,0],true) := mkSlice (w := 2) s31_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_5 : SliceProp true s31_R s31_T (18374966859414961920,4,[4,2,1,0],true) := mkSlice (w := 8) s31_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_6 : SliceProp true s31_R s31_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s31_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_7 : SliceProp true s31_R s31_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s31_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_8 : SliceProp true s31_R s31_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s31_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_9 : SliceProp true s31_R s31_T (361700864190383365,3,[3,1,4],false) := mkSlice (w := 0) s31_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_10 : SliceProp true s31_R s31_T (3674993371882992384,3,[4,2,0],true) := mkSlice (w := 8) s31_B s7_B s7_L (by decide +kernel)
def s31_Z : List SliceD := [(1085102592571150095,6,[0,1,3,4],false),(3689348814741910323,5,[0,2,3,4],false),(18446462603027742720,5,[0,1,2,3],false),(6148914691236517205,4,[3,1,4,2],false),(14757395258967641292,4,[4,3,2,0],true),(18374966859414961920,4,[4,2,1,0],true),(217020518514230019,4,[0,3,4],false),(1085086035472220160,4,[0,1,3],false),(3689292520605548544,4,[0,2,3],false),(361700864190383365,3,[3,1,4],false),(3674993371882992384,3,[4,2,0],true)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_10
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(0,[(1,0,1)]),(8,[(1,0,1)]),(0,[(3,0,2)]),(0,[(1,0,2)]),(6,[(0,0,2)]),(0,[(1,0,1),(1,0,2)]),(0,[(3,0,3),(1,0,1)]),(0,[(1,0,1),(0,3,4)]),(0,[(1,0,1),(3,3,4)]),(8,[(3,1,2)]),(6,[(0,1,2)]),(7,[(3,1,2)]),(6,[(2,0,2)])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,2,3,5,7,8,9,10,11,13,15,17,19,21,23,24],[0,4,6,12,14,16,18,20,22,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,4,8,32,128,256,512,1024,2048,8192,32768,131072,524288,2097152,8388608,16777216]
def s31_QM : List Nat := [1,16,64,4096,16384,65536,262144,1048576,4194304,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 24 24 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[9,8,6,7,10,5,4,11,0,13,14,15,12,1,18,19],[21,22,24,43,2,20,27,28,29,39,40,41,42,44,66,3],[16,17,23,26,30,32,34,36,37,38,48,49,53,54,58,59],[60,68,69,74]]
def s31_d_3 := dS 8 [0x5dd1a524]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s31_P 24 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
def s31_x_3 := toC16 s31_d_3
theorem s31_n_3 : 1 = s31_d_3.length := by decide +kernel
def s31_d_4 := dS 233 [0x25d6ee5255dd0152500ae1525012ee525acd00d0125013ee525067d08525108502d2501085a0e503e0152509d8cd0525e1e008e7d5500820ee7d55010820e5501a25d5250dce35251a3502d25072d1afad5501afad5257cd072d355c8d087d355c8d01a0855072d1a08550172dfad550172d0855]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 1) (nx := s31_x_3) (dH s31_P 24 8 [0x8a8b1ad2a1a2a2]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_x_4 := toC16 s31_d_4
theorem s31_n_4 : 25 = s31_d_4.length := by decide +kernel
def s31_d_5 := dS 508 [0x125d525067d352502a13526013502d260135a0e5acd0152526e013526280130a56d9d0135267c013526012c52506de3525685801326580130a260f81352676d01352601354c501354c2601b1d5250bbe35250135d8260130a62681d00d0132600d013db26b3d01352601d1d52502de352568010852601080a52619d01085268cd01085260108595d2681d010852601085db2609d008525008e7d5250108e7d5262801085265801085260108562618580352618008525012ce352601ead5256801a352601a30a526c8d01a355072d1a355072d1a35267cd01a3526087d1a35262801a35265801a352601a3562601a085250172d3550187d3526011a08526]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 25) (nx := s31_x_4) (dH s31_P 24 154 [0xe4dd9a4cb0e7a2b4609a161bbb0e6a0b16baba61e43b2662fad61fa0e0163e0666e0d1600e403ee01d13e0664e0d2d0d3fb0a93dd0d01e202772dd2a2a4e23d3e20e024e0dd60d6da0e5aca1e161ea60e4ad114a9b0e10ddd7b6bdd001e21ad160e1a61a8a1603d2]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_x_5 := toC16 s31_d_5
theorem s31_n_5 : 58 = s31_d_5.length := by decide +kernel
def s31_d_6 := dS 119 [0x680135260130a52681d0135260135db2628013526c801352658013526ca013526013562600d0135260108525180352593d01352601a3525011a3526]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 58) (nx := s31_x_5) (dH s31_P 24 395 [0x10e530e4338c533c1eb153e3d3551e1d0e405d05110e57e35e1339c17c6c4b0d032c1db1e10e40e245c21c161e13e20e46402e1d151e1d53e211e42e2d55054c20c161d2e3033b1ab00d554b1e33e100e10e0112e010d5501e3d0e01e1d11e0dd99505099a1bead11d000e922660e400e40054e0dd00e11e520e0d00220e4d61e0511d5d001e0a1e40a0a590e500a2b4da00dd0e0552e0d1109020e0d000e200d61e0d33dd330d0d02a332d2d20d2dd2d330d0d00e20b20ca8a21e15e21e1d4400e2d01ee27111e01002e1d5501e2d000e70e0d11d5e76d11dd6d6d3e7d110d0d0700d01e22e1d16655d1e21e16161e20022d2e15b11]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_x_6 := toC16 s31_d_6
theorem s31_n_6 : 15 = s31_d_6.length := by decide +kernel
def s31_d_7 := dS 6 [0x13525]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_7 : LevelN true s31_T 7 s31_d_7 := levelStep_fast (nl := 15) (nx := s31_x_6) (dH s31_P 24 33 [0xd11d5e81e1d3ad3a3e8daaaaddddd0e8d88d3addd3a]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 8 := lowSearch s31_B s31_l_7 (by decide +kernel)

def s32_T : Nat := 254659777954102200
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s32_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (1085102592571150095,5,[0,3,4,1],false) := mkSlice (w := 0) s32_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s32_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (6148914691236517205,4,[3,2,4,1],false) := mkSlice (w := 0) s32_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (17361641481138401520,4,[4,3,1,0],true) := mkSlice (w := 4) s32_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (18374966859414961920,4,[4,1,2,0],true) := mkSlice (w := 8) s32_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s32_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_7 : SliceProp true s32_R s32_T (1085086035472220160,4,[0,3,1],false) := mkSlice (w := 16) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_8 : SliceProp true s32_R s32_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s32_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_9 : SliceProp true s32_R s32_T (1095216660735,3,[0,2,1],false) := mkSlice (w := 0) s32_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_10 : SliceProp true s32_R s32_T (16557098929935,3,[0,3,1],false) := mkSlice (w := 0) s32_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_11 : SliceProp true s32_R s32_T (67555025218437360,3,[4,1,0],true) := mkSlice (w := 4) s32_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_12 : SliceProp true s32_R s32_T (1229782938247303441,3,[3,2,4],false) := mkSlice (w := 0) s32_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_13 : SliceProp true s32_R s32_T (2459565876494606882,3,[3,2,4],false) := mkSlice (w := 1) s32_B s3_B s3_L (by decide +kernel)
def s32_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false),(1085102592571150095,5,[0,3,4,1],false),(18446462603027742720,5,[0,1,2,3],false),(6148914691236517205,4,[3,2,4,1],false),(17361641481138401520,4,[4,3,1,0],true),(18374966859414961920,4,[4,1,2,0],true),(723401728380766730,4,[1,3,4],false),(1085086035472220160,4,[0,3,1],false),(12297641735351828480,4,[1,2,3],false),(1095216660735,3,[0,2,1],false),(16557098929935,3,[0,3,1],false),(67555025218437360,3,[4,1,0],true),(1229782938247303441,3,[3,2,4],false),(2459565876494606882,3,[3,2,4],false)]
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
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(7,[(0,0,2)]),(0,[(1,0,1)]),(0,[(1,0,2)]),(0,[(3,0,2)]),(6,[(0,0,2)]),(0,[(1,0,1),(1,0,2)]),(0,[(3,0,3),(1,0,1)]),(0,[(1,0,1),(0,3,4)]),(0,[(1,0,1),(3,3,4)]),(6,[(0,1,2)]),(8,[(3,1,2)]),(6,[(2,0,2)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[3,4,5,7,8,9,11,12,13,15,19,23,24,25],[0,1,2,6,10,14,16,17,18,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [8,16,32,128,256,512,2048,4096,8192,32768,524288,8388608,16777216,33554432]
def s32_QM : List Nat := [1,2,4,64,1024,16384,65536,131072,262144,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 26 26 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[12,6,11,7,9,10,8,15,5,0,16,1,3,17,13,14],[32,2,18,33,34,36,37,4,19,20,21,22,23,24,25,29],[30,31,35,38,39,40,41,45,46,50,51,52,55,58]]
def s32_d_4 := dS 109 [0x15ee5257125d525767d35251351bd25713554d5dcd73525cc81d7525dbd713c557155d3c5571355d55d1e71a95571efda955713efd55]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s32_P 26 2 [0x4b8a]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 13 = s32_d_4.length := by decide +kernel
def s32_d_5 := dS 360 [0x125d5250167d35260135362f266cd1352501ebe3526013554d5dcd01352697e135250124d525c7e1352519d90132601359c501dad5250130adb2668e135250110e525cc81d01526cc015db2668013c526dbd013c550155d3c550155d3c526f2d013c526013c5db26c9d13c52501355d55c9d13525687135267130a526d971352671352926f2d71352681d7135267135db26cc71525713c5257133c5268a7135264a713526713588269b7152571a9525713a9526]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 13) (nx := s32_x_4) (dH s32_P 26 142 [0x523bca1210ba2101e25e011210322baa29a10011e0225e01e52e00e4a6e0221e06a0110d0e233221b7b3323221e3220b6b3fa0110ea22111e7220e528a5b3e01d0d0d6dd066a0a3ad01e101771dd5a5a4e16d3e10e01dd001e16d1]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_x_5 := toC16 s32_d_5
theorem s32_n_5 : 43 = s32_d_5.length := by decide +kernel
def s32_d_6 := dS 119 [0x680135260130a526d901352601352926f2d0135260481352681d013526190135260135db26010d13526cc01525bc013526013c5250133c526713525]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 43) (nx := s32_x_5) (dH s32_P 26 312 [0x331e5483fb6cb223e3d0e504d01e64e47e5322c20d5522d23e6bb0e32e23c2120e1ab0e32e202d01e12e3d323e33e2d22082124e19b44330e5eb0e6ca3e43e3d042e62e50e03e41e3d27e00e40221c20e3aba0e44e288d020e122d884e0d400e31e81100d25e083348d002881220e800cdb2e0ad81e0a8b2e20e03e410e2d27e05e3d0d09e1aa8e176e12e00e32e2774e0d3322d33dd1e2d33020d20e19e7d770e09a02e3d32e21e32e23e104e1dda3e16ad66d5a661d1d1d660d0d0d10dd1d662ad2ad2ad12add1e1]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_x_6 := toC16 s32_d_6
theorem s32_n_6 : 15 = s32_d_6.length := by decide +kernel
def s32_d_7 := dS 6 [0x13525]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := levelStep_fast (nl := 15) (nx := s32_x_6) (dH s32_P 26 28 [0xd33d1e3d1ad1ad7a7adddddd1addd1ade9d9]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 8 := lowSearch s32_B s32_l_7 (by decide +kernel)

def s33_T : Nat := 549623460303775648
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,0,8),(4,13,29)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s33_B s16_B s16_L (by decide +kernel)
def s33_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[5,7,8,9,10,13,15,21,23,24,25,26],[0,1,2,3,4,6,11,12,14,16,17,18,19,20,22,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [32,128,256,512,1024,8192,32768,2097152,8388608,16777216,33554432,67108864]
def s33_QM : List Nat := [1,2,4,8,16,64,2048,4096,16384,65536,131072,262144,524288,1048576,4194304,134217728,268435456,536870912,1073741824,2147483648]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_6 := dS 6 [0x13525]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s33_P 1 1 [0x24ee]) s33_cfg (LevelN_nil true s33_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 7 := lowSearch s33_B s33_l_6 (by decide +kernel)

def s34_T : Nat := 9842823386858306488
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (67555025218437360,4,[4,1,0],true) := mkSlice (w := 4) s34_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s34_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (17361376567555522560,4,[3,0,1],true) := mkSlice (w := 20) s34_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (1080880403494997760,3,[4,1,0],true) := mkSlice (w := 8) s34_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (1229782938247303441,3,[2,3,4],false) := mkSlice (w := 0) s34_B s3_B s3_L (by decide +kernel)
def s34_Z : List SliceD := [(67555025218437360,4,[4,1,0],true),(71776119077928960,4,[0,1,2],false),(17361376567555522560,4,[3,0,1],true),(1080880403494997760,3,[4,1,0],true),(1229782938247303441,3,[2,3,4],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_4
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[3,4,5,7,8,9,11,12,13,15,19,20,23,27,31],[0,1,2,6,10,14,16,17,18,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [8,16,32,128,256,512,2048,4096,8192,32768,524288,1048576,8388608,134217728,2147483648]
def s34_QM : List Nat := [1,2,4,64,1024,16384,65536,131072,262144,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 5 5 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0,4,1,2,3]]
def s34_d_5 := dS 22 [0xf2d01355013db25cc01525]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s34_P 5 14 [0x220e10e3441224e12e]) s34_cfg (LevelN_nil true s34_T 4) rfl rfl (by decide +kernel)
def s34_x_5 := toC16 s34_d_5
theorem s34_n_5 : 3 = s34_d_5.length := by decide +kernel
def s34_d_6 := dS 6 [0x13525]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 3) (nx := s34_x_5) (dH s34_P 5 15 [0xbe0d5e2d00d6e34e02e1]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 7 := lowSearch s34_B s34_l_6 (by decide +kernel)

def s35_T : Nat := 9870482984840921082
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,25,27),(2,0,4),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s35_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s35_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s35_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_3 : SliceProp true s35_R s35_T (1229782938247303441,3,[2,3,4],false) := mkSlice (w := 0) s35_B s3_B s3_L (by decide +kernel)
def s35_Z : List SliceD := [(1085102592571150095,4,[0,1,3,4],false),(14757395258967641292,4,[0,2,3,4],false),(18446462603027742720,4,[0,1,2,3],false),(1229782938247303441,3,[2,3,4],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_3
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,20,21,22,23,27,31],[0,2,16,18,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,134217728,2147483648]
def s35_QM : List Nat := [1,4,65536,262144,16777216,33554432,67108864,268435456,536870912,1073741824]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 4 4 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[3,2,0,1,4]]
def s35_d_3 := dS 7 [0x10a294]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s35_P 4 0 []) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide +kernel)
def s35_x_3 := toC16 s35_d_3
theorem s35_n_3 : 1 = s35_d_3.length := by decide +kernel
def s35_d_4 := dS 14 [0x130a550152925]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 1) (nx := s35_x_3) (dH s35_P 4 2 [0x4d]) s35_cfg s35_l_3 s35_n_3 rfl (by decide +kernel)
def s35_x_4 := toC16 s35_d_4
theorem s35_n_4 : 2 = s35_d_4.length := by decide +kernel
def s35_d_5 := dS 6 [0x13525]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 2) (nx := s35_x_4) (dH s35_P 4 9 [0x1d2d1132e0]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 6 := lowSearch s35_B s35_l_5 (by decide +kernel)

def s36_T : Nat := 12316500421356879840
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (71777214294589695,4,[1,2,0,4],false) := mkSlice (w := 0) s36_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_1 : SliceProp true s36_R s36_T (3689348814741910323,4,[0,3,2,4],false) := mkSlice (w := 0) s36_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_2 : SliceProp true s36_R s36_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s36_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_3 : SliceProp true s36_R s36_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s36_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_4 : SliceProp true s36_R s36_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s36_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_5 : SliceProp true s36_R s36_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s36_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_6 : SliceProp true s36_R s36_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s36_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_7 : SliceProp true s36_R s36_T (1085086035472220160,3,[0,1,3],false) := mkSlice (w := 16) s36_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_8 : SliceProp true s36_R s36_T (5787213827046133840,3,[1,3,4],false) := mkSlice (w := 4) s36_B s3_B s3_L (by decide +kernel)
def s36_Z : List SliceD := [(71777214294589695,4,[1,2,0,4],false),(3689348814741910323,4,[0,3,2,4],false),(17361641481138401520,4,[0,1,3,4],false),(18446462603027742720,4,[0,1,2,3],false),(361700864190383365,4,[1,3,4],false),(868082074056920076,4,[0,3,4],false),(4919131752989213764,4,[2,3,4],false),(1085086035472220160,3,[0,1,3],false),(5787213827046133840,3,[1,3,4],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_8
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(4,[(2,0,1)]),(6,[(1,0,1)]),(6,[(1,0,2)]),(5,[(3,0,1)]),(5,[(3,0,2)])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[5,6,7,8,9,10,11,12,13,14,15,18,19,21,22,23,25,27,29,31],[0,1,2,3,4,16,17,20,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [32,64,128,256,512,1024,2048,4096,8192,16384,32768,262144,524288,2097152,4194304,8388608,33554432,134217728,536870912,2147483648]
def s36_QM : List Nat := [1,2,4,8,16,65536,131072,1048576,16777216,67108864,268435456,1073741824]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 14 14 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[6,5,0,7,4,8,1,10,9,2,3,12,14,15,16,35],[18,19,21,23,25,26,31,32,33,34,39,40,43,11,13,17],[20,24,29,30,37,38,41,45,46,47,49,50,51,52,53,54],[55,56,59,60,61,64,65,71,72,75,76,81,83,87]]
def s36_d_3 := dS 42 [0x30ac0e478e1524f6d124d5489e5292419ea962f24]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_3 : LevelN true s36_T 3 s36_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s36_P 14 0 []) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide +kernel)
def s36_x_3 := toC16 s36_d_3
theorem s36_n_3 : 5 = s36_d_3.length := by decide +kernel
def s36_d_4 := dS 320 [0x4fd30a55035c0e25ebde6d15250130e29250ad15292523e0ad1525f6d481355e3e015250130a6a5d8d0124d550124d0a55d2e0152519bdd3525035bee25190292b2d519ec5292519e6d5292519ec352519e9d529251956dea52519ea529251929dea5251918eea525ea359c25ea3dad5251929d0525ea15292529dea1525680db2925ec5db292588e0152519036b25c2e01525190c7d5251906292528162925]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 5) (nx := s36_x_3) (dH s36_P 14 11 [0x6add4add87d74]) s36_cfg s36_l_3 s36_n_3 rfl (by decide +kernel)
def s36_x_4 := toC16 s36_d_4
theorem s36_n_4 : 36 = s36_d_4.length := by decide +kernel
def s36_d_5 := dS 700 [0x2a13526019de52506be3525f6d135250f6d1352686d01352668013526015a62f2546d03525013502d260c0130a56f2e0135260130a57bd604fd3525bdd13525013c1d526017d352556d68015260152925ebd015292601554d2926680152926015292b2d6005d152926ec152925e6d152925013554d26ec1352526d0130a5626d0152926013530e260ad13525d8d0481356048130a5604815292601356a260124d525196803526190352b2d6190c035261903527bd61956d052519052925190352926190359c26190352572f61903dad52619e9d352519ea3525190ea352619015292601359c26ea1352568035db26035db2b2d605db2925c4d0135260110e5251903525682801356280135b2d628015292619280352601356b2601c7d5252801c7d526e2e013526680135f0d6015292f0d6190352f0d6580129250f81352601dde5255903525a80135260135d8260162925015629261903562628135626]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_5 : LevelN true s36_T 5 s36_d_5 := levelStep_fast (nl := 36) (nx := s36_x_4) (dH s36_P 14 244 [0x6e20e32232b22151e2551e266150e1610c3d156d12e535ab4b551e210e21e5fb8a5a744fa6b1e5d54477ea75e5245da1a5502eb4db0d063d0660d31b0dcb00bd50d1506ddd5613e55ad0d61120e189b2d11dd23a11ca8b1d0baaa8d2e06ddddd6066d00d88779a21ad0660e1ad1a068a211d20e12d0e74e20e602ad526a14a15dd5d3b55150e7422772e2551e26615112a0e5223a72dd3]) s36_cfg s36_l_4 s36_n_4 rfl (by decide +kernel)
def s36_x_5 := toC16 s36_d_5
theorem s36_n_5 : 80 = s36_d_5.length := by decide +kernel
def s36_d_6 := dS 162 [0x68013526d8d01352601352b2d60130a5260c013526013527bd6d901352656d0152501529250135292626d01352604813526190352519013526035db25010d135262801352601352f0d6580135260135626]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_6 : LevelN true s36_T 6 s36_d_6 := levelStep_fast (nl := 80) (nx := s36_x_5) (dH s36_P 14 494 [0x323200feec7c1bfaba220e3551600607ad0321e3223ac2230e210e3d0e3d630e0330033dd2e303fe0e322e3dc03366c0bd330ea32332d0e202fe01fe0e2121d251cc9c0e2d26020220d03d2e355c141e3530e50e12e511d3323d4e352e1d314c0e1d37e4111e244d330e2fc55d120e03e5d3322e13c1e101ee4d7e19d9dd2d21e1bc18c199d12c2bbb12da4aa4d0e5d49a245b4a77114933d1191910e26e11c2e1d99e43d1d01e62e026d1e30e61e0d066dd1d033662e126d21e1d11e65e0d2d2d1d12d1dd1ca07b0203a1e80d6d61e16d1d06dd01d06061e0661e11e0d3362e10e61e0d0663e0d2d205a9e1d11de01e200d3323e1d122d661e0dd0e4d00d0e03002a42e027ad21e4d4d41e03300d332d5e3d3e0d00a00a0e044d2420e02440e0d0a0a23e4d422d023e02d0a0ad5e4dd41e0d0d00e20e0]) s36_cfg s36_l_5 s36_n_5 rfl (by decide +kernel)
def s36_x_6 := toC16 s36_d_6
theorem s36_n_6 : 20 = s36_d_6.length := by decide +kernel
def s36_d_7 := dS 6 [0x13525]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_7 : LevelN true s36_T 7 s36_d_7 := levelStep_fast (nl := 20) (nx := s36_x_6) (dH s36_P 14 37 [0xddddd1d1dd1dd11d0d0ddd0d1e1d0d0d0d1e42e0]) s36_cfg s36_l_6 s36_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 8 := lowSearch s36_B s36_l_7 (by decide +kernel)

def stop_T : Nat := 6061094583766408
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8),(4,0,16),(5,8,40)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (1085102592571150095,8,[1,0,3,4,5],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (14757395258967641292,8,[0,3,2,4,5],false) := mkSlice (w := 2) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (18446462603027742720,8,[5,2,3,0,1],true) := mkSlice (w := 16) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (4294967295,7,[1,0,4,3,2],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (71777214294589695,7,[1,2,0,4,5],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (17361641481138401520,7,[0,1,3,4,5],false) := mkSlice (w := 4) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (18446744069414584320,7,[1,2,0,3,4],false) := mkSlice (w := 32) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (6148914691236517205,6,[4,5,1,3,2],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (18374966859414961920,6,[5,4,2,0,1],true) := mkSlice (w := 8) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (67555025218437360,6,[0,1,4,5],false) := mkSlice (w := 4) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (868082074056920076,6,[0,3,4,5],false) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (17361641477096079360,6,[0,1,3,4],false) := mkSlice (w := 36) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (4294901760,5,[2,3,0,1],true) := mkSlice (w := 16) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (57421771435671756,5,[0,2,4,5],false) := mkSlice (w := 2) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (71776119077928960,5,[5,2,0,1],true) := mkSlice (w := 16) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (17361376567555522560,5,[5,3,0,1],true) := mkSlice (w := 20) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (67555025202708480,5,[0,1,4],false) := mkSlice (w := 36) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (217020518514230019,4,[4,3,5,0],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (1085086035472220160,4,[5,0,3,1],true) := mkSlice (w := 16) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (4919131752989213764,4,[4,3,5,2],false) := mkSlice (w := 2) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (6148820867675914240,4,[3,2,1,5],true) := mkSlice (w := 16) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (14699973487531969536,4,[5,4,2,0],true) := mkSlice (w := 10) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (18374686483949813760,4,[5,2,0,1],true) := mkSlice (w := 24) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (15728880,4,[0,1,4],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (16711680,4,[2,0,1],true) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (4042260480,4,[3,0,1],true) := mkSlice (w := 20) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (3377751260921868,4,[0,4,5],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (4222189075169280,4,[1,4,0],false) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (57421771422302208,4,[0,2,4],false) := mkSlice (w := 34) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (67553994426286080,4,[5,0,1],true) := mkSlice (w := 20) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (868082073854803968,4,[0,3,4],false) := mkSlice (w := 34) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (3855,3,[1,3,0],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (65280,3,[2,0,1],true) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (983055,3,[1,4,0],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (286331153,3,[4,3,2],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (4278190080,3,[2,0,1],true) := mkSlice (w := 24) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (16492674420480,3,[5,0,1],true) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (57420895262343168,3,[5,2,0],true) := mkSlice (w := 18) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (72340172838076673,3,[4,3,5],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (289360691352306692,3,[4,3,5],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (71777214277877760,6,[1,2,0,4],false) := mkSlice (w := 32) stop_B s14_B s14_L (by decide +kernel)
def stop_Z : List SliceD := [(1085102592571150095,8,[1,0,3,4,5],false),(14757395258967641292,8,[0,3,2,4,5],false),(18446462603027742720,8,[5,2,3,0,1],true),(4294967295,7,[1,0,4,3,2],false),(71777214294589695,7,[1,2,0,4,5],false),(17361641481138401520,7,[0,1,3,4,5],false),(18446744069414584320,7,[1,2,0,3,4],false),(6148914691236517205,6,[4,5,1,3,2],false),(18374966859414961920,6,[5,4,2,0,1],true),(67555025218437360,6,[0,1,4,5],false),(868082074056920076,6,[0,3,4,5],false),(17361641477096079360,6,[0,1,3,4],false),(4294901760,5,[2,3,0,1],true),(57421771435671756,5,[0,2,4,5],false),(71776119077928960,5,[5,2,0,1],true),(17361376567555522560,5,[5,3,0,1],true),(67555025202708480,5,[0,1,4],false),(217020518514230019,4,[4,3,5,0],false),(1085086035472220160,4,[5,0,3,1],true),(4919131752989213764,4,[4,3,5,2],false),(6148820867675914240,4,[3,2,1,5],true),(14699973487531969536,4,[5,4,2,0],true),(18374686483949813760,4,[5,2,0,1],true),(15728880,4,[0,1,4],false),(16711680,4,[2,0,1],true),(4042260480,4,[3,0,1],true),(3377751260921868,4,[0,4,5],false),(4222189075169280,4,[1,4,0],false),(57421771422302208,4,[0,2,4],false),(67553994426286080,4,[5,0,1],true),(868082073854803968,4,[0,3,4],false),(3855,3,[1,3,0],false),(65280,3,[2,0,1],true),(983055,3,[1,4,0],false),(286331153,3,[4,3,2],false),(4278190080,3,[2,0,1],true),(16492674420480,3,[5,0,1],true),(57420895262343168,3,[5,2,0],true),(72340172838076673,3,[4,3,5],false),(289360691352306692,3,[4,3,5],false),(71777214277877760,6,[1,2,0,4],false)]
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
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(2,[(0,3,4)]),(0,[(0,0,1)]),(2,[(3,3,4)]),(1,[(1,0,2)]),(2,[(1,1,3)]),(2,[(2,1,3)]),(1,[(1,0,1)]),(0,[(1,1,2)]),(2,[(1,2,3)]),(1,[(2,0,1)]),(0,[(2,1,2)]),(2,[(3,2,3)]),(1,[(3,0,1)]),(2,[(2,2,3)]),(0,[(3,1,2)]),(1,[(0,0,3)]),(0,[(0,1,3)]),(1,[(3,0,3)]),(0,[(3,1,3)]),(1,[(0,0,4)]),(0,[(0,1,4)]),(2,[(1,0,3)]),(2,[(3,0,3)]),(1,[(3,0,4)]),(0,[(3,1,4)]),(2,[(3,2,4)]),(2,[(3,0,4)]),(1,[(3,1,3)]),(0,[(3,2,3)]),(1,[(0,3,4)]),(0,[(0,3,4)]),(9,[(0,0,1)]),(11,[(0,0,1)]),(2,[(0,3,4),(2,1,5)]),(0,[(0,0,1),(1,2,5)]),(8,[(0,3,4)]),(2,[(0,3,4),(1,2,5)]),(0,[(0,0,1),(2,2,5)]),(0,[(0,0,1),(2,3,5)]),(2,[(0,3,4),(1,0,5)]),(3,[(3,1,4)]),(0,[(0,0,1),(1,1,2)]),(3,[(1,1,3)]),(0,[(3,1,2),(0,0,1)]),(1,[(1,0,3)]),(6,[(3,2,4)]),(0,[(3,1,3),(0,0,1)]),(2,[(3,2,4),(0,3,4)]),(7,[(2,0,3)]),(0,[(3,2,3),(0,0,1)]),(7,[(3,1,3)]),(5,[(3,0,1)]),(2,[(3,3,4),(3,0,5)]),(9,[(3,0,1)]),(2,[(3,3,4),(1,1,3)]),(11,[(3,0,1)]),(2,[(3,3,4),(2,1,3)]),(2,[(3,3,4),(1,2,3)]),(2,[(3,3,4),(2,2,3)]),(1,[(2,0,3)]),(1,[(1,0,2),(1,0,1)]),(8,[(1,2,3)]),(2,[(1,1,3),(1,2,3)]),(1,[(3,0,1),(1,0,2)]),(11,[(0,0,3)]),(1,[(1,0,2),(3,0,3)]),(11,[(3,0,3)]),(11,[(0,1,3)]),(1,[(3,1,3),(1,0,2)]),(10,[(1,0,1)]),(10,[(3,0,2)]),(0,[(1,1,3)]),(2,[(2,1,3),(1,2,3)]),(2,[(2,1,3),(2,2,3)]),(2,[(2,1,3),(1,0,3)]),(2,[(3,2,4),(2,1,3)]),(2,[(3,0,4),(2,1,3)]),(2,[(2,1,3),(1,0,2)]),(1,[(3,0,3),(1,0,1)]),(2,[(1,2,3),(0,4,5)]),(1,[(1,0,1),(0,3,5)]),(40,[(0,2,3)]),(40,[(3,2,3)]),(1,[(1,0,1),(0,4,5)]),(0,[(1,1,2),(0,4,5)]),(2,[(1,2,3),(0,0,5)]),(2,[(1,2,3),(3,0,5)]),(2,[(1,2,3),(1,0,3)]),(2,[(3,0,3),(1,2,3)]),(0,[(3,1,4),(1,1,2)]),(1,[(3,0,4),(1,0,1)]),(0,[(1,1,2),(0,0,5)]),(2,[(3,0,4),(1,2,3)]),(1,[(1,0,1),(3,4,5)]),(0,[(1,1,2),(3,4,5)]),(1,[(0,3,4),(1,0,1)]),(2,[(3,2,3),(2,4,5)]),(1,[(2,0,1),(1,2,5)]),(2,[(3,2,3),(2,1,5)]),(1,[(2,0,1),(2,3,5)]),(1,[(3,0,1),(3,0,3)]),(0,[(3,1,2),(3,1,3)]),(1,[(0,0,3),(1,2,5)]),(1,[(0,0,3),(1,1,5)]),(0,[(0,1,3),(1,2,5)]),(3,[(3,1,2)]),(1,[(3,1,3),(0,0,3)]),(2,[(1,3,4)]),(1,[(3,0,3),(0,4,5)]),(1,[(0,3,4),(3,0,3)]),(2,[(2,3,4)]),(2,[(0,1,4)]),(1,[(1,1,3)]),(2,[(1,2,4)]),(10,[(1,0,2)]),(2,[(0,1,3)]),(16,[(0,0,1)]),(30,[(1,0,1)]),(0,[(0,0,1),(1,2,5),(3,4,6)]),(2,[(0,3,4),(1,2,4)]),(8,[(0,3,4),(1,2,3)]),(0,[(0,0,1),(1,1,2),(3,4,6)]),(0,[(3,1,2),(3,1,3),(0,0,1)]),(11,[(3,0,1),(1,0,2)]),(2,[(3,3,4),(1,1,3),(1,2,3)]),(16,[(3,0,1)]),(2,[(3,0,4),(3,3,4)]),(11,[(1,0,2),(0,3,4)]),(11,[(1,0,2),(2,3,4)]),(25,[(1,0,1)]),(16,[(0,0,2)]),(0,[(0,0,1),(1,1,3)]),(16,[(3,0,2)]),(1,[(1,0,2),(1,0,1),(0,4,6)]),(1,[(1,0,2),(2,1,5)]),(1,[(1,0,2),(1,0,1),(3,4,6)]),(2,[(1,1,3),(1,2,3),(3,0,6)]),(2,[(1,1,3),(1,3,4)]),(1,[(1,0,2),(1,1,5)]),(1,[(1,0,2),(2,3,5)]),(9,[(1,0,1)]),(1,[(1,0,2),(1,1,3)]),(11,[(3,2,3),(0,1,3)]),(1,[(3,0,2),(1,0,1),(0,4,6)]),(2,[(2,1,3),(1,2,3),(1,0,3)]),(2,[(2,1,3),(1,2,3),(0,0,6)]),(2,[(2,1,3),(1,2,3),(3,0,6)]),(24,[(2,0,1)]),(1,[(1,0,1),(0,4,5),(1,2,6)]),(1,[(1,0,1),(0,4,5),(2,2,6)]),(6,[(1,2,4)]),(40,[(2,2,3)]),(10,[(1,0,1),(0,3,4)]),(1,[(1,0,3),(1,0,1)]),(2,[(1,2,3),(3,4,5)]),(10,[(1,0,2),(1,0,1)]),(0,[(1,1,3),(1,1,2)]),(1,[(1,0,1),(3,4,5),(0,3,5)]),(11,[(1,0,3)]),(40,[(1,2,3)]),(2,[(3,0,4),(1,2,5)]),(9,[(2,0,1)]),(16,[(2,0,1)]),(7,[(3,1,3),(2,0,3)]),(0,[(0,0,1),(1,1,2),(0,4,6)]),(11,[(1,1,2),(1,0,4)]),(11,[(1,1,2),(0,3,4)]),(11,[(1,1,2),(2,3,4)]),(0,[(0,0,1),(1,2,5),(0,4,6)]),(16,[(0,1,2)]),(16,[(1,0,2)]),(26,[(0,1,2)]),(11,[(2,0,3),(1,0,2)]),(27,[(0,0,2)]),(28,[(1,0,1)]),(9,[(2,0,1),(2,2,4)]),(9,[(3,0,1),(2,2,4)]),(29,[(3,0,1)]),(40,[(1,2,3),(0,0,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,7,8,10,11,15,16,18,19,20,23,24,26,27,31,35,39,43,47,48,50,52],[0,1,2,4,5,6,9,12,13,14,17,21,22,25,28,29,30,32,33,34,36,37,38,40,41,42,44,45,46,49,51,53,54,55,56,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,128,256,1024,2048,32768,65536,262144,524288,1048576,8388608,16777216,67108864,134217728,2147483648,34359738368,549755813888,8796093022208,140737488355328,281474976710656,1125899906842624,4503599627370496]
def stop_QM : List Nat := [1,2,4,16,32,64,512,4096,8192,16384,131072,2097152,4194304,33554432,268435456,536870912,1073741824,4294967296,8589934592,17179869184,68719476736,137438953472,274877906944,1099511627776,2199023255552,4398046511104,17592186044416,35184372088832,70368744177664,562949953421312,2251799813685248,9007199254740992,18014398509481984,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 219 219 4398046511103 22 42 4398046511104 (ofL [4398046511105,16777216,281474976710720,1073741824,18014398509486080,68719476736,262144,4398046511105,16777216,281474976710720,1073741824,18014398509486080,68719476736,262144,4398046511105,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,16777215]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[16,34,32,38,29,28,36,7,24,26,25,30,8,39,20,23],[10,31,46,48,37,3,71,109,82,88,156,169,157,93,21,42],[27,57,172,47,121,43,35,100,52,170,187,2,126,90,40,122],[1,45,80,124,53,101,22,165,75,49,123,44,51,33,110,58],[63,55,67,61,56,0,133,112,145,203,125,72,140,102,98,144],[69,105,64,119,50,59,62,76,106,127,180,54,68,70,199,113],[60,99,120,143,74,95,66,84,97,134,147,152,65,104,131,178],[94,154,160,186,118,81,136,139,191,41,92,173,192,5,148,96],[128,209,78,86,129,141,18,107,132,163,222,73,153,179,210,219],[220,150,212,91,344,151,185,202,221,244,252,79,108,114,164,182],[316,320,351,9,177,223,226,228,231,232,248,250,342,14,15,87],[146,176,188,224,230,321,326,345,346,349,481,483,535,702,138,181],[205,225,229,238,245,246,251,317,319,324,343,348,352,436,474,491],[492,494,617,629,704,918,17,111,135,137,175,239,241,242,243,253],[255,256,258,268,271,286,288,293,306,308,315,318,325,327,329,330],[332,335,339,341,350,353,373,380,383,395,401,411,493,495,527,528],[616,623,647,705,823,902,903,909,11,83,142,155,190,197,198,211],[227,237,249,254,261,280,284,289,300,323,333,340,347,354,361,372],[374,379,393,399,413,414,440,450,452,461,462,463,475,488,489,490],[504,529,532,533,539,540,544,545,555,560]]
def stop_d_3 := dS 10 [0x7842d48084]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (dH stop_P 219 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 1 = stop_d_3.length := by decide +kernel
def stop_d_4 := dS 144 [0x7843d08689543d3689b9543d086894541e0e3db8085780b833d08539d0e3db845780b833d3522d0b833d4500e52c5d457842d04835a87bb3457842d1082578a874808542d4808645]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 1) (nx := stop_x_3) (dH stop_P 219 2 [0x1ed]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 14 = stop_d_4.length := by decide +kernel
def stop_d_5 := dS 1448 [0x80da139602a7ed15e5d602a160e2e5d60109e62f25380da1689601668d2f0d601668d2d72f678e8d3801263899016896783802a1260b8ffd58de92632d0e3db8084632d0b808772f460e3db808e9460e3d108e94632d28b808246077d08e924612da8010846017fd0864678a804810860b8d7d98626aedb8086246b0deb008246b0d0b833d0846b0d0b808672f460b833d0864632db80844d246b0d00844d246033d10864678280108d860e3db83e946077d3e9246b0deb032460b833d364686d13574d46e8c96818036e86801374d618f813f1d464b18108092678a818108267818108d82678186908626b0d180862460f81390e46fb0f813460bfd52c5d46687047d34606d687048366866d70484658287bb346a8587fc34670f8bb3460abbb3246582848ab3460f81aadab360b0f8ab346fc0f8ab3460f848ab34601aadab3a2d60b0ab3a2d462859ab32466870bb346287bb354670f836a467842d0132678a870483642d0483646a850d04834650d0320d246786870483672a483646a8587483467bb3624628708e924678a871082642d1086246787108d8267874808626a874808646708620d246eb708624650d1089862650d48086246a87480854668748086467089c624678c03b0e4678c036a460188862f255a0108ac265a90d7048365ac3d013265a68704836c3d048388460188b62f255a90d01a9265a01a9ac26,0x86d04d13546100e52fa4651e014d3526e868004d136c9680da136c92dd05795c9048d27959cd01ad15460109f62f252be868490364ba84901364b68490136a85903f1d46a8062d3f1d467801375d896789a13dfe89678f3e368980d67843d368980d67883d13680d678043d36896789a13680d678043d36267801375d2683d13680d46043d368946c2d03d016267883da80136e8d01389578c9a80136789aa813578013d880d612da8013b9678a8490136e801375d26e8c9a80136e89aa81357802a481367868490136492a13646a801bb346683]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 14) (nx := stop_x_4) (dH stop_P 219 126 [0x38220e10e21e11e25e19000e250daf8d8220d9fdd0e60e1b8b20ffe0ffe881e1b0ffe0ffecb0ffe0ffe0e80e20ffe0ffe50fe0ffe4969911042fe16000d8f0d8f4d96b6b56fe00d7f0d7f4d91e30d6f0d5fddd23a00d0e50fe434a044550fe50fe6bfe5efe256fe6bfed55fe50fed56fe5efed55fe156fedd0110e0]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 137 = stop_d_5.length := by decide +kernel
def stop_d_6_0 := dS 1543 [0x62467130898627588a0f81347588a5903247bcd580132478a0b80852474a703b0e2474a7fc8c034790d4a8c013474a78c0483474a8a8c013474a8a5903247684a70483474a7036a2477fc8c0354778c04835478a590352475a0138878d65a01388e0e60138878d4662e017b8826017b886bd260137b886bd275a0137b2601886bd2465a013ac260135fe882470137b882797d0d01388247023d13882475a3801882638017b88265a0108882601087b88260108ac882470b80888246013087b8827013883a46018831d24658013ac2470f813884601085ac2475a70138878d75a701388e0e75a7057d3882770138878d475a90d7013277013882f72f75a7013ac27a6d01388247c6d0138824761e701388275a70483882790d7048388477038820d2477013883a47fdd013882475a68701327c3d013882475a7048352790d70483547687048388477039c882474a0137b882790d4a0132474a013ac2474a0483882478c01388465903882469bc3d015247689b70485479b7056a2475a9b0188269b017b88269b0157b2601a998626a801a9624701a9d86247687048a954770a956a24770a959c247eb70a9524770a9e92468a0b8a952475a01a9882601a97b882690d01a98824701a9ac882470b8a98824601a957b882790d01a9524701a95ac2476801a988247013a97b88271870353a476870ba3547703520d247703565d247,0x787013d827a6d0136247c6d013624716d70136277870483627a870483647703620d24750d013982650d01398627a850d01324750d013d824750d048362470b50d03246d7e013646701363a4701d7136247786870132772a1362477870483527a87048354768704836477039c62477ea362465871398627a85871324758713d8247587483624768387048547387056a24768704808547700856a24775b085246700859c2477ea085246eb700852477008e9246287480854619287085247287b8085247787108626710898626a8710862477108d862477480862460b70862467b808624650d10862467108598627a87108524771085d82476871086247748085624719708]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 137) (nx := stop_x_5) (dH stop_P 219 638 [0xa51d4aecec0e9f4115511d2e33a3a553e60efa1e2ca990608bfe8660288afe546648bfe85ffe6ffeaad6efe5d7afe50eec2e1604b5ffe4d4d62fe385fe6efe96ffe338fe38fe94a4a38fe38fe5e397afe9910e96e310ebf04fe49fe0b10e0b3a3fe110e35fe0e33b12eda5e36ffe4a10e4a91d04fe49fea2fea1fea0fe89fe38fe38fe0b0b5dfe3c2b2bdc3c0b0b11e0b0e141fe138fe38fe141fe41fe10eaf142fe0e1dd7fe10b38fe38fedd13ad1d4a3a3a38fe38fe1e30e9f2e30e38fe2e3d11e3a0110b10e0b3d110e3bfe0e30c9f12eda5dfed0e9d38fe0e90c9f0c9f991e301e90e38fe06ffe93a3a6efe38fe38fe4dd4a2e38fe1e9d1e38fe2e30eca41fe41fe160e4a103488fe488fe4a804a4d4a4a09ff346dfe6dfe4d4220660b0e21e0b2e202b2b0b1e23e6255660b21e16110e6226e1624e11e211220e0b6e10e2cb0066cfe1e25113ca331ca660e3c0e2b10e2b62e1d1616bc6cfe1e0b660b0b110b0e141fe0e166d0b10e0b6e34b16220e9ca0e26e1cbcb004e61efa1060b0b202b0b5525560b87fecb6656fe79fe060b2cb55655fe33106ca87fecbd50fe99ca06bfecb660279fed50fe2116bfecbdd552cb14a103a3a44a002e61efa2256e16113661e3c2b2b10e2b62e1d165e10e0b1103e5a0e18b104fb30b10e0b2e33b2e356fe55fe0b0b0e3c0e0b110b0e141fe2e1d10bd0b10e0b6e3010101141fe0,0xa1fe2cb556fbca0e3ca1ca56071fe89fe5cbd5ffed7fe70fe8afed0ecf0f7f11511553e10e50055005ecec0eaf20e870fe415ecec13a3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 1611 [0x810856b2476818c81085471810809246181085092471858281082471810854c24778181086261810898626a818108624718108d86247186908624618b808624618108598627a8181085247181085d8247681810862471869085624778180108627182810862471813089862705ae1352602aba13547580f8ba134758590ba32475801390e24768580ba1347680ba1085470ba53d352478b580f8134758fb0132475801320d2470108520d2475801365d2470108565d24702ae13246590ba352475903e1d246035db2c5d47cc0352c5d47707ad353a47e86870133979b02a152471dd70352470dd70352477048353a477047d35247e8687048347687048347a7702a4835477c3d048354759d703524768d9704834770483c1d547708fd35247687048329476894d7048347d97036a247fb703524717e703524706d7048352768704836a4766d7048524770353bd2477035f52f247287ea352475870bb32475828748346587fc0f8347a8587f81347bcd580f813475870f84834758287f81347582875932475801aadab32758015ce324758048ab32470b580ab324758281ab32470f81ab3460f81ab324701ab3a2d46590ab324668587048347587036a24770bb3524758287483547195828732477fc0f8354770f848354778701368977870136b5d7787057d362770136894727e013624778a870132770136284d742d0136247,0xb877d352470b83092460b8398626a80b8362470b83d86247eb0b836247b0d0b83246b0d0b836247280b836247013574db2d47e8c91803527e80135274d7c968180354768013574d47e86818013397e818013cb2718281334d2471828121d52474b180130927185813f1d247a81858f813475801adf8134702e580f81347185828f813471858c8f81347185828593247681858c81347185813092477818013689778180136b5d7180136894778a81801327180136284d77818013d82716d180136277818069362718132bd624718121d62461801363a471801d13624778681801327182a1362477818069352718581398627a8185813247185813d824718586936247180f81364718281d1d52471838582812477818380162718281335d2471828b80852471]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 137) (nx := stop_x_5) (dH stop_P 251 401 [0x1dfb1e1b6e30e00ccf2e1000e18b1b1b0344fbfb11bf11d4e32e9339005dfe10c9f99d443ddbfe2117fdbfe2117fd2d44115f116f3a14fe490110f80aafe14fe14fed12fe12fe22edc114f2cbdc113f3b112f00e515100e13b0282cbcb002422dcdc44dc417fe17fed13e34114f113fa0fe112f3edc3c3cdcdc11dc0e141fe141fe1009c0e1d1dc13a44dd13a6e3dc10edc3d2e300db5e3004113c4a4a662e120110f088d3acb0e0aafe0099d121e13a4e3d40ffe66024420e916410df3d8afe4b50fe3ec34ec3a9fe8d10bfaad45310af4108fa4fe107f113eaa1d1106f5ffe4a109f4108f103fd4a4a804a5ffe4da8fe14a1a6fe0e5dafe101f14b0014106fa8fe4a1d104fa7fe3a3ada6fe4a1e5d1e9d5445d3efa045d3a3a11e4a5d1e4a99d55e4a51d0e12e51e38a8a2e1d9fe4b5ffe360fe4bd3a5fea4fe45ffed4a60fe4d40b560e0b20b52b00b1e50b0b255600b5571fea2fecb668b8cfe0b560dd8fe0f0f5544]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 1619 [0x1345d98627a801345d24701345dd8247010ee5246fb01085247680481086a47010853bd2470aedb80852470b8085bd2460b80858de926fbd0b808e92470b8084bde92470b8ffde9246eb0b808e924732d0b80824632d0b808e92470b808e944d24749d0b8524601085bd246010858de92601084bde924732d0108e9247eb0108e9247280b808e924793e0b80852470b877d085247280108e924704810856b474b01080926010870d092640d008092460b8080924640d89d0524689d0b852466849010854712d0108624710862fa462cd019862601986172f262cd016246a801086394778a80108260108628d26780108d826780108d86270108d898627a80163d0864701d7d089862713e01086247ccd0108624778048108627a8048108647a4d010862470108638d260108620d24778069108627b4d0108624740d00898626a840d008624740d008d862470b80898626a80b80862470b808d862470b8d7d6246eb0b8086247b0d0b808246b0d0b80862470b80844d2460b808644d247eb01086247b0d010862477828010862728010898627280108d864740d280086247280b808624701089862601085d89827a804810854768048108647a4d01085247b4d0108524701089c6247ea10862462801085d8470b835bd2460b8358de926fbd0b83e92470b834bde9247eb0b83e924732d0b83e92470b83e944d247280b83e9247,0xe83801cb2638f9d0152474b380109264b380109247380170d0926e838010924768493801547a838580f81473858280f8147385828590247385828062d24738285905247380d3d1624738162fa4678380168967838016b5d678380da162738016894601668d250198668d2678380198267838019862778a838012678a838012473801628d2638016284d6783801d826783801d8247380185d62473891d162463815b62463801638d263801628bd6783806916273b3899016277838990162778380152f0d7e8380198627380163a46380da162473801d162463801d0162475cd380162470150e62467868380126382a162463802a16247783806915273858198626385801982638580198627a8385801247385801d8247380f8164638590624633e013624701345d98260]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 137) (nx := stop_x_5) (dH stop_P 285 788 [0xe6aefe3e6b42e64640e6445e6d0e91fafa461e015e01e03fe5e5a16e065cfe142fe004a1001000e61e40e63e00e14e91e08b445e1001005e3bc0e09947fe47fe414126f47fe10e47fe8e30e0131f2e5a0e100e10cff0cff1034447fe47fe0d3e06e31133defe4e3dd0ecffe1e3b1ddfedc193ddfe9d443caca0186fe10320fe35dfeddfe35fe35fe446e12e47fe2e3bcbc0e47fe6e300bcbc2e5a0e100e10cef0cef6b193399d499caca0da3fe112bf49fe1d44bfea3fe13a4a8b2efb66115f3cfbfb11fb1e1b111b1b0e1fb1b7e3fb1e1b8e344be3446e12efb2e3112af005a5a54fe0e5a1e35a5a0e02e100111e1b0e0115a5a102e1011004e38bdfa54fe54fe8b8b77fe128f8b8b0ffe0ffe66114fa2fefbbc54febc8b8b1b1b8b8b6e5a0e1bcbcfbfbabfe77fe0066113fa1fe1efbbcfb8b1e4127f066410d4128f89fedd7fe3a413a03e5a2e30ecf112f0b0b1402e5a42fe42fe41fe41fe00e41fe8b5a04fb0e0127f1e141fe41fe0e00e18b1b1b0344fbfb0d0e02e3002e3adfe0ebf1d11d6e3dd933acfe12e5dfe193acfe9d443caca86fe10e86fe3acfe0e3d1e31e35fe0186fe10320fe3d13b38fe0ebf110c4f5dfe19111fd40ecaabfe8b8bd005e5a1e16ffe965fe6efe443a3a7afe1ebc0e20fe2e30e20fe047fe11448e30e00d0f0e5a6e10cff4103440cef4dc13b0e9d440eda0186fe10320fe3990a2f1dcfe,0x65a5a4e03fe7a0e39fe660e3c6639fe11667a7a4a62e1d7a7a1b1b7a7a4a4a5a00e4a9e61e039fe39fe600137f6639fe39fe0039fe39fe00665cfe0e2b00d11e6133f0660e6b3e02e61e06142fe11e042fe66161d14e01e161d0e603e14e0665e066110e065cfe39fe639fe0e68b0e6aefe6639fe0e6d39fe614a11e60e10105a5a00e60e6b0e00e639fe00fb6639fe139fe6611010e013e6b2e66e30e60e1010e30e62e30d1e39fe065cfe1e60e90e01005e600106601991e11e039fe639fe0e601]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 := dS 1559 [0x1362d5d47f1e01385d24701385d2e72f470aa1318d627017fd364678a804813659d0136247a4d013982678015b36270136162f2477806913689778069136b5d706913689477806913d8279901368969901385d627781c0136270139865c60121d98626a80121d62470121dd8624712d01362b97c2d01362b97a8013639b971b01318d62778dc0136277828013d8678f901362778a8c80136ddd01362477899d01326a899d01346012c986267849013627a849013647013575d24703d0159862751d015641d27c9a80135479aa813546e8c9013627e89a13626e851d013627e8a80133960139863a603d01624612d6801346c9680136479a68136467802a1326e4d036246ec013d824778680481362a481364602a481364778015b35270691363a47e8dc01362778f90135277868c80136c82a136467849013527a8490135476849013647586913d8247a858048134701bb36247b4d580132475828691324758f91362475828013d84749581362470f81398660f869136475903986265903d862472859036247a3d48e01324796ea3d013247a3d0139826a3d013d824701d1d9862601d1dd86247380152fae5d7380da153927380152f0e47c9683801547e868380139668380da124738e4d052463802a152e5d73802a7ed15473802a160e247380152d5d473891d152f0d473802a48154738fb0152470c9e152463801cb2e5d6,0x1375d6247d3e1362fa4778013afe8967883d0136897789a136896789a0136897781368980d67801368980d77883d01362778136280d6780136280d778b9d0136270da13689678c9013627789a13626781362fa67801362fa783d013689479a13689469a013689471368980d4601368980d470b9e198626019818d641d27c2d01641d2603d019862603d0198641d2703d0139862751d01641d2651d013641d27c2d013e0d62701398689678c2d013267851d01362712da801346c9a80136479aa81364678a801389678e8d0132678a801339678013d889674e01362479a13627960136d52f247d0d01363927d0d0139862701afd3982664e0136247023d139862716d013d82652e01362470]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 137) (nx := stop_x_5) (dH stop_P 313 781 [0x24fe8654fe03e5a2e10e60080e21e1b5fe1b2e80e21e1d100e106e18e00e178fe78fe178fe0e180e1229c9c02e16681b0e83e21e6000e61e0600e1661b0e280e8b0e2026628ffe612af2284e2b3fe87cfe28e6fafa20efa0e8d27cfe20ffe0e68b2224fe221e8b2148f228282affe4e1b8b2d22e8b4b4b80e2d2d20ffe0e68b228221e8b7e2d006fb0e20e2c1efb22b1e63e23e360e310e8b030660e2660e05dfe406600e20e4648b1454fe0e01052e61e20e56129f224b66128f4b71fe0ffe2e28efe2e2005e1221e0cb6114b4b20e8133f0224e051e2001e62e101e5a2e18b124fe24feab18ffecb3efe3efe0e84dfa24fe24fe001e6abfe0ecb2e2521e0ffedffe1e0ffe203e2331e3c00e24e3efefafa2245e20e1dffed8dfe4142f110e078fe10edc7bfe67fe28e63efa887bfed67fe2e2880e3c0e20e5a3c3c02d2d20ffe0e64220e81e42e21e03e8600104e12e90e00e5a3efe65a0e283e2585e6fafa21efa1e88efe8804e80ffeaefe54fe223e24feec1e811443e34456647fe58bfe0ffe3e28efe9e23e4d564aa8afefafa8021e0ffeb1fe3e0ffe0e24eab20e83e28dfe2cbcbb1fedd45ffe66fe51d014a4a09966a4fe0e12e03e86022501e81e10e02e1fbfb45e1001e80e1ab60b0fe39fe39fe0d5fed5fe60ffe0e60661e0cb0fe6644d045e30e93613af139f8b8b96d40e94d409661e031e69600660e02e61e3,0xe0fe88285e288220eab6fb222c21efb2b4fe151fd27cfe2e2b7fe2d658fe0e21e58fe20ffe2b7fe658feab658fe58fe202b7fe220e24fe2e2ddd22e80e54fe8b8b85dd654fe54fe282b4fe0e0fe20e80e24fe2e20e82e20e8bb2fe5d8654fe51e20e00e20e0137f0e0b3fed7cfe2e2cbcb3c3c0e58fe1e5a3c3c10e24fe4e20654feb6fe5e623efe1e8658fe23efe28658fe2abab60880e2886e688d2255d2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 := dS 1351 [0x47d9fb01324793dfb035247fb01ad13547fb0135a2d479cdfb015247e5efb015247fb87e035247fb062d3524706d680481366866d04814668fb048134744e01324668a0d01347a768a0d01329470130bd24797e6e1352461c0348d24607be382d246cdda8e013527dc0da13527e8c92801357e89a281356add01353969a28135796059e13526c901356b479a1356b4658e013246f901353a47f90348d246f98c01354731ef9013527f90135284d768f9d0134668ecc8013474b0130989601309894642e0170d09260170d09d0e264b01370d260109d0e246013efe09247013093a46010931d2464ba8c801364b68c801364bc0d010926c0d0170d0926c0d01570d264b012c0926012c70d09264901353a47e8684901347684901347a74902a1354768d9490134749013c1d547684901329472be849035272b6849035474901356b47497c0f8134768497c013474b490130927a84901309474b49013527684901309476849c0d015476849012c547582801bb34758016ce3247a858013f1d47a858fc01347580f8f4d1347a886d0f813470f81bb34658f90f8134749580f813470f813f1d465903f1d2460b582859324758590320d247590bb3246062d3f1d2466801bb3462801bb354758048136b47684958013470f8f4d135470f8136a460f8136b46f90f8135470f8130946490f8135475903092465903520d24759036a246,0xc92dd03546c90348d246004d135b2d47f2d014d3524791e013524701bfd52fa47014d35db24701352b72f47e8c901340e27e8004d13527a7e01353a4755e01353a47c90da1352768004d13547e8c9680136e89a680136680da13396e4d03662f24609ae135247c90a1d5279601352872f608ae135247014d352d5d47014d3592d247a4e013524768047d134607ae13524795e013524714e013526016a31d246fb0130a2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 137) (nx := stop_x_5) (dH stop_P 342 498 [0x1e2bafe0e0a4e3221e13e27ffe0e5a8e3d20532dd30692fe68fe592fe0ed5fe5adbfe0eaa7bfe0e80ffe0ffe2e5a68fe1e80ffe0ffe67fe0ffe21e0ffed2e0ffe0a0a0e0ffe2e82c0ffe2d22c222e5a0ffe22b0fe0e03e20e40eaa1e31e43e03fed3e6d2ae15a5a0e7a0e03fe5e399400992eaa994510df2e242e01e13e27e1cb09964b3ec291fe0cb0099bcd0e00e69339bcbcec304b0e0956647fe5a9feaa3e2aa3e20eaa10bfaa243e60e41e18803fe03fe0e24e3cb2e157bfe67fe1e21e3c2e80e23c3c220e4a8b8b4e4a61e7a0a0a1e63e30e0a1e4a5e6be4a0e24e3ab2ab7a7a41e242e20e41e2066fb0e21efb1e21e7aab28866fb2110e1b110e6226e124e11e211220efb6e1ab121e86640e26e11e0ffe7dfe1e0ffe203e21e0ffe5afe3e0ffe0e24eab221e3c1e26622e1d7a7a5e10efb11221e3c2e24e17efe28dfe7efe2d27dfed5afed110af5166fe0884a1890fe72fe4a4a109f66fe54888b44000eaa005eaa994aafeaaaa108f66fe40eab8800fafa2e40efa116ffafa0e4ab1d45e1412fe2eaa8e3ab8d4de3a2eaa9945d9fe1e466fe41a5fe66fe501e203e6aafe664560fe0e02e62e4a004e60efa0e4ab4e10eaa4e3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ (stop_d_6_3 ++ stop_d_6_4)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 stop_l_6_4)))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 728 = stop_d_6.length := by decide +kernel
def stop_d_7_0 := dS 1592 [0x84a701324084a7048352408194a7032474a8a0135240878c01354778c0135240875903524701352fe2473b0138824701388392475a01388265a013882470137b88260137b88247013ac8824771d0138824701388247970c0138824739d0138824799013882470138824b97280138824738018824601088824601308882470135ac247e80138824701360d882470130a88247d9013882475801388247380158824701085882473b70138824085a701388275a701388240870138824182f0870137b882790d70138824087013ac8824087013882479080c701388240839d7013882408701388c62f240870483882470b7038824796d013882470138824abd78a013882475a70135275a7013588208701357b27701357b8820890d70135240870135ac2408e87013882408701388247a0868701388240870130a882408d9701388240870138829240870483588240819703882474a01388247689b701524089b70485247199b7052479b96d0152479b8a0152479b4a012469b01882469b015882472801a9524701a9624668701a9524087048a952471970a9524770b8a952478a01a9524701a98824601a95882478a013a952408013a9882473b1870352408e81870352408187035247a08681870352408187030a524081870352479080c1870352408d9187035240818703529240870ba352478b70352470b70352477035e1d247,0xb7036247713624b9750d01362477870135277870135620870135982770135986208a870135240870135d82408e870136240870136247a086870136240870130a62408d97013624087013629240870483562408197036247587136247683870152408387048524719387052476870108524087048085247197008524770b80852472871085247710862467108562472871308524087130862473b96d7013520847e701352408701353fe24088a013539478a013524b908588a013247588a013524088a0136247388a0152478a010852478a01308524088a70483547198a703524088a013524abd0868b6d01354701380e246284a013247384a012464a704832474a8a0132474a78c013474a78c01324084a7013972f474a759032476]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 728) (nx := stop_x_6) (dH stop_P 219 2513 [0xe52cccc20e50e2a3c3c0e1a1e11fe1a1a3c9e51eec553c3c60b2e100fe1e100fe00fe8e12881e10e810e2a11a3fe610e0a3e151eec5a5fe116d6fea7fefafa60fe666cfe15ecec41152cc00e1dfe8cfe6687fe13c3c99cad4a13a3a5277d557060bda6fefafa0679fe3a3a112d7518a55cccc99ca52afe99ca13a3a5673a3a199220e9cad1d4ad4a1eec71feccec2e152e1d1eec6e370fe112e588dd44d2e9d0ec4e94e74e5d250e1dfe5572e9d3e51e78bfefafa9609116d7d4a4a11d4e15e4a51fe51fe9e31197e399194e12e91a4e12e7a2e03fe7e1a771e1a1e11e70e7a4e61e04fe0e71e60e4a1e61e6b5e95e703ee91e7de91e73e912b2b11d2b6d11e69eda7e709eeda3e711a1a66d13e69612e66e94e78e977111e3444e4a1e0a0e15e41e17fe445e0d0d44d9e09edb3e05e709e789fefafa079fe96a116cfe47d4a4a11d8e31e4a3e3444e1caca4e3d16a6e30eca1e0bd0e1dca5e3bbbb3e10e9f4411eca6dfeca114e6a11330e17fed4e4a0010e4a6cfe4a06a0091e17fe1e710b0b11d0b0bd1d4a4ad2e0b4a4a3ca3ca3dedbd107ee72e0b0a0add44d1e0bd4a4aca76eca4edb0eca7e7331e48fe0e37fe0090bd155224a4a250eda13ca1ca4a4a3ca3ca3e32e2afede300d4a13a05efe0eec13a03a11a1a3a013a3a9913a99ececd4a3a3a11ecec03ee3a7e13a3aecec1e34be1d0eec4e93ad0eec6a6a01ee3a,0x6611af1e2dada7e16e2caca6e1554a551e655d5d3e0b1e25e5d550e30dadaca1e23e60661e0b6e60eda112d16e62eda0662e0b5e61eda99dada0e28e16e299caca7e1551511551510e0b00ee13e211770e22e70e28e61e3afe4a4a12b2b11d2b2bd11e69eda7e709eeda7dada10b0b11d0b0bd1bc4a4ad2e0b4a4a3cabcbc3dedbd1be7da3e70bd2e0b4a4a250eda2e0b4a4a3cabcbc333eda2afe4e31eda2e3ae20e1dfe6e60e28fe22cc0cccc7115f66113f1e281e2553c3c0e90e0bd221dfe1dfe1e25e911527220ae2da99d9900ee10ae2be9cccc99ca6e65e92e0b2e63e9115672e5882a2a44d5e9221e51e73e5d250e1dfe5572e970fe558a8a0e522100668c8c3e62b2b12e66e94e78e9caca2e0b0a0abcbc44d1e0bbc4a4aca76eca4edb0eca5e79925560b75cb710efa9fe0cfe108fecec09ef09ef2e3c0e0cfe2cccc20e55ffe63c3c6ffe0b3c3c0cfe0e3cdd11d0cfe25251255202b0bd4a13a3a5273c104f060b3c0e100fe1ecec100fe00fe8e12cccc18a5fe2e1a4fe6116efe6bfe3e1d107ffafa60fe67afe1dececa8fed18a2cc8cfe5cccc6688fe8a11d550e30daca06ca13a3a2d73a2afe06ca18a99dadad18a13a996cad1d4a8a8aecec8e32e4a71fe1e11dfe1dfe1e1ec2e1ec4e1decec2e370fe110e26e16e299caca9e1551511551510e0b00ee13e2113e70e28e61e3afe1e7103f55101f1e0b2e3c,0x14a4a1e12e4a0010e30091e12fe1e7d4ad12fe22d4a4a0202a2a024adefe7b24a4a03e20e1220e70e28e61e3afe1e71e11e70e7a4e61e04fe0e71e64a4a2e611330e17fed1e764a4a0010e4abcbc030091e17fe1e7337b48fe0e04fe0e37fe009be1a7fe4a3e4cdefe51e161fe61fe884a4a1e7a1efa5e25bfafa0e21efa03e26e2a1e7a6e6de29fe07ee71e12e4a2e4770e80e11e41e12fe3e41e05e95e703ee91e7de94e057e35e4a441e1133f4a1d0e171fe1e12e4a0010e30091e12fe1e7aefe4a131f12fe7760fe4a4a0990efa1e5d1e50e91eca990efad44fa3e0bfafa4a4ad8fefa55d51d44fa9060fe444a4a23e4a992e4a3e52e4a0e91eca991e4a0e54a4a1dfe1dfe5115336e1d4410e9004e355115570fe15130ffafa901dfe1dfe51160fe41d4a1d71fe412df4a109ff1e11e50e1556e32e512fe060fe4a024adefe0e1dfe05e0b2efa1e54a5d5e5d8fe5fa1e91eca990efa24424a5d551244206602442e1512e56e1d4411e570fe511e9004e32e2ae63e3dfe7e714e6255660b4e25e2b115cb12e2de600ee11e2a123f6e68e0cfe66cccc202e2aabfe60bdcfe0b61e0cfed22d222aadfe25e2b25254e2adfe1e24e2b2255202b2b0e0bd221dfe1dfe1e25e2b115215e22aadfe25e61d6dd1ce00fe66cccc181e2a2e111df6111bfdbfe2e12e2dae26ddfe11da19d1ca04ee1d8e28e60e28fe22cc115f22cccc,0xe5151514e2b11554e18852e12e5d1dd4a4ad2e9d5dec4e9551e9142f9774e5d250e9a5512e902e5112e592fe55bafe1e0b2e3c0e528820e50e2a3c3c0e1a1e0b1a1a3c9e51eec0b0b55226b6b02e100fe1e100fe00fe8e12881e10e810e2a119c9c10e03e151eec7dfe7bfe50220607ffe5afe67fefafa466415ececaa11590fe8efe245441466410b0b3c3c990d4a18a510201d0b8001560d91feb1fefafa5601ececd1241518aca55cccc99053bfeca99018a510603a3a199ca9000e90d1d4ad4a1eec72fe8dfe54ecec0e50e166fe33552e1d1eec2e3d1e10115ddd5d5ec552e0b224472e91eca9971e511e98a8a554b4bb9fefafa0662fe911641d4a4a11d4e15e4a7c7c7e3bb331106e3bbbb99194e12e9b8fefab1fe62fefafa0bc96a167fe11bc41d4a4a11d33b6fe3e4ab2fe8dfe2e3d14e4a6a0e3441e114bf0e166feca10e9113e9d16a2e3d1e10eca1e0bd0e1dca0e3b5fe0e1dffeca1e3bbbb3e1137f4411eca119fca114e6a11334a4ad4a1d17fe17fed3e4a04fe04fe17fe0e767fe4a1e6a2e4a10b0b11d0b0bd1d4a4ad2e0b4a4a3ca3ca35edbddbdbd5edbd15e7d770edadb770bddd1e0bd4a4aca14ecadbd938fe1edbdca1edb0eca99002e7993b737b49fe49fe1e04fe0bd0e532e0b4a4a3ca3ca1e3a33dada1e32edb0e3bfe990eda5e3521a0b0b11288660a0a5512e5660a12e67e12e2001e23e100,0xec0e1ec0e18ffe33164fec4e1d11e3a7efe11011]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 1667 [0x70d3d1352408777e0135240870135298d40801352c5d47e87013539208701353a47701353a2408708ad3524770da13524081ed013524771ed013524087013564d240801d701352408fdd701352408e2d701352408701531d24736d70352477135e0d24701354fe247687013539408e86870132408687013247a08702a13524087c3d0135240846d70352477013502d240801351bd247701351bd24087007d3524770135a5d2408701353927908709ad35247d0d701352408a6d0135247a6d701352408705ad352477023d1352408c6d01352477c6d0135240868d9701324087013c1d524087017d3524770f3d13524085ed013524775ed013524086870132924087005d35247e87048352408704835247a086870483547704835247908d9704835240870483529240894d704835240870356a2477048356a2408a0d748352477485b35247705b3524770359c247d2d703524770ea352473b9970135208752d013524087013508d2408287048354719287035240828713524b908587048324758287132475870f813475870f8132408587013a2d4758759032475801ab3247685870132408587048352408195870324758287135240870f81354770f813524083b701362408787013627787013624087013624f5d08701398627a87013624087013d862408701362479080c70136240822d7013624087013695d2408704836247,0xe81804ad135208d4e1801352408180135262f240818014ee5247a8d04ad13527180135272f240818053d352473dd0135201e71804ae1352408180135fee2408181c035247680ba135470c0ba135470ba13524b908280ba13547580ba13247580ba13524080ba136247380ba152470ba108524768180ba135408180135062f2408a8d0ba13524088b580132478b58013524088b01362478b380152478b010852478bf90352478b15b352478b0ba13547180135dee240818f90352471885e013524088b03ad13524080b580132470b380152470b01085247013520d2470b03ad1324718013538d2718013528bd718013520d24081806935247013565d247d9013e1d24758013e1d24738015e1d24701085e1d24718013565d240853e1801524769d0ba135240869d013e1d2471809ed135471809ed13524081859035247180b835247]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 728) (nx := stop_x_6) (dH stop_P 363 1899 [0xecf555e10e5ecec6e3411513e9c0fe0e17efe50e1b7fe5e38a1e1021a0511288660a58812e566011e9febdfe2e1b6fe9e37ffe4a10e4a2dfe4a4ae7fe14bfaad452e11e9e9fe4a5e15e4a441e1bffe4a1d172fe8a8a186f114a4ad4a10a2f0a2f3e4a12fe70e3a2e4a18af4ae8fe12fe7184f5afe4a0e9d0efa0e5dfa1e50e91eca99fad440efa3e0b4a4afa5183ffa55d51dfa5afe113af44fa90138f444a4a182f3e4a992e4a3e52e4a0e91eca991e4a0e54a5181f4a5d0e15336e1139f4410e9004e35510e5180f13e588d138f44d2e9d0e9d2e5d0e71e50e74e5dd55d4a2e90e3d558a8a0e54b4bbefe0efa904a4b515afe12a41d4a1dbdfe72fe4179f4a1d8ae7fe2e11e5ecec8a8a556e32e5dd12fe25afe7b4a6e0b4a5d2efa8e5114f5fa1e91eca99fa2440efa4a5d5512442066024410b0b255601080173f170f0cfe16cfecec0a1f0a1f50e3cb4fe0b3c3c0e0cfe2cccc20e52ffe2ffe3c0e03c3c0cfe0e3cdd11d0cfe53c3c02010e0b200256b0d4a18a5110203cbbfe0bd5603c0e100fe1ecec100fe00fe17dfe2e1148fb0fe2e12881e4fe168f2e19c9c11a2fe03e1d16bf5afeb3fefafa167f60f0f1decec68fedd18a90fe7cfe29a166f59a9a66a1fe8a111e0bd000e359b0ca96013a3a0d03a3bfeca96018acaca99dadad18a13a9ca9960d1d4a8a8aecec32e172fe0e1b2fe2e32e4aeb165f1e19a9a1e1,0xc3c529caca288cccc88660bbfe02a1a00e5104f1a0e0b0e10660511241510e511e94e15e581124410e96eca116f57e12e82e10e51555e31e56e10e50e12e52e1441e54e152e181124412e5712e91eca00ee11a9f20fa88660b0b24d1a3f0887a7a0244a021a2f8cccc6601241a1f0e5168fefafa42ad44b1a0f0e51fafa4a8fe0f7f42553e12202e10e50eec5e30e5115caca55cc90aecb1e1dfe4e90ecc6e5cc9ca110e5cc9ca11d1caca7e31e84e3001e1512424403fe03fe66017a064388660510e58e14e33e510b0b5a5aacfe1a00e9153e7a4e503fe03fe16ff1aca33003e7a5e03fe9e1a1503fe03fe10bf1aca0e9100e0b0e6a0eca8e125e3003e15caca11ff37fe004fe0b0b4acaca0e4cfeca16ef37fe2e0b1e51fe1eca3e51fe3e37fe0eca11caca10af37fecacaebfe059f466006564eafe514202244660510e55e31e55e33e53a3bfe51e150eca66050e67e9663e0b885e62eda2e66e93a2afe51e15566cacac1fe4296609ecec41e5d11e6a8e30e93e3001e11a3f4d4a1d1a2f4ddebfec1fe19af195fbefe91feb9feb8feaaaa130fa6fe8bfe89fe1eaa4a4a6a6a7ffed4a7fed4d114d199f94d4a1dd99ec4d40e31feecec6a6a1109ff09ff0eec6a6aec9decdec17efece1fe152fdec12ffec8afed7fe55d131fe31fedd335eaa05ee32eaace36a6aecec993e4a151f5e37b2e15e9d5e2fe9150f5d5d9fe90,0xfeecfe661b7f76fe5efe42e610e200e2d0e28e3a1e61e39220e3a1b6f1000e3a18e3a1e20e3a225e5b3a3a0e1001102ee3ad14fed3a3a0d022d14fe02a2a0225b1aef3a3a0cc01e20e3a9e28e3a26e3a645fe45fe1e7a3e60aee3ad36fe3e3a1000e10bcbc04ee3a5efe40e15153a3a1443aececd81e1d14fe112fe221e13a4e30eaa1d0225b17b02a2a002a2a02e22e16e201ee31e7a3e6be34e13a3a0bcbc6e33e11e21e30e7b112207e1221e35b5b0e13b92cc0220e1ec6e4a112e64e7b0e3a441cc24e10e58a8a55228112e51b3f446e33a3a9e38c110e04e602ee30a11000e11b2f44bcbc6e30e2ce62e28fe22cc5cccc1d66d28fe56fe9e31aff5ae12880e10e5226e38e122cccc10e56e312214456fe7e1211220e34e8a0e2ce60e3dfe220aaaa1b1f661b0f3dfe55fe2e6999e3a1e61e3a1e52a44d3b3b1e9be3a5510e91adf1e52210013e6de3a3b3b1e95e3a10013a44d12e3b9908ee3acccc155fe3e3a0e2bfe224421e3b7e3a25b1aefcc3a6e3d3a0e91adf9e14e54e32440e1244221ccccbe1d4410e5d57e32e510e3bde13a4411e3b6a2e37e6a0cb1a055cb1a0b0b182288660112e61fe110200902e161fe11dd8e11a9f243c886604a025d2e9e3fe9ca50fe3e5224421e5117f5dafe1e91eca9950fe0e51a5f5124422441066051554e33e53e14e51150e0b8829052e20e53c3c5290e0b8e27722ae951153,0x1128855111e53a3aae1224411e3b5e3a3e152e31bdf3e140fe40fe889e11b6f1550e33e51e1d1104e3122140fe40fe0e5be12e2334e06fe0e7a4e276fe76]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 1720 [0x71801355c24081801334d2471801382d247180121d5247e8181b01352081813d0135240818d4d01324718013cb247180135cb2408180173d524730d18281352408182813524b9081801356b24086818c80135408187c013247180130924718013509240818012c52471858281324718582801324081858c81324718580f8134718580f81324081858013a2d4718585903247681858013240818582813524081858c81352408180f813547180f813524081801354c24081801b1d52473b1801362408781801362778180136240818013624f5d081801398627a8180136240818013d8624081801362479080c180136240822d180136240818013695d2408180693624730d181362471813624b9718280136240878180135277818013562081801359827180135986208a81801352408180135d82408e81801362408180136247a08681801362408180130a62408d918013624081801362924081806935624081858136247185801362408182800d135240818b3d013524081801d1d5247681838015240818382801524081838580124718380162471838015624086c182813524086c1813624718013b7d524081801335d24718013f7d2476818010852408180b808524718281085247182801085240818c8108524718580108247ca1810852471810862461810856247180108624718010856240818281308524081813086247,0xb84835247eb0135247eb0b81352408037d135247013e92460b813e92472801363d547280b835247280b81352408c80b83524701308092470130898627a8013086240801308d86240801363d62470b8362460b8136247280130862408180d3d1352408180135298d408c91803524771e01352470135274d47e8180135392081801353a471801353a2408180da1352408e4e013524745e013524718013564d24081801d01352408e2d18013524081801531d2474cd1813524718135e0d24712e01352470135eee2476818013539408e8681801324086818013247a081802a135240818013502d240822e01352470135cee247180135a5d2408180135392790818d0d0135240806ae135247f4e013524718023d135240884e0135247d5e013524768d918013240818013c1d52408180f3d135240894e0135247c5e013524768180132924083b189901352081852d0135240818013508d24081801355c4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 728) (nx := stop_x_6) (dH stop_P 446 1887 [0xe112fe1bff11e3a0e2efe1def550cfe1a2bfe0e53c28825edc3c3c8e51dcfdcdc2e5220ce12880e10e5226b6b002e1500fe1f2fe1c5f0e00fe0022094feeefe241515155111d9f1c3f21aaaa14ffe4ffe20d2efe513a3a01d4ffe8001dedfe22efe2efed13a3a10edccccc053b5509913a3a00e93b9000e9d151d8f1c1f2e25ddd0e5d1e510e94e5224428e977550e2a3a0515193b77d2efe13a2e50e8a012fe1d6f50e3a441d10e58e13a4410e56e36443a3a11d5f4a4a17fe0e3a0e45fed2e10e93a3a93e31e13a440e17e9d13a0e196e3db331e164a4a10eda6e31a19193b2e966041d3f17fe4ffe13a10e3b2e199db3e33a3a37fe37fe04fe04fed10e58e13a4410e56e38e1224410eda6e31d0fedfe1b7f4eefe113a3a10e2bfe2e31d2f0e11c6f3b336e13a4411e3bbb6e33e6a11330e17fed11eefed334a0e17fe3a0e36fe05fe05fe7791e36fe11effe1bff4a4a1e3a0e36fed36fe3317fe0e1dd3e34e3a33d4e31e3bdbdb2edc3a446e31e3b0e3a2e3d1dbdb4e314ffe4ffe11d4ffe4ffed1d64fe64fed2e4ffe64fe64fe33b33b39edbd2edbd2e13a64fe64fe11edb3b3b0edb0eda0e7dcddd14ffe4ffe1d64fe64fe3b14e3b0edbd0edb0e3b1edb0e3b13a2e3b77d13a332e1d64fe64fe13b3e373e13a4410edb6e32bfe16a13b0e70edb00bcbc02e04fe4ffed0e53133b13b33b33b33b1e3a6e3008a5e39b1e3,0xe51edc4a4aae1224a4a10e56e313a3a88228811f6f10e58e13a4410e56e359e1228810e56e31f5f0e180fe58e13a4410e56e31f7f50e3a884e1552e122444e33e51f7fbe1228810226e31d2e52208e1224410e3b6e3885bdd110e83b95b1d1f24522196fe1d0faa53e1553e10e14fe4e33e5d0e195fe2e1f1fe36e11e2efe3a226e351195fef0fe4224422ae11e36fe0e3b6e33e14a0e12fec3fe14fec2fe12fe94fe14fe3a0e14fe7751e14fe212fe111d5feffe4a4a1e3a1e14fe2e197fe14fe13a3ad442e13a93b0e5fad97fe3edc14fe14fe1d7f6edcfafad44d3e5dd94fe14fe14fe1bbf441b5f3a4413e14fe93b0e54a14fe0e52efe2e51e14fe1e94a4a3e5d4e15514e51baf446e35e51eeb96fe5becfe494fe13a3a194fe5b212fe12fedd5b222edc14fe51d7f93b0e5fa9edcfafa24425514fe14fe244224411ccf0e3a449e1224410e3b6e3dcdc13a3a01e7f1e5f0cfe81fe551d4fdc1cbfdc1c0f0e0cfe3c2cccc20e0cfe6b6b0063c3c55dd1155202010edc2002d2efe5113a3a00cfe0cfe11dffdc3a0010cfe0e100fe1f2fe2e11caf1bef2e128810e00fe2e16002e1d94fe1c9f29a1d13a1ddf13a3a1d1d9f1c8f2cccc01edc3a0013a3a113b3a3a13a3a03a3b3a3a0650eda99d13a13a93bdada993a3ad13a0e11d8f0e11c7f3e320e11eda4e8a510e3a1e13a3a4e1d0e1d3e30e5151516e2b18a4e10e800,0xe00e2afe4e022441000e30000ee32e29e30e40e01fe0e22e40e0a0e4114d17fe1e4141fef49fe1e0a0e11e43e49fed1441117fe11427199104fe04fe37fe37fe2efb5e3441e13e0a11e4205f4116a33006e3fb1b1abab12e422313412e4bcbc0e329fe1e3d5e30e15fe4e30e088200e9c2e5a9c09c0bcbc9c3e5a00fe04b00204f019c001002e9c09c9c1befb0fe0a8f9a21e44b203f65a03003300340a7f0e4cccc20e430328fe202f6de24e60e13fe5e3444e35e0d0d44d8e01e3bfe2e0d441dd2e3bfe6e01fef4410e03bfe0e03e3010e031e03a4413a13a10edb4e0224410e94eda5e08e1333afed60e13fe33003511e5182211fcf11faf0a6f7e33e26e3776e11e40fe00226e32e13a3a01fbf113a3a01f9fd05ee3af6fed2d5b51e0f93b0e550fe0e5224426e950fe55244224410e0cfe13b3b22e55e1007e26e35e3a5e25e3b9e92cccc11dff112e52443a3a15ae18111e5224414e92e12e88e1501ee10e83e56e182e1224410e56e30e1224411e503ee3af6fed2d5d20245b2410e511ddf1bcf4514b4b3a3a13b3b1e53e18ecb6e3becb03ee3a244133a3a113b0e33a3a002e1a0e55e7a4e03fe0000ee3a5e1003e7a1e03fe6e39913b3a3a3b3b04fe04fe1edc7e193e4cfe0e3b6e33e3a1edc1e4cfe1e3b9e3a64493a3a242441510e3a13b3b3a3a02e95e18110e03e62e57e35e3a1e51e63e3bae3a242e3a28801,0x40a0a0e41e1991e46a4e3441e12e4ce10e23e40e1466404fe48fe3e28e43e04fe37fe37fe1148fe11423e4be20e42a2a2e60000ee31e07e2a8e0aedaae022441992eda0e03eda2afe2afe010e031e03a4411]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := dS 1573 [0xbe352476c01398627a86c013624086c013d86240801345d624704813b7d547013b7d62470481335d2472801335d24704813f7d24728013f7d24754e01352470cae13524728027d1352408027d136247c901085247010852fa470197d08524768048108547010856a24704810856a240849d01085247015b085247010859c247d2d010852470ea1085247eb0b8085247037db80852470b808e92460b8bad0852470b848085247eb01085247eb0b810852408037d10852470108e92460b8108e92471c010852470108cb246f5e015246dc0108524728010853947280163d0854728048108547192801085240840d280085247280b8085247280b810852408a828010852408010856b247f9010852478b2801085240868c8010854740dc80085247c80b8085247010809246010850924789d0108524749010852475804810824758280108247010854c2470108624601fde5246011d10852470108639247f8d010862477801086260108986260108986247a8010862470108d862470163d08624701d7d0862470aa108624704810862470b01086247069108624740d00862460b80862460b81086247990108624728010862470108598260108598627a80108524701085d824701085d86240868010862470481085624080691085247069108562408190108624728010856240849d0135247eb0b835247037db8352470b83e9246,0x3858280124738580f814638580f81247385801a2d4638585902463858062d246683858012473858280152408380f81546380f815247385905246380154c24738011d152473b380162473801639247f8d3801624778380162678380162473801624f5d73801986263801986247a8380162473801d862472b38016247380aa1624738048162470b38016247380691624738990162473801624b97382801624778380152678380156273801598263801598627380159862408a83801524738015d824761d38016247e83801624738016247a7380160d6247683801624738010a6247380aa15624083806915247380691562408193801624738010d16247389901562408385816246385801624738b3d01524701c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 728) (nx := stop_x_6) (dH stop_P 520 3092 [0xe01eda1e300e5a1e15e1bdbcbc5e3006e3d1d13fe110edb332e13a3adbcbc6e342e3b2fe3e10ebc2e33b2e38ffe11d11000e1d44bcbc4e3c5fe11d1db0e10edb2e1d4413a4e3ca0e31c7f1e10eca2edb5e0d0d44dde0219f4430e00edabedb05edb5e0d0d44dbe0d2e0d441dd1dd1dbdb2e0218f4410e01e3bfe0e1dffe1010e031e03a4413a13a10edb4e0d4410aefd10e9b1e30e00e31c6f1e1dffe110eda2edb1b1b011e31e02e5a0e13e1b4e06e1dd4ad1e3dd1e4a44661bff4a4a000e113fe13fe440e13fe333a3a1440fee0a5e5a7e0a4e0d000e9c1e1bc0a0a216f0e0bc1b1b01ce5a41febcbc10bcbc5e0100661c5f7bfe8b8b0a8f0a8f4e4f9fe44fafa4bc66eefe67fe0a0abc0e0bcbc40ebc0e433991441efbbcbcfbfb2e41e13fe5e4919144c4fe3e413fe661c3f8efefbdbc440ebc13fe13fe441e00ebc40ebc2e4f8fe00fafa0066edfeb1fe1e00e43ebc2e43a3a11bcbc44bcbc4dfe1d4d13fe6a1dbcbc10bcbc448dfedb0e1dbdb3e0bd4413a3a0e701ee30b10ebc0edb77caca1c1fcaca0ebc0e10e02e366fe3e1d4412edb8e3d0e11efe0a0ad3e4bcbc02e48e3a0e0a0e06eaa0e34e46e30e0a3e41420af48fe4114201f48fe404fe48fe0e0a0e17e4149fe0abf141e0a33441e13e0a11e4d4116a330000ee35e0d0d44d8e01e2afe2e0d4410e02afe6e0207f441cffed13bfed12afe1e01eda0e2afe,0xe33e12e4a0bcbc8e30e4a3a6afe93efbfafa661d0ffa0e5a0efa7c47c241ffa1e4fafa44fafa2e43442e32e0a31e4245f433243fbe32efb5e3444e32e0a11e4244f411242f5e32e1bdfbfbd11e13fe6e1bbcbc31e11e13fe3abcbc1d0e3d1be70e15fef1fe2e72efb0a0abcbc3efb2e415e43a3abcbc14bcbc0e45e766f0fe73efb5e4d1e3d0e3444e30e0a2e33fe4e44e33e4d36fe13a3a5e34e11e36fe0bcbc8e311e42e1400ee34e4114111e3441e4a4bfe4bfeeffe70e8b0e10e4339913e472e42e8b0e18e40e394a4a1445e7661ccf75e082fe01e13fe9e09edb3e05e70e00eda3edb1e013ee907ee75edc3a4410e3b00ee33e1b0e0123bf1b1bdbc3e5a1e15a5a3e1711d111e5a0e1004e5a0e182fe3e1b2e02e10e023afbc77fe77fe238f237f5e0a0fe77fe77fe231fa0febcbc22cf3e0fbfe77fe77fe3c0e00e2ffe1cbf1c0fa0fea0feb4fe3c3e082febe0bc1b1b236f1e1b0e02e1bbcbc234f0d5ad5a5a41fe1b1b141febcbc2e122af41fe00227f1fafe1b1b10e01e10e9c1caf0e1148f12e1b2e03e1b4e0d11e05e15a5a2e14e00e113fedd0a8f0ebc40ebc13fe235f4413fefffe229f226ffafa44661c9fb3fed1bc0e0bcbc13fe0ebc300333a3a10e4dfbdfbdbc0e13fe1001bcbc2e4303a3a13a1228f225f21af13fe0e40e13fe661c8f7cfe01bd5e1b34e1b9b9b7e3446e30d00e33e0d44302e3224f3e3,0xe4100bcbc0a0abc1e410e413e4dbc0e42e85fe0e4dbcbc14bc9985fe152f4dfe194d430115e4252f7e30e0a2e4dfe4e40e3446e31e11e6afe0bcbc6e30e6afe1e16afe6e3151f0e1000e16e40e33e491d99f7fe0e9150f2e34e14bcbcbe32e194412e20fe6e33e20fec5fe92e3b7fe1e10e0a5e414256f53fe53fe114223f48fe48fe53fe14ef0e0a0e17e4124bfd141e0a33442e32e0a11e4d411252fde35e0d0d44dbe0d2e0d4410e035fe35fe2e024cf441dd1fcfed11e2afe35fe11e0fe110e20fe1e124bf4411e20fefcfe20fe116a1e36a3e33e6a1ebb40a0a0e41e13a3a1e4d4e3442e31e4ce30e0a3e40e53fe4411421ef6653fe14ef0e0a0e18e43e53fe9dfe0e153fe11424df3e40a0a0e46e0a11e4d401ee35e0d0bc44d9e09e35fede0249f44121fed1e35fe0eda1e35fee0fe1010e031e03a4411e035fe334e0d4410000ee31e0a5a5a5e35e0a0e5a8e33e00bee0a1e5abe0a4e03e7be09e1ade705ee1a3e05a3e0a8e3a5e0a0e5a8e33e40e30a0a0e173e10a3e14a4a3e8b442e8b00ee3448e01fe3118e3b6fe3e1f9fe248f0e14a4a1e17fe4414bf1994a4a14e0a34219f04fe04fe1e0a337e40e17fe444e17fe5e8b114d17fe17fe0e414218f0e49feb5fe0e0a0e14e433dd1441117fe114d1d2fb5fe6713a3a1105fe4a1fa4a4a0a1efec4fe443e8b4e4a5e494a44d94a4a1445e4a661d1f4a4a1117fe2,0x2e62e8c7a7a0a0a1e15a5a66060a0a2e126bf019c9c2e15e9c008e9c0e01e60e04e6277f610b7f6610b7f6610026cf026af6613e6002e60010e01277f611071e01e7a0e0dfe6fafa98fe4e6448c7a7a0e03e6199142e64e7a3e60e0dfe1e619660dfe00e0dfec6fe6e64400e60e6b1e02e601e66e1005e6008c8cd7a7a993c3c0e92e0d600e0dfe0011e9110d2e9005e67660e00e61e2bd0d0e014e6b0e0660e0110e64a4a0d6e101e11e9da99d990e00dfe6d04e60dfe6fafa002e60e01000e63e0dfe11991166dd3e6002e60e01e65e910dfe5e91e01991a66106600660e91e17a7a441990e705ee3d10e60eda779966990e66e30e12e62eda4e194e304e164a4a03a1e9ae3013e0666e0d01e605ee9711ee92e0d0dd44d1e91e064471e91e0d600e0dfe00d99dada1e94e02e9001e91e71e07e90e71e6442e91e14e402ee303e5a2e11e1b264f263f2e182fe04e18b262fbc104dfb29a261f29a9a013fe2e0d0dd44d0e022442000ee96e0770e92e21e10e0ce3de24e4224411224e71eaa8e502ee31e15e4a1d3f70e80e14e433551440e20e46e202ee31e14e4a1e0a7e633991445e3a6e2ae3a6e200ee30e4a0e04fe013a12e022441dada994e06e10e5a4e0a5a5a9e35e0a0e5a8e35e0a4e5a2e14e0a0e123ff5a10a0e15e0a0e5a8e31e0a5e365fe65fe1e40a0a4425ef3e4f8fe9962feb8fefafa0e490e41e62fef9f,0xfafa0e07c7c1e461e9444e6b2e91198fe40e4a1e96098fe4a064a291f04fe60e25fe04ee025fe3e94e0267f3e9644603ee97e01e25fe2e94e7a3e25fe1e96644606644ae601ee0d4410e0266f0dee92e03e92e7a6e61664a4a14e76e644990e17a7a4410e904ee302e627af1e6b1e03e61e2b110d2e6110e0dfe7e67e1711d0e1003e60e00e60066009c9c3e62e1002e6286f0e6282f6639fe39fe62b6627bf639fe39fe60e01d4f2b2b3c9e2ffe0e0d60d39fe09c288fc8fe1e2b3c0d03e2ffe39fe006066288f0c8fe285f281f1e2b279f003c3e6b1e0d600e0dfe0011e2b11099fe2e6b2ffe003e60e00e61e2b274f0273f4e6b0e02e65cfe5cfe12ffe288fc8fe65cfe5cfe10b7f662e165cfe5cfe126cf26bf26af5e19e9cdd4e9c82fe9c9c165cfe11d0d01e64a4a10ae102e15e9c3e00dfe6dd4e60dfe6fa6698fe3e6bc6d166d03e61991c7fe26ef2e6dd4e61003e619660dfe6c6fe00dfe0dfe6e613fe603e11e6b2e064a4a0d660e170e1d4e32b14e2b4a4a12b662e10ae33e60eda1e13e62e191e1711dae366dada0e66e3d0e1d04e60e193e3d1611662e164a4a190e1900ee3d1d4e102e164a4a199fe664e14afe4afe02e4afe0e10010110010ae10b8f0b8f004e2b0e012e611770e64a4a004e6199171e64a4a2e6270f2e05e1a63cd60e02ffe00de1a00bee1a7e61a6626df0663e066e6b2e09c9c4e6b0e0a,0x1e11e4a1d5f4a4a001e199144294f4a293f292f6698fe0e25fe0e4bfe4a4a2e4bfe5e01e91e01e9d44fa9e00e25fe267fde905e91e01e91e03e9d44fa98fe0e25fe000e25fe4e468e900e93e25fe5e90e02e4a5e925fe5e00dfe5e925fe6e9ce0d44105ee9266fce907e91e07e91e0d443a00ee9da01ee905e90099]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 := dS 1564 [0x624085813986265813d86247584813624758691362475801398265801398627a85801324758013d824758013d8624085804813624085806913247580691362408582813624758280136240858c81362470f8136460f8136247590362465901362470134c624701b1d6246011d136247011de3524700d0139862700d013d862408a3d013246a3d0136247b3d04813547b3d01362470481d1d52472801d1d524701d1d624679d280135240879d013624765e0135247380d3d1524738015298d47c938015247380152fa47e8380153927380153a46380153a247380da152473801564d2473801d015247e2d3801524738015e0d24701550e24668380153947e8683801247683801247a73806ad152473802a152473801502d2473801592d24738091d1524768380481547380156a24738015b5247d2d38015247c4d380152473801cad52473b3899015272b3899015273852d0152473801508d247381c015247380155c46380155c247380134d246380182d2463801588d24738015392b97e8381b015273813d01524738d4d012463801cb24638015cb247dc3801524738280153947e8382801524082b38280152408382804815473828010d152408382801524b908380156b24738f9015247e838c801524086838c801547387c01246380109246380150924749380152473858013924738580aa12473858048124738589901247,0x2a1362470130a98627a2e013624746d0136247d901398627a8d9013247d9013d8247013c1d6247018de36247017d136247013654d247013d829247005d136247ec136246ec0136247e80aa1362778048135270481359827a8048135476804813647a4d0135247015b356240806948352470a1d6935247b4d01352470eed13524778069135270691359827069135d82408e80691362408069130a62408d906913624080139c6247ea1362460ea136247010d1398627010d13d862408c4d013624724e01362471c013562408e81b013627dc01356240878280135272801359827280135d84728069135240828010d1362408f901356240878c8013527c801359827a8c801354768c8013647490135]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 728) (nx := stop_x_6) (dH stop_P 662 2580 [0x61d106e62e07a7a4410e05e1d0027ff0ae30e7a1e60e4969b9fefa6e641e63e90e6d100668c8c1e63e7a4e9d661969e1fe99d67e9440e17a7a7799662e17c110e7a0e127ef609ee31e7a1e68e31e01e102e63e06e911642e60e07a7a4410e07eda1e0c00ce3027af445e02e12e7a111e93e07a3e10e311e60c0c68e0c9911000e60a2e6ce0c6612e0664e00e1a111a4e17a7a44106600ee3be09e1ade705ee1a06ee05e1a8e78e63e003ee99e707ee900ee09e1abe705ee1ade09e12e61e0a0e10e4a3e07e11e1a007a7a3c3c1e0c29cf5a5a1a1a8e03c3c1e03fe1e0c113e78e0c9910e71e60a0a2e61e05e95e701ee91e7de94e02e0a29cf0e8c2e0c2e2b0a0a13a66101ee70e8cd05e62e33e08c8c4e0cd9e0c665a5a6604e77e6b0e01a1e19e3a1e1a7a7a4410668e31662e173e12e7a001e612e60a0a65a00e7a4a64a4a064a64a4a07e11e60e1661e04fe7c7c5e3064a00e10e63fe0a0a0e4a660015e64a696614e4a2e601e6966441e64e12e4a06600ee37a05a5a297f464a4a0d07a7afafa5a2e6296ffafa2e60e41e60efa0e60661e05e95e701ee91e7de94e02e7add6d11e61e11e0dfe3a66101ee701ee15fe715fe15fe100668c8c3e6d611e60e3a6613a6615e77e644d45fe13a3aae31e11e45fe0668e34e0c9e18e5a13e6b0e5a1e12e0c5e17e5a1105e31442e198e15e9667e302e12e0c442e15e013e5a4e0,0x544151155113e00e9000e352e12e54410e5227e32a2a0e16e27e633224a4a11224e71e07e2ace0224410e2a2e35e709e70e2a1e1224410e2a2e30e2a6e18e502ee301e80e11e82b0f2a2e19c0e02aef05e1ab29a2aff29a9a662adf9e02e5442e301ee71e0d44d0e0335518e0d02a2a44d0e0992a2a10771e0224422e0335513e00e57e11e25e5113e20e1220e77e22e45511e71eaa8e502ee31e15e4a1d6f70e80e14e433551445e0d0bc44d9e02e54415bcbc2e35e709e71554a4a1015102e12e54415228e33e16e58e3be0c1e1a2e0c290f2e1a7e08c8cce0c665a5a665a5a3e60e5a1a12a9f074f111e6ae35e1a00668e3112e63fe11062e12e7a0e128ff611d8c8c1e0a002a8f5e61a6643c5a5a0e60e07c7c4e0c2abf669e0ce1a7a7a4460e0276f07ee98e000ee966446644108e60e0d002a7f04e1a3c3c6446000e799fe04e1a3c0e099fe3e906ee00e1a660c0c1d5a5a3e60e5a5e0c274f0273f8e0c1e04e1aae01e101e64e0a6e911642e601e11e8c64412e07108e1441e03e1ae01e8c11ee97e6b0e8c7a7a4416e0271f3e9442a8f5e5ad5a5a0fa5a5a4e60e43e02e60c00d7a7a1e900c0c1e7a445e7a1e0c7c7c0e4d99446e0c60c00c4e6008c8c7e7ade0c00ee34e0c2a0f5e0c04404e49944d11e4fa44c7fe426ef660cdd44d0449441e01e0dfe000e4a1e0dfe3e900662e00dfe8e901ee02e1a7a7a06074f,0x2444b4bae3a511e23e52200e20e3c2201e22c6f3c3c1e21e00e251d1513e52200e2c22c2c225c661efe0e20e2c5e8b2c5f5528ce21188228660a2e26e61551885e7a111e9a2b9f66c4fe0e9a3e24411222bbf5114aaaa04b4b0d11e22baf544552202c4f4e22e3c221eab0e2c6b6b662efb2c2f553c3c03ee22e1224e82a2a0e29c660e05e11e7a1efa3e2c9fefafa2e22e4d23e60efa0e81e29afefafa4e2dfa0e2022d1d5bd2efe3a12b8f455442205e28e07e81e2abe5a2ade06e27e62bff5cccc22cccc4e40e22eaa9e25e414e50e2ad221e4b2e0b224422e90e65514e501ee85e5a7e826bf1e02e105ee80e2a1e8004e5a52a2a15e826cf026af2e0f2fe557dfe2b7f880e10fe7e5a2b5f100e00fe000e883fe0e4fa98fe494fe5afe0e89a9a3e421e81e5c882a0e433551444a4a1e82a2a0e4991512b9f7e4c6fe41d9f90fe6e89a9a3e422ab82a4421e466421e9a02b4f28fe51daaaa1aa2a2a12494572fe2aaaa229a18a10d0513e0bd444e32bbf1e102ee58a8a552a2a5110e9ca1d8f2e52b6f19fe11e8a05e2422d3e28e4d5521e473e49a9a445c88d7663e424a2b3f3afe0e9a03e2115e29662e4d55229a9a4410e4cccc4e0d8e02e522d1e02e8224222e45524e0267f2e01d7f55fa21e422e02e20e47e64424e83e22e455222e42006022e415e0d0ec44d01ee0d4410e0266f5e02e54415515512e911511012e,0x88d82a0e80e2a0e42c9f5e802e424e48a8a44d17e82c3f4fa44c7fe426ef2e41ddfaaaa68fe1e202e2be5acccc1e0cccc6602e24a4a2e08e6552e4a6ecb2e18ecb8e366000e22e5a550600602e62e80e64b4b110602e86464665e1b6e60eaa7e60e94660e465e1b0e9a1e46de24e42244142002446603e62e04e61e2a5e3664e30e60e12e02e653e64e06e19e26e03e9441e905e23e1b1e9242ccf0e4642a2a0e0991e4b2e0224413a3a0e2a6e96e11e07e2a8e00cee90ce90e2ad0e02e90e0224422e91e02e90e0224427e073e9003e2000e9051e25e2b22cbf3e25e52e1a222c5664dfe5bafe23c2c8f02ee21e00fe4e82a2a3e6ce15e7a4483fe66f9fe4b7ffefafa6e4b552244d51e66e21e46f8fe4b91fefafa6e4b8a8a1e2dd4113e6112aaaa66213f1e255e2773e61eaa11001d102200220aa14aabe61e1449e10fee34fe3e12bcf66212f0e27e61e4b114aaaa7e20e701ee32a5221e50e6882551e2a1e0b0e652a26df0b1dcfce51e12112e4b0e6880e11e00fe2a2a1e4b00ce10e4baaaa0e28fe2bff102d19fe0e28a8a0518a8acccc06654b4b0e60eda8e23e90e24e5cccc99f7fe5e2fe1e57e2a03ee92e2aae52e2a8e50e2a0e12e544100117e902e122aaaa13e9c5fe333e97efe1e102e11e82a6e5a0e2a4e1ab0e4b9a9a03e21e10061e07e61e4b112412a2a01e4b3a3a1e02]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 := dS 1539 [0x13628bd6013620d2473b06913624087806913627780691362408069139862706913d8624080691362479080c069136240822d06913624080694836247b4d01362470eed136247bc01398627a8bc01362408bc013d8624083b9901362778990136272b9901362752d01362471c013624730d0139862730da80136240830d013d86240801365c4601365c2470132bd2460132bd62470121d6246015d136247013688d2470136392b970139862b97a8013624b908013d8624b908053d1362470aa1362b97781b0136271b0136279713d01362470173d6246dc013624728013639477828013627280139862728013d86472801362479082b28013624082804813647280691362408bc280136240828013624b908f9013624778c8013627c801398627a8c8013647c8013624790899d0136247012c624649013624712d0135247c90135624089a135624713562fa47013562fa40878013626013986261cd0159862701598641d2751d0135986208013598e0d620851d013562408a8013539470f4d1352470cd0135247780135d8270135d89827e801363927e801398627e8a8013247e8013d824701363a4601363a247013952f624708ad1362470da136247013664d247013d8247a706fd13624701d13624601d0136247e2d01362475cd013624701631d24636d0136247013e0d6247680136394778680132606ad1362472a136246,0x78013d8627013d824f5d7013d8986270cd013624701cfd36247017de36247007d13624702ad1362470136a5d247013639279701318d62470139862797a80136247908013d8624790809ad136247d0d01362470c0139862701afd3624705ad136247023d13624722d01398627a822d01324722d013d8247013ade62470aae13624716d0136260136072f260136d62f247013d895d24701fd3624601fd1362472b013986272ba8013624082b013d862408013692d24701385d6247091d136247780aa136270aa1362797ecd0136247ccd01362470197d3624778048136270481398627a804813647048136247908a4d0136247015b362470b0136247908013638d260]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 728) (nx := stop_x_6) (dH stop_P 719 2831 [0xde00fe1e10fe0e01e10e9c82fe02e11e209e20bdf2218223e814e5a3e601e21e01e602e22e03e278fe2212daf88220d5e010052d5f1d00fe180e00fe00220e010060e0512d5f151882e5220442d4f26e6d225cd2fa0e8668b2e2001e2442e62e11e19fe0e2a00ee32ecb6e18ecb8e30e2a5e23e2c8e6cccc2ab22ab2cc880eab22ab68efbce22e10fe7e7acccc223e866216f002d4f3e20e8d224d23c1e86009a9a2e21e05e24e5a5221d21e0277f02d3f2210fe10fe1e24e5a14b4b1102044d225c8825c887a7a483e22e89a9a2e44e281e2ab2ab220e47a44e20e9a1e425e0d2e28e03e2b4425222c7f4e0221e420e0276f2e01e0f55e3fe4e005ee64422442244222e41006022005e2a6e2da11e05e1224e101ee24e06e11e2ea1e202006e22e03355100220e099fe5e0de6cccc2288cccc0e8602e26e7a8220e86fb08e81e2a4e04e11e07e2a9e05e81e2a9e5a0ae800be8274f0273f2e01dff55bbfe5e86e0335512e03e21e100607e22e455112411e2ea1e2023c3c00272f0e06e22e0335513e00eea8e00eea2e23e00eea554412e9221000eea22441d5e01e101e155102e12e54415228e3010e02e11eea24410e0da11e08e11e44e14401e2d5e6d220d2fa1e865a5a3e05e20e85e2c2cbf21e01e2c2c4f2270f2e01def5592fe0ae2a2cef2a2a07ee02a8e80e2a2e40e2a4e13e88e2aae45e82caf41e2abe42e2a8e4,0xe0be61e11e2112e1ffe223e10e4a0e012e8f1ffed1002e11e1ffe71e103e100112e00e1d12e06e12e86e19a2d0e5ccb10011080eab1001010ecb010e5115e2b44152214e06e1014e2b150e12e86e122000e3c1e20e02ffe2ffe22e02e6f5521e02e5a2e20d3e20e300332e1b0e0da5e314e6110e7220e77e22e1b5511e73e00eea2e2ce0224413a222e35e709e7d1330e13a3a2e155e1224410228e314e61e17110e20e12e200221e9a222e5f222c22c2c225c5c6fbfe222e2c03e62e4f552cc00ee21110fe10fe22886fafe6e22e614b4b188d2e22e61222b9f9a9a0e621af8e9a4a664a0025a00e24a24a4a04e211224e11e20e1221e3afe9a9a0e12bbf2114b4b024a4a00e10e1ffe884a4a8d13e62baf5e12e4a5228e32e3f2e20e2c20e3c222e1f222ffe66000e62def553c3c01ee20e10fe20e12283e29c0e62dff05e1d23e60efa222e0f1e22ddffafa2e22c3ffa2022d000e34da01d221e8d225e43a3a22171e40e71e20ae655112e45e0d2e2de01e13fe3a222e35e709e7d1d2efe11223a0e12b8f6e11e2efe3a228e31e20eea2d1f23e5a3efe288665a2c2c2e205e2775e65511e8512d9f82d7f12d0f4efe1e25d2210220220e82d8f2e22d6f2e22cff2246fe46fe1e25e5a2210e72e84e7223e85e2882213e23e5a221d2fe1e81102881165a2e2c6e69e0cfe1e2c0e02ffe2e01e0cfe3e02abe05e20e05e63eea,0xf01ee20e10fe1e22f8f222a2a3e21e62e126e1d21e64e20e4b2283fe6fffe4b16bffafa6e4b8a8a222caf2c9f2d000e31122d14e61120c2faaaa622ff1e28aae65511001d2e13a3a0c1f0c1f0222e30c1f2e19a1e122aaaa27ef7e3d0015a01151e26e2a2e1b2eea2e6ce00fe66881e11e827df3322ef3e31e07e2a9e09e0cfe4e022cccc10e027cf0e03e30e200ee62e28fe1e2cc2cccc221b3f622df28fe16af14b4b02a2f2f221e4b0e6cccc20e4b000e65527bf22cf81fe4b00e0cfedd110e20e0cfe12002d19fe0e20e0cfe2a0e1220e4b0e10e68812a2e160010e2a6e1d11e4b0e19fe2bff8a114b000e3da018a14b4b06694b4b12edaae60e19fe2119a9a1e124e13e20e1222bcf6fefe0e27e61e4b112418e26e324e10e09c119c9c0e0112e1b42fe223e5a4e18b1b1b2b2b0e4990fbfb2cccc0e027af0e1b2e02e2111e4a2200279f01e28e02eff55200d1e22e1000e20112e01e122d4e14e20e861b7e22e1b5511001d13e2330e55e1224415008e300e10e01e86e12eef200e10fe00880e19c0e02edf05e15cfa10829a862ecf8ab0ecb29a889a9a662ebf5e0d2e2ae03e2b4a4a15222e36e746fe7709e74e007ee64a4a224a4a10e71e46fe3e71e80e701ee5a01ee85e5a09ee71e09e82a3e88e03a3a15151588774e83e71e2f75e0d0d44d8e03e2b4415152e35e705e780fe2e7012e2b12e54415225e3006e12,0x515109c02e7f3e09c00e1b22009c1e6003e2da0e5a42fe42fe0013311305f0011e09c09a661e8bd0025a02240eabcc000e60ecb010e514e2b44152214e06e10d0d0e04afe4afe033110e03004afe1e055331e0224424e01e4afe15511e03e61e5a60e1b304f220e2a5e5a14b4b110302f0e0d1e23e06e6992210063e010e030022da13e01edad2214e06e10d004a000c4f1e01e0dfe1e03e0dfe115510022000dfe1e00c3f0c3f0066000e22e5a42fe42fe0600602e62e5a0e64b4b1109c9c2e1b6464665e1b6e69947e60e94660e465e1b0e9a1e46de24e42244142002446600e60e12e02e64eda4e06e11e2a301f7e64421e2a0e0664420e02ffe2e01e4f5516df1e02a04ee06e2a7e03e6442e11e2a0e0664414e09c1e02e1de26e64422424410060d7e25e1b992442ccf00641e07e2a7e02e2a1e022441da2e2a4e0224410e034fe0e03e300e12a2a0e022441da3e4b4e0224414eda4e08e100e10e00e52e1288000fe22111e04e15c1082cccc0d0abcbcb2cccc3e002ee62e9efe22024efe21d10062e000fedd03e00fe24427e05e00fe2f0f4e0280f001e1224410e06e31e027ff5e37e25e02b02551e25e2b20d3e21e51e1b55e3002e30e21e1b220e561b6e25e2b1128122ea1e25e2b20e52b232f0cfe0cfe2e2d229a9a1e26e2b88eaea512e54410226e32e84e12faf2e20e2c9e6cc222c556231f0cfe16cf23c2f7,0x2a00ee6d3fe222f2f2cccc22cc0eabcccc66237f5e22c4e22e6882cc006fb3e22c6e2660e22e6cccc22cc0e8cccc66236f6ecb11cccc2e18ecb8e34e27ecb5e2b1e6b024411e2ea1e23e07e29e2b20e6b3e03e1dada12e022441d2214e06e10105e1eaea0e2b4411e071e2b7e1440e6b0e02e12e001ee644224244100600e45e65a5a6e63311306f064d631e5a60661e09c0e1b3e9c24422e09c9c220e9c3e02fcf]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 := dS 1581 [0x347a8580f81347580f848134758280f8134758c80f81347582859032475859c80324758fc59032470b58590324758590483247582859013240858fc0132475828062d324758c8062d324768580481347580136a24701bb35247d2d5801324758280481354081958280132408a858280132408580136b24758f9013524086858c8013475801309247495801352408fc0f813547a80f8135470f84813547280f813547c80f813547285903524759c8035247fc590352470b590352475904835247285901352408fc0135247ca1352fa4701352472f4701abe3524701354c39470481354c4782e0135247580134c24700be13524701a7d570e24701a7d54c2470481b1d52472801b1d524701b1d54c24734e01352470dae13524728011d135240858011d13247011d1354c2408011d1a7d5247011d1b1d5247013852f624705fd1362470d3d13624712d0136247c901362479a1362461362fa4601362fa47013cfe624702be1362477801368967801368927780136b5d678057d13627780da13627780136392701368946013689247057d1362470136372f24709be136247c2d013986271cd01986260198641d2601398641d2751d0139862701398e0d6273b013986277801398267801398627c2d013624701641d24651d0136247a80136394778a80132678a8013247013628d260136284d60f4d13624778013d82678013d8247,0x130924b97e80130924701360d09247d90130924700fd135247010d13092474bc80130927c801370d0927a8c80130947a9d01309247013092411e74bc8013527c8013570d2768c801309477c0130924768c0dc801547c0da9d015247c0d7c01246c0d0109246c0d0150924768c8012c547012c09246012c5092470132c09247e84901352408490135247a086849013547490135247908d949013524084901352924082b490352476849c801354084928013547497c013247497c01352408490130924749013509240849c0d01524749012c5247c958013247580132fa4758015b32475801bb3247581c013247dc58013247582801339475828048134758f90132478b58280132408495801324758013f1d24758fc0f81]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 728) (nx := stop_x_6) (dH stop_P 778 2932 [0x22ffeea2288142fe221e1228810e85e15e6ea6e9cd9c9c0e1b3e200dd2eea0e9c002288178fe00178fe2211316f0eea22881dd023df012e00eea2e10e1b2209c9c1e605e1b229c01e9c42fe42fe001315f5a9c001d0011e09c001311f0e1d1d100fe00fe1e1884e128810e00fe00e42fe004e128810e0d13e09c1623df106e11e88e13e24e0603e24e1b4b4b11080312f1eea2e1b2eea22882e11e028813e0288f1e02e13e02aae00eea5e22e02ffe21e02b2b2212311f524e0c8fe0d220e10fe3e014b4b088eaea1e2d3e20e1b222e9f118861b2a9e22e1b5511240e00eeaae00eea2e23e00eea224411e078fe221000eea224412d2f5e01e1d1332e100fe00fe0e152e13e00fe224410e00fe8e32230bf1e2d5e6d222e8fd2fa2288623bf2e200222e85e2c2faf668b8b61e2c2e3f2286f68b23af8b61e7f4b4b173f2c7e2a2cef2a2ad1e2c2e8b24b4b5c25c25c2ad22e2cd220e8b225c5ccbcb225c5ccbcb2285f8bea5e281e20e9a1e8b8e2eaea2a2a5e10fe2eea2e60e10fe2e12e4b5a5a10e10fe1e11e8284f61239f5a2e13e07e2ade01e2c1e2a5e01e2c0e0283f2e01e6f55172f2a2a2e62e11e19fe0e2a2e30e2a6e12a2a6e60e2c22cccc66fbfb62e5f2e2cabab1e2c282f6fb238ffb61e5fd3fed3fe170fd2e2cea20e2c2efb2d3fed3feab2ab2ab5e2ea1e20efb22abab22abab22cb00281ffb4e20e9a1efb2,0x70e20e46e202ee31e14e4a1e0a7e633991445e2ae4224a4a17e75e3a6e2ae3a8e200ee30e4a552e13a448e39e52a2a11e3a0e3cfe1e90e1224410e900ee34edc224410e2a00ee32004e22e10febe61e2b22884e06000e1bcecb5e3004e1decb2e1b5513e8290f0e01e20eea310f3e622eaf22c886240f2c2c2e20ae65511e81eea325f130ff4efe333e23e355e12e4efed228e32e2324f1eea30ef2e46fe0eea308f5a6e61e11e46fe3a222e39e789e7116e1ffe11323f0eea1e80eea1e22e5a65a6e65e11e1ffed22165a5a0e13e1ffe322f188200308e11e1ffe8828ff61123ff5a3e18e29e6882280eab88661b2a0e12e61e1224410e2a2e30e86e130df0e2d7e6d525222f5f0e066dddd20e028ef2e0f5fe55178f0e2c313fce0326f1e030df1e230af222e2cea8e62c2c22d5222c2c22324f23cd2d200600e2c3e21e028e2c2e01e2c5222f4f1e01e2c0e028df2e0f4fe55177f2c0010febe09e25e02b05e6fe2551e27e2b4e24e0255d0e028cf0e0d1e2ea0e200e22e030bf5e2ea4e6d522cbcbd23cd2d2006009a9a1e22e5a22c6e0313f2e2ae03e2bd525222f3f1e02f1f1e022dddd20e028bf2e0f3fe55bcfe2c5e20e008ee62c2c221522022c2c227213e860223e2b1e2007e25e3006e12e0de6cccc22cc2cccc1006000e10e25e2b4411e2a4e06e13e2312f1e231af1b1b1e10e8314f61b3e24e1b4b4b112805e,0x8fe11271551155112fe0eaa4e12e58e31e510eaa883e12fe0e43a292f412fe12fe1e83a3a1e41e12fe3e412fe43afe2e42e3a442e3a2e83a93a3a004e3a3e4113a4d3a41e8945befefafa553e433ffaaaa2445e583fe0e41e51e83e47e993fe2a2a194517ef1133af2eaa0e4333f1e52211d3e41e51e81e53eaa5e40e93eaa5e433ef442bdf942a122517df1e11e513e58e3aaaa2bdfe83fe33df517b1d9a9ae7fe112fe12fe254a4a1fa40e4a85c2b9f443e86e492a44d52a2a15e4a339f440e4a0e422112fe2baf02a2a0338f4a17b104b0fafa96fefa80efa33cf0efa3efb229a9a4fafa44fafa2e41eab1e84e4992a2a13e41e795fe71e8cafe449a9a0e412e4335f140e29fe4422d14fe2b8f336f5b13a3a2a2a0013a01e7a6eaa664517af26e833af4e62eaa2aa21e7a2e824660e4220e82e5c339f3e6d550e2440e55e2d229e48e56645179f2aaaa2245e7a114660e46e2d4e6d550e24e424e62efa8e8d2299662e4d55220efa2e8142b3f291f411412fe0e80e17e41551441442e12e811e4d419933008e3553e10eaa2e17e5333f59e37e18112e5d4411adf56e38e5d5de33eaa1e44e112fe117155115512e26e18e59e35e8ea1e20e1be6ae1ae202ee34e29e8b1e177e12e21e1771e29e14b4e4a8ecb8e32e80e10e40e354a4a14e76e422111e21e11e3cfe0e2a00ee34e29e03fe00ee12e29e61e84fe224a4a17e,0x6f33be121e17711355f351f350f34ff2c9fe336f5e1c9fed4a4a5b5b113e4a13a3a4e1d14fe223e11e14fe8e3a220d14fe336f5b13a3a2200e29fe0d1d2efe11223aae11e2efe0e29fe8e3d1c9fe5bd2efe3a10e29fe44221d45fe13a3a8e33e11e45fe4228e3d36fe110e6ae11e36fe0228e311e57e34e515e58e31e55e80e5a2e12e8116e5aeaea81e10eaa6e340eaa6e15eaa1aa1e50e80eaa6e42e97e434ef49493feaaaa15190f11348f3e411341f1e52bdf1e54e34e84e35e512e5330e14e3a2e53a3a5e84e35e51e41e178e14a4a1e5c5e810e85e1e9fe6e14a4a1e12fe44112fe1d2283feac4a335e11e4a8e3347f4a112fe12baf10d00e4a3aaaaa13a3a4e1346f14fe13a3a2b8f1e11e14fe8e3a13a01eab2e8d5e49915174e41e71f3f71e8345f449a9a0e412e4344f144340f3a44cbcb41e94518ef34bf2e81e42eaa1f0faafa553e422348faaaa0e8d295f41f2f18df0e4fa3e8b9a4421e86e8bd551f0ffafa44acacd1e54e48e945bffe1b5faaaafa83fe0e84e4d2eaa221e1294f4c3fe18af1eac5e8bd551b5ffafa6e83e42443eacfafa97fefafa4e899fa2e4d55fa4fa1e83e422dfa42e81293f411343fe8fe0e80e13e41551442b3f412fe2e41440e12e81933008e34414d143a3a1e10eaa0e12e56e31e410e5341faaaad4e155ecec8a558112e5d446e3ebeb12e5be34e42e12e5daaaa110e511c2fee,0x112e1ffe11abab1ab10efbae1883e11e21e8abab2ab0e8297f0efbd229a9a1e21e4333a3a11421220ae215fe44d4400ee16e60e9460662e1b6e63a3a114610e4b2e11e19fe3a3a0e7de31e4b5e82ace3367f4e22e3c220eab365f0e6362f0e6354f4b4b3c3c03ee22e12283e2364f0e6361f65e1d22e61efa3e2353ffafa2e2fa2cafe5e27e16e21e7a6e1ae21e7a9e10e21e1366f4e22e3c221eab0e2c6b6b662efb352f553c3c03ee22e1224e82a2a0e2363f660e0a5e1d22e61efa3e2351f23e9a0efa0e2cafe221eab881e25e4992210e23e72efbcafeae63a3a11e722fa4e2350ffafa2e6fafa1e60efa0e293e24e17e25e10e7a111e7a1e25e95e701ee91e7de91e73e92e2d22d2e21e11e0dfe3a22101ee701ee15fe3e711a0e2dbe20e3a2213a2215e77e6771e7a0efafbfb4e634ff21e40efa0e20e42e2d22d1e21e7a6e61e11e13fe3a222e307ee72efb0a7e2ae63a3a22142217e761e7a5e61e7a5e604ee335ff359f20d5b13a3a035ef8001dd35cf35af358f76fe33cf9afe296f241ffafa1e8221e5bc9fed5533a0013a3a11d3a3a06d5b13a3a0d90013a3ad1d0a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 := dS 1663 [0xa0d284813547284815b3547280ea13524082801cad35240883e0135247014ce352472b28990135208281c013524082801334d2472801382d247280121d524728015d135240828013539b9728053d1352408280aa1352b908d4d2801324728013cb247280173d5247dc280135240816e2801324728013e52f24728011ee5247c4e2801352408b8d06ed1352728013588d472808be13524082801355c47280135399bd77dd013529bd72852d01354728b7e01352408a8d9d01324728013528d27280135284d7280f4d135240801356b39470481356b470ded13524763e28015247280ded135240876d0136b247282ed035247282ed01352408280bed35247280bed1352408e8f901352408f90135247a08f90135247908d9f901352408f9013529240819f9035247f90a1d35247f6ef901352408f901357fe240828f90483547b8df901352408a8f90135240876df90135240819df901352408c801353a47f9d0135247e2dc8013547c801531d2470135ffe247e868c80134768c801347a7c802a13547ddd013524768d9c801347c8013c1d5470e9e13524768c80132947ecc801352408d8e0135247c4dc801354701fce35247c801356b477cc80f81347687cc8013474b01309264b0130924701370d092601370d0924771d01309247013092479773e013092472b013092470aa130924700fd1309247bc013092479901309247,0x3fd13524799015d13527015d1352f0d408c1e0135247c901352b97053d1352f0d40804853d3524704e013524703be1352471b0da13527d0d1b013527015de35247cdd01352613d0481354713d01352b9713d011a352408d4d04813247f2d013cb24704813cb247cc013cb2470a1d13cb24738013cb247011a3cb247e8013cb26f2d0173d5247048173d5247011a73d5247e8dc013527dc01352797dc01352b9703ae135247b4e0135247c9280135479a2813546e82801353972801353a478dd0135247add013524728013564d472801531d24736d2801352408280135e0d24083cd013524701351fe24728007d13524082802ad1352408280135a5d4728013539797069e13524736e013524706e0135247c6e013524728005d1352408ec280135240828013592d4728091d13524089dd013524766e0135247280197d352408]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 728) (nx := stop_x_6) (dH stop_P 874 2021 [0x2421d225338f17b4b104fe04fe0e21e46643e26e4369f2299662e4360f552441e2372f21eab2ab2244229bf0efb4e24e477221e4335511e42e11efb4e11e40e10e20e41e20e11e22e11eab881e297a7a6e4368f25e12e2ae871e2911e45e10e25e1ab2ab7a7a0efb81e235ff242e240e25efb0e2d1e21e4866fb85e235ef244e280e22e87e42c3f20efa2282efa35dffa9a40efa1e43e2331137a7a442e2f7a0e0a2eab9e477a7a15512e46641e7a35cf64e0a4e640e65e4220e4644e2003e635bf26e40e3a461eab8e82e15fe4e65514662e43e0a371f6645e235af244e240e20e4d2442a90114abab6e1223eabae30e11efb4e11e40e10e20e47e80e703ee3225e4a5e2357f0e4a0efa4e89662e4356f550e20e42e6fafacafe22fafa1e2355f0efa2efb0e20efa0e22e42e2c6e61e2c2e4bfbfb61e2c02e2a29af6fb247ffb61f4f4b4b3cd2e2c2a36cf21efb24b4bab2ab2ab4e236cf0e21efb22abab22abab200299f0efbd229a9a1e21efb333a3a188215e22a36cf24e67a7ad6d7a7a1e10fe0e2a1e17a7a1b1b11e10fe81e2a2e1298f61246f1b2e12e2d8e23e7a15fe7a7ad7a7a04ee10e20e7a7e16e2446e16e7a447aab4e7a1e23a44331b1b7a7a440e3007a46e60e3a460662e1b6e63a3a11461ab1339e11e4efed228e320e7a1e16e200ee32e4b2e11e19fe2ace3fb1e1b5e36e1b3a226e30e28e16e21e7a4e1,0x5c21225c668b0e25e8b1188115c5c40fe40fe115c661e8b8e61e44fe40fe21e8b112e4a1e8b117e8b335511e4a112e8112e4a8eaa25e14e211442c0fe1512cbcb1222e43e14661e8b7e62e4b443e89e45e4b7e4a24a4a11221124a01e15e4a1f6f70e80e14e433551441e2114e4a1e8b7e633551881e15e4a1f5f70e0a0e14e43355144110e4a550e11e41e17ae14a4a3e5c880e1511550e14a4a1e13e4a6e7a335512e48e2114e4a1e0a7e63355188111e35e4a3e24e4331a1a144111e3a4a4a1220e0efe113e4a7e7a15512e48e2114e4a1e0a8e614b4b188220efe1e0a115e4a3e25e4124a1440e4a230fe30fe4a4a15e4a3e637bf22889e12e23e5c88112211244fe44fe3e8b110e74e4a1e8b7e633551882e20e4a221e4a0e26e4ad24e64a28660a2e13e21e8221e8110e244fe44fe5560e8b2e42e244378f5e21188228660a2e26e614b4b188222c22c2c225c661e8b8e6373f552881122112552200ae6d225cd24a2e8668b2e4b2e21e02fe33df66248f1e4a221e11e3cfe0e2a00ee32e0a22e4a5e22a220e44a4a4b4b20e42e60e4a4b4b14e8b3e4a339f22d1e2cbcb1e822466444e27e41553e1551124b4b3e21144224661e0a7e633204fe04fe442e104fe04fe11e04fe0882d4a0e20208008821e7a00337a7a06606600e60607b129009921e102e10e24e301e13e6d2be3004e1d4a122d10e209e10e22e4a44fe,0x1e52e15115440e155115e50e3009e11eaa7e1ae50e1a0e07e18e200ee32e22e02e3c5e8380f23e00e03fe2e32e0a5e34e03fe2e08e24e7abe18e0558815e003ee7d8814e06e11e6ae10e20e10e20e8113e8b1124e78e155115e8de33e20e10e26e3a6e28e3a2e20e86e202ee3667e30e0a0e06e66e34e03fe8e0a0e5a0e2ade32e5a5e62e32e00e30e0a0e06e66e34b4b2e58810e4b00ee301ee85e5a5e829cf2e01f7f553c04ee826e3a6e28e3a0e20e46e202ee32e1a4410e20fe00ee32e82c6f1a5a3c3c3e28edcd222e5a331e0a8e3a3e0a93e33edc887e13a2e10e24e0a9e22e0a03ee3a3e65e16e28e337ff1331e27e32d9f37af223e81e4a137ef4e0efe37cf0a2e60e188222e32e22d8f2379f2e6333a3a105ee70e811d2d23c0e866421e5c2d4f222e83e40e237df221e14422466485e2ae4377f552440e82424664220e08e6335514422d2e823e4a3e2003e26e499225511e41e212210e8668b0e21e5c1e8220e0efe5c2115c0e80e7a4420e8002e25e415514411554a4a11880e640e802e41e21144224663e0a8e633551445e2ae4224a4a19e4a111a1a24a1188660e0a01e41e1442246642e28e40e63e230a0a7a7a4d636646640e6003e6445e0a4e42a2a2e03fe1e433556e4a4660e0a0e08e633551440e82424661e0a0e08e633551444e862e4a2e0a4e63e43e65511e421994b4b1242a020e4a1e43e8b122,0x2e29e504ee328e11e03e1515440e10e54e18e58e31e52e1a10e57e1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 := dS 1621 [0xd5d40856e0135247013b52f2469dd091d1352408091d1352a72f408c8e0135247091d1352f0d4080daaa13527d0d0aa13527019fd3546019fd35247013aee246014de352470481353a4707ad135247047d135247e2d048135470481531d247b2e01352470135562f247e8680481347680481347a702a481354759d013524704be13524768d9048134704813c1d5470bae135247018fd35247680481329470481cde5247bbdfcd013527048137ee247048138ee24702fd135221e76894d0481347d2d94d01324701360d6a247d90136a247fb013524706d04813527048135462f2768048136a4766d04815247fb04813524080ced136a247a0d0135247a0868a0d013547a0d0135247908a0d01352924080130bd246a0d8b13524704817ce35270481352082f704811ce3247048130bd2470481bde5247015b35247a08015b35247908015b35292408b6d15b3524707e048132470481380e2470481ede5247c91903524701353bd2470a9e135247a6e0135247099e135247013ce3524701ece3524799013592d27018ce3524793d52d0135240852d011a3524081c04835247191c0352471c0a1d35247edd0135247edd1c0135240837e01352471c01356fe240805be135247cbd01355c4703fd1355c479901355c60481355c47cbd01352479901355c270481334d24726d01382d2470481382d24701382d2f0d47048121d5247,0xb9d0da1352408b1e013524701352f0e4757e013524705e013524703d01524601350fe2470fae1352473cd0135e0d24080135bfe24732e015e0d24701be135247c9680135479a68013547e868013396680da13247010de3524775e0135247e4d035246e4d01352470eae1352470fed1352470fed13502d24081dd013524701ace35247d6e01352470138fe24601ae135247c9013527979a01352797d0d01353927b8e01352470ed0135247d0d0ed0135240846e0135247013c52f24615e013524701bce352470139fe246b5e01352474ed01352474ed023d1352408b6e0135247a5e0135247680f3d132470f9ef3d135270d9e1352473ed01352473ed0f3d13524080dd0135247013de3524768ec013247079e13524786e0135247a1e013592d240801352d5d47013592d2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 728) (nx := stop_x_6) (dH stop_P 898 1902 [0xe411e41e24e3388f1e20be2d44be14e65e9393f6645199f2e7a3e96112add2a1193fe1e2a29ff25ffd198f10022d0e0d21e2a0093fe300d099d1d0e0d12238bfbeaa2e1a22aaaa664dfe5196f2aaaa6e214eaa2e25e6ce1d1e238af1e63e8389f6625efaa195faa5e2aad2e24e0a4eaa22442aa194f2aaaa24e46d112aaaa20e43307fe07fe5515e2d28e3ccfe800880e5660aadaacbfe1efaaaaa88aaaa883eaa0e4c0eaafa2eaa0e7a007a7a0e5385f90d20990099660ae23d6e61e14eaa2e307ee728e1384f113eaa4e21e302ee1551e18e502ee30e56e86e9ce13eaa8e202ee30eaa6e0a2eaa02ee3800887a000e31147a7a90099cbcb113e2d2e15e8de33e20e12e20e1dfe6e202ee30e20e46e202ee33e66e17e6552e12e85ecbae90ecb1220e5cb925df5193f1e10eaa551eaa7e342eaa0e2a6e13e53e71e2be91e7ce505ee34e28e63e3dfe7e77e20e703ee33e00e122811027a2e0a3e04e28e81e7a00ee12ab288660a288115515e28e33e84e15a5a2e12e22e32e80e54e7ad27e33e0a3e18661e0a8e63e44fe40fe1e10e8223e13e20e80e2a9e3510e201101ee504ee31e52e1a0e28e37e58e35e68e504ee38e0554a4a15e003ee71e27e03e0efe0e05e6de504ee31e52e1a0e28e3ce58e32e03e7a880e16e74e0a3e01eaa8e502ee32e56e16e58e33e28e502ee3becb0e1b1a1a8588d80e17e4a44118e502ee3,0x2e9c4e65510e84e00e63e07e27722992e611552244662e4662e57e1224410e52eda9e36650e166caca0eda053e21e1466491a6f1e2ae9112d14e6b224410e99eda0e20fe9e11e0994371f91e00e6b0e42e94e40e92a0e40e2a1e23e94e6b2e2772e61e92244662e41e12e72e0abe91e41e22e24fe66024fe24fe0e40fe4e24fe1ed4fe2e40fed0e11e224fe2fff2a2fd4fed2fed2fe15d0e23e8b114e71e8b7e6335511e71e07e2a8e03e2b4a4a10e2a2e307ee711d2fed2fe512115c223e13e20eab0e2abe3512440e12a1f1e202e24e1a2e82990551e80a0a2e55e3001e33e5a2e35e52e0efe00ee503ee1a09ee70e29e68e29e1abe7be50bee1a07ee78e202ee30e24e8de9224466451a5f2aaaa2ae502ee31e2399f26e54e2ae45e924429451a4fd2212e29e11e25e5115eaa3e51e87e9395f201ee1223e18e59e32e21e89e41eaabe11e52e857a7a451a3faa5e243e65fed0eaa2e22e63e86665fe51a2fccfe7e20e844885eaa57eaa2caf22c9f2a0f4aa1a1ffafa226eaa7a7a442f9f1a4519ff335e54e03fe5e4117ad18e202ee31e50eaa6645ebfeaa1e7a1eaa1e63e50e60e43eaa4e26e4224645eafeaa28e501ee31e41e51e89e47e9664d661519cf3e51e21e496649c1fecbfe3e23e90e247eaa1e4dfe881e24e402ee10e20e00e122e19bfe111e28e502ee33e28e502ee31e6d0e28e14664519af1e7a0eaa3e2,0x1e8c01ee93e00e8c7a7a4410e02d2f07ee90e05e28e4224a4a10e40e76e4a0e1224410e500ee30efe0efe1146640e80e24feae271e2911e43e14e44e101e11e8c64412e0da108e1441e03e14e0514e0b22441550e711e900ce33a4fce5a552d0f2a9f5a1faf53e82d9f4e8fafa443a3f6e5a2efa2cff20efa1e82d8ffa3e81e3efe2efad1efa0e82e6d6e5ad1e82a8f2e0f6fe551a9fae42d4f1e4de5a3a2f2e400d22088205e21e00e822a7f0e07e20e48e800ee33e18e88e312ee82cdf442a6f2e48e8d46e38e8ae3ae89e33e51e3cfe0e500ee319fe19fe5e0b1e19fe550e701ee3110e5cb50e20e1a46641a1a7f3e2be4112d3e1224410e6b4e30e20fe9e13e1a3e77e25e1a1e4be6b0bee1a07ee702ee6bde14e5a332e0a1e5d8e31e56e30e5a2e0a5a5a110a0e337cf62e3308f60e339ef0a31e3efeae32e02e03fe30a0a7a7a0a0a30e5a306f7a5e0ad5e03fe000e2446643e20e42a2a22992e6115511e47a7a0e57e1224410e5999e310b0b7a7a0337a7a51e12e71e0a7e6335511e41e07e2a8e03e2b4410e2a2e307ee76e1224410e58e310e20fe1e104fe04fe3a3a0e20fe4e30e20fe9e19e2ce0224410e2a2e307ee76e1224410e3b8e30e0b37fe37fe10eca8e13a3a37fe37fe0eca999e314cfe4cfeca37fe051e12e71e0a7e6335511e46e1224410e58e32e8606005e61e4669e4553e60e44e60e42fe05e6,0x5110e58823e54e18e58e35e84e5a99cbcb12e8cb2aaf5a3e85e3ae89e354e18e88e3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 := dS 259 [0x13a52f24635e013524767e0135247c90a1d35247c9013540e2408049e1352470139ee246004d13524701352fac72f40881e01352fa408014d1352470135db2fa408cc01352fa4083801352fa408e8c9013527e89a01352707ad1353a478dd01353a4798e01353a4776e013524725e01352470da1353927e8e0135247b9d0135247]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 728) (nx := stop_x_6) (dH stop_P 934 369 [0x14ee82e307ee751e0a6e3a8e88e33e85e38e80e2a9e33e639ff5e03fed3e6d2be33e0a1e1513aaf0c8f0e203e10e44feabab2200ee31e27e2a0e5a6e60e1228810e2a2e307ee73a9f13a5fd330e12244552204ee324fe881882166124fe0a0a11d113acf31e12244552200ee324fe11d210ad5d2536124fe13d1030660a0a24fe1e0a3a4f1e83e637ff882d7f1a5a1fcf3e5d223c3c6e5a3a6f223a3f1e837ef22e3c2d6f20e3c0e3efe2e80e3cd3c5e5a0e3c0e82c3c1e24e88e9224466451aaf2aaaa20e82442246640e80e09e6d552440e21e46643e21e4369f2299662e4d552441e12e71e8b7e6335511e46e1224410e58e3003a2f3e2d221e42c4e20022883c2e8222abf0e00e2446645e2773e6335511e4220e57e122441550e79e3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ stop_d_7_6) ++ (stop_d_7_7 ++ (stop_d_7_8 ++ stop_d_7_9))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))) (LevelN_append (LevelN_append stop_l_7_5 stop_l_7_6) (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 stop_l_7_9))))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 1374 = stop_d_7.length := by decide +kernel
def stop_d_8_0 := dS 1586 [0x80b8352460b8135247280130852408c801308524080130862473b180135240818013539240861d1801352408e81801352408180135247a081801360d52408681801352408180130a5240871d18013524081801352479080c1801352408d9180135240818013529240818990135240830d180135240818013524b908181b0135240818280135240818c8013524081858013247185801352408ca1801352408180136247180135624081800d0135240818380152476c180135240818010852471801308524081804ad1352408a8d18013524081801352401e083dd18013524080ba135247180ba13524088b01352478b18013524081803ad13524080b01352470b18013524080135e1d247180135e1d240869d180135240809d180135240818013dfd524083b7013524087013539240861d701352408e870135240870135247a08701360d524086870135240870130a5240871d701352408701352479080c701352408d970135240870135292408704835247197035247997013524087013524b90828701352408587013247587013524087013624770135624083870152477010852477013085240896d7013524087013524abd088a01352478a701352408b6d01352474a0132464a70132474a70135240872e013524701388246013588247701388247701358824089b701524701a95246701a952477013a952408187035247,0xb3d01352475801324601d1d524679d0135247ca01352473b38015247380153924761d38015247e83801524738015247a7380160d5247683801524738010a52472b38015247380aa152473804815247193801524738010d15247389901524730d380152473801524b97381b015247382801524738c80152473858012463858015247ca38015247380162463801562473800d0152476c04813524086c28013524086c0136247013b7d524701335d246013f7d24601085246027d135247010853924768010852470163d0852470aa10852470481085247190108524740d00852460b80852460b8108524799010852471b010852472801085247c801085247580108246ca010852470108624601085624701363d52470481308524]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1374) (nx := stop_x_7) (dH stop_P 219 7168 [0xe5dd5d4a2ecad2eeb3e78a8a8cfe71e5d4a4a3e9d5d5ebeb2e94e74e5d881e78cfe573e91eca9973e5dd50e4c5ecad554eeb1e8a5ae2556e6defc07ee7ba70e50e7d0e71c0e78a0e2a6a6a1e7001e7fc2e71dfed1dfed2add2add2a1dfe1dfedd2afed2afed1dfe1dfe2afed2a2a2afede8ad7d7d1dfe1dfe70dcfe1e8ad2afe7dd71e8a1e22a2a001e2ababa1e2a1e1dfed0e2ad0e2ad0e2a1e1dfed0e2a22552e602e2a99d2e2a2afe2afe0bee8a255221dfe1dfe7553e8ad2e2a77d97dca71e8a4ad4a11dddd1d4a4ad13d3d4a4a3d3d35e8ad8a8ad5e8a2afe2afe04ee73e8ad0e7d0e7d70e1dfe0e708cfe775ffe2afe1e70ebf6ffe1e78a2e71d5d5d1dd4a4ad1dd1d4a4ad77ca6aca6ad3d38ad6a56feec3e8adec2e8a2afe2afe8e70e8a25522cccc70e5d54e7a4fe9770eafca778a0e74a1a1a111a1a1d4a4a95e6ad6a6ad1e6ace73e6ad70e1a0e7d70e51fe0e7d91e7dd1e76a707ee6a3e7bbbb6a6a07ee05ebbbe0d0a0a70e0d006a6a5ebb4a11fe11fe1111fe11fecad4a4acaca3ca3ca4a4a31eca5ebbdbbbbd5ebbd304ee73ebb0a0e700e7d0e70a0e7001e7dd1e71e6abb2e7ca553ca4c4c32eca6aca6aca4a4a6a0eca1e3a332e6a0e3ffe3ebb3ffede30a007d0a0a71ecadca772e6a2e73e31d4a11dd1d4a4ad16ad6ad4a4a6ad6ad6a19ee72e1d013f4a4ad9cfe013fd9cfed013f9cfe6a0e9cfe6e6a,0xa2fe01e78a2e71d5d5d1dd4a4ad1dd1d4a4ad77ca6aca6ad3d38ad6a56feec3e8adec2e8a3bfe3bfe1e5d53e7b9feca770e8a800228870e5001e78a8a1e79b9b70e0778a0e711a1a111a1a1d4a4a95e6ad6a6ad1e6ace73e6a8c70e1a0e7b5fe0e77c0e77bfe01e7124f11bf1e76a707ee6a76a6abbbb6a6a111fe11fe1111fe11fe1d4a4aca2e11fe4a4a31eca5ebbdbbbbd5ebbd2e1d6e7dd0e76a0e74ebb0a70e11fe0e7b4fe0e70a0e7001e7123f11af1e71e6abb2e72e11fe4a4a31eca2e11fe4a4a6a0eca1e3a333e6a3ffe3ffe3ebb0e3ffed0e7dca70e6a3e31e6a1e11fe148f0a0a71eca122fca773e6a2eca773e3d10e06fe1106fe06fe7e1770e10e720a0a78877a9fe2770f7f1a70e0a5e1d4a4a151d99caca4e12e50e1551511e58e1a10e5ce1ba0e13e7b2fe61fe61fe71e510bf5770e1a0e03e11e4cd5e21e7a6e600ee7b7a7a7d71e4c77dd7d27d67dd71e7bba4a0204aba20e704a2a22a4a0248fe48fe0204a48fe48fe5e7b3e4c77114a4ad4a3d7b48fe48fe4e70e7b27d71e4c0e78efe137f7710af2778bfe6770ecf0e9f777b1e4a5510e4adafe4a99caca6a2e4c5efe32e4a0e4c5e2d1e4c1e7a6e6de07fe09ee7ba0e700e74c77001e7d2a1e76a6a1e7001e75b2e79e05eeb5e0d887d2e01eeb06ee08a004a5511553ca4a4a35eebd2eeb04df3ce73eeb870e50e7d0e780e78afe91e7001e7eb774,0xe9caca99e3fe6aca6bfe0e6a0e11fe220a0a20e93eca3e90e2ad9fe1e91eca6a6a6bfe6a6a0e4c11dd1d2e4c16ad6a1e4cd6ad6a1e10e6adc0fe1dd16a0e36a2e118cf2e4ce8fe181f1171fbbfe17ffe337efe335efe1d1dd3e1b3fe4e4c67fe139f110efa5fe1d8fe33a1fe335efe14e4c0e6a15511e5ec75fe75fecaca556aca75fe75fe2e91e1bffe75fe75fe1180f5192feec591fe337dfeca2e17cfe75fe75fe10138f5160feec5570fe3389fe334e5d515d11e6a0e36a0e956fe1d5115556fe10affe011d10e06fe1106fe06febe100e10e720a0a70077127f27718fe18fe70e05e1d4a4a151d99caca2e12e50e1551511e58e1a10e54e118af0e716ff54e106fe112e50e714ef0a0a71e5126f5770e1a0e05e14a4ad4a1d7b49fe49fe7d1e4a188fbefe2e790fee1fe770e7b0a055f055f72e4c0e7142f877adfe27705fe05fe77a3fe0a777b1e4a5510e4ae4fe4a99caca6a2e7b5efe10e4a2dfe4a4a15511551ca4a4a35eebd2eebcffe2e1d9e73eeb870e50e7e0fe0e780e721fe21fe1e7001e7eb774e5dd5d4a2ecad2eeb768fe78a8ad71e5d4a4a3e9d5d5ebeb2e9d0e768fe52e74e5b6fe887001e7dcfe573e91eca9973e5dd50e4c5ecaaffe552eeb758a8a51d4a11dddd1d4a4ad13d1d4a4a3d3d35e8ad8a8ad5e8a3bfe3bfe0e7d3e768fe3e772feb8fe1e73e8aea0e700e714bf0e79a0e7ebd779b9b1e7,0xafe5e5baba3c20a0a21e5acfe5103f1e91eca997afe1e5dd50e4c5ecad556a6a55115d0e71e5dd3e54c55d3e5ecfe56e1aeafe50e1ad5575166f1a11fe88fe0e588d3e58870e5220a0a20e50e2aa8fe00e1a1e11fe1a1a88fe0e513e5d4c4c1e56acacad3e910e5d556a1e53e1711d3e15e5ba1120a0a11e511ff511e5711d113e90e03e14cddd0e4c51a6f1a0f4c4c19cf4c08feecec059f059ffafa182f165fbafee2fe6dfe0e08fe0a000a2e4c8ffe4cfa0013af0e2a101f022fe22fe71fe0e00f0f95b6dfe551551554a4a6acaca6a2e08fec0fe1ec7e4fed0e782adafe2a8d8772a0e54a4a2e54c6eca4c4c0e5d556a3e9164f57d99cad6fe4e51e4c1e5abfe5a7fe1e5757d5d3e91eca99d6fe551a14e1a10eca5e15e1aba1120a0a11eca12bfca110e6a0e01e12e1a4a4a4ecad116a6a3e10e70eca0e1a1eca6a6a4a55d5d1e54e11fe6a552e6ad2e5c1fe1e50e3ffed550e35bcfe6aca6cfe0e6ad5d3e57572e5baba37a0a0a7a1e512af5112f00e6a1eca6a6a6cfe6a6a11fe11fe6a2eca4c4c2ecae5fe6aca87fe0e6a1e11fe1e4c1eca129fca111f00e6a1eca6a6a87fe6a6a1e11fe6a4ecad6aca1e6a11cad0e71ecadd1ecadcaca3e919af552e6a3ffe0e9163f6aca79fe4e560a0a61e511df5a6fe1e91eca6a6a79fe3e5d4a4a2ecad551e6a115d0e71e5dd1e52e11fe4a4a9d0eca554e9199f2e6ad1e96a2,0x5bd5b3a3a0e1550e153ad07ee3ad3a21e5bf3fe23a3a221d3f1e3a50fe3a3a1c1e3a8e21e7a6e6ce7b2e11e5bdd1d21d33d331e7b5efe1ba10101ba15bf3fe2022a12a2016a301036a14cd12dfedae1d211e5b1e4f222e35efe5e13a3a51d2e3d112dfe110e5b993e5d5b5b5503ee3a2e53a88d1dff510e54e3a2a1e3aae2556e600ee8a1e122cccc1d2e2ad33d331e8a56fe1baba1e2a001e2ad0e2a1c3e2a6a0e2a00e2a8a2a2a0e5ae122cccc1d512a2a3e356fe1e1d0e1d0e1d5b5b13a2e3d113e51e22a2a1e5ba0e2a1c0e2ad8e2a22552e602a02e2a6a2a99d2e2a09eefc25522cccc3a1efc1e5d2e2ad3a3ad3a3a1efc55fe3a15513a5b5bd11d1e3a6a06ee3a5522cccc21e52a2a11d2f52e3a55fe1e3abe1d8811e5d51e36e1dd50e5b5e9d558a118a0e159fe59fe6abe13a0a0a1013a00e6a007e13a5b5b1513a0e3d113e6a15513a5b5b3533a504ee3a000a3a0a0a3033a2e90336a3e34c4c1e51a1a4c4c50e1ae9fe55bdfe1a11fe6efe0e5baba152f2e51e4c1e5aefe5119f00e1a1e11fe1a1a6efe550e4c1e55e1a115d0e71e50ad1e5111e4c551c9f11baf4c15d111aff16aca14c3e116fe16fe00ee1ba11000e1b7fe4c12e4cba11711d117110011131f21123fe23fe10e03e12e510e59e1220a0a10e50e2a10e6b10e01e12e54c4c10e5caca6e10e5ba11e57115d1e51b9f1e5ebfe1eca3c3c5167f9ca7,0x2efe7222febfdfe21af3a82fe720cf207f20af3a3a2e8a77ea10101ea11f5f3a1e2efec2fe13e8a019b3a0103a9b1771e8a1d5d5d1dd5b5bd1dd1d2efe2efed773b6a3b6ad3ad3a2e8af2fed2e8a1e5d5d757219f3b20bf3b209f0e8a7200228823e8a3e5003a0e8a2a2a3a00190097755d70e58e1d5b5b7eb556a0e3ad3a9e13a4a4a10e56e3fc0e11a1a111a1a1d45fe45fe98e6a2e1d45fe45fe7d97dd72e6a704ee6abb6a6a8c11e1a8c11f4f3a7c17c3a96fe1991e2f11d7f3a99779e6ad0e7d3b3a3a8e13a0a0a14e3b6e1d5b5b7d0e3bd0e3bbb3a3a6e6a12bfe2bfe112bfe2bfe1d36fe36fe3b3b3a3b13b36fe36fe3a1e3bdebbd2e1dd36fe36fed7d3bd7dddd70e6a2ebb770a101010a11f3f3a0a10a3a95fe13b3b80fe11d6f3a3b3b1ebb1e6a771ebb155159fe5b5b3a2e3b6a59fe159fe6a59fe6a2e3b3e6af0fe3e3ad0e3ad3b3a0e6a7e3a0033a0a0a3033a0ce6a3e59fe6a3e3ad13a3a1e1d5b5b151d56a0e3ad04ee3a202f0e1baba3a3a0a0a152253e3a2e55e1d111e51f0f40fe40fe10e51e34e1d5b5b1e52e3d5506fe11ba2e15513e509ee3aba111e51fff53a3a13a11e55e3a5e1ba0e1d1120a0a15221e34e1d5b5b151d2e3d113e55e2d1e5b2e7ad0e5b3e601ee07feba203a02ba3a7bf3fe2022a3a2a203a6a3a03a03a6a3a4e07fe223ad3ad2e5bdd3ad23ad3a3ad3a3a1e07fe50fe0e07fe3e,0xd11e3bd3a1e3bd3b3b7e9225f6a3b0e579fe1e560a0a61e51d9f53a2e3b2e6a79fe3e5d5b5b5e9115d1d11e5d3a1e52e2bfe5b5b9d0e955ae93b3b99224f6a3b0e6a6bfe0e2bfe220a0a20e93e3b3e90e2a3a3e96bfe55d00ee1d5b5b151d993b3b11fcf116a6a2e1ba110011220a0a10226b6b000e15e53e06fe553a3a1e1254f0e1232f58e13a4a4a10e51e34e1dd10e5b11d0e5d0e56a0e3ad6e3a1bfe2e1551511e50e1a6a6a1e1200f7e1253f0e1231f54e16a112e506fe06fe11ba112e51f9f0a0a11e50e1a2e1d13a3abe1d5b5b7d577dd776a0e3ad3a8e1224a4a10224e32e51e1dd0e5b724cf244f24bffffefcfefbfe218ff7fe208fc5fe0e7b71550e15fefed993b3b6a1e6f14a1e7b0e5b2055f055f2f6fe23a2e5b822860a0a6772e7b6e5bd5b0e10e5b24af243f2e7c4fe3a6e15b7d577dd776a0e3ad3a9e11e5b3a226e327fe0e155115513b14fe14fe3a8eeb2e1dd14fe14fed7fafe3a3a20ef3a3a2eeb771e5dd5d14fe2e9d2eeb8a222ffdfe811e5811f7f3a1e14fec3fe1991e3b99773eeb81fe11eeb1e5d14fe14fe6e9dd57222f5fdfe993b0e571e5dd50e5b5e9f1fe552eeb8a2e51f6f8897fe0e581fe511d8f53a4e9772e52a2a13eeb0e52e720df3a5e1224a4a102a2a1e36e1d5b5b78a8a76a0e3ad4e3a2e51d2efe11dddd1d2efe2efed13ad1d2efe2efe3ad3ad3a9e8ad1e8a11d7d11d2efe,0xa2e0a71e4d4777c3a3a0e0afe2e0a775e3a5e0d0d44d7e09a0e0d0e02e9b7e09b9b009b9b009b9b009b9b5e03a4433a33a38a08a2e0d0d09b1e09b9b2e0d4470e03e9b001e9b207f0e3ab8fe75b5b1e51a1a262f5523ef1a2bfe0e56efe1e51e5b1e52e1a6efe550e5b1e55e1a115d10a11e50a3a1e5111e5b55285f1277f5b15d11c7fe16a3b11d116fe16fe06ee11e5bba11d11d11ba110226b6b002e155ae1220a0a10e599000e12e55b5b10e53b3b6e10e5ba11e5ba115d1e5276f1e525af5229f93b0e57afebaba206f1e5220a0a26e97afe1e5dd50e5b8e9115d1d11e5d3a3e55b55d3e599fe55e1ad5515228f1a2bfe0e588fe883a3e58810e5220a0a21e52e1a88fe0e513e5d5b5b1e56a99d999e1d11d6e1ba111e5220a0a14e5d11d113e92e15bddd0e5b5c6fe263f08fe08fe5b251f245f227f21df213f0e08fe6dfe20021fbf21f2f2e5b02a2a990094c6dfe551551555b5b6a3b3b6a0e08fe11fefed18182a3a2a83a82a12a0e55b5b2e55bbe9226f51d993b0e5d6fe1e51e5b4e5d51d53a5e9d6fe551a16a6abe1ba111e1a220a0a14e3b0e12e1a5b5b3e3b6e11a1a0e3b0e1a1e3b555b55d5d1e54e2bfe6a7e5d550e3a5237f6a3b0e56cfed53a3e5d51baba3a1e57a7a0a0a7a5e3b2e6a6cfe552bfe2bfe6a3e3b236f6a3b0e6a87fe1e2bfe1faf23a2e5b1e3b2e6a87fe6a6a1e2bfe6a4e3b0e6a113bd1,0xe4d17fe4d17fe0a0add0a1efe1efe72e01fe772c2f472acf2a1f70e05fef7fec5fe17fe17fe90fe70a0a1efe1efe04a0a0a0e7442a9fdd4a443e01fe05fe05fed4a17fe17fe6a4a95fed5e0a33fe33fe1d2e01fe1e0a5e41e11e01fe3a13a1d0e3ad12e71e01fe5e70e0afec4fe2e70a0e700e701fe77001e7dd1e77cd77d0e76a3e7de0067f44d7e0d4470e21fe20ef067f067f703ee09afe0dee03a4a4a17e05e703e70e1afe20df2e75e0d70e40e7d077d077d0e76a3e713fe00ddd00ddd13fe13fed2e013fe13fed09b0ddb00ddb13fe13feddbddbdddb00ddd007d13fe13fe70e00e9b20cf20afdbdb72fe79e0d0d0dbc1e4dd5e0d00e13fe0e070dee0db44ddbdb80febcdbdbdd00d0dbae0d4474e071e00e9b20bf209fdbdbb9fe712ee004ee49e05e452e0a299f6e0a296f5e428ef006a0e0a2e0afe0e03e3a42e0a5e41e0a4e42e34e6a29cf3e31e0a6a6a1e4d333e0a299f330e6a3e0a6a5e30e6a8e30fee0d0a0ad0e0d00bb6e0295f0a0a293f0e028df003ffe1e00e6a3ffe3ffe12ee00e6a1e0ad14e01ebbde0dd1e0ad13e0d0d0e06a6ade0294f0a0a10e028cf006a2e0f0fe2e6a3ffe6e6a3e0a2e01fed3e41e0a7e4337b0a7b0a0ad0ad05fe0a0a05fe0e0a7428bf2e05fe705fe05fe208fe1fe1e0a771e46e01fe3e05fe3e0a0e05fe36a6a30a0a42e0a5e41e0a7e407fe1e3ad4e3a0a0a0e70e0afe4e3,0xa0e05fe2e0216f04fe04fe706ee03e50a0ad9e0d0a0a70e08a021fe21fe2e0f9fe5570bee0da0a0ad9e0d0a0a7002e9b2e0f8fedada707ee05ebbbe01e01fe0e09afe000e6a1ebb9e003ee6a01ee0d3a1e0ad106ee0d0a0a10e0d006a0e03e6a76e6a6e0a04ee012ee0ad16abe5a2e02d5f4e0a71d3e5a2bdf000e23fe1e17e03e406ee01e42ebf4be01e42caf1e42a6f000e22fe213f62fe62fee2fe4e000ee46a0e42e5f0e42a9f0e4746e0be0a0bee05e0abe46a2e0a2dcf2e0a2d4f5e42b6f002e0afe2e01fe2e3a0eee5a9ebb00ee0a00ee00e0a0e03e0a0e02b4f006a6a2e30a0a71d5e0a4dfe4dfe1d2e01fe1e0a5e42ebb01fe01fe9ebb2dff10a0a01010a0a0e6a442e5f1dd44d31e0a2dcf10a0a2e12d3f2e01fe2c3f412b3f2a5f10e6a1ebb7efe195fe171d17107ee09ebbae02d2f4410e02a2f01e91ebb7dfe15e0d91e4d16a6a9e07180fe1d1710bee02d1f0a0a2c9f0e02b0f000e6a7ebb2e03ebb0fee0d0a0ad0e0d00bbbb2e02d0f0a0a2c8f0e02aff001e3ffebbd5afe12ee00ebb1e0ad14e01ebbbe0dd1e0ad13e0d0d0e06a6a5e02cff0a0a10e02aef000e6a212f2ebb5afe16a6a3ebb2e0a08ee05e0a9e06e0a0e02adf000e18fe1e15e0a02ee5ad0e0a6a0e0a6e00dee0ace5a7e70e03e78e0a3e0d2e5ad0e0ad0e76a3e71e01fed0a0a1efe1efe2e41e0a1e01fed2e40a1efe1efe0a1e01fed01f,0xe7cd66d67a0e67a7ad04fe7a1e7cd604fe66d7a7d72e7c77332f32bf7314f67fbfe04fe04fe78c4a0604a8c60e704a30ef6d4a06d4a1e04fe96fe60e7c03ee05fe01fe7e05fe2e7ad61d2e7c1e11e7c3a6612e71e7c9e78c0e700e705fe77d01e7dd1e7d0e76a3e701ee0afe70afe0afe01fe01fe0afe0afe25fe00d900d925fe25fedd007d25fe25fe7fafe9971e0dd0d25fe0d99d999b300f2fffbe21fe03e21fe9e0d00e25fede94e0d447077300f02fff4e95e0dd1e07c7c4e0d2e96a2e99b07ee907e910011e01e61e13a4a4a11e95e707e701ee1afe0e08c10e00e7d0e70dfe0e79b9b77d10e90e74e00dfed0dfedddddddd0dfe0dfeddaddadda0dfe0dfeddaddadd7d7d0dfe0dfe7300f21fe2fff21afdada701ee9b9afe9b9b0dfe0068c6d0d0e0d8cddd61e0dfed6d0d0d0d0d61e0dfed00e7900d90dfe0dfe6991e2f699dddadad9dadad0d00760dfe0dfe70e0d0d077077219f9970dee9b4e003ee95e72e03e75e0d0e07c0e021fe5e91e703ee90e02bff0e94414e0a6a6a0e49e3ae12f8f0a0a1c1c0e0a2f6f0e42f4f0e4bb3e32f1f11e0ad10a0a5e13e4a0a0e7218f70e0a0e14e4336a6a17e0a2f5f0e42f3f0e401fe0a0a2f0f7b7b0e79dfe4a4a5e0d0d44dde03a4413a13a2e35e71e03e782fe2e75e02f7f0e09a0e021fed009afe0e02eff00eda3e70fee00eee0ad2e452e0a2f1fae0a71e4d001c2e0,0x970e0d8e90e07c2e0dce0361f2e003ee1ad2e072e06075f075f60e030af000dee1a2e00e8cce0d0e07c08ee92e00e8c7a7a0a0a10e0309f1e070d06ee96a0e9d6e90e01e7cd66d0d002e7c0e9007a1e7c35bf61e97a007a1e7c33bf632cf06308f6021df99bafe05ee22fe0e08c41e08c6001e7cd41e9358f67430ef6d4765e22fe8e01e7c7e07c05ee94e01e7c0e0307f1e070d12ee900ee0ce1a354f2e0342f074f074f10e031bf0005ee6a3e0d0e07c5e03e1a70e0d00ee1a0e8c7a7a0a0a002ee1a8c8c1a1a8c8c1a1a8c8c0e1a0e00e8c1e1a7a7a0a0a1335f0131af306f2e18c1e1a8c8c09ee1a1e0a2e7a1a1a1d2e7c2e6a7c7c5e6a8c11e1a8c12e9358f1d6997c7c2e1341f2e7c334f91319f611e6a7ffe196fe171d1710bee6abb6a6a100105ee92e16073f073f10e9303f3e991fe04ee6a01e91e08c0e97c0e9d6e91e2f0e976e91e005ee96e0d0e07c4e93e0340f4410e0302f5e970d09ee93e01d4e8c7a7a0a0a5a5ad0e8c1a1a0a0a1011a0071e8c7a7a0a0a1333f01316f301f1e11e7d0e8c7c0e8c00e8cd0e8cd10e1a0e8c0e001ee18fe07e18febe0ae1ade705ee1a3e0dd1e07c7c1e0d2e0d06e1a3e72d7f0e1a0e07c2e0d2e0d00ee005ee1a8c8c3e07733ff63fe63fe10e0315f000dee1a0e02e0ad0e8c7a7a0a0a02e1a0a0a1013a02e8cde70e8cd0e77c0e7d01e7dd1e7d10e1a3e701ee26fe4e01,0x13ee8d6e45e871e4d002fef2e021ff5574e005ee41e5371f0e41c0e4779e05eeb5e01eac21fe2e01eeb03ee08a08ee03e50a0ad9e0d0a0a70e0d006a2e021ef55703ee009ee5d4410e0d0e90e03e978e51e4d05ee96a0e57707ee0defc5e70de75e05e02fe8a0e2a0e1afe6e02efc3e77c7cce09e1a355f2e01e7c0e0325f0005ee1a0e01e7c4e08e1a70e0d8e1a0e8c4e7c1e036cf1e8c363f2e7c8c8c00d4e8c1e7c1a1ad198c8c5a5a6600e8c34bf11344f2e7c8c8c71d0e8c336f01324f62e109ee23fe01ee02e1a0a0a14e07a7a0a0a10e030cf02e101ee6b4e08c8c008c8c3e00e98c8c008c8c008c8c6e6b1e0d5e0362f2e001ee1a34af0343f4433cf0e030bf07ee93e0dd1e07c7cce]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 1566 [0x12c5246c8012c5247c80132c5240849013524749c8013524085801339247580aa1324758048132475899013247581b013247582801324758c8013247580f81346580f81324758013a2d46585903246585901324758062d32466858013247580481352408195801324758280135240858c8013524080f8135460f813524759035246590135247ca0135392408ca0aa1352408ca0481352408ca9901352408ca2801352408ca58013247ca013570e240801354c247ca01354c240892e0135247013624601356247ca01a7d524701b1d5246ca01b1d5247011d135247ca011d13524083b0136247013639247f8d013624778013626780136247013624f5d701398626013986247a80136247013d8624771d01362470136247970c013624722d0136247013695d2472b01362470aa1362470481362470b0136247069136247bc013624799013624730d0136247013624b971b0136247280136247c8013624701356392408780135267801356270135982601359862701359862408a801352470135d82470135d86240861d0136247e801362470136247a701360d62476801362470130a6247d901362470136292470aa135624080481356240806913524706913562408190136247010d136247990135624081b01356240828013562408c801356240858136246580136247ca013624700d04813524082800d0135240800d0136247,0xbc280135240828990135240830d280135240828013524b908281b013524082806ed1352408b8d2801352408280135249bd087dd280135240828d9d01352408a8280135240801356b2472801356b240876d280135240819d280135240828013c7d52408f9013524728f9013524088b280135240861dc801352408e8c801352408c80135247a08c801360d5240868c801354771dc801352408c80135247908d9c801352408c801352924082bc801352408c80aa135240819c801352408c8010d1352408bcc80135240899c801352408c8013524b908a9dc801352408c801352411e0828c80135477c0132467cc80132477cc80135240801309246013509247c801309247c80135092408c0dc80152470]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1374) (nx := stop_x_7) (dH stop_P 889 7651 [0xa19fe19fed1d2a12a19fe2ad11ca2a2a9d2a2a32252a2a2e8a2a2a2e8a66200224423e8a0e2a1e8a0e4b000e655390f5388f2a2a1304f2a3f223f8a00e8a1e27e2a0e06e67e8a2e2a1e31e122cccc10e0303f332a2f331e8a92fe1ea10e00e2ad0e2a9a0e2a6a7e2adada0e00e2a0e071e2add1e2a5e0d02a44d9e0be8a9e0d0e09a0e0d7e08a3e039af4410e0302f0e03e300708a0e0221e088ce27e0252210220e04e8700301f03e2be01eea2a224e0d5523e06e8d00eaea4e27e03a3a221022884e03e73e22e01e72a2a1e79b5a5a2e0d550e70e2d0e2d222e9ad3e2be69a27b22d3afe22d9a9a2244ccfe4cbfe22762a1f3e23e9a3e40220e9a2a2203e6d552441d0e2d22d221c1c4e2d229a9a9e63a3a2213a22170e9a44385f43e73e20e4001e72a2a1e79b66000e6d550e75e0d02a44d9e02e544d52a2adbe08a07ee0d0d0d2a1e4ddde02e544d5581fe2a55dd9e0dd1e4d7300f02fff6e0222ffdfe1e568fe75e0dd1e09a9a9e0dd1e08a8a1e01e27e2a0e06e60e1224a4a10e2a2e35e709e7ea70e00e7d0e79a0e71e09b9b1e7d01e7d0e78a3e71eaa8e55e31e4ae1378f441c1c0e4eb556a0e9376f4e9371f11e5d1555e11e4a0e40e7fcfe75e8ac4405fe0e4375f0e4373f7b7b771e80e14e4335514402fe4a4a5e0d02a44d9e02e544152a2a2e35e709e75e0377f0e09a0e0dd009b2e0374f2e0372f0e08a3e7,0xe0d3e0babad0d0e2d2de03b9f554425223abf5e03a0f224420e030bf2e0229f55167f0e0dd1e09a9a1e0d7e0d0e08a0e070e0d3e09a2e0d2e04e2aba2a2a4e03e2ad203ee08a2e0d3e58821e2a1e0d0d3e071e0228820e030af2e0228f55166f000eea2e01eea2e20e0d0e09a0e0dde09b0e0d4e00eea55441522100d08a6e00eea224412e070d0e0309f1e02e11e9ad22d03e2a9a9a3e2a1e02e42e2a20021e9a3b5f22e4b00620021e9a395f20e0308f602a6f06227f4b4b165fea40e00e2a009a9a7e2a9b40e00e2ad0e2a8a0e2a71e2add1e2a8e0d03e9a5e00e2ad0bee01e9a5223aaf00d08a8e01e9a2e0709a0e0307f2e0226f55164f5e0d0d0e6d62e04e9b3e02e5446552a553a9f000e9b2e064460e09b2e0225f55163f5e0d0e09a0e0d2e0d00eda0e070e09b00ee09a0e0d8e2ad3e2a2e9bae04e2a2e0224428a2e0d992e2a4e022442d0d3e071e09b2e0224f99e3fe1e06e8d00eaea4e27e09e54e8550e80e51e8001eea2a555e0223e0100306f5a5a5571d0e2d22d221c1c4e2d229a9ace64e8a3b2f22e8a3e2d222a222a223aff220222a222a2203e64229a55391f538af22162a5f8abbfe27d715511e52a19fe19fecaca551ca19fe19fe2e95e8ad0e8a2a6e8ad10a11e50a1d4b1e19fed10e8a2a2a1e8a1e91eca992a2a2e139bf19fe19fe1389f518a8a1305f332a4f33f2fe2e8a553e8a1d52a2ad12a2,0x5e039ef2c2c398f0e0d00313f2e022ff5516df07ee02a2a2c0e2a3e1f2a2a002a2a002a2a04ee055cccc252e2a3aef2a01e2a3e066cccc23e02a2a1e0312f2e022ef5516cf3e0ba2a05ee05e82eba2e0a1eba3e5a00fe0a0a3b7f0eba882a2a09c009c39df0a0a397f1eba38ff02ad2a0311f9c02abf09c22df00fe00fe16bf2a2a1e83e0f2e20e00e2a10fe0e2a3c7f3e2a3def0e2aeaea1e602e2a9c9c0d6d5a5a3c4f2e2a9c6688200fe2e2a3adf4b4bd4b200fe2e2a3a5f4b4b00668822e0d2393f038ef1e2a37cf0310f602aaf0622cf4b4b16af4e81e09e2001eea3def01e2aea3e21e2a0e00e2aae09b2005e5a00252a2a15d5882a2a880026e010030ff01e9ad223ddf1e2a2e9a6e7a3c3f1e2a885c5c21e9a3b6f22e4b447a7a5c5c21e9a9bfe2cdfe2e2a30ef642a9f46fefe4b4be4febaba1e2a001e2a9a2e2a92a0e40e2ad0e2a50e2a0e43e81eab881e2a3dcf43d5f222a4e9a2a2a5e9a2e7a3e49644923c2f443bdf2a88abab21e9a28fe28fedcc28fe28fe3aff242a2a46447a7aabab239cf2e9a443e9a38cf42a9a9a430df642a8f4622af28fe28fe168f2ad0e2d21e2a9a9a5e20a3e20e2a2e9a2e2a4e9abe628fe2a2a3acf5cccc228fe2a2a3a4f29a0e40e9a392f2a38bf2a2a37bf62a7f3e07e2a9e02e58811e2a4e0228810e030cf1e02e11e02a2a002a2a006e2a7e02a2a002a2a000e2a0e01e2a1,0x2a8a2a2a3a7f3a6f2a2a1d19fe11dd2ad12a19fe19fed13d1d19fe19fe3d2a2a35e8ad0e8a2a5e8a34fe1ea10101ea1d4b1e19fed12eda0103dada2a2a2e13fbf19fe19fe1390f389f388f317f332b1f33233f2e8a013e8a5e0d0d44d8e002eeda6e03faf4410e09b0e03e3a4e0dada00dada00dada00dada005eda00dada0e01d2eead0eea2e22e08820224afe1d0eea22881082f2214afe001071eea228870e0316f4afe02adf01e11e7d0eea9a0eea3d7f0eea1e09b5a0e00eead0eea8a0eea8e0d0d4a4adbe02e54a4a151512e04e70e46fe7705e7232f2e70e0dd1e09a9a1e0dd009b2e0d2e0d0e08a3e70e09a2e0d2e0deaea2e03cdf2e0d0d1ffe1ffed03ee08a2e0d2e0d551ffe1ffe151511e0eaea3e0773f9f1e1ffe70e0315f2e0231f0e116ff72e2d0eea2e20eead0e08820223a0e1228813a222e32eea3e709e70eead0e79a0e71e09b9b1e7d01e7d0e78a3e71e9ad22d22d21e9ad226d6e62d3afe21e9ad23afe22d6d3afe627d72e9a77ccfeaccbfe314f672acf28bf7fffe3afe3afe7ea20202ea2774e9a029b602069b2d4a1e3afec2fe20e9a2e2d22d1d0e9a0e23ad6e61e11e9a3a222e32e73e9a385f9e7ea0e700e79a77acd779b9b1e7d01e7d0e78a3e73e23e01e83e4f225e8d222a221e83dff001eea3ccf222e9aeaea1e02a20002ee6d525221022880288d27d2d3e8100603cbf9e0552c2c3b8f,0x28fe62415f40af23fff2e9a392f38cf38bf023e9a31cf62faf2b7f28ff6238f28fe28fee6fe000eea0e00eea2e200ee00eea22441da2213e00eea224410e09b1e02e10e0d0e09a0e0d0e02a3e0d00eda0e070e0d3e09a2e0d2e0d02a2e0d2e0d0d44d8e04e9b0e0dada2e0d2e0438f5544431f542ef5425f001e9bd2e072e0406f03fef443f4f0e09b2e0237f55bcfe5e0d2e21e00e9b4e01e9b2e01e9ada22424f5e01e9a0e09b2e0236fdadae5fe5e00e9bd0e02a3e0d00eda0e070e0d8e0d0d0e6d62e03e9b7e06446dada2adada423f000e9b2e064460e09b2e0235fdada173f5e0d0e09a0e09b2e0d00eda0e070e01e9b3e0d2e0d2e09a0e0d8e2ad0e2aae03e2a2e0224428a08a2e0d0d0da2e2a4e0224423bbf03baf1e09b2e0234fdada172f5e0d0d4efe4efedbe08a8a1e0ae8a41af2e03fdf4efe4efe10e031bf2e04e8ad0e09a0e0d0e02a8e00eea70e0d0e02e2d0eea2e20eead0e088202230eea02ee8ad0eea9a0eead0eea2a0eeadada0e00eea02eea408f0228810e031af332b4f3e3eaea71d0eea2e2d22d1d0e9a0e23d6e62e8a9a9a5e8a422f2e8aea10101ea10e8ad22a12a2420f1dada0103dada9a9a2e13fcf2e9a391feb38af319f332b3f331e8a171f1c2fe171d1711e22e2a3e23d6e67e8a1e2a1e8a1e122cccc12a81fe2a318f332b2f331e8a170f1dea1e2ad01e2ad0e2a9a0e2a1eda0e2a00e,0x4f0cfe2a2a429f0cfe002ffe401f2c2c3f7f0e0322f2ffe02bbf02ffe23df0cfe0cfee7fedd0d2c03eaf46bf46af1e0d0cfe0cfe0407f0d02c2e0d001e2a46bf046af0464f0e245ff2de00cfe2e0439f552c2c252a2a428f1e041bf2e0407f222c2c20e0321f2e023cf5517af0e0dd1e09a9a1e0ea7e0d0e08a0e070e03d7f0e03ebf0e09a2e0d1e00eea3e03e2a45df2a03ee08a2e0d3e5cccc21e2a1e03d3f03d2f1e022cccc20e0320f2e023bf55179f2a10fe10fe45cfd10fe10feea3ebf46bf46af44ef10fe10fe9c44af2a2a9cead9cddea00fe10fe10fe433f00fe2a2a427fead00feea9c41ff00fe9c400f10fe10fe3f6f393f38ff38efea417fdea31ff9c2fcf2baf291f9c23af00fe00fe178feaead010fe2eead0d002a2e20e2ad20e10fe0eea01eea9c9c453feaea0088202a2a9c009bea9c9cdea02eea43ff000feeaea2288100fe2a2a1eaead18a0eea9c001eaea417f040cfeaea228814e03cdf0eea31ef9c02b9f02e11e9ad22dd3e2a9a2e2a226452f2e6449f2e2a243ef4b21e9a432f22e4b41ef4b62416f40bf21e9a3f5f22acdfe2a31df62fbf2b8f290f6239f4b4b177fdea1e2ad01e2a9a2e2a9b0e2a00e2ad0e2a8a0e2a3c9f3c8f2a2a2e2ddd2d2ad22a3e9aea20202ea22a2a0e9a226451f2e6448f66442f66029b6069b2243df28fe21e9a28fe2a2a426f28fe28fedcc28fe28fe420f6641df,0x33224a4a11e70e42e71e21e02fe0e70e4380f2a2a492f0e648ff0e648af3dfe3dfe0e78e21e7a6e61e11e02fe0e2a2e307ee7880eab0e702fe779a0e2a6a6a1e7001e7d0e753e70e9aeaea3ebf003eafea1e9a9e9bde8aea0071e9a0e00e9b9afe9b9b1e8a9e0baba2a2a5e9a5e04e9a2a2a09ee004ee8a8e01e9a3e02a2a1e09b2e01e8a9e29e1afe0e1224a4a15e95e70de7d70e00e7d70e84fe0e79b0e2a1e0489f70e93e70bee09ffe0a0ad9e0d0a0a70e037ff006a2e023ff9ffe9ffe70aee0224415e05e70de75e0d70e40e737ff0e2a1e1afe488f70e9ffe3e715511e52a3cfe3cfe3b3b5513b3cfe3cfe2e96efc2a5efc0a11e50a1d3a1e3cfed1551e2a1e91e3b99772e1d3cfe3cfe7d5737ef2a7326f3a3a83fe3a3a1efc72efc1e52a2a0e1224410e2a2e30e2ace1d3cfe3cfe737ef2a2ad0e3ad0e3a1efc0e72e59a9a6e046cf2e201ee01e9a52242af1e041cf2e01e9a0e0325f2e023ef55bdfe0e00eead0e02a8e0d0e08a0e070e0d0e00eea5e9a0eea478f1eea466f2e9aeaead22a3eea455f02e6009b60eaea2e61e11e9aeaead18a0eea9efe22160010eea40df11402f2e9aeaeadea71deadeaea1e8324f602bdf02e12eea7e2a0e06e60e1228812e4b001e1228810e0323f602bcf02e13eaf0eead0e2a9a3e2a9b2a0e00e2ad0e2a8a0e2a1e0465f2a2c2c460f45ef02c2c2ffe02a2a2ffe0cfe2c2c43,0xeb2a9e51e4dbe981fe0e571e52e87e4d4d12fe1e4727ccfe2cbfe732bf4244fbefe1e8770e4cdfe2add2a4a4e4d5597fe3e84a4f449a9a6e44a2f49df40e7b44229a9a2a6eac1e8d44acac5e413a17440e7385f21e7243f72e87001e7d2a1e79972e4d5573e84a3f449a9a6e44a1f140e07fe44229a9a412ee0ac4e455d4e0384f0032af2e0242f5517efd444a3fce02eac05ee43e52e4d203ee003ee41e549cf2e8d2e4d1e4383f00329f2e0241f5517df2a23eac0bee0d44d0e0382f00328f2e02e544d0e0eb4e9d5affe03ee0be51e4d2e51eebce0d4410e0381f0e92e0f1fe2e5affe8e51e4d1006ee92a11eeb2e2de67e1711d11221e11e5a2e0498f225e8711d110e89a2223fe660e05e10e02e56e25e3005e11e8004e28a226a33004e30e83e52e80e20e02fe6e26e35ce1497f222e02fe8a226a0e6491f4e348df11711d1171e102e10e22e72e25e5a3e16e2ea2218fe18fe70e03e12e01e1770e22e70e27e63355176e29a2205fe0e6490f0e648cf7b7b72e49e02e5442e301ee703ee077e0495f70e40e721fe21fe76e048bf70e53e737af0774e27e5a6e12e05e75e80e0ea2a2a493f070e05e11e02fed0e81e5c88772e22a2e02fe2a2a2e02fe2e7a3e4964491e6885c5c21e02fed23dfe3dfed4a3dfe3dfe48df242a2a46447a7a5c5c71e02fe72e02fe1e4d47380f2a7327f67c9fe47240f3dfe3dfe72e29e6,0x6f2eac334f332c3f331eebe8fe1c3fe171d1711e54bff0eac3e44b8f2eeb4b6f155daa558a391f38af2e88e05e83e06e8333f1e02e15e88e5ad10e50e808ee0ea01ee0be86e5ade78e821fe5a5a6e0d70e50e708ee0700412f0e81eacd885c5c81e485c5c81eacdac12fe444bfe85c5c72eac77332f4bfe72c2f4724cf24bf12fe12fe188f7881e5c880e74bfe4bfe1e44bfe4bfed4a1e12fec3fed4e84bef0eac3e44bcf4b7f44b5f12fe49accfecbfecdfe4adf3eac2e8abab11e41e10eac2e32e71eac5e724af2e7880eab0e7ac7721fe21fe1e7001e7d0e750e74e84bdf0eac3e44bbf144b4f3a17385f79a9ad7de02e455d1e0331f2e0249f55187fd444bdf01ee00eac384f05ee02e52e4d48e0be41e54b6f2e8d2e4d4330f2e0248f55186fcdfe42eac4e81eac03ee4383f002eac2e02eac2e01eac5e01eac32ff2e0247f55185f1e0ac9e09a01ee0d44d32ef2e02e544d2e9d5184fbe0382f000eeb9e07e51e4d19e0d44192e0246f2e5184f8e51e4dbe981fe10eebce51eeb2e5381f2e59e0ceeb2e0d44d32df2e01eebde0eb008a0005ee84b3f2e45e84aaf432cf2e0245f55182f4e01eacde42a6e0be41e54b0f0e4cdfe0e471e41e5d44acac3e40eaace54b0faaaadaaaa6e44aff441391f538af9945181f97feaaaa71e54a5f449a9a6e449ef552eeb49cf11e5daa1e5229e0de54aef44190e03e9180fde55e,0xfe15fed7d71e9a04a9f1e9a339f15fe72c7f292f724ff29fe29fe73e8001e2ababa2a2a4e9a0e2ad0e2ad24e9a0e2a22abab22e42e2a15fe15fed2e2a15fe88abab21e9a52e2ad2a29fe2e2ad4b4b4462abab71e9a443e9a4a9f2e2a77338f672c6f4724ef4b4b72e2d22d1d1e9a1e7a6e61e11e9a3a222e32e71e9a01ee7d0e7d0e79a7704e6f774e2f15fe1e74dff4ddf1e74d1f70e29fe3e71d0e2d229bfe229a9a4e2d229a9a9e63a3a2213a2210e28e73e20e4d44e74e1f0e64def0e64d0f4b4b0e75e2d2e7c1e11e7c3a2212e71e7c9e7d0e71a0e77c77d91e7dd1e74cff0e793e701ee0afe3e701fe01fe0afe0afe0bee01e01fe9e01e01fe0e03f2f006a2e024dfd0fed0fe75e2d1e01fe1e7a6e61e11e01fe4222e32e71e01fe01ee70a0a0e33fe0e701fe77001e7dd1e71e0afe4cef70ed0fe3e741e0a5e61e7a5e67e3a1e67e74e7a1e4d0e62e0afe2e75e3a0e5b11dd1d2e5b13ad11e5bd3ad3a3ad1e07fe2e5b5e07fe2e14d4f2e5b4c3f4a8f73f1f394f7cafe3a3a2c4f3a3a1e07fe770a101010a15e5b03a2a12a3a0193a0103a91774e07fe77d5b13a3a115b5b8e1d5b7dd77dd77d0e3ad0e3a1e07fe75e11e5b4228e30e07fe6e802ee0ae8d155e5a2e04c7f4e871d0e8336f1e02e10dee09ade0ce58e86e00e80e03e8335f0e03e381e510ee88a002e85511e42e5acac5eeb881e5882e91e499442e14c,0x4f1f0e60e0afe2e44d8f5563e0ad449a9a5e63a3a11460e71e4d61e45e2d4e23e43a3a2214220e4d22746643e29223e47220e42a2a0e20e0afe2e44d7f552441eab334e10a0a2e1ba112eab7b11eab4f9fab16b6b332e33fe4d6f11554e10e2cfe1eab7e30e71eabd11eab0e20e0a1e16e26e30e25e11e0a002e21e84f8f0e26a33004e30e0a7115112e0a2207fe07fe2e24e13e20222a2a229966005e37e27e377112a115117112e42e1d449a9a1e45e3445e13e811e44eff419933004e30e4711d113e41e0a3e3a441e13e0a11e44f6f4110e0afe0e08e15e45e30e71e4911e41e21e12e23e10e70a0a1e21e84f5f0e218fe7a7a0e03e18e81e0a4e109fe11773e09fe3eab0e33febe10a0a4e10e0a2eab0e75c71eab4f4fab70e6b70e05e11e20e11e25e71e0a0efe221e84ebf0e24e4f7a7a0e0a3e18e81e0a6e10eabbe20e7a9e11e22e71e0a1e71e21eab4eaf226b6b7a7a0e05e10e21e7a2e61e13a222e303ee70efe00ee74d4f5e72e29bfe2d2e6333a3a14e9ade01eac5e01eac33af2e0250f55704ee08a009e7a1e10eac2e32e71eac9e7880eab0e7ac774e3f91e7001e74d3f0e750e74e8d0eac4e63a3a13e79a9a4e6f71e2d22acac5e42210e24e72e21e74e6f21e79662e44d2f5573e84a3f229a9a7e63a3a1770e9a221e9a2add2add1e9ad15fed15fe1e9ad2a2a15fe29fed29fed1e9a29fe2a2ad29fed29,0xdd20e7b227c7c20e05fe3e0aae4664468e4a1e0a4e60e05fe1e405fe05fe4a4a04fe04fe6440e4c11dd11e4c13d11e4cd3d31e12e4c7b7bd5e7bd1e12e4a4c5f4abf13f8f399f133df332ccf331e6f2e7b0a101010a15e4c0d2a12ad0104fe04fe010304fe04fe5bf5fe0e7b3e4c114a4ad211e67e4a25c5c22e4c74a4a4224644663e4ad4a10e4ad4ad3d4a31e7bf5fe10e4a0e7b1e15b5b224c4f662cbf4a4a0e28e6f5fe121e7b5b2e2f6fe7e64a4a30fe30fe20e7b6e22e13e20e82a2a226b6b660e06e17e65e10e70e0a0eab1e0a3e250ff41eab2ab221e4233cf2e33fe881e21e44f3f220e922e44dcf5521e8d449a9a5e4333a3a11420e71e4d21e49e250ef4e688228822721e86633fe0e83eab75e20e82a2a226b6b662e33fe4dbf552447e2d449a9a3e40afe44d445e11e26e11eab0a0a1e21e44f2f221e4711d110e497a7a0e05e12d4d22e7a50bf44508f488abab882246447a7aabab24aaf42395f2433bf642caf46251f76fe76fefa80e20e8501f224e7f2444e5f664e0f664daf4d5f76fe76fe8ffe24e89a9a3e4242449bfe2d442449bfe204a3f0220e40e0a2e11e21e12e33fe0a0a1e21e44fcf0e20e0afe0e06e17e45e10e71e41a11e40a0a8e43e0a2e43a44330a0a7a7a44337a7a1e43f4f7a4d7a7a3e477a7a1eab0a0a1e7a1e44fbf47a7a0e0afe2e44d9f557a44d6e40e3a4661e4661e0a0e61e4,0x12e0a0009fe09fe220e0a1e5c1efe1efe1121e75e4a254f70e5c0e11e5c0e1efe335510a0a5c5c535f4a4a2e1cfed0e5cd0e5c05fe0e1efed0e1efed7b7b72e0a772e09fe537f10e09fed109fe1e5c0e1efe04fe04fe5c5cd5cd11220e5c71e09fe75c3f9f33ff1efe253f18af3e09fe3e0ababa4a1e5c0e11e5c1e1efe15510a0a0e21e0a1e25e4a1e0a70e20e7d0e2d0e205fe0e0ad0e0ad7b7b777e21e7a335510a0a1cfe1e20efe0e21e0a1e29a0e20e0efed0e2d0e205fe0e0ad0e0ad7b7bce4a538f220a0a4e22e7a124a101e4a2209fe209fe09fe225c661efed22009e6518f5520a0e2d7e6d7b7b23e0a222e1cfed1e2d4e25e7a4a4a24a2be4a0e0a1e5c533f4e22e7a4a5520a0a1e10a0a228662e0ad28e6144fe44fe11e0ad7e6d7b7b209fe09fe20e5c2e825e4a1e28e67b7b2e4a3e2530f225e44a552442a225e7a9a29a9a224adf662cef1e29bfe22d222a4e6517f4b4b244d0e2d0e239cf5e6d7b7b23e41e02fed0e81e5c884e02fe2e22e02fe0e2a225c5c2e602a02e2a6a2a91e2a885c5c21e02fed252e2ad3e4b44625c5c21e02fe503f2e02fe1e44acf2e2a33ef642cdf46252f4b4b4abe2d1e605fe664a27b22d9e4a1e2503f221e42a22527f3e64a4b4b2441e22e42442246643e21e4d3e6516f5523e84a4f5e4dd20e7b229a9a22a2e23e42442246647e20e05fe1e4515f04fe04fe23e0a296f5e4,0x2e0a2e04fe2e4143faf05fe1e0a0e11e45e04fe2e0a6e42e04fe404fe704fe04fe0e40e04fe1e4220e0efed0a0a2271e0a22827a0e0a532f229a9a3e22e0ad7b7b25c1e0a005e22e7a155]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 := dS 1486 [0xf3d135247013554d2476801329247005d135247ec0135247e6d0135247013592d24719e0135247091d135247e80aa135270aa1352797ecd01352470135762f247a3e01352470197d3524761d0481352408e80481352408048135247a080481360d52408680481354771d0481352408048135247908d90481352408048135292408fcd0481352408bbd04813524080481352421e0802fd48135240894d0481352408d2d048135240801356a2470481356a24080ced48135240843e04813524080481324d524088b0481352408a0d0135247a0d0481352408015b3524704815b352408b6d048135240819013539240801359c247d2d0135247e9d01352470ea135247c4d0135247b3e013524701cad352473b990135272b9901352799048135240819990135240852d0135247013508d2471c013524730d048135240830d9901352701355c4601355c24701334d24601382d2460121d5246015d135247013588d2470135392b97053d1352470aa1352b9704813524b908e81b0135271b013527971b0481352408191b013524081b01352b9713d0135247d4d013246013cb2460135cb2470173d5246dc0135247280135394761d2801352408e82801352408280135247a082801360d5240871d2801352408280135247908d928013524082801352924082b2801352408280aa1352408280481354719280135240828010d1352408,0x5fd135247f8e01352470d3d1352470135298d47c901352479a013524701352fa47e80135392701353a4601353a24708ad13524709e01352470da135247013564d24706fd13524701d013524739e0135247e2d013524701531d24636d01352474cd01352470135e0d2476801353947e86801324768013247a706ad13524738e013524702a13524746d01352476cd0135247013502d24701cfd35247007d135247e7e013524702ad1352470135a5d247013539279709ad135247d0d013524729e013524705ad135247f7e0135247023d13524768d9013247013c1d5247017d13524708e01352470]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1374) (nx := stop_x_7) (dH stop_P 1354 5194 [0xe65c7b7b2725c75c5c0e0a0e5c1e0a22d4e25c5c8825c0e82242343f40e8003e23ddf225e4522f5521e8d229a9a6e427b7b47427d21e4d21e4229a1e2d6e23e688228828220e8228661efe0e83e5c86e22a22883e6521f55244220efece205fe44d445c5c0a0a22d7b5c5c0e0a224227d7a7a1e0a002e24e4d22d224e4155144220e0efe2e1efe2111efe0e0a22427a1e0a002e25e415510e0a8e4d7b7b272d71a21e41a21e40a0a9a1e4d1e4d0a1e43e7a2e47b447a5c0a0a7a47a7a4475c0e0a7a7a43fef7a4d7a7a3e4d7a7a0e0a002e7a5e41e05fe520f557a440a0a6e4604fe04fe4644664661e0a1e63c3f665e41e05fe51ff5563e0a6e67b7b47467d21e4d61e4ce25e427b22d04fe04fe4422d22746643e29223e490e22a225e451ef552441e5c1efe1efe7b7b5c5c11549f5c0e2cfe15c3fdf342f1e1efe0e11e5c1e1efe1e7b0a0a7b7bd25c0e9a2e5c1e1efe0e7a75cd7d21e5cd4a1e5c0e22e0a0e7b1e29a0e20efe2e22e0a7b22541f0a0a22827a0a0a7d7e22e7a1e7b0e0a5225222e0a0e21e7a2e69e7b0efe0e10efe6e69a9a2e14c6f4aff13fcf21341f332d3f331e7b18cf11d71d173e23b6f252bf3e6519f4e7b714e7b0e9a111e7b2232fe32fe224aef662d2f7bbffe0e28e651df122e7b41e28e64472d75222a225222a221e1447b7b0e87e4661e41439af340f447d1e80e15e41e7b0e4d42d44a2e4,0xee1a1eba7e52eba541f0a0a10e0408f001a0e05e1a1eba113e09fe3e50e1a6a6a1e1d2e10e09fed113e5d112e5ba113e50e1a04ee101ee85e04e83a0f0034af2e025af553c7e8573f7e856ff2e808ee0d2e801ee04e26fe9e0a3e01e26fed6e0a0e0406f0026fe0e03e3ce0a6a5e0a56ef2e0a0e01e20e30e0a6e21e304ee157df229a9a0e257af0e2578f0e26a0e0a571f4e356bf11e0ad10a0a1e12e0ae13e20e02a2a229933005e31e8005e28e30e52a11e50e80aee03e50a0a16e005ee7d07757cf00ee756df5e75e80dee0ad2e84e0ad3e0a71e8405f88349f2e0a259f7d701ee88e0a50e0a56bf0e0a9a0e0a779e02e544d5e0540f447348f2e0258f55704ee08a002e0a573f0eba2e85e0a1e5a1ebad0a0ad82a2a8d00d1eba53ff0a0a70e08a2a7347fd02d8f07257f7d75e01ebaae8dae80aee5a9e81e2a1e81e2a4e05e86e01e2a0e0346f2e0256f5570bee0d44d9e053ef4470e0404f006a2e0255f7d72e0ad0eba2e80ebad3e0a1e5a2eba550a9e1bfe0ebad1153df0a0a74c8f57403f39ff7345f332d6f331e1bfe775ebad3a1e0ad1552a12a3a551a1a1e0a1a1a772e1bfe1e51e0efe568f8e0efe55bf0a6e62e1d0e0efe8822160a0a10e0efe543f0e1d0efe72e0efe4c7f81402f21344f612d5f0a2e12e0efe534f3e0efe00535f0e23e4f252cf3e61095f095f10e0a3e2110a0a228661e0a8e615510e48,0xe0a72e0ba001e20e11e0a0110a0a4e21e7a01ee17e22e0a59df112e06fe598f11e0ad10a0a1e1220e5ae12e26e5a59cf113e58e20e04e10e52a11e51aee85e0a532f5e8419f88353f2e0a261fdd18ef01ee88e0a50e0a598f0e0a00e0a720aee804ee5ade81e2a8e5a5e86e02e2a352f2e0260f5518df9e85e0a1e5a2eba2e06fed06fe06fed5e06fed2e1548f0a0a14c9f51418f3a1f1351f332d9f331fcf2e06fe5ebadd1e0ad1552a12ad551a1a1e0a1a1a0e0a1e51e06fe1e51e38e51e304ee1592f212e1cfe58ff0e558df0e56a0e1a58bf4e1a58af11e5d1551e18e0550a0a15e003ee71e0a7e03eba0e0593f590f02ee0589f5e757efba0cee03e5d5d5e0d2e0535f71cfe70e0414f00350f2e025ff55731ee03e52e1cfed255d4a5558af25e0d2e0535f2e1cfe72e1cfe1e0a0e0413f0034ff2e025ef55706ee03e544d9e0547f4470e08a0034ef2e025df55708ee03e5d5d9e0546f7d70e08a0034df2e025cf55706ee03e544d9e0545f4470e0410f006a2e025bf557be019ee1a40e5d102ee0d2e0544f7d70e040ff001a0e03e1a776a2e5772aee01e09fe55d155582f19e0537f2e09fe0a0a3e09fe0e040ef0034cf1e02e145e0ba19ee00e09fe11d1eba5e00e0a543f1e09fe1171eba0e040df0034bf1e02e19e005ee1a584f0e503ee1a40e5582f106ee0542f1d10e0409f001a2e0200f2e50a2e571be013,0xe02ee73e27febaba1e7001e73e27fe41e7001e7d2a1e76a6a1e7001e72e27fe3e72eaa2e12eaa4e354ff26e1195f11d0e1711d0e1d0e10e27fe9a9a0eaad0eaad0eaa6a0e3d0e31e27fe30fe30fe112dfe1e10e30fe11aad2eaa13d11e30feaa3d30a101010a15e30fe0aa2a12aaa019301039102ee2dfe4e30fe2e13e30fe4cbfaa142ff3b3f1359f332e7f33f4fe7b13e2dfe193f1aaaa1e10e2dfe9a9a3eaa4e32e2dfe0e30fe3e12eaa2e371e154ef28e1194f11f4fe0e15acf110e20e4c6e2de3711d3e17b22d0e2d0e26a0e6d0e65b117b1e12e201ee6d13e500ee10e81e05e82a11e50a4e64e19e52a10ee914ee51e32fe5575d3e53a8f2e92e6f3e9192f58e21e7a6e6ce08fe2e11e32fe4b0f2e2a358f332e5f331e08fec0fe1880e50e2a52e2a990e40e2a0e470e2ad0e2a1e513ee95e72e56e7be5d0e740e702e56a2e56a2e907e93e71e5de90fee540e5d1008ee904e554dfaaaa11e53a7f53a6f2e92e4f5e9190f10e2a0bee001ee08fe5e8505f1e43a3f00357f2e01e08fe0aee04e08fe0e454bf0e47207ee05efc7e05e70ae73efc5e0d70e40e73e08a8a1e76a6a76e02efc3e70fee054bf4b1e4d12e00e8a8e008ee8a2e154cf4412e08a0e0356f5e03e8ade0a5e04e841cf00355f2e0262f55e9fe4e8ce0a0be0a1e00a0a1e01e0a9e09e06fe549f0a0a10e041af00354f0e03e31e0a9e03e06fe0e0dae,0x52e7a5cff445cbf449e08fe80e20e85c5f225bef202e61e85524b3f523b5f2535bf942ebf491e08fe19cf08fe25b9faaaa8ffe2e29a9a3e44e08fe552e08fe0eaa3b6f2d41e20e0a3e13e1a0a0a1e24e4de18e25e1a0e40e1a443e1558e46e0a4e50e7a1e5d7a7a3e5d7a7a1e50a0a1e7a5e42e6a7a7a55337a7a44431f6a45c1fe7a5b8f5aef7ad9e6de55c2f662e42e96644664519af6aaaa61e5d440e9a7e9d11e5d6550e65615e2d5e25e64e92e22e93e43e92a2a223e4224922996649199f25b7f5adf27eaa5c9f110a0a4e21e7abe18e26a0e0ad43e103e14e60e2cfed11008e602ee116fe22d0e5d4e61e0a3e1be21e1a7eaa0e0a1e55c6f4e21e7a02ee14e64e0ad5e25e0a57e62cfe11005ee1d5e67e55c4f226e422446645198f2aaaa2e26a220e9a7e90e52fe0e25213eaa3e2d222a3e602ee155e61e43e13e8001e2ababa2a2a4e52fe2e2ad52e52fe0e2a22552e602a02e2a6a2a99d2e2a09ee31fe25522442d2e2a72a4b2f2e2a35af942eaf491e31fe197f31fe1d0e2d220e59a9a2e2d3e2d1e66a1e67eaa1e23e52a225bbf3e6422aad221aa662e9faa196f2aaaa2e29e5d2e64e108fe5e432fe112a01ee14e20e47e20e6a0003ee195e45bfe1193e141e0aae66eaa1e7a3e61e91e46a03ee30e20e5b6e2ce35b5f11f4fe4e107fe7e64c1171e10e57fe11aad1d2e57fe13d11e57feaa3d3ce27fe2e157f,0x62e09b0e09b5e0266f551a3f17ee019ee99e0a91e43e93bef0e90e03e918ee0a5cbf00ee0a508f25edf2e022fe2e0263f991a0f4e06a00ee40e91e2a1e4de009ee9de0d90e40e95e6a01ee0556f4410e03bcf0e90e03e919ff0e971d0e95e0d6e009ee97e0555f44507f1e03bbf03baf0e93e03e95e0d90e44e98e01e21fe8e94e013ee95e72e074e94e75e0d70e40e73e06a2e96a991e07e93e72cee009ee16fe5a1f2e0554f2e2cfe552f27ddd720e043cf0035df2e01e16fe0bee0de1bfe71e002ee73e1bfe076e0d0e740e73e0d01e76a6a76e02e1bfe3e707ee05e06fede0552fd414dd1de05e06fe3e0553f1d10e043af0035cf2e03e06fe0e0808ee92e89e56e83b9f0e90e05e1a8e803ee1ad8e0be0a08ee56e0ade1ad6e0a0e0438f001a0e05e1a1e0ade50bee1a2e0a0e56e8437f551a0e0a3e1ade801ee1a0a0a550a0a0e55e01eba0aee820ee1a6e81e51e82e2a1a0e03e1abe50eee1a04ee75e1a6a7e5dd1e79a9a1e702e5d2e56a2e1a07e1a3e79e505ee1a1e0ad5e516ee1a550f0a0a10e5435f550e1a2ecf1a1a0a0a4e55e28e52a2a3e6de18e63e50e0a0e50a0a3e13e25d4f5eaa3e5881e27e4522442945ebfe2aaaa0e2d220e9a9e9d11e5d2550e25219e25d3f1e26e1a3e83e53e88e60e8551288664dfe5eafe25baf5aff8e2d229a9a3e26a44d442e17e51e0a3e55c3f221e5d11d113e404ee15d5d,0xe6b6a1a1a1e07e1a3e7000eba6e013ee1a1eba2e1a1e4d6e6b6a04ee1a2eba55df4410e0457f0e6b3e03e1a14ee00eee0a52e45d0f29e055cf2e4559f2e471e4456f0023fe2e0270f551b0f8e0a08ee48e5aae0ad7e5a1e23fe602f2e055bf3e0ad4e5a455f0023fe2e0c7fe551aff9e019ee1a1e45d0f105ee07a7a4410e0450f001a0e03e1a1aef126cf2e5711e0dde01e18fe8e05e0f55447a3e00e18fe4e0580f7a7a447a0e044ff0018fe5e026ef551adf0580f6e0d7a1e4559f7a9e04e18fedd1e526cf7a09ee03e54419e09e72e26fe4e75e0d70e40e73e0d01e70e26fe6e0d10e53e711ee03e5bfe01ee05e6a06ee01e5bfe0e044cf006a0e03e6a1aaf126af171d1710bee01ed1fe9e0d1fe9e71e04e75e06a70e40e73e0d01e76a6a76e0d0e753e7de01e9dfebe01e7cde05e7c5e00e7c5e026af4cfe1e37fedd1e03e7c0e044bf007c5e026bf37fe37fe1a9f0e007ee0a5cff0e40e22fe6e0a50bf422fe2e0c6fe551a6f05ee0a5f4f01ee452e43c3f4e411ee00eee0a5cef22e52e45cdfae0a50af1e43c1f00558f2e47222fe2e0267f551a5f1e015ee9be51e45cdf15e6a01ee064410e03bff0e90e03e91a4f1265f2e57106ee03e54415e05e704e72e1afe4e75e0d70e40e73e08a8a772e1afe6e0d10e53e75e0d7e01e9b5e03e54460e0da1e00e9b6e0babad0558f61e4d62e06e9b5e0265f61e5dd1e0644,0x5ee41e55d6f0e4560f0e474000eba06ee00eba55445d7f7e01eba563f44511fd5e03cff0027cf551bef03ee08e5401ee5562f4410e03cef0e90e03e91bdf8e51e45d6f05ee9279f0e57106ee03e54416e03e70e4770ae727bf2e75e0d70e40e73e08a8a1e76a6a76e0d10e53e7000eba2e04eba560fd1e4d1ce08a3cdfbe06adbe00eba5544155279f155d18e02eba561f1e415e03cdf0e0365f2e027af0e11bcf11e8612f13ee5adae5a0e00e8d4e83ccf00363f2e0277f551baf49e0de83e4f1e82e0d888e05e85d4f23e05e850ff2362f2e0276f551b9f03ee83ddf8e89a00ee4d2e42e8de005ee85d3f21e080e07e850ef2361f2e099fe55ecfe9a00ee89e2a0fee8de42e80aee42aae83caf44360f0e43e34471d0e40bee89e4ce8ae7de802e49a2e46a2e402e4d0e753e77e803ee47e85d2f6e4ce8044acac03ee46a6a1e4dd9e850df2e43c9f43c8f4435ff2e4274faaaa1b7f0e2a0fee02e32fece51e32fe0e03c5f0e90e03e91b5f6e54e32fe05ee9272f0e5710dee01e02febe03e02fe000ee75e0be02fe8a8a1e76a6a76e0d10e53e79e05e9a3e01e9a1e02e9a0dee01e9a55272fcc55ddbe03e9a5e09a0e035ef2e0273f5593fe1dee011ee1a9e845af0e6b0e00e1a1e44e1a9e004ee1a405ee1ad1a0e40e1a06ee055ef4410e0458f0e6b0e03e1a1b1f0e1a71d0e1a9e00cee1ade72e0be1ad70e40e73e0d2,0xfe16fe5a8f5e16fed10eba586f1156af2e2cfe4cdf51483f3eff136ef332eef33288f8e16fe3e2cfe3e52a12ad551a1a1e0a1a1a0e871c8fe1d1712e8629f1eba613f2e1cfe0eba603f3e0a1e5a1e11e1cfe813a2e384e7569f1cfe8e7482f3eefae74eba1e70075e1cfe001e7d2a1e76a6a1e7001e7d0e753e71ebade09fe1e82a1882ad2e84e5a9d0a0a911e0a1e5a1e151c8fe151d11e09fe81d1d0a0a16eba3e09fe4ccf849bf1481f3edf480f3ecf136dfd12edf0a2e10e0612f10ee8d9e5a568f3e8d4e83dff0036cf2e0285f551c9f1e09a9a05ee5a623f08ee03e544d9e0d44d0e03dbf0036bf2e0284f551c8f2dee03e52e45dbf452e45daf49e0567f2e4514f4566f2e471e43daf0036af2e0283f551c7f03ee011ee51e45daf105ee0224410e03d8f0e90e03e91c6f1281f2e57106ee03e54419e03e7000ee75e0d70e40e73e08a8a1e76a6a76e0d70e53e71e0d4e0611f04ee05e1f5544200ee0581f0566f21e4d22e08a8a3d7f8e0281f21e5dd3e0581f224422e03d7f0e0369f2e0282f551c5f24ee000ee8d85ce5a564f4e878d3e83d6f00368f2e027ff55edfe05ee007ee5de800ee0ae83d4f001a0e03e1a81e516ee85e0be83d3f03d2f00367f2e027ef551c1f03ee8ce0d80e50e80e011ee85e0ce8ae7de83e0ba2e86a5a5a6e0d70e53e715ee85d8f2e49e0a512f1e43d1f00366f2e027df551bff4e0,0x1ee009ee803ee0a00ee00e80e06e8486f001a0e03e1a81e50e801ee005ee82e0a2e00e804ee7881e0ae83e0d2e86a0a0a6e0d70e53e711ee85e006ee88e0a1e5dde8485f00370f2e028af55effe4e01eba0aee80dee5a1e2a4e8ae5a1e2a5e82e2a36ff2e0289f551cbf2e862af1eba614f2e2cfe0eba604f3e0a1e5a3eba2e2cfe16]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 441 = stop_d_8.length := by decide +kernel
def stop_d_9 := dS 332 [0x3b013524701353924761d0135247e801352470135247a701360d52476801352470130a524771d01352470135247970c0135247d901352470135292472b01352470aa135247048135247190135247010d135247bc013524799013524730d0135247013524b971b0135247280135247c8013524758013246580135247ca013524701362460135624700d0135247380152466c01352470108524601308524718013524770135247]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 441) (nx := stop_x_8) (dH stop_P 219 2329 [0xa00dba2ad0d0e0dbaddd2a1e9addd0d0d0d0d2a1e9ad0e5fe16cf2a2e09a9a9b009b9b009b9bd09b9bd09b9b8a00d8a9a9ad8a8aa9fe2a8a8add8a8ad2a8a8ad09b009bd00dd9a9ad0e0d0d0d2a0171f0e1fe9b013af09b11bf8a8a0f0f06ee03e573fe73fed9e0d73fe73fe72e0d0b8fe2e011af00df00df75e0d0e04c0e0d0e00bfe2e0d2e0d0e06c0e0d007cd7cdddddd7c7cd6ad6ad6a7c7cd6ad6adddddd7c7cddddddd119f6a6aa1fe01ee0bfeb6fe0bfe0bfe0bee06a74fe74fed9e0d74fe74fe70e0d000bfe0bfe2e0dbfe6a6a75e0d0e04c0e0d2e0d2e0d0e0d00e6a0e00e0bfe01fe00d1e0d01fe01fe3e001fe01fed1e0bb00dbb01fe01fed0dbb0dbb00ddd00dd01fe01fedd0ddd00e0bfe117fbbbb89fe05ee04c0e0d01ee00bfe0bfe43fe43fe0bfe0bfede06a74fe74fed1e69fe6c43fe6c2e43fed43fed43fe0bfe1e43fe0bfe0bfe2ecefed74fe74fed0e69fed69fe69fe3e0bfe43fe43fe1e0bfe116f6a6ad7fe5bd5bdddddd5b5bdd6ad6ad5b5b6ad6ad6ade6cddddd5b5bdddddddd6addd6a2e6c55fe6cbad006fd006fdbaddd1e5bdd004fddddd004fd6a6a43fed43fed6a6a6c55fe1e6c4cd4cdddddd4c4cdd6ad6ad4c4c6ad6ad6a5e6cd6c6cd5e6c3ffe6cd7d7d4c4c7dd7dd7d6a7dd755fe3e6cbad006f7006fdba7dd1e4cd7d004fddd7dddd004f70bfe0bfed6a43fe7d43fedd6a6a6cd1e6c,0x7194f179f0e2fe26fe067fe07122f1bfe1bfe70ebad0eba1c0ebad01ebadd1eba0bfe0bfe1ebad01ebad0eba6c0eba0e01e1cd1cdddd1e1cd05fed05fe1e1cd05fed05fe7bd7bd1e1cd1c7bd7bd7bd7b05fedddd2e1c80fe1cf0fe1c3f1b9f193f178f172f7efe05fe151f8efe135f05feddfe7b7b5ffebad0d0dbad1c80fe1c0dbffeddd0d05fe05fe0d0d05fe05fedd1e7baafed4e1cddddd2e1cd0afed0afe1e1cd0afed0afe07fed07fed1e1c07fed07fed07fed07fe0afed7d780fe3e1ceffeedfe7192f177f77dfe0afe7b1feaffe7acfe07fe07fe7bad070dba71cd1cd0dd93fe7dddd070bfe0bfed0afe07d0dd0bfe7dd1e07fe6ffe70e9aac00d2e0acac21feeb00debacacdeb0021fed00ddacacd5afe21fe08dfe021fe11ffebeba4fe1e0dd0dac2e0dd0deb01b3fe6febcfe9e0d00eac01ee03e573fe73fed00d0eb8e0d73fe73fed0ecfe0e6fe0bcfe0e090fe2e0abfe55a3fe5e0dd1e01c1cce0dd1e06c6c1e01b2f0002fe00d1e02a02fe02fe3e002fe02fe1afe1e0fc00dfc02fe02fed02a2a0fc001afed007d02fe02fe70d0e5fe2a0072fe1afe066fe0711dffcfc7bad1e0ba7dd1e02fed7dde5fe2a0bfe0bfed1afe00d0d00bfe7dd1efc6dfe70e09ad9adddddddd9a9add9bd9bd9a9a9bd9bd9b8ad8ad8a9a9ad8ad8ad9bd8a9bddddd9a9ade6fe16ffbcfeb9fe9b150fb0fe133f9bdcfe8a8aa2fe9,0xebad0eba6a6a0e00eba02ebafdfebaba20af0a0af4fe1d2f01bcf19cf180f0e3fe6a0b3fe06a1e6cbabadbad0eba1e1cddddd2e1cd6ad6a1e1cd6ad6a2e6c1c1c9e6cbad0d0dbad0e6c0d239fddd0d6a6a0d0d6a6a0e1c231f22cffcfe21df209f2e1c1d1f1c5f1bbfc1febefe173fbbfe6a152f7cfe138f6a1e6c70fe6caafeddddd6ffed32fe00d1e02a32fe32fe3e032fe32fe2e9ae6c02e6cfffe00fbfe208f32fe32fef3feeefe02abdfe2a092fe6a0b2fe06a1e6c0f7f6cba51e0ba5d51c2a1c5d2a2e6a1e06a6a0e0d5a9fe2ad56dfe2a07ee05e6c0e00e6cae0d0e01cbe06c3e0207f881e7f0e0e7fe0068fe2e01e6c00d0d09ee002ee6a6e0206f0a0a1e6f0e0198f000bfe0e03e6a4e06a6a006a6a7e05e6a006a6a0e0bad0eba6e85e0a2e5ad1eba06fe0a0ad0d06fe018fe0018fe0fefe2eba205f0a0a1e5f1d0f01baf197f17af0bafe18fe07bfe018feadfe06fe06fe8bfe0ebad0eba1c0eba00ebad0eba0bfeba0e00ebad0eba6c0eba0dee03e51cfe1cfed6e0d2e0204f1cfe1cfe70e0196f007ffe2e0124f5570e0dd1e01c1c1e0d2e0d2e00bfe2e0d2e0d0e06c0e00eba0e01c2e0d2e0d14ee06c2e0d2e0d5509fe09fed5e0baba3e0fafe0203f09fe09fe1e4f0e0195f0091fe2e0123f558afe2ebad0eba2e80ebad3e0a1e01eba1bfe00cf00cfd0d1bfe01bfe0026fe2ebad0202f00cf00cf7f1fe0,0xe588253f5e0d2e0d2e0f7fe881f1f0e0186f00167f2e012ef55101f000ebace0d0e01c03ee00bfe0e0d4e00eba550a0a252f3e0d06c6e01ebac5fe0a0a1f0f0e0185f1e0d0d0e0166f2e012df55a7fe1e1cd88d0d002e1c3e01e1cc6fe00262f0880081e1c251f1c02a2a022fe0022fe80081e1cc3fe1c1c6f02a184f2a0165f22fe0b4fe022fedefe08fe08fea6feba81e0ba8001e1c6a81e06a2ad86c2a6c8239f2ad8bffe2ad893fe2a8e01e1c7e01c0eee01e1c3e0d06c8e01e1c0e0183f1e0d0d0e0164f2e012bf55d9fe000eba09ee00eba1a1a0a0a250f7e01ebac4fe0a0a97fe0e01a2f000bfe2e012af6a6aa5fe0e0d0e01cbe0d00e6a0e0d0e0d3e01c2e0d2e0d0bee01e0bfe3e06a6a2e0d2e025af550a0a24ff3e01e0bfed2e0d2e021ef020ef0a0ac2fe0e01a1f000bfe2e0129f6a6a60fede00e0bfede01e1c9e01e1c0e01a0f000bfe2e0128f6a6a8cfe5e06aae0d00e6a0e0d0e0d8e0d7e01e0bfe4e03e50a0a24ef0e06a1e00e0bfe2e020df0a0a96fe0e0182f000bfe2e0127f6a6a71fe5e0d0e01c6e0d00e6a0e0d0e0d00ee01c0e0d2e0d0fee06a0a0a24df6c2e0d1e06a7e020cf0a0a95fed2e0d1e0181f000bfe2e0126f6a6ad8fe0bee06c6c1e0ae6c232f2e020bf2cfe2cfef5fe0e0eafe00163f2e04e6cd0e01c02ee00ebad0e0d0e02ebad0eba2e80ebad3e0a1e00eba02ee6cd0eba1c0eba0,0x1c1c10ee01e1c5e0233f2e01e1c0e01acf0016bf2e0aefe55dafe1e1c01ee0d0e06c0e0d0e0d0e00eba4e1c1e028cf1eba27df2e1cbaba00d3ebac7fe3e0a0023fe23fe0baba2e5a1eba1e1cbabadba6cbaba8823bf16fe023fe0023fe0eba223fbabaf8fe2e1cbabadbad0eba1d3f01bdf1abfc0fe016af23fe0b5fe023fe131f16fe16fe104f09ee03e50a0a255f9e0213f0a0a1f3f0e0188f00e4fe2e0130f55103f1e0baba00babaae0baba00baba00baba000eba1e0d5e027cf04ee025bf5588254f9e021ff0212f881f2f0e0187f00168f2e012ff55a8fe0e0dd1e01c1cce0d0e06c0e0d0e0d3e01c2e0dce027bf08ee06c2e0d3]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 37 = stop_d_9.length := by decide +kernel
def stop_d_10 := dS 7 [0x135246]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 37) (nx := stop_x_9) (dH stop_P 219 64 [0x1cd1cdddddd1c1cdd0bfed0bfed1c1c0bfed0bfed0bfe6cd6cd6c1c1cd6cd6cd0bfed6c0bfeddddd1c1cdddddddd0bfeddd0bfed6c6cd]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18440682979125785207
def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [17, 14]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 8) (p2 := 9) (p3 := 11) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127421__k13

theorem PEqualNP.Outside.V_meta_127421__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18440682979125785207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18440682979125785207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127421__k13.upper, PEqualNP.Outside.V_meta_127421__k13.lower⟩
