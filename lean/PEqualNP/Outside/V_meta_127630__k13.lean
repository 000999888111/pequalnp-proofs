import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127630__k13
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
def w2 : Nat := 12297829382473034410
def w3 : Nat := 18446462603027742720
def w4 : Nat := 18374966859414961920
def w5 : Nat := 18229723555195321596
def w6 : Nat := 280375465148160
def w7 : Nat := 18374686483949813760
def w8 : Nat := 18158790778715962368
def w9 : Nat := 18446727516610621680
def w10 : Nat := 57421771435671756
def w11 : Nat := 18446687779573189836
def w12 : Nat := 67555025218437360
def w13 : Nat := 18446650250148948650
def w14 : Nat := 18374950366740541440
def w15 : Nat := 3472328296227680304
def w16 : Nat := 70932776479359228
def w17 : Nat := 14700029562624999168
def w18 : Nat := 18085043209519168250
def w19 : Nat := 5787213827046133840
def w20 : Nat := 868082074056920076
def w21 : Nat := 3689345503322124336
def w22 : Nat := 278159262022908
def w23 : Nat := 14699973487531969536
def w24 : Nat := 18446463633819894000
def w25 : Nat := 17294086455919964160
def w26 : Nat := 18446740762289765628
def w27 : Nat := 15914838024376868060
def w28 : Nat := 17216961135462248174
def w29 : Nat := 10127624197330734220
def w30 : Nat := 18216212550151634124
def w31 : Nat := 4919131752989213764
def w32 : Nat := 3689292520605548544
def w33 : Nat := 18432388630850633676
def w34 : Nat := 18226345803934399728
def w35 : Nat := 18442521884633399280
def w36 : Nat := 13889313184910721216
def w37 : Nat := 18446463685359501564
def w38 : Nat := 264913582878960
def w39 : Nat := 71777149870080240
def w40 : Nat := 12587190073825341102
def w41 : Nat := 225176545447116
def w42 : Nat := 3689330050029789730
def w43 : Nat := 18446463479201071308
def w44 : Nat := 13455272147882261178
def w45 : Nat := 1085086035472220160
def w46 : Nat := 1085099281151364108
def w47 : Nat := 12659524727630441130
def w48 : Nat := 13527593556008217258
def w49 : Nat := 18422818335611355050
def w50 : Nat := 18229446478265057532
def w51 : Nat := 6148820867675914240
def w52 : Nat := 14757451334060670924
def w53 : Nat := 3674993371882992384
def w54 : Nat := 13527611216913742522
def w55 : Nat := 18229445395933298688
def w56 : Nat := 1085097073538173450
def w57 : Nat := 18172301783759649840
def w58 : Nat := 14757448241684217084
def w59 : Nat := 17361377598347673840
def w60 : Nat := 17361657973812822000
def w61 : Nat := 18446515585744318512
def w62 : Nat := 1080880403494997760
def w63 : Nat := 922126094231669964
def w64 : Nat := 4340410370284600380
def w65 : Nat := 14757170958595522764
def w66 : Nat := 18350759642045021866
def w67 : Nat := 18375530908880142336
def w68 : Nat := 18422724877122972330
def w69 : Nat := 18446550907555369040
def w70 : Nat := 18446475848706886668
def w71 : Nat := 3526372316402430192
def w72 : Nat := 6076574518398440532
def w73 : Nat := 18446742978492890880
def w74 : Nat := 17578658688232845552
def w75 : Nat := 18374910784321932288
def w76 : Nat := 6124988953138320640
def w77 : Nat := 6148909172203540560
def w78 : Nat := 18374403900871474942
def w79 : Nat := 71209853409623292
def w80 : Nat := 281251638476748
def w81 : Nat := 12659529142856822446
def w82 : Nat := 14757382013288497344
def w83 : Nat := 17294102948594384640
def w84 : Nat := 12297922840961417130
def w85 : Nat := 14757170082422194176
def w86 : Nat := 17197820544983690922
def w87 : Nat := 18162168529976884236
def w88 : Nat := 18422812838053214890
def w89 : Nat := 18446738554676574970
def w90 : Nat := 281406257299440
def w91 : Nat := 47851476196393130
def w92 : Nat := 71776119077928960
def w93 : Nat := 2459565876494606882
def w94 : Nat := 14738254668489084040
def w95 : Nat := 17361654726817545468
def w96 : Nat := 18062524867779689130
def w97 : Nat := 57702146900819916
def w98 : Nat := 217017207094444032
def w99 : Nat := 14974412466062085324
def w100 : Nat := 18374963560880077824
def w101 : Nat := 18389041707765399552
def w102 : Nat := 12370168451504515754
def w103 : Nat := 281105609588650
def w104 : Nat := 47862471312673450
def w105 : Nat := 57434965575208140
def w106 : Nat := 723401728380766730
def w107 : Nat := 3689292726763978800
def w108 : Nat := 18374873400926579200
def w109 : Nat := 18389305796714557488
def w110 : Nat := 18446725308997431022
def w111 : Nat := 262705969688302
def w112 : Nat := 191968863329059498
def w113 : Nat := 3526319539844284656
def w114 : Nat := 9838263505978427528
def w115 : Nat := 14700026264090115072
def w116 : Nat := 15987159432502824140
def w117 : Nat := 275951648832250
def w118 : Nat := 12250071364765024000
def w119 : Nat := 14757320200119158920
def w120 : Nat := 17361376567555522560
def w121 : Nat := 18378908608601456640
def w122 : Nat := 18397292786619535440
def w123 : Nat := 277076930264064
def w124 : Nat := 280366875213566
def w125 : Nat := 71776995251257548
def w126 : Nat := 71777201409687804
def w127 : Nat := 3688504376926679856
def w128 : Nat := 6148895926524396612
def w129 : Nat := 14699973539071577100
def w130 : Nat := 14757183328101338124
def w131 : Nat := 14974414673675275982
def w132 : Nat := 17339123139398922400
def w133 : Nat := 13245679143948
def w134 : Nat := 287949983573803260
def w135 : Nat := 1012762419733073422
def w136 : Nat := 1085101488764554766
def w137 : Nat := 3617008641903833650
def w138 : Nat := 6147507294877799760
def w139 : Nat := 8102099357864587376
def w140 : Nat := 8319118772572222066
def w141 : Nat := 17197839236681367466
def w142 : Nat := 17578393774649966592
def w143 : Nat := 17651002172490708212
def w144 : Nat := 18442505391958978800
def w145 : Nat := 18446537661876225092
def w146 : Nat := 277953103592652
def w147 : Nat := 3689310181511073808
def w148 : Nat := 3746767223218188528
def w149 : Nat := 9838265713591618186
def w150 : Nat := 9982943851654580874
def w151 : Nat := 11719107999768421026
def w152 : Nat := 12153149036796881064
def w153 : Nat := 12249977906276641280
def w154 : Nat := 12297833797699415726
def w155 : Nat := 12659337080509235200
def w156 : Nat := 14902075604643794638
def w157 : Nat := 17307597460963651632
def w158 : Nat := 17361553176610775200
def w159 : Nat := 17361588498421825728
def w160 : Nat := 17723336826295808240
def w161 : Nat := 18158794077250846464
def w162 : Nat := 18302908165848628736
def w163 : Nat := 18374963612419685388
def w164 : Nat := 18379185737071328268
def w165 : Nat := 18389228770771053090
def w166 : Nat := 18389318990854093872
def w167 : Nat := 18389322083230547712
def w168 : Nat := 52982716575792
def w169 : Nat := 57646071807790284
def w170 : Nat := 71776849222369450
def w171 : Nat := 72054278339951868
def w172 : Nat := 768438411859724970
def w173 : Nat := 868346987639799036
def w174 : Nat := 1085086087011827724
def w175 : Nat := 1085350949055099120
def w176 : Nat := 3472553472773127420
def w177 : Nat := 3472555895134682928
def w178 : Nat := 8318992938620354560
def w179 : Nat := 8319081243147980880
def w180 : Nat := 9857404096456984780
def w181 : Nat := 11574427654092267680
def w182 : Nat := 12297847043378559674
def w183 : Nat := 14699976786066853632
def w184 : Nat := 14754017507706719424
def w185 : Nat := 15852912584593300480
def w186 : Nat := 15875430926332779600
def w187 : Nat := 15914595186925895680
def w188 : Nat := 15987177093408349404
def w189 : Nat := 17361429550272098352
def w190 : Nat := 17577817561837401072
def w191 : Nat := 18229498378649874480
def w192 : Nat := 18229710309516177648
def w193 : Nat := 18351885559131995822
def w194 : Nat := 18374689782484697856
def w195 : Nat := 18427509951728167594
def w196 : Nat := 18445899635894321148
def w197 : Nat := 18446476673340607692
def w198 : Nat := 18446556061516125440
def w199 : Nat := 18446674533894045888
def w200 : Nat := 18446739679958006784
def w201 : Nat := 16492674420480
def w202 : Nat := 56075093029632
def w203 : Nat := 263882790727680
def w204 : Nat := 278107722415344
def w205 : Nat := 57421977594102012
def w206 : Nat := 216176080698999552
def w207 : Nat := 216453157629263616
def w208 : Nat := 795740797412248074
def w209 : Nat := 868349255382531852
def w210 : Nat := 2497847057451721386
def w211 : Nat := 2531904945526088226
def w212 : Nat := 3490342969619263600
def w213 : Nat := 3675217672255110912
def w214 : Nat := 3746751529407685290
def w215 : Nat := 10088343543123869440
def w216 : Nat := 11596945995831746800
def w217 : Nat := 12320347724212513530
def w218 : Nat := 12731870419501494448
def w219 : Nat := 13744632839234567870
def w220 : Nat := 14703351238792891404
def w221 : Nat := 14738310889611001770
def w222 : Nat := 14757450449297407742
def w223 : Nat := 14973571339666640844
def w224 : Nat := 15852951067500281600
def w225 : Nat := 15982393049595305420
def w226 : Nat := 17578660895846036210
def w227 : Nat := 17721934948970067440
def w228 : Nat := 17940362863843014904
def w229 : Nat := 18228597638108347640
def w230 : Nat := 18374742559042843392
def w231 : Nat := 18388250265551646768
def w232 : Nat := 18389322289388977968
def w233 : Nat := 18397485201154441040
def w234 : Nat := 18423006352099748522
def w235 : Nat := 18424132252006853290
def w236 : Nat := 18432332555757604044
def w237 : Nat := 18446479095702163200
def w238 : Nat := 18446500132451983906
def w239 : Nat := 18446705440478715100
def w240 : Nat := 18446726485818470400
def w241 : Nat := 93458488382720
def w242 : Nat := 242837450972380
def w243 : Nat := 281457796907004
def w244 : Nat := 67818908009165040
def w245 : Nat := 70369817935872250
def w246 : Nat := 71495735022846206
def w247 : Nat := 274438978530115788
def w248 : Nat := 287948901242044416
def w249 : Nat := 723407225938906890
def w250 : Nat := 868085372591804172
def w251 : Nat := 1081144286285725440
def w252 : Nat := 1084258154755919628
def w253 : Nat := 2459584568192283426
def w254 : Nat := 2531867416101847040
def w255 : Nat := 3472331594762564400
def w256 : Nat := 3684563667122271010
def w257 : Nat := 3689347710935314994
def w258 : Nat := 3689517697150995660
def w259 : Nat := 3689570679867571452
def w260 : Nat := 5714872550401461838
def w261 : Nat := 5787406241581039440
def w262 : Nat := 8463724059399893040
def w263 : Nat := 9838267921204808844
def w264 : Nat := 11574429861705458338
def w265 : Nat := 12288352837779914700
def w266 : Nat := 12295014589755599520
def w267 : Nat := 12297904441321516782
def w268 : Nat := 12297917687000660730
def w269 : Nat := 12659524744810310318
def w270 : Nat := 13527593624727694010
def w271 : Nat := 14770906264011328764
def w272 : Nat := 14974187289516638208
def w273 : Nat := 14974339614826793610
def w274 : Nat := 15914683491453522000
def w275 : Nat := 17149969068787297792
def w276 : Nat := 17294089754454848256
def w277 : Nat := 17348130476094714048
def w278 : Nat := 17723341241522189556
def w279 : Nat := 18014673391583296000
def w280 : Nat := 18067028536127584954
def w281 : Nat := 18158513701785698304
def w282 : Nat := 18158791861047721212
def w283 : Nat := 18226349102469283824
def w284 : Nat := 18229458641612442636
def w285 : Nat := 18229670778637176060
def w286 : Nat := 18229710361055785212
def w287 : Nat := 18229719139968940280
def w288 : Nat := 18303471124392115714
def w289 : Nat := 18355263310392917690
def w290 : Nat := 18374702976624234240
def w291 : Nat := 18389041913923829808
def w292 : Nat := 18393901841219077188
def w293 : Nat := 18422799643913678506
def w294 : Nat := 18432294880304474760
def w295 : Nat := 18446463333172183210
def w296 : Nat := 18446463676769566970
def w297 : Nat := 18446516410378039536
def w298 : Nat := 18446518678120772352
def w299 : Nat := 18446650593746332410
def w300 : Nat := 18446686903399861248
def w301 : Nat := 18446743854666219468
def w302 : Nat := 18446744009285042160
def w303 : Nat := 187647121205930
def w304 : Nat := 269328809260276
def w305 : Nat := 280427004755724
def w306 : Nat := 280581623578416
def w307 : Nat := 38292184663329418
def w308 : Nat := 49258851080274090
def w309 : Nat := 62167332341734620
def w310 : Nat := 66992066674950382
def w311 : Nat := 70932724939751664
def w312 : Nat := 71777192819753210
def w313 : Nat := 71790395549224188
def w314 : Nat := 72052070726761210
def w315 : Nat := 217019414707634690
def w316 : Nat := 217295366356466940
def w317 : Nat := 284572232312881392
def w318 : Nat := 287108857178358780
def w319 : Nat := 940421143088401420
def w320 : Nat := 1083689698654292490
def w321 : Nat := 1085090450698601476
def w322 : Nat := 1148435428713435120
def w323 : Nat := 1152641060690657520
def w324 : Nat := 1152651755159227050
def w325 : Nat := 1152654306369801468
def w326 : Nat := 2497809674056368298
def w327 : Nat := 3544667365259161648
def w328 : Nat := 3684544975424594466
def w329 : Nat := 3689556609554706480
def w330 : Nat := 3732415143318664140
def w331 : Nat := 3746714292041220300
def w332 : Nat := 3746767274757796092
def w333 : Nat := 4557407708860328490
def w334 : Nat := 5714861512335508548
def w335 : Nat := 6072070850050544708
def w336 : Nat := 6144129543616877892
def w337 : Nat := 6148821211273298000
def w338 : Nat := 6187102340690804940
def w339 : Nat := 6727546665606908940
def w340 : Nat := 8319116564959031408
def w341 : Nat := 9838300897963715210
def w342 : Nat := 9838338564826909900
def w343 : Nat := 9847833801217706154
def w344 : Nat := 10055282920686062218
def w345 : Nat := 10127619782104352904
def w346 : Nat := 11791447068799902370
def w347 : Nat := 12731852758595969184
def w348 : Nat := 13527600178847789232
def w349 : Nat := 13889326430589865164
def w350 : Nat := 13889366167627297008
def w351 : Nat := 13889382454143287232
def w352 : Nat := 14178673876263027908
def w353 : Nat := 14699974363705298124
def w354 : Nat := 14699992179229646080
def w355 : Nat := 14738250270442571912
def w356 : Nat := 14738310743582113672
def w357 : Nat := 14757223065138769968
def w358 : Nat := 14757412919873166556
def w359 : Nat := 14757448035525786828
def w360 : Nat := 14757451480089559022
def w361 : Nat := 14757451540219101180
def w362 : Nat := 14846959543451844362
def w363 : Nat := 14916149568230969088
def w364 : Nat := 15408433634571829440
def w365 : Nat := 15875469409239760720
def w366 : Nat := 15910334356028972236
def w367 : Nat := 15914596131818701020
def w368 : Nat := 15987159501222300892
def w369 : Nat := 16204198715729174752
def w370 : Nat := 16927600444109941482
def w371 : Nat := 17159558055724252962
def w372 : Nat := 17197838137169739434
def w373 : Nat := 17316604797659443280
def w374 : Nat := 17339139675023015850
def w375 : Nat := 17361654675277937904
def w376 : Nat := 17361656934430736126
def w377 : Nat := 17361658016762494970
def w378 : Nat := 17361658025352429564
def w379 : Nat := 17364456273855836410
def w380 : Nat := 17365019232399323388
def w381 : Nat := 17506321826814554866
def w382 : Nat := 17510262536618963712
def w383 : Nat := 17524614668058095664
def w384 : Nat := 17578572591318409890
def w385 : Nat := 17601461820663854148
def w386 : Nat := 17649876255403734256
def w387 : Nat := 18082228416801733360
def w388 : Nat := 18158777584576425984
def w389 : Nat := 18172305082294533936
def w390 : Nat := 18181309120455441488
def w391 : Nat := 18229726853730205692
def w392 : Nat := 18302062624226802940
def w393 : Nat := 18373277983784500986
def w394 : Nat := 18374953665275425536
def w395 : Nat := 18374961361856821760
def w396 : Nat := 18374966910954569484
def w397 : Nat := 18374967735588290508
def w398 : Nat := 18374967890207113200
def w399 : Nat := 18375807985810406400
def w400 : Nat := 18378077429350272012
def w401 : Nat := 18378341312140999692
def w402 : Nat := 18378344610675883788
def w403 : Nat := 18379189035606212364
def w404 : Nat := 18388477864458649392
def w405 : Nat := 18389316800420772402
def w406 : Nat := 18389322229259435810
def w407 : Nat := 18394107449893519172
def w408 : Nat := 18406900465254167154
def w409 : Nat := 18427246137656916666
def w410 : Nat := 18427597981377886906
def w411 : Nat := 18432369939152957132
def w412 : Nat := 18432385332315749580
def w413 : Nat := 18442241509168251120
def w414 : Nat := 18446462654567350284
def w415 : Nat := 18446462809186172976
def w416 : Nat := 18446462895085518916
def w417 : Nat := 18446462946625126480
def w418 : Nat := 18446463427661463744
def w419 : Nat := 18446463625229959406
def w420 : Nat := 18446465901562626816
def w421 : Nat := 18446478056320077326
def w422 : Nat := 18446517793357509170
def w423 : Nat := 18446528831423462460
def w424 : Nat := 18446555322781750356
def w425 : Nat := 18446617135951088780
def w426 : Nat := 18446650542206724846
def w427 : Nat := 18446687985731620092
def w428 : Nat := 18446727568150229244
def w429 : Nat := 18446731931837002996
def w430 : Nat := 18446740556131335372
def w431 : Nat := 18446740710750158064
def w432 : Nat := 876173328588
def w433 : Nat := 1030792151280
def w434 : Nat := 16535624093450
def w435 : Nat := 16544214028044
def w436 : Nat := 56221121917730
def w437 : Nat := 56281251459888
def w438 : Nat := 75058848482372
def w439 : Nat := 88304527626320
def w440 : Nat := 92651034530884
def w441 : Nat := 193144679346090
def w442 : Nat := 206338818882474
def w443 : Nat := 211930866303168
def w444 : Nat := 224300372118528
def w445 : Nat := 228475080331212
def w446 : Nat := 243868243123660
def w447 : Nat := 268212117763056
def w448 : Nat := 270411141019120
def w449 : Nat := 278142082153720
def w450 : Nat := 280298155736814
def w451 : Nat := 280349695344378
def w452 : Nat := 280667522924356
def w453 : Nat := 280719062531920
def w454 : Nat := 281200098869184
def w455 : Nat := 281397667364846
def w456 : Nat := 281449206972410
def w457 : Nat := 2814792717434890
def w458 : Nat := 3377751260921868
def w459 : Nat := 13511005043687472
def w460 : Nat := 19140590478557252
def w461 : Nat := 22518341739479120
def w462 : Nat := 38995872105269898
def w463 : Nat := 47475443219606186
def w464 : Nat := 47853640859910818
def w465 : Nat := 47866886539054766
def w466 : Nat := 48992786446159534
def w467 : Nat := 52559653707102906
def w468 : Nat := 52636550801588394
def w469 : Nat := 52647614637345466
def w470 : Nat := 54044020174749888
def w471 : Nat := 57477846528701388
def w472 : Nat := 57696864091044606
def w473 : Nat := 67007459837742830
def w474 : Nat := 67607801776582896
def w475 : Nat := 67816769115451134
def w476 : Nat := 67835400683585520
def w477 : Nat := 68399450148765936
def w478 : Nat := 68949223142651124
def w479 : Nat := 68962400102318320
def w480 : Nat := 70945970618895612
def w481 : Nat := 71025135456113916
def w482 : Nat := 71213151944507388
def w483 : Nat := 71775010976366334
def w484 : Nat := 71788187936033530
def w485 : Nat := 71793642544500720
def w486 : Nat := 71833070344287180
def w487 : Nat := 72038825047617262
def w488 : Nat := 72056494543077120
def w489 : Nat := 182961526633267850
def w490 : Nat := 189717029155111586
def w491 : Nat := 214487205068538618
def w492 : Nat := 215613122155512574
def w493 : Nat := 216454239961022460
def w494 : Nat := 216739039242486530
def w495 : Nat := 273597852134671308
def w496 : Nat := 283731105917436912
def w497 : Nat := 288227060504067324
def w498 : Nat := 289360691352306692
def w499 : Nat := 360293467831665920
def w500 : Nat := 795460421947099914
def w501 : Nat := 864704322795998208
def w502 : Nat := 868280759244079296
def w503 : Nat := 868294004923223244
def w504 : Nat := 868345956847647756
def w505 : Nat := 913683915102621358
def w506 : Nat := 940140767623253260
def w507 : Nat := 1013027402035429134
def w508 : Nat := 1080597889136135694
def w509 : Nat := 1083695196212432650
def w510 : Nat := 1084254856221035532
def w511 : Nat := 1085097090718042638
def w512 : Nat := 1085102528146640640
def w513 : Nat := 1085152263867939900
def w514 : Nat := 1085278097819807406
def w515 : Nat := 1085310387383946252
def w516 : Nat := 1085313419630857934
def w517 : Nat := 1085364194734243068
def w518 : Nat := 1130135973220256942
def w519 : Nat := 1130138172243513006
def w520 : Nat := 1139130107186577612
def w521 : Nat := 1139141110892792526
def w522 : Nat := 1152654100211371212
def w523 : Nat := 1152656445263515374
def w524 : Nat := 1157442765409226768
def w525 : Nat := 1175439846614761552
def w526 : Nat := 1224997790627664128
def w527 : Nat := 2373398034969002224
def w528 : Nat := 2522054274821661440
def w529 : Nat := 2522296167379828480
def w530 : Nat := 2531624570060940066
def w531 : Nat := 3458817291183992832
def w532 : Nat := 3472404162530014512
def w533 : Nat := 3472540227093983472
def w534 : Nat := 3472552596599798832
def w535 : Nat := 3490413338363457648
def w536 : Nat := 3529697291105206524
def w537 : Nat := 3544386989794013488
def w538 : Nat := 3612504973555937826
def w539 : Nat := 3617234041787580210
def w540 : Nat := 3673249520671129850
def w541 : Nat := 3674711012142953010
def w542 : Nat := 3684562567610642978
def w543 : Nat := 3688501078391795760
def w544 : Nat := 3689330118749266482
def w545 : Nat := 3689348595698578176
def w546 : Nat := 3689358749001268284
def w547 : Nat := 3689416146944225392
def w548 : Nat := 3689559641801618162
def w549 : Nat := 3708486076620812400
def w550 : Nat := 3727637687985453754
def w551 : Nat := 3743336746938728688
def w552 : Nat := 3743374138924016370
def w553 : Nat := 3746713415867891712
def w554 : Nat := 3746714446660042992
def w555 : Nat := 3746714498199650556
def w556 : Nat := 3746731351651323984
def w557 : Nat := 3746751873005069050
def w558 : Nat := 3746769465191117562
def w559 : Nat := 4539697694678990592
def w560 : Nat := 4557361348983324672
def w561 : Nat := 4557374594662468620
def w562 : Nat := 4557414331699900464
def w563 : Nat := 4629771061636907072
def w564 : Nat := 4899991162510656512
def w565 : Nat := 4919326022949991668
def w566 : Nat := 4919337361663655748
def w567 : Nat := 5764695485306654720
def w568 : Nat := 5787368359969479900
def w569 : Nat := 5832250510525092080
def w570 : Nat := 6075448601311466576
def w571 : Nat := 6075449700823094608
def w572 : Nat := 6123770677074591996
def w573 : Nat := 6148821159733690436
def w574 : Nat := 6148914326164296960
def w575 : Nat := 6187190370340524252
def w576 : Nat := 6193857894752256240
def w577 : Nat := 8319030468044595746
def w578 : Nat := 8589332267786268720
def w579 : Nat := 8606502516247523440
def w580 : Nat := 9838271202559823752
def w581 : Nat := 9857527447917754620
def w582 : Nat := 9983019717956915082
def w583 : Nat := 10127662680237715340
def w584 : Nat := 10145638870722317516
def w585 : Nat := 10344643612038368910
def w586 : Nat := 11574515958619894000
def w587 : Nat := 11577242446809702570
def w588 : Nat := 12153241756550888700
def w589 : Nat := 12288259087233755784
def w590 : Nat := 12288264601971765132
def w591 : Nat := 12295108391841366000
def w592 : Nat := 12297904149263740586
def w593 : Nat := 12297917343403276970
def w594 : Nat := 12297921741449789098
def w595 : Nat := 12297922033507565294
def w596 : Nat := 12298955299560008366
def w597 : Nat := 12302333050820930234
def w598 : Nat := 12316969972951591662
def w599 : Nat := 12321754755499010730
def w600 : Nat := 12541679492244766476
def w601 : Nat := 12586064156738367146
def w602 : Nat := 12610271374108307200
def w603 : Nat := 12614492450787929612
def w604 : Nat := 12658122850304700330
def w605 : Nat := 12659491613432581260
def w606 : Nat := 12749885092893077744
def w607 : Nat := 13416503874683993904
def w608 : Nat := 13450768479534365354
def w609 : Nat := 13473269229087795962
def w610 : Nat := 13474975696904305408
def w611 : Nat := 13522827173100698538
def w612 : Nat := 13527405908887011328
def w613 : Nat := 13816949832134142634
def w614 : Nat := 13835269164735971328
def w615 : Nat := 13889114499723561996
def w616 : Nat := 13889154236760993840
def w617 : Nat := 13892690936171643084
def w618 : Nat := 13902824189954408688
def w619 : Nat := 14106118461138862080
def w620 : Nat := 14468034567615334600
def w621 : Nat := 14700027294882266352
def w622 : Nat := 14700029536855195386
def w623 : Nat := 14703407313885921036
def w624 : Nat := 14738179901698377864
def w625 : Nat := 14738252478055762570
def w626 : Nat := 14738257975613902730
def w627 : Nat := 14738273360186760584
def w628 : Nat := 14739380585576057996
def w629 : Nat := 14754073788958179312
def w630 : Nat := 14757184152735059148
def w631 : Nat := 14757186626636222220
def w632 : Nat := 14757240726044295232
def w633 : Nat := 14757324615345540236
def w634 : Nat := 14757394382794312704
def w635 : Nat := 14757398557502525388
def w636 : Nat := 14757413950665317836
def w637 : Nat := 14761898927315537116
def w638 : Nat := 14770959040569474300
def w639 : Nat := 14771750482783227084
def w640 : Nat := 14771750628812115182
def w641 : Nat := 14829453952533974476
def w642 : Nat := 14920370636320656906
def w643 : Nat := 14954917841429236362
def w644 : Nat := 14954988210173430410
def w645 : Nat := 14954992608219942538
def w646 : Nat := 14956399983103823498
def w647 : Nat := 14974133198698499790
def w648 : Nat := 14974399220382941376
def w649 : Nat := 15010761787908878416
def w650 : Nat := 15914612847831420944
def w651 : Nat := 15948895895271365712
def w652 : Nat := 15982163526542953740
def w653 : Nat := 16186201634523639968
def w654 : Nat := 16909585770718358186
def w655 : Nat := 17050909255854522272
def w656 : Nat := 17072298450691620092
def w657 : Nat := 17076784458133990652
def w658 : Nat := 17198946462070664878
def w659 : Nat := 17207409531920646092
def w660 : Nat := 17216886076613765802
def w661 : Nat := 17294086662078394416
def w662 : Nat := 17294087486712115440
def w663 : Nat := 17294091953478104320
def w664 : Nat := 17294099650059500544
def w665 : Nat := 17294100526232829132
def w666 : Nat := 17294102871284973294
def w667 : Nat := 17312101198031024208
def w668 : Nat := 17339035178468679840
def w669 : Nat := 17348147020308742092
def w670 : Nat := 17361430374905819376
def w671 : Nat := 17361432848806982448
def w672 : Nat := 17361640450346250240
def w673 : Nat := 17361644779673285616
def w674 : Nat := 17361645896364782836
def w675 : Nat := 17361646978696541680
def w676 : Nat := 17365032426538859772
def w677 : Nat := 17365863605790044400
def w678 : Nat := 17433700174704734704
def w679 : Nat := 17447788431943073570
def w680 : Nat := 17524616806951809570
def w681 : Nat := 17533059054800334928
def w682 : Nat := 17555773118199538338
def w683 : Nat := 17577638753758892368
def w684 : Nat := 17578605705516269760
def w685 : Nat := 17582321230185296896
def w686 : Nat := 17650732843681447936
def w687 : Nat := 17650733891653468404
def w688 : Nat := 17650807902529930308
def w689 : Nat := 17668166906213953584
def w690 : Nat := 17721718620057252144
def w691 : Nat := 17723336843475677428
def w692 : Nat := 17908844881989140360
def w693 : Nat := 17940367279069396220
def w694 : Nat := 17941488780929988860
def w695 : Nat := 18017493681858871050
def w696 : Nat := 18082233914359873520
def w697 : Nat := 18084954904991541930
def w698 : Nat := 18139367605159066298
def w699 : Nat := 18158790830255569932
def w700 : Nat := 18162171828511768332
def w701 : Nat := 18172077483387531312
def w702 : Nat := 18198197876760050828
def w703 : Nat := 18206079296368868520
def w704 : Nat := 18216119899117103240
def w705 : Nat := 18216212756310064380
def w706 : Nat := 18216215848686518220
def w707 : Nat := 18225219886847425772
def w708 : Nat := 18226345855474007292
def w709 : Nat := 18228593240061835512
def w710 : Nat := 18229445602091728944
def w711 : Nat := 18229445756710551636
def w712 : Nat := 18229446426725449968
def w713 : Nat := 18229630835441313960
def w714 : Nat := 18229670572478745804
def w715 : Nat := 18229705894289796332
def w716 : Nat := 18229722472863562752
def w717 : Nat := 18229723349036891340
def w718 : Nat := 18229723503655714032
def w719 : Nat := 18230567980125650172
def w720 : Nat := 18302909256770322174
def w721 : Nat := 18306848875653037582
def w722 : Nat := 18316982129435803186
def w723 : Nat := 18360329937284300492
def w724 : Nat := 18369900232523579118
def w725 : Nat := 18370463191067066096
def w726 : Nat := 18374123533996261376
def w727 : Nat := 18374699729628957708
def w728 : Nat := 18374724966856794880
def w729 : Nat := 18374739260507959296
def w730 : Nat := 18374739466666389552
def w731 : Nat := 18374774444880056320
def w732 : Nat := 18374928376507980800
def w733 : Nat := 18374961404806494730
def w734 : Nat := 18374963767038508080
def w735 : Nat := 18374967941746720764
def w736 : Nat := 18375811284345290496
def w737 : Nat := 18377781652132396810
def w738 : Nat := 18378255550234013196
def w739 : Nat := 18378642586917015054
def w740 : Nat := 18379095568527895050
def w741 : Nat := 18379132960513182732
def w742 : Nat := 18379170352498470414
def w743 : Nat := 18379188984066604800
def w744 : Nat := 18379189027016277770
def w745 : Nat := 18384537154654240546
def w746 : Nat := 18388197488993501232
def w747 : Nat := 18388401998156315184
def w748 : Nat := 18388461371784228912
def w749 : Nat := 18388474565923765296
def w750 : Nat := 18388815423118389810
def w751 : Nat := 18394095355265610820
def w752 : Nat := 18397446718247459920
def w753 : Nat := 18397468708480020560
def w754 : Nat := 18398892232440938240
def w755 : Nat := 18422537230001766400
def w756 : Nat := 18422762114489437320
def w757 : Nat := 18422801799987261600
def w758 : Nat := 18427510020447644346
def w759 : Nat := 18428941610357145792
def w760 : Nat := 18429010879589711808
def w761 : Nat := 18432107379212156928
def w762 : Nat := 18432108255385485516
def w763 : Nat := 18432112893950166276
def w764 : Nat := 18432372086636605632
def w765 : Nat := 18432387754677305088
def w766 : Nat := 18433176980687932620
def w767 : Nat := 18441958926089912302
def w768 : Nat := 18442240478376099840
def w769 : Nat := 18442259238793253136
def w770 : Nat := 18442428082547632800
def w771 : Nat := 18442465603381939392
def w772 : Nat := 18442516387075259120
def w773 : Nat := 18442518586098515184
def w774 : Nat := 18442520853841248000
def w775 : Nat := 18443349816889307376
def w776 : Nat := 18445331179792694010
def w777 : Nat := 18445336677350834170
def w778 : Nat := 18445896337359437052
def w779 : Nat := 18446465892972692222
def w780 : Nat := 18446467018254124036
def w781 : Nat := 18446473641093696010
def w782 : Nat := 18446480263933267984
def w783 : Nat := 18446533246649843776
def w784 : Nat := 18446555305601881168
def w785 : Nat := 18446613012782483660
def w786 : Nat := 18446639555680379120
def w787 : Nat := 18446656872988520624
def w788 : Nat := 18446667911054473914
def w789 : Nat := 18446674585433653452
def w790 : Nat := 18446674740052476144
def w791 : Nat := 18446683364346808520
def w792 : Nat := 18446686954939468812
def w793 : Nat := 18446687487515413640
def w794 : Nat := 18446687728033582272
def w795 : Nat := 18446709855705096416
def w796 : Nat := 18446726691976900656
def w797 : Nat := 18446727173013237920
def w798 : Nat := 18446727310452191424
def w799 : Nat := 18446743708637331370
def w800 : Nat := 18446744069414584320

def s0_T : Nat := 2170205185142300190
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16]
def s0_QM : List Nat := [1,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3,4]]
def s0_d_1 : List (List Nat) := [[w28,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w2,w28,w0],[w1,w28,w0],[w28,w0],[w93,w1,w0],[w31,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [14]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 5 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 5) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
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
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w1,w369],[w27,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w1,w28,w0],[w93,w1,w0],[w181,w1,w0],[w19,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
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
def s2_d_2 : List (List Nat) := [[w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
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
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w1,w381],[w156,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w1,w28,w0],[w93,w1,w0],[w1,w0,w18],[w106,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [12816]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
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
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w2,w352],[w151,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w181,w2,w1],[w106,w2,w1],[w2,w36,w1],[w20,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [12816]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 10272304543006887566
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,128]
def s5_QM : List Nat := [1,16,32,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_3 : List (List Nat) := [[w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 12442509728149187756
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,128]
def s6_QM : List Nat := [1,2,16,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 552825289704212396
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (1085102592571150095,4,[1,3,0],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(1085102592571150095,4,[1,3,0],false),(3689348814741910323,4,[0,3,2],false),(12297829382473034410,4,[1,2,3],false),(71777214294589695,3,[0,1,2],false),(14757395258967641292,3,[3,2,0],true)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_4
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(0,1,2)]),(1,[(2,0,1)]),(2,[(1,0,1)]),(2,[(2,0,1)]),(1,[(0,0,2)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5,7,8,9,10],[0,1,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,32,128,256,512,1024]
def s7_QM : List Nat := [1,2,16,64,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 10 10 511 7 9 512 18049651735527937 9223372036854775807 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[1,0,4,2,7,3,5,13,9,10,11,6,8,12,14,16],[17,18,19,15,20,21,22,23,24,25,26,27,28,29,30,31],[32,33,34,35,36,37,38,39,40,41,42,43,44]]
def s7_d_3 : List (List Nat) := [[w2,w387,w5,w4],[w2,w379,w5,w4],[w152,w228,w5,w4],[w16,w152,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [4]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 4 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w2,w1,w0,w381,w4],[w2,w1,w0,w4,w745],[w2,w1,w0,w4,w737],[w457,w2,w1,w0,w4],[w91,w106,w1,w0,w4],[w2,w1,w0,w387,w4],[w153,w2,w0,w5,w4],[w20,w153,w2,w0,w4],[w153,w2,w1,w0,w33],[w153,w2,w1,w0,w35],[w2,w1,w0,w379,w4],[w91,w2,w0,w5,w4],[w91,w20,w2,w0,w4],[w91,w2,w1,w0,w33],[w91,w53,w2,w1,w0],[w91,w2,w1,w0,w35],[w91,w62,w2,w1,w0],[w152,w2,w1,w0,w4],[w152,w1,w0,w4],[w16,w2,w1,w0,w4],[w152,w2,w0,w5,w4],[w152,w0,w5,w4],[w72,w0,w5,w4],[w2,w0,w8,w5,w4],[w16,w2,w0,w5,w4],[w589,w2,w1,w0,w4],[w252,w2,w1,w0,w4],[w343,w2,w1,w0,w4],[w343,w1,w0,w4],[w2,w1,w0,w190,w4],[w266,w2,w1,w0,w4],[w266,w1,w0,w4,w35],[w266,w1,w0,w4],[w138,w1,w0,w4,w35],[w587,w2,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 4) (nx := s7_x_3) (decHints s7_P 63 [12700619564905797122,1740681405941158192,16461263724195406864,5911856349886235680,942850]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 35 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w93,w2,w1,w0,w4],[w106,w2,w1,w0,w4],[w153,w2,w1,w0,w4],[w91,w2,w1,w0,w4],[w2,w1,w0,w5,w4],[w2,w0,w5,w4],[w20,w2,w0,w4],[w2,w1,w0,w4,w33],[w53,w2,w1,w0,w4],[w2,w1,w0,w4,w35],[w62,w2,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 35) (nx := s7_x_4) (decHints s7_P 237 [13601654931784448,8265533590957261314,153180735454384917,13020839885210212529,11173468073220593333,12325847758535340823,1441751097077910459,1158234560382747148,16231274512828604448,5383010314233365440,1432188397494866144,16220764209072181728,2162345990625341953,2369775214940787202,15803132384171441324,18225184696000585730,5827974714893587315,16235514047904420177,74371431248]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
theorem s7_n_5 : 11 = s7_d_5.length := rfl
def s7_d_6 : List (List Nat) := [[w2,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 11) (nx := s7_x_5) (decHints s7_P 26 [4252369102664960304,1707263405923283083,155]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 9849522676848167088
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(17361641481138401520,3,[3,1,0],true)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [16,32,128,2048,32768]
def s8_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_3 : List (List Nat) := [[w114,w1,w0,w4],[w12,w2,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 2 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w2,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (decHints s8_P 4 [12546]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 9871478060044159230
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s9_B s5_B s5_L (by decide +kernel)
def s9_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,4,5,6,7,11,15],[0,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,16,32,64,128,2048,32768]
def s9_QM : List Nat := [1,256,512,1024,4096,8192,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 : List (List Nat) := [[w2,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [78]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 16932667071001324284
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(1085102592571150095,3,[0,1,3],false),(3689348814741910323,3,[0,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,4,5,6,7,9,11,13,14,15],[0,1,8,10,12])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,16,32,64,128,512,2048,8192,16384,32768]
def s10_QM : List Nat := [1,2,256,1024,4096]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 3 3 31 11 5 32 1162219258676257 36028797018963967 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,3,4,2,5,6,7,8,9,10]]
def s10_d_2 : List (List Nat) := [[w76,w1,w190],[w76,w223,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 2 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w76,w1,w0,w33],[w53,w76,w1,w0],[w76,w1,w0,w35],[w62,w76,w1,w0],[w336,w1,w0,w4],[w2,w1,w190,w4],[w138,w1,w0,w4],[w2,w223,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 2) (nx := s10_x_2) (decHints s10_P 4 [12850]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 8 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w76,w1,w0,w4],[w2,w1,w0,w5,w4],[w2,w1,w0,w4,w33],[w53,w2,w1,w0,w4],[w2,w1,w0,w4,w35],[w62,w2,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 8) (nx := s10_x_3) (decHints s10_P 18 [10399682834404291086,1610]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 6 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w2,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 6) (nx := s10_x_4) (decHints s10_P 14 [582959163471237822]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 256703589681987214
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,7,[3,1,2,4],false) := mkSlice (w := 0) s11_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (281470681808895,6,[3,1,0,2],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (71777214294589695,5,[1,0,4,2],false) := mkSlice (w := 0) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (12297829382473034410,5,[4,3,2,1],true) := mkSlice (w := 1) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SliceProp true s11_R s11_T (361700864190383365,4,[4,1,3],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_6 : SliceProp true s11_R s11_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_7 : SliceProp true s11_R s11_T (1229782938247303441,4,[3,4,2],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_8 : SliceProp true s11_R s11_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_9 : SliceProp true s11_R s11_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_10 : SliceProp true s11_R s11_T (56294136361779,3,[3,0,2],false) := mkSlice (w := 0) s11_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_11 : SliceProp true s11_R s11_T (93823560602965,3,[3,1,2],false) := mkSlice (w := 0) s11_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_12 : SliceProp true s11_R s11_T (4919131752989213764,3,[4,2,3],true) := mkSlice (w := 2) s11_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_13 : SliceProp true s11_R s11_T (11574427654092267680,3,[1,3,4],false) := mkSlice (w := 5) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_14 : SliceProp true s11_R s11_T (12297641735351828480,3,[3,2,1],true) := mkSlice (w := 17) s11_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_15 : SliceProp true s11_R s11_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,7,[3,1,2,4],false),(281470681808895,6,[3,1,0,2],false),(71777214294589695,5,[1,0,4,2],false),(12297829382473034410,5,[4,3,2,1],true),(1095216660735,4,[0,1,2],false),(361700864190383365,4,[4,1,3],false),(1080880403494997760,4,[0,1,4],false),(1229782938247303441,4,[3,4,2],false),(3674993371882992384,4,[0,2,4],false),(6124988953138320640,4,[1,2,4],false),(56294136361779,3,[3,0,2],false),(93823560602965,3,[3,1,2],false),(4919131752989213764,3,[4,2,3],true),(11574427654092267680,3,[1,3,4],false),(12297641735351828480,3,[3,2,1],true),(13889313184910721216,3,[0,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_15
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(2,0,1)]),(0,[(1,1,3)]),(0,[(3,1,3)]),(0,[(2,0,2)]),(0,[(1,2,3)]),(0,[(3,2,3)]),(0,[(0,0,3)]),(0,[(2,0,3)]),(6,[(1,0,1)]),(1,[(1,1,2)]),(7,[(0,0,2)]),(7,[(3,0,2)]),(3,[(0,0,1)]),(7,[(2,0,1)]),(8,[(1,0,1)]),(8,[(1,0,2)]),(1,[(1,2,3)]),(5,[(0,1,2)]),(5,[(2,1,2)]),(5,[(0,0,2)]),(5,[(2,0,2)]),(1,[(3,2,3)]),(6,[(1,0,2)]),(1,[(1,1,3)]),(9,[(3,0,1)]),(1,[(3,1,3)]),(1,[(3,0,3)]),(0,[(1,1,2),(1,0,2)]),(0,[(1,1,2),(0,0,4)]),(0,[(1,1,2),(3,0,4)]),(0,[(1,1,2),(0,3,4)]),(0,[(1,1,2),(3,3,4)]),(0,[(1,1,2),(0,0,3)]),(0,[(1,1,2),(1,0,3)]),(0,[(2,0,3),(1,1,2)]),(0,[(3,0,3),(1,1,2)]),(0,[(2,1,2),(0,0,3)]),(0,[(2,0,3),(2,1,2)]),(0,[(0,0,3),(1,1,3)]),(0,[(2,0,3),(1,1,3)]),(0,[(1,1,3),(0,0,4)]),(0,[(2,0,3),(3,1,3)]),(0,[(0,0,3),(1,2,3)]),(0,[(2,0,3),(1,2,3)]),(0,[(1,2,3),(0,0,4)]),(0,[(1,2,3),(3,0,4)]),(0,[(2,0,3),(3,2,3)]),(0,[(2,0,3),(1,2,4)]),(8,[(2,0,2)]),(6,[(2,0,2)]),(3,[(2,2,3)]),(1,[(3,2,3),(1,1,4)]),(9,[(1,0,1)]),(1,[(3,0,3),(1,1,3)]),(1,[(1,1,3),(3,0,4)]),(1,[(3,1,3),(3,0,3)]),(1,[(3,1,3),(1,2,4)]),(0,[(1,1,2),(0,0,4),(1,2,5)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,7,9,10,11,12,13,14,15,16,17,18,19,23,24,25],[0,4,5,6,8,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,128,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,8388608,16777216,33554432]
def s11_QM : List Nat := [1,16,32,64,256,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 76 76 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[6,7,4,15,8,5,14,3,13,1,9,10,12,0,11,41],[40,16,44,33,39,43,30,70,37,72,34,27,62,46,31,28],[22,25,19,20,24,71,23,26,49,760,69,32,35,59,64,78],[17,76,86,122,172,651,60,77,79,103,110,119,129,133,135,201],[205,562,649,68,89,93,95,113,123,126,131,138,148,153,175,182],[203,209,222,226,563,80,81,83,91,94,97,98,107,115,128,130],[132,166,179,193,196,204,221,228,422,498,594,611,919,1119,18,21],[63,74,82,88,90,96,101,104,106,125,127,139,154,164,173,174],[181,189,197,202,208,218,219,227,229,230,279,285,359,378,404,412],[420,464,470,488,495,514,516,520,558,559,589,612,617,634,636,637],[643,650,694,722,793,56,57,58,61,84,85,92,111,112,117,134],[136,137,140,143,144,145,149,152,155,156,158,159,161,163,165,167],[180,184,187,190,192,206,207,210,211,212,214,223,224,234,237,252],[273,288,289,291,300,310,337,402,415,418,419,425,426,427,432,444],[469,474,481,483,484,487,499,515,518,530,531,544,546,554,577,582],[616,619,633,657,765,771,788,810,838,87,99,100,102,108,109,116],[120,124,141,142,146,147,150,151,160,168,171]]
def s11_d_3 : List (List Nat) := [[w140,w5,w7,w4],[w6,w140,w5,w4],[w5,w4,w408,w3],[w124,w139,w8,w3],[w2,w57,w164,w3],[w2,w0,w50,w166]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 6 = s11_d_3.length := rfl
def s11_d_4_0 : List (List Nat) := [[w17,w356,w28,w0,w3],[w139,w17,w28,w3],[w136,w2,w1,w25,w7],[w519,w1,w0,w4,w3],[w136,w1,w373,w4,w3],[w260,w1,w0,w7,w4],[w6,w260,w1,w0,w4],[w215,w29,w0,w18,w3],[w94,w222,w0,w4,w3],[w72,w18,w57,w4,w3],[w6,w2,w1,w0,w405],[w113,w2,w17,w27,w3],[w527,w2,w224,w27,w3],[w215,w29,w2,w0,w69],[w124,w29,w5,w4,w3],[w2,w8,w702,w5,w3],[w29,w585,w0,w4,w3],[w140,w5,w4,w3],[w42,w19,w5,w7,w4],[w6,w42,w19,w5,w4],[w1,w5,w4,w122,w13],[w19,w1,w50,w4,w13],[w6,w1,w186,w0,w13],[w139,w140,w1,w4,w3],[w140,w1,w0,w7,w4],[w6,w140,w1,w0,w4],[w93,w5,w4,w122,w3],[w93,w261,w5,w4,w3],[w1,w0,w4,w408,w3],[w1,w0,w4,w122,w238],[w1,w646,w0,w4,w3],[w94,w131,w0,w4,w3],[w1,w645,w0,w4,w3],[w17,w156,w0,w49,w3],[w221,w156,w0,w4,w3],[w6,w2,w0,w5,w165],[w12,w42,w2,w5,w7],[w79,w42,w2,w0,w4],[w214,w2,w1,w0,w24],[w6,w2,w23,w131,w0],[w6,w84,w1,w0,w165],[w97,w84,w1,w0,w13],[w2,w116,w0,w50,w4],[w64,w1,w8,w66,w3],[w2,w1,w0,w8,w779],[w124,w114,w0,w8,w3],[w2,w1,w0,w288,w37],[w2,w1,w0,w288,w67],[w22,w150,w0,w8,w3],[w6,w332,w2,w1,w0],[w6,w2,w0,w57,w11],[w10,w2,w0,w50,w11],[w6,w10,w48,w0,w5],[w6,w10,w2,w74,w5],[w6,w2,w1,w0,w166],[w12,w57,w5,w289,w3],[w2,w87,w57,w5,w3],[w12,w2,w57,w3,w26],[w22,w12,w2,w57,w3],[w6,w2,w0,w57,w26],[w2,w0,w57,w50,w3],[w10,w87,w5,w193,w3],[w10,w12,w2,w55,w26],[w12,w2,w5,w166,w3],[w10,w2,w5,w164,w3],[w12,w247,w2,w5,w3],[w10,w317,w2,w5,w3],[w10,w12,w102,w5,w3],[w6,w2,w0,w5,w166],[w10,w2,w0,w50,w26],[w6,w247,w2,w0,w5],[w6,w10,w102,w0,w5],[w6,w81,w1,w5,w4],[w48,w1,w0,w50,w4],[w2,w1,w74,w50,w4],[w325,w2,w1,w0,w7],[w47,w1,w5,w4,w24],[w79,w2,w1,w0,w24],[w12,w21,w2,w5,w7],[w2,w1,w0,w7,w164],[w30,w5,w193,w4,w3],[w79,w2,w1,w87,w3],[w2,w1,w5,w7,w164],[w47,w1,w0,w50,w4],[w2,w99,w0,w50,w4],[w1,w0,w8,w66,w37],[w112,w1,w0,w8,w37],[w107,w2,w0,w8,w37],[w174,w2,w1,w8,w37],[w134,w2,w1,w0,w37],[w6,w134,w2,w1,w0],[w497,w2,w1,w0,w8],[w123,w134,w2,w1,w0],[w22,w139,w2,w8,w3],[w212,w1,w8,w66,w3],[w2,w1,w0,w161,w37],[w79,w2,w1,w0,w37],[w269,w1,w5,w4,w37],[w6,w16,w102,w1,w0],[w2,w1,w0,w399,w37],[w16,w102,w1,w0,w37],[w16,w269,w1,w5,w37],[w16,w594,w1,w0,w37],[w16,w79,w1,w0,w234],[w171,w2,w1,w0,w100],[w102,w1,w0,w50,w4],[w21,w40,w0,w7,w4],[w466,w1,w0,w14,w3],[w104,w1,w0,w14,w70],[w505,w1,w0,w14,w3],[w6,w346,w1,w0,w4],[w113,w44,w17,w1,w3],[w113,w2,w17,w1,w61],[w6,w15,w81,w1,w4],[w6,w344,w1,w0,w4],[w1,w644,w0,w14,w3],[w71,w54,w1,w4,w3],[w148,w2,w1,w0,w24],[w557,w2,w1,w0,w24],[w2,w23,w368,w0,w24],[w6,w2,w23,w188,w0],[w6,w54,w23,w1,w0],[w17,w1,w0,w280,w3],[w1,w0,w291,w758,w24],[w6,w1,w0,w109,w410],[w6,w307,w1,w0,w109],[w6,w2,w1,w60,w109],[w6,w10,w54,w1,w0],[w81,w1,w25,w0,w7],[w12,w81,w1,w0,w7],[w259,w149,w0,w4,w3],[w17,w1,w141,w0,w238],[w17,w156,w141,w0,w3],[w63,w54,w0,w4,w3],[w63,w0,w698,w4,w3],[w54,w1,w25,w0,w7],[w270,w17,w1,w0,w24],[w341,w17,w1,w0,w24],[w12,w54,w1,w0,w7],[w314,w2,w1,w0,w14],[w171,w2,w1,w0,w14],[w104,w313,w1,w0,w3],[w464,w1,w0,w163,w3],[w465,w1,w0,w14,w3],[w104,w1,w0,w163,w3],[w54,w1,w0,w7,w14],[w39,w54,w1,w0,w7],[w469,w1,w0,w14,w3],[w625,w1,w0,w14,w3],[w550,w1,w0,w14,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4_0 : LevelN true s11_T 4 s11_d_4_0 := levelStep_fast (nl := 6) (nx := s11_x_3) (decHints s11_P 40 [14802538334014616515,13030282437119954285,2233979624750963893,9289999902016778746,391032560398]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_1 : List (List Nat) := [[w21,w2,w129,w0,w24],[w6,w54,w1,w0,w232],[w6,w54,w183,w1,w0],[w212,w1,w14,w88,w3],[w6,w47,w1,w287,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4_1 : LevelN true s11_T 4 s11_d_4_1 := levelStep_fast (nl := 6) (nx := s11_x_3) (decHints s11_P 1 [10]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4 : List (List Nat) := (s11_d_4_0 ++ s11_d_4_1)
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := (LevelN_append s11_l_4_0 s11_l_4_1)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 155 = s11_d_4.length := by decide +kernel
def s11_d_5_0 : List (List Nat) := [[w1,w28,w0,w4,w122,w3],[w111,w1,w132,w0,w4,w3],[w17,w1,w141,w28,w0,w3],[w114,w17,w28,w0,w3],[w483,w2,w1,w0,w4,w3],[w2,w1,w0,w720,w4,w3],[w2,w1,w0,w7,w4,w421],[w2,w1,w0,w4,w739,w3],[w507,w2,w1,w0,w4,w3],[w508,w2,w1,w0,w4,w3],[w2,w1,w275,w0,w24],[w523,w2,w1,w0,w4,w3],[w136,w2,w1,w25,w4,w3],[w2,w1,w25,w0,w7,w110],[w2,w1,w0,w4,w742,w3],[w12,w2,w1,w0,w7,w110],[w91,w136,w1,w0,w4,w3],[w136,w2,w1,w0,w7,w4],[w6,w136,w2,w1,w0,w4],[w12,w2,w1,w376,w4,w3],[w2,w1,w666,w0,w4,w3],[w111,w2,w0,w30,w4,w3],[w2,w1,w0,w4,w769,w3],[w111,w127,w2,w0,w4,w3],[w475,w2,w1,w0,w4,w3],[w21,w2,w28,w0,w7,w4],[w473,w2,w1,w0,w14,w3],[w2,w1,w0,w7,w4,w429],[w478,w2,w1,w0,w4,w3],[w2,w1,w0,w687,w4,w3],[w2,w1,w25,w0,w7,w145],[w6,w321,w2,w1,w0,w4],[w1,w0,w18,w4,w292,w3],[w31,w1,w273,w0,w4,w3],[w1,w0,w385,w4,w3,w13],[w31,w0,w30,w4,w3,w13],[w324,w31,w1,w0,w4,w3],[w31,w1,w25,w0,w7,w13],[w260,w1,w0,w4,w3],[w56,w31,w1,w0,w7,w4],[w6,w56,w31,w1,w0,w4],[w1,w0,w4,w292,w13],[w2,w348,w1,w0,w7,w4],[w21,w31,w2,w0,w7,w4],[w2,w1,w0,w14,w751,w3],[w6,w334,w2,w1,w0,w4],[w29,w18,w5,w4,w3],[w178,w29,w0,w18,w4,w3],[w94,w18,w5,w4,w3],[w117,w94,w1,w0,w4,w3],[w17,w1,w0,w18,w49,w3],[w221,w1,w0,w18,w4,w3],[w1,w222,w0,w4,w49,w3],[w10,w72,w18,w5,w4,w3],[w2,w18,w57,w5,w4,w3],[w10,w2,w18,w8,w5,w3],[w6,w10,w2,w18,w5,w3],[w16,w2,w1,w18,w8,w3],[w491,w2,w1,w8,w5,w3],[w2,w1,w18,w5,w4,w37],[w2,w1,w18,w5,w4,w67],[w16,w2,w1,w18,w5,w37],[w16,w2,w1,w18,w5,w67],[w16,w2,w1,w18,w55,w3],[w2,w1,w18,w50,w4,w3],[w177,w2,w1,w18,w4,w3],[w2,w1,w0,w7,w4,w422],[w2,w1,w0,w4,w750,w3],[w539,w2,w1,w0,w4,w3],[w541,w2,w1,w0,w4,w3],[w117,w2,w1,w34,w4,w3],[w558,w2,w1,w0,w4,w3],[w6,w2,w23,w1,w0,w89],[w2,w622,w1,w0,w4,w3],[w2,w1,w0,w4,w763,w3],[w2,w1,w0,w279,w18,w101],[w2,w1,w0,w4,w405,w3],[w6,w10,w2,w1,w0,w89],[w472,w2,w1,w0,w4,w3],[w10,w2,w222,w0,w4,w3],[w91,w17,w1,w0,w18,w3],[w17,w1,w141,w0,w18,w3],[w326,w17,w1,w0,w18,w3],[w113,w2,w17,w1,w18,w3],[w540,w2,w17,w1,w0,w3],[w2,w1,w0,w7,w296],[w245,w1,w0,w7,w68,w3],[w257,w2,w1,w0,w7,w4],[w6,w257,w2,w1,w0,w4],[w178,w2,w27,w0,w4,w3],[w2,w274,w27,w0,w4,w3],[w179,w2,w27,w0,w4,w3],[w19,w2,w17,w27,w0,w3],[w2,w187,w27,w0,w4,w69],[w2,w155,w187,w27,w0,w4],[w19,w2,w224,w27,w0,w3],[w2,w27,w34,w4,w3],[w6,w2,w23,w27,w0,w3],[w213,w2,w27,w0,w4,w3],[w2,w27,w0,w7,w4,w11],[w2,w27,w0,w75,w4,w3],[w2,w650,w27,w0,w4,w3],[w2,w27,w0,w230,w4,w3],[w2,w17,w27,w0,w4,w3],[w2,w17,w27,w0,w3],[w6,w32,w2,w27,w0,w4],[w2,w1,w0,w7,w4,w239],[w309,w2,w1,w0,w4,w3],[w2,w1,w367,w0,w4,w3],[w185,w27,w0,w66,w4,w3],[w2,w185,w27,w34,w4,w3],[w6,w2,w185,w27,w0,w3],[w529,w2,w27,w0,w4,w3],[w2,w27,w0,w7,w4,w239],[w2,w27,w0,w732,w4,w3],[w2,w27,w0,w728,w4,w3],[w2,w224,w27,w0,w4,w3],[w2,w224,w27,w0,w3],[w6,w254,w2,w27,w0,w4],[w2,w27,w0,w14,w3],[w309,w2,w27,w0,w4,w3],[w2,w367,w27,w0,w4,w3],[w2,w27,w60,w4,w3],[w29,w2,w5,w4,w3,w69],[w147,w29,w2,w0,w4,w3],[w179,w29,w2,w0,w4,w3],[w19,w29,w2,w17,w0,w3],[w178,w29,w2,w0,w4,w69],[w19,w215,w29,w2,w0,w3],[w29,w5,w4,w3,w13],[w42,w29,w0,w4,w3],[w29,w2,w0,w8,w3],[w29,w5,w78,w4,w3],[w29,w2,w8,w5,w3],[w22,w29,w2,w5,w4,w3],[w29,w2,w17,w0,w3],[w340,w2,w1,w0,w4,w3],[w21,w29,w2,w0,w4,w3],[w29,w2,w1,w0,w14,w3],[w215,w29,w2,w0,w3],[w577,w29,w0,w4,w3],[w56,w29,w0,w4,w3],[w29,w0,w7,w4,w13],[w6,w29,w0,w4,w13],[w340,w29,w2,w0,w4,w3],[w29,w2,w0,w14,w3],[w6,w1,w0,w233,w13],[w2,w1,w0,w8,w3,w69],[w2,w1,w34,w4,w3,w69],[w556,w2,w1,w0,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5_0 : LevelN true s11_T 5 s11_d_5_0 := levelStep_fast (nl := 155) (nx := s11_x_4) (decHints s11_P 371 [16414833452446569025,27584695390703792,15040368939711155510,2546238058359952996,825279269247328030,2163188939596964379,1016721723022979553,17448606251939389525,14631649209316475622,13315737464942497268,14629040691753520316,14990181195036235284,19322972542402583,793761616168512438,16207314878602609408,3472662546979343234,3558186756931086399,13335090326001378097,12732575444245001488,3786132135533949208,3544619108409028100,2248584785365441717,1729412507199081997,9439563170075394888,4378046276536644374,12732065241405721355,13056873413902272504,12733472635629909429,13117590827449781099,16177889048296577896,7641301848022244192,36025995]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_1 : List (List Nat) := [[w6,w2,w23,w1,w0,w69],[w147,w2,w1,w0,w7,w4],[w6,w147,w2,w1,w0,w4],[w42,w19,w5,w4,w3],[w19,w1,w5,w7,w4,w13],[w6,w19,w1,w5,w4,w13],[w1,w186,w0,w4,w3,w13],[w214,w19,w1,w0,w4,w3],[w6,w19,w23,w1,w0,w13],[w140,w1,w0,w4,w3],[w42,w19,w1,w0,w7,w4],[w6,w42,w19,w1,w0,w4],[w1,w0,w4,w122,w13],[w2,w1,w0,w8,w390,w3],[w124,w19,w1,w5,w4,w3],[w2,w1,w8,w390,w5,w3],[w16,w19,w2,w1,w55,w3],[w2,w1,w5,w4,w122,w3],[w261,w2,w1,w5,w4,w3],[w19,w2,w1,w50,w4,w3],[w1,w186,w0,w393,w4,w3],[w6,w2,w1,w186,w0,w3],[w2,w1,w0,w4,w752,w3],[w6,w179,w2,w1,w0,w4],[w2,w1,w365,w0,w4,w3],[w2,w17,w1,w365,w0,w3],[w525,w2,w17,w1,w0,w3],[w19,w2,w17,w1,w283,w3],[w113,w19,w2,w17,w1,w3],[w2,w1,w0,w14,w753,w3],[w93,w1,w0,w4,w122,w3],[w1,w0,w4,w122,w776,w3],[w583,w2,w1,w0,w4,w3],[w212,w1,w4,w3,w13],[w56,w94,w1,w0,w4,w3],[w42,w627,w1,w0,w4,w3],[w42,w1,w132,w0,w4,w3],[w1,w131,w0,w4,w49,w3],[w2,w1,w0,w711,w4,w3],[w2,w1,w8,w229,w3],[w449,w2,w1,w229,w4,w3],[w549,w2,w1,w0,w4,w3],[w2,w94,w1,w0,w14,w3],[w106,w17,w1,w0,w49,w3],[w2,w17,w1,w132,w0,w3],[w106,w221,w1,w0,w4,w3],[w2,w626,w1,w0,w4,w3],[w103,w21,w2,w1,w0,w4],[w103,w2,w1,w99,w0,w4],[w93,w1,w374,w0,w4,w3],[w2,w1,w652,w0,w4,w3],[w578,w2,w1,w0,w4,w3],[w581,w2,w1,w0,w4,w3],[w180,w2,w58,w0,w4,w3],[w2,w1,w0,w690,w4,w3],[w532,w2,w1,w0,w4,w3],[w6,w333,w2,w1,w0,w4],[w2,w0,w5,w4,w294,w3],[w2,w0,w5,w4,w165,w3],[w6,w10,w2,w0,w5,w13],[w12,w42,w2,w5,w4,w3],[w42,w2,w0,w5,w7,w4],[w6,w42,w2,w0,w5,w4],[w12,w2,w1,w5,w7,w13],[w12,w2,w1,w5,w108,w3],[w6,w315,w2,w1,w0,w4],[w79,w2,w1,w0,w4,w13],[w2,w1,w0,w50,w4,w13],[w481,w2,w1,w0,w4,w3],[w6,w2,w1,w0,w384,w4],[w20,w2,w0,w4,w294,w3],[w20,w42,w2,w0,w7,w4],[w6,w20,w42,w2,w0,w4],[w2,w1,w0,w4,w738,w3],[w6,w2,w1,w273,w0,w4],[w2,w1,w0,w4,w747,w3],[w12,w214,w2,w1,w0,w3],[w2,w23,w1,w0,w24,w13],[w2,w1,w642,w0,w4,w3],[w2,w23,w131,w0,w4,w3],[w6,w56,w2,w23,w1,w0],[w56,w2,w1,w0,w4,w43],[w2,w1,w25,w0,w165,w3],[w6,w2,w1,w0,w165],[w10,w2,w0,w30,w3,w13],[w521,w2,w1,w0,w4,w3],[w6,w10,w56,w2,w1,w0],[w6,w97,w2,w1,w0,w13],[w6,w10,w84,w1,w0,w13],[w516,w2,w1,w0,w4,w3],[w547,w2,w1,w0,w4,w3],[w2,w119,w1,w0,w14,w3],[w2,w119,w58,w0,w4,w3],[w6,w42,w48,w1,w0,w4],[w91,w1,w0,w226,w4,w3],[w2,w1,w0,w226,w7,w4],[w6,w2,w1,w0,w226,w4],[w6,w42,w2,w1,w0,w406],[w6,w42,w2,w354,w1,w0],[w2,w1,w0,w680,w4,w3],[w42,w2,w1,w25,w0,w7],[w552,w2,w1,w0,w4,w3],[w42,w2,w1,w0,w4,w24],[w12,w42,w2,w1,w0,w7],[w548,w2,w1,w0,w4,w3],[w6,w42,w84,w1,w0,w4],[w335,w0,w30,w4,w3,w13],[w146,w2,w0,w30,w4,w13],[w2,w0,w704,w30,w4,w3],[w440,w2,w0,w30,w4,w3],[w2,w1,w0,w108,w24],[w6,w56,w47,w1,w0,w4],[w2,w1,w131,w0,w7,w4],[w6,w2,w1,w131,w0,w4],[w6,w56,w84,w1,w0,w4],[w12,w2,w116,w5,w4,w3],[w6,w2,w116,w0,w5,w4],[w6,w20,w2,w116,w0,w4],[w6,w2,w1,w0,w392,w4],[w6,w319,w2,w1,w0,w4],[w2,w1,w116,w0,w4,w24],[w6,w327,w2,w1,w0,w4],[w2,w1,w0,w689,w4,w3],[w2,w1,w0,w160,w4,w43],[w6,w10,w2,w1,w0,w160],[w572,w2,w1,w0,w4,w3],[w10,w118,w2,w0,w5,w3],[w2,w600,w1,w0,w4,w3],[w2,w607,w1,w0,w4,w3],[w15,w118,w2,w1,w35,w3],[w6,w2,w1,w364,w0,w4],[w265,w2,w0,w5,w4,w3],[w338,w2,w0,w5,w4,w3],[w6,w10,w51,w2,w0,w5],[w51,w2,w1,w0,w50,w4],[w6,w339,w2,w1,w0,w4],[w20,w265,w2,w0,w4,w3],[w262,w1,w0,w4,w3,w788],[w6,w262,w2,w1,w0,w4],[w36,w1,w0,w8,w66,w3],[w219,w1,w5,w4,w3],[w64,w2,w1,w8,w3],[w22,w64,w2,w1,w4,w3],[w64,w219,w1,w4,w3],[w64,w2,w1,w4,w3,w423],[w36,w1,w8,w5,w66,w3],[w64,w2,w0,w8,w3],[w64,w2,w0,w55,w4,w3],[w22,w64,w2,w0,w4,w3],[w64,w219,w0,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5_1 : LevelN true s11_T 5 s11_d_5_1 := levelStep_fast (nl := 155) (nx := s11_x_4) (decHints s11_P 272 [9849675000125261499,2279930522595619299,3398827229638816254,16427995860069183776,14966570760156717296,12752145459269726384,180746189722204735,17870436432151310862,3387254471491469084,17469110162269872144,1959067061860753347,18248323297853920533,3803292973714138386,18240650541094932704,9208554056624529505,9214912939991701489,162832774484508914,7351769054463135649,3400255586839982303,837680856253476642,4031288746055022010,2931888094146672624,16299133922281857056,1007330781308846144,2441056964045333095,1382852686346915314,17429215447415276003,299281240044288]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_2 : List (List Nat) := [[w64,w2,w0,w4,w3,w423],[w64,w2,w619,w0,w4,w3],[w22,w2,w36,w0,w8,w3],[w36,w1,w0,w14,w88,w3],[w2,w0,w57,w78,w4,w3],[w2,w0,w5,w722,w4,w3],[w10,w2,w0,w8,w78,w3],[w10,w2,w0,w5,w162,w3],[w2,w1,w5,w721,w4,w3],[w12,w2,w1,w8,w78,w3],[w12,w2,w1,w5,w162,w3],[w492,w2,w1,w0,w8,w3],[w124,w2,w1,w0,w8,w3],[w2,w1,w0,w78,w4,w67],[w16,w2,w1,w0,w162,w3],[w16,w2,w1,w0,w288,w3],[w16,w2,w1,w0,w78,w37],[w16,w2,w1,w0,w78,w67],[w16,w2,w1,w0,w726,w3],[w124,w16,w2,w1,w0,w3],[w246,w2,w1,w0,w55,w3],[w72,w2,w0,w57,w4,w3],[w10,w72,w2,w0,w8,w3],[w12,w72,w2,w1,w8,w3],[w72,w2,w1,w0,w4,w67],[w16,w72,w2,w1,w0,w37],[w16,w72,w2,w1,w0,w67],[w2,w1,w0,w7,w4,w424],[w15,w40,w5,w4,w3],[w38,w40,w1,w5,w4,w3],[w40,w1,w0,w8,w3],[w2,w1,w0,w8,w3,w70],[w2,w1,w0,w8,w87,w3],[w40,w1,w8,w5,w3],[w22,w40,w1,w5,w4,w3],[w2,w1,w8,w87,w5,w3],[w44,w1,w0,w8,w3],[w44,w1,w0,w55,w4,w3],[w2,w1,w0,w8,w3,w61],[w41,w15,w2,w0,w8,w3],[w2,w1,w0,w8,w57,w3],[w15,w1,w0,w8,w66,w3],[w2,w0,w8,w57,w5,w3],[w22,w15,w2,w0,w8,w3],[w22,w2,w1,w34,w4,w3],[w71,w2,w1,w8,w5,w3],[w71,w2,w1,w4,w3,w26],[w22,w71,w2,w1,w4,w3],[w332,w2,w1,w0,w4,w3],[w6,w2,w23,w1,w0,w26],[w2,w23,w1,w59,w5,w3],[w2,w23,w1,w0,w50,w3],[w2,w1,w0,w710,w4,w3],[w0,w8,w5,w66,w33,w3],[w495,w2,w0,w8,w5,w3],[w22,w2,w0,w8,w33,w3],[w22,w2,w0,w30,w4,w3],[w1,w0,w57,w289,w4,w3],[w2,w0,w57,w4,w3,w11],[w6,w2,w1,w0,w57,w3],[w32,w2,w0,w5,w4,w43],[w2,w1,w0,w8,w5,w43],[w2,w1,w0,w8,w43],[w2,w1,w0,w8,w5,w101],[w6,w10,w2,w0,w5,w11],[w10,w48,w0,w5,w4,w3],[w10,w2,w74,w5,w4,w3],[w10,w2,w17,w0,w5,w3],[w6,w10,w32,w2,w0,w5],[w2,w1,w0,w4,w166,w3],[w6,w10,w2,w1,w0,w26],[w10,w2,w1,w0,w50,w3],[w0,w57,w5,w289,w4,w3],[w489,w0,w57,w5,w4,w3],[w2,w57,w34,w5,w4,w3],[w12,w2,w57,w5,w3],[w2,w0,w57,w4,w3,w26],[w22,w2,w0,w57,w4,w3],[w6,w2,w0,w57,w5,w3],[w10,w2,w87,w5,w3],[w10,w12,w2,w55,w5,w3],[w10,w12,w2,w5,w3,w26],[w22,w10,w12,w2,w5,w3],[w10,w12,w98,w2,w5,w3],[w10,w0,w8,w5,w66,w3],[w10,w112,w0,w8,w5,w3],[w10,w2,w8,w34,w5,w3],[w10,w2,w0,w5,w3,w200],[w123,w10,w2,w0,w5,w3],[w10,w2,w0,w8,w3,w26],[w22,w10,w2,w0,w8,w3],[w10,w207,w2,w0,w5,w3],[w10,w2,w0,w55,w4,w26],[w2,w0,w5,w4,w166,w3],[w6,w10,w2,w0,w5,w26],[w10,w2,w0,w5,w100,w3],[w247,w2,w0,w5,w4,w3],[w10,w102,w0,w5,w4,w3],[w10,w2,w0,w161,w5,w3],[w6,w10,w98,w2,w0,w5],[w6,w97,w2,w0,w5,w3],[w6,w10,w2,w60,w5,w3],[w10,w2,w0,w50,w5,w3],[w176,w2,w1,w0,w8,w3],[w81,w1,w5,w4,w3],[w6,w46,w2,w1,w5,w4],[w79,w2,w1,w0,w4,w11],[w2,w1,w0,w50,w4,w11],[w2,w1,w0,w8,w191,w3],[w16,w48,w1,w0,w3],[w22,w48,w1,w0,w4],[w6,w48,w1,w0,w5,w4],[w6,w2,w1,w74,w5,w4],[w113,w2,w17,w1,w5,w3],[w536,w2,w17,w1,w0,w3],[w555,w2,w1,w0,w3],[w22,w259,w2,w1,w0,w4],[w32,w2,w1,w0,w50,w4],[w63,w2,w0,w8,w5,w3],[w63,w2,w0,w4,w3,w26],[w22,w63,w2,w0,w4,w3],[w325,w2,w1,w0,w4,w3],[w2,w1,w25,w0,w7,w26],[w169,w2,w25,w0,w5,w3],[w79,w2,w1,w25,w0,w3],[w22,w2,w184,w0,w4,w3],[w22,w127,w2,w0,w4,w3],[w112,w1,w8,w5,w35,w3],[w496,w2,w1,w8,w5,w3],[w1,w0,w87,w193,w4,w3],[w2,w1,w0,w87,w7,w3],[w45,w2,w1,w5,w4,w24],[w2,w1,w0,w5,w7,w24],[w107,w2,w0,w5,w4,w24],[w2,w1,w0,w8,w5,w24],[w2,w1,w0,w8,w24],[w2,w1,w0,w712,w4,w24],[w2,w1,w0,w8,w5,w121],[w12,w21,w2,w5,w4,w3],[w12,w2,w1,w5,w7,w9],[w12,w2,w1,w5,w14,w3],[w12,w47,w1,w5,w4,w3],[w12,w2,w99,w5,w4,w3],[w2,w1,w0,w4,w164,w3],[w12,w2,w1,w0,w7,w26],[w12,w79,w2,w1,w0,w3],[w1,w87,w5,w193,w4,w3],[w1,w5,w193,w4,w3],[w490,w1,w87,w5,w4,w3],[w2,w87,w30,w5,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5_2 : LevelN true s11_T 5 s11_d_5_2 := levelStep_fast (nl := 155) (nx := s11_x_4) (decHints s11_P 353 [9583690569160110540,10138267897059920843,9347262819173528378,13794258544109621133,1023493674830266812,7745184019564596,16177848177947849731,1009290428115065728,16150028045558434946,15060075503219172336,135372837745281040,63646339425370144,3671149529396100878,17444148843317825776,17361644838783483970,3395153140940217537,17442159945380327429,323977908390596423,13150229793162196351,17833978487090835468,14665964281593626369,17316076817827889166,3263294929010583,48680361819842511,24752210322454991,2236914834411326079,16324295154155065841,1223799920258955248,53193819361125376,145035260211432962,2603164694174288976,2306438953674232351,4761696027726063538,2407950302249207794,9216599191214558591,12891778007568813446,3773299900]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_3 : List (List Nat) := [[w2,w1,w87,w5,w7,w3],[w12,w1,w8,w5,w66,w3],[w12,w112,w1,w8,w5,w3],[w12,w2,w8,w30,w5,w3],[w12,w2,w1,w8,w3,w26],[w22,w12,w2,w1,w8,w3],[w12,w2,w1,w55,w4,w26],[w2,w1,w5,w4,w164,w3],[w12,w2,w1,w5,w7,w26],[w12,w2,w1,w5,w100,w3],[w12,w2,w1,w5,w194,w3],[w317,w2,w1,w5,w4,w3],[w12,w102,w1,w5,w4,w3],[w12,w2,w1,w161,w5,w3],[w12,w79,w2,w1,w5,w3],[w173,w2,w1,w0,w8,w3],[w21,w2,w0,w5,w7,w4],[w6,w21,w2,w0,w5,w4],[w79,w2,w1,w0,w4,w9],[w2,w1,w0,w50,w4,w9],[w104,w1,w0,w5,w14,w3],[w105,w2,w0,w5,w14,w3],[w480,w2,w1,w0,w14,w3],[w2,w1,w0,w699,w3],[w2,w1,w0,w8,w284,w3],[w16,w47,w1,w0,w3],[w22,w47,w1,w0,w4],[w6,w47,w1,w0,w5,w4],[w6,w2,w99,w0,w5,w4],[w22,w517,w2,w1,w0,w4],[w45,w2,w1,w0,w50,w4],[w0,w30,w5,w66,w4,w3],[w16,w1,w0,w8,w66,w3],[w16,w1,w0,w66,w3],[w16,w112,w1,w0,w8,w3],[w16,w2,w1,w0,w3,w200],[w2,w1,w0,w50,w4,w3],[w123,w16,w2,w1,w0,w3],[w318,w2,w1,w0,w8,w3],[w318,w2,w1,w0,w3],[w243,w2,w1,w0,w8,w3],[w2,w1,w0,w8,w5,w37],[w2,w1,w0,w8,w5,w67],[w2,w1,w0,w8,w3,w37],[w2,w1,w0,w8,w37],[w16,w2,w1,w0,w281,w3],[w16,w248,w2,w1,w0,w3],[w134,w2,w1,w0,w4,w3],[w2,w1,w0,w8,w7,w26],[w6,w2,w1,w0,w8,w26],[w169,w2,w0,w8,w5,w3],[w244,w2,w1,w8,w5,w3],[w79,w2,w1,w0,w8,w3],[w2,w65,w0,w8,w5,w3],[w2,w1,w59,w8,w5,w3],[w2,w1,w0,w8,w50,w3],[w2,w1,w0,w8,w282,w3],[w0,w8,w30,w5,w66,w3],[w22,w1,w0,w8,w66,w3],[w112,w1,w8,w34,w5,w3],[w22,w112,w1,w0,w8,w3],[w22,w2,w0,w8,w30,w3],[w22,w2,w1,w8,w34,w3],[w22,w16,w2,w1,w0,w3],[w2,w1,w0,w281,w8,w26],[w22,w2,w1,w0,w8,w200],[w123,w2,w1,w0,w8,w26],[w22,w248,w2,w1,w0,w8],[w22,w2,w1,w0,w8,w3],[w134,w2,w1,w0,w8,w3],[w134,w2,w1,w0,w3],[w22,w114,w2,w0,w8,w3],[w22,w93,w2,w0,w8,w3],[w94,w1,w0,w8,w66,w3],[w538,w1,w0,w8,w66,w3],[w493,w2,w1,w0,w4,w3],[w2,w1,w0,w55,w4,w37],[w98,w2,w1,w0,w4,w37],[w2,w1,w0,w5,w7,w37],[w107,w2,w0,w5,w4,w37],[w174,w2,w1,w5,w4,w37],[w2,w1,w0,w50,w4,w37],[w16,w2,w1,w0,w3,w420],[w16,w207,w2,w1,w0,w3],[w16,w2,w1,w0,w7,w26],[w6,w16,w2,w1,w0,w26],[w16,w2,w1,w0,w100,w3],[w16,w2,w1,w0,w194,w3],[w16,w102,w1,w0,w4,w3],[w16,w2,w1,w0,w161,w3],[w6,w16,w98,w2,w1,w0],[w16,w79,w2,w1,w0,w3],[w16,w2,w1,w0,w50,w3],[w2,w1,w0,w5,w67,w37],[w16,w2,w1,w0,w55,w37],[w16,w2,w1,w0,w37,w26],[w22,w16,w2,w1,w0,w37],[w16,w98,w2,w1,w0,w37],[w16,w107,w2,w0,w5,w37],[w16,w174,w2,w1,w5,w37],[w16,w2,w1,w0,w50,w37],[w123,w16,w2,w1,w0,w37],[w16,w2,w1,w0,w67,w26],[w22,w16,w2,w1,w0,w67],[w16,w1,w0,w5,w67,w234],[w463,w16,w1,w0,w5,w67],[w16,w2,w0,w5,w67,w766],[w16,w2,w1,w5,w67,w775],[w16,w79,w2,w1,w0,w67],[w16,w2,w1,w0,w399,w3],[w16,w134,w2,w1,w0,w3],[w16,w102,w1,w0,w3],[w2,w1,w0,w7,w37],[w16,w1,w0,w68,w3],[w6,w482,w2,w1,w0,w3],[w2,w1,w0,w67,w37],[w16,w1,w0,w234,w3],[w16,w1,w0,w67,w234],[w207,w2,w1,w0,w4,w26],[w316,w2,w1,w0,w4],[w2,w1,w0,w194,w4,w26],[w79,w2,w1,w0,w4,w26],[w2,w1,w0,w50,w4,w26],[w6,w21,w2,w1,w0,w4],[w21,w2,w0,w7,w4,w26],[w6,w46,w2,w1,w0,w4],[w171,w2,w1,w0,w4,w26],[w2,w1,w0,w7,w100,w26],[w126,w2,w1,w0,w7,w26],[w126,w2,w1,w0,w100,w3],[w22,w316,w2,w1,w0,w4],[w22,w102,w1,w0,w4],[w22,w2,w115,w1,w0,w3],[w22,w205,w2,w1,w0,w3],[w6,w102,w1,w0,w5,w4],[w98,w2,w1,w0,w50,w4],[w2,w0,w701,w5,w4,w3],[w123,w79,w2,w1,w0,w3],[w2,w52,w59,w5,w4,w3],[w2,w65,w60,w5,w4,w3],[w2,w65,w59,w5,w4,w3],[w534,w2,w0,w5,w4,w3],[w504,w2,w1,w5,w4,w3],[w15,w40,w0,w142,w4,w3],[w64,w40,w0,w4,w3],[w173,w40,w1,w0,w4,w3],[w15,w219,w1,w4,w3],[w15,w40,w1,w4,w3,w61],[w40,w17,w1,w0,w3],[w40,w0,w30,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5_3 : LevelN true s11_T 5 s11_d_5_3 := levelStep_fast (nl := 155) (nx := s11_x_4) (decHints s11_P 346 [17342237140395298292,5762355171182554113,14017448105591442113,2306211366430437386,5553184083045847263,7072258558210886787,10317130311756975907,14709195237585116400,11592021936821799080,157810705661278242,12988012039219714944,2951051836844349692,760742817778954244,7129457020539772979,18072026945605984292,9286502690869799752,17936492607994278683,12027859653372713485,2949871748372561136,7062243359979488079,17509138075394402946,16046396850547478370,17550257075264368313,2661641340819475213,12745079107071619295,8286256676640800930,11323433757185295051,1059347612658956079,765616654384148703,11684741661069717168,17694467437802597099,12462954465913626712,4687068385124500722,3535467965409405632,16361892130760766177,13120]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_4 : List (List Nat) := [[w40,w1,w25,w0,w7,w3],[w21,w40,w0,w4,w3],[w40,w1,w0,w7,w4,w9],[w40,w1,w0,w14,w4,w3],[w40,w1,w0,w14,w3],[w40,w1,w83,w0,w4,w3],[w6,w45,w40,w1,w0,w4],[w40,w52,w0,w4,w3],[w64,w2,w0,w4,w3,w70],[w2,w0,w30,w4,w3,w70],[w2,w1,w25,w0,w7,w70],[w2,w1,w0,w14,w4,w70],[w2,w1,w0,w14,w70],[w2,w1,w83,w0,w4,w70],[w64,w2,w0,w142,w4,w3],[w44,w1,w0,w142,w4,w3],[w64,w44,w1,w4,w3],[w64,w2,w1,w4,w3,w61],[w6,w97,w20,w2,w0,w3],[w151,w17,w1,w0,w3],[w2,w17,w623,w1,w0,w3],[w20,w21,w2,w0,w7,w4],[w6,w20,w21,w2,w0,w4],[w2,w1,w0,w4,w400,w9],[w209,w2,w1,w0,w4,w9],[w2,w1,w0,w4,w401,w3],[w2,w1,w0,w14,w401,w3],[w104,w20,w1,w0,w14,w3],[w105,w20,w2,w0,w14,w3],[w346,w1,w0,w4,w3],[w6,w20,w47,w1,w0,w4],[w6,w20,w2,w99,w0,w4],[w151,w1,w83,w0,w4,w3],[w2,w1,w0,w700,w4,w3],[w209,w45,w2,w1,w0,w4],[w1,w0,w682,w4,w3],[w44,w1,w0,w191,w4,w3],[w176,w44,w1,w0,w4,w3],[w44,w1,w34,w4,w3],[w553,w44,w1,w0,w4,w3],[w6,w44,w23,w1,w0,w3],[w44,w1,w0,w7,w4,w11],[w44,w1,w0,w75,w4,w3],[w44,w17,w1,w0,w4,w3],[w44,w17,w1,w0,w3],[w32,w44,w1,w0,w7,w4],[w6,w32,w44,w1,w0,w4],[w44,w1,w0,w14,w3],[w1,w0,w7,w4,w409,w3],[w467,w1,w0,w7,w4,w3],[w44,w1,w60,w4,w3],[w6,w2,w1,w0,w746,w3],[w2,w1,w34,w4,w3,w61],[w6,w2,w23,w1,w0,w61],[w2,w1,w0,w75,w4,w61],[w2,w17,w1,w0,w4,w61],[w2,w17,w1,w0,w61],[w2,w357,w1,w0,w4,w61],[w182,w85,w1,w0,w4,w3],[w6,w15,w2,w23,w0,w11],[w15,w81,w1,w4,w3],[w6,w46,w15,w2,w1,w4],[w2,w1,w0,w4,w231,w11],[w177,w2,w1,w0,w4,w11],[w2,w1,w0,w4,w749,w3],[w15,w1,w0,w4,w293,w3],[w344,w1,w0,w4,w3],[w6,w15,w48,w1,w0,w4],[w6,w15,w2,w1,w74,w4],[w150,w17,w1,w0,w4,w3],[w2,w1,w0,w389,w4,w3],[w150,w17,w1,w0,w3],[w2,w17,w1,w0,w389,w3],[w15,w113,w2,w17,w1,w3],[w177,w32,w2,w1,w0,w4],[w2,w1,w0,w14,w748,w3],[w15,w1,w0,w14,w88,w3],[w1,w0,w4,w231,w409,w3],[w462,w1,w0,w4,w231,w3],[w1,w643,w0,w4,w3],[w582,w2,w1,w0,w4,w3],[w21,w1,w86,w0,w4,w3],[w1,w58,w86,w0,w4,w3],[w204,w12,w2,w1,w34,w3],[w451,w2,w1,w34,w4,w3],[w2,w1,w34,w4,w3,w784],[w71,w21,w2,w1,w4,w3],[w71,w2,w1,w4,w297,w11],[w6,w331,w2,w1,w0],[w2,w23,w1,w0,w24,w9],[w2,w23,w1,w0,w24,w299],[w337,w2,w23,w1,w0,w24],[w554,w2,w1,w0,w24],[w12,w148,w2,w1,w0,w3],[w2,w1,w651,w0,w4,w3],[w2,w23,w188,w0,w4,w3],[w6,w77,w2,w23,w1,w0],[w6,w148,w2,w1,w0,w9],[w39,w148,w2,w1,w0,w3],[w54,w23,w1,w0,w4,w3],[w6,w21,w2,w23,w1,w0],[w471,w2,w1,w0,w3],[w80,w48,w1,w0,w4],[w590,w2,w1,w0,w4,w3],[w80,w47,w1,w0,w4],[w32,w1,w0,w280,w4,w3],[w48,w1,w157,w0,w4,w3],[w2,w1,w0,w383,w4,w3],[w2,w1,w157,w74,w4,w3],[w2,w17,w1,w157,w0,w3],[w1,w0,w4,w195,w43],[w6,w97,w2,w1,w0,w43],[w97,w2,w1,w0,w43],[w48,w1,w0,w4,w43],[w2,w1,w0,w74,w4,w43],[w2,w17,w1,w0,w43],[w21,w2,w1,w0,w4,w43],[w2,w1,w0,w14,w43],[w47,w1,w0,w4,w43],[w1,w0,w4,w68,w43],[w511,w2,w1,w0,w4,w43],[w2,w1,w0,w691,w4,w43],[w269,w1,w0,w4,w43],[w6,w10,w1,w0,w195],[w1,w0,w4,w101,w195,w426],[w6,w97,w2,w1,w0,w11],[w6,w10,w2,w52,w0,w11],[w6,w10,w48,w1,w0],[w6,w10,w2,w1,w0,w74],[w146,w10,w2,w1,w0,w3],[w146,w10,w2,w0,w30,w3],[w2,w1,w0,w291,w3,w24],[w2,w1,w0,w291,w24],[w6,w2,w1,w0,w109,w9],[w2,w1,w0,w14,w109,w3],[w1,w0,w4,w109,w410,w3],[w307,w1,w0,w4,w109,w3],[w6,w2,w1,w0,w109,w3],[w6,w2,w1,w0,w109],[w575,w2,w1,w0,w4,w3],[w6,w10,w77,w2,w1,w0],[w10,w54,w1,w0,w4,w3],[w6,w10,w21,w2,w1,w0],[w6,w97,w2,w1,w0,w9],[w6,w10,w2,w1,w60,w9],[w6,w10,w2,w47,w1,w0],[w6,w10,w47,w1,w0],[w97,w2,w84,w1,w0,w3],[w2,w1,w0,w683,w4,w3],[w258,w2,w616,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5_4 : LevelN true s11_T 5 s11_d_5_4 := levelStep_fast (nl := 155) (nx := s11_x_4) (decHints s11_P 276 [4908752203452453708,1590020786116507158,450906288633024049,7565407118373380630,12325778969716634114,17510934347839963659,1009762734350318456,16360220714332786163,1588474302629097649,7534305792299814754,1022795519776831631,17787930660149195323,1080929037446150925,17456517380245299560,19070888188965506,10590547908118922274,5735601424365189167,3522432706433479927,99380141973434454,765630689045823711,11700598904702722592,2450029737313286690,16068862096442335755,7196767881169643456,15809237282041757915,1005394003415274511,4562698649557274508,12732304538692768254,61506980029360]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_5 : List (List Nat) := [[w487,w2,w1,w0,w4,w11],[w2,w1,w0,w278,w7,w4],[w6,w2,w1,w0,w278,w4],[w128,w2,w1,w25,w0,w7],[w12,w128,w2,w1,w0,w7],[w81,w1,w25,w0,w4,w3],[w172,w46,w1,w0,w4,w3],[w46,w2,w1,w25,w0,w7],[w46,w2,w1,w0,w4,w24],[w2,w1,w0,w75,w24],[w12,w81,w1,w0,w4,w3],[w12,w46,w2,w1,w0,w7],[w513,w2,w1,w4,w3],[w171,w2,w1,w0,w4,w11],[w2,w1,w0,w734,w4,w3],[w182,w1,w0,w7,w4,w11],[w182,w1,w0,w75,w4,w3],[w2,w1,w0,w730,w4,w11],[w81,w1,w0,w4,w403,w3],[w81,w1,w276,w0,w4,w3],[w6,w46,w81,w1,w0,w4],[w81,w1,w0,w7,w4],[w6,w81,w1,w0,w4],[w264,w1,w276,w0,w4,w3],[w6,w46,w264,w1,w0,w4],[w305,w46,w2,w1,w0,w4],[w2,w603,w1,w0,w4,w3],[w46,w569,w2,w1,w4,w3],[w518,w2,w1,w0,w4,w3],[w46,w2,w1,w0,w4,w295],[w514,w2,w1,w0,w4,w3],[w6,w46,w2,w52,w0,w4],[w6,w46,w2,w65,w0,w4],[w2,w65,w59,w0,w4,w11],[w6,w515,w2,w1,w0,w4],[w486,w2,w1,w0,w3],[w2,w267,w0,w30,w4,w3],[w2,w1,w59,w95,w4,w3],[w21,w259,w2,w0,w4,w3],[w41,w21,w149,w0,w4,w3],[w2,w357,w58,w0,w4,w3],[w41,w2,w115,w58,w0,w3],[w41,w205,w2,w58,w0,w3],[w2,w1,w671,w0,w4,w3],[w6,w208,w2,w1,w0,w4],[w6,w347,w48,w1,w0,w4],[w6,w208,w48,w1,w0,w4],[w48,w1,w667,w0,w4,w3],[w90,w48,w1,w0,w4],[w48,w1,w0,w4,w24],[w139,w2,w1,w74,w4,w3],[w2,w1,w0,w681,w4,w3],[w2,w1,w0,w74,w4,w295],[w2,w1,w0,w74,w4,w24],[w2,w1,w371,w0,w4,w3],[w2,w17,w1,w0,w4,w238],[w2,w1,w362,w0,w4,w3],[w2,w17,w156,w0,w4,w3],[w2,w17,w1,w373,w0,w3],[w2,w17,w1,w0,w295],[w138,w2,w17,w1,w0,w3],[w2,w217,w17,w1,w0,w3],[w2,w17,w1,w0,w24],[w93,w17,w1,w141,w0,w3],[w106,w17,w1,w141,w0,w3],[w2,w17,w1,w653,w0,w3],[w2,w17,w1,w649,w0,w3],[w2,w17,w356,w1,w0,w3],[w2,w17,w1,w228,w3],[w139,w2,w17,w1,w0,w3],[w139,w2,w17,w1,w3],[w2,w17,w1,w371,w0,w3],[w2,w17,w1,w0,w238],[w2,w17,w1,w655,w0,w3],[w2,w17,w1,w362,w0,w3],[w2,w17,w156,w0,w3],[w2,w352,w17,w0,w3],[w571,w2,w17,w1,w0,w3],[w2,w609,w17,w1,w0,w3],[w113,w2,w17,w1,w0,w24],[w21,w1,w0,w96,w4,w3],[w450,w2,w0,w30,w4,w3],[w2,w595,w0,w30,w4,w3],[w63,w21,w2,w0,w4,w3],[w63,w2,w0,w4,w197,w9],[w63,w2,w0,w383,w4,w3],[w54,w1,w25,w0,w4,w3],[w21,w2,w1,w25,w0,w7],[w90,w47,w1,w0,w4],[w21,w2,w220,w0,w4,w3],[w2,w220,w1,w0,w14,w3],[w1,w0,w4,w235,w24],[w107,w2,w1,w0,w7,w24],[w21,w2,w1,w0,w4,w24],[w2,w1,w0,w14,w24],[w47,w1,w0,w4,w24],[w2,w1,w99,w0,w4,w24],[w1,w0,w4,w68,w24],[w544,w2,w1,w0,w4,w24],[w2,w1,w368,w0,w4,w24],[w107,w270,w1,w0,w4,w24],[w270,w1,w0,w4,w24],[w107,w341,w1,w0,w4,w24],[w107,w2,w17,w1,w0,w24],[w1,w0,w4,w121,w235,w299],[w12,w54,w1,w0,w4,w3],[w12,w21,w2,w1,w0,w7],[w2,w1,w228,w4,w3,w237],[w580,w2,w1,w0,w4,w3],[w175,w2,w1,w0,w14],[w502,w175,w2,w1,w0,w4],[w175,w2,w615,w1,w0,w4],[w314,w2,w1,w0,w4,w9],[w2,w1,w0,w7,w14,w89],[w39,w2,w1,w0,w7,w89],[w484,w2,w1,w0,w14,w3],[w39,w2,w1,w0,w733,w3],[w21,w263,w2,w0,w4,w3],[w263,w2,w1,w0,w14,w3],[w77,w2,w1,w0,w7,w14],[w39,w77,w2,w1,w0,w7],[w2,w1,w188,w0,w7,w4],[w6,w2,w1,w188,w0,w4],[w546,w2,w0,w4,w3],[w2,w82,w0,w7,w4,w26],[w82,w1,w0,w4,w88,w3],[w82,w1,w0,w14,w88,w3],[w104,w82,w1,w0,w14,w3],[w105,w2,w82,w0,w14,w3],[w171,w2,w1,w0,w4,w9],[w2,w1,w0,w7,w14,w26],[w39,w2,w1,w0,w7,w26],[w104,w1,w0,w14,w3,w26],[w313,w2,w1,w0,w14,w3],[w2,w1,w0,w163,w4,w3],[w39,w2,w1,w0,w163,w3],[w2,w1,w0,w163,w3],[w21,w154,w0,w4,w3],[w154,w1,w0,w7,w4,w9],[w154,w1,w0,w14,w4,w3],[w154,w1,w0,w14,w3],[w2,w1,w0,w727,w4,w9],[w2,w1,w0,w14,w163,w3],[w133,w104,w1,w0,w14,w3],[w54,w1,w0,w7,w4,w9],[w54,w1,w0,w14,w4,w3],[w54,w1,w0,w14,w3],[w39,w54,w1,w0,w4,w3],[w39,w54,w1,w0,w3],[w21,w2,w1,w0,w7,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5_5 : LevelN true s11_T 5 s11_d_5_5 := levelStep_fast (nl := 155) (nx := s11_x_4) (decHints s11_P 298 [11741409395424353632,5832361757446073727,12733191368949693647,11741412800262615904,5697600973932750095,7139897641094131894,2391888772979029022,13308701031574702862,10322813579811418401,12746105506945471739,12987487539449410369,13352924619125768416,2384127232677977649,18270929910029732080,3036986414741922520,2330122469628055078,6567875491502621726,2334595419207786722,16770999890882052319,1008400996406795872,17942217099964686429,9011130905907036495,231375069503972906,15050903570796984623,7249966327124778824,1604190004872372257,13041781087753647350,8213210473404882907,3401073097559751590,3402031871813203563,11]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_6 : List (List Nat) := [[w39,w21,w2,w1,w0,w7],[w6,w21,w2,w1,w0,w14],[w21,w1,w0,w4,w88,w3],[w105,w21,w2,w0,w4,w3],[w21,w1,w0,w14,w88,w3],[w104,w21,w1,w0,w14,w3],[w105,w21,w2,w0,w14,w3],[w203,w21,w2,w1,w0,w14],[w21,w2,w129,w0,w4,w3],[w39,w21,w2,w129,w0,w3],[w39,w21,w2,w1,w0,w24],[w21,w2,w130,w0,w4,w3],[w54,w1,w0,w4,w232,w3],[w54,w183,w1,w0,w4,w3],[w21,w54,w1,w0,w7,w4],[w6,w21,w54,w1,w0,w4],[w54,w1,w0,w7,w4],[w6,w54,w1,w0,w4],[w149,w183,w1,w0,w4,w3],[w21,w149,w1,w0,w7,w4],[w6,w21,w149,w1,w0,w4],[w6,w21,w2,w1,w0,w232],[w306,w21,w2,w1,w0,w4],[w6,w21,w2,w183,w1,w0],[w21,w2,w1,w59,w4,w3],[w6,w21,w2,w1,w60,w4],[w6,w21,w2,w1,w59,w4],[w2,w130,w1,w0,w14,w3],[w329,w2,w1,w0,w4,w3],[w2,w65,w1,w59,w4,w9],[w6,w329,w2,w1,w0,w4],[w6,w105,w2,w1,w0,w9],[w6,w2,w129,w1,w0,w9],[w39,w1,w0,w88,w3],[w485,w2,w1,w0,w3],[w2,w129,w1,w0,w14,w3],[w203,w105,w2,w1,w0,w9],[w2,w355,w1,w0,w14,w3],[w355,w1,w0,w14,w88,w3],[w542,w1,w0,w14,w88,w3],[w105,w2,w1,w0,w14,w197],[w2,w1,w0,w14,w197],[w2,w129,w1,w0,w24,w9],[w2,w115,w130,w1,w0,w3],[w1,w58,w372,w0,w4,w3],[w115,w1,w58,w372,w0,w3],[w113,w2,w115,w1,w58,w3],[w2,w65,w58,w0,w4,w3],[w2,w631,w1,w0,w4,w3],[w6,w211,w2,w1,w0,w4],[w47,w1,w287,w4,w3],[w6,w345,w47,w1,w0,w4],[w6,w211,w47,w1,w0,w4],[w6,w308,w47,w1,w0],[w2,w1,w0,w692,w4,w3],[w2,w1,w83,w228,w4,w3],[w2,w1,w0,w679,w4,w3],[w2,w1,w0,w695,w4,w3],[w2,w1,w83,w0,w4,w781],[w1,w709,w4,w68,w3],[w535,w1,w4,w68,w3],[w1,w647,w0,w4,w68,w3],[w579,w2,w1,w0,w4,w3],[w253,w2,w65,w0,w4,w3],[w249,w2,w1,w59,w4,w3],[w250,w2,w1,w59,w4,w3],[w255,w2,w65,w0,w4,w3],[w2,w1,w59,w286,w4,w3],[w2,w65,w0,w285,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5_6 : LevelN true s11_T 5 s11_d_5_6 := levelStep_fast (nl := 155) (nx := s11_x_4) (decHints s11_P 135 [16203698529024517919,3402091421250252209,3919253517418110728,4565457036195854735,17820668058642929910,878037846608032081,7163328010597228294,2170987909147402753,15346019449776954214,14754498216388125190,5756990870494781452,12836299237973763518,12949450577430667440,703772060881072]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5 : List (List Nat) := ((s11_d_5_0 ++ (s11_d_5_1 ++ s11_d_5_2)) ++ ((s11_d_5_3 ++ s11_d_5_4) ++ (s11_d_5_5 ++ s11_d_5_6)))
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := (LevelN_append (LevelN_append s11_l_5_0 (LevelN_append s11_l_5_1 s11_l_5_2)) (LevelN_append (LevelN_append s11_l_5_3 s11_l_5_4) (LevelN_append s11_l_5_5 s11_l_5_6)))
def s11_x_5 := toC16 s11_d_5
theorem s11_n_5 : 969 = s11_d_5.length := by decide +kernel
def s11_d_6_0 : List (List Nat) := [[w218,w1,w28,w0,w4,w3],[w29,w28,w0,w4,w3],[w40,w1,w0,w4,w3],[w19,w1,w28,w5,w4,w3],[w15,w19,w1,w28,w4,w3],[w135,w19,w1,w0,w4,w3],[w111,w19,w1,w0,w4,w3],[w19,w1,w28,w0,w7,w4,w3],[w94,w28,w0,w4,w3],[w135,w1,w0,w4,w49,w3],[w1,w86,w0,w4,w3],[w111,w1,w0,w4,w49,w3],[w1,w28,w132,w0,w4,w3],[w2,w1,w28,w0,w8,w4,w3],[w2,w1,w28,w0,w8,w3],[w16,w2,w1,w28,w0,w3],[w2,w1,w363,w28,w0,w4,w3],[w2,w1,w28,w0,w7,w4,w11],[w2,w1,w28,w0,w75,w4,w3],[w2,w1,w28,w0,w167,w3],[w2,w17,w1,w28,w0,w4,w3],[w2,w17,w1,w28,w0,w3],[w6,w32,w2,w1,w28,w0,w4],[w2,w1,w0,w4,w3,w795],[w2,w1,w0,w162,w3],[w246,w2,w1,w0,w3],[w124,w2,w1,w0,w4,w3],[w2,w1,w0,w78,w7,w4,w3],[w92,w2,w1,w0,w78,w4,w3],[w2,w1,w0,w4,w3,w421],[w135,w2,w1,w0,w7,w4,w3],[w135,w2,w1,w0,w4,w3,w73],[w6,w135,w2,w1,w0,w4,w3],[w92,w135,w2,w1,w0,w4,w3],[w44,w1,w0,w4,w3],[w2,w1,w0,w4,w3,w782],[w2,w1,w0,w725,w4,w3],[w12,w2,w1,w275,w0,w3],[w455,w2,w1,w0,w4,w3],[w2,w1,w0,w4,w3,w419],[w2,w1,w0,w4,w419],[w6,w310,w2,w1,w0,w3],[w2,w1,w0,w678,w4,w3],[w2,w1,w25,w0,w4,w3,w110],[w12,w2,w1,w0,w4,w3,w110],[w136,w2,w1,w0,w4,w3],[w2,w1,w0,w7,w4,w110],[w6,w2,w1,w0,w4,w110],[w2,w1,w0,w376,w4,w3],[w111,w2,w1,w25,w0,w4,w3],[w111,w2,w1,w0,w4,w35,w3],[w111,w12,w2,w1,w0,w4,w3],[w111,w62,w2,w1,w0,w4,w3],[w2,w28,w0,w30,w4,w3],[w2,w1,w28,w25,w0,w7,w3],[w92,w2,w1,w28,w25,w0,w3],[w127,w2,w28,w0,w4,w3],[w2,w1,w28,w0,w4,w24],[w2,w1,w28,w0,w4,w121],[w12,w2,w1,w28,w0,w7,w3],[w251,w2,w1,w28,w0,w4,w3],[w21,w2,w28,w0,w4,w3],[w2,w1,w28,w0,w7,w4,w9],[w2,w1,w28,w0,w14,w4,w3],[w2,w1,w28,w0,w14,w3],[w39,w2,w1,w28,w0,w3],[w2,w1,w28,w0,w290,w4,w3],[w2,w1,w28,w83,w0,w4,w3],[w6,w45,w2,w1,w28,w0,w4],[w2,w52,w28,w0,w4,w3],[w2,w1,w0,w4,w3,w783],[w2,w1,w0,w685,w143,w4,w3],[w2,w1,w0,w686,w143,w4,w3],[w2,w1,w0,w4,w3,w429],[w304,w2,w1,w0,w143,w4,w3],[w304,w2,w1,w0,w4,w3],[w2,w1,w0,w143,w7,w4,w3],[w6,w2,w1,w0,w143,w4,w3],[w2,w1,w0,w4,w3,w780],[w218,w1,w0,w4,w3,w13],[w2,w1,w0,w4,w3,w787],[w2,w1,w0,w386,w4,w3],[w2,w1,w386,w4,w3],[w2,w606,w1,w4,w3],[w1,w0,w4,w407,w3,w13],[w452,w2,w1,w0,w4,w3],[w2,w1,w0,w4,w3,w416],[w2,w1,w0,w4,w416],[w2,w1,w25,w0,w4,w3,w145],[w62,w2,w1,w0,w4,w3,w145],[w321,w2,w1,w0,w4,w3],[w2,w1,w0,w7,w4,w145],[w6,w2,w1,w0,w4,w145],[w2,w1,w0,w674,w4,w3],[w31,w1,w18,w5,w4,w3],[w15,w31,w1,w18,w4,w3],[w137,w31,w1,w0,w4,w3],[w117,w31,w1,w0,w4,w3],[w31,w1,w0,w18,w7,w4,w3],[w15,w31,w1,w0,w4,w3,w13],[w42,w31,w1,w0,w4,w3],[w31,w1,w25,w0,w4,w3,w13],[w56,w31,w1,w0,w4,w3],[w31,w1,w0,w7,w4,w13],[w6,w31,w1,w0,w4,w13],[w31,w2,w1,w0,w8,w3],[w31,w2,w17,w1,w0,w3],[w2,w1,w0,w385,w4,w3],[w31,w2,w0,w30,w4,w3],[w31,w2,w1,w25,w0,w7,w3],[w2,w1,w0,w688,w4,w3],[w251,w31,w2,w1,w0,w4,w3],[w2,w348,w1,w0,w4,w3],[w21,w31,w2,w0,w4,w3],[w31,w2,w1,w0,w7,w4,w9],[w31,w2,w1,w0,w14,w4,w3],[w31,w2,w1,w0,w14,w3],[w565,w2,w1,w0,w4,w3],[w31,w2,w1,w0,w290,w4,w3],[w334,w2,w1,w0,w4,w3],[w31,w2,w1,w83,w0,w4,w3],[w6,w45,w31,w2,w1,w0,w4],[w2,w1,w0,w4,w292,w3],[w566,w2,w1,w0,w4,w3],[w31,w2,w52,w0,w4,w3],[w29,w1,w0,w18,w4,w3],[w29,w0,w18,w4,w3],[w19,w1,w18,w5,w4,w3],[w19,w85,w1,w0,w18,w4,w3],[w1,w18,w5,w4,w49,w3],[w137,w1,w0,w4,w49,w3],[w94,w1,w0,w18,w4,w3],[w32,w1,w0,w18,w4,w49,w3],[w1,w0,w96,w4,w3],[w117,w1,w0,w4,w49,w3],[w2,w1,w0,w18,w8,w4,w3],[w2,w1,w0,w18,w8,w3],[w16,w2,w1,w0,w18,w3],[w72,w1,w18,w5,w4,w3],[w2,w18,w5,w4,w33,w3],[w10,w2,w18,w5,w4,w3],[w2,w1,w18,w8,w5,w4,w3],[w2,w1,w18,w8,w5,w3],[w16,w2,w1,w18,w5,w4,w3],[w16,w2,w1,w18,w5,w3],[w2,w1,w18,w55,w5,w4,w3],[w22,w2,w1,w18,w5,w4,w3],[w2,w1,w18,w5,w7,w4,w3],[w2,w1,w18,w5,w4,w3,w73],[w6,w2,w1,w18,w5,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6_0 : LevelN true s11_T 6 s11_d_6_0 := levelStep_fast (nl := 969) (nx := s11_x_5) (decHints s11_P 2357 [1014767955598201057,16246420577473086483,1080320632458387008,3594207983666680292,1238792612477158113,1517173288619553555,1382940304647001358,14042594269405997905,16244819288812622172,3849808152499588594,1015401286092069809,1661284985750991332,14979347796097175058,16244801756923534880,1517173493786808689,1027124510279030037,2306407403554685975,3582669639922763841,14060321814336261166,1027715993458066212,16086031994054521907,13911813871113813264,3678951905501976352,878800070306181348,2576379026583155778,1027908414194635332,14061895258961330403,423692700418629920,2177457929336338366,2162259989027106786,1689164328711619047,15867061105136244049,3609386850043002311,3107205578171230751,72304988472610320,1161970983301743409,1668371594201919809,3562679834827161620,6129966513713587777,16154747618183175681,13691808265352320345,1013327568776990737,2181763260267504418,2541156219260911842,5149831076517474574,135390554952375812,476820678004302174,5071652277402485879,217072337311707140,85975083641806371,8143230472123498243,3459558332208185542,144153877996909431,4553992406564745233,8001502228144677688,12731879262840212410,7395187377839338419,72076023306435340,4340456889788069515,1373059127497942573,10760985612747582,17397968423211791106,13769492179759149553,7426999495429246735,3544670749256057100,157680069203144772,13993603436347793411,4859930518655220,18154854743048143873,16452886682850444612,7061715121969909856,5819852832199730222,2360099647470784596,2310754330037247782,16384398020846879312,4592382164986960736,2455325764339088315,3682925124981580288,4910667564485575472,3473457348959158336,1375603400240411139,4833224565025022257,2531835607272145716,306547242331398499,16362442860992280100,3618082657800449745,9025895248459523,2505113155086523954,10812564578342481616,2316049788593365286,3679846499964567056,3553710509802599256,1170390614573572145,792091346342912272,135422457218468322,6132620529280082398,16216945633970427319,4631503478871627632,135390554952375812,1701799776649077086,2314899957259567387,2535845509033587472,1364790859145478656,17447244782849716407,1688850841139598547,2469210650188210502,2166249087039836918,7134264923793723408,3680302934977958160,2162538396106240225,3895072078326477105,3536228892687413473,3238144702182006355,13921492654903506225,798001020244537655,1092113089180073355,16379895186056935228,840568883518862768,3071649230843743067,13551114735283473163,1203840619947162552,12732281300662839905,4914665574105658976,4910079326611964976,16436876518694073160,12833925291642565169,1948663578541441600,5772260490197867332,1172066271132777808,3473443415495164944,1383240268853171204,3260396897748644627,1153204423503473679,2306407200716751376,2311245348971050609,7381645049091588610,3703680939658188315,18137808656343764838,3681446413916115968,7359556681349661126,373911041142383458,1599094535673090049,1015688370799597141,3463551787988091170,1274966255651043358,3239291175787499954,17343844922298151195,157678905804393271,3463867446891450370,7040889902969389571,1468776224371303454,1215990454751224625,1228929438048080654,3531687500287512947,16164851936972558341,8311920946832152081,3459047126180168533,1225914856912061726,30663257048896259,1546192659100796181,1248923224942634274,72151112938950880,1159114029106464463,17577796668498376455,15997315969905401346,5900301908825735650,2094701692138808311,1009659757134484754,2093663873503802056,231900341713640754,17510843363521257520,5860048714561962509,3680303955868388880,3459116379033056000,17316586947504779488,1004601788614303810,9422989476431519810,17358088959103802241,16393586670121531424,3782757876015252288,17514285659025846979,4468150274084572503,2368673510101824015,3459682884726555455,17343415900150121284,4697679032749972484,9166286705320318035,297145667063]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_1 : List (List Nat) := [[w92,w2,w1,w18,w5,w4,w3],[w2,w1,w0,w382,w18,w4,w3],[w15,w2,w1,w18,w7,w4,w3],[w6,w15,w2,w1,w18,w4,w3],[w2,w1,w0,w4,w3,w791],[w2,w1,w0,w4,w3,w422],[w137,w2,w1,w0,w7,w4,w3],[w137,w2,w1,w0,w4,w3,w73],[w6,w137,w2,w1,w0,w4,w3],[w92,w137,w2,w1,w0,w4,w3],[w2,w1,w18,w34,w4,w3],[w2,w23,w1,w0,w4,w3,w89],[w117,w2,w23,w1,w0,w4,w3],[w2,w23,w1,w0,w18,w3,w73],[w6,w2,w23,w1,w0,w18,w3],[w117,w2,w1,w0,w4,w33,w3],[w2,w1,w380,w18,w4,w3],[w2,w1,w0,w18,w4,w43],[w2,w1,w0,w18,w4,w101],[w10,w2,w1,w0,w279,w3],[w10,w2,w1,w0,w4,w3,w89],[w117,w10,w2,w1,w0,w4,w3],[w6,w10,w2,w1,w0,w18,w3],[w117,w53,w2,w1,w0,w4,w3],[w2,w1,w18,w192,w4,w3],[w213,w2,w1,w0,w18,w4,w3],[w2,w1,w0,w18,w7,w4,w11],[w2,w1,w0,w18,w75,w4,w3],[w2,w1,w95,w18,w4,w3],[w2,w1,w0,w18,w230,w4,w3],[w2,w1,w0,w18,w167,w3],[w2,w17,w1,w0,w18,w4,w3],[w2,w17,w1,w0,w18,w3],[w6,w32,w2,w1,w0,w18,w4],[w2,w1,w0,w18,w7,w4,w9],[w2,w1,w0,w18,w14,w4,w3],[w2,w1,w0,w18,w14,w3],[w39,w2,w1,w0,w18,w3],[w2,w1,w83,w0,w18,w4,w3],[w6,w45,w2,w1,w0,w18,w4],[w2,w1,w0,w723,w4,w3],[w456,w2,w1,w0,w4,w3],[w2,w1,w0,w4,w3,w296],[w2,w1,w0,w4,w296],[w245,w2,w1,w0,w7,w3],[w2,w1,w641,w0,w4,w3],[w257,w2,w1,w0,w4,w3],[w2,w1,w0,w7,w4,w89],[w6,w2,w1,w0,w4,w89],[w2,w1,w0,w395,w3],[w312,w2,w1,w0,w3],[w2,w1,w222,w0,w4,w3],[w2,w1,w60,w18,w4,w3],[w29,w2,w27,w0,w4,w3],[w2,w1,w27,w0,w4,w3,w69],[w2,w155,w1,w27,w0,w4,w3],[w19,w2,w85,w27,w0,w4,w3],[w32,w19,w2,w27,w0,w4,w3],[w2,w27,w0,w4,w3,w69],[w2,w155,w27,w0,w4,w3],[w19,w2,w187,w27,w0,w4,w3],[w254,w19,w2,w27,w0,w4,w3],[w20,w2,w27,w0,w4,w3],[w2,w23,w27,w0,w4,w3],[w53,w2,w27,w0,w4,w3],[w2,w85,w27,w0,w4,w3],[w2,w27,w0,w4,w3,w11],[w41,w2,w27,w0,w4,w3],[w32,w2,w27,w0,w4,w3],[w2,w1,w185,w27,w0,w4,w3],[w2,w1,w187,w27,w0,w4,w3],[w2,w1,w0,w4,w3,w239],[w242,w2,w1,w27,w0,w4,w3],[w242,w2,w1,w0,w4,w3],[w2,w1,w27,w0,w7,w4,w3],[w6,w2,w1,w27,w0,w4,w3],[w2,w185,w27,w0,w4,w3],[w528,w2,w27,w0,w4,w3],[w2,w187,w27,w0,w4,w3],[w2,w27,w0,w4,w3,w239],[w242,w2,w27,w0,w4,w3],[w254,w2,w27,w0,w4,w3],[w2,w27,w0,w4,w3,w9],[w45,w2,w27,w0,w4,w3],[w2,w27,w0,w7,w4,w3],[w6,w2,w27,w0,w4,w3],[w29,w2,w1,w0,w4,w3,w69],[w19,w29,w2,w5,w4,w3],[w32,w19,w29,w2,w0,w4,w3],[w29,w2,w0,w4,w3,w69],[w29,w2,w155,w0,w4,w3],[w19,w178,w29,w2,w0,w4,w3],[w2,w1,w0,w4,w3,w425],[w29,w1,w0,w4,w3,w13],[w29,w2,w0,w5,w4,w3],[w29,w2,w5,w4,w3],[w29,w2,w0,w4,w3,w11],[w32,w29,w2,w0,w4,w3],[w29,w2,w1,w0,w4,w3,w9],[w29,w40,w0,w4,w3],[w29,w2,w0,w4,w3,w425],[w178,w29,w2,w0,w4,w3],[w29,w0,w4,w3,w13],[w29,w2,w0,w4,w3,w9],[w45,w29,w2,w0,w4,w3],[w29,w2,w0,w7,w4,w3],[w6,w29,w2,w0,w4,w3],[w2,w1,w366,w0,w4,w3],[w2,w366,w0,w4,w3],[w584,w2,w0,w4,w3],[w1,w0,w4,w233,w3,w13],[w6,w2,w1,w0,w233,w3],[w453,w2,w1,w0,w4,w3],[w2,w637,w0,w4,w3],[w2,w628,w0,w4,w3],[w2,w1,w0,w4,w3,w417],[w2,w1,w0,w4,w417],[w19,w2,w1,w5,w4,w3,w69],[w147,w19,w2,w1,w0,w4,w3],[w2,w1,w0,w5,w4,w3,w69],[w20,w2,w1,w0,w4,w3,w69],[w2,w23,w1,w0,w4,w3,w69],[w53,w2,w1,w0,w4,w3,w69],[w2,w632,w1,w0,w4,w3,w69],[w147,w2,w1,w0,w4,w3,w69],[w147,w2,w1,w0,w4,w3],[w2,w1,w0,w7,w4,w69],[w6,w2,w1,w0,w4,w69],[w2,w1,w0,w731,w4,w3,w69],[w2,w1,w358,w0,w4,w3],[w2,w358,w0,w4,w3],[w2,w633,w0,w4,w3],[w19,w2,w155,w1,w5,w4,w3],[w19,w1,w5,w4,w3,w13],[w15,w19,w1,w4,w3,w13],[w19,w23,w1,w0,w4,w3,w13],[w53,w19,w1,w0,w4,w3,w13],[w42,w19,w1,w0,w4,w3],[w56,w19,w1,w0,w4,w3],[w19,w1,w0,w7,w4,w13],[w6,w19,w1,w0,w4,w13],[w19,w2,w1,w0,w8,w3],[w19,w1,w5,w78,w4,w3],[w19,w2,w1,w8,w5,w4,w3],[w19,w2,w1,w8,w5,w3],[w16,w19,w2,w1,w5,w3],[w19,w2,w1,w55,w5,w4,w3],[w22,w19,w2,w1,w5,w4,w3],[w19,w2,w1,w5,w7,w4,w3],[w6,w19,w2,w1,w5,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6_1 : LevelN true s11_T 6 s11_d_6_1 := levelStep_fast (nl := 969) (nx := s11_x_5) (decHints s11_P 2591 [1733784856625087501,16259456459551338579,6219770290608734983,383671366472504677,17438835096752550659,9570248677073799,2747201482639638306,1013311084711421936,3468701972392972291,1528254309780890176,1564984386728414995,2099190908381517570,1258119409983234335,5031438242939136,99411248609824259,1153222659627090401,17294106109977539296,18087296109513810124,2162326918087581703,9152176144070606883,2125423136626319868,18105048785279677698,1014842927997908271,2612898132022988307,13525483633600721714,7139100498322465136,4910638158809272337,4845929137510233122,17397408638433100547,17457118888389935072,11172922371487029517,4846785583837646643,5961361169665171683,154584738181610242,6787423876906627872,14458588158417714,3616443501547556355,5937523340752394022,1018691077229839107,8580168742621810704,5899790791861158929,293879546708578590,2181114834825311854,2180270272456578528,112414502080280288,16430444783440289648,2536056559133474305,3995558056281780994,1391928952849707795,2951562212475287347,13816968571009094223,15842301175857264059,13474976501143583547,13174981986407362144,5720168638722717285,8302231119752225746,71494849741600738,136266882249261540,1023745462944216350,76670972809401135,3545202831428616739,3612204737827561521,1648336018112712214,72090678994374422,1204256280337715223,1239355355740877587,600967793533657379,6133567342891976944,3546073887317905713,3554876351766141920,3399662096159858787,601226813866291462,1661283728544330895,1295935063100228878,94882416348368912,18164723816014348558,3465766287369892576,85677111662345270,2553876778678808577,3599223835132436515,12744991301914267126,2527276812733518593,3521848101473317650,1250020678650835715,229122234407215331,1374220428989505537,2316611570311947111,1258494288082244448,3683946698777169414,3441628836378665782,2392275901514190323,2688473283048148771,8443149356134503008,2164490529020174363,17356926706751306755,18173766345661051256,18158848389082582531,1374554522611932928,10333033463432492599,1373534215357203208,1599731417848152160,229739669864265587,6981701165601321742,221579162706567164,16157804900661789454,9079788003411841812,13507979837317389827,16211943755932236987,5707012316812468325,1010528180745733639,432394002701455206,3987826501397907214,1192343331720138225,12717054784579865872,583235397996584464,8302472780650856688,1087079584563465717,5859595781395664900,819667274424482784,16164955081741006673,13051380042011001084,72346001531142512,6116171977703043169,5834432493769529899,1228099618699154705,16252095996802568567,1157452386233487363,9260210143555884849,4474438427995770632,2168851892281544928,441142624975380736,16214089560190137408,135515968134930722,797525331443337222,796578859297399153,4904614819893729524,1592041039327211779,1657885486698844383,2182088929179473774,16246188193813193953,1252300038689261057,1010003169329115403,1085759904801485835,6724244745062779677,8176022002546186417,8599718425903288543,5721441730437373813,1589915120578752699,1375626577107013855,16191274150441389573,437224601997019924,4746899938557311054,13191044287889149966,839060119618630000,1244137413918711819,288481125035016567,16167929720223432772,135809499034628944,135774315203387998,16239419374874780254,1264257631160196609,7668035166778841271,8598794637666645791,7430770061512410624,8579603718255689798,4746869214239867921,16149422142681112606,1153169380454972953,5859497961546716384,136234979718074852,16113318597119567198,17516472140444489664,2391809081912364045,116908438937253463,2604250598640316769,1384701949593982512,3530841899606868785,18120716454133220598,8277725932135128987,6954110208463341063,436292196260383791,7204772064146043730,6188037375477767683,2169011219158392862,13393738371103069664,10020879644176699776,17884785560696402152,9083195640933181652,1418886242303169809,6582911712148107605,1006369941988892433,1006328615810539422,1272532371246539710,16203776515948885899,5994662615955225084,3698358384859090419,11885205831428715957,12230016136134769578,18137612321396865834,4277218134728625677,10020057382029535846,2765885760877521743,11485782822182850034,199003014934410851,148584561344483136,14424044993858633887,16254882500306854018,3328473224821571794,16147705134527344863,4751543218683265842,9476560668933501160,4674790154154547995,4195932144583018500,1004505229140427192,14740026695783815171,1739249206596334733,9303034887845035599,16203743711514194143,7]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_2 : List (List Nat) := [[w2,w1,w186,w0,w4,w3],[w19,w2,w1,w34,w4,w3],[w6,w19,w2,w23,w1,w0,w3],[w19,w2,w1,w274,w0,w4,w3],[w2,w1,w274,w0,w4,w3],[w19,w2,w1,w192,w4,w3],[w213,w19,w2,w1,w0,w4,w3],[w2,w605,w1,w0,w4,w3],[w19,w2,w1,w0,w7,w4,w11],[w19,w2,w1,w0,w75,w4,w3],[w568,w2,w1,w0,w4,w3],[w19,w2,w1,w95,w4,w3],[w19,w2,w1,w0,w230,w4,w3],[w19,w179,w2,w1,w0,w4,w3],[w179,w2,w1,w0,w4,w3],[w19,w2,w17,w1,w0,w4,w3],[w19,w2,w17,w1,w0,w3],[w6,w32,w19,w2,w1,w0,w4],[w21,w19,w2,w1,w0,w4,w3],[w19,w2,w1,w0,w14,w3],[w19,w2,w1,w99,w0,w4,w3],[w2,w1,w0,w4,w122,w3],[w19,w2,w1,w0,w4,w236,w3],[w261,w2,w1,w0,w4,w3],[w19,w2,w1,w52,w0,w4,w3],[w19,w2,w1,w60,w4,w3],[w94,w1,w0,w4,w3,w13],[w42,w1,w0,w4,w49,w3],[w1,w132,w0,w4,w3,w13],[w56,w1,w0,w4,w49,w3],[w1,w0,w7,w4,w49,w13],[w6,w1,w0,w4,w49,w13],[w2,w94,w0,w5,w4,w3],[w256,w2,w0,w5,w4,w3],[w2,w1,w0,w8,w49,w3],[w2,w1,w0,w703,w4,w3],[w494,w2,w1,w0,w4,w3],[w103,w2,w1,w0,w5,w4,w3],[w2,w1,w0,w229,w4,w3],[w2,w1,w229,w4,w3],[w212,w2,w1,w4,w3],[w2,w1,w0,w4,w3,w793],[w2,w94,w0,w4,w3,w11],[w2,w94,w1,w0,w4,w3,w9],[w436,w2,w1,w0,w4,w3],[w256,w2,w0,w4,w3,w11],[w2,w1,w132,w0,w4,w3,w11],[w103,w2,w1,w0,w4,w11],[w2,w1,w0,w4,w756,w3],[w2,w17,w1,w0,w49,w3],[w2,w221,w1,w0,w4,w3],[w32,w2,w1,w132,w0,w4,w3],[w103,w32,w2,w1,w0,w4],[w2,w1,w0,w707,w4,w3],[w2,w1,w0,w4,w3,w797],[w434,w2,w1,w0,w4,w3],[w21,w2,w1,w0,w4,w49,w3],[w2,w1,w0,w14,w49,w3],[w103,w2,w1,w0,w4,w9],[w2,w1,w0,w4,w757,w3],[w2,w1,w99,w0,w4,w49,w3],[w2,w1,w374,w0,w4,w3],[w103,w45,w2,w1,w0,w4],[w103,w2,w1,w360,w0,w4,w3],[w2,w1,w360,w0,w4,w3],[w103,w2,w1,w0,w377,w4,w3],[w2,w1,w0,w377,w4,w3],[w2,w225,w0,w5,w4,w3],[w20,w2,w225,w0,w4,w3],[w506,w2,w1,w0,w4,w3],[w446,w2,w1,w0,w4,w3],[w38,w2,w1,w225,w0,w4,w3],[w2,w1,w0,w694,w4,w3],[w2,w1,w0,w4,w3,w785],[w180,w2,w0,w5,w4,w3],[w180,w2,w1,w0,w4,w3,w9],[w38,w180,w2,w1,w0,w4,w3],[w2,w1,w227,w5,w4,w3],[w15,w2,w1,w227,w4,w3],[w537,w2,w1,w0,w4,w3],[w41,w2,w1,w0,w227,w4,w3],[w448,w2,w1,w0,w4,w3],[w2,w1,w657,w0,w4,w3],[w2,w1,w0,w4,w3,w786],[w216,w2,w1,w5,w4,w3],[w216,w2,w1,w0,w4,w3,w11],[w41,w216,w2,w1,w0,w4,w3],[w2,w36,w1,w0,w4,w3,w198],[w2,w1,w0,w5,w4,w3,w198],[w20,w2,w1,w0,w4,w3,w198],[w15,w2,w1,w0,w4,w3,w198],[w2,w1,w636,w0,w4,w3],[w2,w1,w0,w675,w4,w3],[w241,w2,w36,w1,w0,w4,w3],[w241,w15,w2,w1,w0,w4,w3],[w21,w76,w2,w1,w0,w4,w3],[w76,w2,w1,w58,w0,w4,w3],[w333,w2,w1,w0,w4,w3],[w2,w36,w1,w0,w7,w4,w13],[w6,w2,w36,w1,w0,w4,w13],[w2,w36,w1,w0,w108,w4,w3],[w2,w0,w5,w4,w33,w3,w13],[w10,w2,w0,w5,w4,w3,w13],[w2,w119,w0,w5,w4,w3],[w42,w2,w0,w5,w4,w3],[w12,w2,w1,w5,w4,w3,w13],[w2,w1,w0,w8,w3,w13],[w16,w2,w1,w0,w3,w13],[w22,w2,w1,w0,w4,w13],[w2,w1,w0,w713,w4,w3],[w315,w2,w1,w0,w4,w3],[w2,w1,w0,w5,w7,w4,w13],[w6,w2,w1,w0,w5,w4,w13],[w2,w1,w0,w5,w108,w4,w3],[w2,w1,w0,w384,w4,w3],[w20,w2,w0,w4,w33,w3,w13],[w20,w42,w2,w0,w4,w3],[w20,w2,w1,w0,w7,w4,w13],[w6,w20,w2,w1,w0,w4,w13],[w20,w2,w1,w0,w108,w4,w3],[w2,w1,w273,w0,w4,w3],[w15,w2,w1,w4,w35,w3,w13],[w15,w2,w1,w0,w7,w4,w13],[w6,w15,w2,w1,w0,w4,w13],[w15,w2,w1,w0,w108,w4,w3],[w2,w1,w34,w4,w3,w13],[w71,w2,w1,w4,w3,w13],[w214,w2,w1,w0,w4,w3],[w12,w2,w23,w1,w0,w3,w13],[w56,w2,w23,w1,w0,w4,w3],[w6,w2,w23,w1,w0,w13],[w80,w2,w1,w0,w4,w13],[w2,w1,w0,w4,w294,w3],[w2,w1,w0,w4,w43,w13],[w2,w1,w0,w4,w165,w3],[w10,w2,w1,w25,w0,w3,w13],[w10,w56,w2,w1,w0,w4,w3],[w6,w10,w2,w1,w0,w3,w13],[w6,w10,w2,w1,w0,w13],[w2,w119,w0,w4,w3,w11],[w42,w2,w0,w4,w3,w11],[w2,w1,w158,w0,w4,w3,w11],[w41,w42,w2,w0,w4,w3],[w41,w2,w1,w158,w0,w4,w3],[w41,w56,w2,w1,w0,w4,w3],[w6,w2,w119,w1,w0,w4,w13],[w2,w1,w0,w287,w4,w3],[w2,w119,w1,w0,w4,w3,w9],[w38,w2,w119,w1,w0,w4,w3],[w6,w42,w2,w1,w0,w4,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6_2 : LevelN true s11_T 6 s11_d_6_2 := levelStep_fast (nl := 969) (nx := s11_x_5) (decHints s11_P 2445 [17298328236472529377,72372059967163917,1188684154853024334,11470106405034905856,584906655486841345,9364167741328453787,16213241443847711218,2310629595931881218,4912890705640169984,4649966718627668258,4481493332519046914,9063274987389158,2261007539337433346,291341975548075843,1216081719322013919,1252109556652183809,3522208826597445942,2323877958588044817,3679462065263555138,2368964817324153271,13380725625772311042,17338592456557572537,586666724965789453,17074312355792155187,1953393408109402355,11182916279141513650,1953417706769276827,17304031873972433119,591608583072187368,3456776612918276099,3604570819245575691,50393255486971907,527134356605699,13526308254100878096,283972635953335801,217353521922584881,16146303064731226891,17356624886595903337,9345848964679746308,9286541238805399984,3319637148863497728,1761154986591395317,12970894078621324826,2159320064744036528,6925962698849085264,134950859467960599,12746778000291374422,2844146438656980405,7302375818152871794,13520002513670354262,14559616133551071883,2745443349437229606,2748803695586470074,1693635402754036262,7052777759822643585,4630058195222806,2387225562514132483,2315659603649495584,2887513320095760416,2342681134267287560,16158916708854538720,3892005093991653427,16213257888947248627,229739519016964353,5625003498663976450,649045299655737600,289420055772443712,134845334456173566,4472602324709150227,16213524100376694800,9683061224590369121,17379675835963867204,1306338569091461149,2612725638091714627,2382408889614213122,81650152246358103,8026610840631734288,3467807336172773916,4909241357257802288,16081864861308288527,2455044614889164289,1018977830383337284,1298163563305632832,134826685734461696,9515586428463031342,16163754427438653474,1302123459242893369,1234571101291283219,222646844887413043,127888572756860400,865217940588466704,7928024332010381360,127805058901997175,3544726695420498016,50396215820575456,2391725828655149616,16154747360956784929,153704987337629711,3544649576409543694,4621309163307484017,3530935495801438496,16155259668719169841,9060200346038550,1662148371849219586,3539267736147530510,2449996886925447936,81646946367480374,86185090933071923,1013327568810663683,3611891308664262672,1161944247399211302,2901512298509111342,16070010129052013122,519043507591120401,3459082350493897488,1432197667986145842,153178463300423169,63910913549406209,1382894740363407665,3828919652218700320,2752330507265196353,16151843615496294738,2162261086425964612,36055219709018632,1592711188463092482,2172726335573985906,2455024885165056563,2527384922008782641,16068881953935458382,3562974209148725521,77145035046596431,1157708778774397409,12254821505868083982,11609706349620605195,797663960556908555,1179710786450349829,7370215630005403710,3683385049982440241,17514810677208633144,7637843144178131229,16103168991324064600,3325941451496096289,16898880398394799156,5235450684365212161,1306437631504220995,3523746091371336035,1153204221391680355,3522431876664918544,16226718156963585585,9940484207310418480,1287778507970195679,4304212273736612351,16203743711447883250,9844704024564463271,7070074317964247827,581395627180431906,4259862089335767297,1238780314073375199,3539267538567499287,12302605056710139672,11964131127028071346,8800560597989203446,17659602196601364250,6174968606206480444,9063297216353205,12373657130093252866,17738172660092451771,12331086805773802393,2455057811690871555,2309822706719662817,2441268847173766672,1314505871100862753,5625559022833766657,3324183337385976031,1360682965039963934,8214868214621942239,12745754165198583093,12890041976714674352,7354995975598097347,2496800046939378209,16077886584231180860,3472311740503292689,2168026790127206914,16299404394625896982,1899162314390635008,16267316253738285840,11538260741287255538,63331960790924046,8295050701423369986,16077889922255516976,16116467575968245809,17559792381719521841,13861835955003609885,1301003944832659683,1378404002820278374,7183491489550709505,7138540845011046417,2157507003618320865,7123047722840633779,2464325808072754913,3593611997090021440,17366726189340553580,16719356919669533]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_3 : List (List Nat) := [[w42,w48,w1,w0,w4,w3],[w2,w1,w0,w226,w4,w3],[w42,w2,w1,w0,w4,w406,w3],[w42,w2,w354,w1,w0,w4,w3],[w42,w2,w1,w25,w0,w4,w3],[w12,w42,w2,w1,w0,w4,w3],[w38,w42,w2,w1,w0,w4,w3],[w42,w2,w1,w0,w7,w4],[w42,w2,w1,w0,w4,w3,w73],[w6,w42,w2,w1,w0,w4,w3],[w6,w42,w2,w1,w0,w4],[w2,w1,w0,w30,w4,w3,w13],[w2,w0,w30,w4,w3,w13],[w63,w2,w0,w4,w3,w13],[w324,w2,w1,w0,w4,w3],[w2,w1,w25,w0,w7,w13],[w170,w2,w1,w25,w0,w3,w13],[w127,w2,w1,w0,w4,w3,w13],[w90,w2,w1,w0,w4,w13],[w2,w1,w0,w4,w770,w3],[w2,w1,w271,w0,w4,w3,w13],[w2,w1,w0,w4,w24,w13],[w2,w1,w0,w4,w740,w3],[w12,w2,w1,w0,w7,w13],[w12,w2,w1,w0,w108,w3,w13],[w12,w2,w1,w0,w108,w3],[w2,w1,w223,w0,w4,w3,w13],[w21,w2,w1,w0,w4,w3,w13],[w2,w1,w158,w4,w3,w9],[w56,w2,w1,w4,w3,w9],[w2,w1,w0,w14,w3,w13],[w39,w2,w1,w0,w3,w13],[w2,w1,w58,w0,w4,w3,w13],[w38,w56,w2,w1,w4,w3],[w6,w2,w1,w158,w0,w4,w13],[w2,w1,w0,w715,w4,w3],[w2,w1,w131,w0,w4,w3,w13],[w6,w56,w2,w1,w0,w4,w13],[w56,w47,w1,w0,w4,w3],[w2,w1,w131,w0,w4,w3],[w56,w2,w1,w0,w4,w744,w3],[w56,w2,w1,w663,w0,w4,w3],[w56,w2,w1,w0,w7,w4],[w56,w2,w1,w0,w4,w3,w73],[w6,w56,w2,w1,w0,w4,w3],[w6,w56,w2,w1,w0,w4],[w2,w1,w52,w0,w4,w3,w13],[w6,w170,w2,w1,w0,w3],[w6,w84,w1,w0,w4,w13],[w6,w2,w1,w52,w0,w4,w13],[w6,w2,w65,w1,w0,w4,w13],[w6,w2,w1,w0,w60,w4,w13],[w6,w2,w1,w59,w0,w4,w13],[w6,w2,w1,w0,w108,w13],[w6,w170,w2,w1,w0,w13],[w2,w1,w0,w4,w411,w3,w13],[w2,w1,w0,w4,w411,w3],[w2,w1,w0,w4,w772,w3],[w2,w1,w640,w0,w4,w3,w13],[w2,w116,w0,w5,w4,w3],[w20,w2,w116,w0,w4,w3],[w2,w1,w0,w392,w4,w3],[w319,w2,w1,w0,w4,w3],[w12,w2,w1,w116,w0,w4,w3],[w6,w2,w1,w116,w0,w4],[w2,w1,w0,w693,w4,w3],[w342,w2,w0,w5,w4,w3],[w327,w2,w1,w0,w4,w3],[w10,w2,w1,w0,w160,w4,w3],[w479,w2,w1,w0,w160,w4,w3],[w6,w2,w1,w0,w160,w4],[w2,w1,w656,w0,w4,w3],[w2,w1,w659,w0,w4,w3],[w2,w1,w0,w696,w4,w3],[w118,w2,w36,w1,w0,w4,w3],[w118,w2,w1,w0,w5,w4,w3],[w20,w118,w2,w1,w0,w4,w3],[w15,w118,w2,w1,w0,w4,w3],[w10,w118,w2,w1,w0,w3],[w118,w2,w1,w0,w35,w3],[w2,w1,w364,w0,w4,w3],[w6,w51,w2,w36,w1,w0,w4],[w588,w2,w1,w0,w4,w3],[w51,w2,w0,w5,w4,w33,w3],[w10,w51,w2,w0,w5,w4,w3],[w12,w51,w2,w1,w5,w4,w3],[w16,w51,w2,w1,w0,w3],[w22,w51,w2,w1,w0,w4],[w6,w51,w2,w1,w0,w5,w4],[w339,w2,w1,w0,w4,w3],[w20,w51,w2,w0,w4,w33,w3],[w6,w20,w51,w2,w1,w0,w4],[w262,w2,w1,w0,w4,w3],[w15,w51,w2,w1,w4,w35,w3],[w6,w15,w51,w2,w1,w0,w4],[w265,w2,w1,w0,w4,w3],[w80,w51,w2,w1,w0,w4],[w338,w2,w1,w0,w4,w3],[w51,w2,w1,w0,w4,w43],[w6,w10,w51,w2,w1,w0],[w591,w2,w1,w0,w4,w3],[w127,w51,w2,w1,w0,w4,w3],[w90,w51,w2,w1,w0,w4],[w576,w2,w1,w0,w4,w3],[w51,w2,w1,w271,w0,w4,w3],[w51,w2,w1,w0,w4,w24],[w2,w1,w370,w0,w7,w4,w3],[w2,w1,w0,w4,w3,w70],[w2,w1,w0,w4,w3,w61],[w1,w654,w0,w4,w3],[w63,w2,w0,w4,w3],[w71,w2,w1,w4,w3],[w454,w2,w1,w0,w4,w3],[w2,w1,w0,w4,w3,w418],[w2,w1,w0,w4,w418],[w2,w1,w0,w7,w4,w199],[w6,w2,w1,w0,w4,w199],[w2,w1,w0,w4,w3,w199],[w613,w36,w1,w0,w4,w3],[w64,w2,w1,w0,w4,w3],[w2,w36,w1,w0,w8,w3],[w22,w2,w36,w1,w0,w4,w3],[w64,w2,w1,w5,w4,w3],[w64,w2,w1,w4,w3],[w2,w36,w1,w8,w5,w3],[w22,w2,w36,w1,w5,w4,w3],[w64,w2,w0,w5,w4,w3],[w64,w2,w0,w4,w3],[w2,w36,w0,w8,w5,w3],[w2,w36,w0,w55,w5,w4,w3],[w22,w2,w36,w0,w5,w4,w3],[w561,w2,w1,w0,w4,w3],[w48,w36,w1,w0,w4,w3],[w2,w1,w0,w684,w4,w3],[w2,w36,w17,w1,w0,w3],[w562,w2,w1,w0,w4,w3],[w2,w36,w1,w0,w14,w3],[w47,w36,w1,w0,w4,w3],[w2,w1,w648,w0,w4,w3],[w2,w36,w1,w0,w4,w68,w3],[w36,w1,w0,w4,w68,w3],[w2,w1,w0,w4,w759,w3],[w2,w84,w36,w1,w0,w4,w3],[w6,w2,w351,w1,w0,w4,w3],[w2,w351,w1,w0,w4,w3],[w10,w2,w0,w5,w78,w4,w3],[w12,w2,w1,w5,w78,w4,w3],[w2,w1,w0,w8,w78,w4,w3],[w2,w1,w0,w8,w78,w3],[w16,w2,w1,w0,w78,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6_3 : LevelN true s11_T 6 s11_d_6_3 := levelStep_fast (nl := 969) (nx := s11_x_5) (decHints s11_P 2347 [3522204288378200849,2158268818520486679,2159536576387998707,3539831567074472708,255337514896842517,2315643180192723378,4746515023855202675,17322002988527648821,13277138451061306397,17335513842714615843,12745815119105139741,47915703628514224,13610123518598134539,2440934634003411891,13349196391595094969,1315382181649982163,4746587554179056151,12746017205380166363,3755431026686293608,3281829501798838496,14565168316130309023,3761818467376780227,14131716073022797346,3071211966730228194,17590483880660255199,16223459085312331299,1225543020608233761,2320199551850258434,4478076111247442432,1098356821433520091,3295988288273522169,1456988434882589226,11991513510356066662,1374163080958829346,5769392735647828611,1541733363055473777,16088629122572625429,2158955016642431041,13048340997235286021,1536378537127552344,25508807790756627,10020130638833254737,15131452217143834042,12066967138216788447,16286456555403093872,8142546896337116657,6152868190313541691,3603779321686548512,3907777794853253123,17357543538881053523,2171582770221142813,7668117652520985120,7363438391520536102,1671233639097956117,13071222952558941109,5850460918129008739,5997529127422340064,16380501395987648529,8318679727839861539,217020761653338939,16364796944915828279,145012611611827697,3827481691782451232,3603510081585546075,2674561694763268951,4268005328135338811,13093006134634328623,2306445351495512291,16719183861645629,16337357076404916703,14989783442749519280,3593606813387017459,8076682800755056114,171715146908069921,3325445880148796960,5899551967543964127,7643745626528040484,12683942362732128806,13131157472482847239,7359926582246564451,7667978959373469290,79395956756559394,2522864486318092322,1384578718102519840,2450804846512710419,8323515370047828384,16082654299112473347,17632210617603601745,1302405668477691165,1744953399035429138,1239053054212192019,3995564034325419571,1234549398984327443,12695668880730796850,12691800286996798960,16097305368893734439,16106312567765215057,1225268137070438737,77233141301162820,2901459556679813136,229687117683417666,3682590996677271586,18181558374839213995,167448052911756573,16106312567147603890,1391614682822814545,7139014788333450515,3675555372634407681,8083978928151072288,2306441155924013363,2157842160251699760,1593695523399917557,2746615278130603809,8260553751986349856,17428969101667762727,2159607558993282589,1382059797060913974,16071957292219761184,4915994973566049,1045225517489328385,28743374288580683,6133323658622427615,3794298769112837300,1253877016927875139,2159583632298305058,1736737298886811493,16221968070502060078,11969987912158720385,51599941745336799,2311244910081827295,16549414782929732098,16084076039153515184,1306333545247419489,16078431216684106544,1235721476064015713,76739315138519266,1009107583257215457,3319682964704326113,2441267666021064176,2157799961383807502,1382894738383172325,4675316960182010400,2531973939578946339,144713404828176608,16310389824691392800,17461199176106911664,5917732119324566813,13484112735803449873,4913480189332176402,3544670806059581954,1576292948882889696,16149369366119047198,1288062550446972437,1258494275148177438,1288104279118053666,2167885215371878622,13524503993369105888,4835678949089552,1010495312493952518,1374475379065882593,1375199535807206162,3901489536934354455,5620774969594093074,4828756209041420593,144975023429214687,14355516723577347,4468100683789307441,292560112334012897,2157526617775344452,8205334221770907927,16213026897022487346,4907576820740669506,2158033734293468227,1374407195710664967,17501066345871048965,2158652929999066909,17548027404164076407,9488527053035706141,3779046959642346269,17534516601006588928,1161391124588226333,16213257863169257473,3540164872391300161,73150006270439713,4683763404245172449,2526029297139069710,1384666756680991299,2157280305159942926,2319389202387622839,2473357880593812995,2400754343463498323,9440397660425019425,2573649624726614200,16160906750378160742,2162625743073448464,4674817639936258353,12811851563751563088,2159493003086339580,2890732075949446408,2193779904103936704,16369520455719158239,1026382968185691009,3648821824385548767,6349501720399479263,3300281676216]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_4 : List (List Nat) := [[w16,w2,w1,w0,w78,w3],[w2,w1,w0,w55,w78,w4,w3],[w2,w1,w0,w5,w162,w4,w3],[w2,w1,w0,w5,w162,w3],[w246,w2,w1,w0,w5,w3],[w124,w2,w1,w0,w5,w4,w3],[w10,w72,w2,w0,w5,w4,w3],[w12,w72,w2,w1,w5,w4,w3],[w72,w2,w1,w0,w8,w4,w3],[w72,w2,w1,w0,w8,w3],[w16,w72,w2,w1,w0,w4,w3],[w16,w72,w2,w1,w0,w3],[w72,w2,w1,w0,w55,w4,w3],[w2,w1,w0,w4,w3,w424],[w72,w2,w1,w0,w7,w4,w3],[w92,w72,w2,w1,w0,w4,w3],[w40,w1,w0,w5,w4,w3],[w2,w1,w0,w5,w4,w3,w70],[w20,w15,w2,w5,w4,w3],[w38,w20,w2,w1,w5,w4,w3],[w20,w2,w1,w0,w8,w3],[w22,w20,w2,w1,w0,w4,w3],[w40,w1,w5,w4,w3],[w20,w2,w1,w8,w5,w3],[w22,w20,w2,w1,w5,w4,w3],[w44,w1,w0,w5,w4,w3],[w2,w1,w0,w5,w4,w3,w61],[w15,w2,w85,w0,w5,w4,w3],[w41,w15,w2,w0,w5,w4,w3],[w15,w2,w1,w0,w8,w3],[w22,w15,w2,w1,w0,w4,w3],[w15,w2,w0,w8,w5,w3],[w15,w2,w0,w55,w5,w4,w3],[w22,w15,w2,w0,w5,w4,w3],[w1,w86,w0,w5,w4,w3],[w2,w1,w34,w5,w4,w3],[w71,w2,w1,w5,w4,w3],[w2,w1,w0,w5,w4,w3,w300],[w2,w23,w1,w25,w0,w5,w3],[w2,w23,w1,w0,w8,w5,w3],[w2,w23,w1,w0,w4,w3,w26],[w22,w2,w23,w1,w0,w4,w3],[w6,w2,w23,w1,w0,w5,w3],[w2,w1,w277,w5,w4,w3],[w252,w2,w1,w5,w4,w3],[w2,w1,w0,w8,w33,w3],[w2,w1,w0,w30,w4,w3],[w22,w2,w1,w0,w4,w33,w3],[w80,w2,w1,w0,w5,w4,w3],[w2,w0,w8,w5,w33,w3],[w2,w0,w30,w5,w4,w3],[w2,w0,w30,w4,w3],[w2,w0,w55,w5,w4,w33,w3],[w22,w2,w0,w5,w4,w33,w3],[w2,w1,w0,w57,w5,w4,w3],[w2,w1,w0,w57,w4,w3],[w2,w1,w0,w5,w4,w3,w43],[w2,w1,w0,w5,w4,w43],[w2,w1,w0,w5,w4,w101],[w10,w2,w0,w5,w4,w3,w11],[w10,w32,w2,w0,w5,w4,w3],[w10,w2,w1,w0,w8,w5,w3],[w10,w2,w1,w0,w8,w3],[w10,w2,w1,w0,w4,w3,w26],[w22,w10,w2,w1,w0,w4,w3],[w6,w10,w2,w1,w0,w5,w3],[w2,w0,w57,w5,w4,w3],[w10,w12,w2,w5,w3],[w10,w2,w0,w8,w5,w3],[w10,w2,w0,w8,w3],[w10,w2,w0,w55,w5,w4,w3],[w10,w2,w0,w5,w4,w3,w26],[w22,w10,w2,w0,w5,w4,w3],[w10,w98,w2,w0,w5,w4,w3],[w6,w10,w2,w0,w5,w3],[w22,w53,w2,w1,w0,w4,w3],[w176,w2,w1,w0,w5,w4,w3],[w176,w2,w1,w0,w4,w3],[w2,w85,w1,w0,w8,w5,w3],[w2,w1,w159,w5,w4,w3],[w46,w2,w1,w5,w4,w3],[w2,w1,w0,w8,w3,w11],[w16,w2,w1,w0,w3,w11],[w22,w2,w1,w0,w4,w11],[w2,w1,w0,w4,w3,w26],[w2,w1,w0,w5,w7,w4,w11],[w6,w2,w1,w0,w5,w4,w11],[w2,w1,w0,w5,w75,w4,w3],[w2,w1,w0,w191,w5,w4,w3],[w2,w1,w0,w191,w4,w3],[w41,w2,w1,w0,w8,w5,w3],[w41,w2,w1,w0,w8,w3],[w48,w1,w0,w5,w4,w3],[w2,w1,w74,w5,w4,w3],[w2,w350,w1,w5,w4,w3],[w2,w1,w58,w0,w4,w3],[w2,w1,w0,w5,w167,w3],[w2,w17,w1,w0,w5,w4,w3],[w2,w17,w1,w0,w5,w3],[w16,w32,w2,w1,w0,w3],[w22,w32,w2,w1,w0,w4],[w6,w32,w2,w1,w0,w5,w4],[w1,w0,w96,w5,w4,w3],[w63,w2,w0,w5,w4,w3],[w2,w1,w0,w5,w4,w3,w240],[w2,w1,w25,w0,w8,w5,w3],[w2,w1,w25,w0,w4,w3,w26],[w22,w2,w1,w25,w0,w4,w3],[w2,w1,w25,w0,w5,w7,w3],[w2,w184,w0,w5,w4,w3],[w127,w2,w0,w5,w4,w3],[w2,w1,w0,w8,w35,w3],[w2,w1,w0,w34,w4,w3],[w22,w2,w1,w0,w4,w35,w3],[w90,w2,w1,w0,w5,w4,w3],[w138,w2,w1,w5,w4,w3],[w2,w1,w8,w5,w35,w3],[w2,w1,w34,w4,w3],[w2,w1,w55,w5,w4,w35,w3],[w22,w2,w1,w5,w4,w35,w3],[w2,w1,w0,w87,w5,w4,w3],[w2,w1,w0,w87,w4,w3],[w2,w1,w0,w5,w4,w3,w24],[w2,w1,w0,w5,w4,w24],[w2,w1,w0,w5,w4,w121],[w12,w2,w1,w5,w4,w3,w9],[w12,w45,w2,w1,w5,w4,w3],[w12,w2,w1,w0,w8,w5,w3],[w12,w2,w1,w0,w8,w3],[w12,w2,w1,w0,w4,w3,w26],[w22,w12,w2,w1,w0,w4,w3],[w12,w2,w1,w0,w5,w7,w3],[w2,w217,w1,w5,w4,w3],[w2,w1,w87,w5,w4,w3],[w12,w2,w1,w8,w5,w3],[w12,w2,w1,w8,w3],[w12,w2,w1,w55,w5,w4,w3],[w12,w2,w1,w5,w4,w3,w26],[w22,w12,w2,w1,w5,w4,w3],[w12,w98,w2,w1,w5,w4,w3],[w12,w2,w1,w5,w7,w3],[w22,w62,w2,w1,w0,w4,w3],[w173,w2,w1,w0,w5,w4,w3],[w173,w2,w1,w0,w4,w3],[w2,w1,w120,w0,w8,w5,w3],[w2,w82,w0,w5,w4,w3],[w21,w2,w0,w5,w4,w3],[w2,w1,w0,w8,w3,w9],[w16,w2,w1,w0,w3,w9],[w22,w2,w1,w0,w4,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6_4 : LevelN true s11_T 6 s11_d_6_4 := levelStep_fast (nl := 969) (nx := s11_x_5) (decHints s11_P 2336 [9808262484830582811,2158037322766582239,15853530453691462568,16082408936284102130,2378184835046842225,9742280173745085939,2157474872009483035,3612001378944295720,3720029642216169510,3908141372533653511,16104239983327191318,2158637316084462721,9288707202591166680,1153501505040110600,17431215281700020226,3479033750903584797,4051031961819525636,9358228822090168334,16096271892079566734,13294655794059935889,1011132043990998513,4051018108771778632,1666808436794439694,17510843156673009528,8192618850297461021,8078063213372579314,1014489923857551383,16087761194528584164,10511176555788387985,3886905622943632199,2157277002381713425,3207766426928824409,2157787760376820736,4625271604638917753,3450121724389031956,11033243278308881904,9431727917809840612,3768265900697424351,10511195046560891714,4467852379232089450,15644927725614936065,1375474815273481059,12683367454171143698,144293167460713153,1881924343459385823,1154005567472402459,200425596828540929,4049219863594461680,3603739518365074176,7932107242843272924,9084435695082285124,2468043111381612000,16212976327493572083,17450887829321096707,2319461844368089042,405850839153131568,12648955476679177732,17681092967508480032,193410345387588125,16159161826090814192,16145651037104177217,1955198915693118275,157064007704774656,2585155458133393922,2440986336490824672,14564063067387207710,12906148979279015968,16869907923671908785,1226098530112774192,16154939904925651765,2162355587027836976,16153532383493116725,12680480630897647137,16082425742125760899,8192574461285826721,1347103057196876257,144293168381169920,12817028064288858654,16223709848083247124,12816983818070253824,16070446416862773508,1156882383764326065,1158747679551998750,16150043632266330592,12876318322882988834,16071290841643135044,16189066209040135345,2158425640443518448,16159050831611682570,16077853066338087042,154332177648060081,16090061983323382398,28341024252100017,2161641918037276162,16089946061572950843,17369290783855685297,973305040782826525,13969917559005430239,17429187778698670083,486915450553191453,558973698531516286,11249420955801275198,3315125122724708831,14708176875672215299,16090489684535132639,17294981517740543617,2157736452838915101,2308062364886237741,15122815702498419936,17703452351761866531,5556863398937599005,2157336305076139871,15122855680517726044,7705847107526925816,14780246430910759391,2159017585336770304,373517758453965037,2159299001027260511,1512397971059392701,7134264897432518702,1153853692349529616,16275872039615607520,16393630628525052720,2529750789965885617,207800972595114418,4629716094106346243,4913480194177925946,4482823350965638705,144733546091868465,4768781980840048131,8861027838332969547,2450807033203009090,1225268138295103748,12619088492392353808,301778675605756409,3287418978680709154,3563253866413564942,2561194799518391857,3684562824953639730,9455495385606659574,1297083636123578672,15867375012340480,5850515811130540801,3543772169199039456,16158917332289401878,12908125910846407730,12816965469751935012,3580840204761834571,3017938672795201971,16376003085532603171,13699373098350093376,3701428895590793280,16088037524738425770,3954687564674317537,7520917910124962142,2163223706776940290,2513044334337622021,2166252174315688550,17450887869049536528,4838590172019941269,6936685689332414514,207994553953022747,17428713944572232768,5700979009742916448,2162095062348017199,16158934563227377155,16082600766170738742,18260998360278769,76563401314009604,18823733021049313,10166230004539906,12840385900049276402,4612215193026572320,9358703776346453076,4674798294862365508,1315652837348147230,3319680759754719342,6193329235418152994,4650281019819483160,289660942233236757,617520150098084974,1156002195097918978,7143384247137410547,8532576391077362,4674487872546672132,16073050063418290400,16079645085023473649,23839495238716657,16070162901663165956,5414651329375240450,17345047368674467648,310096729013731101,17230201054784695328,1947807131130462943,18383115336361721920,306282212579353088,17633296922156483150,290001690128511021,58298283816078178,14265436452191776564,1518839546719911938,18015207222908543109,15000911517486919725,16068979938484568544,17583191566301006737,16087777077943918637,3314371010975648657,17878723935049075457,12622123852580859380,2604210899820673790,2369084864581469216,4696676114549038942,16931950873174938335,509715316322079455,16139487925221010928,3310386474623301906,3311272365492658097,11505761204862371040,3313174763282631367,1297054331141545921,1864513683587260160,16216638583258567011,1599961221669523457,9447992573016690995,1359914342370304867,3747702117053312510,9081424596621599284,3472521827526588962,3904627680729247968,94]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_5 : List (List Nat) := [[w2,w1,w0,w5,w7,w4,w9],[w6,w2,w1,w0,w5,w4,w9],[w2,w1,w0,w5,w14,w4,w3],[w2,w1,w0,w5,w14,w3],[w39,w2,w1,w0,w5,w3],[w2,w1,w0,w284,w5,w4,w3],[w2,w1,w0,w284,w4,w3],[w38,w2,w1,w0,w8,w5,w3],[w38,w2,w1,w0,w8,w3],[w47,w1,w0,w5,w4,w3],[w2,w99,w0,w5,w4,w3],[w2,w349,w0,w5,w4,w3],[w2,w1,w0,w95,w4,w3],[w2,w1,w83,w0,w5,w4,w3],[w16,w45,w2,w1,w0,w3],[w22,w45,w2,w1,w0,w4],[w6,w45,w2,w1,w0,w5,w4],[w1,w0,w8,w5,w66,w4,w3],[w1,w0,w5,w66,w4,w3],[w112,w1,w0,w8,w5,w4,w3],[w2,w0,w8,w30,w5,w4,w3],[w2,w1,w8,w34,w5,w4,w3],[w2,w1,w0,w5,w4,w3,w200],[w123,w2,w1,w0,w5,w4,w3],[w2,w1,w0,w8,w196,w3],[w16,w2,w1,w0,w8,w5,w3],[w16,w2,w1,w0,w8,w3],[w2,w1,w0,w8,w4,w3,w26],[w22,w2,w1,w0,w8,w4,w3],[w2,w1,w0,w8,w5,w7,w3],[w2,w1,w0,w8,w5,w3,w73],[w6,w2,w1,w0,w8,w5,w3],[w92,w2,w1,w0,w8,w5,w3],[w1,w0,w8,w5,w66,w3],[w112,w1,w0,w8,w5,w3],[w2,w0,w8,w30,w5,w3],[w2,w1,w8,w34,w5,w3],[w16,w2,w1,w0,w5,w3],[w16,w2,w1,w0,w3],[w2,w1,w0,w281,w8,w5,w3],[w2,w1,w0,w8,w5,w3,w200],[w123,w2,w1,w0,w8,w5,w3],[w248,w2,w1,w0,w8,w5,w3],[w2,w1,w0,w8,w55,w5,w3],[w2,w1,w0,w8,w3,w26],[w22,w2,w1,w0,w8,w5,w3],[w22,w2,w1,w0,w8,w3],[w1,w0,w66,w4,w3],[w2,w1,w0,w8,w5,w4,w3],[w2,w1,w0,w8,w66,w3],[w1,w0,w8,w66,w3],[w112,w1,w0,w8,w3],[w2,w1,w0,w8,w5,w3],[w2,w1,w0,w8,w30,w3],[w2,w0,w8,w30,w3],[w2,w1,w0,w8,w34,w3],[w2,w1,w8,w34,w3],[w2,w1,w0,w55,w4,w196,w3],[w22,w2,w1,w0,w4,w196,w3],[w243,w2,w1,w0,w5,w4,w3],[w243,w2,w1,w0,w4,w3],[w2,w1,w0,w5,w4,w3,w37],[w2,w1,w0,w5,w4,w37],[w2,w1,w0,w5,w4,w67],[w16,w206,w2,w1,w0,w3],[w16,w2,w1,w0,w55,w4,w3],[w16,w2,w1,w0,w4,w3,w26],[w22,w16,w2,w1,w0,w4,w3],[w16,w98,w2,w1,w0,w4,w3],[w16,w2,w1,w0,w5,w7,w3],[w6,w16,w2,w1,w0,w5,w3],[w2,w1,w0,w8,w3],[w16,w2,w1,w0,w5,w3,w37],[w16,w2,w1,w0,w5,w37],[w16,w2,w1,w0,w5,w67,w3],[w16,w2,w1,w0,w5,w67],[w16,w2,w1,w0,w55,w5,w3],[w16,w2,w1,w0,w55,w3],[w16,w2,w1,w0,w3,w26],[w22,w16,w2,w1,w0,w5,w3],[w22,w16,w2,w1,w0,w3],[w16,w98,w2,w1,w0,w3],[w2,w1,w0,w4,w3,w37],[w2,w1,w0,w4,w37],[w16,w2,w1,w0,w7,w3],[w6,w16,w2,w1,w0,w3],[w16,w2,w1,w0,w3,w37],[w16,w2,w1,w0,w37],[w16,w2,w1,w0,w67,w3],[w16,w2,w1,w0,w67],[w2,w1,w0,w5,w4,w3,w420],[w22,w206,w2,w1,w0,w4,w3],[w22,w2,w1,w0,w5,w4,w3],[w22,w2,w1,w0,w4,w3],[w207,w2,w1,w0,w5,w4,w3],[w2,w1,w0,w55,w4,w26],[w22,w2,w1,w0,w4,w26],[w2,w1,w0,w5,w7,w4,w26],[w6,w2,w1,w0,w5,w4,w26],[w2,w1,w0,w5,w100,w4,w3],[w2,w1,w0,w5,w100,w3],[w126,w2,w1,w0,w5,w3],[w21,w2,w1,w0,w4,w3],[w21,w2,w0,w4,w3,w26],[w46,w2,w1,w0,w4,w3],[w46,w2,w1,w4,w3,w26],[w2,w1,w0,w7,w4,w26],[w6,w2,w1,w0,w4,w26],[w2,w1,w0,w100,w4,w3,w26],[w2,w1,w0,w100,w3,w26],[w2,w1,w0,w100,w3],[w126,w2,w1,w0,w4,w3,w26],[w126,w2,w1,w0,w3,w26],[w126,w2,w1,w0,w3],[w2,w1,w0,w5,w194,w4,w3],[w22,w98,w2,w1,w0,w4],[w22,w2,w1,w58,w0,w4,w3],[w22,w2,w1,w0,w95,w4,w3],[w22,w2,w1,w0,w4,w735,w3],[w22,w2,w1,w0,w194,w4,w3],[w102,w1,w0,w5,w4,w3],[w2,w1,w0,w5,w736,w3],[w2,w1,w0,w161,w5,w4,w3],[w2,w1,w0,w161,w5,w3],[w6,w98,w2,w1,w0,w5,w4],[w1,w0,w5,w4,w68,w3],[w2,w0,w5,w4,w236,w3],[w169,w2,w0,w5,w4,w3],[w2,w1,w5,w4,w144,w3],[w244,w2,w1,w5,w4,w3],[w2,w1,w0,w4,w778,w3],[w79,w2,w1,w0,w5,w4,w3],[w79,w2,w1,w0,w4,w3],[w6,w2,w1,w0,w5,w4,w3],[w2,w1,w0,w716,w5,w4,w3],[w6,w2,w52,w0,w5,w4,w3],[w2,w52,w0,w5,w4,w3],[w6,w2,w65,w0,w5,w4,w3],[w2,w65,w0,w5,w4,w3],[w6,w2,w1,w60,w5,w4,w3],[w2,w1,w60,w5,w4,w3],[w6,w2,w1,w59,w5,w4,w3],[w2,w1,w59,w5,w4,w3],[w6,w2,w1,w0,w391,w4,w3],[w2,w1,w0,w391,w4,w3],[w6,w2,w1,w0,w50,w4,w3],[w2,w1,w0,w50,w5,w4,w3],[w2,w1,w0,w50,w4,w3],[w2,w1,w0,w719,w4,w3],[w2,w1,w0,w282,w5,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6_5 : LevelN true s11_T 6 s11_d_6_5 := levelStep_fast (nl := 969) (nx := s11_x_5) (decHints s11_P 2514 [12691353948566459103,17378810424763293732,3125219965273646594,9670222579700343363,3684752846155166143,4909732023217381134,23131471904662306,296679025164288820,6126622684274123555,3310727505473720657,2368963979352997986,3711562036846403616,3310395707411084168,2512827392271364944,5415616894750303015,9060217154773727,3616992873983184386,220677561771565858,495692982342926608,445891557737107713,9454427963570270227,16155594158943707871,2306883344513826864,3310712951747245618,17302871738662707138,14708190829748212269,15418091874314846424,10145696166647333074,17354764274655300910,16076466446890574565,11534527332705705409,242388296661131035,17510866318508764659,3441276926939950109,1159731892617032415,13269453822372482817,3310392292674109569,446664514141548611,13295521064661500942,4674766134451637761,3665648840211431936,2376972761477361145,11543534734929164448,3665664033251409928,13169420283352919547,17747537086470026033,212564177215017773,4250771464084521474,18083464526157554143,13777641755431896246,16370006457765274371,16083272220654182402,16068936026771567682,8205277372244569906,16126297313522945667,6854072925400498593,4818713262566563725,1953803693503421224,10677456037260418830,1946449980097041119,3310624195185941290,16082832770356419444,16083002985009053970,4072261413231930178,16433129492225848195,9902213601030948,12978815576376345396,16149415750728113982,13267043631548115105,3313175701800279857,18429256539960240932,13267660526557729581,3311345152429317937,3467862833255309140,16939496094783261682,16394008759380361007,16083457014593560048,16083289812088258114,3744179724196443218,17439116571923154971,7290753108063494219,17464828118693331679,16083248301062938617,3314441377185201218,16671800150024785173,4616717488563396129,9377312652008754692,3472312903136060098,11664192013119644290,9596599641091030561,1972051911542474722,3174513004701756462,503877268539752674,3476858298386907960,3399991279413899488,3677245287377351451,2306972224336036384,2428339272743596062,2314903191755563038,9455345364646109408,2603116731937469492,4052716517247287374,6783615259900371587,17723619324427064031,1689187436956951094,3543774657224119361,17756095598747115312,888017414574290221,16158922775727242420,1009946866021949504,11758318579617780447,18109782684903273184,2160045017706579245,288313161799301720,16070167411374181166,12692468327205963826,37017259367854852,436583850943836932,1598197388703772146,31248061990642870,7124413762322608131,17488935293466659685,18354247516292802093,235061895053124699,4894047398861927403,5413509468383682307,16285913742701228095,2314323405196772103,10605396778425524738,7124631036176320191,11974507784376299005,3665664032549081587,7493062255729389047,4612127883194916768,8277339040104005856,3976112647130525169,3760989937597375199,17614387293839113904,3310392299668330285,18014433467407729283,3311960881469495325,4632078519088971895,16944499422248241087,18352351197768447474,9957192626923619885,16375158832974007946,13199474857111596529,18353283325717854243,12144529374291440626,18330458843558985732,3311050563579828013,3778382917909274437,1662363191737203331,16097800488952414279,6773946338304200306,7926867636719059430,8277441203873411807,9289508958324170766,9944091873100686506,12259376538717381800,1742328670787264580,2296939476111240880,2162260088615854144,66232389556109802,3314289373150896107,10367389979407084072,8046276677721402864,16078378565248224933,3428697201740755042,78655986486685487,16385840506799722512,4403946554925269249,9455347562171477490,4696674845459345635,9430314094631537459,16384943608121221941,17631792733337234931,154861806989309997,18379998726892039670,3472699741357399930,218163856746729951,9670222579700790050,3310395852630319899,2752297536448504689,446841745645385696,3995558614277414976,5066687590379795,136076635849766449,8588705558762042211,1161931121963831603,3675469103270781697,13527604593934153227,7352983761613448954,16069081162479492939,7351563874227064450,7398683080906371247,7891114715229414912,16384999360766861091,3892227379276819953,2441934125503230747,16099949612801327870,17883229533405122434,71498363046147619,136266882232484324,2326956386311749934,661451249554907871,6789386870759894515,3691031889476268294,9430363905568157718,15122892072728146822,16083236327090228793,10085304637508220514,9455310940765287602,2513043982674428928,17510957368106558643,2838076121074938157,16387177253113987896,3310763867267739120,17695451224275550326,15122813246106454317,13094316034426781483,16116274344397319813,1275405324097433458,144733264742981185,3310428304380530208,3310678692700684393,590961884981895684,16289837761973793054,2161921411962306608,3540392395511291989,7133754724341375857,3313544174827012112,1689214314779602724,17304961579687612417,339519857139777558,17632403840265494000,1029930103907241757,171172386592391955,2306450570441982512,2306409272249626902,17537900007649194032,16240545588127439149,4747076277564932356,3311102456426147316,3712693275899076761,81366188379280952,10583328479840973360,382821731404620346,14496509819914084368,12422616760730907104,16388934958225449200,3365068540074983970,17294404129651692032,16107174620714456109,17804723776118060434,3093990640910815773,75965118961136095,17306977275988815345,1013119559483303469,8156358588011746015,2752312908451955936,20387479776]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_6 : List (List Nat) := [[w2,w1,w0,w282,w4,w3],[w40,w1,w0,w4,w3,w70],[w40,w1,w0,w142,w4,w3],[w20,w15,w40,w0,w4,w3],[w38,w20,w40,w1,w0,w4,w3],[w2,w40,w1,w0,w7,w4,w3],[w15,w40,w1,w0,w4,w3],[w15,w40,w1,w4,w3],[w40,w1,w0,w4,w3,w11],[w32,w40,w1,w0,w4,w3],[w40,w1,w25,w0,w4,w3],[w62,w40,w1,w0,w4,w3],[w40,w1,w120,w0,w4,w3],[w40,w1,w0,w4,w3,w9],[w38,w40,w1,w0,w4,w3],[w45,w40,w1,w0,w4,w3],[w40,w1,w0,w7,w4,w3],[w6,w40,w1,w0,w4,w3],[w151,w1,w0,w4,w3,w70],[w151,w1,w0,w142,w4,w3],[w601,w1,w0,w4,w3],[w2,w1,w0,w7,w402,w3],[w305,w2,w1,w0,w4,w3],[w596,w1,w0,w4,w3],[w2,w1,w0,w4,w3,w414],[w2,w1,w0,w4,w414],[w20,w15,w2,w0,w4,w3,w70],[w15,w2,w1,w0,w4,w3,w70],[w2,w1,w25,w0,w4,w3,w70],[w62,w2,w1,w0,w4,w3,w70],[w2,w1,w0,w4,w70,w9],[w45,w2,w1,w0,w4,w70],[w2,w1,w0,w7,w4,w70],[w6,w2,w1,w0,w4,w70],[w154,w1,w0,w4,w3],[w2,w1,w0,w396,w3],[w2,w1,w0,w394,w3],[w20,w15,w2,w0,w142,w4,w3],[w20,w44,w1,w0,w4,w3],[w20,w2,w1,w0,w4,w3,w61],[w15,w64,w2,w1,w4,w3],[w20,w15,w44,w1,w4,w3],[w20,w15,w2,w1,w4,w3,w61],[w20,w64,w2,w0,w4,w3],[w6,w10,w20,w2,w0,w3],[w20,w48,w1,w0,w4,w3],[w20,w2,w17,w1,w0,w3],[w20,w1,w0,w96,w4,w3],[w20,w2,w0,w30,w4,w3],[w20,w2,w1,w0,w4,w3,w240],[w20,w2,w1,w25,w0,w7,w3],[w20,w21,w2,w0,w4,w3],[w20,w2,w1,w0,w7,w4,w9],[w6,w20,w2,w1,w0,w4,w9],[w20,w2,w1,w0,w14,w4,w3],[w20,w2,w1,w0,w14,w3],[w20,w173,w2,w1,w0,w4,w3],[w20,w47,w1,w0,w4,w3],[w20,w2,w99,w0,w4,w3],[w20,w2,w1,w83,w0,w4,w3],[w6,w20,w45,w2,w1,w0,w4],[w2,w1,w0,w4,w400,w3],[w20,w1,w0,w4,w68,w3],[w20,w2,w0,w4,w236,w3],[w6,w209,w2,w1,w0,w4,w3],[w209,w2,w1,w0,w4,w3],[w6,w20,w2,w52,w0,w4,w3],[w20,w2,w52,w0,w4,w3],[w44,w1,w0,w4,w3,w61],[w44,w1,w272,w0,w4,w3],[w15,w44,w85,w1,w0,w4,w3],[w41,w15,w44,w1,w0,w4,w3],[w2,w44,w1,w0,w7,w4,w3],[w44,w23,w1,w0,w4,w3],[w53,w44,w1,w0,w4,w3],[w44,w85,w1,w0,w4,w3],[w44,w1,w0,w4,w3,w11],[w41,w44,w1,w0,w4,w3],[w32,w44,w1,w0,w4,w3],[w44,w1,w0,w4,w3,w9],[w45,w44,w1,w0,w4,w3],[w44,w1,w0,w7,w4,w3],[w6,w44,w1,w0,w4,w3],[w150,w1,w0,w4,w3,w61],[w150,w1,w272,w0,w4,w3],[w608,w1,w0,w4,w3],[w6,w2,w1,w0,w404,w3],[w306,w2,w1,w0,w4,w3],[w597,w1,w0,w4,w3],[w2,w1,w0,w4,w3,w415],[w2,w1,w0,w4,w415],[w2,w23,w1,w0,w4,w3,w61],[w53,w2,w1,w0,w4,w3,w61],[w2,w1,w0,w4,w61,w11],[w32,w2,w1,w0,w4,w61],[w21,w2,w1,w0,w4,w3,w61],[w2,w1,w0,w7,w4,w61],[w6,w2,w1,w0,w4,w61],[w2,w1,w0,w729,w4,w3,w61],[w182,w1,w0,w4,w3],[w15,w1,w86,w0,w4,w3],[w15,w2,w1,w34,w4,w3],[w15,w2,w1,w0,w4,w3,w300],[w15,w2,w23,w0,w4,w3,w11],[w6,w15,w2,w23,w1,w0,w3],[w15,w2,w1,w0,w191,w4,w3],[w15,w2,w85,w0,w4,w11],[w46,w15,w2,w1,w4,w3],[w15,w2,w1,w0,w7,w4,w11],[w6,w15,w2,w1,w0,w4,w11],[w15,w2,w1,w0,w75,w4,w3],[w15,w176,w2,w1,w0,w4,w3],[w15,w48,w1,w0,w4,w3],[w15,w2,w1,w74,w4,w3],[w15,w2,w17,w1,w0,w4,w3],[w15,w2,w17,w1,w0,w3],[w6,w15,w32,w2,w1,w0,w4],[w15,w138,w2,w1,w4,w3],[w12,w15,w2,w1,w7,w3],[w15,w2,w1,w0,w14,w3],[w15,w47,w1,w0,w4,w3],[w2,w1,w0,w4,w231,w3],[w15,w2,w1,w0,w4,w68,w3],[w15,w1,w0,w4,w68,w3],[w15,w2,w1,w4,w144,w3],[w6,w177,w2,w1,w0,w4,w3],[w177,w2,w1,w0,w4,w3],[w15,w2,w84,w1,w0,w4,w3],[w6,w15,w2,w1,w60,w4,w3],[w15,w2,w1,w60,w4,w3],[w1,w86,w0,w34,w4,w3],[w1,w86,w34,w4,w3],[w71,w1,w86,w0,w4,w3],[w71,w1,w86,w4,w3],[w1,w86,w0,w4,w3,w11],[w1,w86,w0,w4,w3,w9],[w38,w1,w86,w0,w4,w3],[w210,w1,w0,w34,w4,w3],[w210,w1,w34,w4,w3],[w210,w71,w1,w4,w3],[w10,w2,w34,w4,w3],[w2,w1,w0,w4,w3,w43],[w2,w1,w0,w4,w43],[w6,w10,w2,w1,w0,w3],[w71,w2,w1,w34,w4,w3],[w2,w1,w25,w0,w34,w3],[w12,w2,w1,w0,w34,w3],[w12,w2,w1,w34,w3],[w2,w1,w34,w4,w3,w9],[w38,w2,w1,w34,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6_6 : LevelN true s11_T 6 s11_d_6_6 := levelStep_fast (nl := 969) (nx := s11_x_5) (decHints s11_P 2412 [2327222866905865396,5998197991006216672,16274089284024025939,1233494693045657921,3887466427826778436,17600877897930633537,1599023441564268845,1349709282554918679,3905153101008344851,4833503776439918859,2166410499715314974,806604887774466911,3328504139129827297,16362454955619914724,4849834339464326721,1519779147205907217,4702103455014143173,3311005822131454798,3761703349363610698,8166449181376121654,4378697189702054225,1374502866347316750,16077347323752952595,5233991147006682786,16506591027406390083,6149979705651807296,3545192807368169011,7197743112060355598,13192785894016474891,1446852555267158384,3311353187240464612,6996185092381346666,5067452354005708276,12262728107729118750,4486521270709587526,4904734733223812065,1171193238734811105,8579466004541604929,316956244554359313,16239419372459130948,16004069170641637377,16149369366118404064,1590274442253049365,3310536057225085110,16874408019143385562,433208891342467842,805568164207403235,16072838078612373811,13477878550493868466,5426453680547303691,3536558286865057291,15429970478218876003,3508836320561856618,16149369366118523958,18005966346652753429,1257927191100861229,4264329821875667029,7037830313741914161,338578181835471537,794237580920029456,16069193119729639187,1360105822884271282,16212987443231776528,17378829458968489456,63385931284073005,1029037622664568321,9302027868902245440,1303249039431623052,17565244370376134163,16080017665854548525,3757140234324822194,2186313246879981123,4613181388641149408,2657200008362909524,224621434063659743,11736152073872758286,3360493749470625204,1396647335919230516,12889191280191476019,2318143107237555706,201305119766999627,3313157146772598624,2306443184419445882,17740523439152669407,16078747878854724141,2535723262720229042,16082410411858559874,8589226916997693634,2547667273522214963,14041954306080908130,16071972685145587250,16074687235612341186,86161226989704642,4443414502664749791,8121978303640945375,17510841983831576753,13258896378765753133,16107139978039535744,818389287247947714,16145723746407212168,3459362748828224273,3310677958483509763,459686298307977163,7071569568579379044,3697770099070992660,16362442646391632177,11253918827260534272,3148674934829946641,17298854050629251441,14041966421439720493,3980270433957121547,1215990399475203589,3534481351594008919,3462759458108936545,220327696662716208,14988262340826329313,3842475875044823824,18171447313018401539,2102607162752684767,220116812280584303,5986656358050762243,16156628690129998647,6184250804383119185,16130818487355161527,6301950048319963602,7052757060535980849,607810904779022560,3460195069990068320,6126392279629501203,374744212488335665,4944391512650801758,144302165313380096,1459473528578506820,6773946132113811424,1289610599275037157,1143986053288314133,16159724833853152832,6957267531423817281,3675673066692764075,2463521833687794242,8498125643371231,16085963827454013667,13128855160180776402,4470584262012943034,7196858721340960262,16167930424886898166,6774877641830696288,16156169788649767397,2469137946889687433,3310427493656695398,3310955035664384172,1009671898501554317,3615016047362450966,3310198570637790017,17482179853206633676,1382620585114205485,16376268299750739475,2175766604882506162,14041975345825123126,12975516089615099645,7082877297383845360,17018524523625786866,3311309030405639279,3310497781871669933,3310624251831128476,3618116977539756910,9092198893918171419,3313156051971482595,3310319646518992782,228508061940195502,17416317866216207172,4914310986832461357,1959667532002470706,12336277806095741363,4816722015021884127,305691595212991986,3316198468980048144,4674487941534925023,15194971282979483065,16347800578456137731,15784885728611533327,13563491289806340864,16380475174083568099,8210870748612088658,16082689622285430257,8620418189190935266,13294685164643485450,6561311121782481072,828858483195699003,16154658546988201400,157066410717290544,562842206433539856,8117718734491279118,2738751764169698800,13564539344647686,16223620623081992966,16230450162561191464,16243960617778536743,6784076208182222375,16222285683033649121,16075051398513189043,2623595694133810674,4476990421208325910,1018061102952636966,2328327326828209188,2319320333726655713,16149379261724483934,2440984128877764113,1576292923914378768,162175629139501086,16151034344617411118,18823708056490000,2162293059773927938,4901075297786528226,14370626116521504,4629715948346138692,9431698996065353792,2612651026636351539,3530964155982077746,4476895930790064689,72903153074581536,2336999222786]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_7 : List (List Nat) := [[w2,w1,w0,w4,w3,w431],[w204,w2,w1,w0,w34,w4,w3],[w204,w2,w1,w0,w4,w3],[w2,w1,w34,w393,w4,w3],[w570,w2,w1,w34,w4,w3],[w2,w34,w4,w33,w3],[w2,w1,w34,w4,w3,w11],[w2,w1,w34,w4,w3,w431],[w204,w2,w1,w34,w4,w3],[w2,w1,w0,w4,w3,w297],[w71,w2,w1,w0,w4,w3,w11],[w71,w2,w1,w4,w3,w9],[w71,w2,w1,w4,w3,w297],[w71,w2,w1,w4,w3,w11],[w592,w1,w0,w4,w3],[w2,w1,w0,w375,w4,w3],[w2,w1,w375,w4,w3],[w2,w1,w670,w4,w3],[w330,w2,w1,w0,w3],[w2,w23,w1,w277,w0,w3],[w80,w2,w23,w1,w0,w3],[w330,w2,w0,w4,w3],[w331,w2,w1,w0,w4,w3],[w6,w2,w23,w1,w0,w11],[w2,w23,w1,w0,w30,w3],[w2,w23,w1,w0,w3,w24],[w2,w23,w1,w0,w24],[w12,w2,w23,w1,w0,w3,w9],[w77,w2,w23,w1,w0,w4,w3],[w148,w2,w1,w0,w4,w3,w9],[w148,w2,w1,w0,w4,w3],[w21,w2,w23,w1,w0,w4,w3],[w6,w2,w23,w1,w0,w9],[w39,w2,w23,w1,w0,w3,w9],[w2,w268,w23,w1,w0,w4,w3],[w2,w621,w1,w0,w4,w3],[w2,w23,w1,w58,w0,w4,w3],[w2,w23,w1,w52,w0,w3],[w2,w23,w1,w59,w0,w3],[w80,w10,w2,w1,w0,w3],[w2,w1,w0,w75,w33,w3],[w80,w2,w1,w0,w4,w11],[w48,w1,w0,w4,w33,w3],[w2,w17,w1,w0,w33,w3],[w2,w1,w52,w0,w4,w3],[w80,w32,w2,w1,w0,w4],[w2,w1,w0,w4,w3,w798],[w435,w2,w1,w0,w4,w3],[w77,w2,w1,w0,w4,w33,w3],[w2,w1,w0,w14,w33,w3],[w80,w2,w1,w0,w4,w9],[w2,w1,w0,w4,w764,w3],[w2,w47,w1,w0,w4,w33,w3],[w47,w1,w0,w4,w33,w3],[w2,w1,w669,w0,w4,w3],[w80,w45,w2,w1,w0,w4],[w1,w0,w4,w68,w33,w3],[w97,w2,w1,w0,w4,w3],[w2,w1,w0,w4,w762,w3],[w80,w2,w1,w0,w4,w3],[w80,w2,w1,w52,w0,w4,w3],[w80,w2,w1,w0,w378,w4,w3],[w2,w1,w0,w378,w4,w3],[w2,w1,w0,w4,w3,w428],[w1,w0,w280,w4,w3],[w2,w1,w157,w0,w4,w3,w11],[w32,w2,w1,w157,w0,w4,w3],[w2,w1,w0,w4,w3,w796],[w2,w1,w0,w4,w101,w43],[w6,w10,w2,w1,w0,w43],[w2,w1,w0,w4,w43,w11],[w32,w2,w1,w0,w4,w43],[w2,w1,w0,w4,w43,w9],[w45,w2,w1,w0,w4,w43],[w174,w2,w1,w0,w4,w3],[w2,w1,w0,w7,w4,w43],[w6,w2,w1,w0,w4,w43],[w2,w1,w0,w4,w43,w426],[w573,w2,w1,w0,w4,w43],[w2,w1,w0,w4,w43,w428],[w174,w2,w1,w0,w4,w43],[w10,w1,w0,w4,w195,w3],[w6,w10,w2,w1,w0,w101],[w10,w1,w0,w4,w101,w195],[w2,w1,w25,w0,w101],[w12,w2,w1,w0,w101],[w202,w10,w2,w1,w0,w3],[w10,w2,w1,w25,w0,w3,w11],[w6,w10,w2,w1,w0,w11],[w10,w48,w1,w0,w4,w3],[w10,w2,w1,w0,w74,w4,w3],[w10,w2,w17,w1,w0,w3],[w6,w10,w32,w2,w1,w0],[w10,w2,w1,w0,w30,w3],[w10,w2,w0,w30,w3],[w10,w2,w1,w0,w3,w240],[w10,w2,w1,w0,w3,w24],[w10,w2,w1,w0,w24],[w2,w1,w0,w4,w109,w3,w9],[w2,w1,w0,w4,w109,w3],[w10,w77,w2,w1,w0,w4,w3],[w10,w21,w2,w1,w0,w4,w3],[w6,w10,w2,w1,w0,w3,w9],[w6,w10,w2,w1,w0,w9],[w10,w2,w1,w0,w14,w3,w9],[w10,w2,w1,w0,w14,w3],[w520,w2,w1,w0,w4,w3],[w10,w2,w47,w1,w0,w4,w3],[w10,w47,w1,w0,w4,w3],[w10,w2,w1,w83,w0,w3],[w6,w10,w45,w2,w1,w0],[w10,w1,w0,w4,w68,w3],[w6,w10,w97,w2,w1,w0,w3],[w6,w97,w2,w1,w0,w3],[w10,w97,w2,w1,w0,w3],[w6,w10,w2,w84,w1,w0,w3],[w6,w10,w2,w1,w52,w0,w3],[w10,w2,w1,w52,w0,w3],[w6,w10,w2,w1,w0,w60,w3],[w500,w2,w1,w0,w4,w3],[w442,w2,w1,w0,w4,w3],[w303,w2,w1,w0,w190,w4,w3],[w447,w2,w1,w0,w4,w3],[w2,w1,w0,w4,w3,w790],[w181,w2,w1,w0,w4,w3,w298],[w106,w2,w1,w0,w4,w3,w298],[w2,w1,w0,w673,w4,w3],[w53,w77,w2,w1,w0,w4,w3],[w53,w2,w268,w1,w0,w4,w3],[w2,w1,w0,w388,w192,w3],[w2,w1,w0,w388,w3],[w311,w2,w1,w0,w192,w3],[w311,w2,w1,w0,w3],[w258,w2,w1,w0,w4,w11],[w258,w2,w1,w0,w4],[w2,w1,w0,w7,w4,w11,w110],[w2,w1,w0,w75,w4,w3,w110],[w125,w2,w1,w0,w4,w3,w110],[w2,w1,w0,w278,w4,w3],[w128,w2,w1,w25,w0,w4,w3],[w12,w128,w2,w1,w0,w4,w3],[w128,w2,w1,w0,w7,w4],[w6,w128,w2,w1,w0,w4],[w2,w1,w189,w0,w4,w3,w11],[w1,w0,w96,w4,w3,w11],[w2,w0,w30,w4,w3,w11],[w63,w2,w0,w4,w3,w11],[w2,w1,w0,w4,w3,w430],[w522,w2,w1,w0,w4,w3],[w46,w2,w1,w25,w0,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6_7 : LevelN true s11_T 6 s11_d_6_7 := levelStep_fast (nl := 969) (nx := s11_x_5) (decHints s11_P 2481 [216743300608061745,3612871161391681586,148075633255216914,16222583934287028226,16361035456497332530,1239312547577004576,3310743869805600024,14631658701486893215,149205792880531585,2166852514073403998,2309822145605345810,2531870792028982800,1765747792284082738,1020103935960158257,5859502190463152675,16150999120485626150,15199660849928396832,2102922731245928624,2317066970174517983,17425255079310479697,17500792448033533741,16290168635745562667,784081673902948865,16213556930413728001,135492825971040431,76563262195491166,16213257854852014131,19175689451213057,135674297489425155,2531900538337632798,1303194087282709569,2320198306071944706,4773271209604161539,4675301436814127586,3310340211934444604,2355575169926165711,2440720267562061314,8897791405831750319,2440986852156712002,3312971595586478564,4621891552198654703,16430327710337999938,4463685826039627521,6276539136740290832,278977994461273944,2320199844008025893,27089699336151552,4476863761469210642,3310195968092603359,2883394129930427231,17448242320259555358,278992416961453841,7105539090784652021,1546427778950247743,157070832647020887,16146004026843074049,144959986447884322,4479115561551414050,2314886355400663264,148060381290098738,3675124213496161054,278996897115415040,7133983362596934185,3977552788885545523,3738569462037746195,2306321510222020082,2815616396516274723,1017869594673685298,6981161218962694192,2368931006673191903,3954196898504585522,4468435188551073282,7618687450947256835,2513044944776649506,3675891045012348960,2378745514336060192,4283826348439560225,2531642510417471232,278980451704627982,18303191977882104108,16150526378328941059,9633448788990734368,1689164490898907786,11869091151221281,12040109875068669442,1161893674664140290,2522621063907643767,217019406655562208,16155259668834488368,1009666147829093142,17393216243059187747,1252528592414363709,16069371502070341680,1431863211861225219,3544703793840012785,2395336732699682528,202105497222776289,13542378221607068206,162141278025474116,63625465169071632,2441321799491838210,2453901184064544513,2383725674626487263,4463455776570216737,679868584488394881,12745506496359833998,1014215308566602016,6998034170486206754,2396383536013721074,2742730519172091424,172841037956457489,2168026790344392738,7692497741139547670,15077471208235663874,11607484201680503302,1011079965213857302,798509972929250822,1300148382377000438,9286736917734051334,4463649126165386673,16330652450579157281,11736420220237069809,3392300316406849696,1563130661630525442,12754825200520786450,1431896372836963763,16158396357324587295,554012986056908327,192101870335026206,16087453814002606144,3678917657412970755,2307006558603722224,16078493548454558766,17379638468490084017,1247846681637150781,16324178787009945378,17307334733569605105,770642365892259901,16299006697364774658,1431902931013022528,16077290069714279975,17500746406521097137,17586032231904448044,9572366668677693,16082356756728005428,1959940490857940259,2584840090477636082,3459363610770284582,16072792581989355010,13691842147460753187,11664356330077916676,16079365659804557342,12843693372783458595,1374457734977806103,15149533965204811267,8579115257426748383,16107719934743649125,4463103597252098067,4463861344141107235,1009472638627545139,4463665237240390623,2315762797513736195,986394837004595238,2170745393275612674,81646946344772352,17465997776423028222,5995736117709329213,6565731571588968995,3737739362971038219,2585104815818408454,2752789345868064224,11941446290841411762,16334905435762685858,17438546947456677297,4766835763969143101,2968398881173414368,16078171587370340831,17343608593217233715,306256473617531067,4476757378623290864,3613070267217224671,3737949336427693070,9905500525301252,3679759840759133730,1167120881237897985,3675349711985041171,1374216026633282048,6774097749002625061,3968540100984463876,2315415358756029187,9378803553850700836,2320728327320713267,2177457998069445662,3713275350340366306,18303192033695632952,2162475634541147136,5625595310456710194,3509959159030100499,2319319878971112947,1703273200926896707,519821591323962043,7138768500584290051,512016399572614641,8575329586813934359,17450235512137648993,13477878405605864253,3737938478725380719,7796820718742359662,3533931213053425152,432594475310653488,3699179465979942744,2315732232350736923,1302420108311666720,2309819601689517586,3472308449030901264,9419598306869986,76596386680799458,175690919838609890,5697603539058168]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_8 : List (List Nat) := [[w2,w1,w25,w0,w7,w11],[w125,w2,w1,w25,w0,w3,w11],[w2,w184,w0,w4,w3,w11],[w127,w2,w0,w4,w3,w11],[w90,w2,w1,w0,w4,w11],[w2,w1,w0,w4,w771,w3],[w437,w2,w1,w0,w4,w3],[w2,w1,w0,w4,w24,w11],[w2,w1,w0,w4,w3,w427],[w2,w1,w0,w4,w741,w3],[w12,w46,w2,w1,w0,w4,w3],[w12,w2,w1,w0,w7,w11],[w12,w2,w1,w0,w75,w3,w11],[w12,w2,w1,w0,w75,w3],[w2,w82,w0,w4,w3,w11],[w21,w2,w0,w4,w3,w11],[w2,w1,w159,w4,w3,w9],[w46,w2,w1,w4,w3,w9],[w2,w1,w0,w14,w3,w11],[w39,w2,w1,w0,w3,w11],[w2,w58,w0,w4,w3,w11],[w2,w130,w0,w4,w3,w11],[w38,w46,w2,w1,w0,w4,w3],[w38,w46,w2,w1,w4,w3],[w2,w1,w159,w4,w3,w26],[w6,w2,w1,w159,w0,w4,w11],[w2,w1,w0,w7,w4,w11,w26],[w2,w1,w0,w75,w4,w3,w26],[w125,w2,w1,w0,w4,w3,w26],[w2,w1,w0,w100,w3,w11],[w126,w2,w1,w0,w3,w11],[w182,w1,w0,w4,w3,w11],[w168,w46,w2,w1,w4,w3],[w168,w2,w1,w0,w7,w4,w11],[w168,w2,w1,w0,w75,w4,w3],[w81,w1,w0,w4,w3,w11],[w6,w46,w2,w1,w0,w4,w11],[w46,w81,w1,w0,w4,w3],[w81,w1,w0,w4,w3],[w46,w264,w1,w0,w4,w3],[w46,w2,w1,w0,w4,w403,w3],[w46,w2,w1,w276,w0,w4,w3],[w46,w153,w2,w1,w0,w4,w3],[w91,w46,w2,w1,w0,w4,w3],[w303,w46,w2,w1,w0,w4,w3],[w46,w2,w1,w0,w7,w4],[w46,w2,w1,w0,w4,w3,w73],[w6,w46,w2,w1,w0,w4,w3],[w6,w46,w2,w1,w0,w4],[w6,w2,w1,w0,w4,w11],[w2,w52,w0,w4,w3,w11],[w2,w65,w0,w4,w3,w11],[w2,w1,w59,w0,w4,w3,w11],[w6,w125,w2,w1,w0,w3],[w6,w2,w1,w52,w0,w4,w11],[w6,w2,w52,w0,w4,w11],[w6,w2,w65,w0,w4,w11],[w6,w2,w1,w0,w60,w4,w11],[w6,w2,w1,w59,w0,w4,w11],[w6,w2,w1,w0,w75,w11],[w6,w125,w2,w1,w0,w11],[w1,w0,w4,w293,w3,w11],[w474,w2,w1,w0,w4,w3,w11],[w2,w1,w0,w75,w3,w301],[w1,w0,w4,w293,w3],[w2,w1,w0,w4,w773,w3],[w202,w125,w2,w1,w0,w3],[w2,w1,w661,w0,w4,w3,w11],[w2,w267,w1,w25,w0,w4,w3],[w2,w1,w189,w0,w95,w4,w3],[w2,w1,w25,w0,w95,w4,w3],[w2,w1,w95,w4,w3,w9],[w38,w2,w1,w0,w95,w4,w3],[w38,w2,w1,w95,w4,w3],[w2,w1,w664,w0,w95,w4,w3],[w6,w2,w1,w0,w95,w4,w3],[w2,w1,w189,w4,w3,w9],[w6,w2,w1,w0,w397,w3],[w2,w1,w665,w0,w4,w3],[w41,w1,w0,w96,w4,w3],[w41,w2,w0,w30,w4,w3],[w41,w21,w2,w1,w0,w4,w3],[w41,w21,w2,w0,w4,w3],[w41,w2,w1,w0,w14,w3],[w41,w2,w1,w58,w0,w4,w3],[w41,w2,w58,w0,w4,w3],[w41,w2,w52,w0,w4,w3],[w41,w2,w1,w0,w60,w4,w3],[w41,w2,w1,w59,w0,w4,w3],[w208,w2,w1,w0,w4,w3],[w12,w2,w48,w1,w0,w4,w3],[w6,w2,w48,w1,w0,w4],[w347,w48,w1,w0,w4,w3],[w208,w48,w1,w0,w4,w3],[w468,w48,w1,w0,w4,w3],[w48,w1,w0,w4,w35,w3],[w12,w48,w1,w0,w4,w3],[w6,w48,w1,w0,w4],[w114,w2,w1,w0,w74,w4,w3],[w91,w2,w1,w0,w74,w4,w3],[w12,w2,w1,w0,w74,w4,w3],[w477,w2,w1,w0,w74,w4,w3],[w6,w2,w1,w0,w74,w4],[w6,w2,w1,w0,w167],[w93,w2,w17,w1,w0,w4,w3],[w181,w2,w17,w1,w0,w4,w3],[w106,w2,w17,w1,w0,w4,w3],[w91,w2,w17,w1,w0,w3],[w2,w1,w0,w283,w4,w3],[w2,w17,w1,w0,w35,w3],[w12,w2,w17,w1,w0,w3],[w2,w17,w1,w141,w0,w3],[w326,w2,w17,w1,w0,w3],[w114,w2,w17,w1,w0,w3],[w93,w2,w17,w1,w0,w3],[w181,w2,w17,w1,w0,w3],[w106,w2,w17,w1,w0,w3],[w2,w17,w1,w52,w0,w3],[w2,w17,w1,w0,w283,w3],[w113,w2,w17,w1,w0,w3],[w2,w629,w1,w0,w4,w3],[w32,w138,w2,w1,w0,w4,w3],[w90,w32,w2,w1,w0,w4],[w551,w2,w1,w0,w4,w3],[w32,w2,w217,w1,w0,w4,w3],[w32,w2,w1,w0,w4,w24],[w1,w0,w96,w30,w4,w3],[w0,w96,w30,w4,w3],[w63,w1,w0,w96,w4,w3],[w63,w0,w96,w4,w3],[w1,w0,w96,w4,w3,w9],[w172,w1,w0,w30,w4,w3],[w172,w0,w30,w4,w3],[w172,w63,w0,w4,w3],[w63,w2,w0,w30,w4,w3],[w146,w2,w1,w0,w30,w4,w3],[w146,w2,w1,w0,w4,w3],[w12,w2,w30,w4,w3],[w2,w0,w30,w724,w4,w3],[w335,w2,w0,w30,w4,w3],[w2,w30,w4,w35,w3],[w2,w0,w30,w4,w3,w9],[w2,w0,w30,w4,w3,w430],[w146,w2,w0,w30,w4,w3],[w2,w1,w0,w4,w3,w197],[w63,w2,w1,w0,w4,w3,w9],[w63,w2,w0,w4,w3,w197],[w63,w2,w0,w4,w3,w9],[w2,w1,w0,w4,w3,w24],[w2,w1,w0,w4,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6_8 : LevelN true s11_T 6 s11_d_6_8 := levelStep_fast (nl := 969) (nx := s11_x_5) (decHints s11_P 2416 [2598063735856755170,4761498867961046030,307057392373216034,3711812717480452368,1153240449703739460,231674865326892592,1225014429079515650,3602915032350930704,432950381862344276,3764435498670638047,8156322407573897248,216739186345182179,2325107600075223348,64178503111689248,12845355886930039824,2473670196959919600,3737937077609973684,4923628446759919182,4463702963783746358,3319155330625167924,2392294520764162834,1024123277530038579,3603779321686339616,7071604923667722243,16298580042260293171,3905575265979539969,1288965465636397618,28344323170897955,7255600130070470966,16357086361658548997,17346382318196218865,7216460614221329469,7148938852231798603,307175107041567522,3472308522299122691,17510841852283270452,16384148926346204221,17961445150679096304,11834884480934300582,7697460121189612655,819151616894788453,7741512608010940598,4342559992646404875,13122987985009984479,7149296404226391536,17523754498851235687,17537873677701025325,3904817982608765757,794109037938728715,6043613057583880067,6043561367065399601,16071951928254545394,3603253397676749651,3562686315056115891,4463918612948014047,1599205843777555317,12835453273529891595,4464440177161684144,11939393648713492,13132679080394627794,12734583116090175488,4464761844277722608,2174666526087848485,6922033873113123595,3630816104833754150,2535002338449564434,1288604976667569683,3467815351565168705,2306478948076367362,2603648079250793492,16096465555638248974,1309232334530554195,300144544062908001,6043620125020385286,4759005338649617004,13124164475030619718,16322840212279535200,2355453180661345892,3662901986412601346,8531821167145617419,3702295198888785378,2319389396784263216,2170738513608131074,99272844094150180,4697678693537804310,5119545502478852,219328669375941409,3566854427836289382,3410314745238193169,459402420804804640,144693539783124542,154283613377093985,9231851616590635025,2742165371209803014,229776924559549026,7255901661504209122,17734672170251936529,14357568429299261,1451191668297576674,4463966494438323797,2536129539535527734,7196470799104221746,450923965996602117,2306462116686794275,16085480676461322514,8873809828387362403,2750963619417602018,4332469867549742622,1594867464914809139,8520234030215684914,1594899556054806899,9673155519270231602,7594158807267356962,13194263649692293922,3544670882955666977,7196509479345464098,2531607042169641770,10055163764742760626,7547719043934005426,7196584408209371615,16347938738811298408,4463962384114851367,216596317041930438,16078258477897442271,213426144003764067,10245117815958677426,16285053920474198262,17366722397167824389,2410515568099657533,4463388572132590615,1667249144531460391,4914344470192652767,2698745948048449331,9449145651226093102,16299057223025516849,4463966296230462211,8349466873421758567,17456200933953444679,2612336479692818237,1004911244501393842,3761661336416935897,2428533431324079071,1958067340471649076,12804333742753005042,15509818993163368433,4464261798017754148,15211791796582735863,3750163341850653757,4265540182373293860,1988125870689256415,9502352443743345459,12948582420037509555,12905974145167864609,9502329347567247137,2538661532001046069,1959940079333569503,3684562630675739419,2008339296664281890,2658006748778192691,2529696947411819358,4463797572479370036,2310048499606086279,2512496193378917923,63615681252319537,3036286118086578691,1018115084563449190,1009407959352360438,225217365619598866,2604278093984108064,371025122807570996,5920935946184258527,1009404654395524133,1018117136292503330,2171825873398078980,207761526786773984,144645281561248254,2162261625476866590,135703932262285794,16347505768079156510,1011766061811179009,6115925737542590978,2171825890014613790,5899748642698306528,2441000339124641822,16149369366118522910,161572431782223381,144781513950618174,7079080408582906398,2384199857070797347,7075718102276710624,17150325457508622114,16293462708984873445,14714682979156623873,13548380738487045,5778966263220794146,3688239046328451109,12805364712600450357,2729214522220557137,2450571747114147870,3698827630846599968,6783303062702268955,2160746916426559520,17452011566683850228,2748285535568188445,2747478351517979171,3541536857275904048,15581875912083258865,16734797739604369666,1225543019445968642,17887718921284256735,153368815925743953,2612653282105315918,16150718033241846065,16159724833853152836,33018481745473]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_9 : List (List Nat) := [[w2,w1,w0,w14,w3],[w593,w1,w0,w4,w3],[w2,w1,w359,w0,w4,w3],[w2,w359,w0,w4,w3],[w2,w630,w0,w4,w3],[w2,w184,w1,w25,w0,w3],[w322,w2,w1,w0,w3],[w322,w2,w1,w4,w3],[w21,w2,w1,w25,w0,w4,w3],[w323,w2,w1,w0,w4,w3,w9],[w323,w2,w1,w0,w4,w3],[w2,w1,w25,w0,w7,w9],[w169,w2,w1,w25,w0,w3],[w2,w1,w25,w0,w144,w3],[w2,w353,w1,w25,w0,w3],[w2,w1,w0,w4,w3,w794],[w2,w1,w0,w14,w35,w3],[w90,w2,w1,w0,w4,w9],[w47,w1,w0,w4,w35,w3],[w2,w1,w83,w0,w35,w3],[w2,w1,w0,w60,w4,w3],[w90,w45,w2,w1,w0,w4],[w1,w0,w4,w68,w35,w3],[w476,w2,w1,w0,w4,w3],[w2,w1,w0,w4,w413,w3],[w90,w2,w1,w0,w4,w3],[w39,w2,w1,w0,w3],[w90,w2,w1,w361,w0,w4,w3],[w2,w1,w361,w0,w4,w3],[w90,w2,w1,w0,w60,w4,w3],[w1,w658,w0,w4,w3],[w2,w1,w0,w4,w3,w792],[w2,w220,w1,w0,w4,w3,w9],[w2,w1,w0,w4,w121,w24],[w12,w2,w1,w0,w7,w24],[w107,w2,w1,w0,w4,w3,w24],[w107,w2,w1,w0,w4,w3],[w2,w1,w0,w4,w24,w9],[w45,w2,w1,w0,w4,w24],[w2,w1,w0,w7,w4,w24],[w2,w1,w0,w7,w24],[w6,w2,w1,w0,w4,w24],[w39,w2,w1,w0,w3,w24],[w2,w1,w0,w4,w24,w299],[w337,w2,w1,w0,w4,w24],[w2,w1,w0,w4,w24,w427],[w107,w2,w1,w0,w4,w24],[w39,w2,w1,w0,w24],[w12,w1,w0,w4,w235,w3],[w12,w1,w0,w4,w121,w235],[w12,w21,w2,w1,w0,w4,w3],[w12,w2,w1,w0,w7,w9],[w12,w2,w1,w0,w14,w3,w9],[w12,w2,w1,w0,w14,w3],[w12,w47,w1,w0,w4,w3],[w12,w2,w1,w99,w0,w4,w3],[w12,w1,w0,w4,w68,w3],[w12,w2,w1,w0,w413,w3],[w12,w2,w1,w0,w144,w3],[w530,w2,w1,w0,w4,w3],[w441,w2,w1,w0,w4,w3],[w445,w2,w1,w0,w4,w3],[w2,w1,w0,w4,w3,w789],[w114,w2,w1,w0,w4,w3,w237],[w93,w2,w1,w0,w4,w3,w237],[w2,w1,w635,w0,w4,w3],[w201,w114,w2,w1,w0,w4,w3],[w175,w2,w1,w0,w4,w9],[w175,w2,w1,w0,w4],[w2,w1,w120,w0,w14,w9],[w2,w1,w0,w7,w4,w9,w89],[w2,w1,w0,w14,w4,w3,w89],[w2,w1,w0,w14,w3,w89],[w39,w2,w1,w0,w4,w3,w89],[w39,w2,w1,w0,w3,w89],[w2,w1,w0,w395,w3,w9],[w312,w2,w1,w0,w3,w9],[w263,w2,w1,w0,w4,w3,w9],[w77,w2,w82,w1,w0,w4,w3],[w21,w77,w2,w1,w0,w4,w3],[w77,w2,w1,w0,w7,w4,w9],[w77,w2,w1,w0,w14,w4,w3],[w77,w2,w1,w0,w14,w3],[w39,w77,w2,w1,w0,w4,w3],[w39,w77,w2,w1,w0,w3],[w2,w1,w188,w0,w4,w3],[w77,w2,w1,w0,w7,w4],[w6,w77,w2,w1,w0,w4],[w2,w82,w0,w4,w3,w26],[w2,w82,w1,w0,w7,w4,w9],[w6,w2,w82,w1,w0,w4,w9],[w2,w82,w1,w0,w14,w4,w3],[w2,w82,w1,w0,w14,w3],[w38,w2,w82,w1,w0,w4,w3],[w2,w1,w0,w7,w4,w9,w26],[w2,w1,w0,w14,w4,w3,w26],[w2,w1,w0,w14,w3,w26],[w39,w2,w1,w0,w4,w3,w26],[w39,w2,w1,w0,w3,w26],[w2,w1,w0,w100,w3,w9],[w126,w2,w1,w0,w3,w9],[w154,w1,w0,w4,w3,w9],[w2,w1,w0,w396,w3,w9],[w2,w1,w0,w394,w3,w9],[w133,w21,w2,w0,w4,w3],[w133,w2,w1,w0,w7,w4,w9],[w133,w2,w1,w0,w14,w4,w3],[w133,w2,w1,w0,w14,w3],[w54,w1,w0,w4,w3,w9],[w21,w2,w1,w0,w7,w4,w9],[w6,w21,w2,w1,w0,w4,w9],[w21,w2,w1,w0,w14,w4,w3],[w21,w2,w1,w0,w14,w3],[w39,w21,w2,w1,w0,w4,w3],[w39,w21,w2,w1,w0,w3],[w38,w21,w2,w1,w0,w4,w3],[w21,w54,w1,w0,w4,w3],[w54,w1,w0,w4,w3],[w21,w149,w1,w0,w4,w3],[w21,w2,w1,w0,w4,w232,w3],[w21,w2,w183,w1,w0,w4,w3],[w21,w2,w1,w0,w7,w4],[w21,w2,w1,w0,w4,w3,w73],[w6,w21,w2,w1,w0,w4,w3],[w6,w21,w2,w1,w0,w4],[w2,w130,w1,w0,w4,w3,w9],[w38,w2,w1,w0,w14,w3],[w38,w2,w1,w0,w14,w9],[w6,w2,w1,w0,w4,w9],[w2,w1,w0,w7,w14,w9],[w39,w2,w1,w0,w7,w9],[w39,w2,w1,w0,w7],[w2,w65,w1,w0,w4,w3,w9],[w2,w1,w60,w4,w3,w9],[w2,w1,w59,w4,w3,w9],[w6,w39,w2,w1,w0,w3],[w6,w2,w1,w52,w0,w4,w9],[w6,w2,w65,w1,w0,w4,w9],[w6,w2,w1,w0,w60,w4,w9],[w6,w2,w1,w60,w4,w9],[w6,w2,w1,w59,w4,w9],[w6,w2,w1,w0,w14,w9],[w6,w39,w2,w1,w0,w9],[w1,w0,w4,w88,w3,w9],[w105,w2,w1,w0,w4,w3,w9],[w2,w1,w0,w14,w3,w302],[w39,w2,w1,w0,w14,w3,w9],[w39,w2,w1,w0,w14,w3],[w1,w0,w4,w88,w3],[w2,w1,w0,w4,w412,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6_9 : LevelN true s11_T 6 s11_d_6_9 := levelStep_fast (nl := 969) (nx := s11_x_5) (decHints s11_P 2537 [229822257755993051,5764856021285733858,16149386958305878046,4468201971820868441,1306358360888443362,16150717633793119029,2167885215536520737,2476421491720066528,16159817066801803744,3449797112236234017,2171262915391266368,4540718062042477024,15581877585884082688,5836708761995154399,16152969449615601941,17297690316570131235,8897705626265968610,10136611941523458,154263835635282402,9042912727806750,144152700356255908,2316048684749489121,2162572478004732176,231432767362171394,2531654343048880178,225905517900210974,7003382202670711310,7119630260482683139,6593516291945042911,9694031355642087435,12456977670856580646,3053828684592070722,16152406509613023748,9079594473575931937,2162910072355693350,3755441626627974754,3477028918905537073,2310347845842117379,9612122243943432240,4913480039011324388,16073930980923081218,10655276063979860883,2612652950540145237,6774027400116044260,8872226566047009286,2451475386404454634,3546184343716499968,14076086154507126,4963884963410940451,89867760878871822,9889330896866247182,2689257642577241312,2157317543166645215,7061680362730037439,12258800544272432626,16152125171786982466,13123671853056974882,346528613469944743,473967878656523074,2676863175506272379,172826164016841764,554538707152142404,6221687925032377954,7255003091032991077,7065701758576180724,17606353277543272927,6133904901438626109,16621377947618909782,16070539218812032592,2320547835382481475,10655356824767971392,7196475562752466799,16078312323097567279,7054008236116297843,16160850897293668580,4746827412969244595,5931839623298932766,12817905612043205462,16319675749094302296,16079298872745702736,2705321227288794515,2329100851892593962,4466076865592685344,16161798358319498554,12671963299930310576,9042702494359308,16069702946578763302,618082902446310547,2315096782731681312,2531598255611274496,3311749787304194642,3614052811053671760,15776858528128446475,2891886730036314626,2173993831830369898,11538962089991363467,336216503321944128,2320201532140552676,3618123193969082400,16146303042992676358,2557482884225438311,2306130685581985761,3684614309886820646,1224998890394288610,16150154819320325087,11808209662492619602,16083350692926139911,2319318981101357475,8808463636357134386,18060524378331611168,2046147350553934397,2175273970725419707,4464960855882293702,6584768110139974618,4464867887712871391,16384626629800091594,2176983966473577314,7072305295217533730,3674990282410964531,4467469533836546832,6995530792817595403,17416510179291422517,11193169117106547517,810070922112381919,2175808313101517344,145833990879076806,194744537482745186,3653509348675683647,2175801707999802179,4233135392348844518,17393765977584501756,4466369840254237501,15833490471967177531,7393589446500268475,17786674258783810527,3702806883250462678,3703845514424726495,8138044412742576950,3602917085585030646,4465516802564373937,2319952157205345179,1373633498794815715,12961090789449129776,1972626887365311995,16095900419212833867,7832849635217731251,14114082647458165727,15798053556383858160,3905573895263077343,2176983966473577315,7072305295217533730,3530875094335108659,7150658423069159777,17535959177124245987,1590636414485359677,16150486619802960659,640129223265489684,14114109000734794528,5457602152400047667,14250479132068004831,8044237213003431409,16365064232823120689,3311890392828100082,7125648121630946827,17562980776499081699,14114067668675054653,4464878941013668718,2366349219735003132,9512716353748470,4463941536781041697,3683168238971104061,2320229960818376182,16096745098981405186,7871712583026078931,2341095550014665571,4466076867001971488,4463081790428424924,18074035596010135648,12264405961127693629,6981532836478201907,13636322497333379295,4383092389285933142,1024065610394227679,8517291868259433974,278974905883981363,16084102764236627767,3906379217815679123,17430020612272551487,17555896874457740131,16364728316173823549,5637930468563631600,12348375337949516767,208256149109531615,4465288105417372466,4485017541086788589,70719617271903855,12365527771137420203,1129077761492901803,3476903097016650343,5383492743824555507,18066958343022198260,5637932918286777661,16419858184876794470,4466078655385040487,4463385200880246656,17307439333617426365,2742164545477852733,15808232976185090083,4468133921504113507,16288959240603042406,14645127318133685745,2335362843929461727,3115922263740414843,2368907963749055988,12086009796466556384,17294154631347298346,2522072292731047485,7358922816706453728,554507911968646111,2532753759891628558,171770113362775556,17167141247293579072,3737742387991404642,16419884694052790116,16095907262109851693,153368823966337763,4463742479195043360,6919218024020834046,12961113574662338016,2746674750972360295,7089279762400409182,18320066950519067392,144167979129905730,16151385330386400223,3315761889829302369,17465557526108905474,2657163578022960957,8531821166435087584,3557324109730182626,16298580026169897825,570622464]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_10 : List (List Nat) := [[w1,w0,w14,w88,w3,w9],[w104,w1,w0,w14,w3,w9],[w105,w2,w1,w0,w14,w3,w9],[w203,w2,w1,w0,w14,w9],[w39,w2,w1,w0,w3,w9],[w2,w1,w0,w14,w88,w3],[w1,w0,w14,w88,w3],[w104,w1,w0,w14,w3],[w2,w1,w0,w14,w412,w3],[w105,w2,w1,w0,w14,w3],[w2,w1,w0,w14,w144,w3],[w2,w1,w0,w14,w3,w9],[w201,w39,w2,w1,w0,w3],[w2,w129,w1,w0,w4,w3,w9],[w39,w2,w129,w1,w0,w3,w9],[w39,w2,w1,w0,w24,w9],[w2,w130,w1,w58,w0,w4,w3],[w38,w2,w115,w1,w58,w0,w3],[w38,w2,w115,w1,w0,w3],[w2,w115,w1,w58,w0,w4,w3],[w2,w115,w1,w58,w0,w3],[w2,w115,w1,w0,w3],[w205,w2,w1,w58,w0,w3],[w205,w2,w1,w0,w3],[w6,w2,w1,w58,w0,w4,w3],[w6,w2,w1,w0,w398,w3],[w38,w2,w1,w52,w0,w4,w3],[w38,w2,w65,w1,w0,w4,w3],[w38,w2,w1,w60,w4,w3],[w211,w2,w1,w0,w4,w3],[w6,w2,w47,w1,w0,w4],[w345,w47,w1,w0,w4,w3],[w211,w47,w1,w0,w4,w3],[w308,w47,w1,w0,w4,w3],[w6,w47,w1,w0,w4],[w6,w2,w1,w99,w0,w4],[w114,w2,w1,w83,w0,w4,w3],[w93,w2,w1,w83,w0,w4,w3],[w106,w2,w1,w83,w0,w4,w3],[w2,w1,w0,w706,w4,w3],[w328,w2,w1,w0,w4,w3],[w320,w2,w1,w0,w4,w3],[w624,w1,w0,w4,w68,w3],[w328,w1,w0,w4,w68,w3],[w1,w668,w0,w4,w68,w3],[w320,w1,w0,w4,w68,w3],[w510,w2,w1,w0,w4,w3],[w2,w1,w0,w676,w4,w3],[w114,w2,w1,w0,w4,w144,w3],[w543,w2,w1,w0,w4,w3],[w2,w1,w638,w0,w4,w3],[w488,w2,w1,w0,w4],[w2,w1,w0,w718,w4,w3],[w2,w1,w0,w717,w4,w3],[w2,w84,w1,w52,w0,w4,w3],[w2,w84,w65,w1,w0,w4,w3],[w2,w84,w1,w59,w0,w4,w3],[w6,w253,w2,w1,w0,w4,w3],[w6,w249,w2,w1,w0,w4,w3],[w253,w2,w1,w0,w4,w3],[w249,w2,w1,w0,w4,w3],[w2,w1,w52,w59,w0,w4,w3],[w6,w250,w2,w1,w0,w4,w3],[w250,w2,w1,w0,w4,w3],[w2,w65,w1,w0,w60,w4,w3],[w2,w65,w1,w59,w0,w4,w3],[w6,w2,w1,w0,w286,w4,w3],[w2,w1,w0,w286,w4,w3],[w6,w255,w2,w1,w0,w4,w3],[w255,w2,w1,w0,w4,w3],[w6,w2,w1,w0,w285,w4,w3],[w2,w1,w0,w285,w4,w3],[w2,w1,w0,w708,w4,w3],[w2,w1,w0,w705,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6_10 : LevelN true s11_T 6 s11_d_6_10 := levelStep_fast (nl := 969) (nx := s11_x_5) (decHints s11_P 1314 [2747843651171824607,3342268224443917854,17423778030380918370,16112821730973555517,12872764646195602899,16117043847224296045,17726816863699990227,17748472767795333437,3905573203788987709,7045349453932322846,4464441741157754984,17297805150592918367,16077323947263702813,7387559799899449075,14821854029719289384,1018307068129570225,5756405145587007451,3471750992547233200,2511714307987878448,4463787676862186288,2360694561307878047,280176694502108707,3702557037151052290,17303920613280194102,3315267467678461757,17929919810214298454,18083042136892051261,4463966645529231165,6966855252204975200,4464303212397322080,13780437480327143597,121629078984716512,16288970044292137474,16167064902024830976,3580852033854562352,17239202258870809371,17519058640124719584,3675415796980525357,3471747607819210272,9867025971274243,7196525568160146203,1143971011255082500,3755441244311139136,3756899238625271860,4613849994789660160,3467777068950106144,2306694444066529040,230018804015440096,16384994918470262835,2379271949280025456,7329112942524366878,2582269363371255357,816949462569001056,13092734121508097523,9300837266209727008,2586037262344042088,13190539951879627611,802274387170823731,13556875180989811507,6570230841219969506,3480716135967355362,16315309334277934582,16109989350339530225,5631245417449894594,4336388918957449728,17366073861168214242,5616277927812489293,2418518697768395136,3896477563491058911,63666327690354211,3680300864280470019,3905501663590482736,220151940702648078,16357373051248251697,5618252678732411745,3072229336887113904,6968887733358307083,11699094245721848694,7449156653869894442,13203296313853557518,7382075059095479907,11702053382068864344,8536158831844161576,3675535504137662779,73994053075607554,7134264966458172177,15816991556945252400,144713541733283377,1394621525828567584,2752312908460197139,1157477743861293166,144714284824268830,152565016862777902,2171262924014756382,3560766349586417318,734203729612239130,351053284334718448,5874901248524815,1297072096151675410,3545195069939527988,3311331210106634275,288812352542093449,87277038634742020,1022598667701530658,1503948919162278656,9061410064961282,6043596035250722015,217040156092522315,3535343772420285967,1162491799847051828,3546039632289652528,1959123021102850563,2333130900340863203,224622610849419840,16213206204111782734,217089637789732865,16163754637658299906,2752312908456002611]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6 : List (List Nat) := (((s11_d_6_0 ++ s11_d_6_1) ++ (s11_d_6_2 ++ (s11_d_6_3 ++ s11_d_6_4))) ++ ((s11_d_6_5 ++ (s11_d_6_6 ++ s11_d_6_7)) ++ (s11_d_6_8 ++ (s11_d_6_9 ++ s11_d_6_10))))
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := (LevelN_append (LevelN_append (LevelN_append s11_l_6_0 s11_l_6_1) (LevelN_append s11_l_6_2 (LevelN_append s11_l_6_3 s11_l_6_4))) (LevelN_append (LevelN_append s11_l_6_5 (LevelN_append s11_l_6_6 s11_l_6_7)) (LevelN_append s11_l_6_8 (LevelN_append s11_l_6_9 s11_l_6_10))))
def s11_x_6 := toC16 s11_d_6
theorem s11_n_6 : 1574 = s11_d_6.length := by decide +kernel
def s11_d_7_0 : List (List Nat) := [[w31,w1,w28,w0,w4,w3],[w19,w1,w28,w0,w4,w3],[w1,w28,w0,w4,w49,w3],[w2,w1,w28,w0,w5,w4,w3],[w15,w2,w1,w28,w0,w4,w3],[w2,w1,w28,w0,w4,w33,w3],[w53,w2,w1,w28,w0,w4,w3],[w2,w1,w28,w0,w4,w3,w11],[w32,w2,w1,w28,w0,w4,w3],[w2,w1,w369,w0,w4,w3],[w2,w1,w0,w78,w4,w3],[w135,w2,w1,w0,w4,w3],[w524,w2,w1,w0,w4,w3],[w2,w1,w275,w0,w4,w3],[w2,w1,w0,w4,w767,w3],[w310,w2,w1,w0,w4,w3],[w526,w2,w1,w0,w4,w3],[w2,w1,w0,w4,w3,w110],[w111,w2,w1,w0,w4,w3],[w2,w1,w28,w25,w0,w4,w3],[w2,w1,w28,w0,w4,w35,w3],[w12,w2,w1,w28,w0,w4,w3],[w62,w2,w1,w28,w0,w4,w3],[w2,w1,w28,w120,w0,w4,w3],[w2,w1,w28,w0,w4,w3,w9],[w38,w2,w1,w28,w0,w4,w3],[w45,w2,w1,w28,w0,w4,w3],[w2,w1,w28,w0,w7,w4,w3],[w2,w1,w28,w0,w4,w3,w73],[w6,w2,w1,w28,w0,w4,w3],[w92,w2,w1,w28,w0,w4,w3],[w563,w2,w1,w0,w4,w3],[w31,w2,w1,w0,w143,w4,w3],[w2,w1,w0,w143,w4,w3],[w498,w2,w1,w0,w4,w3],[w31,w2,w218,w1,w0,w4,w3],[w2,w218,w1,w0,w4,w3],[w564,w2,w1,w0,w4,w3],[w2,w1,w0,w4,w407,w3],[w460,w2,w1,w0,w4,w3],[w2,w610,w1,w0,w4,w3],[w31,w2,w1,w0,w4,w3,w145],[w2,w1,w0,w4,w3,w145],[w438,w2,w1,w0,w4,w3],[w31,w2,w612,w1,w0,w4,w3],[w31,w1,w0,w18,w4,w3],[w31,w1,w0,w4,w3,w13],[w31,w2,w1,w0,w5,w4,w3],[w15,w31,w2,w1,w0,w4,w3],[w31,w2,w1,w0,w4,w3,w11],[w32,w31,w2,w1,w0,w4,w3],[w31,w2,w1,w25,w0,w4,w3],[w62,w31,w2,w1,w0,w4,w3],[w31,w2,w1,w120,w0,w4,w3],[w31,w2,w1,w0,w4,w3,w9],[w38,w31,w2,w1,w0,w4,w3],[w45,w31,w2,w1,w0,w4,w3],[w31,w2,w1,w0,w7,w4,w3],[w6,w31,w2,w1,w0,w4,w3],[w19,w1,w0,w18,w4,w3],[w1,w0,w18,w4,w49,w3],[w2,w1,w0,w18,w5,w4,w3],[w2,w1,w18,w5,w4,w3],[w20,w2,w1,w0,w18,w4,w3],[w15,w2,w1,w18,w4,w3],[w2,w620,w1,w0,w4,w3],[w137,w2,w1,w0,w4,w3],[w2,w23,w1,w0,w18,w4,w3],[w2,w1,w0,w18,w4,w33,w3],[w10,w2,w1,w0,w18,w4,w3],[w53,w2,w1,w0,w18,w4,w3],[w2,w85,w1,w0,w18,w4,w3],[w2,w1,w0,w18,w4,w3,w11],[w41,w2,w1,w0,w18,w4,w3],[w32,w2,w1,w0,w18,w4,w3],[w2,w1,w0,w18,w4,w35,w3],[w62,w2,w1,w0,w18,w4,w3],[w2,w1,w0,w18,w4,w3,w9],[w45,w2,w1,w0,w18,w4,w3],[w2,w1,w0,w279,w4,w3],[w2,w1,w0,w4,w777,w3],[w245,w2,w1,w0,w4,w3],[w499,w2,w1,w0,w4,w3],[w2,w1,w0,w4,w3,w89],[w117,w2,w1,w0,w4,w3],[w2,w1,w0,w18,w7,w4,w3],[w2,w1,w0,w18,w4,w3,w73],[w6,w2,w1,w0,w18,w4,w3],[w92,w2,w1,w0,w18,w4,w3],[w19,w2,w1,w27,w0,w4,w3],[w19,w2,w27,w0,w4,w3],[w2,w1,w27,w0,w4,w3],[w2,w27,w0,w4,w3],[w19,w29,w2,w1,w0,w4,w3],[w19,w29,w2,w0,w4,w3],[w29,w2,w1,w0,w4,w3],[w29,w2,w0,w4,w3],[w567,w2,w1,w0,w4,w3],[w2,w1,w0,w4,w233,w3],[w461,w2,w1,w0,w4,w3],[w2,w602,w1,w0,w4,w3],[w19,w2,w1,w0,w4,w3,w69],[w2,w1,w0,w4,w3,w69],[w439,w2,w1,w0,w4,w3],[w19,w2,w155,w1,w0,w4,w3],[w19,w1,w0,w4,w3,w13],[w19,w2,w1,w0,w5,w4,w3],[w19,w2,w1,w5,w4,w3],[w20,w19,w2,w1,w0,w4,w3],[w15,w19,w2,w1,w4,w3],[w19,w2,w23,w1,w0,w4,w3],[w53,w19,w2,w1,w0,w4,w3],[w19,w2,w85,w1,w0,w4,w3],[w19,w2,w1,w0,w4,w3,w11],[w41,w19,w2,w1,w0,w4,w3],[w32,w19,w2,w1,w0,w4,w3],[w19,w2,w1,w0,w4,w3,w9],[w45,w19,w2,w1,w0,w4,w3],[w19,w2,w1,w0,w7,w4,w3],[w6,w19,w2,w1,w0,w4,w3],[w76,w1,w0,w4,w49,w3],[w1,w0,w4,w49,w3,w13],[w2,w1,w0,w5,w4,w49,w3],[w2,w94,w1,w0,w4,w3],[w256,w2,w1,w0,w4,w3],[w2,w1,w0,w4,w49,w3,w11],[w32,w2,w1,w0,w4,w49,w3],[w2,w1,w132,w0,w4,w3],[w509,w2,w1,w0,w4,w3],[w2,w1,w0,w4,w49,w3,w9],[w45,w2,w1,w0,w4,w49,w3],[w2,w1,w0,w7,w4,w49,w3],[w6,w2,w1,w0,w4,w49,w3],[w2,w1,w0,w4,w755,w49,w3],[w2,w1,w0,w4,w3,w799],[w103,w2,w1,w0,w4,w49,w3],[w103,w2,w1,w0,w4,w3],[w2,w1,w225,w0,w4,w3],[w180,w2,w1,w0,w4,w3],[w2,w1,w0,w227,w4,w3],[w216,w2,w1,w0,w4,w3],[w2,w1,w0,w4,w3,w198],[w241,w2,w1,w0,w4,w3],[w76,w2,w36,w1,w0,w4,w3],[w76,w2,w1,w0,w5,w4,w3],[w20,w76,w2,w1,w0,w4,w3],[w15,w76,w2,w1,w0,w4,w3],[w76,w2,w1,w0,w4,w3,w11],[w41,w76,w2,w1,w0,w4,w3],[w76,w2,w1,w0,w4,w3,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_7_0 : LevelN true s11_T 7 s11_d_7_0 := levelStep_fast (nl := 1574) (nx := s11_x_6) (decHints s11_P 8052 [3120453656893069646,2179990120352702734,8167120770914019339,16335912033108171985,1216736435097651024,3544668470957645272,8174439434831361809,2248762091587976983,1446803443048826476,4702114327072555284,4904776311126300529,13769598922870215697,9686330085777532030,15226132340018515499,1014562340184199869,1015194346834955797,1346905552339014320,17529154552609177856,7137146713957547920,510347208824395027,888986483989602561,3522186411633497825,3544615485009092913,1257716044636701745,1013330888820530707,1315579956789775888,4703518058831172115,1302667299802702145,1446010910694130958,85816063046009646,3810363255157752033,3544668476317847060,3594313274480468289,2263638483914006039,16226998808660230990,3698358053668221233,13970713576184525044,16226772037346209304,10439679154705215792,1156879888168267532,11387648662295154702,8436767223830375249,1375593600533360926,3823014106329453029,8576838250871993653,10888842876539089904,8998558390900713197,10812563130096353505,2265048593740173537,18248362717770744830,12686592872325238546,16147639519754983094,5859465694009287056,1864544332271386881,2878081504961985902,2958321856870940897,16231221838238250050,1663816660575912194,16159268423418777616,2814170189503925789,1157707545580659088,18309826156896071454,3036004767781085198,10524367032171945760,2599774840414114530,2387261025737056545,8133918827957068866,8176216365753006017,3544668469065752177,7137138673456216263,15044680135167864947,515388546657351272,63332837955227617,17372423967109882081,17581507466965803499,5820445949501162287,4996485501580010580,14178762164861605204,6128843930065113108,17298082078423917760,6072273237483733731,4914287309063517231,4702114615473029441,4701762422716953665,3318926926088831041,1244229400002760261,537072952698539591,4909194203705185284,1028317031520567052,1102556033828527685,4913215386918323212,3522150153102495557,4904704157950218771,4841620650206651221,3671315505172645204,1517912133513532498,8142878872398774501,2306411804086063477,3843809366550560969,1568957146168616293,3680306302870296339,1829466402880423551,16381376588661864211,3761763474405196272,1225351907528497103,14935078005675198325,64569191152112472,1589306015579381845,8291568037431283315,6376890425123510167,386122156528063246,7292894341238890547,13977415006768693004,908676477146827889,4606338861708161450,11056631853303828749,10430557536086728706,865239850305147737,7642127042865063014,6935896664199741764,10838264364205998383,3766456731131986241,1015014666329515108,2843479048535572278,5063185509863462439,14107145832393084486,6927204923071278947,7608388533401827312,91216889468184959,4990904366279390225,1030420577485327374,906349700909383434,1572848505451510028,11308786058218496257,1072268895129276641,1445744901090304414,8205971035794774804,13141701506348031511,8149071613993751824,3537321420211581207,4702045058322470161,3834025514455085361,17550843458091231951,2255317786181750711,63449715421798722,16253738535237009633,15065073145706594543,1445688556702315798,1258032717343338779,4904713934552190487,7859078222729728017,1157443658766618961,16213076310930610165,1225288121784962562,16266440764283686928,16282761776444872656,10439661563052855041,1233495787372064737,8074955231655433236,8799417333070233617,1224997794906964225,10583474645799878976,63339433198940384,16224484430354190353,16198910671186696593,1663849243272823065,1459237825136443716,16470805200191242305,4702061550293304352,1275329164569882177,2168871777164411163,6221689311957840151,1662979551268168715,1952153308983947639,1232598031662322097,12938635180047536534,794524651478890080,814816612228052527,1846721717192515650,1711671384008953870,2179942746064947966,4691362888231444705,1683809092858077505,16221478823080630129,527333478281974849,8075079464780920577,18227504345093599601,1374463294832736081,8463729577354923539,1213267442022700917,14947966094469573419,8615834075729590045,12793340190745270129,12745029777321825816,13141706621982924656,7382227389475925616,3522189709435516303,12761816028394094817,1671365057225895441,12988629012159797278,1516417897747271489,2179989961438220651,1157440588901037413,1296180370989980436,1459642646460961567,7030507426195116846,5627020003979157900,1202764445648311830,830094024811524476,12769078516885696069,12768234431644439569,4975986201325580560,293885924114436116,4774465708446729486,1004554595652146260,5972921092926608667,5309989499186140756,1689097260077678868,3750203313308832833,2610104539843670084,796650342320391492,5884812684193435877,12734244614417997905,16507125663393691024,8715663630952124592,2320204087961211061,1981361829609640448,6981515504923928083,1951771776872036118,17764719258969138422,384042251459164941,6128859254254167313,17600319222574880087,145610585468644365,7054152029225511200,10428432442723447065,12745480577083302155,3844155726232948912,795890288398894419,13138777682712154969,1174453259080070384,11043179693635318804,5301938042478411780,799120041462527140,1445849781200723057,10324978092738105572,16088565704242258104,5048947559610197952,16457675110737297631,1026825130836247649,7405683897700510966,16458210645111101686,671846156066573824,16144937736988860318,8456036409623683825,1041754303699484901,6976604382727022837,382249538250904822,16175961567398856223,1154362986095386200,1514634510706479333,6003827297241862997,23610307613250387,17307589543711691603,7740369678005132557,1522053236064720145,1111016433914033841,3823955303824321301,1004721690746479889,16227233297268413325,11316968977856807761,12894875618026404431,2165652661204120051,13046388320799430687,5697076970042760726,4554267658229276,22765411135193569,5958632865264784211,16235846448523908789,1519121549102218480,5986149289499382037,16216704746980790752,16213206056722714879,5828098692677165376,16506007377655253473,1535823495870570448,1004554664064115998,1861413061946041726,1519210235415581013,5986149302388479253,17482866061322805086,1170396117815377421,1513522701916102912,18092669535296517918,2090269331314246881,1005127410546319936,1360104762077405182,35199697455353936,6187964592606490929,3598621509997027408,16213206053219793681,8583321034171670274,1436893889105842657,1153206146300772273,17294122109128204033,16078660318526456333,1797181453135378160,6138462427413679731,18101709715648492660,85903963781660979,4175082261219250433,3666226565146146529,16246487256324042975,5625871080864355665,3719902619129486870,3969732958125175089,76810877614101303,3986628379360371459,16072773442695811927,5769655440837054512,1004585656969032161,1620757523426521599,1373161489326818337,10923326232539104053,2158068654477096275,14056599963429887760,1374463284556156728,16139669283230982422,1175460257368068865,361150078628411141,1216060216270934862,436761217207829776,1215992794423037441,238743775322906113,2163140982419415120,361753847714940165,5995790233659920686,3460230370326556977,1519738261309042917,17532546292828207509,1154893887541633053,1248958567131993939,134826723854620499,3698918607956430856,1032169104720867557,136673822223437395,1009094521961664597,5859276590425179397,1004305076205519327,5764976981758370399,16510448506981647616,535367485006815888,75999747017569653,134841945695322852,288513010853547531,18159040836093739278,6260036783373864989,136266891760238638,2158089872403980174,2851638770696156144,2163141039143360371,2531867553807423319,6006764101961985539,8486320288635929975,16083373873992463733,3546357328368056048,13561274520287842783,9201436639863898039,16100499716748468082,5859552612606432273,5840694075809141215,17502524523240492624,17153642420550100276,13398454628215025887,11311748119414158959,12790142749871481935,5489617464725604191,13015175537030460653,4620127783945964207,11040006416863958523,13343604803464340187,16169780819653164987,8142840204574197344,16203843767074292127,6442001107919110415,1180471282151710800,16084044438109032054,8297660577774712337,16168035276319057238,11476945702602274402,134941897588149746,7390970114593482403,510596061247705567,383334229406188305,9363793553070422798,17296650379316707136,719445173739741709,16281903732739081742,6418156169732238850,76087799435908917,17717278610556999425,12712266544573751581,5767341362896707094,869722210294517504,373236804634042126,17645220988022379822,5881154732829368605,5870179825212281201,3463514891287068929,72191670038950251,4764231754609466867,12898417213564919281,17451976489713999382,11681766932343259677,11093213803401912799,5788540967654137328,16070707602351675136,17307861073938877985,16155289214364095261,765421849726361074,1445392057425670623,17501006848211226638,1517175473647420189,1589788329385570334,1662110927474975131,72339144497295374,486194148934545761,12906745748306546512,94882432206893280,17393184339689812447,1157442769435874077,11390961223987450229,4675018855276470635,15195585917577195745,17789571410702437916,4746517058980803357,1014451278183407121,3315566176944407007,16073632960473219551,2157296647910004033,7214187439615443220,1179125406388985329,16174064002139625232,4746692980769037810,1180494018031771403,1288280310882098944,2186794497664303583,6476209412181480928,75999375670920516,16158923868342187863,16147902953184878613,167159912562997754,2162662265361335582,16092801793935089137,16144934440787641937,2181114685051729239,16173962760950913760,1157461250955113846,16149389157374924768,1287889984032145451,11388250918783676428,1537826462111340038,1589899439917832053,8463792025790599647,1546801158927222096,5899597992699565431,11224410563110100746,10528842109650180966,7197021713707687702,17994584281673931520,7052357061356553757,16068861427181813794,7052375196432200545,136618725940702725,6656420169979960158,16071939720855281408,5870249759979998257,13120489249520506638,8443693368796381465,6359610384096654606,8743585866401141431,9626856896062912343,13358203736878842207,16689045662844450229,8468286298488446450,7052526500005770510,1031860446411224685,1171462638017904976,6004618357690785838,8309540440889118990,16145771905324420689,11181891837835640962,483768721075034214,63353988599455217,7052363589700567104,12745586529114330390,12754593727281307126,1216090006987172630,8205306808892064000,17416389386566049265,2157705197166216989,1015192350783041639,1157450049640533527,279621135699581718,95104504685518638,16225095072178116625,1548682674862886403,1882242402144554497,6131758504429551893,2167040777584181505,17366409032670240528,1300222936418083193,7052374241258313486,72076934777941529,6849413251744772449,8579603719057051138,85739257910607361,17501007122834529779,7052356646149866781,16258821556541273082,1157644035657506289,4773279726675549982,1518118663649605924,2159526709204496158,12819247785274511831,2440728979113905689,10539585390252070452,218743299471968614,1613154064918503270,13120694019373078327,9358304661615960169,2166937167172011521,16105401479949508864,1477707412835210113,4773275890280173926,4473782387638429988,7502422492420178070,11173001526679148985,1011543759495652945,3679872032826318747,2158176527222644209,13340860637834506659,1989354295995374009,362964042364576027,16088016685573988144,377112735878351169,1189202189463412816,1010501823766847254,12780100515039550966,1854499941701211993,12683598760211996166,376342716329762288,18099410678507483216,12978797984840523520,689579436784858080,13977361249837488958,8474393080211570844,2159961719342865308,9358369106029383783,440796608273975728,1258493175672046047,113116682546876895,16127986132299154974,11470118778017154865,10376682628454682123,7953884046193355881,9358304266763574774,32897655279476745,136407615443269895,17810226190406583806,10511171124180674505,2765806602030328355,2157913303263605479,10801645282175968873,7729660694398211559,13164435612512612459,72457268309852530,2157295726573322542,16071099669440106905,4470827442196318865,16070164062945959683,2193092592153988497,16104340788596150078,1198484175034384017,1270541821454192654,16213769587516315918,797030678999984626,4818870777846760452,10672985777354596110,8160829362700415204,10511192010793222401,11664113303315088409,4901046899544441877,1686341205905119174,2158421927352431286,6932250592372932954,7226469822008398208,290660156797592031,2370899879641046836,4759746529772987057,12628656580055044271,4774169152039698705,3765764933774557474,5521939965078987793,7057228645979930453,16516376961930682384,17617519950381908224,2158033556023735506,1184693116629737706,16147058399504293904,5004907635136323728,4847527369018050304,6944797259704221187,3463161953501275926,7124800596875080033,2158913729541026271,16082882288827105323,1346893940626689953,16181594953542316511,5767923651632295971,7124747390046707936,4901800816312685792,2368936470195106048,4630053507961844384,486424398858698756,8220773571799615038,13862187268086765430,17753296247894327305,16144912100167678237,306491481350266981,536691489322885232,64176587084882151,16168732366777221550,5107205253567094336,13875555542717435934,16146602109178680838,1010776933435203603,9079507538627585799,2157577585231805958,17294180320160112507,1126427031163083549,5364928488477165920,17327431849714256496,11664151786020985117,12817071782122877511,1225084662148100610,8174445713620562199,16082669216900322369,3540977339870419889,2451043543907762993,4517637823425274116,2604201115602076713,1013325381293293076,1013804554893135376,1467631152448863769,5484807935204910110,1184542705078050370,528987267691648256,3546234920179080691,17519847146157715770,3468018141361310749,16116757031769088560,1010214791465744833,2162024735479628033,2186794537725160961,14708175848994637056,210576258296128736,8134189747350960830,16102363212384003958,3251020389729828801,640098999564919522,1506174876860416674,2159202315527855607,3019425447751509837,215653123423400679,2163101598540766736,16216154937793383185,81452925209207042,17402959122403491857,17330797074760870941,12152743295512464413,1636694890071324689,4689056521639696151,2166906669626303108,3102442542595170730,1225566324023275745,797422114219274008,207448024396452319,8431150948325384208,2333673922345742592,2157402402256531712,6858170770104901740,4674754074385603255,10456727074203841300,1901208961373337890,432594131552244756,8206018383487962664,1315361158036213271,13969929382263972162,2306456623023034654,2491986148856028979,5790048519049081465,146316268991354640,2785150434]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_1 : List (List Nat) := [[w38,w76,w2,w1,w0,w4,w3],[w2,w36,w1,w0,w4,w3,w13],[w2,w1,w0,w5,w4,w3,w13],[w20,w2,w1,w0,w4,w3,w13],[w15,w2,w1,w0,w4,w3,w13],[w2,w23,w1,w0,w4,w3,w13],[w2,w1,w0,w4,w33,w3,w13],[w10,w2,w1,w0,w4,w3,w13],[w53,w2,w1,w0,w4,w3,w13],[w2,w1,w0,w4,w3,w13,w11],[w41,w2,w1,w0,w4,w3,w13],[w2,w119,w1,w0,w4,w3,w13],[w2,w119,w1,w0,w4,w3],[w42,w2,w1,w0,w4,w3,w13],[w42,w2,w1,w0,w4,w3],[w2,w1,w25,w0,w4,w3,w13],[w2,w1,w0,w4,w35,w3,w13],[w12,w2,w1,w0,w4,w3,w13],[w62,w2,w1,w0,w4,w3,w13],[w2,w1,w0,w4,w3,w13,w9],[w38,w2,w1,w0,w4,w3,w13],[w2,w1,w158,w0,w4,w3,w13],[w2,w1,w158,w0,w4,w3],[w56,w2,w1,w0,w4,w3,w13],[w56,w2,w1,w0,w4,w3],[w2,w1,w0,w7,w4,w13],[w2,w1,w0,w4,w3,w13,w73],[w6,w2,w1,w0,w4,w3,w13],[w6,w2,w1,w0,w4,w13],[w2,w1,w0,w108,w4,w3,w13],[w2,w1,w0,w108,w4,w3],[w170,w2,w1,w0,w4,w3,w13],[w170,w2,w1,w0,w4,w3],[w2,w1,w116,w0,w4,w3],[w342,w2,w1,w0,w4,w3],[w2,w1,w0,w160,w4,w3],[w586,w2,w1,w0,w4,w3],[w2,w1,w0,w4,w754,w3],[w118,w2,w1,w0,w4,w3],[w51,w2,w36,w1,w0,w4,w3],[w51,w2,w1,w0,w5,w4,w3],[w20,w51,w2,w1,w0,w4,w3],[w15,w51,w2,w1,w0,w4,w3],[w51,w2,w1,w0,w4,w33,w3],[w10,w51,w2,w1,w0,w4,w3],[w51,w2,w1,w0,w4,w35,w3],[w12,w51,w2,w1,w0,w4,w3],[w6,w51,w2,w1,w0,w4],[w2,w1,w370,w0,w4,w3],[w20,w2,w36,w0,w4,w3],[w20,w2,w1,w0,w4,w3],[w15,w2,w36,w1,w4,w3],[w15,w2,w1,w0,w4,w3],[w2,w614,w1,w0,w4,w3],[w2,w1,w0,w4,w760,w3],[w470,w2,w1,w0,w4,w3],[w559,w2,w1,w0,w4,w3],[w2,w36,w1,w0,w4,w3,w199],[w2,w1,w0,w4,w3,w199],[w443,w2,w1,w0,w4,w3],[w560,w2,w36,w1,w0,w4,w3],[w2,w36,w1,w0,w5,w4,w3],[w2,w36,w1,w5,w4,w3],[w2,w36,w0,w5,w4,w3],[w2,w36,w1,w0,w4,w3,w11],[w32,w2,w36,w1,w0,w4,w3],[w2,w36,w1,w0,w4,w3,w9],[w45,w2,w36,w1,w0,w4,w3],[w2,w36,w1,w0,w7,w4,w3],[w6,w2,w36,w1,w0,w4,w3],[w2,w1,w0,w5,w78,w4,w3],[w72,w2,w1,w0,w5,w4,w3],[w72,w2,w1,w0,w4,w3],[w20,w2,w1,w0,w5,w4,w3],[w20,w2,w1,w5,w4,w3],[w15,w2,w1,w0,w5,w4,w3],[w15,w2,w0,w5,w4,w3],[w2,w23,w1,w0,w5,w4,w3],[w2,w1,w0,w5,w4,w33,w3],[w2,w0,w5,w4,w33,w3],[w10,w2,w1,w0,w5,w4,w3],[w10,w2,w0,w5,w4,w3],[w53,w2,w1,w0,w5,w4,w3],[w2,w85,w1,w0,w5,w4,w3],[w2,w1,w0,w5,w4,w3,w11],[w41,w2,w1,w0,w5,w4,w3],[w32,w2,w1,w0,w5,w4,w3],[w2,w1,w25,w0,w5,w4,w3],[w2,w1,w0,w5,w4,w35,w3],[w2,w1,w5,w4,w35,w3],[w12,w2,w1,w0,w5,w4,w3],[w12,w2,w1,w5,w4,w3],[w62,w2,w1,w0,w5,w4,w3],[w2,w1,w120,w0,w5,w4,w3],[w2,w1,w0,w5,w4,w3,w9],[w38,w2,w1,w0,w5,w4,w3],[w45,w2,w1,w0,w5,w4,w3],[w2,w1,w0,w8,w5,w4,w3],[w2,w1,w0,w8,w5,w3],[w2,w1,w0,w8,w4,w3],[w2,w1,w0,w8,w3],[w2,w1,w0,w5,w4,w196,w3],[w2,w1,w0,w4,w196,w3],[w16,w2,w1,w0,w5,w4,w3],[w16,w2,w1,w0,w5,w3],[w16,w2,w1,w0,w4,w3],[w16,w2,w1,w0,w3],[w206,w2,w1,w0,w5,w4,w3],[w206,w2,w1,w0,w4,w3],[w2,w1,w0,w55,w5,w4,w3],[w2,w1,w0,w5,w4,w3,w26],[w2,w1,w0,w4,w3,w26],[w22,w2,w1,w0,w5,w4,w3],[w22,w2,w1,w0,w4,w3],[w98,w2,w1,w0,w5,w4,w3],[w2,w1,w0,w5,w7,w4,w3],[w2,w1,w0,w5,w4,w3,w73],[w6,w2,w1,w0,w5,w4,w3],[w92,w2,w1,w0,w5,w4,w3],[w20,w40,w1,w0,w4,w3],[w2,w40,w1,w0,w4,w3],[w40,w1,w0,w4,w3],[w20,w151,w1,w0,w4,w3],[w2,w36,w1,w0,w4,w3],[w2,w1,w0,w5,w4,w3],[w501,w2,w1,w0,w4,w3],[w2,w1,w0,w4,w402,w3],[w458,w2,w1,w0,w4,w3],[w2,w1,w0,w382,w4,w3],[w20,w2,w1,w0,w4,w3,w70],[w2,w1,w0,w4,w3,w70],[w133,w2,w1,w0,w4,w3],[w20,w2,w1,w0,w142,w4,w3],[w20,w15,w2,w1,w0,w4,w3],[w20,w15,w2,w1,w4,w3],[w20,w15,w2,w0,w4,w3],[w20,w2,w0,w4,w33,w3],[w10,w20,w2,w0,w4,w3],[w20,w2,w1,w0,w4,w3,w11],[w20,w32,w2,w1,w0,w4,w3],[w20,w2,w1,w25,w0,w4,w3],[w20,w62,w2,w1,w0,w4,w3],[w20,w2,w1,w120,w0,w4,w3],[w20,w2,w1,w0,w4,w3,w9],[w38,w20,w2,w1,w0,w4,w3],[w20,w45,w2,w1,w0,w4,w3],[w20,w2,w1,w0,w7,w4,w3],[w6,w20,w2,w1,w0,w4,w3],[w15,w44,w1,w0,w4,w3],[w2,w44,w1,w0,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_7_1 : LevelN true s11_T 7 s11_d_7_1 := levelStep_fast (nl := 1574) (nx := s11_x_6) (decHints s11_P 8022 [17370473334814941664,2157787329841892637,2490580617727439611,16245012905989496921,5827951559125863248,2168326959222825377,5787193781519507259,12613687415238686383,9288313964070244613,7748310217496662367,16072873530726291121,4598702443643928017,3493377213114218545,2931747299969148976,16275877771994491288,12641074155995297589,8277906428620932602,6999052777080140001,12546456945050116497,12757323460047363345,16106246374046371344,16275971798552743137,1537791316665079294,672815742199444779,1089294643692532997,1538971160847659509,17515366556160600853,18135963766423363357,12760718717410627357,2387436845334994450,17428738237641228769,12817656985626481174,17428688532783701491,16077333838564663048,11942010885802830577,1018131800535513626,1018132091193119199,12254629046010589489,11237008193397326338,11562886974668665786,5873223263998123536,16256043979948560801,1017516506904139633,16279701153537464923,17356603579744510241,17366688367001132806,12763455472367960741,2466040277482625570,4578906569059021940,2381877679124520435,144363884670693665,16796482426166971153,7030560431197566480,207053114680884399,7080294585156843061,8566254902758728098,1304378235136684257,6980908596795481625,17743647130227645974,7621768866684692954,2168234811244757570,5872941791449282327,1592176887673725345,16085515877362833265,3310444661331704066,16231220450934448544,16284204748986258096,206896332447795958,13972156040087612923,7578047824084282136,13946653589749940961,8579611373569369880,8591689609920083771,1691521685858148667,17577599867378626956,216193531688218141,14042552995881751263,1696749511460853528,10093571578738908663,2157521218282395415,15776591025257255886,1359862460591631091,16096197073805720372,1949483849640441618,2442394541564720465,5882033121048523045,68960398402589407,5787289507869354740,5934639158949597303,207958528078710021,12288786631146790658,9287075918010330017,4850116073125704159,3072953593115071059,17917865746455175200,1031500750321095213,16507130731484304049,5807766868478809504,6062653494237624144,17688716920961521035,1035739153683877661,3072900663997695234,5809679194077405919,9380418766171435541,504652275652076050,2675717089767458674,3472316154422496805,6658156830235164898,17827243125048776085,6422941304491323437,2512835982369622361,13992110235148750491,3127220376621247014,1537791325063419703,10747172991563854123,6220234491415712016,7783028750623565157,5787214104422854134,5868442111256946166,8207096868150514987,11593738199017554293,537431097966945573,5796197605267715333,6115978316757340222,13249607778285129758,13691988515100831219,1504250601986330667,2842200239143748071,16683368219646792362,7167262265265836978,8338730525318506326,8751675911143576503,16083817578408033367,446664654722250465,1525378401998921475,13570103101015966981,10511249549072749941,2158688046614559829,4350252608958362527,4494411158470866229,3665810447349767995,11288775811403034106,15428762547047409455,10511298806359845145,16116965448222940326,12948598941278207457,2443573530629748955,12948502236076249823,14526416532444764667,2479911136550627734,11705543116484155033,17320880868992873572,63774531191673645,8134182801959880194,12763455474807931136,2996345456183926546,7794431843879620905,3310759900419876550,7597904574033586448,11034075974117384342,1326823759591637218,3665685371102113270,4818609430096699183,3110699135893900946,17773012437795759818,10550992271982126621,18366206521942073102,16080770606166831802,3313808059445242114,1287853790059995777,3759928115308601186,8338198399114322438,8248098519297101425,4284958584798572830,4284958863329994117,2170860987793117815,12080808290963112671,8248097703191455655,18217587650330037799,17443091296915791389,176816802928661067,16289083219149452258,1233549455230370322,7649211857897013983,11666477675875311915,16225893001738482295,2612896381970089738,1216095115459588208,194425404472180752,8823245326370742273,1212363293102851552,1663922932832211313,3311009835269953303,1306380426854396308,16085524020437590418,10511965236991376450,10532109935740853785,17594996263768743714,10439696746348085473,373221394971959521,4798904141661423073,8580893682980713758,5995827626255939349,1526143114701304595,6003552469017112370,239498934687732306,3310753899129442786,16069126105159762501,1011341369455543634,1033951383037943378,8367127829214209504,8246109472250323060,1215992653794013410,658897875155037760,17443024228715659806,8443670967076676909,8799506048586547426,8246784878976858746,18037725289386627807,17645883091113391405,17369009445088187693,794129205625873709,5972067010913427200,16071958735351783841,1745499857069051730,16084738492441055967,36137509225462594,1663825548207018719,17393709963445103384,12151318742110905901,2693961166537367663,8515735278535761739,16225077574715797985,17402216966778888576,16068984427021181997,12780077945916889682,748406414976751344,9595786895876912389,3681036447544354065,1275976578424132865,13072811814270185813,157645991351561722,18023413405974994946,16078168915798251053,9630118913658057058,2167047455737373201,1751363082983452146,1018113076318245397,2453901184217318113,2751120007241683679,11679854675521315297,17447191393103528500,18023413405975041325,17880739064707360557,1019261809593524587,360929182812987989,6131498082114920229,2689227669999116049,3413522969628472031,17677207232734844164,4478742839393133827,4818607976482934305,2314900942012493358,17667042867994585706,2174221430415581919,1157719640980419295,1013325378276888318,17655568522011938327,16213268094022354733,3321932826044072111,63449715386278221,16222213780227039457,3473084888537694319,1159976100329227268,1288256061643298272,12682894118498422785,16222212315777338902,1247867636511937794,13691808251846332672,18307889918701859553,16213262600502472451,207620823104676128,11632816529480941825,76579945509552545,1143986053318770705,16658235442161782288,8277367694484496640,143579871422459391,2168217143494090256,16149923750866919648,2378183182083227680,2387190445999456545,1386563396459961312,95949560901337379,8507707689564987649,1238792337329553713,3459609161554399635,16095891653812957193,16001291881263334018,16237430557788605968,16233275370799759535,495780796156014897,135391530497147137,1550046623317352734,72339198183673872,229739518938394881,8659844887845700319,1256777537007779347,463665019818634772,1157495763646854208,1157448284442202449,15577384325164696853,10232425747813765121,16086720288784286431,1302687693123104914,16231220659960877587,16214085538501636401,3310482044222304560,17595810326852408121,2391729441121323309,5838160745232130353,10583230564228149329,217032613411479605,16092228847594763022,3569434689306711954,238131130264322835,758625583401918514,800113370481634801,72339344084103345,4468169033859129099,1216044604621774603,50348885280875540,3310444886423580145,4675020099712577753,2157406869301354516,3311937947507548093,19144756661714984,17546274109750566923,13274486832641410845,3323536537368728854,17411724510394723827,5345196213613570605,17772012491360579059,3797530840711330349,1515095691527561951,13266197698064068741,4579941379164412801,5859582816460158744,11736241105352465166,16107363958337494923,7353021363984924322,5838190601258995320,8101991611915530321,1518291905872334450,1663353385272128791,1274889786006533911,17894587305754190107,16072805779105000237,1445673147382502578,1688581447542485727,4013515618176471264,17513166360076803907,7933850364918602541,1258457715366238571,3508837077279329812,12889108696331498207,12889071239874416653,1153292387966339854,3311266325797566192,126908943498613516,13064383057332775726,16505135860680437254,17933464489385336321,3311073911262690349,1255428908721767260,1259932517742993771,14041964222142492144,17429213136721890073,4622026023106817069,4817776265004000320,1950920879966700255,1157671669985280257,16077288902003540192,3310199408361869250,2320445103186042909,3310228263104864050,3580608531468968013,15122835889483284915,143556636541055421,16070764176846738143,15194926146109966290,16073362533814689849,15194882366937889490,2221083079762324988,15194881328694694110,3311304615951261471,16347823518620971038,1159081926562033139,16347818162290496782,15050749579475619334,12262723412919648280,2751120948105117953,16086303590004424929,16347835792374040802,16009730301718572538,2162066543434658272,1027441105953894628,1950922524955198225,4847017794967830785,16226437430688089090,1293341299297026364,16077765865819542544,3311344061907029938,3581007439792972847,16362448341420937651,4688496890117697009,17500762766022931204,8011327817934303796,10606679907791770162,18010703197738429491,3954445297662275373,1445683791991271681,4666537426991156755,17649375991775408609,16105736922288422701,4463964653052178435,14064743973779419920,278945252771046190,12760390851859706628,2175574087350465329,2541175103883895519,12912421732100293442,6165496011046272500,5787243175898640465,278943270354039070,4470599843387280907,337981344319554564,17450887861030034948,5593417578963005,16177213008123211861,292752933497659456,224621558377878495,13542380017983287347,5854102418057335008,17430063140246433794,4630826626945700365,1006785474138988352,18370769193928914,17430056767401709121,4464264601419414573,288481080661373857,1216042337127433220,2165408847575773408,16089955129838408671,4674769743583203363,17356944295824736992,226269744459682365,16091992528911606751,2584872702730774051,16088005760197350408,6076838057255110947,412692846318843205,306491082269193536,5530207345904124942,18168610574039720927,17650238051351253565,1009108687601533757,158153825621770499,37494460329952046,3615829763236838916,16502597858401268703,3737809572801286929,1009000049087299058,12839201804753240139,9309333185262593204,3545797315319956227,12687271205072485875,16069695814756328196,2968962196620650547,4463668745705044275,4464126326629195683,364807185767608531,4467346388480492305,17294355836087492612,12889437570829679405,2513048440512200180,7715566953221526118,6070273075255833393,13777394368806720051,6356074441237004349,2584800322806364243,4890631028064584450,12867978156492071720,18001133091420388852,14140734673944385309,1886430761554558449,4631982460780076844,16147325373032297232,3311784956283071986,17599490115429593118,15005418094619771615,14696426725753216835,4463159449228611075,3836488899627272981,17677718214173605360,17893891439116576061,14065517592246719805,1956565515083135106,14451017522032754168,15721494742932053810,4504408210588940315,13559762071376868063,10245110684057943539,17500772845012311859,16086017701405974322,3311056942926790227,4463985589149163403,4464285348767068948,7196495184843235317,6214391770624966130,7196600738060164914,3231596902270059064,3107810726784737568,279834550758998498,16080224658129576927,2102600638696327122,4776598327257128704,4614341526898606658,2584789320673009684,856249086953905988,14217631562576560354,7196522826963937522,17450713941310586363,7196585276107140637,7196507850419154430,11398033288162917887,16078694192531037986,4464232571974054259,16295217483669775026,4613955514372469570,17429001069441073888,224619590662163757,17294745325431897586,2179838143183451453,7926874586189141728,3314759138361336836,74327013751459330,4785349499683841,16102407101743784927,1005594909164439667,3313024445027405810,16159162028622093290,6043553624089444419,8349395592905219843,15509830266338622970,593895670570447839,18084784435300352,7196546861939023620,9502357985261272574,1005525639928995587,15050801596107535346,5345196236563411004,4648198720724007075,216423694978647104,9502374778303430131,9502378076841459192,1009933320479768843,4466589926091206145,16186746431403581656,16153922444386643618,16210774963494862330,665955364885274784,4124719550656779231,18017315573696483828,17583448491530058378,9456979157414342445,1027067089422401008,17574802741486629088,5202651749394106685,16069690245242871872,2819572608397421171,9502329273202901262,2306409464987934241,162767432245850158,1004338047338168384,1473204512753770243,12889085917061691416,14041955323715041408,15194947428134425364,795747558372552184,16090011003067700191,4076847280053024403,4464039057845272051,5418525509287141224,4072160207637681119,3728468071321514339,17527204765718950879,3919221657947033389,17632499105131871731,17441942813634959677,17571143576184666429,4467451942170323261,13122191033107592041,16077348610436578913,3702886004850375874,4468660559082988511,11808213249545282527,17754495810436480498,11808199233256512061,694644109021429239,16074462774779618271,12687485687923481235,14573067857733559476,15877191958546668595,3310307215504076230,14041990739072835531,3311057096159342069,2584979590924656539,4464848299811009342,8349559626029850502,17741004478836391421,8509228505596406077,480757765020980854,12785085998676599115,12961084852683089412,7910252704532657697,12614140307180472028,4465181451296306793,14041990739138895721,18315564514830790141,9240811075089069643,17736265297540613087,17633443285350159165,4465373230446384189,3694145709154579243,12961081820693201887,5419435498231689987,16009721508368253752,4463966785623683299,17632492092720930791,2525946218430585405,17124499835881402591,1707954199086181882,1009936939475299147,12961160822064630577,12899510798130282553,17562699293006708212,233611527195984189,16090009226943542239,4518200368076553395,1113478733233381154,16090157769418507231,18103895123056440483,11471528017544917216,1009932770512366081,4464158222227414532,882127622520184965,16077292874260275232,17517944756271910835,5493812361501551677,4464030668986007024,17443916843633733756,4463685896032721981,5425672334889705404,16203743711512813312,3312502436588363249,16072998383400518758,16118152164133504482,11834891596004739331,16068988464295138271,6502624781181005699,9316540576846003702,1063939359474991376,12745201505393696542,12411815578081222468,4746868637674222303,2644934791845794783,3310956251106816224,1445114581242535755,1356673164290285326,4963319817753790206,16221476906865986334,1445117879718385112,6705322244485027598,2369175845356009441,6364813195858768097,4746534953565419606,8174386754138525973,16076358491961160049,4463420455230764755,17603115050900255117,16131117596406693181,16087108420133322451,16243127147980472803,16225974612243046720,1446025396813184496,18307664877415908686,8002351240468893707,5881149025382698517,8291526042805409041,1157848972426049553,16226805083608788481,11978997778090049536,16072785786028581855,14061559857461268307,16070165294951775742,12889669636485877683,1014455156231581202,2327815671025634834,207451473601102848,11632816529480941825,1225278238823285153,1157390200129720576,17356911310935027726,16248492618965610045,4463596100383543986,14979414493592018830,4904703414583279104,90389894232351761,77761238684196881,4612882304595132688,2598033834872160258,17357225083036508388,17357205282431769917,797334914088393517,231057192669638162,1591545350023168771,1684653441363088916,1446812045807039199,17441053318151082337,16096073854623206973,14267614604930281187,17572776547078680686,2739350431338460736,1347386831556436228,16230759683573268270,12673547101766147905,17357187713635917376,12745536856190430525,796596260621454100,63404305981241825,17299523622796321539,5828059505595865133,12807742495601524961,1013343000087957530,17338313965658043104,3473084764536242550,4463596581030190865,16257781310377353597,795716424059418353,861277145928839137,365140381041263327,17414924914401544047,16239153496032632637,5859465694009196032,1153207395099417056,1157442782656217312,13770848633778929936,3959193341293346309,1174894961289662177,16072802602416070878,4702093230958581971,4858842569510035809,288481271769805281,1861076322671866081,1202814323733400590,3464145652372411154,16280299296958465027,4464550764256236596,347126748359550381,6135255357870440964,17312119550677741649,7927461518973665357,2327782526979998943,9534687828145868816,16158920133049045983,1369416298638090307,5778173160344260097,6688935409308533765,16144001953306443806,1373621067662953250,7156220564760169216,158470808421651423,2419053048186155552,1375103337130541873,16083219666878608136,17583424097189823236,505774481275310157,3737847287982867203,16092291659778295059,16068876863088317651,3310239349461616562,11808212900671447163,4599265399587148562,806742477070449747,351143409882227679,1385425192050627385,382818083875589681,13856996270149853235,14574789953357864772,351011670854418441,424427999285482525,2469115254411641412,2163098961553067508,1172062618561511691,4899988146039419060,12971738301376442416,16073698962139267248,1014475540567900180,4833733774986383752,17745308709580636436,12961148650503020093,2612637399580409935,103563128921448258,16088211633804951620,5765733473412052228,1504129766609846315,360321320960855556,3317450740410213710,2224838778704762079,1154352313219225365,1681275690123530245,6133363175884937041,1518291791442498016,373237680468332560,1619086837]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_2 : List (List Nat) := [[w44,w1,w0,w4,w3],[w15,w150,w1,w0,w4,w3],[w531,w2,w1,w0,w4,w3],[w2,w1,w0,w4,w404,w3],[w459,w2,w1,w0,w4,w3],[w2,w1,w363,w0,w4,w3],[w15,w2,w1,w0,w4,w3,w61],[w2,w1,w0,w4,w3,w61],[w168,w2,w1,w0,w4,w3],[w15,w2,w1,w272,w0,w4,w3],[w15,w2,w23,w1,w0,w4,w3],[w15,w53,w2,w1,w0,w4,w3],[w15,w2,w85,w1,w0,w4,w3],[w15,w2,w1,w0,w4,w3,w11],[w41,w15,w2,w1,w0,w4,w3],[w15,w32,w2,w1,w0,w4,w3],[w15,w2,w1,w4,w35,w3],[w12,w15,w2,w1,w4,w3],[w15,w2,w1,w0,w4,w3,w9],[w45,w15,w2,w1,w0,w4,w3],[w15,w2,w1,w0,w7,w4,w3],[w6,w15,w2,w1,w0,w4,w3],[w2,w1,w86,w0,w4,w3],[w23,w1,w86,w0,w4,w3],[w1,w86,w0,w4,w3],[w210,w23,w1,w0,w4,w3],[w10,w2,w23,w0,w4,w3],[w10,w2,w1,w0,w4,w3],[w2,w23,w1,w0,w34,w4,w3],[w2,w23,w1,w34,w4,w3],[w2,w1,w0,w34,w4,w3],[w2,w1,w34,w4,w3],[w71,w2,w23,w1,w0,w4,w3],[w71,w2,w23,w1,w4,w3],[w71,w2,w1,w0,w4,w3],[w71,w2,w1,w4,w3],[w53,w2,w23,w1,w0,w3],[w53,w2,w1,w0,w4,w3],[w2,w1,w0,w4,w3,w300],[w444,w2,w1,w0,w4,w3],[w2,w23,w1,w0,w33,w3],[w2,w23,w0,w4,w33,w3],[w2,w23,w1,w0,w4,w3,w11],[w2,w23,w1,w25,w0,w3],[w12,w2,w23,w1,w0,w3],[w2,w23,w1,w0,w4,w3,w9],[w38,w2,w23,w1,w0,w4,w3],[w2,w23,w1,w0,w3,w73],[w6,w2,w23,w1,w0,w3],[w336,w2,w1,w0,w4,w3],[w10,w2,w1,w0,w33,w3],[w53,w2,w0,w4,w33,w3],[w2,w1,w0,w4,w33,w3,w11],[w32,w2,w1,w0,w4,w33,w3],[w2,w1,w277,w0,w4,w3],[w252,w2,w1,w0,w4,w3],[w2,w1,w0,w4,w33,w3,w9],[w45,w2,w1,w0,w4,w33,w3],[w2,w1,w0,w7,w4,w33,w3],[w6,w2,w1,w0,w4,w33,w3],[w2,w1,w0,w4,w761,w33,w3],[w2,w1,w0,w4,w3,w301],[w80,w2,w1,w0,w4,w33,w3],[w80,w2,w1,w0,w4,w3],[w2,w598,w1,w0,w4,w3],[w2,w23,w1,w0,w4,w3],[w2,w1,w0,w380,w4,w3],[w2,w1,w157,w0,w4,w3],[w2,w1,w0,w4,w33,w3],[w10,w2,w1,w0,w4,w3,w43],[w10,w2,w1,w0,w4,w43],[w2,w1,w0,w4,w3,w43],[w2,w1,w0,w4,w43],[w432,w2,w1,w0,w4,w3],[w10,w2,w1,w0,w4,w101,w3],[w10,w2,w1,w0,w4,w101],[w2,w1,w0,w4,w101],[w10,w53,w2,w1,w0,w3],[w10,w53,w2,w0,w4,w3],[w10,w2,w1,w0,w4,w3,w11],[w10,w32,w2,w1,w0,w4,w3],[w10,w2,w1,w25,w0,w3],[w10,w12,w2,w1,w0,w3],[w10,w2,w1,w0,w4,w3,w9],[w10,w45,w2,w1,w0,w4,w3],[w10,w2,w1,w0,w7,w4,w3],[w10,w2,w1,w0,w3,w73],[w6,w10,w2,w1,w0,w4,w3],[w6,w10,w2,w1,w0,w3],[w2,w611,w1,w0,w4,w3],[w2,w1,w0,w190,w4,w3],[w2,w618,w1,w0,w4,w3],[w2,w1,w0,w4,w3,w298],[w202,w2,w1,w0,w4,w3],[w53,w2,w1,w0,w4,w3,w11],[w53,w2,w1,w0,w4,w3,w9],[w38,w53,w2,w1,w0,w4,w3],[w2,w1,w660,w0,w4,w3],[w41,w2,w1,w0,w4,w3],[w2,w1,w0,w192,w4,w3],[w533,w2,w1,w0,w4,w3],[w2,w1,w0,w4,w765,w3],[w213,w2,w1,w0,w4,w3],[w2,w85,w1,w0,w4,w11],[w2,w1,w0,w4,w3,w11,w110],[w128,w2,w1,w0,w4,w3,w11],[w128,w2,w1,w0,w4,w3],[w41,w2,w1,w0,w4,w3,w11],[w41,w2,w1,w0,w4,w11],[w2,w1,w25,w0,w4,w3,w11],[w2,w1,w0,w4,w35,w3,w11],[w12,w2,w1,w0,w4,w3,w11],[w62,w2,w1,w0,w4,w3,w11],[w2,w1,w0,w4,w3,w11,w9],[w38,w2,w1,w0,w4,w3,w11],[w2,w1,w159,w0,w4,w3,w11],[w2,w1,w159,w0,w4,w3],[w2,w1,w0,w4,w3,w11,w26],[w168,w2,w1,w0,w4,w3,w11],[w46,w2,w1,w0,w4,w3,w11],[w46,w2,w1,w0,w4,w3],[w2,w1,w0,w7,w4,w11],[w2,w1,w0,w4,w3,w11,w73],[w6,w2,w1,w0,w4,w3,w11],[w6,w2,w1,w0,w4,w11],[w2,w1,w0,w75,w4,w3,w11],[w2,w1,w0,w75,w4,w3],[w2,w1,w0,w4,w3,w11,w301],[w202,w2,w1,w0,w4,w3,w11],[w125,w2,w1,w0,w4,w3,w11],[w125,w2,w1,w0,w4,w3],[w2,w267,w1,w0,w4,w3],[w41,w2,w1,w0,w95,w4,w3],[w2,w1,w0,w95,w4,w3],[w41,w2,w1,w189,w0,w4,w3],[w2,w1,w189,w0,w4,w3],[w2,w1,w0,w4,w397,w3],[w2,w1,w0,w230,w4,w3],[w2,w1,w0,w4,w3,w11],[w41,w32,w2,w1,w0,w4],[w41,w2,w1,w25,w0,w4,w3],[w41,w62,w2,w1,w0,w4,w3],[w41,w2,w1,w0,w4,w3,w9],[w41,w38,w2,w1,w0,w4,w3],[w41,w6,w2,w1,w0,w4,w3],[w2,w48,w1,w0,w4,w3],[w48,w1,w0,w4,w3],[w2,w1,w0,w74,w4,w3],[w2,w350,w1,w0,w4,w3],[w2,w1,w0,w4,w167,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_7_2 : LevelN true s11_T 7 s11_d_7_2 := levelStep_fast (nl := 1574) (nx := s11_x_6) (decHints s11_P 7230 [8463794241579021685,1503928445067537904,5619107910791327753,17501235877036482497,82435894190076237,13164039118541432031,17356928274355195414,72339159257268813,1157442769435840849,370666604071879443,563758674020053278,2185899614988534382,5025456717788357344,11936069605196750917,16153919354647365856,1009369688699494424,2656930270632420575,5618205625695673864,136676021421531026,136266892565407070,2310592969323312542,144412060549273056,319577456992469614,1009370357440578078,17307982032604843509,1176190515253668653,1374495840494683413,382917454638169603,8508836905253953541,2656851049187061232,15154039538731315211,1651802554202192566,28112357288781023,5618999932885532843,2464840092353519619,3696880249823307264,8047381399615508960,4230533845878840914,16091367055799607350,13177575367827457060,13846172767686154,1503938516769517579,63344870073310745,1300173457627078688,16070780058665803534,1600149027704345908,1672206625783480747,306773104190833120,1155759202837275678,148060295943947071,292172348978373855,72975975135124996,7011525178312163585,17407342685986049521,12331388004029620123,1374741447488443051,1888380069544440543,8940555745605391425,15154039016388694323,3675797952353309235,5616854126969297721,4675609652533859187,5619143093313012484,1166682227589046211,3810361042147794702,17397772533817737473,4675031279658455373,16216386870847103518,16083200911726403904,5616467100785901731,2469134862146155489,1959384919118314163,16083202220760253663,5616848567114346820,1275393017066610468,4962873625801855763,17789294693688040964,16171288400999306317,319700606082154514,17150039438337056257,288763768172027396,17671568880717390878,454303935725891917,22888557331739394,3521867903671546115,1554550026683237599,3545200513090117459,3511769770990982880,3593926242648896736,11529537063410856928,667904571330572444,930164085105182,16117156346138996514,48381787435113284,12685158235711287556,28233216104353274,956134341030895787,4962703869184197855,23889094288438783,16096675043723007199,16211619386474103332,5617677726394764786,3313434422558195731,3809772832951632070,16216911067295796733,16222213526564954491,63455426861130096,2369298991195160801,12961714054428238914,16227962535500783122,16231277986287275505,4625163041168744736,17501342324660248130,17384247793953106989,8151868756002432333,6115735796627816993,431808800173998632,16091891043665532127,16222213389122870100,2180272314212802883,45001928082776386,3161559993524442335,17429213201367612944,16254087120755348813,4593110735959162895,6115625670911516930,73832138395389465,4764263520740185104,16304160958746603074,16072805375374398017,17373854779309955668,16222213527420470861,16293533369772532000,2080908441760702017,1693660434515746561,1712176210204168720,4902933157437185,16069091003134382081,5617156751422923108,5616066035936403510,1746818412126986838,5616866283691569376,63761014157795174,11983499811357909250,3310463893501976897,1973948008358605180,17447444469473105119,5616590601433917245,135462315811463126,18260826618182641,16235780486399398402,1302120963573604104,144186519429648430,1832701598790193666,17501304948816617502,2297316631294072141,6777936272106250560,135389807680570372,1109257209266634859,72339143375327758,4939203533164881,17933370031445442817,1226406127850231629,177011674053133023,1303495082553388562,1161966170822087696,1451817298503996462,77139816254412286,1027455000107869230,1302683853444224066,4702040654200443922,7017418576761987808,2454868689789460801,4702148672368684529,4675318682214273553,2170777235074596388,17717446953196995108,8421535670423603021,1690220959340383733,2171267239822627137,16251043491025392100,18024796071780679,4688431165344858627,1157442765409227073,2162209741974016530,16159269193524461572,1609156218467651097,16073846583162968001,16222213528005505140,8308562725876838688,14712679724503720257,16430494070327886000,5497844141357335072,135676169239519748,2314889895005446686,2468575266215448050,3310181065887637280,2315417831952614572,4630828395675124226,9574643246995350532,10312664846999151616,7268570439851565098,16429382162381538371,6115648952647081730,2904242565885051479,5616026420681842912,1613659972650131991,14782793046159890,16079404138391330578,16314375364308763012,5616270517479604736,16183770962751131784,152560582067686929,2703652854779872270,2441045890775965733,16438176985921887776,4612845044072767239,4615699503231418848,2314885684965598212,2958341717102953472,16303641450713858626,4342629071613087219,2476764355433317436,2604191370045234674,3311287174043017794,5581331186133628140,1228920720731271650,2810377726623557543,8147590594935513344,1657606209277464993,1590914229678350711,783914452312580123,16149363103820611097,19386718957882875,6908554993588914436,4702113269514900496,3472332775676264718,289372239901549585,663242477232474404,16076479445636097028,306283275453866132,4612851644984410638,1446835336169603584,4846191019135419163,10727332703858069812,6332079012139324483,1188156387774959646,10902638420562932448,16081792822679912928,508345792248808596,1009191149930152193,302655992680615426,5620724190186998366,16074215685812663348,221538540057527956,16175045243522122318,16082363704835836195,1360185278792075668,1878611912974487026,17303920621916266787,1009369816324163917,5616551832622087682,189747759051051225,16160063421908910242,10727295047684079680,11605215548966845967,5616024065196441874,1009932398437728266,148058191222031364,3071466085418926606,16160046041223005184,2513037514116292634,72732856851251424,136266892028870926,1918816723864780292,720611262523774017,16160045821155388000,8509056724288163317,2976301718692959862,5354203421454898210,2454708233556282870,2449994094704214240,16072892830699167222,5616000232409023698,10727333486298285272,10727328611510398467,16213258542008893485,2369175845356007439,445304275680194785,1346824216343765160,7998922451771656190,279540803165045012,4630265566987421153,1153254716494188580,1736155317525354241,72076745314930945,16069685700142903553,148062043426914403,78431321294364958,5836947691912888363,15463604659687761,5616271314115428369,16108813885838848378,72868750185859492,2423341292819906817,292172194341982209,16150717564939419969,72344433430515184,423657337780118753,11880227321516458465,16216865232994909707,18309853011785027840,5619331379804114944,6994670832537440442,6994216523965264351,1157456796245778711,11880250748935561492,5617745764057440541,5617678660240802026,13033171807841747034,2306441155163660289,1157447029494779906,16074671840193470234,2064019806504361426,16070449715984835807,1165110622250989236,6115625515254419646,16257432460263247357,2169983912770601220,1708235499588177394,4552260017966682206,1215427139930832386,5618984763068059662,16213769665631740389,16215409331405971718,1842290010771885554,10466648116771549481,843544224192131105,5617133366278234256,4612882291378610567,216225426814852894,16145455359583010818,16230411498927751185,2387190381306519104,1447807083231451616,16222556437747130209,2387155475586952689,4661293981354538207,17528080456512113422,16269057880912612173,5616570658475340084,16283694575726498266,1010002725923914017,1216780169583583042,14186094614931444766,14171506357953510914,12102453109327012,17617524035921626335,16166882467891174221,17851389622295608824,7804166271903251277,16869923333444453599,2180270527165251585,11880326355315876576,1559616768498540558,16076096809286365200,17366757619672225520,2315660257787985453,16072719110639579360,2310369565379264196,362542106735072479,2387471827509337602,12745505998411781343,16158156731864588576,348148412096569379,16143801516812405258,16080685348156661537,293877479180998100,2162360050491080768,2182378859503308290,4468103535189959136,2275688911449595396,440792141422399786,16285063866350437386,4901044510691827712,15339099037401883616,17627824849588932087,5527288022038457677,2639289564859260672,16078055513626127874,10308159323750607028,3310896001340797450,16091047967627014167,16079235289602854131,2367853252120085188,8148159690178876639,1689206189028753175,16430276324378092351,4747076461559369200,1446803709104164418,6792103488069571604,4612939534229046064,1170951571959504770,298332817851683840,1449600811624828420,288481126240019492,5935183437686132752,16145932502186332197,2162853862243716598,5616521715034365444,4747390244243764782,4701830502544379457,7944983122586755646,1216660272089940288,2658495009167564578,3682611001864101902,17600704249881314342,4891547059209161549,4760659133484646722,16438772234050224654,1446803453231837489,4629737861586027074,7935381086549713172,16491921337947661364,423903527154233381,17375483316016268034,7072023675025780301,16223056771430998098,1659011392597135739,1661285164154490894,1451323021020373518,1013325378277457854,11034351391612178708,17877866512222592578,2396328493078140701,1635669992136581521,4759761729327730737,2874667714082824734,16071628392755684575,4774064135763536612,16213076314347819025,94626247254576642,1157707756385341456,16221405716778913808,2310628156849062146,1225278238838825249,1017215661727813888,16433916656450986016,1026892270273683744,16232138557153480770,4702293601747406322,4702061550293295393,18307664804013401108,2082034936196437006,16365590930406039342,8177465017074130497,6790125515192743539,5616902312983127263,6999459367997293310,2176049381604727603,820043793191629158,1204256285361856694,17800214913941048945,2812224356416425805,8579775204385343271,1692253335986468801,17343750408869321496,9682941712157646669,814955778211634955,4702144274315158497,7353030435625576929,18309825278862812171,17465274098251614472,16091378315539083085,5616578025767506420,4675372264678433423,2350683237122063908,16069481440418401056,14937861809663577603,4702899256246272738,5689417700691228001,4838028067610686529,2595202464356516366,423114339577193545,4901044518728762369,16096397386808628321,423114081934000901,6698348385183990788,4847038839823224309,17848997179756264944,423198030957932637,1310849175503766537,3819897879653704260,2522864838148105349,3896482649757196302,3680461645862199858,13861502418874467807,2316699780398396163,423114222983836448,3597306650863834015,98502365184852017,3685141734794064227,6322884565170086160,432964718770165334,2779589444185218822,3534009961754824736,3613085635930284833,6769814255993565985,50971018494226497,16145492694281685763,3310673562835099223,8051876530381709375,5623876491055071493,6770004680839881526,11808172364856767408,3706847281079513907,3757287821831312863,3710735141344777695,3709861337537405712,5617732853420791263,136061700098765778,7860434746242818819,6770653197847369183,4909822045556126705,1024625037618058786,3691330949399896843,3678036123172214239,16100691784701774603,1381218764104086053,2588507923576726419,2532472005224310239,9814200110571568907,13290788771707353139,3815357246756740992,12901459103086497267,807839639501332272,3557265456455769587,6771766631868526771,12031946125182623666,2342399189371037428,15989149816018051561,17500781395978200824,2180327783882088265,16088211702556496354,5349702506182813445,16110099749226223071,1289722879881923877,4905585554951651860,4774453502780835330,16087454080225518094,1315631702120607013,16073960760231989542,1027419080742874917,7121684105219031057,7367365777648903718,16304317265004660226,7089303613406052865,16087477297509424916,7160145422461310005,16081032613954931090,8019626040597806244,7858612180703997803,5617307247145078262,5671403317529277651,11808267892601143778,6769686898608037733,17465385269405549683,17171645603610989405,16303666383870278767,828765626107813681,10511977542808180191,8313066440175653186,16281044877426679604,18190002671135444079,1352027609018538013,17500780216556855986,4765170288129531723,2315486010813206004,423131786175657439,3909373249721769513,163295218771247459,12924753748206826243,4825692712737178628,3617202343870801426,2604261886216299554,16383518493601030926,6770093401440543044,5270368958378271987,4768820227306551842,794909381834526194,17528080428611625188,1157671876148126557,16128883388983599168,11699790961256238676,1395550598845620266,8926542248210316816,8133818552762302689,14430663907672662241,5034916718838580832,16226822679842643729,2765806408837436604,4043660852222440161,9331882021075645201,1166738736809054993,4775468231438832660,4926361048836256542,289398357597963743,1441050587917470499,16090821008666413859,16218691447230820677,1926662540053528833,279617094761455169,1157442702058455317,1157706654020605205,1923423304224407809,17717197081174138894,4521389732168797,1304380335408093697,76562362181685264,2161975215515767828,1895435863593666015,5196575622808396032,2388055972423746577,1244138106228130081,64177274282393876,4774063124546593828,7003908044606161422,8507707688491229505,4476879369901519153,17511099467894563396,2471673410817763901,2082034749685375492,4837747335164400862,314674610102475054,4730008803699934292,16160045917153583169,2428669394652767296,4485939015483277601,4702357125058536514,4923705575277133889,4688916970366829616,16438717265987388436,3694604492384593488,1158324505421405958,7016932534054415414,17785944119695188786,16096543527666312285,17753472744848248645,6927194168647311635,144227700615431647,17317993550203414048,16583451067583698269,16078998639680329249,308010874408276388,668185329085662687,2383074708979597892,3845495812815937012,2514176334662819314,13939076325828346406,8221172417117820696,1234709188695985175,6187680289126924519,16246487305436668021,9376882693978042754,16078574313219184095,6771127052806137685,11915951938473949061,17294912361990362914,17335726195343351613,18110626816231406413,6769518418466096477,9814337769443291861,2519022886979712817,4962741459237417625,3605762565884096817,6769805419337532639,7340589345712169478,17449514655116550657,2184246940278072925,1011831077353104864,4463069490028060161,2162411728428916768,1009090188136022500,73234089431458305,2162299558642843918,152569478477405682,1]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_3 : List (List Nat) := [[w2,w1,w0,w167,w3],[w2,w17,w1,w0,w4,w3],[w2,w17,w1,w0,w3],[w32,w2,w1,w0,w4,w35,w3],[w12,w32,w2,w1,w0,w4,w3],[w6,w32,w2,w1,w0,w4],[w2,w1,w0,w96,w4,w3],[w1,w25,w0,w96,w4,w3],[w1,w0,w96,w4,w3],[w172,w1,w25,w0,w4,w3],[w2,w1,w25,w0,w30,w4,w3],[w2,w1,w0,w30,w4,w3],[w2,w25,w0,w30,w4,w3],[w2,w0,w30,w4,w3],[w63,w2,w1,w25,w0,w4,w3],[w63,w2,w1,w0,w4,w3],[w63,w2,w25,w0,w4,w3],[w63,w2,w0,w4,w3],[w12,w2,w1,w25,w4,w3],[w12,w2,w1,w0,w4,w3],[w62,w2,w1,w25,w0,w3],[w62,w2,w1,w0,w4,w3],[w2,w1,w0,w4,w3,w240],[w203,w2,w1,w0,w4,w3],[w2,w1,w25,w0,w35,w3],[w2,w1,w25,w4,w35,w3],[w2,w1,w25,w0,w4,w3,w9],[w2,w1,w25,w0,w7,w3],[w92,w2,w1,w25,w0,w3],[w138,w2,w1,w0,w4,w3],[w2,w184,w1,w0,w4,w3],[w127,w2,w1,w0,w4,w3],[w12,w2,w1,w0,w35,w3],[w62,w2,w1,w4,w35,w3],[w2,w1,w0,w4,w35,w3,w9],[w45,w2,w1,w0,w4,w35,w3],[w2,w1,w0,w7,w4,w35,w3],[w6,w2,w1,w0,w4,w35,w3],[w2,w1,w0,w4,w768,w35,w3],[w2,w1,w0,w4,w3,w302],[w90,w2,w1,w0,w4,w35,w3],[w90,w2,w1,w0,w4,w3],[w2,w217,w1,w0,w4,w3],[w2,w1,w271,w0,w4,w3],[w2,w220,w1,w0,w4,w3],[w2,w1,w25,w0,w4,w3],[w2,w1,w0,w4,w35,w3],[w12,w2,w1,w0,w4,w3,w24],[w12,w2,w1,w0,w4,w24],[w2,w1,w0,w4,w3,w24],[w2,w1,w0,w4,w24],[w433,w2,w1,w0,w4,w3],[w12,w2,w1,w0,w4,w121,w3],[w12,w2,w1,w0,w4,w121],[w2,w1,w0,w4,w121],[w12,w62,w2,w1,w0,w3],[w12,w62,w2,w1,w4,w3],[w12,w2,w1,w0,w4,w3,w9],[w12,w45,w2,w1,w0,w4,w3],[w12,w2,w1,w0,w7,w4,w3],[w12,w2,w1,w0,w7,w3],[w6,w12,w2,w1,w0,w4,w3],[w12,w92,w2,w1,w0,w3],[w2,w604,w1,w0,w4,w3],[w2,w1,w223,w0,w4,w3],[w2,w617,w1,w0,w4,w3],[w2,w1,w0,w4,w3,w237],[w201,w2,w1,w0,w4,w3],[w62,w2,w1,w0,w4,w3,w9],[w2,w1,w0,w697,w4,w3],[w2,w1,w0,w714,w4,w3],[w503,w2,w1,w0,w4,w3],[w38,w2,w1,w0,w4,w3],[w2,w1,w0,w4,w774,w3],[w251,w2,w1,w0,w4,w3],[w2,w1,w120,w0,w4,w9],[w2,w1,w0,w4,w3,w9,w89],[w77,w2,w1,w0,w4,w3,w9],[w77,w2,w1,w0,w4,w3],[w2,w82,w1,w0,w4,w3,w9],[w2,w82,w1,w0,w4,w3],[w2,w1,w0,w4,w3,w9,w26],[w133,w2,w1,w0,w4,w3,w9],[w21,w2,w1,w0,w4,w3,w9],[w21,w2,w1,w0,w4,w3],[w38,w2,w1,w0,w4,w3,w9],[w38,w2,w1,w0,w4,w9],[w2,w1,w0,w7,w4,w9],[w2,w1,w0,w4,w3,w9,w73],[w6,w2,w1,w0,w4,w3,w9],[w6,w2,w1,w0,w4,w9],[w2,w1,w0,w14,w4,w3,w9],[w2,w1,w0,w14,w4,w3],[w2,w1,w0,w14,w3,w9],[w2,w1,w0,w14,w3],[w2,w1,w0,w4,w3,w9,w302],[w201,w2,w1,w0,w4,w3,w9],[w39,w2,w1,w0,w4,w3,w9],[w39,w2,w1,w0,w4,w3],[w39,w2,w1,w0,w3,w9],[w39,w2,w1,w0,w3],[w2,w268,w1,w0,w4,w3],[w38,w2,w1,w58,w0,w4,w3],[w2,w1,w58,w0,w4,w3],[w38,w2,w130,w1,w0,w4,w3],[w2,w130,w1,w0,w4,w3],[w2,w1,w0,w4,w398,w3],[w2,w1,w0,w290,w4,w3],[w2,w1,w0,w4,w3,w9],[w38,w45,w2,w1,w0,w4],[w38,w6,w2,w1,w0,w4,w3],[w2,w47,w1,w0,w4,w3],[w47,w1,w0,w4,w3],[w2,w1,w99,w0,w4,w3],[w2,w349,w1,w0,w4,w3],[w2,w1,w0,w4,w743,w3],[w2,w1,w83,w0,w4,w3],[w6,w45,w2,w1,w0,w4],[w2,w1,w0,w4,w68,w3],[w1,w0,w4,w68,w3],[w2,w1,w0,w4,w236,w3],[w169,w2,w1,w0,w4,w3],[w2,w1,w0,w4,w144,w3],[w244,w2,w1,w0,w4,w3],[w6,w2,w1,w0,w4,w3],[w2,w1,w0,w7,w4,w73],[w574,w2,w1,w0,w4,w3],[w2,w634,w1,w0,w4,w3],[w545,w2,w1,w0,w4,w3],[w2,w1,w672,w0,w4,w3],[w512,w2,w1,w0,w4,w3],[w6,w2,w1,w0,w4,w73],[w6,w2,w84,w1,w0,w4,w3],[w2,w84,w1,w0,w4,w3],[w6,w2,w1,w52,w0,w4,w3],[w2,w1,w52,w0,w4,w3],[w6,w2,w65,w1,w0,w4,w3],[w2,w65,w1,w0,w4,w3],[w6,w2,w1,w0,w60,w4,w3],[w2,w1,w0,w60,w4,w3],[w6,w2,w1,w59,w0,w4,w3],[w2,w1,w59,w0,w4,w3],[w2,w1,w0,w4,w3,w73],[w6,w92,w2,w1,w0,w4],[w2,w599,w1,w0,w4,w3],[w2,w1,w639,w0,w4,w3],[w2,w353,w1,w0,w4,w3],[w2,w1,w0,w677,w4,w3],[w2,w1,w662,w0,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_7_3 : LevelN true s11_T 7 s11_d_7_3 := levelStep_fast (nl := 1574) (nx := s11_x_6) (decHints s11_P 7203 [146930066428440820,289426910824993312,2346974171011257408,17591643375600362975,2158743605993660323,17591755164545834768,16078206784616920074,2910978063254823572,16087387851088338958,10727365689810568451,4675372215502692161,2620578650202400223,3199209084669797390,4755350269061850591,17327000470413075935,17444514976303843357,3989611095813921869,4464760338124763618,16328119965125500911,2523188223637053312,2605725868970869824,1460421780920352772,4774963582216822548,16079049291538162724,4645284835697378933,1459470325873975872,2171941690902963236,4779764810603976159,17591306727205527024,12845429300922721885,9088618233617067591,6770004070900389343,17303988801351131858,15288879557558679133,4911599664160054770,4775017230712954690,6273041783591816692,2162329117067839246,5859276582913790434,5765282769205023063,1009054828405542917,2162291743187607073,8493520023125128671,144648717729128204,161569613816128030,3315214345905766926,2699715558818579423,194883999135375872,9586048626459909,17316373896724895522,17824666852218232929,16147759749579431408,2368936148016947236,6768998331090741728,1009339646072522151,3315214947210092292,144693536564969954,17533642419717931614,8292540131789002000,6418437756080823061,1371395185389570,14186072756873720878,17644877125263875843,30170608398884679,4463665571275472916,4345394060752450294,17547677398419578401,16070283839295080541,16518641058213858165,397969393346289153,1009437450955152880,3315214346375847426,2847927902087893077,15194866253658268160,17332206451309207302,16078424090242734173,9646466637971325043,379780250348314106,4818887068598333504,2050790418246091330,5621202477804163088,2315659604252295684,16213206511400264160,16269356943028576512,63525649832206624,10326174370877210849,297475473424785633,3310190110046442500,72693394692038781,109738961554235141,11385678211544375934,72532849128971778,72428275088879937,6769719625202397473,16460104262328918264,6367509605871943169,16151562059193008864,16145651233364959316,10528854722042486263,2162853881340363236,2801374886791224836,16149435336880067808,16148184359036263975,16151843545413640224,16149386958961115168,382917456248848965,16069442872356511746,5615991072066763779,2455199903993029212,3323666558076593120,2450003680756367904,1288092569138233856,402473247921266731,136557009475334430,135703933485179486,6137245505591050894,2608743102082420226,4746840051602551776,9646433325403594782,690703575283965448,16502807921506059742,17354724490346431233,16090802776029853789,10799352690649205397,16077886012474875387,4827213250348060053,13668426939406278619,16285265640618844685,16285584558370189313,16343367269745253873,2317486772424520192,10799385676497166350,2453782157534830639,17362547406131821024,162771564442935370,5761059021259310,8246462415860934567,11922440697250188922,16105006783528034384,7223778562433632019,435301476153646580,3315459666083908577,76578861398867729,2369203869749166366,2162026961604309264,10799351401840242913,4701828667532132359,4899952558975567630,4757453833720906208,4612815423266959134,16086918539590577658,5616239552898548243,16158989143941113087,8538670370119836,8889544793743695364,16149417746623384032,25016218576494117,235105273641456470,16152826312548024942,662033156175563043,2640762506546520606,6768949685523794514,479034136108073562,5621336966986485808,2340286250338110978,12249969804603416362,188589213651714114,144250557016956674,136324744701152770,11538233952850543134,64176570646046208,11677273143005545086,4612499674926942757,6768945457328545806,2729214638173642938,136337273657557606,911379703557008897,6773946392509130207,18096475344994818,8536034599315046628,17792136621871535126,6773314741786124381,1009406513011237482,13790620202097986148,315601551088284256,6769543583858180100,6769477200843563111,307744795749515898,8436418931162350928,16146812111568245845,4464476866225525329,8493584680120288386,4980489021747965448,4612817760631944212,307054458371906549,7728180138911597632,7196475187758628884,3315227961017183808,1204113864325612291,16212976323832916750,5111603244062289410,1276171320988655633,1288047154569413134,4629894117243150382,73780550468654400,17331805061351202859,16151280690217909549,11385678211544400449,2823195588397637122,3333473058768814682,16193358699297787872,13105238384287174736,16167430357101388291,556110854922041274,292175484086519166,16527649763738640222,16149417745230872577,6126116234066615801,2689531745340096544,16070920823218074335,5616005729967164947,16079050262121079916,6769266506927786357,8889531985760214875,16285181181654069760,2308857730436914672,2308009217577694687,1012366396859740162,17699152055945732340,17383315030404356957,5171503463360492548,17501001749643353588,17993533675898174301,2044054493421677405,1216043230490022112,2180188479791429088,16437580285603030496,4629788733820595713,6769506177754538720,5932021221391654971,3089572974425167138,5827754539467661435,4277845564581757152,6770359259331925471,4746866438650877244,4992227121779302430,17305461527284942160,16151197166323630653,618645843809018002,6143438187172988158,163046442470088196,6774548527135973198,136266882165375460,4468333749737948462,2184844580673510902,4464194800819708895,12691184295702557778,16099346057080364535,5787346926506477509,39228316766482480,16088355578922881506,382251471407950277,12830194853770044383,17441882822247321095,2308576253954796125,9660699028433422,4467821519778628258,723423684857048578,557256542544593924,12730372090162962299,2354732012880034599,5921661429604842363,4626286923998067498,8881736711347129840,14258250218264266207,12827876677267206668,4983841730026671623,722280216422113310,2450164209460052996,17645142786158363690,337215474861394525,12000198786317182,6301945650198351364,163243903667958847,144675998160326145,16151705407164112654,17464404299156304713,2608901407802884653,2297113290362334944,135492825960681488,2368908101108621328,17734434244033124832,3314932872473095517,18303242417448574466,17443022871521788431,2784877282003664221,3807194311277534990,229734296003489891,144713472191373314,148058234375242242,9598593583131140638,153368815992845364,16150717869388391758,8436655318680014369,6124937696109548821,2440966530026968320,6004707880984737054,8120367472438476981,2513064667796086786,482729733554840032,16293461472588988720,16167377442168740145,1446183318982847250,72356927791569166,16221404007631957520,368736635263836195,12538318276893999374,7088105428258659929,2513041860355153958,16159724901716988640,16149996088018001938,16150154626834948130,9253678303207440,2440989345532172277,3089502475219296286,4170366626306085344,492545326368481310,7053514460394095166,7308839114787009884,17765959438249700917,15411093269583732061,2368152278077398843,3702857531296964400,441915851462923743,14075780004518761810,6220005308028050933,17743722893807580806,16564069992461913693,1042554586597848406,8102101556385116241,6653915707607904882,6302072400385504599,10727337152716756828,13144236982067285494,10258630096337786969,1600558362412834662,9045695866986259,6981435108543824674,16360226228502126387,16023241113485598193,18329074563531300339,1013325416964619795,1301563859031822352,16258097969731157489,2180866324040457792,4244043635700884278,16086354353604255502,17518824386895674629,17716936590203498333,17716932374695899940,7156557990360998758,6769441700587238879,6769526582205755956,1377753210900407199,16385132687312229142,6769982667346632177,17716988668913399007,2306408365210489662,6769809323447230562,3682323750145024798,18401129612638352863,2336791033564628703,7922965200155107123,7923908094704300880,17522125193007035248,2522899330590579261,2533845295247722207,3580831208763761887,2158123305521591935,1980772335051807656,7151139216749568735,5616930252076895731,15302663111513387964,14258179360648218079,7924843652335250228,495343654832365488,1082797964491295422,16564017574515433504,2452528719385720431,11026780014000431840,136055775987368421,2287017175801596222,2359112277145746384,17930483494824321513,17333895313615732057,155816208080282429,11808173644321251104,12713098754622709236,16069082467941746944,1009394415965439429,4714688276310617586,7206357547218179807,2315096636558175732,16150486615492264448,161568844805959718,3604593699379815970,155399334213916383,7090390491411374686,17610242648701792798,2170745251543699565,2748919845966798880,7921843937405966047,2369295757289643969,13105399452907200665,6948332315908595191,7066674920037682543,351196374569475574,3298006019984978437,495226238536574431,1648069119496449520,16079574870895108111,17420517516488364326,7922715639672511837,16023230145988076066,73992525625554399,16285581866981073411,1018683088324919956,1018700680743818975,17419929023181647344,14195872758933429252,12831426512690483713,4477070727281909282,17443010924763102704,546306653999493741,2450118727030523103,2340849192410148896,63615689258049568,2801065671535047106,2045309479451226568,3811698270626733555,17520746556953670174,16095288028057300573,17448851368702930419,16086331301134761309,4786748827127390998,7828909553414907615,14375239396774385375,2157723407827638513,17423906751093011128,16078356594833945197,5617964419536254610,17447286762873156212,2552962848638623837,1648092535948035551,3761737165016804896,1009369404474929155,54727039687749107,3626068540163219206,3705884318097158706,6782456352950412256,3481389028277613312,555595757698379248,6771830565355260192,3460880933553306301,2657177028955954676,7923520875422789664,16164102907977728002,76006137932472113,17336008416506545166,733525868640475485,2607025829953808942,2163160345130959428,217649452235167455,12714627077098583775,5939671931363094007,7148689430422959839,11803193499399357232,3702938572256337398,290164641331797812,2163900127468586928,18209706057071331850,9003911087769263197,15145036044654473290,423127594617997242,1010970990482586447,16509638782971048677,16501207612383159664,6291900666019643408,16068993338783891982,13043882540768671460,9470493736175666703,16158444107549863408,3953889129130755683,3842890858817007114,6126895596999875413,5430601560761499728,3594057555334345440,6769004656226857803,3953879081257272085,17357105433063681531,3551972259540296557,3665968665463087084,73464987945814832,9470490439178532575,7097114348898613216,855977559041630246,1635138729611890705,8930885593429250049,16221404007631954145,495165065344933360,103021920307645199,2607022806291588910,2306202407916143172,17693786419507359968,2440989343819508749,2171262935762133022,5774705579022905312,5932966943044994643,2449993600828790577,738013180851204707,1648071808164832224,11643773224165890,16197862347356700706,6136527149539385234,8061476674296885810,6944588137845088032,1472099698180648432,2676864510146388192,16069410023337510623,2738793365001602118,8627859917962879200,2836077499821554629,8226202341015836530,1040421078064631409,6301065873480353212,5618967171226423329,2474202807216251421,17830997712501076521,8247272753057989741,17839566443069916895,17475178186028299325,17449638909521672525,10532109907398707805,795785882207969058,9358254743646975793,2173428968646106924,2466289102639849267,4522461897842106547,16285209981906756575,2493971592453921073,18307893819521704595,1156879807095443466,4463368557460197904,3613085518631657812,16297965673490165289,207779115414203906,9535593210054142,10591699824518383327,16104905184677884434,5106837053170126406,12704081994758365487,2306654712095572512,2440966528672638431,2314885417098215454,2450061692581715982,3046367820397142528,2456396036164738878,17326741781869306336,4890629919911809053,5570372206057246202,13900250360888892930,3008658686305111673,17909006880270772046,17802983413681136717,16647321423515354477,508386010647623424,3310182072074766114,4962931939858440105,7922497284063158059,16078581996726482725,8594396352947812517,16328969378490308319,9358254742883805554,2813363777145291822,17315765021186409113,2612336562576572963,7308764967912469251,3738555184814369074,1681776773333786953,10452874595325054990,1852069067135459809,1030926150300209758,9614607489473616162,3977102882996684851,264373117061244801,12961132343416603871,16069568226171760956,135684982763958165,2980804845874585650,2314899436829942272,16072785279862049074,10528863759224408662,12961078412891259365,2440998140293303819,2491861827224217377,2306448453021991182,9189738154090510,358948696544952546,3253251557642141730,135673236030677006,2801307283439370782,12631356548719072,16330635256486354690,2440988382011195408,16150039124814941729,16153884106462088737,1227759772679151650,14226291977852354576,1300997210339606545,1300996996396548622,4760869964236382222,153124741557784802,136256849927211266,153197166502879283,63615741410280462,9079543881516007458,5620788476695675362,148058852848442882,148057134865449566,148058852851319054,16311476972134085440,157069507070942721,157065983383867424,16078240325833720430,7412687695461166678,16079577368549015072,17727318694775893554,3323663268100187757,7790794020571698399,1040580515229778663,8174990856813638252,8102574363907133040,10583215498482224672,2765820000530725004,3339101631766735522,7412682137427763739,3401026316762750501,17357472532491656974,3701380702482378061,16286818213017022498,18615002622910208,12102090164813033954,1951029583532842819,17448143463264760247,3187971575540073261,4912165912480665076,17645769588487214303,16085384382460863837,4632270481865586534,11880218812585071839,16082957080383344114,4761137608630608454,7412676651930260703,5064970811637948200,335076100082254559,5616624400137978082,4675373871703924779,3104914331370648130,16264307986163294510,5616517742174724352,16073664898174083029,2244445240844752067,5106907627303223838,16078731657148382755,6918129224056318054,16094807278912710310,3199490093205110868,7922643542185137375,16149909237926851265,590838026242895393,3567292766874574323,1445083880370962743,3554711211696059138,3271547581863550769,144645381889925632,4930861537007174158,18040841627263434978,7412678833723909599,2983317154912216352,8863682346489634288,17303466243957350624,16069414958253008493,2309139203975292469,1009370234696633858,5621932699570536933,16145675616176317778,16197281761087733233,14844503591530913569,16150436138282161631,16437584154801040886,3315262857559563777,18303242417448558082,13073369313595752960,301189280362792418,4933486709334729886,2842019983381264128,724639740892967234,153419744595018016,445295913397657672,8364391901727688994,2995491895170319380,4903894290746589920,1297112474125074466,3665967568459276768,1157719640275698208,1227070306108236032,1015858661720854784,161586290670768130,4621266064313984479,4467860336987553938,16145664414968719762,11952375302472221475,4995686065207062028,1009462896235663584,16151195233537849055,527941140275355]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7 : List (List Nat) := ((s11_d_7_0 ++ s11_d_7_1) ++ (s11_d_7_2 ++ s11_d_7_3))
theorem s11_l_7 : LevelN true s11_T 7 s11_d_7 := (LevelN_append (LevelN_append s11_l_7_0 s11_l_7_1) (LevelN_append s11_l_7_2 s11_l_7_3))
def s11_x_7 := toC16 s11_d_7
theorem s11_n_7 : 599 = s11_d_7.length := by decide +kernel
def s11_d_8 : List (List Nat) := [[w2,w1,w28,w0,w4,w3],[w31,w2,w1,w0,w4,w3],[w2,w1,w0,w18,w4,w3],[w19,w2,w1,w0,w4,w3],[w2,w1,w0,w4,w49,w3],[w76,w2,w1,w0,w4,w3],[w2,w1,w0,w4,w3,w13],[w51,w2,w1,w0,w4,w3],[w2,w36,w1,w0,w4,w3],[w2,w1,w0,w5,w4,w3],[w20,w2,w1,w0,w4,w3],[w15,w2,w1,w0,w4,w3],[w2,w23,w1,w0,w4,w3],[w2,w1,w0,w4,w33,w3],[w10,w2,w1,w0,w4,w3],[w53,w2,w1,w0,w4,w3],[w2,w85,w1,w0,w4,w3],[w2,w1,w0,w4,w3,w11],[w41,w2,w1,w0,w4,w3],[w32,w2,w1,w0,w4,w3],[w2,w1,w25,w0,w4,w3],[w2,w1,w0,w4,w35,w3],[w12,w2,w1,w0,w4,w3],[w62,w2,w1,w0,w4,w3],[w2,w1,w120,w0,w4,w3],[w2,w1,w0,w4,w3,w9],[w38,w2,w1,w0,w4,w3],[w45,w2,w1,w0,w4,w3],[w2,w1,w0,w7,w4,w3],[w2,w1,w0,w4,w3,w73],[w6,w2,w1,w0,w4,w3],[w92,w2,w1,w0,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_8 : LevelN true s11_T 8 s11_d_8 := levelStep_fast (nl := 599) (nx := s11_x_7) (decHints s11_P 2252 [14784802374579613006,2242178529322937131,8006308422261350170,9509328560641240862,574158313012826353,18090845224847865745,4543287319964098467,4581865047951482107,3238421360920679101,13902937442857325519,10470011664641494516,10794847868646454143,13362425483798318635,14924101305373349602,17581506617882711062,3454529397178183492,1005114930786214133,3527077940309142423,17762008788056877867,9040922751674633985,12103845695506571223,13533237651518061007,5917550137475813602,10439166362927452495,9065553152066944893,12848533284457486585,7130199946676613362,17987622669610972303,5724324414339656205,8120235332654616323,17811581155256503801,3527412233777887576,17590867604167159339,1007030464970455821,17748627917338771627,6453465097178242952,12699040374460381231,7938535468867834546,5704701263131883823,18092192698524343,4769163843907673924,4902255348125581535,3387585972877467392,13326400588280565514,15635529757820490992,13904630284667158159,17868306433714228730,1007390108997777972,17842432668639046541,17645869903890848420,1006307895346782132,1869168813751118368,16078414580298026482,1007152710945993184,6121204126989859360,3110745868111653675,1008331142760219897,10565337033681723262,16085162207523627231,18306552009593945824,17505737076059992287,17721910364492218125,8714711015750201101,17356766371239653519,18298370794858799002,8070978293768777485,134844234784013455,3467201715811508914,5773044725369928087,8078887735120492951,13330934359803165079,2160041030984790242,2160885454235361200,1288012029858058976,2157553084370643232,1158883130456846625,1801966638604177168,5845092053862781407,1734412588358701535,2159786160359543263,16221385724141887409,2157639796639473145,2157577170398867505,17312432846552035618,513937049928028701,17779383857974176619,13236324779246493543,16081065081254572726,13168770963805698337,2159119983228816886,2159369823947186080,18312163653404172210,16132489757893579293,2157560530386943777,3593664823578189603,16105749639937894901,10600903560287615777,18172551931811738079,16137274867394269981,2157859597834907713,4746605019900534580,10672959653743435254,18177055535734079967,18011053787625542685,5899474847584421149,5899527624103108083,17378010327059602934,15111017085664204061,1287768577324211999,16112185264802438643,1180470109116767825,2159777707867595231,2158739207141580598,1175177119187933542,16077093222955095695,11507292927699131137,4725997811603019257,2157588580214137311,17604115607435735494,16075350313462134301,16088108972390609521,2159038275349661041,8205374073840197495,18312163653403718329,959793735094297885,896743041071514207,8205531162010808799,2258863204971175695,12744911483251904346,134930208701481049,2440900549165571852,16111097669595633150,17618608649363522177,33809941783336989,2157234674907775455,16072363968045117608,2161307666275700097,12795253392390873080,12744932404995297042,11462250256193950746,2158174152064310780,2157638866084945753,10511288409309437941,2130729590274465274,16075930506311622441,17339385517092839201,16857331797886835229,2157828262573240865,16079998974809681754,763342865466411169,18026512099713916938,17352402326220831242,748124484222780189,4733003528133025268,2158397389979730607,16869906826745738442,2157443152913636848,2157254036908863738,4259824890538995513,2158827167885762032,2157553082990452587,2160776823861080459,17414045303222170011,12617661992483690013,2161360446196414740,2157718860290187259,3320491991279722284,1864735548763019903,3683366366269538783,4733015610709384689,8943569881689080287,16069015122861628913,14708176648808696513,18166956580506812895,9160833873875175007,4782581664049277760,15122892118556856799,2158511316337450819,4845719218372145741,2612783719967945535,17600944703094598130,2158397350051330077,4909565018321837916,2603798694424862498,1806701688899316500,1302697738199813934,13627322450453272857,15933165461313550737,3593609624556534161,15122968887697727253,17853932639716544927,5727472582123289793,16203828998961166278,11597017389102569419,2440720229302479740,11481960219792091634,17975545899774516734,16081960298616585501,17980052718720251361,18150033829587295773,16275932078407667229,17946595996973145598,10732605381222014749,17866306865092489695,17428749108203445021,1850815588204486137,1346858801854017835,16077284360541565337,18383129568783769073,2026040390459906545,1900407960653278708,1269755715654483758,16075372229191065823,11074222811115689601,17964909440840735919,13374669763054329818,2205078126771173778,206900164073958187,206917763294236315,16136447981902638589,16210933837206556690,9579995394797719436,16105749646065701516,16130237942615375201,1359851564124678337,12751273495524207345,3311292376398492661,13191851635742269265,16078413758531325698,16105204317019066864,3313262702552283410,1360053200124829633,16581683395638222607,16078585272061632288,1309967769809581537,2512772210542713840,17735983512909176580,3310176443923722797,3166066350249615490,11532041671156605940,12839193175536894650,2157488233052573178,326543890875277219,17331010185915659328,7934767302047962653,2512835066536734196,17519810753241898759,17299221102528950501,17334900740084142637,7146637782545941293,9452480758104404703,16089410793278616048,734895208635762994,3665883851477872831,3314142312693365004,2607007760986071027,6854272211890684639,6048579877203891460,15212592407452324319,2157230128323747588,53777866586801324,3310229242878299487,3312752528670453876,12881471346024771748,2157834517022203650,17358031792840241397,13766434098181633069,17439395643338730993,17599789116848870701,17446947173706494002,16132771207408733965,207031382847917921,6065769143504465957,13785553790036804799,13345623618973929311,10384898320003041538,17334448621692988921,16798428811025707805,8443669379353016577,17950786167707136144,14941827567517799725,11021929103006823872,1006869037000757084,10350729839036161119,18181840614901069248,16075350312656781853,13555258387911801473,18003977208881205727,11526169391659996461,1598203243488751099,17308142068147839711,4582785216228062253,7124507890889066224,3310549890047028726,18258401881581076390,16074805015572599597,3310553503317753698,3098599023984000807,6846233888817622517,9358204541629574640,17336896430495182320,17310694056110608941,6575064617795469179,16111661753126162191,2818674207020898032,16275895605497221872,7999511339262291450,13331621409000185744,3107095009141651858,3310402973954271531,10485188136151259400,13965587740272811790,17474806311835947771,2158668838568377512,2157989610241777444,3665685907064872731,11201260614343470577,13983567912356900654,16072945477214804217,10572529521374762114,11236726919213584169,8205370633264160526,17971664825759571444,13969931976750757933,9430324941286250797,6987654638712852376,3312840234751312607,3358227272542906710,146976177197335540,904945016240732448,316692268787298859,17964509127157358068,6565668643050656994,10511656814349393392,16073209489549320927,12506657651746080050,2936178672418733865,11885625236090183467,3311433116156046188,8731906363214197337,11037751571450572274,13343596779683524082,16099463967226667241,17780931974038735200,17356752483962207245,2440768450867432957,15572872955946147319,18166944417167580658,14264291863006094943,17954517867436374777,11049292750246606381,3310684320082529266,11498498052313901545,10494195335375806222,16846046431086305038,9185659519319872,2306410928946552466,10431513145758384617,2643648366]) s11_cfg s11_l_7 s11_n_7 rfl (by decide +kernel)
def s11_x_8 := toC16 s11_d_8
theorem s11_n_8 : 32 = s11_d_8.length := rfl
def s11_d_9 : List (List Nat) := [[w2,w1,w0,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_9 : LevelN true s11_T 9 s11_d_9 := levelStep_fast (nl := 32) (nx := s11_x_8) (decHints s11_P 40 [15936916556901739819,13204320675755073323,18356529105969594866,1083112547474280323,215926096289325562,4606369859290070975,20878902824444]) s11_cfg s11_l_8 s11_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 10 := lowSearch s11_B s11_l_9 (by decide +kernel)

def stop_T : Nat := 409607315940849166
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,3,11),(4,9,25),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (281470681808895,10,[5,0,2,3,1],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
def stop_Z : List SliceD := [(281470681808895,10,[5,0,2,3,1],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,3,9,10,12,13,17,18,19,26,32,33,34,35,37,39,40,41,42,44,45,48,49,50,51,53,55,56,58],[0,4,5,6,7,8,11,14,15,16,20,21,22,23,24,25,27,28,29,30,31,36,38,43,46,47,52,54,57,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,8,512,1024,4096,8192,131072,262144,524288,67108864,4294967296,8589934592,17179869184,34359738368,137438953472,549755813888,1099511627776,2199023255552,4398046511104,17592186044416,35184372088832,281474976710656,562949953421312,1125899906842624,2251799813685248,9007199254740992,36028797018963968,72057594037927936,288230376151711744]
def stop_QM : List Nat := [1,16,32,64,128,256,2048,16384,32768,65536,1048576,2097152,4194304,8388608,16777216,33554432,134217728,268435456,536870912,1073741824,2147483648,68719476736,274877906944,8796093022208,70368744177664,140737488355328,4503599627370496,18014398509481984,144115188075855872,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 17179869183 30 34 17179869184 (ofL [17179869185,4398046511360,1125899906908160,288230376168488960,4294967296,1099511627840,281474976727040,72057594042122240,1073741824,274877906960,70368744181760,18014398510530560,268435456,68719476740,17592186045440,4503599627632640,67108864]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_10 : List (List Nat) := [[w2,w1,w0,w4,w3,w800]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 1 [12286]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 409607315940849166
def wit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [12, 9]⟩, ⟨.or, [13, 11]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [15, 11]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 14]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 5) (p2 := 13) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127630__k13

theorem PEqualNP.Outside.V_meta_127630__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (409607315940849166 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (409607315940849166 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127630__k13.upper, PEqualNP.Outside.V_meta_127630__k13.lower⟩
