import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127069__k13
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
def w0 : Nat := 12297829382473034410
def w1 : Nat := 18374966859414961920
def w2 : Nat := 14757395258967641292
def w3 : Nat := 17361641481138401520
def w4 : Nat := 18446462603027742720
def w5 : Nat := 18446744069414584320
def w6 : Nat := 4278255360
def w7 : Nat := 12249977906276641280
def w8 : Nat := 9838263505978427528
def w9 : Nat := 6124988953138320640
def w10 : Nat := 12297679264776069666
def w11 : Nat := 187647121205930
def w12 : Nat := 18374966855136706560
def w13 : Nat := 225176545447116
def w14 : Nat := 8574984534393648896
def w15 : Nat := 18432388630850633676
def w16 : Nat := 18374966856562791680
def w17 : Nat := 9857404096456984780
def w18 : Nat := 2459565876494606882
def w19 : Nat := 18374686483949813760
def w20 : Nat := 47851476196393130
def w21 : Nat := 9847833801217706154
def w22 : Nat := 3674993371882992384
def w23 : Nat := 57421771435671756
def w24 : Nat := 18374966857988876800
def w25 : Nat := 723401728380766730
def w26 : Nat := 150117696964744
def w27 : Nat := 14699973487531969536
def w28 : Nat := 14757245141270676548
def w29 : Nat := 11574427654092267680
def w30 : Nat := 18422818335611355050
def w31 : Nat := 868082074056920076
def w32 : Nat := 12297829383899119530
def w33 : Nat := 280375465148160
def w34 : Nat := 12288259087233755784
def w35 : Nat := 18446744072277895850
def w36 : Nat := 4919131752989213764
def w37 : Nat := 18422817750069682722
def w38 : Nat := 3472328296227680304
def w39 : Nat := 12259548201515919906
def w40 : Nat := 12297641735351828480
def w41 : Nat := 14757395255545037004
def w42 : Nat := 15982393049595305420
def w43 : Nat := 3617008641903833650
def w44 : Nat := 11719107999768421026
def w45 : Nat := 18085043209519168250
def w46 : Nat := 18374779942438196480
def w47 : Nat := 6125138486719732992
def w48 : Nat := 778571665642490574
def w49 : Nat := 17216961135462248174
def w50 : Nat := 12297829379620864170
def w51 : Nat := 18446556061516125440
def w52 : Nat := 2863311530
def w53 : Nat := 67555025218437360
def w54 : Nat := 578721382704613384
def w55 : Nat := 4957412933946328268
def w56 : Nat := 5787213827046133840
def w57 : Nat := 6172840429334713770
def w58 : Nat := 18374966855992357632
def w59 : Nat := 48038393173158570
def w60 : Nat := 57421775713927116
def w61 : Nat := 13455272147882261178
def w62 : Nat := 13474975696904305408
def w63 : Nat := 18384537154654240546
def w64 : Nat := 18388477864458649392
def w65 : Nat := 18442521884633399280
def w66 : Nat := 2459565880202428194
def w67 : Nat := 2497847057451721386
def w68 : Nat := 6125139362893061580
def w69 : Nat := 9799982325021313024
def w70 : Nat := 12297679266202189602
def w71 : Nat := 13889313184910721216
def w72 : Nat := 18413248040372076424
def w73 : Nat := 150409754740940
def w74 : Nat := 281470681787050
def w75 : Nat := 18446744072277860898
def w76 : Nat := 4289396650
def w77 : Nat := 70369817935872250
def w78 : Nat := 15924971278159633664
def w79 : Nat := 18374966857988841984
def w80 : Nat := 18420464246856000162
def w81 : Nat := 18446744069425725610
def w82 : Nat := 1085086035472220160
def w83 : Nat := 3038287259199220266
def w84 : Nat := 3675142905464404736
def w85 : Nat := 14757395257822316680
def w86 : Nat := 18229723555195321596
def w87 : Nat := 18446650250148948650
def w88 : Nat := 2459565878776343074
def w89 : Nat := 5497853135693827148
def w90 : Nat := 18384537150946419234
def w91 : Nat := 18446687779573189836
def w92 : Nat := 18446742978492890880
def w93 : Nat := 281251638476748
def w94 : Nat := 71776119077928960
def w95 : Nat := 6182410724573992396
def w96 : Nat := 14719114078010526788
def w97 : Nat := 14757395259823292364
def w98 : Nat := 18374966855707140608
def w99 : Nat := 18422668217914390306
def w100 : Nat := 1426119936
def w101 : Nat := 768438411859724970
def w102 : Nat := 4919281870686178508
def w103 : Nat := 6149064807501791232
def w104 : Nat := 7378697629483820646
def w105 : Nat := 12316969972951591662
def w106 : Nat := 12320347724212513530
def w107 : Nat := 18389322300846680610
def w108 : Nat := 18446537661876225092
def w109 : Nat := 18446742978492825600
def w110 : Nat := 18446744069427953868
def w111 : Nat := 18446744073692839680
def w112 : Nat := 3435973836
def w113 : Nat := 281105609588650
def w114 : Nat := 1080863910820577280
def w115 : Nat := 1080880403494997760
def w116 : Nat := 3688504376926679856
def w117 : Nat := 3689292520605548544
def w118 : Nat := 9838263507974946696
def w119 : Nat := 14757395256676992068
def w120 : Nat := 17294086455919964160
def w121 : Nat := 17365598692207165440
def w122 : Nat := 18374742559042843392
def w123 : Nat := 18394107449893519172
def w124 : Nat := 18432388626572378316
def w125 : Nat := 18432388629420092040
def w126 : Nat := 18446518678120772352
def w127 : Nat := 150263725852842
def w128 : Nat := 47851480474648490
def w129 : Nat := 3675143635608845226
def w130 : Nat := 8588495539437336368
def w131 : Nat := 8608349214746279936
def w132 : Nat := 9838301035402668714
def w133 : Nat := 9847683537491853312
def w134 : Nat := 11683078652985254434
def w135 : Nat := 12297791853048793224
def w136 : Nat := 12297904441321516782
def w137 : Nat := 12731870419501494448
def w138 : Nat := 15914838024376868060
def w139 : Nat := 18389040823002136370
def w140 : Nat := 18422817751495802658
def w141 : Nat := 18422818334185269930
def w142 : Nat := 18446593444911478528
def w143 : Nat := 18446744072266754560
def w144 : Nat := 47851478478129322
def w145 : Nat := 71776995251257548
def w146 : Nat := 922126094231669964
def w147 : Nat := 1080869408378717440
def w148 : Nat := 3526372316402430192
def w149 : Nat := 3674993373023860480
def w150 : Nat := 8584554829632927522
def w151 : Nat := 8594125124872206148
def w152 : Nat := 9857254562875572428
def w153 : Nat := 12297679118747181568
def w154 : Nat := 13522827173100698538
def w155 : Nat := 14178673876263027908
def w156 : Nat := 14738254668489084040
def w157 : Nat := 18388477862143358256
def w158 : Nat := 18397485201154441040
def w159 : Nat := 18398892593229332480
def w160 : Nat := 18432201129758315844
def w161 : Nat := 18432388046735081284
def w162 : Nat := 18446500132451983906
def w163 : Nat := 4291624908
def w164 : Nat := 876173393868
def w165 : Nat := 877599448524
def w166 : Nat := 187501092317832
def w167 : Nat := 262705969688302
def w168 : Nat := 14073963587174450
def w169 : Nat := 19140591904642372
def w170 : Nat := 38281183809284744
def w171 : Nat := 57421772576539852
def w172 : Nat := 66992066674950382
def w173 : Nat := 67555027902832880
def w174 : Nat := 3098242271066139374
def w175 : Nat := 3674993374164728576
def w176 : Nat := 6125139070835285384
def w177 : Nat := 6125175870115086080
def w178 : Nat := 6148895926524396612
def w179 : Nat := 6148914689804861440
def w180 : Nat := 6148914691230946560
def w181 : Nat := 9870352142957185274
def w182 : Nat := 10127624197330734220
def w183 : Nat := 11595820078744772844
def w184 : Nat := 12249828374121348864
def w185 : Nat := 12297829382461893120
def w186 : Nat := 12307399677712313036
def w187 : Nat := 14757170082422194176
def w188 : Nat := 14757245142126362436
def w189 : Nat := 14757394382794277888
def w190 : Nat := 14770906264011328764
def w191 : Nat := 17072280789786094828
def w192 : Nat := 17149969068787297792
def w193 : Nat := 17207390840222969548
def w194 : Nat := 17651002172490708212
def w195 : Nat := 17866052336102733808
def w196 : Nat := 18226345803934399728
def w197 : Nat := 18374966859426103210
def w198 : Nat := 18388477863301003824
def w199 : Nat := 18389322297992282112
def w200 : Nat := 18413248038945991304
def w201 : Nat := 18432388630280199628
def w202 : Nat := 18442521884465624560
def w203 : Nat := 18446518895732466210
def w204 : Nat := 18446742978492847360
def w205 : Nat := 18446744069987246626
def w206 : Nat := 18446744072850558156
def w207 : Nat := 4287168392
def w208 : Nat := 730144505770
def w209 : Nat := 187647121227690
def w210 : Nat := 243868243123660
def w211 : Nat := 281470681795788
def w212 : Nat := 47851479048563370
def w213 : Nat := 57421773717407948
def w214 : Nat := 67555026560635120
def w215 : Nat := 70932776479359228
def w216 : Nat := 71777214289019050
def w217 : Nat := 2449995581255328256
def w218 : Nat := 3688504376909902384
def w219 : Nat := 3732415143318664140
def w220 : Nat := 5678562828153147086
def w221 : Nat := 5787355114290335952
def w222 : Nat := 5787368359969479900
def w223 : Nat := 6125138485293613056
def w224 : Nat := 6125139361466941440
def w225 : Nat := 6144129543616877892
def w226 : Nat := 6148820867675914240
def w227 : Nat := 8102099357864587376
def w228 : Nat := 9838263503696691336
def w229 : Nat := 9838263506548861576
def w230 : Nat := 9838263507119295624
def w231 : Nat := 9852337469565601978
def w232 : Nat := 9856278179370010824
def w233 : Nat := 9982943851654580874
def w234 : Nat := 12153149036796881064
def w235 : Nat := 12249790989299875840
def w236 : Nat := 12250052673067347456
def w237 : Nat := 12259548202942005026
def w238 : Nat := 12297679266202137378
def w239 : Nat := 12297828652328559104
def w240 : Nat := 12297828798357438498
def w241 : Nat := 12297829379609722880
def w242 : Nat := 12297829380182385186
def w243 : Nat := 12297829383618359022
def w244 : Nat := 14703351238792891404
def w245 : Nat := 14757244849212900352
def w246 : Nat := 14757432788391882478
def w247 : Nat := 14771750700680120490
def w248 : Nat := 15982393045874114560
def w249 : Nat := 16927600444109941482
def w250 : Nat := 17216811017765283430
def w251 : Nat := 17294102948594384640
def w252 : Nat := 17364467268972116730
def w253 : Nat := 17506321826814554866
def w254 : Nat := 17721934948970067440
def w255 : Nat := 18374873400926579200
def w256 : Nat := 18374910784321932288
def w257 : Nat := 18374966859428331468
def w258 : Nat := 18374967589559402410
def w259 : Nat := 18376947114216785928
def w260 : Nat := 18389040820720400178
def w261 : Nat := 18422724877122972330
def w262 : Nat := 18432107379212156928
def w263 : Nat := 18432238513153668932
def w264 : Nat := 18442521884549511920
def w265 : Nat := 2852170240
def w266 : Nat := 4278255530
def w267 : Nat := 4278255564
def w268 : Nat := 4281401136
def w269 : Nat := 4289396514
def w270 : Nat := 4291624772
def w271 : Nat := 730144475306
def w272 : Nat := 37529424297762
def w273 : Nat := 150117696973448
def w274 : Nat := 150117696995208
def w275 : Nat := 187651399417770
def w276 : Nat := 225176545460172
def w277 : Nat := 225180823650252
def w278 : Nat := 262559940800204
def w279 : Nat := 281251638454920
def w280 : Nat := 9570298091448866
def w281 : Nat := 13511005043687472
def w282 : Nat := 19140590478557252
def w283 : Nat := 22518892837523664
def w284 : Nat := 38281180957114504
def w285 : Nat := 47851479623453934
def w286 : Nat := 47888859591746218
def w287 : Nat := 48001009777805482
def w288 : Nat := 52355144544288954
def w289 : Nat := 57421191598331204
def w290 : Nat := 57421774290070254
def w291 : Nat := 57421774858276044
def w292 : Nat := 62205973575303168
def w293 : Nat := 67555028439711984
def w294 : Nat := 70369819278070010
def w295 : Nat := 70369821291366650
def w296 : Nat := 70932777888666876
def w297 : Nat := 70932779331529468
def w298 : Nat := 71776123356119040
def w299 : Nat := 71777214289018914
def w300 : Nat := 71777214291247308
def w301 : Nat := 721149894206818818
def w302 : Nat := 759431075163933322
def w303 : Nat := 792363939504523982
def w304 : Nat := 1075813776603614958
def w305 : Nat := 1083695196212432650
def w306 : Nat := 1085097073538173450
def w307 : Nat := 2464350951099802146
def w308 : Nat := 2495595223277773474
def w309 : Nat := 2497809674056368298
def w310 : Nat := 2518113565017252594
def w311 : Nat := 3602934678316659200
def w312 : Nat := 3674993374175869866
def w313 : Nat := 3674993375305596672
def w314 : Nat := 3679497040230888208
def w315 : Nat := 3684563667122271010
def w316 : Nat := 3688504378071742320
def w317 : Nat := 3688504379216804784
def w318 : Nat := 3689330050029789730
def w319 : Nat := 4539697694678990592
def w320 : Nat := 4899991162510656512
def w321 : Nat := 4923916827594409028
def w322 : Nat := 4966983229185606894
def w323 : Nat := 4968672104816067828
def w324 : Nat := 6076574518398440532
def w325 : Nat := 6124989245196096836
def w326 : Nat := 6125026336533673728
def w327 : Nat := 6147507294877799760
def w328 : Nat := 6148914690950186052
def w329 : Nat := 6149064808927911168
def w330 : Nat := 6158484985041911808
def w331 : Nat := 7407408515201656524
def w332 : Nat := 8574947150998295808
def w333 : Nat := 8575134652090613640
def w334 : Nat := 8575134798119501738
def w335 : Nat := 8575134944148389836
def w336 : Nat := 8589058497980823346
def w337 : Nat := 8597502876133128016
def w338 : Nat := 8598910270489755648
def w339 : Nat := 8599060534786042538
def w340 : Nat := 8608480056630015744
def w341 : Nat := 8608480567723325184
def w342 : Nat := 8622836010590042026
def w343 : Nat := 8632406305829320652
def w344 : Nat := 9291067801709084912
def w345 : Nat := 9838263505122776456
def w346 : Nat := 9838394347862163336
def w347 : Nat := 9847833802358574250
def w348 : Nat := 9857253686702243840
def w349 : Nat := 9869789184413698296
def w350 : Nat := 11024980115648977152
def w351 : Nat := 11538398307309101088
def w352 : Nat := 11596945995831746800
def w353 : Nat := 12249940522881288192
def w354 : Nat := 12249977903994905088
def w355 : Nat := 12249977906278869538
def w356 : Nat := 12249977906285554312
def w357 : Nat := 12249977906561858304
def w358 : Nat := 12249977907417509376
def w359 : Nat := 12249977907430878924
def w360 : Nat := 12249977907702726400
def w361 : Nat := 12249978490392193672
def w362 : Nat := 12252792698994076170
def w363 : Nat := 12259548198663749666
def w364 : Nat := 12259548783349770922
def w365 : Nat := 12288071586141437952
def w366 : Nat := 12288259088659840904
def w367 : Nat := 12297641881380716578
def w368 : Nat := 12297642465496268970
def w369 : Nat := 12297679264776060962
def w370 : Nat := 12297679266202189738
def w371 : Nat := 12297828798357447202
def w372 : Nat := 12297829381900372104
def w373 : Nat := 12302333050820930234
def w374 : Nat := 12321567108377804800
def w375 : Nat := 12321717518132545740
def w376 : Nat := 12321754755499010730
def w377 : Nat := 12587190073825341102
def w378 : Nat := 13455122030185296434
def w379 : Nat := 14468034567615334600
def w380 : Nat := 14482108531202509050
def w381 : Nat := 14700029562624999168
def w382 : Nat := 14754017507706719424
def w383 : Nat := 14757170374479970372
def w384 : Nat := 14757170958595522764
def w385 : Nat := 14757245141270659140
def w386 : Nat := 14757245142126318916
def w387 : Nat := 14757320200119158920
def w388 : Nat := 14757395258954271744
def w389 : Nat := 14757451334060670924
def w390 : Nat := 14770906264279768316
def w391 : Nat := 14771469220273079550
def w392 : Nat := 14771469222554815742
def w393 : Nat := 14771525306237779968
def w394 : Nat := 14771750482783227084
def w395 : Nat := 14772032181098302720
def w396 : Nat := 14902075604643794638
def w397 : Nat := 15046755950319947984
def w398 : Nat := 15987159432502824140
def w399 : Nat := 16071903458009734922
def w400 : Nat := 16204198715729174752
def w401 : Nat := 17153909778591706638
def w402 : Nat := 17197820544983690922
def w403 : Nat := 17207390839082101452
def w404 : Nat := 17307597460963651632
def w405 : Nat := 17316604797659443280
def w406 : Nat := 17339123139398922400
def w407 : Nat := 17447774138291909154
def w408 : Nat := 17678251712765609028
def w409 : Nat := 17844003494418358946
def w410 : Nat := 18084893091822203506
def w411 : Nat := 18085034379066405618
def w412 : Nat := 18374966858559310848
def w413 : Nat := 18374967585851615914
def w414 : Nat := 18374967586136832938
def w415 : Nat := 18374967732736155084
def w416 : Nat := 18374967735588290508
def w417 : Nat := 18377781652132396810
def w418 : Nat := 18378077429350272012
def w419 : Nat := 18384537152372504354
def w420 : Nat := 18384537735062006442
def w421 : Nat := 18386788988828188458
def w422 : Nat := 18388477861606479152
def w423 : Nat := 18389040821844490802
def w424 : Nat := 18389228770771053090
def w425 : Nat := 18389322083230547712
def w426 : Nat := 18397485198805594960
def w427 : Nat := 18397485201070553680
def w428 : Nat := 18398611856975790080
def w429 : Nat := 18398892596081502720
def w430 : Nat := 18422593451123684130
def w431 : Nat := 18422743568820648874
def w432 : Nat := 18422817603470360576
def w433 : Nat := 18422817604040785920
def w434 : Nat := 18422817750354899746
def w435 : Nat := 18422818331321958400
def w436 : Nat := 18422818331333099690
def w437 : Nat := 18427321418686018098
def w438 : Nat := 18432388046164612420
def w439 : Nat := 18432388627989550404
def w440 : Nat := 18432388630565416652
def w441 : Nat := 18442521884432069616
def w442 : Nat := 18445336641564975858
def w443 : Nat := 18445899635894321148
def w444 : Nat := 18446463333172183210
def w445 : Nat := 18446463479201071308
def w446 : Nat := 18446474328288463530
def w447 : Nat := 18446499986423095808
def w448 : Nat := 18446500132452040482
def w449 : Nat := 18446500716567536298
def w450 : Nat := 18446508962904746538
def w451 : Nat := 18446556425729360964
def w452 : Nat := 18446575191300466278
def w453 : Nat := 18446593590940366626
def w454 : Nat := 18446593808552043008
def w455 : Nat := 18446742978492834304
def w456 : Nat := 18446742978492838656
def w457 : Nat := 18446743124521722402
def w458 : Nat := 18446744069985018368
def w459 : Nat := 18446744071707461802
def w460 : Nat := 18446744072268982818
def w461 : Nat := 18446744072275667592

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
def s0_d_2 : List (List Nat) := [[w8,w49,w3],[w0,w2,w253],[w0,w2,w397],[w0,w2,w194],[w0,w137,w2],[w0,w191,w3],[w89,w0,w3],[w0,w379,w3],[w43,w0,w3],[w25,w56,w2],[w2,w249,w3],[w83,w2,w3],[w234,w2,w3],[w324,w2,w3],[w31,w38,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 15 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w8,w0,w2,w3],[w0,w2,w49,w3],[w18,w0,w2,w3],[w36,w0,w2,w3],[w29,w0,w2,w3],[w0,w2,w3,w45],[w25,w0,w2,w3],[w56,w0,w2,w3],[w0,w71,w2,w3],[w0,w2,w3,w86],[w31,w0,w2,w3],[w38,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 15) (nx := s0_x_2) (decHints s0_P 17 [12734510242861429262,28423090]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 12 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w0,w2,w3]]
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
def s1_d_1 : List (List Nat) := [[w0,w137],[w249,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w0,w49,w3],[w36,w0,w3],[w0,w71,w3],[w38,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,w2,w3]]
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
def s2_d_2 : List (List Nat) := [[w0,w2,w3]]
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
def s3_d_1 : List (List Nat) := [[w2,w253],[w396,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w2,w49,w3],[w18,w2,w3],[w2,w3,w45],[w25,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w2,w3]]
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
def s4_d_1 : List (List Nat) := [[w0,w155],[w44,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w29,w0,w2],[w25,w0,w2],[w0,w71,w2],[w31,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [12816]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 9404222468949967490
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,128]
def s5_QM : List Nat := [1,4,8,16,32,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 63 2 6 64 65 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w25,w8],[w18,w29]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w8,w0,w3],[w18,w0,w3],[w29,w0,w2],[w25,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 4 [272]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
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
def s6_d_2 : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 13599952493558414524
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,16,32,128]
def s7_QM : List Nat := [1,2,64]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 7 5 3 8 4681 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1 : List (List Nat) := [[w227,w2],[w89,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w8,w2,w3],[w36,w2,w3],[w29,w2,w3],[w56,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 2 [16]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [12816]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 202102117111825102
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,64,128,512]
def s8_QM : List Nat := [1,16,32,256,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 274160810678158286
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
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
def s9_d_4 : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [110]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 283168147373949934
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
def s10_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,32,64,128,256,512]
def s10_QM : List Nat := [1,16,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [110]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 552262331160725418
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (1085102592571150095,4,[3,0,1],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
def s11_Z : List SliceD := [(1085102592571150095,4,[3,0,1],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,32,128,256,512,1024]
def s11_QM : List Nat := [1,4,16,64,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [110]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 781386458359925464
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,5,[3,0,2],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(3689348814741910323,5,[3,0,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,4,6,7,9,11],[0,1,2,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,16,64,128,512,2048]
def s12_QM : List Nat := [1,2,4,32,256,1024,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_5 : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [3070]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 1781200831592798392
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,16,32,128,2048,4096]
def s13_QM : List Nat := [1,2,4,64,256,512,1024,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_5 : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [3070]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 1943895850660535034
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
def s14_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,16,32,64,128,512,2048,4096]
def s14_QM : List Nat := [1,4,256,1024,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [110]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 7990070607710678754
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,4,[1,2,3],true) := mkSlice (w := 1) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (14757395258967641292,4,[2,3,0],false) := mkSlice (w := 2) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (71777214294589695,3,[2,0,1],false) := mkSlice (w := 0) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SliceProp true s15_R s15_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s15_B s6_B s6_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,4,[1,2,3],true),(14757395258967641292,4,[2,3,0],false),(17361641481138401520,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false),(71777214294589695,3,[2,0,1],false),(1085102592571150095,3,[3,0,1],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_5
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(1,[(0,0,2)]),(1,[(0,1,2)]),(0,[(0,0,1)]),(3,[(0,1,2)]),(0,[(2,0,1)]),(3,[(2,1,2)]),(0,[(0,0,2)]),(2,[(0,1,2)]),(0,[(2,0,2)]),(2,[(2,1,2)]),(2,[(2,0,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,5,6,7,9,10,11,13,14],[0,2,3,4,8,12,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384]
def s15_QM : List Nat := [1,4,8,16,256,4096,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 17 17 127 9 7 128 72624976668147841 9223372036854775807 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[1,2,3,0,5,4,17,18,19,8,12,21,22,9,10,11],[13,14,20,23,24,25,26,6,7,15,16,27,28,29,30]]
def s15_d_1 : List (List Nat) := [[w134,w382]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_1 : LevelN true s15_T 1 s15_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 0) rfl rfl (by decide +kernel)
def s15_x_1 := toC16 s15_d_1
theorem s15_n_1 : 1 = s15_d_1.length := rfl
def s15_d_2 : List (List Nat) := [[w134,w2,w65]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 1) (nx := s15_x_1) (decHints s15_P 1 [6]) s15_cfg s15_l_1 s15_n_1 rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
theorem s15_n_2 : 1 = s15_d_2.length := rfl
def s15_d_3 : List (List Nat) := [[w89,w0,w27,w3],[w55,w0,w71,w1],[w134,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 1) (nx := s15_x_2) (decHints s15_P 1 [6]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 3 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w89,w0,w2,w3,w1],[w29,w0,w27,w2,w3],[w23,w29,w0,w2,w3],[w55,w0,w2,w3,w1],[w7,w0,w71,w2,w1],[w31,w7,w0,w2,w1],[w83,w0,w2,w3,w1],[w83,w0,w71,w2,w1],[w319,w0,w71,w2,w1],[w67,w0,w2,w3,w1],[w67,w0,w27,w2,w3],[w148,w0,w27,w2,w3],[w101,w0,w2,w3,w1],[w146,w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 3) (nx := s15_x_3) (decHints s15_P 22 [18086579622524249089,1263796355]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 14 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w8,w0,w2,w3,w1],[w29,w0,w2,w3,w1],[w7,w0,w2,w3,w1],[w0,w71,w2,w3,w1],[w0,w71,w2,w1],[w31,w0,w2,w1],[w0,w27,w2,w3,w1],[w0,w27,w2,w3],[w23,w0,w2,w3],[w0,w2,w120,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 14) (nx := s15_x_4) (decHints s15_P 197 [3473210057591885360,3828696532430033376,374433767440331723,3617475779758213040,1243990978917112587,16145701554312241172,10426361219584704832,1432332984479975723,12948325979802046526,2675793192128742324,6134553750700036416,5773796942482002122,16285583472762930523,3764453754707385857,4472678147824829228,18]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 10 = s15_d_5.length := rfl
def s15_d_6 : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 10) (nx := s15_x_5) (decHints s15_P 28 [827310173477875766,13477780589682629392,289]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_l_6 (by decide +kernel)

def s16_T : Nat := 9387333712645358150
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (71777214294589695,4,[1,2,0],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (1085102592571150095,4,[0,3,1],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (12297829382473034410,4,[1,2,3],true) := mkSlice (w := 1) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (14757395258967641292,4,[3,0,2],true) := mkSlice (w := 2) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (17361641481138401520,4,[1,0,3],false) := mkSlice (w := 4) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s16_B s5_B s5_L (by decide +kernel)
def s16_Z : List SliceD := [(71777214294589695,4,[1,2,0],false),(1085102592571150095,4,[0,3,1],false),(12297829382473034410,4,[1,2,3],true),(14757395258967641292,4,[3,0,2],true),(17361641481138401520,4,[1,0,3],false),(18374966859414961920,4,[0,1,2],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_5
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(4,[(0,0,1)]),(5,[(0,0,1)]),(0,[(0,1,2)]),(3,[(0,1,2)]),(5,[(0,0,2)]),(0,[(3,1,2)]),(3,[(2,1,2)]),(5,[(2,0,2)]),(1,[(0,1,2)]),(2,[(0,0,2)]),(4,[(0,0,2)]),(1,[(3,1,2)]),(2,[(2,0,2)]),(4,[(2,0,2)]),(5,[(2,0,2),(0,0,1)]),(4,[(2,0,2),(0,0,1)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,6,9,15],[0,3,4,5,7,8,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,64,512,32768]
def s16_QM : List Nat := [1,8,16,32,128,256,1024,2048,4096,8192,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 22 22 2047 5 11 2048 17600780175361 36028797018963967 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[2,3,1,0,4,5,12,18,8,22,14,20,6,7,11,23],[13,17,24,25,26,10,16,19,21,27,9,15]]
def s16_d_2 : List (List Nat) := [[w48,w8],[w48,w8,w0],[w48,w8,w2],[w48,w18,w0],[w48,w36,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [2827]) s16_cfg (LevelN_nil true s16_T 1) rfl rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 5 = s16_d_2.length := rfl
def s16_d_3 : List (List Nat) := [[w23,w25,w8],[w48,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 5) (nx := s16_x_2) (decHints s16_P 10 [10058706963727506187,155]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 2 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w25,w8,w2,w1],[w23,w8,w0,w3],[w29,w0,w27,w2],[w23,w29,w0,w2],[w25,w0,w27,w2],[w23,w25,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 2) (nx := s16_x_3) (decHints s16_P 57 [3715664194471598882,12279800717095542315,12066950486325686504,5461559456936737720,462014196343331675]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 6 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w8,w0,w2,w3,w1],[w29,w0,w2,w1],[w25,w0,w2,w1],[w0,w27,w2,w3],[w23,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 6) (nx := s16_x_4) (decHints s16_P 86 [72116225244794369,2314932856760638238,615774870663716958,13158176011357512706,899490538836967093,16509652950962576315,13164550898353246993,2067689884536]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 5 = s16_d_5.length := rfl
def s16_d_6 : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 5) (nx := s16_x_5) (decHints s16_P 28 [361140864874053897,4774406820560315410]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)

def s17_T : Nat := 9476281162516300674
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (18374966859414961920,4,[1,2,0],true) := mkSlice (w := 8) s17_B s4_B s4_L (by decide +kernel)
def s17_Z : List SliceD := [(71777214294589695,4,[0,1,2],false),(18374966859414961920,4,[1,2,0],true)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(0,0,2)]),(0,[(0,0,1)]),(0,[(2,0,1)]),(1,[(2,0,2)]),(1,[(0,1,2)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(1,[(2,1,2)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,7,8,9,15],[0,2,3,4,5,6,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,128,256,512,32768]
def s17_QM : List Nat := [1,4,8,16,32,64,1024,2048,4096,8192,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 10 10 2047 5 11 2048 17600780175361 36028797018963967 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,10,11,14,12,13,15,16,17,18,2,3,4,5,6],[7,8,9,19,20,21]]
def s17_d_2 : List (List Nat) := [[w137,w2,w30],[w182,w3,w30]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 2 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w0,w2,w194,w1],[w0,w137,w2,w1],[w0,w138,w3,w1],[w182,w0,w3,w1],[w0,w71,w86,w1],[w377,w2,w3,w1],[w44,w2,w3,w1],[w61,w2,w3,w1],[w233,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 2) (nx := s17_x_2) (decHints s17_P 2 [50]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 9 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w8,w0,w2,w3,w1],[w0,w2,w49,w3,w1],[w18,w0,w2,w3,w1],[w36,w0,w2,w3,w1],[w29,w0,w2,w3,w1],[w0,w2,w3,w45,w1],[w25,w0,w2,w3,w1],[w56,w0,w2,w3,w1],[w0,w71,w2,w3,w1],[w0,w2,w3,w86,w1],[w31,w0,w2,w3,w1],[w38,w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 9) (nx := s17_x_3) (decHints s17_P 42 [86178626186971905,7307935925676998971,12178163306892196609,1]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 12 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 12) (nx := s17_x_4) (decHints s17_P 25 [13406654242797937970,63071148334299576]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 9845581967043758242
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s18_B s5_B s5_L (by decide +kernel)
def s18_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,5,7,11,15],[0,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,32,128,2048,32768]
def s18_QM : List Nat := [1,4,8,16,64,256,512,1024,4096,8192,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [142]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 9852337469565601978
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,16,32,128,2048,32768]
def s19_QM : List Nat := [1,4,64,256,512,1024,4096,8192,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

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
def s20_d_3 : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 10083713430938749936
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s21_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s21_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s21_B s2_B s2_L (by decide +kernel)
def s21_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false),(12297829382473034410,4,[1,2,3],false),(14757395258967641292,3,[0,2,3],false),(18374966859414961920,3,[2,1,0],true)]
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
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(1,[(0,0,2)]),(0,[(0,1,2),(1,0,3)]),(1,[(0,0,2),(2,1,3)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[4,5,6,7,8,9,11,15],[0,1,2,3,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [16,32,64,128,256,512,2048,32768]
def s21_QM : List Nat := [1,2,4,8,1024,4096,8192,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 10 10 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,2,3,1,10,11,6,7,8,9,12,13,4,5,14,15],[16]]
def s21_d_2 : List (List Nat) := [[w8,w196,w1],[w148,w36,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_2 : LevelN true s21_T 2 s21_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [152]) s21_cfg (LevelN_nil true s21_T 1) rfl rfl (by decide +kernel)
def s21_x_2 := toC16 s21_d_2
theorem s21_n_2 : 2 = s21_d_2.length := rfl
def s21_d_3 : List (List Nat) := [[w0,w2,w196,w1],[w148,w0,w2,w1],[w0,w27,w196,w1],[w148,w0,w27,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 2) (nx := s21_x_2) (decHints s21_P 4 [38996]) s21_cfg s21_l_2 s21_n_2 rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 4 = s21_d_3.length := rfl
def s21_d_4 : List (List Nat) := [[w0,w71,w2,w3,w1],[w31,w0,w2,w3,w1],[w0,w27,w2,w3,w1],[w0,w27,w3,w1],[w22,w0,w3,w1],[w0,w2,w120,w3,w1],[w115,w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 4) (nx := s21_x_3) (decHints s21_P 19 [11684414773624056603,237166859]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 7 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 7) (nx := s21_x_4) (decHints s21_P 19 [2381174198391145278,24463586225]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 12166660041840568536
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (17361641481138401520,4,[3,1,0],true) := mkSlice (w := 4) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (71777214294589695,3,[1,2,0],false) := mkSlice (w := 0) s22_B s6_B s6_L (by decide +kernel)
def s22_Z : List SliceD := [(3689348814741910323,4,[2,0,3],false),(17361641481138401520,4,[3,1,0],true),(71777214294589695,3,[1,2,0],false)]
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
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(3,1,2)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,4,6,7,11,13,15],[0,1,2,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,16,64,128,2048,8192,32768]
def s22_QM : List Nat := [1,2,4,32,256,512,1024,4096,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 4 4 511 7 9 512 18049651735527937 9223372036854775807 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s22_d_3 : List (List Nat) := [[w315,w0,w3,w1],[w0,w2,w405,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 2 = s22_d_3.length := rfl
def s22_d_4 : List (List Nat) := [[w18,w0,w3,w1],[w0,w2,w3,w1,w30],[w20,w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 2) (nx := s22_x_3) (decHints s22_P 7 [1363161870]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 3 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 3) (nx := s22_x_4) (decHints s22_P 13 [16239419939727934510,3]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 12678952316413718516
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (14757395258967641292,5,[2,3,0],true) := mkSlice (w := 2) s23_B s0_B s0_L (by decide +kernel)
def s23_Z : List SliceD := [(14757395258967641292,5,[2,3,0],true)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,4,5,6,7,8,9,10,11,13,15],[0,1,3,12,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,16,32,64,128,256,512,1024,2048,8192,32768]
def s23_QM : List Nat := [1,2,8,4096,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_5 : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [3582]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 552497480620236168
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,24,28),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (1085102592571150095,7,[3,0,1,4],false) := mkSlice (w := 0) s24_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (3689348814741910323,6,[4,0,3,2],false) := mkSlice (w := 0) s24_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (18374966859414961920,6,[4,2,0,1],true) := mkSlice (w := 8) s24_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (3472328296227680304,5,[4,0,3],false) := mkSlice (w := 4) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (723401728380766730,4,[4,1,3],false) := mkSlice (w := 1) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6 : SliceProp true s24_R s24_T (1080880403494997760,4,[0,1,4],true) := mkSlice (w := 8) s24_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_7 : SliceProp true s24_R s24_T (1085086035472220160,4,[3,0,1],false) := mkSlice (w := 16) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_8 : SliceProp true s24_R s24_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_9 : SliceProp true s24_R s24_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_10 : SliceProp true s24_R s24_T (16557098929935,3,[1,3,0],false) := mkSlice (w := 0) s24_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_11 : SliceProp true s24_R s24_T (264913582878960,3,[1,3,0],false) := mkSlice (w := 4) s24_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_12 : SliceProp true s24_R s24_T (3674993371882992384,3,[2,0,4],true) := mkSlice (w := 8) s24_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_13 : SliceProp true s24_R s24_T (3689292520605548544,3,[0,3,2],false) := mkSlice (w := 16) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_14 : SliceProp true s24_R s24_T (11574427654092267680,3,[1,4,3],false) := mkSlice (w := 5) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_15 : SliceProp true s24_R s24_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s24_B s12_B s12_L (by decide +kernel)
def s24_Z : List SliceD := [(1085102592571150095,7,[3,0,1,4],false),(3689348814741910323,6,[4,0,3,2],false),(18374966859414961920,6,[4,2,0,1],true),(3472328296227680304,5,[4,0,3],false),(723401728380766730,4,[4,1,3],false),(868082074056920076,4,[0,3,4],false),(1080880403494997760,4,[0,1,4],true),(1085086035472220160,4,[3,0,1],false),(12249977906276641280,4,[1,2,4],false),(14757170082422194176,4,[0,2,3],false),(16557098929935,3,[1,3,0],false),(264913582878960,3,[1,3,0],false),(3674993371882992384,3,[2,0,4],true),(3689292520605548544,3,[0,3,2],false),(11574427654092267680,3,[1,4,3],false),(17361641481138401520,6,[0,1,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_15
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(0,[(2,1,2)]),(0,[(0,1,2)]),(0,[(0,0,1)]),(1,[(0,1,2)]),(1,[(3,1,2)]),(1,[(0,0,1)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(2,[(1,0,3)]),(2,[(2,0,3)]),(2,[(2,0,1)]),(1,[(0,0,2)]),(0,[(0,0,3)]),(3,[(0,0,1)]),(0,[(0,1,2),(0,0,3)]),(3,[(0,0,2)]),(9,[(3,1,2)]),(8,[(3,1,2)]),(0,[(2,1,2),(0,0,3)]),(15,[(0,0,2)]),(0,[(2,0,1),(0,0,3)]),(0,[(0,1,3),(2,0,4)]),(15,[(2,0,3)]),(3,[(3,0,1)]),(0,[(0,0,3),(2,1,4)]),(4,[(0,0,2)]),(0,[(0,1,2),(0,0,3),(2,1,5)]),(3,[(0,0,2),(2,1,3)]),(6,[(2,0,1)]),(8,[(0,1,2)]),(9,[(0,1,2)]),(7,[(2,1,2)]),(6,[(2,0,2)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[3,7,8,10,11,12,14,15,17,19,21,23,24,25,26],[0,1,2,4,5,6,9,13,16,18,20,22,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [8,128,256,1024,2048,4096,16384,32768,131072,524288,2097152,8388608,16777216,33554432,67108864]
def s24_QM : List Nat := [1,2,4,16,32,64,512,8192,65536,262144,1048576,4194304,134217728,268435456,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 48 48 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[8,9,3,4,7,1,10,0,25,2,13,5,6,42,26,44],[20,11,15,31,32,17,30,48,50,51,49,52,54,55,58,21],[23,53,60,61,57,59,64,24,28,56,62,63,65,67,71,72],[39,41,43,45,66,69,70,73,74,77,78,79,80,81,82,83],[12,14,16,18,19,27,29,35,36,38,47,68,75,76,84,87],[90,22,33,34,37,40,46,85,86,88,89,91,92,93,94]]
def s24_d_4 : List (List Nat) := [[w59,w8,w3,w46,w4],[w147,w8,w0,w46,w4],[w9,w135,w2,w3,w19],[w59,w114,w9,w2,w4],[w0,w2,w121,w46],[w0,w2,w252,w46,w4],[w147,w0,w2,w121,w46],[w132,w2,w3,w19,w30]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 5 [5218646036043]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 8 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w8,w0,w3,w46,w4],[w59,w8,w3,w19,w1,w4],[w59,w8,w3,w1,w4],[w18,w0,w121,w1,w4],[w18,w0,w251,w1,w4],[w114,w18,w0,w19,w1,w4],[w353,w0,w2,w3,w1,w4],[w7,w135,w2,w3,w1,w4],[w0,w375,w2,w3,w1,w4],[w9,w135,w2,w3,w1,w4],[w9,w0,w2,w3,w19,w91],[w9,w0,w2,w3,w256,w4],[w117,w9,w0,w2,w3,w19],[w82,w9,w0,w2,w19,w4],[w59,w9,w2,w3,w19,w4],[w114,w9,w0,w2,w19,w4],[w82,w177,w0,w2,w1,w4],[w40,w0,w2,w121,w1],[w147,w0,w2,w46,w1,w4],[w115,w0,w2,w46,w4],[w235,w0,w2,w3,w46,w4],[w59,w0,w2,w3,w46,w4],[w147,w0,w2,w46,w4],[w11,w0,w2,w121,w1],[w11,w114,w0,w2,w19,w1],[w326,w0,w2,w3,w1,w4],[w135,w0,w2,w3,w19,w1],[w286,w0,w2,w3,w1,w4],[w332,w0,w2,w3,w1,w4],[w132,w2,w3,w1,w30,w4],[w20,w132,w2,w3,w1,w4],[w132,w0,w2,w3,w19,w1],[w309,w0,w2,w3,w1,w4],[w59,w82,w0,w2,w1,w4],[w59,w114,w0,w2,w1,w4],[w59,w0,w2,w252,w1,w4],[w59,w8,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 8) (nx := s24_x_4) (decHints s24_P 158 [18132037580783462913,14629612097524650001,2501415345272662827,13245688180507195346,3684703131248734760,13668707477260311437,13124128041322066205,3768176857437224388,5098321121654017603,7245160455616980171,13309457157614493940,3292417442410914040,13907505705952291603,14117425059172389426,2966498357942]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 37 = s24_d_5.length := rfl
def s24_d_6 : List (List Nat) := [[w8,w40,w0,w3,w1,w4],[w11,w8,w0,w3,w1,w4],[w8,w0,w3,w19,w1,w4],[w33,w8,w0,w3,w1,w4],[w0,w2,w78,w3,w1,w4],[w18,w0,w78,w3,w1,w4],[w18,w40,w0,w3,w1,w4],[w115,w18,w0,w1,w4],[w82,w18,w0,w1,w4],[w18,w0,w3,w19,w1,w4],[w235,w0,w2,w3,w1,w4],[w7,w0,w2,w3,w1,w4,w91],[w117,w7,w0,w2,w3,w1,w4],[w82,w7,w0,w2,w1,w4],[w0,w42,w3,w1,w4],[w0,w374,w2,w3,w1,w4],[w9,w0,w2,w3,w1,w4,w91],[w117,w9,w0,w2,w3,w1,w4],[w82,w9,w0,w2,w1,w4],[w9,w0,w2,w3,w19,w4],[w177,w40,w0,w2,w3,w1,w4],[w177,w0,w2,w3,w1,w4],[w115,w40,w0,w2,w1,w4],[w82,w40,w0,w2,w1,w4],[w40,w0,w2,w3,w19,w1],[w33,w40,w0,w2,w3,w1],[w318,w0,w3,w1,w4],[w0,w2,w3,w46,w1,w4],[w0,w2,w3,w46,w4],[w11,w115,w0,w2,w1,w4],[w11,w0,w2,w3,w19,w1],[w0,w398,w3,w1,w4],[w82,w226,w0,w2,w1,w4],[w21,w0,w2,w3,w1,w4],[w135,w0,w2,w3,w1,w4],[w0,w2,w3,w19,w1,w91],[w0,w2,w3,w256,w1,w4],[w132,w0,w2,w3,w1,w4],[w0,w381,w2,w3,w1,w4],[w117,w0,w2,w3,w19,w1],[w0,w2,w121,w1,w4],[w0,w2,w251,w1,w4],[w82,w0,w2,w19,w1,w4],[w59,w0,w2,w3,w19,w1,w4],[w59,w0,w2,w3,w1,w4],[w114,w0,w2,w19,w1,w4],[w368,w0,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 37) (nx := s24_x_5) (decHints s24_P 1035 [97772103063705010,15861168676676842019,3679759826967175424,726099955729568480,4251679597054320656,3314899671790629435,12840390424050850811,1158234463894700075,86431655863910938,16144861370652426510,12817527329321259071,75999346998381312,2166252458385346830,1165887006119604235,1373036577124659214,3323694870972858643,626203417259286763,2369211216244629918,2166352451252893153,13993307599380942352,1298726839637835814,2022791805379158817,4800838860416401424,1599658656124864578,1157390162588310369,16158374366350008350,7053584808943948073,6985938230571966720,2605264283868638268,9449168711943338115,1237936347157848339,17853324521786839264,1082603375747337664,16168804685621354605,246333150680895736,2355578335857653430,3751044559352645600,16274904853336285489,7052749029494560305,16225907608638599392,135563191199470384,13692034686514225438,4800031412202767073,85006410089496640,139682232356614401,13631914352830384848,4766006537151841761,3459556449420839712,1360157472661304384,15218846078290894352,1288062548031049732,3685670592047210526,4157811059654210662,16307801835792576817,1228921814701519024,410356431468892384,923239861214776848,4675189601484517393,1419158426377838939,1418939633053285468,94841542393181198,776237694066627504,14135587784126161153,16213136646291332629,2233964844697166592,2170698538430824466,1220652524434755339,3961687230185888,1013326606883664609,1714958017537052896,7127823962707453454,4414685840965770011,2817956177325961766,2360416588982760974,16443994784392970724,13480087749652653607,1616254109023794017,13866495296043136542,1094956490203028847,75103104669650468,7052754724565753646,7353889201432416480,974520218437860123,9683942869382669526,1792487778103072324,4563471873]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_x_6 := toC16 s24_d_6
theorem s24_n_6 : 47 = s24_d_6.length := rfl
def s24_d_7 : List (List Nat) := [[w8,w0,w3,w1,w4],[w0,w2,w49,w3,w1,w4],[w18,w0,w2,w3,w1,w4],[w18,w0,w3,w1,w4],[w7,w0,w2,w3,w1,w4],[w9,w0,w2,w3,w1,w4],[w40,w0,w2,w3,w1,w4],[w0,w2,w3,w1,w4,w87],[w11,w0,w2,w3,w1,w4],[w226,w0,w2,w3,w1,w4],[w22,w0,w2,w3,w1,w4],[w0,w2,w3,w1,w4,w91],[w117,w0,w2,w3,w1,w4],[w115,w0,w2,w1,w4],[w82,w0,w2,w1,w4],[w0,w2,w3,w19,w1,w4],[w33,w0,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 47) (nx := s24_x_6) (decHints s24_P 775 [914758619523021653,2814483822850023675,2514418050261900062,507188749589143582,1323496500160758286,1576838216539832802,2162261488285326849,5912751390750416933,16505944513173606926,80538187889881616,1639311892726998273,8863367478137355038,17014924537114001531,8133519482680250524,18302925769944342752,18070710126362931973,10234644466495421568,8133537074903912385,16358197550997574624,16149223249904868865,6980893894839709235,7436114130158427669,13092211150432624700,63417644602212620,5490698287362453808,7138570774528216064,5621035548748863037,3316062206258184673,16172549673811238145,1519051249245233186,648801021524517502,1130700383720698128,16221404088417398801,1377771633614131203,17392339983431243295,508346067181494272,16146270049296993406,76333677233053201,16216901571955396894,1226507510289064224,16158370174274117664,351599631760494608,6655383594764161281,16213206053766226364,5625526185847230801,3320295395567736594,1157493342910550815,1156882005925698591,13970762070105071376,2355947745801194695,16285053503929639198,16153321297662894708,10417637378241661906,2820082346459475488,1242322282017112338,13263472481183801615,4350594913717521843,3242752123283189504,1324457507922445526,1445389467443602353,2771444926380392945,1270286231918748207,1153169092306358774,2166840417917672961,4616487246638944631,207448229507424320,2163383243277684240,1]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
def s24_x_7 := toC16 s24_d_7
theorem s24_n_7 : 17 = s24_d_7.length := rfl
def s24_d_8 : List (List Nat) := [[w0,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_8 : LevelN true s24_T 8 s24_d_8 := levelStep_fast (nl := 17) (nx := s24_x_7) (decHints s24_P 36 [10430872606063180981,10745159689890285257,16684761811453236165,41818316738]) s24_cfg s24_l_7 s24_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 9 := lowSearch s24_B s24_l_8 (by decide +kernel)

def s25_T : Nat := 9392118787250553414
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (281470681808895,7,[0,1,2,3],false) := mkSlice (w := 0) s25_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (18446462603027742720,7,[3,0,1,2],true) := mkSlice (w := 16) s25_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (17361641481138401520,6,[1,0,3,4],false) := mkSlice (w := 4) s25_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (71777214294589695,5,[4,1,2,0],false) := mkSlice (w := 0) s25_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (1085102592571150095,5,[4,0,3,1],false) := mkSlice (w := 0) s25_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (3689348814741910323,4,[4,0,3,2],false) := mkSlice (w := 0) s25_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (1095216660735,4,[1,2,0],false) := mkSlice (w := 0) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (16557098929935,4,[0,3,1],false) := mkSlice (w := 0) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (187647121205930,4,[1,2,3],true) := mkSlice (w := 1) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_9 : SliceProp true s25_R s25_T (225176545447116,4,[3,0,2],true) := mkSlice (w := 2) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_10 : SliceProp true s25_R s25_T (264913582878960,4,[1,0,3],false) := mkSlice (w := 4) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_11 : SliceProp true s25_R s25_T (280375465148160,4,[0,1,2],false) := mkSlice (w := 8) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_12 : SliceProp true s25_R s25_T (4222189076152335,4,[4,0,1],false) := mkSlice (w := 0) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_13 : SliceProp true s25_R s25_T (12297641735351828480,4,[1,2,3],true) := mkSlice (w := 17) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_14 : SliceProp true s25_R s25_T (14757170082422194176,4,[3,0,2],true) := mkSlice (w := 18) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_15 : SliceProp true s25_R s25_T (18374686483949813760,4,[0,1,2],false) := mkSlice (w := 24) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_16 : SliceProp true s25_R s25_T (14355442858917939,3,[4,0,2],false) := mkSlice (w := 0) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_17 : SliceProp true s25_R s25_T (1085086035472220160,3,[1,3,0],true) := mkSlice (w := 16) s25_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_18 : SliceProp true s25_R s25_T (3689292520605548544,3,[2,3,0],true) := mkSlice (w := 16) s25_B s6_B s6_L (by decide +kernel)
def s25_Z : List SliceD := [(281470681808895,7,[0,1,2,3],false),(18446462603027742720,7,[3,0,1,2],true),(17361641481138401520,6,[1,0,3,4],false),(71777214294589695,5,[4,1,2,0],false),(1085102592571150095,5,[4,0,3,1],false),(3689348814741910323,4,[4,0,3,2],false),(1095216660735,4,[1,2,0],false),(16557098929935,4,[0,3,1],false),(187647121205930,4,[1,2,3],true),(225176545447116,4,[3,0,2],true),(264913582878960,4,[1,0,3],false),(280375465148160,4,[0,1,2],false),(4222189076152335,4,[4,0,1],false),(12297641735351828480,4,[1,2,3],true),(14757170082422194176,4,[3,0,2],true),(18374686483949813760,4,[0,1,2],false),(14355442858917939,3,[4,0,2],false),(1085086035472220160,3,[1,3,0],true),(3689292520605548544,3,[2,3,0],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_18
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(2,[(0,0,1)]),(1,[(0,1,2)]),(0,[(0,0,1)]),(2,[(1,0,1)]),(2,[(3,0,1)]),(1,[(2,1,2)]),(2,[(2,0,1)]),(1,[(0,1,3)]),(0,[(0,0,2)]),(1,[(2,1,3)]),(0,[(2,0,2)]),(1,[(0,0,1)]),(2,[(1,1,2)]),(2,[(2,1,2)]),(1,[(0,2,3)]),(1,[(0,0,2)]),(0,[(0,1,3)]),(2,[(1,0,2)]),(2,[(2,0,2)]),(0,[(2,1,3)]),(1,[(0,0,3)]),(1,[(0,1,2),(2,3,4)]),(9,[(0,1,2)]),(11,[(0,0,2)]),(9,[(2,1,2)]),(11,[(2,0,2)]),(0,[(2,0,2),(0,0,1)]),(8,[(2,0,2)]),(0,[(2,1,3),(0,0,1)]),(1,[(3,0,3),(0,1,2)]),(11,[(2,0,1)]),(1,[(2,1,2),(0,0,3)]),(1,[(3,0,3),(2,1,2)]),(1,[(0,1,3),(1,2,4)]),(1,[(0,1,3),(2,2,4)]),(1,[(0,1,3),(1,0,2)]),(1,[(3,0,2),(0,1,3)]),(0,[(2,1,3),(0,0,2)]),(2,[(0,1,2)]),(2,[(0,0,2)]),(8,[(0,0,2)]),(1,[(2,1,3),(0,0,2)]),(0,[(2,0,2),(0,1,3)]),(1,[(2,1,3),(1,0,2)]),(1,[(3,0,2),(2,1,3)]),(0,[(2,1,3),(2,0,2)]),(2,[(3,0,2)]),(1,[(2,1,3),(2,0,2)]),(8,[(0,1,2)]),(9,[(0,0,2)]),(0,[(2,1,3),(2,0,2),(0,0,1)]),(15,[(0,0,1)]),(13,[(2,0,2)]),(13,[(0,0,2)]),(15,[(2,0,1)]),(14,[(0,1,2)]),(15,[(0,0,2)]),(15,[(2,0,2)]),(14,[(2,1,2)]),(12,[(1,0,1)]),(12,[(1,0,2)]),(11,[(2,0,2),(0,0,1)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,6,9,15,16,17,18,20,22,25,31],[0,3,4,5,7,8,10,11,12,13,14,19,21,23,24,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,64,512,32768,65536,131072,262144,1048576,4194304,33554432,2147483648]
def s25_QM : List Nat := [1,8,16,32,128,256,1024,2048,4096,8192,16384,524288,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 81 81 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[12,8,9,11,13,2,5,43,4,44,41,15,0,7,20,16],[42,46,14,19,23,6,83,81,82,85,86,26,32,84,87,37],[76,99,1,3,59,88,90,92,95,96,97,98,100,36,58,89],[91,93,94,101,18,21,27,31,57,67,75,103,108,109,111,112],[113,114,115,118,120,17,25,28,29,49,53,61,65,77,78,80],[102,105,107,110,117,119,127,22,30,33,34,39,47,55,60,63],[68,71,73,79,104,106,116,121,122,123,124,125,126,128,129,130],[131,132,133,134,135,136,10,24,35,38,40,45,48,50,51,52],[54,56,62,64,66,69,70,72,74,137,138]]
def s25_d_1 : List (List Nat) := [[w174,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_1 : LevelN true s25_T 1 s25_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 0) rfl rfl (by decide +kernel)
def s25_x_1 := toC16 s25_d_1
theorem s25_n_1 : 1 = s25_d_1.length := rfl
def s25_d_2 : List (List Nat) := [[w48,w307,w0],[w48,w321,w2],[w174,w0,w86]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_2 : LevelN true s25_T 2 s25_d_2 := levelStep_fast (nl := 1) (nx := s25_x_1) (decHints s25_P 1 [203]) s25_cfg s25_l_1 s25_n_1 rfl (by decide +kernel)
def s25_x_2 := toC16 s25_d_2
theorem s25_n_2 : 3 = s25_d_2.length := rfl
def s25_d_3 : List (List Nat) := [[w94,w48,w8,w0],[w94,w48,w18,w0],[w220,w2,w30,w4],[w48,w0,w42,w4],[w48,w154,w2,w4],[w48,w303,w0,w2],[w48,w0,w376,w2],[w48,w0,w2,w394],[w174,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 3) (nx := s25_x_2) (decHints s25_P 4 [50427900959]) s25_cfg s25_l_2 s25_n_2 rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 9 = s25_d_3.length := rfl
def s25_d_4 : List (List Nat) := [[w8,w183,w0,w1,w4],[w48,w8,w0,w1,w4],[w25,w29,w2,w63,w4],[w25,w0,w2,w399,w4],[w18,w183,w0,w1,w4],[w48,w18,w0,w1,w4],[w220,w0,w2,w1,w4],[w48,w9,w0,w2,w4],[w48,w22,w0,w2,w4],[w94,w48,w0,w2],[w25,w21,w2,w417,w4],[w134,w2,w3,w30,w4],[w83,w178,w2,w3,w1],[w145,w83,w0,w2,w3],[w67,w178,w2,w3,w1],[w145,w67,w0,w2,w3],[w0,w2,w3,w408,w1],[w101,w178,w2,w3,w1],[w145,w101,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 9) (nx := s25_x_3) (decHints s25_P 35 [10577756716831732767,15837922703674685931,5414023908158485713,176972867901487]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 19 = s25_d_4.length := rfl
def s25_d_5 : List (List Nat) := [[w8,w29,w0,w191,w1,w4],[w89,w8,w29,w0,w1,w4],[w8,w29,w0,w1,w15,w4],[w23,w8,w29,w0,w1,w4],[w20,w25,w8,w2,w1,w4],[w25,w8,w0,w1,w15,w4],[w23,w25,w8,w0,w1,w4],[w349,w0,w2,w3,w1,w4],[w304,w0,w2,w3,w1,w4],[w0,w244,w49,w3,w1,w4],[w0,w2,w401,w3,w1,w4],[w29,w0,w2,w3,w63,w4],[w29,w0,w2,w63,w4],[w25,w0,w2,w3,w63,w4],[w25,w0,w2,w63,w4],[w25,w0,w2,w78,w4],[w18,w89,w0,w3,w1,w4],[w18,w89,w29,w0,w1,w4],[w20,w18,w29,w2,w1,w4],[w23,w18,w29,w0,w1,w4],[w23,w25,w18,w0,w1,w4],[w18,w55,w0,w3,w1,w4],[w18,w0,w96,w3,w1,w4],[w0,w2,w3,w407,w1,w4],[w146,w18,w0,w3,w1,w4],[w310,w0,w2,w3,w1,w4],[w323,w0,w2,w3,w1,w4],[w29,w0,w96,w2,w1,w4],[w29,w34,w0,w2,w1,w4],[w183,w0,w2,w1,w4],[w29,w39,w0,w2,w1,w4],[w25,w55,w0,w2,w1,w4],[w25,w0,w96,w2,w1,w4],[w25,w67,w0,w2,w1,w4],[w25,w34,w0,w2,w1,w4],[w48,w0,w2,w1,w4],[w25,w39,w0,w2,w1,w4],[w25,w21,w0,w2,w1,w4],[w25,w21,w2,w1,w4],[w146,w0,w2,w3,w30,w4],[w0,w96,w3,w86,w1,w4],[w83,w0,w2,w3,w421,w4],[w83,w0,w2,w3,w1,w450],[w83,w0,w2,w3,w1,w87],[w83,w0,w2,w3,w1,w91],[w67,w0,w2,w3,w1,w449],[w67,w0,w2,w3,w1,w87],[w67,w0,w2,w3,w1,w91],[w351,w39,w0,w2,w1,w4],[w301,w39,w0,w2,w1,w4],[w302,w0,w2,w1,w4],[w101,w0,w2,w3,w1,w446],[w101,w0,w2,w3,w1,w87],[w101,w0,w2,w3,w1,w91],[w134,w0,w2,w3,w1,w4],[w308,w0,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 19) (nx := s25_x_4) (decHints s25_P 284 [4616307548377858112,13039814621362445127,13527441851409957185,6561365026579789239,651221752220790794,13837187703727093295,1010899819360440066,359063871470961668,8282366285619409927,13096420838152082433,1010424591585107644,91955753332184229,13356634776351801664,16815400429774741437,513957128674761666,8574979169897612752,17344491410841193472,3536085172377268529,8898399086134423883,17739996905732190705,12880242551078837378,10790783078021815045,3105992807631379465,13024342275070802609,17383908585826074834,114]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 56 = s25_d_5.length := rfl
def s25_d_6 : List (List Nat) := [[w227,w8,w0,w2,w3,w1,w4],[w8,w29,w0,w2,w3,w1,w4],[w8,w29,w0,w2,w1,w4],[w25,w8,w0,w2,w1,w4],[w20,w8,w0,w2,w3,w1,w4],[w8,w0,w3,w1,w15,w4],[w23,w8,w0,w3,w1,w4],[w53,w8,w0,w2,w3,w1,w4],[w0,w2,w400,w1,w4],[w0,w2,w49,w120,w3,w1,w4],[w53,w0,w2,w49,w3,w1,w4],[w0,w2,w3,w63,w4],[w0,w2,w78,w3,w4],[w18,w29,w0,w2,w3,w1,w4],[w18,w29,w0,w2,w1,w4],[w25,w18,w0,w2,w1,w4],[w18,w7,w0,w2,w3,w1,w4],[w20,w18,w0,w2,w3,w1,w4],[w23,w18,w0,w3,w1,w4],[w18,w0,w2,w120,w3,w1,w4],[w53,w18,w0,w2,w3,w1,w4],[w0,w137,w2,w1,w4],[w53,w36,w0,w2,w3,w1,w4],[w89,w0,w2,w3,w1,w4],[w29,w0,w2,w191,w1,w4],[w89,w29,w0,w2,w1,w4],[w20,w29,w0,w2,w1,w4],[w29,w0,w2,w1,w15,w4],[w23,w29,w0,w2,w1,w4],[w25,w7,w0,w2,w1,w4],[w20,w25,w0,w2,w1,w4],[w25,w0,w27,w2,w1,w4],[w25,w0,w2,w1,w15,w4],[w23,w25,w0,w2,w1,w4],[w25,w22,w0,w2,w1,w4],[w182,w0,w2,w3,w1,w4],[w55,w0,w2,w3,w1,w4],[w0,w27,w2,w3,w30,w4],[w0,w156,w2,w3,w1,w4],[w0,w2,w120,w3,w30,w4],[w0,w2,w406,w1,w4],[w0,w96,w2,w3,w1,w4],[w0,w42,w3,w1,w4],[w17,w0,w2,w3,w1,w4],[w17,w0,w3,w1,w4],[w352,w0,w2,w1,w4],[w23,w9,w0,w2,w3,w4],[w83,w0,w2,w3,w1,w4],[w233,w0,w2,w3,w1,w4],[w67,w0,w2,w3,w1,w4],[w34,w0,w2,w3,w1,w4],[w39,w0,w2,w3,w1,w4],[w0,w2,w404,w1,w4],[w21,w0,w2,w3,w1,w4],[w101,w0,w2,w3,w1,w4],[w146,w0,w2,w3,w1,w4],[w362,w0,w2,w3,w1,w4],[w0,w244,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 56) (nx := s25_x_5) (decHints s25_P 1545 [167212900155454981,6126174378626465877,1446799364847624608,16258242378801974046,6392037310464183216,10380259566314789040,16279124467458851081,3549140058499646705,2472108134752460834,8868427397439048448,63334223639261794,154826931572728086,18002214493689897062,6965944025626227218,2485443707066845955,16285827701311335969,13556471544206905856,15907244057672667680,802236904086427318,6774788451939008226,16180906031234293996,14701244529581883937,11553145483475820864,1445667192052515041,2169068219310743060,13048072992374526316,1015302362679062617,16231327014013749616,2396218555242832241,2599215934950354979,5098426837727388208,8872901597652397583,15119182087206265410,3395194815207880376,5720119292665856041,5706254456844132930,1288062572729400851,7066273099020427585,154828851427609349,18186140088023506961,459895340621738224,6542355912154023694,16153182472665100625,1516024298300394001,1237098255361499217,17361620319560839408,11939409860838228011,72586739392254202,8074976319951868174,11911768204292895712,16474449601945799168,6565694236085195168,12746412972327505681,17319468867303047445,1010409606358260514,1445040854959940858,16231255499477118992,1216003033628991748,135461210711717753,4702568359283399825,275792962699202049,10376842399791014129,3390655339056857344,3283124263390806515,8174305983012722037,10923323530472289521,12895152983184918295,10481847284543346073,4365330306397475044,4823486082575677837,1010233416135186809,1081111302583025951,1225053869737812472,279505163092261199,1446814399485526366,2163141853272158465,5905927069189083137,459378955173708016,16154465396013964302,2464351917080444976,1167277093589942529,85871944886260756,14812603266324287725,1384068398960357552,1576328120369274910,17298151354669261121,6125145130869788432,14047029827711537408,16145932558836917046,63368222998543890,423691589492269502,1153450649969361121,80502810798841886,16257432812922331438,1014454636676980225,3521868649032856544,483206931484377859,16163723628170644331,1288083175955827120,12745299169381338671,16153008819746582281,1360105276887343633,626246785125466747,3738003221556736526,4701497291900322577,27286444339997454,12331964133550260380,229689422419927552,1090137333675860145,76617419319194423,16298532910851425087,17753492320947340976,3509161089348214576,6048862499725571598,16144895260347085024,81660591394042677,17294421880855834974,153125114645442688,14988262962775598622,12759455189269818894,4539889009115923636,1593714308490052279,1028534717854553073,11315592357939732758,7072373277609451563,1216024882124280032,220061617590846219,4545853872298569731,9080113382245710874,3509256149640889185,3]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 58 = s25_d_6.length := rfl
def s25_d_7 : List (List Nat) := [[w8,w0,w2,w3,w1,w4],[w0,w2,w49,w3,w1,w4],[w18,w0,w2,w3,w1,w4],[w36,w0,w2,w3,w1,w4],[w29,w0,w2,w3,w1,w4],[w29,w0,w2,w1,w4],[w25,w0,w2,w1,w4],[w56,w0,w2,w3,w1,w4],[w7,w0,w2,w3,w1,w4],[w0,w2,w3,w1,w30,w4],[w20,w0,w2,w3,w1,w4],[w9,w0,w2,w3,w1,w4],[w0,w71,w2,w3,w1,w4],[w38,w0,w2,w3,w1,w4],[w0,w27,w2,w3,w1,w4],[w0,w2,w3,w1,w15,w4],[w23,w0,w2,w3,w1,w4],[w22,w0,w2,w3,w1,w4],[w0,w2,w120,w3,w1,w4],[w53,w0,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 58) (nx := s25_x_6) (decHints s25_P 1158 [10139121786018685154,4735126312886515910,1953345249740618811,3209689660970295826,7696954888578340017,16407284404175659618,2646648409587596128,2389953510836943675,9245857127621271870,3522531850940703309,15861603237546407138,4477619139407692277,10096556631147417125,1360679922400682605,945687668729956306,14119596737629237793,8880581389124227554,9358855088320353250,16222682799819068703,1216553657561060272,2748926481543626258,70667034255691302,9287849683934319179,3524082209751466510,1766453083897381096,9621956099344898856,9417326716403122453,1444601177726878990,9824621626301409323,9664585046413934817,13533739934803855919,1207212579626277915,4666872847531969489,5820159046665378769,2242442060559700350,15055845880262496024,1099283986176341007,15055898657688711500,1209235960196309985,9084374053473357838,1014454636643909144,1009650801863168488,1730795163864728066,12804016316096380974,63474737820597268,1576447962604757262,1224998755285389812,15911408869894525152,16258541115903373324,216332142816530722,3666300988073111809,16148551551057740001,3832577779249057328,1374499146096840709,17420330109534071579,3535520390267797808,1372244401224532416,16226754441652542979,16214083661297757988,3319171702702609665,16158371059017638203,16230411074549101045,6990218845394886915,16281271513621857826,1323496312498467371,153598484459240192,12839233733208842766,16285594604814867970,63616515293975056,2162257866844668130,568024072800316933,4539925296320864830,1009948838064185604,12861139207033063439,12947850157686272010,16144877036434890755,152571197788200480,18099191884694949408,22784985401328098,12835555948504227891,3323693773877177895,1018128126672317989,17515361943371768379,4540478575906840675,12768324222282964519,14177911097174146145,12910446845456572660,2450488162533782064,3678913345232249355,4548953443410060064,12889867420186983976,508658276353388067,2162820782445240878,338293084857172962,1010246681213468942,12910415998197041423,16163421305662737922,2657171276852833076,3449787146875648768,17302865918643146768,6749806088774017268,1009666156602068877,16360226550188280627,60928]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_x_7 := toC16 s25_d_7
theorem s25_n_7 : 20 = s25_d_7.length := rfl
def s25_d_8 : List (List Nat) := [[w0,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_8 : LevelN true s25_T 8 s25_d_8 := levelStep_fast (nl := 20) (nx := s25_x_7) (decHints s25_P 41 [4347658002782477259,8942772049634151852,18225184222923787803,15378682338772458253,15511211350865]) s25_cfg s25_l_7 s25_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 9 := lowSearch s25_B s25_l_8 (by decide +kernel)

def s26_T : Nat := 9838310896647582626
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (1085102592571150095,6,[0,4,1,3],false) := mkSlice (w := 0) s26_B s17_B s17_L (by decide +kernel)
def s26_Z : List SliceD := [(1085102592571150095,6,[0,4,1,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,5,7,8,9,12,13,15,19,23,27,31],[0,2,3,4,6,10,11,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,32,128,256,512,4096,8192,32768,524288,8388608,134217728,2147483648]
def s26_QM : List Nat := [1,4,8,16,64,1024,2048,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_6 : List (List Nat) := [[w0,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 1 [9214]) s26_cfg (LevelN_nil true s26_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 9845666629439116706
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (1085102592571150095,7,[0,3,1,4],false) := mkSlice (w := 0) s27_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (281470681808895,6,[2,1,3,0],false) := mkSlice (w := 0) s27_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s27_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (12297829382473034410,5,[3,4,2,1],true) := mkSlice (w := 1) s27_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (18374966859414961920,5,[4,2,0,1],true) := mkSlice (w := 8) s27_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s27_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (264913582878960,4,[1,0,3],false) := mkSlice (w := 4) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (217020518514230019,4,[0,4,3],false) := mkSlice (w := 0) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SliceProp true s27_R s27_T (723401728380766730,4,[1,3,4],true) := mkSlice (w := 1) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_9 : SliceProp true s27_R s27_T (868082074056920076,4,[3,0,4],false) := mkSlice (w := 2) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_10 : SliceProp true s27_R s27_T (1080880403494997760,4,[4,0,1],true) := mkSlice (w := 8) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_11 : SliceProp true s27_R s27_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_12 : SliceProp true s27_R s27_T (3472328296227680304,4,[0,4,3],false) := mkSlice (w := 4) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_13 : SliceProp true s27_R s27_T (12297641735351828480,4,[3,2,1],true) := mkSlice (w := 17) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_14 : SliceProp true s27_R s27_T (14699973487531969536,4,[4,2,0],true) := mkSlice (w := 10) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_15 : SliceProp true s27_R s27_T (187647121205930,3,[3,1,2],true) := mkSlice (w := 1) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_16 : SliceProp true s27_R s27_T (17294086455919964160,3,[4,0,1],true) := mkSlice (w := 12) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_17 : SliceProp true s27_R s27_T (16557098929935,4,[3,1,0],false) := mkSlice (w := 0) s27_B s1_B s1_L (by decide +kernel)
def s27_Z : List SliceD := [(1085102592571150095,7,[0,3,1,4],false),(281470681808895,6,[2,1,3,0],false),(14757395258967641292,6,[0,2,3,4],false),(12297829382473034410,5,[3,4,2,1],true),(18374966859414961920,5,[4,2,0,1],true),(18446462603027742720,5,[0,1,2,3],false),(264913582878960,4,[1,0,3],false),(217020518514230019,4,[0,4,3],false),(723401728380766730,4,[1,3,4],true),(868082074056920076,4,[3,0,4],false),(1080880403494997760,4,[4,0,1],true),(1085086035472220160,4,[0,1,3],false),(3472328296227680304,4,[0,4,3],false),(12297641735351828480,4,[3,2,1],true),(14699973487531969536,4,[4,2,0],true),(187647121205930,3,[3,1,2],true),(17294086455919964160,3,[4,0,1],true),(16557098929935,4,[3,1,0],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_17
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(0,[(0,0,2)]),(1,[(0,1,3)]),(0,[(2,0,2)]),(1,[(3,1,3)]),(2,[(2,0,1)]),(0,[(0,0,1)]),(1,[(0,2,3)]),(2,[(1,0,3)]),(2,[(2,0,3)]),(1,[(0,1,2)]),(1,[(2,1,2)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(1,[(3,0,1),(0,1,3)]),(13,[(3,1,2)]),(0,[(0,1,3),(0,0,2)]),(7,[(0,1,2)]),(12,[(0,1,2)]),(0,[(2,1,3),(0,0,2)]),(7,[(3,1,2)]),(1,[(0,1,3),(3,0,4)]),(1,[(0,1,3),(1,2,4)]),(1,[(0,1,3),(2,2,4)]),(0,[(2,0,2),(0,0,1)]),(0,[(2,0,2),(0,1,3)]),(13,[(0,1,2)]),(2,[(2,0,1),(0,2,3)]),(2,[(2,2,3),(2,0,1)]),(8,[(2,1,2)]),(12,[(3,1,2)]),(9,[(0,0,1)]),(0,[(2,1,3),(0,0,1)]),(9,[(2,0,1)]),(14,[(0,1,2)]),(1,[(3,0,1),(0,1,2)]),(9,[(2,0,2)]),(10,[(0,1,2)]),(6,[(0,0,1)]),(9,[(2,0,2),(0,0,1)]),(9,[(0,0,2)]),(17,[(3,1,2)]),(9,[(2,0,1),(0,0,2)]),(7,[(0,1,2),(1,0,3)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,5,7,8,10,12,14,15,17,21,23,27,31],[0,2,3,4,6,9,11,13,16,18,19,20,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,32,128,256,1024,4096,16384,32768,131072,2097152,8388608,134217728,2147483648]
def s27_QM : List Nat := [1,4,8,16,64,512,2048,8192,65536,262144,524288,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 60 60 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[13,7,14,8,6,31,33,10,2,1,9,50,12,18,0,15],[60,21,3,34,35,61,62,36,63,65,23,66,67,68,73,58],[69,70,74,17,20,22,39,64,71,77,29,59,76,56,72,75],[78,16,32,37,41,42,43,47,30,49,52,79,80,83,84,85],[88,103,11,38,48,53,54,81,82,89,90,91,94,96,97,100],[19,24,25,55,86,87,92,93,95,98,99,101,102,104,105,106],[26,27,28,44,46,51,108,109,110,112,113,114,115,4,5,40],[45,57,107,111,116,117,118,119]]
def s27_d_2 : List (List Nat) := [[w14,w0,w80],[w14,w80,w4],[w14,w19,w80],[w14,w80],[w14,w1,w80],[w59,w14,w259],[w14,w409,w19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_2 : LevelN true s27_T 2 s27_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 1 [76]) s27_cfg (LevelN_nil true s27_T 1) rfl rfl (by decide +kernel)
def s27_x_2 := toC16 s27_d_2
theorem s27_n_2 : 7 = s27_d_2.length := rfl
def s27_d_3 : List (List Nat) := [[w14,w44,w7,w4],[w14,w44,w0,w19],[w14,w44,w19,w4],[w14,w44,w19],[w14,w0,w19,w418],[w31,w14,w19,w261],[w59,w31,w14,w19],[w8,w0,w1,w80],[w8,w1,w80],[w54,w14,w0,w428],[w14,w0,w19,w259],[w54,w14,w19,w261],[w59,w54,w14,w19],[w33,w69,w44,w7],[w31,w21,w46,w4],[w7,w2,w1,w80],[w9,w2,w1,w80],[w0,w27,w1,w80]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 7) (nx := s27_x_2) (decHints s27_P 25 [940773878790925147,16995401979538394188,5480051625824095564,13]) s27_cfg s27_l_2 s27_n_2 rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 18 = s27_d_3.length := rfl
def s27_d_4 : List (List Nat) := [[w31,w14,w7,w0,w4],[w14,w44,w0,w1,w4],[w14,w44,w1,w4],[w31,w14,w0,w19,w4],[w31,w14,w0,w19],[w8,w44,w7,w1,w4],[w8,w44,w0,w19,w1],[w8,w44,w19,w1],[w33,w8,w44,w1],[w54,w14,w7,w0,w4],[w20,w54,w14,w0,w4],[w54,w14,w0,w19,w1],[w54,w14,w0,w19,w4],[w54,w14,w0,w19],[w33,w54,w14,w0,w1],[w94,w54,w14,w0,w4],[w69,w44,w7,w1,w4],[w33,w31,w69,w7,w0],[w33,w44,w7,w2],[w31,w22,w0,w46,w4],[w21,w2,w3,w46,w4],[w0,w2,w1,w80]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 18) (nx := s27_x_3) (decHints s27_P 88 [12749357054208359003,7642357538364439472,6561971941595130654,1093771125053311669,7304791707700228811,1108372640778357515,820743401411160938,2258589451595133110,3183231832603442264,15438108539776478509,2]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 22 = s27_d_4.length := rfl
def s27_d_5 : List (List Nat) := [[w54,w7,w0,w2,w1,w4],[w33,w54,w0,w2,w1],[w14,w7,w0,w2,w3,w4],[w31,w14,w0,w1,w4],[w14,w0,w2,w3,w19,w4],[w14,w0,w2,w3,w19],[w31,w8,w7,w0,w1,w4],[w8,w44,w0,w1,w4],[w8,w44,w1,w4],[w31,w8,w0,w19,w1],[w33,w31,w8,w0,w1],[w54,w14,w0,w1,w4],[w54,w8,w7,w0,w1,w4],[w20,w54,w8,w0,w1,w4],[w54,w8,w0,w19,w1],[w33,w54,w8,w0,w1],[w8,w7,w0,w3,w72,w4],[w8,w0,w3,w19,w72],[w14,w8,w7,w0,w3,w4],[w20,w14,w8,w0,w3,w4],[w14,w8,w0,w3,w19,w1],[w14,w8,w0,w3,w19],[w33,w14,w8,w0,w3,w1],[w25,w8,w0,w19,w1],[w8,w7,w0,w3,w19,w1],[w25,w18,w0,w19,w1],[w0,w155,w2,w19,w1],[w33,w0,w155,w2,w1],[w25,w7,w0,w2,w19,w1],[w31,w69,w7,w0,w1,w4],[w33,w69,w7,w0,w2,w3],[w33,w55,w7,w0,w2,w3],[w44,w7,w0,w2,w1,w4],[w44,w7,w2,w1,w4],[w33,w31,w7,w0,w2],[w17,w0,w3,w19,w1],[w9,w44,w2,w1,w4],[w31,w0,w27,w1,w4,w87],[w31,w0,w2,w255,w1,w4],[w0,w2,w3,w1,w424,w4],[w31,w0,w2,w46,w1,w4],[w0,w2,w3,w46,w15,w4],[w22,w0,w2,w3,w46,w4],[w11,w31,w0,w27,w1,w4],[w44,w0,w27,w1,w4],[w44,w0,w2,w19,w1],[w33,w44,w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 22) (nx := s27_x_4) (decHints s27_P 439 [15124718421046305229,13453063118269384406,3228432382848803099,6919371130979205122,7119171637911260002,3544580664917407371,6004155092256758449,5974620960041554115,6967848528585402970,7053320714065143415,11202513111823015106,11597091326818372437,7808135007915719345,6674874840769117660,1037295490541360821,15856729887278439436,14671491051559947580,7070745409447834309,2777455398105080334,7545430140935897330,13971892279115309788,17755648014828334019,13021225998463310738,13663109850002590472,21318468342427805,4957246903018051191,57362913436748663,16978903484887409181,15054637111729804043,5815569935083024657,16318183578932692061,12745295135687126720,12903150580515497140,1304378192151008048,1220565663024743714,1202709221588664560,13230806094514817803,12809939679536491888,18239092495237385056,6183636786712612439,45237]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 47 = s27_d_5.length := rfl
def s27_d_6 : List (List Nat) := [[w54,w0,w2,w1,w4],[w14,w0,w2,w3,w1,w4],[w8,w7,w0,w2,w3,w1,w4],[w31,w8,w0,w1,w4],[w8,w0,w2,w3,w19,w1],[w33,w8,w0,w2,w3,w1],[w54,w8,w0,w1,w4],[w8,w0,w3,w1,w72,w4],[w14,w8,w0,w3,w1,w4],[w25,w8,w0,w1,w4],[w8,w7,w0,w3,w1,w4],[w20,w8,w0,w3,w1,w4],[w8,w0,w3,w19,w1],[w33,w8,w0,w3,w1],[w25,w18,w0,w1,w4],[w18,w7,w0,w3,w1,w4],[w18,w0,w3,w19,w1],[w33,w18,w0,w3,w1],[w0,w2,w194,w1,w4],[w0,w62,w2,w3,w1,w4],[w36,w0,w2,w3,w19,w1],[w0,w155,w2,w1,w4],[w25,w7,w0,w2,w1,w4],[w20,w25,w0,w2,w1,w4],[w25,w0,w2,w19,w1],[w33,w25,w0,w2,w1],[w69,w7,w0,w2,w3,w1,w4],[w55,w7,w0,w2,w3,w1,w4],[w31,w7,w0,w2,w1,w4],[w7,w0,w2,w3,w19,w1],[w33,w7,w0,w2,w3,w1],[w33,w7,w0,w2,w3],[w0,w156,w3,w1,w4],[w305,w0,w2,w1,w4],[w113,w0,w2,w3,w1],[w0,w2,w3,w1,w444],[w33,w20,w0,w2,w3],[w17,w0,w3,w1,w4],[w0,w2,w254,w1,w4],[w31,w9,w0,w2,w1,w4],[w9,w0,w2,w3,w19,w1],[w31,w0,w2,w1,w4,w87],[w0,w27,w2,w3,w1,w4,w87],[w23,w0,w2,w3,w1,w4,w87],[w0,w387,w3,w1,w4],[w306,w0,w2,w1,w4],[w0,w2,w3,w255,w1,w4],[w0,w2,w3,w46,w1,w4],[w11,w31,w0,w2,w1,w4],[w11,w0,w27,w2,w3,w1,w4],[w11,w23,w0,w2,w3,w1,w4],[w44,w0,w2,w1,w4],[w31,w0,w27,w1,w4],[w31,w0,w2,w19,w1],[w33,w31,w0,w2,w1,w4],[w33,w31,w0,w2,w1],[w39,w0,w2,w3,w1,w4],[w0,w2,w3,w1,w445],[w0,w2,w3,w122,w1,w4],[w33,w0,w384,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 47) (nx := s27_x_5) (decHints s27_P 1333 [4858598609136785937,12330365266208625475,1274800229954224164,3148492372217249300,3367780055775031777,2387501205307920914,1332523163323531459,6043041391274220334,9007214814420127187,3326237266011251831,3110733212568054566,2500108184381980002,11172870100135652142,2368926559723369591,2794960936038968834,16243215100067111214,3834027571412868546,2513326957821000845,2729465083113615649,12876040840055755035,1274940915904938498,2166814917887516955,1225249379609289180,3538647399775584527,1160571914616373523,9303876146561134875,3679482478693909025,1333379963163934209,3468528335453303042,2162358949402178108,7053400611827310818,9009405703744335554,220395880382661135,3165476187254172418,17450526842420834336,7718670248726618320,16622816109038600963,2441022427106061825,1382888897547084046,2162293099034784992,1125066313247632162,4511483134495202308,16285582148909269474,567738318001970695,423828765110559006,4899963831958233406,1009371504241047296,2166238340532866562,17582613790188580371,220926289239715217,9079656431337136987,12756218565166960391,1024234887152796022,3334708944849209088,1134064946955307295,12818378157711426564,18065071723044919160,16171660220636066946,17378179472803992313,13410048566335836128,17357502020667104469,884205411448787424,5133577043667202530,5834170390117594228,9081503297099070459,155058027204845602,1081431250098615266,16174976651971654191,18303211596985995129,157065103387648258,71496714541994622,18303196225080263138,2163946648454816256,193094299371307490,567803214433224162,18306322342791414014,16148631847540298502,1889842648527674929,1216589959122707219,2531941439862026722,4615379415459815502,12889337594043133956,4747638933396000260,2176380163071349524,2531340961311748895,2306129106165440340,17433435532394894111,2163945548942520609,1022660026326450657,3315178947018235441,1223608153169714692,18094902619221984019,212252010075979232,12683285202176577839,4702903565912244740,3837968615774167572,380307194810418515,2167358440322691330,11842870660652770067,2283871582762570177,2517852164700965692,3410688317457541658,2386960446506852676,1270848589995323166,2603976885304172050,16293532942337975268,4693337071824409164,6063293285215322338,6079811179176583749,3457996690743812638,16290068381468337956,4621259333028552215,1306355182880035840,2163945548942467598,16214614377052897761,2440986319877390768,4934221298564867296,530449785892391]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_x_6 := toC16 s27_d_6
theorem s27_n_6 : 60 = s27_d_6.length := rfl
def s27_d_7 : List (List Nat) := [[w8,w0,w2,w3,w1,w4],[w8,w0,w3,w1,w4],[w18,w0,w3,w1,w4],[w36,w0,w2,w3,w1,w4],[w25,w0,w2,w1,w4],[w7,w0,w2,w3,w1,w4],[w0,w2,w3,w1,w30,w4],[w20,w0,w2,w3,w1,w4],[w9,w0,w2,w3,w1,w4],[w0,w2,w3,w1,w4,w87],[w11,w0,w2,w3,w1,w4],[w31,w0,w2,w1,w4],[w0,w27,w2,w3,w1,w4],[w23,w0,w2,w3,w1,w4],[w13,w0,w2,w3,w1,w4],[w0,w2,w3,w19,w1],[w0,w2,w3,w1,w4,w92],[w33,w0,w2,w3,w1,w4],[w33,w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 60) (nx := s27_x_6) (decHints s27_P 840 [12889648733394285032,1923284585368599317,9331766398777769742,8865250635991331809,3323008781856413616,6780184735484743192,1783722882866662443,1346859052348543169,13675099735131454348,1159889711484926727,10126391298844601228,5583192741759630824,2243416795501802107,3368694556099805237,3320792166414817297,63332904329077051,6773698482128617697,1025446330052399073,1959554086327245595,560329113293816243,1975702745949080847,1080917736894241643,11671122558978155076,1009142469691621681,15134007597467568635,1018060703821120260,12889954121425892320,18134870051879329807,16149942413288148495,16190986089000394795,12686673281151959056,157076364338466307,2449977932137160736,1018290781458404012,2450189026551008769,2374249331865535129,2308343427539796512,2445490744684708654,2162606407709511170,16189315014193111539,16353119054445158543,16159463982709808642,7057473975061721295,2517532947404420623,72952604614730464,17501146700414378043,16145651121696989250,4543571333233902000,4264702624047627783,3593997834878319663,11647910753824801844,1446810045311031359,17650154655622636251,2414513116144152322,16222316618958697505,1275329180124389632,1526653139838759394,3408681828164178606,1156884019390058014,11812974888171945744,1275329180134347009,1598728347001745890,1009226346659713694,810381859937652225,135390761010137086,1089064333706397998,1089474396382769009,3400009305230012974,14525272579405392169,3314981412113546767,16149938148152836834,76001052884852771,864138074389486350,3317185770287280071,651061714456158834,8141395691139105294,1136893657384661225,2242794809410719740,2823230575105525506,114]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_x_7 := toC16 s27_d_7
theorem s27_n_7 : 19 = s27_d_7.length := rfl
def s27_d_8 : List (List Nat) := [[w0,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_8 : LevelN true s27_T 8 s27_d_8 := levelStep_fast (nl := 19) (nx := s27_x_7) (decHints s27_P 38 [14708259247968791387,10864310867387542331,9908983770468064827,6767816559095429244,9]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 9 := lowSearch s27_B s27_l_8 (by decide +kernel)

def s28_T : Nat := 9852430928053984698
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (281470681808895,6,[1,2,0,3],false) := mkSlice (w := 0) s28_B s23_B s23_L (by decide +kernel)
def s28_Z : List SliceD := [(281470681808895,6,[1,2,0,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,3,4,5,7,8,10,11,12,14,15,17,19,20,21,23,27,31],[0,2,6,9,13,16,18,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,8,16,32,128,256,1024,2048,4096,16384,32768,131072,524288,1048576,2097152,8388608,134217728,2147483648]
def s28_QM : List Nat := [1,4,64,512,8192,65536,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_6 : List (List Nat) := [[w0,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [8702]) s28_cfg (LevelN_nil true s28_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T : Nat := 9852749193720626992
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,18,19),(1,4,6),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s29_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s29_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (17361641481138401520,6,[4,3,1,0],true) := mkSlice (w := 4) s29_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (11574427654092267680,5,[3,4,1],true) := mkSlice (w := 5) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (71777214294589695,4,[4,0,2,1],false) := mkSlice (w := 0) s29_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (361700864190383365,4,[3,1,4],false) := mkSlice (w := 0) s29_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_7 : SliceProp true s29_R s29_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_8 : SliceProp true s29_R s29_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s29_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_9 : SliceProp true s29_R s29_T (1085086035472220160,3,[3,1,0],true) := mkSlice (w := 16) s29_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_10 : SliceProp true s29_R s29_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s29_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_11 : SliceProp true s29_R s29_T (17361376567555522560,3,[3,1,0],true) := mkSlice (w := 20) s29_B s2_B s2_L (by decide +kernel)
def s29_Z : List SliceD := [(1085102592571150095,6,[0,1,3,4],false),(12297829382473034410,6,[1,2,3,4],false),(17361641481138401520,6,[4,3,1,0],true),(11574427654092267680,5,[3,4,1],true),(71777214294589695,4,[4,0,2,1],false),(361700864190383365,4,[3,1,4],false),(1229782938247303441,4,[2,3,4],false),(2459565876494606882,4,[2,3,4],false),(868082074056920076,3,[0,3,4],false),(1085086035472220160,3,[3,1,0],true),(13889313184910721216,3,[0,3,4],false),(17361376567555522560,3,[3,1,0],true)]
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
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(0,[(3,1,3)]),(1,[(0,2,3)]),(2,[(0,0,1)]),(0,[(0,2,3)]),(0,[(3,2,3)]),(1,[(1,2,3)]),(1,[(2,2,3)]),(2,[(2,0,1)]),(1,[(3,2,3)]),(3,[(2,1,2)]),(2,[(0,0,3),(0,0,1)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[4,5,8,9,10,11,12,13,14,15,16,17,19,20,21,23,27,31],[0,1,2,3,6,7,18,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [16,32,256,512,1024,2048,4096,8192,16384,32768,65536,131072,524288,1048576,2097152,8388608,134217728,2147483648]
def s29_QM : List Nat := [1,2,4,8,64,128,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 23 23 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[6,8,3,9,0,4,1,10,5,23,16,26,27,24,25,30],[7,19,28,29,2,11,21,31,32,13,14,15,20,35,12,17],[18,22,33,34,36,37,38]]
def s29_d_3 : List (List Nat) := [[w131,w3,w15,w92]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 1 = s29_d_3.length := rfl
def s29_d_4 : List (List Nat) := [[w131,w3,w1,w15,w4],[w131,w2,w3,w1,w92],[w94,w131,w2,w3,w1],[w8,w3,w15,w4,w92],[w33,w8,w3,w15,w4],[w340,w2,w3,w1,w4],[w346,w2,w3,w1,w4],[w0,w2,w3,w262,w92]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 1) (nx := s29_x_3) (decHints s29_P 2 [233]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 8 = s29_d_4.length := rfl
def s29_d_5 : List (List Nat) := [[w131,w2,w3,w1,w4],[w8,w3,w1,w15,w4],[w8,w2,w3,w19,w1,w4],[w8,w2,w3,w1,w4,w92],[w33,w8,w2,w3,w1,w4],[w94,w8,w2,w3,w1,w4],[w40,w2,w3,w19,w1,w4],[w94,w40,w2,w3,w1,w4],[w0,w2,w3,w15,w4,w92],[w33,w0,w2,w3,w15,w4],[w0,w2,w3,w1,w262,w4],[w0,w2,w393,w3,w1,w4],[w22,w0,w2,w3,w4,w92],[w145,w0,w2,w3,w1,w4],[w0,w2,w3,w1,w425,w4],[w0,w389,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 8) (nx := s29_x_4) (decHints s29_P 85 [13311248555945016064,1015438643151186827,12694259770631847959,1304656312703983799,1945637550486729275,8151535255447605792,20981203799570]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 16 = s29_d_5.length := rfl
def s29_d_6 : List (List Nat) := [[w8,w2,w3,w1,w4],[w40,w2,w3,w1,w4],[w0,w2,w3,w1,w15,w4],[w22,w0,w2,w3,w1,w4],[w0,w2,w3,w1,w4,w91],[w117,w0,w2,w3,w1,w4],[w0,w2,w3,w19,w1,w4],[w0,w2,w3,w1,w4,w92],[w33,w0,w2,w3,w1,w4],[w94,w0,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 16) (nx := s29_x_5) (decHints s29_P 314 [2657171463040008422,8870696239741413406,3325941498609930208,13105522195909806888,4715555804638720101,14824917593655165458,2395934657143116567,12745340958959485198,16164194705003843077,3562630077341753392,16184830205842559553,1228956101221818384,13911062564819807252,1059385438130733075,1225261465879491074,1031552692344132178,144963138112279386,12326369964687274546,11593200313803346147,13552191109972820195,3698371397210406961,3329670525763148827,1019696983767654453,12809558711447270426,58504546773926]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_x_6 := toC16 s29_d_6
theorem s29_n_6 : 10 = s29_d_6.length := rfl
def s29_d_7 : List (List Nat) := [[w0,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := levelStep_fast (nl := 10) (nx := s29_x_6) (decHints s29_P 32 [16472834959333844630,12990545280195640064,13597696244827500105,13]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 8 := lowSearch s29_B s29_l_7 (by decide +kernel)

def stop_T : Nat := 9852336886876099890
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,3,19),(5,8,40)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (281470681808895,9,[3,0,5,1,2],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (1085102592571150095,9,[0,1,4,3,5],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (17361641481138401520,9,[3,5,4,1,0],true) := mkSlice (w := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (4294967295,8,[4,1,2,3,0],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18446462603027742720,7,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18446744069414584320,7,[0,1,4,2,3],false) := mkSlice (w := 32) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (264913582878960,7,[1,3,0,5],true) := mkSlice (w := 4) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (252645135,6,[4,1,3,0],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (4042322160,6,[0,3,1,4],true) := mkSlice (w := 4) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (4294901760,6,[1,2,0,3],false) := mkSlice (w := 16) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (281470681743360,6,[0,3,1,2],false) := mkSlice (w := 32) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (868082074056920076,6,[0,4,3,5],false) := mkSlice (w := 2) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (13889313184910721216,6,[0,4,3,5],false) := mkSlice (w := 6) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (17361376567555522560,6,[3,5,1,0],true) := mkSlice (w := 20) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (56294136361779,5,[2,0,5,3],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (723401728380766730,5,[3,5,4,1],true) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (3689292520605548544,5,[2,0,5,3],false) := mkSlice (w := 16) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (11574427654092267680,5,[3,5,4,1],true) := mkSlice (w := 5) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (17294086455919964160,5,[5,4,0,1],true) := mkSlice (w := 12) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (4042260480,5,[3,0,1],true) := mkSlice (w := 20) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (16711935,4,[0,4,2,1],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (93823560602965,4,[2,3,1,5],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (71777214277877760,4,[0,4,2,1],false) := mkSlice (w := 32) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (6148820867675914240,4,[2,3,1,5],false) := mkSlice (w := 16) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (18446462598732840960,4,[0,1,2,3],false) := mkSlice (w := 48) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (13107,4,[2,0,3],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (252641280,4,[1,0,3],false) := mkSlice (w := 16) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (858980352,4,[2,0,3],false) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (3311419785987,4,[0,5,3],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (11038065953290,4,[1,3,5],true) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (13245679143948,4,[3,0,5],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (16492674420480,4,[5,0,1],true) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (16557098926080,4,[0,1,3],false) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (176609055252640,4,[1,3,5],true) := mkSlice (w := 5) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (211930866303168,4,[3,0,5],false) := mkSlice (w := 6) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (263882790727680,4,[5,0,1],true) := mkSlice (w := 12) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (264913582817280,4,[1,3,0],true) := mkSlice (w := 36) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (217017207094444032,4,[0,5,3],false) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (723401728212336640,4,[3,4,1],true) := mkSlice (w := 33) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (864704322795998208,4,[5,4,0],true) := mkSlice (w := 10) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (11574427651397386240,4,[3,4,1],true) := mkSlice (w := 37) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (13835269164735971328,4,[5,4,0],true) := mkSlice (w := 14) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (168430090,3,[3,1,4],true) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (202116108,3,[4,3,0],false) := mkSlice (w := 2) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (2694881440,3,[3,1,4],true) := mkSlice (w := 5) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (3233857728,3,[4,3,0],false) := mkSlice (w := 6) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (18764712120593,3,[2,3,5],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (88304527626320,3,[5,1,3],true) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (1080863910820577280,3,[5,0,1],true) := mkSlice (w := 24) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (1229764173535182848,3,[2,3,5],false) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (5787125522518507520,3,[5,1,3],true) := mkSlice (w := 20) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (17293822573129236480,3,[5,0,1],true) := mkSlice (w := 28) stop_B s2_B s2_L (by decide +kernel)
def stop_Z : List SliceD := [(281470681808895,9,[3,0,5,1,2],false),(1085102592571150095,9,[0,1,4,3,5],false),(17361641481138401520,9,[3,5,4,1,0],true),(4294967295,8,[4,1,2,3,0],false),(18446462603027742720,7,[0,1,2,3,5],false),(18446744069414584320,7,[0,1,4,2,3],false),(264913582878960,7,[1,3,0,5],true),(252645135,6,[4,1,3,0],false),(4042322160,6,[0,3,1,4],true),(4294901760,6,[1,2,0,3],false),(281470681743360,6,[0,3,1,2],false),(868082074056920076,6,[0,4,3,5],false),(13889313184910721216,6,[0,4,3,5],false),(17361376567555522560,6,[3,5,1,0],true),(56294136361779,5,[2,0,5,3],false),(723401728380766730,5,[3,5,4,1],true),(3689292520605548544,5,[2,0,5,3],false),(11574427654092267680,5,[3,5,4,1],true),(17294086455919964160,5,[5,4,0,1],true),(4042260480,5,[3,0,1],true),(16711935,4,[0,4,2,1],false),(93823560602965,4,[2,3,1,5],false),(71777214277877760,4,[0,4,2,1],false),(6148820867675914240,4,[2,3,1,5],false),(18446462598732840960,4,[0,1,2,3],false),(13107,4,[2,0,3],false),(252641280,4,[1,0,3],false),(858980352,4,[2,0,3],false),(3311419785987,4,[0,5,3],false),(11038065953290,4,[1,3,5],true),(13245679143948,4,[3,0,5],false),(16492674420480,4,[5,0,1],true),(16557098926080,4,[0,1,3],false),(176609055252640,4,[1,3,5],true),(211930866303168,4,[3,0,5],false),(263882790727680,4,[5,0,1],true),(264913582817280,4,[1,3,0],true),(217017207094444032,4,[0,5,3],false),(723401728212336640,4,[3,4,1],true),(864704322795998208,4,[5,4,0],true),(11574427651397386240,4,[3,4,1],true),(13835269164735971328,4,[5,4,0],true),(168430090,3,[3,1,4],true),(202116108,3,[4,3,0],false),(2694881440,3,[3,1,4],true),(3233857728,3,[4,3,0],false),(18764712120593,3,[2,3,5],false),(88304527626320,3,[5,1,3],true),(1080863910820577280,3,[5,0,1],true),(1229764173535182848,3,[2,3,5],false),(5787125522518507520,3,[5,1,3],true),(17293822573129236480,3,[5,0,1],true)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(0,[(3,1,3)]),(2,[(0,3,4)]),(1,[(0,0,1)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(3,[(1,1,4)]),(0,[(2,1,3)]),(3,[(3,1,4)]),(1,[(2,0,1)]),(2,[(2,3,4)]),(1,[(3,0,1)]),(0,[(3,0,1)]),(1,[(0,0,3)]),(2,[(0,0,4)]),(0,[(2,0,1)]),(0,[(0,0,1)]),(3,[(0,3,4)]),(2,[(1,0,4)]),(1,[(1,0,3)]),(0,[(1,0,1)]),(3,[(1,3,4)]),(2,[(3,0,4)]),(1,[(2,0,3)]),(3,[(3,3,4)]),(2,[(2,0,4)]),(1,[(3,0,3)]),(3,[(2,3,4)]),(2,[(3,2,4)]),(1,[(2,0,2)]),(2,[(1,1,4)]),(1,[(1,0,4)]),(2,[(3,1,4)]),(1,[(2,0,4)]),(2,[(0,0,3)]),(1,[(0,1,3)]),(0,[(0,0,3)]),(0,[(3,0,3)]),(0,[(1,0,3)]),(3,[(1,1,3)]),(2,[(3,0,3)]),(1,[(2,1,3)]),(0,[(2,0,3)]),(3,[(3,1,3)]),(2,[(3,2,3)]),(1,[(2,1,2)]),(2,[(3,1,3)]),(1,[(2,1,4)]),(2,[(0,0,1)]),(1,[(0,3,4)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(2,[(1,0,1)]),(1,[(1,3,4)]),(2,[(2,0,1)]),(1,[(2,3,4)]),(1,[(0,0,1),(1,3,5)]),(2,[(0,3,4),(2,0,5)]),(1,[(0,0,1),(2,3,5)]),(0,[(0,1,3),(2,0,5)]),(11,[(2,0,1)]),(1,[(0,0,1),(3,2,5)]),(2,[(0,3,4),(3,2,5)]),(2,[(0,3,4),(0,0,4)]),(1,[(0,0,1),(0,0,3)]),(1,[(2,0,3),(0,0,1)]),(2,[(2,0,4),(0,3,4)]),(2,[(3,2,4),(0,3,4)]),(1,[(2,0,2),(0,0,1)]),(2,[(0,3,4),(1,1,4)]),(2,[(3,1,4),(0,3,4)]),(0,[(1,0,3),(0,1,3)]),(2,[(3,0,3),(0,3,4)]),(1,[(2,1,2),(0,0,1)]),(2,[(0,3,4),(0,0,1)]),(1,[(0,0,1),(0,3,4)]),(0,[(0,1,3),(2,0,2)]),(2,[(0,3,4),(2,0,1)]),(1,[(0,0,1),(2,3,4)]),(0,[(0,0,1),(1,1,3)]),(0,[(1,1,3),(0,0,2)]),(0,[(2,1,3),(0,0,1)]),(1,[(2,0,1),(0,0,3)]),(0,[(2,1,3),(2,0,1)]),(2,[(3,3,4),(3,2,4)]),(1,[(2,0,2),(2,0,1)]),(11,[(1,0,3)]),(11,[(2,0,3)]),(0,[(3,0,3),(2,1,3)]),(0,[(2,1,3),(0,0,2)]),(1,[(2,0,1),(0,3,4)]),(0,[(2,1,3),(2,0,2)]),(1,[(2,3,4),(2,0,1)]),(2,[(2,3,4),(2,0,5)]),(1,[(3,0,1),(2,3,5)]),(0,[(3,1,3),(2,0,5)]),(1,[(3,0,1),(1,2,5)]),(2,[(2,3,4),(0,0,4)]),(2,[(2,3,4),(0,0,1)]),(1,[(3,0,1),(0,3,4)]),(0,[(2,0,2),(3,1,3)]),(2,[(0,0,4),(0,3,5)]),(2,[(0,0,4),(2,3,5)]),(1,[(0,0,3),(2,1,5)]),(0,[(0,0,1),(1,2,5)]),(2,[(0,0,4),(3,2,4)]),(1,[(0,0,3),(2,0,2)]),(3,[(3,0,4),(0,3,4)]),(5,[(1,1,4)]),(5,[(2,1,4)]),(0,[(2,0,3),(0,0,1)]),(2,[(0,0,4),(3,2,3)]),(1,[(0,0,3),(2,1,2)]),(9,[(0,2,3)]),(2,[(0,0,1),(0,0,4)]),(1,[(0,3,4),(0,0,3)]),(0,[(0,0,1),(0,0,2)]),(0,[(0,0,1),(2,0,2)]),(2,[(0,0,4),(2,0,1)]),(1,[(0,0,3),(2,3,4)]),(39,[(3,1,2)]),(9,[(1,2,3)]),(38,[(3,1,2)]),(1,[(1,0,3),(3,2,5)]),(0,[(1,0,1),(0,2,5)]),(2,[(1,0,4),(3,1,5)]),(1,[(1,0,3),(3,4,5)]),(2,[(3,0,4),(1,1,5)]),(1,[(2,0,3),(1,4,5)]),(2,[(3,0,4),(3,2,4)]),(1,[(2,0,3),(2,0,2)]),(3,[(3,0,4),(3,3,4)]),(9,[(2,2,3)]),(1,[(2,3,4),(2,0,3)]),(0,[(2,0,1),(1,3,5)]),(2,[(2,0,4),(2,3,5)]),(1,[(3,0,3),(2,1,5)]),(0,[(2,0,1),(2,3,5)]),(1,[(3,0,3),(1,2,5)]),(0,[(2,0,1),(0,0,3)]),(3,[(2,3,4),(1,1,3)]),(0,[(2,0,1),(2,0,3)]),(4,[(3,0,3)]),(2,[(2,0,4),(3,2,3)]),(1,[(3,0,3),(2,1,2)]),(3,[(2,3,4),(3,0,1)]),(2,[(0,0,1),(2,0,4)]),(1,[(0,3,4),(3,0,3)]),(0,[(0,0,2),(2,0,1)]),(0,[(2,0,2),(2,0,1)]),(2,[(3,2,4),(2,3,5)]),(1,[(2,0,2),(2,1,5)]),(0,[(3,1,2)]),(2,[(3,2,4),(0,0,3)]),(2,[(1,0,3),(3,2,4)]),(2,[(3,2,4),(3,0,3)]),(2,[(2,0,3),(3,2,4)]),(1,[(2,0,2),(0,3,4)]),(2,[(3,2,4),(2,0,1)]),(1,[(2,0,2),(2,3,4)]),(2,[(0,0,3),(1,1,4)]),(1,[(0,1,3),(1,0,4)]),(2,[(1,0,3),(1,1,4)]),(0,[(1,0,3),(1,1,2)]),(2,[(3,0,3),(1,1,4)]),(1,[(2,1,3),(1,0,4)]),(2,[(2,0,3),(1,1,4)]),(0,[(2,0,3),(1,1,2)]),(1,[(2,1,2),(1,0,4)]),(2,[(3,1,4),(1,0,3)]),(0,[(2,1,2),(1,0,3)]),(2,[(3,1,4),(3,0,3)]),(1,[(2,0,4),(2,1,3)]),(2,[(3,1,4),(2,0,3)]),(0,[(2,1,2),(2,0,3)]),(1,[(2,0,4),(2,1,2)]),(1,[(2,1,2),(0,1,3)]),(0,[(2,0,2),(0,0,3)]),(2,[(3,0,3),(2,4,5)]),(1,[(2,1,3),(2,0,5)]),(2,[(3,0,3),(1,1,5)]),(1,[(2,1,3),(1,4,5)]),(0,[(2,0,3),(0,0,2)]),(0,[(2,0,2),(2,0,3)]),(2,[(3,2,3),(2,4,5)]),(1,[(2,1,2),(2,0,5)]),(1,[(2,1,2),(0,3,4)]),(1,[(2,3,4),(2,1,2)]),(2,[(3,2,3),(2,0,1)]),(2,[(2,0,1),(2,3,5)]),(1,[(2,3,4),(2,1,5)]),(39,[(0,1,2)]),(0,[(1,0,3),(0,1,3),(2,0,6)]),(0,[(2,0,2),(0,1,3),(2,0,6)]),(1,[(2,3,4),(0,0,1),(2,3,6)]),(2,[(2,0,4),(0,3,4),(3,2,6)]),(2,[(0,3,4),(3,2,5),(1,0,3)]),(2,[(0,3,4),(3,2,5),(2,0,1)]),(1,[(0,0,1),(3,2,5),(2,3,4)]),(9,[(3,2,3)]),(1,[(0,0,1),(0,0,3),(0,3,4)]),(2,[(3,2,4),(0,3,4),(1,0,3)]),(2,[(0,3,4),(1,0,3),(1,1,4)]),(2,[(3,1,4),(0,3,4),(1,0,3)]),(0,[(2,0,2),(1,0,3),(0,1,3)]),(1,[(2,3,4),(2,1,2),(0,0,1)]),(0,[(2,0,2),(0,1,3),(1,5,6)]),(0,[(2,0,2),(1,3,5),(0,1,3)]),(12,[(2,0,1)]),(29,[(2,0,2)]),(38,[(0,1,2)]),(2,[(3,2,4),(3,3,4),(0,0,1)]),(1,[(2,0,2),(2,0,1),(0,3,4)]),(29,[(2,1,2)]),(10,[(2,0,2)]),(1,[(2,3,4),(0,0,3),(2,1,6)]),(0,[(2,0,1),(0,0,1),(0,0,2)]),(2,[(3,2,4),(0,0,1),(0,0,4)]),(1,[(2,0,2),(0,3,4),(0,0,3)]),(0,[(2,0,2),(2,0,3),(0,0,1)]),(1,[(2,1,2),(0,0,3),(1,0,5)]),(2,[(0,0,4),(3,2,3),(2,4,6)]),(1,[(0,0,3),(2,1,2),(2,0,6)]),(30,[(0,0,1)]),(30,[(2,0,2)]),(1,[(2,3,4),(2,1,2),(0,0,3)]),(0,[(0,0,1),(2,0,2),(1,1,6)]),(0,[(2,0,2),(0,0,1),(2,1,5)]),(0,[(2,0,2),(0,0,1),(2,3,5)]),(4,[(3,0,3),(1,1,5)]),(30,[(2,0,1)]),(0,[(2,0,1),(1,3,5),(0,2,6)]),(0,[(0,0,2),(2,0,1),(1,3,6)]),(2,[(2,0,4),(2,3,5),(3,2,6)]),(2,[(3,2,3),(2,0,4),(2,3,6)]),(0,[(2,0,1),(2,3,5),(0,0,2)]),(2,[(0,0,1),(2,0,4),(2,3,6)]),(1,[(0,3,4),(3,0,3),(2,1,6)]),(29,[(0,1,2)]),(13,[(2,0,2)]),(0,[(2,0,3),(2,0,1),(0,0,2)]),(2,[(3,2,3),(2,0,4),(2,4,5)]),(1,[(3,0,3),(2,1,2),(2,0,6)]),(2,[(2,0,1),(3,2,4),(2,3,6)]),(1,[(2,3,4),(2,0,2),(2,1,6)]),(2,[(3,2,4),(0,0,3),(2,0,1)]),(2,[(3,2,4),(2,0,3),(0,0,1)]),(2,[(3,2,4),(2,0,3),(2,0,1)]),(12,[(1,0,3)]),(10,[(1,1,2)]),(10,[(2,1,2)]),(19,[(0,0,1)]),(3,[(0,1,4),(1,2,4)]),(3,[(0,1,4),(1,2,3)]),(3,[(2,2,4),(0,3,4)]),(3,[(3,1,2),(0,3,4)]),(19,[(2,0,1)]),(3,[(1,3,4),(1,1,3)]),(3,[(3,1,3),(1,3,4)]),(2,[(2,0,1),(3,2,3),(2,4,6)]),(1,[(2,3,4),(2,1,2),(2,0,6)]),(30,[(0,0,2)]),(2,[(2,0,1),(1,4,5),(3,2,3)]),(2,[(2,0,1),(2,4,5),(3,2,3)]),(3,[(3,1,3),(2,4,5)]),(38,[(1,0,1)]),(10,[(0,0,2)]),(31,[(0,1,2)]),(12,[(3,0,2),(0,0,1)]),(25,[(1,0,2)]),(25,[(1,0,1)]),(27,[(1,0,1)]),(27,[(1,0,2)]),(25,[(2,0,2)]),(27,[(2,0,2)]),(25,[(2,0,1)]),(27,[(2,0,1)]),(6,[(0,0,2)]),(12,[(2,2,3),(0,0,1)]),(33,[(2,1,2)]),(41,[(0,1,2)]),(7,[(0,1,3)]),(12,[(2,0,1),(0,2,3)]),(30,[(2,0,2),(0,0,1)]),(39,[(0,1,2),(1,0,3)]),(10,[(0,0,1)]),(39,[(1,0,1)]),(13,[(2,0,3),(2,2,4)]),(19,[(2,0,1),(2,2,3)]),(28,[(0,1,2)]),(40,[(3,1,2)]),(0,[(2,0,1),(2,1,3),(3,0,3)]),(30,[(2,0,1),(0,0,2)]),(12,[(2,2,3),(2,0,1)]),(10,[(3,0,2),(1,1,4)]),(6,[(0,1,3)]),(40,[(0,1,2)]),(10,[(1,0,1)]),(7,[(0,2,3)]),(7,[(3,2,3)]),(10,[(0,1,2)]),(6,[(0,0,1)]),(3,[(1,1,3),(0,0,1)]),(10,[(3,1,2)]),(13,[(2,0,1),(1,3,4)]),(0,[(2,0,2),(2,1,3),(3,0,3)]),(34,[(0,0,2)]),(34,[(2,0,2)]),(34,[(2,0,1)]),(10,[(0,1,2),(1,1,2)]),(31,[(2,1,2),(2,0,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,4,5,8,10,12,14,17,19,20,21,23,24,26,27,28,30,31,33,36,37,43,47,49,51,52,53,55,59,63],[0,2,3,6,7,9,11,13,15,16,18,22,25,29,32,34,35,38,39,40,41,42,44,45,46,48,50,54,56,57,58,60,61,62])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,16,32,256,1024,4096,16384,131072,524288,1048576,2097152,8388608,16777216,67108864,134217728,268435456,1073741824,2147483648,8589934592,68719476736,137438953472,8796093022208,140737488355328,562949953421312,2251799813685248,4503599627370496,9007199254740992,36028797018963968,576460752303423488,9223372036854775808]
def stop_QM : List Nat := [1,4,8,64,128,512,2048,8192,32768,65536,262144,4194304,33554432,536870912,4294967296,17179869184,34359738368,274877906944,549755813888,1099511627776,2199023255552,4398046511104,17592186044416,35184372088832,70368744177664,281474976710656,1125899906842624,18014398509481984,72057594037927936,144115188075855872,288230376151711744,1152921504606846976,2305843009213693952,4611686018427387904]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 362 362 17179869183 30 34 17179869184 (ofL [17179869185,4398046511360,1125899906908160,288230376168488960,4294967296,1099511627840,281474976727040,72057594042122240,1073741824,274877906960,70368744181760,18014398510530560,268435456,68719476740,17592186045440,4503599627632640,67108864]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[39,38,25,14,29,9,11,21,46,20,31,41,30,171,19,16],[173,10,242,17,27,12,111,40,5,22,28,42,33,48,312,3],[164,15,275,250,0,53,264,137,64,335,159,281,105,34,67,261],[79,68,302,1,43,8,23,193,321,37,51,75,331,78,138,63],[7,13,307,65,160,80,106,59,90,101,362,47,172,58,94,363],[108,320,375,36,66,341,365,52,72,102,300,372,376,502,525,283],[299,326,374,429,470,503,45,112,142,367,379,380,383,417,419,420],[471,55,71,134,168,208,265,273,274,370,378,381,399,401,403,404],[413,418,421,433,501,520,521,534,56,89,191,259,318,334,349,364],[371,377,402,422,428,432,449,469,500,504,522,526,4,24,44,73],[76,127,183,186,249,289,292,330,366,386,387,389,390,405,412,415],[424,426,440,443,445,466,467,472,473,484,492,507,509,515,523,524],[530,144,238,322,368,369,373,382,385,397,398,410,414,425,430,431],[434,437,438,444,447,448,450,451,454,465,468,474,475,476,477,480],[483,486,487,488,490,491,493,497,499,505,510,511,512,514,518,519],[529,532,535,540,554,556,558,81,83,87,88,109,113,199,240,294],[310,315,384,391,392,394,395,396,400,407,409]]
def stop_d_3 : List (List Nat) := [[w13,w231,w16,w5],[w232,w106,w1,w37]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 2 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w14,w0,w378,w1,w5],[w14,w10,w0,w64,w5],[w14,w130,w10,w1,w5],[w130,w10,w1,w5],[w26,w14,w0,w139,w5],[w26,w288,w14,w0,w5],[w6,w26,w14,w0,w64],[w268,w26,w14,w0,w64],[w14,w336,w0,w12,w4],[w8,w24,w139,w4,w5],[w168,w8,w16,w4,w5],[w66,w84,w0,w28,w3],[w9,w7,w2,w3,w37],[w47,w7,w2,w3,w37],[w47,w7,w70,w2,w3],[w165,w17,w0,w3,w1],[w9,w17,w3,w1,w37],[w17,w10,w3,w79,w1],[w17,w10,w70,w3,w1],[w9,w2,w3,w79,w37],[w231,w2,w16,w4,w5],[w13,w22,w61,w16,w5],[w169,w240,w2,w3,w1],[w152,w70,w0,w3,w1],[w0,w61,w2,w1,w37],[w61,w2,w1,w37],[w0,w2,w1,w37,w437],[w0,w106,w2,w1,w37],[w106,w2,w1,w37],[w0,w2,w1,w37,w442],[w232,w10,w106,w12,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 2) (nx := stop_x_3) (decHints stop_P 26 [16103600188582657496,11669649297350571089,15941860030181080847,18563895620746299]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 31 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w38,w14,w10,w0,w1,w5],[w38,w14,w10,w1,w5],[w26,w116,w14,w0,w1,w5],[w14,w0,w250,w3,w1,w5],[w14,w0,w2,w410,w1,w5],[w26,w43,w14,w0,w1,w5],[w26,w77,w14,w0,w2,w5],[w26,w14,w130,w0,w1,w5],[w26,w130,w0,w1,w5],[w26,w14,w0,w61,w1,w5],[w26,w14,w0,w1,w64,w5],[w26,w14,w0,w64,w5],[w6,w26,w38,w14,w0,w1],[w60,w14,w0,w3,w4],[w17,w181,w0,w1,w4,w5],[w77,w14,w17,w0,w4,w5],[w181,w0,w2,w1,w142,w5],[w43,w14,w0,w1,w142,w5],[w77,w14,w0,w2,w142,w5],[w11,w43,w14,w0,w1,w5],[w11,w77,w14,w0,w2,w5],[w13,w14,w130,w0,w1,w5],[w13,w14,w0,w61,w1,w5],[w13,w14,w0,w64,w5],[w327,w14,w0,w2,w12,w4],[w14,w0,w106,w2,w12,w4],[w14,w181,w0,w2,w12,w4],[w43,w14,w0,w12,w4],[w14,w337,w0,w2,w12,w4],[w8,w10,w61,w1,w5],[w8,w10,w0,w1,w64,w5],[w8,w10,w1,w64,w5],[w6,w38,w8,w10,w1],[w6,w8,w0,w3,w1,w263],[w6,w26,w151,w0,w3,w1],[w43,w8,w24,w1,w4,w5],[w43,w8,w16,w1,w4,w5],[w8,w45,w16,w15,w4,w5],[w77,w8,w2,w16,w4,w5],[w0,w2,w3,w98,w1,w413],[w271,w0,w2,w3,w98,w1],[w11,w0,w2,w3,w46,w98],[w239,w0,w2,w3,w98,w1],[w66,w0,w28,w3,w1],[w0,w2,w3,w1,w90,w420],[w11,w66,w0,w28,w3,w1],[w0,w2,w3,w1,w90,w37],[w371,w0,w2,w3,w1,w90],[w364,w0,w2,w3,w1,w90],[w66,w0,w28,w3,w1,w4],[w6,w10,w62,w2,w3],[w9,w7,w10,w2,w3,w12],[w11,w57,w7,w2,w3,w12],[w7,w32,w2,w3,w124,w4],[w13,w7,w70,w2,w3,w1],[w7,w0,w2,w3,w1,w37],[w100,w7,w10,w2,w3,w1],[w47,w7,w10,w2,w3,w12],[w6,w47,w7,w10,w2,w3],[w223,w47,w7,w10,w2,w3],[w100,w47,w7,w10,w2,w3],[w7,w10,w2,w3,w79,w1],[w184,w7,w10,w2,w3,w1],[w7,w10,w2,w3,w1,w37],[w7,w2,w3,w1,w37],[w7,w10,w70,w2,w3,w1],[w6,w53,w7,w10,w2],[w6,w7,w238,w2,w3,w1],[w10,w370,w0,w2,w3,w1],[w73,w57,w17,w3,w1,w5],[w224,w68,w17,w0,w3,w1],[w68,w17,w0,w3,w12,w1],[w17,w10,w3,w1,w99,w5],[w17,w10,w254,w1,w5],[w9,w103,w17,w10,w3,w1],[w9,w17,w10,w3,w12,w1],[w17,w10,w45,w1,w5],[w17,w10,w411,w1,w5],[w47,w17,w10,w3,w1,w5],[w17,w10,w3,w1,w75],[w17,w10,w1,w65,w5],[w6,w17,w10,w3,w1],[w102,w9,w21,w3,w1,w5],[w165,w9,w0,w2,w3,w1],[w165,w0,w2,w3,w1],[w13,w9,w70,w2,w3,w1],[w9,w0,w2,w3,w1,w37],[w9,w103,w2,w3,w1,w99],[w9,w10,w2,w3,w79,w1],[w9,w10,w2,w3,w79],[w9,w184,w10,w2,w3,w1],[w9,w10,w2,w3,w1,w37],[w9,w2,w3,w1,w37],[w9,w10,w70,w2,w3,w1],[w6,w11,w84,w0,w97,w3],[w0,w2,w3,w1,w438,w5],[w6,w84,w0,w188,w2,w3],[w6,w84,w0,w28,w97,w3],[w0,w28,w138,w12,w1],[w289,w60,w0,w2,w3,w1],[w6,w129,w0,w41,w3,w1],[w0,w2,w3,w1,w125,w109],[w43,w0,w1,w107,w4,w5],[w116,w0,w1,w107,w4,w5],[w102,w21,w3,w1,w5,w35],[w339,w21,w2,w3,w1,w5],[w21,w2,w3,w1,w454,w5],[w222,w0,w2,w24,w1,w5],[w13,w61,w2,w24,w1,w5],[w13,w0,w2,w1,w198,w5],[w13,w0,w2,w24,w64,w5],[w43,w149,w0,w1,w4,w5],[w77,w149,w0,w2,w4,w5],[w0,w85,w1,w139,w4,w5],[w0,w2,w24,w139,w4,w5],[w43,w0,w1,w423,w4,w5],[w43,w0,w24,w139,w4,w5],[w43,w0,w395,w24,w4,w5],[w171,w218,w0,w1,w4,w5],[w43,w175,w0,w1,w4,w5],[w0,w2,w391,w1,w4,w5],[w0,w2,w1,w260,w4,w5],[w168,w0,w2,w16,w4,w5],[w43,w0,w16,w15,w4,w5],[w43,w22,w0,w16,w4,w5],[w43,w0,w1,w260,w4,w5],[w311,w43,w0,w16,w4,w5],[w168,w43,w0,w16,w4,w5],[w0,w380,w2,w16,w4,w5],[w0,w2,w392,w16,w4,w5],[w0,w138,w16,w15,w4,w5],[w314,w0,w2,w16,w4,w5],[w222,w0,w2,w16,w1,w5],[w61,w2,w16,w15,w4,w5],[w22,w61,w2,w16,w4,w5],[w13,w61,w2,w16,w1,w5],[w0,w2,w157,w15,w4,w5],[w22,w0,w2,w157,w4,w5],[w13,w0,w2,w1,w157,w5],[w13,w38,w22,w0,w16,w5],[w0,w189,w3,w1,w201,w5],[w116,w0,w16,w15,w4,w5],[w0,w190,w16,w15,w4,w5],[w297,w0,w2,w15,w4,w5],[w373,w2,w16,w15,w4,w5],[w0,w2,w422,w15,w4,w5],[w0,w189,w3,w16,w15,w5],[w34,w32,w2,w3,w12,w4],[w0,w2,w3,w1,w200,w109],[w34,w2,w3,w1,w141,w109]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 31) (nx := stop_x_4) (decHints stop_P 462 [17848478090133442332,3668094862063509317,8908818382222055347,8925442061820230651,12997131216822400123,18095213692646547967,15988615113204178785,12781210901883648891,12873810152070529535,10419554929081295351,12980814425005097138,18092635947035560183,12524652336127083615,1131563555589435743,995546137653010190,15963274883057520910,8883495969678811101,13238247824235125725,2169523323140106175,2475709151982811972,6880134326696526427,17676680227109138453,13281642153163588893,13281642152602432178,1084904778777215922,17811502477830321585,8286280076743565093,2259499775070002060,17031588343036187383,14398613976721990239,9073765803916817150,12853092308575399916,13094134219316262325,2037795390293930533,6562013467088123316,5710418165219152351,9537460157454517380,4738085726904354884,13411476211977299378,2268683345080349429,4927494480352638907,1089344330746764923,1109560896519648689,8139067819480564679,17565078943464951356,14929275391883340912,13209584765526736584,11672978731263193573,16135395750278995803,17451237364562052945,8139111484806392944,2977406036920520684,156303699506834220,6853867558070322608,1015564946057289477,12840007741367977019,17415771366293704625,17403630732002941715,2262557]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w164,w169,w0,w2,w3,w1],[w60,w240,w0,w2,w3,w1],[w102,w21,w0,w3,w12,w1],[w6,w102,w21,w0,w3,w1],[w21,w0,w2,w3,w1,w432],[w21,w0,w2,w3,w1,w433],[w0,w2,w3,w79,w140,w75],[w100,w152,w10,w0,w3,w1],[w47,w0,w2,w3,w1,w37],[w47,w70,w0,w2,w3,w1],[w0,w2,w3,w79,w1,w37],[w0,w2,w3,w1,w434,w5],[w221,w0,w2,w1,w37],[w56,w0,w2,w1,w37],[w38,w0,w2,w1,w37],[w53,w0,w2,w1,w37],[w283,w0,w2,w1,w37],[w100,w0,w2,w3,w1,w37],[w10,w0,w61,w2,w12,w1],[w10,w61,w2,w12,w1],[w10,w0,w106,w2,w12,w1],[w10,w106,w2,w12,w1],[w13,w88,w32,w2,w3,w1],[w88,w345,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 31) (nx := stop_x_4) (decHints stop_P 128 [12873573767824178418,4340129241534546595,4252789134828893983,4268546290293095228,4340128554663296059,17022546916648217660,4268353578368711916,13898737680456601282,9168269065711316003,14469849252861057008,14106333634622308579,14902063462584923086,14104674177042365219,15941683812502848178,12882459319351335803,17565095724775099042,1532722076]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 174 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w343,w0,w3,w1,w4,w5],[w207,w26,w0,w2,w3,w1],[w0,w2,w3,w24,w72,w4,w5],[w0,w2,w3,w1,w200,w4,w5],[w0,w2,w3,w16,w72,w4,w5],[w26,w14,w0,w3,w1,w15,w5],[w14,w333,w0,w2,w3,w1,w5],[w14,w10,w0,w2,w3,w1,w5],[w14,w10,w2,w3,w1,w5],[w26,w14,w0,w2,w195,w1,w5],[w26,w14,w0,w49,w3,w1,w5],[w26,w14,w0,w2,w45,w1,w5],[w26,w38,w14,w0,w1,w5],[w26,w14,w0,w2,w1,w65,w5],[w6,w26,w14,w0,w2,w3,w1],[w104,w14,w0,w3,w1,w4,w5],[w14,w21,w0,w2,w3,w12,w4],[w11,w14,w0,w3,w1,w15,w5],[w14,w0,w3,w12,w15,w4],[w14,w17,w0,w45,w1,w4,w5],[w14,w0,w2,w45,w1,w142,w5],[w14,w153,w0,w2,w3,w1,w5],[w14,w342,w0,w2,w3,w4,w5],[w14,w334,w0,w2,w3,w1,w5],[w11,w14,w0,w2,w195,w1,w5],[w11,w14,w0,w2,w45,w1,w5],[w11,w14,w0,w2,w1,w65,w5],[w6,w11,w14,w0,w2,w3,w1],[w6,w23,w14,w0,w3,w4],[w14,w335,w0,w2,w3,w1,w5],[w13,w38,w14,w0,w1,w5],[w14,w0,w2,w12,w65,w4],[w53,w14,w0,w2,w12,w4],[w14,w0,w2,w195,w12,w4],[w14,w344,w0,w2,w12,w4],[w14,w0,w2,w45,w12,w4],[w56,w14,w0,w2,w12,w4],[w9,w8,w10,w2,w3,w1,w5],[w38,w8,w10,w0,w1,w5],[w6,w8,w10,w0,w2,w3,w1],[w38,w8,w10,w1,w5],[w6,w8,w10,w2,w3,w1],[w6,w8,w0,w28,w3,w1],[w8,w0,w250,w3,w1,w5],[w26,w104,w0,w3,w1,w5],[w8,w0,w2,w3,w1,w99,w5],[w26,w150,w0,w2,w3,w1,w5],[w76,w26,w8,w0,w2,w3,w1],[w176,w8,w0,w2,w3,w1,w5],[w8,w0,w3,w1,w263,w5],[w26,w151,w0,w3,w1,w5],[w6,w26,w8,w0,w3,w1,w15],[w6,w26,w118,w0,w2,w3,w1],[w6,w26,w8,w0,w97,w3,w1],[w26,w53,w7,w0,w2,w1,w5],[w6,w26,w7,w0,w2,w3,w1],[w0,w2,w3,w1,w99,w5],[w76,w26,w0,w2,w3,w1],[w26,w0,w2,w3,w1,w81],[w176,w0,w2,w3,w1,w5],[w104,w350,w0,w3,w1,w4,w5],[w104,w0,w3,w1,w452,w5],[w104,w0,w3,w12,w1,w4],[w95,w8,w0,w3,w1,w4,w5],[w6,w8,w7,w0,w3,w15,w4],[w150,w0,w2,w3,w1,w453,w5],[w9,w8,w0,w3,w12,w15,w4],[w6,w11,w8,w0,w3,w1,w15],[w8,w2,w45,w24,w1,w4,w5],[w8,w2,w45,w16,w1,w4,w5],[w8,w0,w3,w16,w15,w4,w5],[w6,w151,w8,w0,w3,w1,w4],[w60,w8,w0,w3,w1,w4],[w6,w60,w8,w0,w3,w1,w4],[w6,w13,w118,w0,w2,w3,w1],[w6,w274,w118,w0,w2,w3,w1],[w0,w2,w3,w24,w63,w4,w5],[w360,w0,w2,w3,w63,w4,w5],[w237,w0,w2,w3,w1,w4,w5],[w102,w0,w78,w3,w1,w5],[w11,w0,w2,w3,w98,w1],[w144,w0,w2,w3,w98,w1,w4],[w0,w2,w3,w98,w1,w455],[w18,w0,w28,w3,w12,w1],[w6,w18,w0,w28,w3,w1],[w11,w0,w2,w3,w1,w90],[w11,w66,w0,w2,w3,w1],[w74,w18,w0,w3,w1,w15,w5],[w0,w2,w3,w1,w419,w4,w5],[w18,w0,w3,w16,w15,w4,w5],[w40,w0,w2,w3,w1,w90],[w0,w2,w3,w1,w90,w457],[w292,w0,w2,w3,w1,w90],[w88,w66,w0,w2,w3,w1,w4],[w66,w228,w0,w2,w3,w1,w4],[w66,w0,w2,w3,w1,w4,w448],[w272,w66,w0,w2,w3,w1,w4],[w66,w40,w0,w2,w3,w1],[w11,w66,w0,w2,w3,w1,w4],[w10,w0,w62,w2,w3,w1,w5],[w10,w62,w2,w3,w1,w5],[w6,w13,w0,w62,w2,w3],[w6,w0,w62,w187,w2,w3],[w6,w36,w10,w2,w3,w1],[w331,w0,w3,w1,w4,w5],[w6,w22,w55,w0,w3,w4],[w68,w7,w0,w2,w3,w1,w5],[w9,w7,w10,w2,w3,w1,w5],[w13,w9,w7,w0,w2,w3,w12],[w9,w7,w10,w2,w3,w5],[w7,w10,w2,w3,w1,w5,w143],[w11,w57,w7,w2,w3,w1,w5],[w57,w7,w0,w2,w3,w12,w4],[w11,w57,w2,w3,w1,w5],[w57,w0,w2,w3,w12,w4],[w11,w7,w2,w3,w12,w30],[w13,w57,w0,w2,w3,w5],[w7,w0,w28,w2,w3,w12,w1],[w6,w7,w0,w28,w2,w3,w1],[w11,w95,w0,w2,w3,w1,w5],[w6,w11,w7,w0,w2,w3,w15],[w6,w11,w22,w7,w0,w2,w3],[w7,w10,w2,w3,w1,w5,w35],[w7,w0,w2,w3,w1,w203,w5],[w6,w95,w7,w0,w2,w3,w4],[w6,w7,w32,w2,w3,w15,w4],[w6,w7,w50,w2,w3,w15,w4],[w6,w7,w0,w2,w3,w124,w4],[w6,w13,w7,w136,w2,w3,w1],[w6,w13,w7,w10,w2,w3,w1],[w7,w10,w0,w2,w3,w12,w1],[w6,w7,w10,w0,w2,w3,w1],[w7,w10,w2,w3,w140,w5],[w47,w7,w10,w2,w3,w1,w5],[w47,w7,w10,w2,w3,w5],[w7,w10,w2,w3,w1,w5,w75],[w7,w10,w2,w3,w1,w75],[w103,w7,w10,w2,w3,w1],[w7,w10,w2,w3,w12,w1],[w6,w7,w10,w2,w3,w1,w5],[w6,w7,w10,w2,w3,w1],[w6,w13,w7,w0,w2,w3,w122],[w13,w7,w32,w2,w3,w1,w5],[w6,w13,w7,w32,w2,w3,w1],[w6,w13,w7,w50,w2,w3,w1],[w7,w32,w41,w2,w3,w1,w4],[w6,w0,w2,w403,w3,w1,w4],[w11,w128,w0,w2,w3,w1],[w76,w13,w10,w0,w2,w3,w1],[w176,w10,w0,w2,w3,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 174) (nx := stop_x_5) (decHints stop_P 1465 [3124123772043440139,3108094363186868962,8867670151945457707,6861852017748492211,16103522321528472113,12917100257350238001,4013612987232226871,8867079747981245197,12745885664486831135,17652970474367409959,10356223020609043269,3439418430622654370,17516174586127421326,13708861606915743728,13326204056689311679,8282368789342387195,11700901995995691938,12685235468140524155,146818997529129524,148058702729972521,17316007617314826015,3593678160403488101,4289453833332978431,12978324762276000539,13205470958828368329,13008925214853804319,1419014465073969938,10416835836248000923,3557741258735747250,4755536422597767218,9002710025521852419,2450099149003616480,18333874708440256736,11027378186651557729,2202569219710611344,16789578101791408607,17735063074758365185,209711002088911901,11027360622052970896,11024970578757173727,15604710235299699979,792646217202782221,12735564984949452927,3386719014813031888,3419390938377559558,3386815704662405606,1027315163807310582,4939589954601613379,1095557844974760987,2475623154547065663,13238685006298241851,13006875227337202485,16365555143033757169,12835742841265406454,17472696052049989153,6591930808800089117,2862828503133829058,3102465317646728059,4308941118861198306,14160517049562838068,13899378610209665601,8882014234909979201,16376245239261969204,428741035490755009,13615150257866301371,431132112269816243,14950592656289324987,12876834593790741755,13237682151030577078,3657842274068705971,3110653377935262388,12746361285126530139,3136790641450953538,13313797409166533163,818383305198739013,6600941984855307392,76000515769085963,8877785915998273570,1121148432233401092,94326895383802191,16149918923871801102,43663853584773152,5558005674801692683,16263694526073363259,13218548379823559473,3110604945946161383,16227862226711933387,3111698198893233,16092942235359114929,16798036790074121265,12029693133088499380,3120197544864637483,3106958952956605055,3110786863656020924,2157991345118718908,16081839509422006889,14928072770873113921,1235425222726251198,2320778822646149419,1089349430713442859,8867860034632083377,12897449900625568273,2481235582365346233,15793880467563912974,822869067444711977,13242764383051886864,1016889615463490076,13515829155511185787,12987052776244083712,15273878632352970677,8880596748824948031,2308976857644212859,792827186498198286,52849128887165152,16552911024267725602,8950895140688104992,16174404319200354907,2308941561863377553,13247473730055161755,382624913780654535,8396808073731404916,3117645360816320907,12799688822433792324,801078955187691776,13889314329157411008,16270118630659836690,4614923015034245312,2000358764589592800,4878131846868353339,50805275862437383,13236377412647738235,15149963165467420151,13236377664330463159,9761465225597317349,6664058095422007224,4599283662418589263,142096448140821491,14017557711281257791,1041933395567990133,18248306382036068332,2701979962353613341,4574962460934596382,13247256181912444461,17849390154483771895,8888995687517879091,7276587603646446461,1220724365357199631,4897585090883443579,2981237111184367227,6558850947893699167,14204365392454742249,16270129632633790656,7715213317871153570,2610737871370591276,37676653659]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w103,w10,w0,w2,w3,w1,w30],[w76,w10,w0,w2,w3,w1],[w208,w128,w0,w2,w3,w1],[w10,w0,w96,w3,w1,w5],[w0,w28,w2,w3,w1,w81],[w10,w0,w2,w3,w1,w81],[w57,w0,w2,w3,w159,w4],[w57,w17,w3,w1,w4,w5],[w57,w2,w3,w1,w51,w5],[w73,w20,w9,w17,w3,w1,w5],[w20,w0,w2,w3,w1,w203,w5],[w6,w208,w128,w0,w2,w3,w1],[w73,w17,w0,w42,w3,w1,w5],[w73,w0,w42,w3,w1,w5],[w9,w10,w42,w3,w1,w5],[w0,w248,w42,w3,w1,w51],[w0,w42,w3,w12,w1,w51],[w11,w0,w42,w3,w12,w1],[w0,w42,w3,w1,w109,w5],[w0,w42,w3,w12,w1,w109],[w68,w17,w0,w2,w3,w1,w5],[w9,w17,w10,w2,w3,w1,w5],[w9,w17,w0,w3,w12,w15,w4],[w93,w9,w17,w0,w3,w1,w5],[w95,w17,w0,w3,w1,w4,w5],[w13,w68,w17,w0,w3,w1,w5],[w68,w17,w0,w3,w1,w5],[w13,w9,w17,w10,w3,w1,w5],[w9,w17,w10,w3,w1,w5],[w13,w9,w17,w0,w3,w12,w1],[w73,w68,w17,w0,w3,w1,w5],[w73,w9,w17,w10,w3,w1,w5],[w73,w9,w17,w0,w3,w12,w1],[w17,w10,w0,w3,w1,w5],[w17,w10,w3,w1,w5],[w6,w13,w17,w0,w3,w1],[w6,w17,w0,w187,w3,w1],[w6,w73,w17,w0,w3,w1],[w6,w348,w17,w0,w3,w1],[w9,w0,w2,w3,w12,w15,w51],[w95,w0,w2,w3,w1,w51,w5],[w6,w0,w245,w2,w3,w1],[w11,w9,w0,w2,w3,w12,w15],[w11,w9,w21,w2,w3,w1,w5],[w11,w22,w9,w0,w2,w3,w12],[w9,w0,w186,w2,w3,w12,w4],[w9,w34,w0,w2,w3,w12,w4],[w9,w21,w40,w2,w3,w1,w5],[w9,w21,w0,w2,w3,w12,w4],[w9,w133,w21,w2,w3,w1,w5],[w127,w9,w21,w2,w3,w1,w5],[w9,w153,w0,w2,w3,w1,w5],[w9,w224,w68,w0,w2,w3,w1],[w9,w68,w0,w2,w3,w12,w1],[w68,w0,w2,w3,w12,w1],[w6,w68,w0,w2,w3,w1],[w6,w13,w9,w10,w2,w3,w1],[w10,w0,w2,w3,w1,w99,w5],[w9,w103,w10,w0,w2,w3,w1],[w9,w10,w0,w2,w3,w12,w1],[w9,w10,w2,w3,w1,w99,w5],[w9,w2,w3,w1,w99,w5],[w10,w2,w3,w1,w99,w5],[w9,w47,w10,w2,w3,w1,w5],[w9,w10,w2,w3,w1,w75],[w9,w103,w10,w2,w3,w1],[w9,w10,w2,w3,w12,w1],[w6,w9,w10,w2,w3,w1],[w6,w11,w0,w2,w3,w161],[w6,w11,w84,w0,w2,w3,w1],[w6,w11,w84,w0,w2,w3],[w6,w11,w0,w188,w2,w3,w1],[w6,w11,w0,w28,w97,w3,w1],[w0,w28,w2,w3,w16,w1,w5],[w6,w0,w28,w2,w3,w161],[w270,w0,w28,w2,w3,w1],[w6,w84,w0,w28,w2,w3,w1],[w6,w84,w0,w28,w2,w3],[w56,w0,w28,w2,w12,w1],[w53,w0,w28,w2,w12,w1],[w6,w0,w28,w188,w2,w3,w1],[w6,w0,w28,w97,w3,w1],[w6,w0,w28,w41,w3,w1],[w11,w0,w2,w3,w1,w125,w5],[w11,w21,w2,w3,w1,w5,w35],[w11,w0,w2,w247,w3,w1,w5],[w11,w0,w2,w3,w16,w15,w5],[w11,w22,w0,w2,w3,w16,w5],[w11,w219,w0,w3,w1,w5],[w0,w2,w3,w12,w1,w160],[w6,w0,w2,w3,w1,w160,w5],[w6,w0,w2,w3,w1,w160],[w11,w34,w0,w2,w3,w12,w1],[w6,w11,w34,w0,w2,w3,w1],[w11,w60,w0,w2,w3,w1],[w6,w11,w39,w0,w2,w3,w1],[w6,w11,w60,w0,w2,w3,w1],[w129,w0,w2,w3,w12,w1],[w6,w129,w0,w2,w3,w1,w5],[w6,w129,w0,w2,w3,w1],[w11,w21,w0,w2,w3,w12,w1],[w6,w11,w21,w0,w2,w3,w1],[w6,w11,w22,w0,w41,w3,w1],[w0,w2,w3,w58,w1,w414,w5],[w6,w0,w386,w2,w3,w1],[w241,w0,w2,w3,w1,w125,w4],[w0,w2,w3,w12,w1,w125,w4],[w279,w0,w2,w3,w1,w125,w5],[w0,w2,w45,w1,w107,w4,w5],[w56,w0,w2,w1,w107,w4,w5],[w0,w2,w1,w107,w65,w4,w5],[w53,w0,w2,w1,w107,w4,w5],[w23,w0,w2,w24,w65,w4,w5],[w21,w40,w2,w3,w1,w5,w35],[w133,w21,w2,w3,w1,w5,w35],[w127,w21,w2,w3,w1,w5,w35],[w10,w0,w2,w3,w24,w1,w5],[w13,w56,w0,w2,w24,w1,w5],[w13,w38,w0,w2,w24,w1,w5],[w13,w214,w0,w2,w24,w1,w5],[w13,w53,w0,w2,w24,w1,w5],[w149,w0,w2,w45,w1,w4,w5],[w43,w0,w85,w1,w4,w5],[w77,w0,w85,w2,w1,w4,w5],[w0,w85,w1,w64,w4,w5],[w316,w0,w2,w1,w4,w5],[w116,w0,w85,w1,w4,w5],[w43,w0,w2,w24,w1,w4,w5],[w43,w0,w24,w1,w4,w5],[w294,w0,w2,w24,w1,w4,w5],[w77,w0,w2,w24,w1,w4,w5],[w0,w2,w138,w24,w1,w4,w5],[w0,w2,w24,w1,w427,w4,w5],[w0,w2,w24,w1,w158,w4,w5],[w296,w0,w2,w24,w1,w4,w5],[w215,w0,w2,w24,w1,w4,w5],[w61,w2,w24,w1,w4,w5],[w0,w2,w24,w1,w198,w4,w5],[w0,w2,w1,w198,w4,w5],[w0,w2,w24,w1,w64,w4,w5],[w0,w2,w24,w64,w4,w5],[w171,w0,w2,w1,w264,w4,w5],[w218,w0,w2,w24,w1,w4,w5],[w0,w2,w390,w24,w1,w4,w5],[w116,w0,w2,w24,w1,w4,w5],[w0,w2,w190,w24,w1,w4,w5],[w74,w0,w2,w1,w158,w5],[w74,w0,w2,w1,w64,w5],[w175,w0,w2,w45,w1,w4,w5],[w43,w0,w119,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 174) (nx := stop_x_5) (decHints stop_P 1473 [12943093796661115378,8881592026377045429,912620714983928036,1012362967437487116,5899622040727504218,13236984692780251809,3111573344204847911,16683344539811258894,72256767638668720,17582246508437299217,1813614928300466249,2788919085199489817,2037795321554873085,2021624563182485956,4806101725306073316,6575756493494662157,6591941325383564045,1813590634369487841,1015870739599928110,13889606112054095769,1347081149827166480,15695266639175879694,905470703471029145,3408821302009306380,1101045728959802932,3646509096854734769,15052156610504824312,4915030284420792768,14247805107192255539,15229912748868189761,13041057956561175600,1027860711545872199,12978320528823715067,5718280649044598261,4738020179521740584,955256620030477108,17489341596514275807,2902708723017266461,2631386072201425124,18104487971190479902,8644795341876998623,2159392519269506850,804032575856161963,12691188277387862048,207730734827113984,6582855417804667842,17705253096578725090,3326969157259516833,11221868542700020412,13406691295912203185,3034065138863710899,621368221865347840,12906044519663907504,15735325451857116033,8867860686544880050,1091049215295586171,16941970893008586673,16550983411282981135,13572482754412918976,17705820260615436226,2259471941063733913,1950608648999981009,2860549981691032498,13064796356879547195,6575755926980653271,4806119442364877663,1021205694566745131,3683430143529717060,5899512617378196524,13092541752748556742,12742783094033080101,11670428441374678725,6871186579453091675,8138607822981898459,15330780400467015437,17848376836643418592,1115578755508544105,14469396603000977329,1043581869934059000,13236613357213014875,1034570014396195522,13094134242234929019,11173054315620195273,4263548814095989803,13969925919943214833,12817855579070855608,3142275652620057017,2157989833242485051,17459651167175958412,11592876524271539485,3108094169990283954,13558977343329194510,17488237883116741163,13969931581287218374,3156019633850183467,3115131113097118396,13969917741929199151,7132189855432487612,13434003553591704363,12877145087375288050,1025460873292348066,2500538118761738795,3120197855972379934,3135945643746339661,2653976852170923819,5559325276041454258,4261898062663115278,18276375069964969249,3038560512141538026,11212742314337151410,14032031834021934108,3218422966013050027,12851862805823200170,11177421635883629843,11725962943539556314,1241793221249708590,13434127304224076258,12804500859936944354,14339111427847700932,13559137872152075051,4261863387751496747,6060978811879236897,12877148899664584603,13988949837614817977,17296938459322299067,15122897074214075421,12104126659518132224,6567439424143620991,4580989602352905311,14244898106846772997,791929038180539137,73408670942224861,4271697564752969953,12613668639263953156,10086931896962464576,16240527134234227851,13055807278113693184,1264257028950454511,4322048866724674508,17356060107489360891,107379682114965290,15123049081625022225,1157562631200775678,1715886920041620590,18088709006620169262,10073282434810556432,10589088890411359408,1395849885870068575,6049460603517338670,1395835592219254528,6849433385374580846,1246082095127944979,12752800721985531920,914369241363308808,13970535140188270843,5742337104306839250,1351383025909416417,1233456326078562604,2157233146721999085,294673684399134]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w77,w0,w119,w2,w1,w4,w5],[w317,w0,w2,w1,w4,w5],[w43,w0,w2,w16,w1,w4,w5],[w43,w0,w16,w1,w4,w5],[w0,w2,w45,w16,w15,w4,w5],[w22,w0,w2,w45,w16,w4,w5],[w77,w0,w2,w16,w1,w4,w5],[w77,w0,w2,w16,w4,w5],[w0,w2,w138,w16,w1,w4,w5],[w0,w2,w16,w1,w158,w4,w5],[w0,w2,w16,w158,w4,w5],[w56,w0,w2,w16,w15,w4,w5],[w22,w56,w0,w2,w16,w4,w5],[w13,w56,w0,w2,w16,w1,w5],[w0,w2,w86,w16,w15,w4,w5],[w22,w0,w2,w86,w16,w4,w5],[w215,w0,w2,w16,w1,w4,w5],[w61,w2,w16,w1,w4,w5],[w0,w2,w1,w157,w4,w5],[w0,w2,w16,w1,w64,w4,w5],[w38,w0,w2,w16,w15,w4,w5],[w38,w22,w0,w2,w16,w4,w5],[w13,w38,w0,w2,w16,w1,w5],[w0,w2,w3,w1,w201,w204,w5],[w213,w0,w2,w1,w202,w4,w5],[w0,w2,w16,w15,w65,w4,w5],[w53,w0,w2,w16,w15,w4,w5],[w13,w0,w2,w3,w16,w15,w5],[w0,w2,w16,w15,w202,w4,w5],[w173,w0,w2,w16,w15,w4,w5],[w0,w2,w16,w15,w443,w4,w5],[w281,w0,w2,w16,w15,w4,w5],[w0,w2,w3,w16,w15,w204,w5],[w93,w0,w2,w3,w16,w15,w5],[w13,w22,w0,w2,w3,w16,w5],[w10,w0,w2,w3,w16,w1,w5],[w0,w2,w3,w16,w1,w415,w5],[w13,w173,w0,w2,w16,w1,w5],[w13,w53,w0,w2,w16,w1,w5],[w116,w0,w2,w16,w1,w4,w5],[w0,w2,w190,w16,w1,w4,w5],[w0,w189,w2,w3,w16,w1,w5],[w67,w102,w0,w3,w1,w5],[w38,w10,w0,w27,w1,w5],[w0,w32,w27,w41,w3,w1,w4],[w166,w34,w0,w2,w3,w12,w1],[w6,w166,w34,w0,w2,w3,w1],[w34,w2,w3,w1,w141,w4,w5],[w6,w34,w0,w2,w3,w12,w4],[w0,w2,w3,w12,w1,w200,w4],[w170,w0,w2,w3,w12,w1,w4],[w34,w2,w3,w12,w1,w141,w4],[w212,w34,w2,w3,w12,w1,w4],[w34,w0,w2,w3,w12,w1,w109],[w34,w32,w2,w3,w1,w4,w5],[w6,w366,w0,w2,w3,w1,w4],[w6,w34,w32,w2,w3,w1,w4],[w6,w34,w50,w2,w3,w1,w4],[w170,w60,w0,w2,w3,w1,w4],[w169,w60,w0,w2,w3,w1,w4],[w164,w60,w0,w2,w3,w1],[w0,w32,w2,w3,w1,w124,w4],[w6,w230,w0,w3,w1,w15,w4],[w6,w93,w0,w32,w2,w3,w1],[w50,w0,w2,w3,w1,w124,w4],[w6,w93,w50,w0,w2,w3,w1],[w6,w280,w0,w2,w3,w1,w4],[w10,w105,w2,w3,w1,w5],[w39,w10,w2,w3,w1,w5],[w39,w32,w2,w3,w1,w4,w5],[w6,w237,w0,w2,w3,w1,w4],[w6,w363,w0,w2,w3,w1,w4],[w6,w39,w32,w2,w3,w1,w4],[w6,w39,w50,w2,w3,w1,w4],[w10,w0,w2,w3,w1,w110],[w60,w0,w32,w2,w3,w1,w4],[w60,w50,w0,w2,w3,w1,w4],[w6,w170,w0,w2,w3,w1,w4],[w6,w164,w60,w0,w2,w3,w1],[w102,w21,w0,w3,w1,w5],[w133,w21,w0,w2,w3,w12,w1],[w6,w133,w21,w0,w2,w3,w1],[w127,w21,w0,w2,w3,w12,w1],[w6,w127,w21,w0,w2,w3,w1],[w21,w40,w0,w2,w3,w12,w1],[w6,w21,w40,w0,w2,w3,w1],[w21,w2,w3,w1,w141,w4,w5],[w6,w21,w0,w2,w3,w12,w4],[w144,w0,w2,w3,w12,w1,w4],[w21,w2,w3,w12,w1,w141,w4],[w212,w21,w2,w3,w12,w1,w4],[w291,w21,w0,w3,w12,w1,w4],[w21,w0,w2,w3,w12,w1,w109],[w298,w21,w0,w2,w3,w12,w1],[w6,w21,w0,w41,w3,w1,w4],[w6,w153,w0,w2,w3,w1],[w6,w0,w32,w2,w3,w1,w126],[w6,w50,w0,w2,w3,w1,w126],[w22,w0,w32,w41,w3,w1,w4],[w6,w347,w0,w2,w3,w1,w4],[w6,w209,w22,w0,w2,w3,w1],[w6,w13,w236,w0,w2,w3,w1],[w13,w47,w152,w0,w3,w1,w5],[w100,w13,w47,w0,w2,w3,w1],[w6,w13,w47,w0,w2,w3,w1],[w13,w0,w2,w3,w79,w1],[w6,w13,w70,w0,w2,w3,w1],[w13,w70,w0,w2,w3,w1],[w0,w2,w3,w1,w140,w5,w75],[w0,w2,w3,w1,w140,w75],[w269,w10,w0,w2,w3,w1],[w47,w152,w10,w0,w3,w1,w5],[w223,w47,w10,w0,w2,w3,w1],[w100,w47,w10,w0,w2,w3,w1],[w100,w10,w0,w2,w3,w1],[w47,w10,w0,w2,w3,w12,w1],[w6,w47,w10,w0,w2,w3,w1],[w10,w0,w2,w3,w79,w1,w5],[w10,w0,w2,w3,w79,w1,w75],[w10,w0,w2,w3,w79,w1],[w299,w10,w0,w2,w3,w1,w75],[w184,w10,w0,w2,w3,w1],[w10,w0,w2,w3,w58,w1,w5],[w221,w10,w0,w2,w12,w1],[w10,w0,w2,w3,w1,w37],[w0,w2,w3,w1,w37],[w56,w10,w0,w2,w12,w1],[w38,w10,w0,w2,w12,w1],[w53,w10,w0,w2,w12,w1],[w329,w10,w0,w2,w3,w1,w5],[w10,w185,w2,w3,w1,w5],[w180,w10,w2,w3,w1,w5],[w10,w70,w0,w2,w3,w1,w5],[w6,w10,w70,w0,w2,w3,w1],[w10,w70,w0,w2,w3,w1],[w6,w10,w0,w41,w2,w3,w1],[w13,w0,w32,w41,w2,w3,w1],[w6,w238,w0,w2,w3,w1],[w6,w13,w88,w0,w2,w3,w1],[w43,w0,w58,w1,w4,w5],[w295,w0,w2,w1,w4,w5],[w0,w2,w1,w426,w4,w5],[w0,w2,w58,w64,w4,w5],[w239,w0,w2,w3,w58,w1,w5],[w88,w32,w41,w2,w3,w1,w4],[w88,w32,w2,w3,w1,w4],[w6,w0,w385,w2,w3,w1],[w6,w273,w229,w0,w2,w3,w1],[w6,w369,w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 174) (nx := stop_x_5) (decHints stop_P 1308 [18104131019241349599,18338382457334886395,2263892113165388024,12614458384536269048,17802621703582321671,1025426834424136065,16216337324622758924,12618663248145093873,12317639668145762073,16212991433631473279,9227331244127126001,13911705904744173439,12610626380285132866,1216184183263527419,17397439514648506636,157871194024701469,14630572086743137115,17361904321006929377,1013557036172902925,17506018546776531212,864926355775488218,16275745457233256641,2138944969299140095,963711990767941967,17433649327617280335,906263392542217067,1638503081603701295,6894762525895664369,17779964828303034622,10120752510621655025,17435900478857356347,563989772252216091,4283198329610834267,5682611331718499082,4309696298517490448,2179550767002546939,1043443626596741351,9347362184457467826,3640050005520358158,13413885845114992654,2359844679432788643,18081964647140864399,3360885460481312,18434656247683985419,10327317660436576779,11180484042783654065,17992480566220426016,12781742587756285997,11356712296643534249,49579724563397373,3097024969421314,9548548078438121483,13236329200068333106,16659730807962055239,12685294015134511904,9453634518826231040,1292623645917797134,49540354417888002,12266422327955150113,17358899494687049602,2950630829329121161,3031190842391655093,12950015658340971189,2394597972512549298,2950204455622931135,7850427329323073713,7852654239357732559,14020448588393304290,8879728604006823879,13838289775426763579,13569909394253024087,3039087203399177141,16094612016817398239,12827855287800099425,4349452956563430400,9032913792981023836,6587476787502808380,8960756664055849439,7052491958017048863,11664178131785361347,2865241400431909360,17041276959551331086,12885398737312177861,1075300376488555217,12880946831793777749,13236331882032384674,7286247252915763125,8981573728780557101,5703614573196855490,2255166199267509195,4336504080873944506,9001670345143049100,17705837846831455100,12860938202658266017,6569431504789677301,12845380714365050715,13093019052462457781,14107163774608060851,16415272930815991635,13094112421765062129,6205383883863603701,5941855067100536636,2865333588839023559,9186282357386918718,10339204249292643829,8871593578602388339,12261959811980802939,12819412448743209788,14043264034846680499,3048722458074477491,4277326673985944350,2475638649559726908,2590466086275267644,2692483704710678143,2576629580546390798,206917347643212348,14942726964890493887,4286154908865682430,4268473649498651451,13093004150406624047,17694377385175937991,13236328049944506669,3323778724376813095,12953956145218171515,12891471551033767863,4268473648739474675,12948385162667688671,8300669795982582837,3190157902161150990,8883271949281424435,17704313431516362676,2268704097290708509,6324850340129859521,11664178337944160194,14294952418008112635,13890498419873788455,16308590768501929399,6592244572509026240,16243921714751584799,5319001547190034689,1958927247365733892,5625028992423944459,207447126819067360,2158123488804405566,2070584764121987011,12817694362988968767,4261761820512698140,6785732474755408572,2157984760758189115,12835792592983260293,13093008342328260019,1459]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 449 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w8,w0,w3,w1,w123,w4,w5],[w14,w0,w2,w3,w1,w4,w5],[w69,w0,w2,w45,w1,w4,w5],[w69,w0,w3,w1,w15,w4,w5],[w69,w0,w2,w1,w65,w4,w5],[w6,w69,w0,w2,w3,w1,w4],[w26,w0,w2,w3,w1,w72,w5],[w207,w8,w0,w2,w3,w1,w4],[w7,w0,w2,w3,w72,w4,w5],[w11,w0,w2,w3,w1,w72,w5],[w0,w2,w3,w1,w72,w4,w5,w35],[w52,w0,w2,w3,w1,w72,w4,w5],[w0,w2,w3,w12,w72,w4],[w39,w0,w2,w3,w1,w4,w5],[w14,w8,w0,w3,w1,w15,w4,w5],[w26,w14,w0,w2,w3,w1,w5],[w14,w8,w0,w49,w3,w1,w4,w5],[w6,w14,w8,w0,w2,w3,w1,w4],[w14,w21,w0,w2,w3,w1,w4,w5],[w14,w0,w3,w1,w15,w4,w5],[w14,w17,w0,w3,w1,w4,w5],[w17,w0,w3,w1,w4,w5],[w14,w0,w2,w3,w1,w142,w5],[w14,w7,w0,w2,w3,w4,w5],[w20,w14,w0,w2,w3,w4,w5],[w11,w14,w0,w2,w3,w1,w5],[w23,w14,w0,w3,w1,w4,w5],[w13,w14,w0,w2,w3,w1,w5],[w14,w0,w2,w3,w12,w1,w4],[w14,w0,w2,w3,w12,w4],[w6,w14,w0,w2,w3,w1,w4],[w8,w10,w0,w2,w3,w1,w5],[w8,w10,w2,w3,w1,w5],[w8,w0,w28,w3,w1,w5],[w26,w8,w0,w49,w3,w1,w5],[w26,w8,w0,w2,w3,w1,w30,w5],[w26,w9,w8,w0,w2,w3,w1,w5],[w26,w8,w0,w3,w1,w15,w5],[w6,w26,w8,w0,w2,w3,w1],[w26,w7,w0,w2,w3,w1,w5],[w26,w0,w2,w3,w1,w30,w5],[w26,w20,w0,w2,w3,w1,w5],[w26,w9,w0,w2,w3,w1,w5],[w6,w26,w0,w2,w3,w1],[w104,w8,w0,w3,w1,w4,w5],[w104,w0,w3,w1,w4,w5],[w172,w8,w0,w3,w1,w4,w5],[w8,w0,w49,w3,w12,w1,w4],[w8,w7,w0,w3,w1,w15,w4,w5],[w8,w7,w0,w2,w3,w12,w1,w4],[w6,w8,w7,w0,w2,w3,w1,w4],[w150,w8,w0,w2,w3,w1,w4,w5],[w150,w0,w2,w3,w1,w4,w5],[w76,w8,w0,w2,w3,w1,w4],[w8,w0,w2,w3,w1,w4,w81],[w20,w8,w2,w3,w1,w4,w5,w35],[w9,w8,w0,w3,w1,w15,w4,w5],[w23,w9,w8,w0,w3,w1,w4,w5],[w13,w9,w8,w0,w2,w3,w1,w5],[w9,w8,w0,w2,w3,w12,w1,w4],[w11,w8,w0,w3,w1,w15,w5],[w6,w11,w8,w0,w2,w3,w1],[w8,w0,w3,w1,w15,w4,w5,w35],[w8,w0,w2,w3,w24,w1,w4,w5],[w8,w0,w2,w3,w16,w1,w4,w5],[w52,w8,w0,w3,w1,w15,w4,w5],[w151,w8,w0,w3,w1,w4,w5],[w8,w0,w3,w12,w1,w15,w4],[w6,w8,w0,w3,w1,w15,w4,w5],[w6,w8,w0,w3,w1,w15,w4],[w6,w23,w8,w0,w3,w1,w4],[w6,w13,w8,w0,w2,w3,w1],[w341,w0,w2,w3,w1,w4,w5],[w118,w0,w2,w3,w1,w4,w5],[w6,w8,w118,w0,w2,w3,w1,w4],[w6,w118,w0,w2,w3,w1,w4],[w6,w228,w0,w2,w3,w1,w4],[w6,w8,w0,w97,w3,w1,w4],[w6,w8,w0,w41,w3,w1,w4],[w322,w0,w2,w3,w1,w4,w5],[w167,w7,w0,w2,w3,w1,w5],[w11,w0,w2,w192,w3,w1,w5],[w11,w172,w0,w2,w3,w1,w5],[w11,w0,w2,w49,w3,w12,w1],[w40,w0,w2,w192,w3,w1,w5],[w6,w167,w0,w2,w3,w1],[w7,w0,w2,w3,w63,w4,w5],[w11,w0,w2,w3,w1,w63,w5],[w241,w0,w2,w3,w1,w63,w4,w5],[w0,w2,w3,w1,w63,w4,w5,w35],[w52,w0,w2,w3,w1,w63,w4,w5],[w179,w0,w2,w3,w1,w63,w4,w5],[w7,w0,w2,w78,w3,w4,w5],[w40,w0,w2,w78,w3,w1,w5],[w0,w2,w78,w3,w1,w4,w87,w5],[w11,w0,w2,w78,w3,w1,w4,w5],[w11,w0,w2,w78,w3,w1,w5],[w7,w0,w2,w3,w1,w162,w5],[w9,w0,w2,w3,w1,w162,w5],[w6,w0,w2,w3,w1,w162],[w7,w0,w2,w3,w1,w4,w205],[w11,w0,w2,w3,w1,w205],[w0,w2,w3,w98,w1,w4],[w18,w36,w0,w3,w12,w1,w4],[w18,w55,w0,w3,w1,w4,w5],[w18,w17,w0,w3,w1,w4,w5],[w18,w0,w2,w3,w1,w51,w5],[w18,w0,w28,w3,w1,w5],[w11,w23,w18,w0,w3,w1,w5],[w11,w18,w0,w2,w3,w12,w1],[w6,w11,w18,w0,w2,w3,w1],[w23,w18,w0,w3,w1,w4,w5,w35],[w18,w0,w2,w3,w24,w1,w4,w5],[w74,w18,w0,w2,w3,w1,w5],[w18,w0,w119,w3,w1,w4,w5],[w18,w0,w2,w3,w16,w1,w4,w5],[w0,w2,w3,w1,w90,w4],[w66,w0,w2,w3,w1,w4,w5],[w18,w0,w41,w3,w1,w4,w5],[w6,w66,w0,w2,w3,w1,w4],[w66,w0,w2,w3,w1,w4],[w6,w18,w0,w41,w3,w1,w4],[w0,w62,w2,w3,w1,w4,w5],[w0,w2,w3,w1,w123,w108,w5],[w11,w0,w2,w3,w1,w123,w5],[w6,w0,w2,w3,w123,w4],[w0,w62,w2,w3,w1,w108,w5],[w11,w0,w62,w2,w3,w1,w5],[w13,w0,w62,w2,w3,w1,w5],[w0,w62,w2,w3,w12,w1,w4],[w6,w0,w62,w2,w3,w1,w4],[w6,w0,w62,w2,w3,w4],[w7,w0,w2,w3,w1,w108,w5],[w20,w0,w2,w3,w1,w108,w5],[w6,w0,w2,w3,w1,w108],[w36,w7,w0,w2,w3,w12,w1,w4],[w36,w10,w0,w2,w3,w1,w5],[w36,w10,w2,w3,w1,w5],[w6,w13,w36,w0,w2,w3,w1],[w7,w0,w2,w3,w1,w4,w81],[w20,w9,w7,w2,w3,w4,w5],[w11,w20,w7,w2,w3,w1,w5],[w69,w0,w193,w3,w1,w4,w5],[w0,w2,w193,w3,w1,w4,w5,w143],[w278,w7,w0,w2,w3,w1,w5],[w21,w7,w2,w3,w1,w4,w5],[w7,w0,w2,w3,w1,w447,w5],[w7,w0,w2,w3,w1,w4,w458],[w217,w55,w0,w3,w1,w4,w5],[w55,w9,w0,w2,w3,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 449) (nx := stop_x_6) (decHints stop_P 4244 [1157426264683840256,251639809759764494,6001943919182153985,338622096551780835,13190489643799413646,609956528227907392,8072834323000979632,13767225897365016075,14918465178088813312,9875814063878568768,2346940645465189883,2315378021327970528,16391756706559822622,4676983805952520884,4263777791955559239,16297135221126184884,16145688205585228466,2729193477405466640,76807639409764018,2841895025033469969,13020438128135045234,8862321303110768500,12775325885057298702,3040951888610204324,2417062020922354331,12898603035845067871,2417183962589823156,135686334955131474,16149996087941390878,6776422631126999083,1022563887088738787,3461918673557905463,10318379782328225264,8378734068823028649,12952270474089587443,17510824255002726335,17542364633757121464,1364840256669541346,12695477970191169538,50272973126378127,2733930246325722882,3472287939112436192,10449198897635260235,16209286224719446201,13332932947736659124,3797461435127797936,5706908455154029086,10439963619683246000,16357127727797371154,10236683121480179220,3531104686642858752,10572514654582607920,12950545700240462781,10315937148789832083,4121045108973739740,187377205210854219,8286749661310497038,17331971355303864119,1009406514351337596,4980426417544954040,5425463386206195087,16216982815012622567,1311411626343917296,3401542318772154145,11180677369845205823,218809475682803839,220118598784430923,17646133372836639246,3474210660135354280,3467244161716650160,16154940303048998923,16144007193476071968,801118642281517601,16150155220763054624,10961183013049730032,1009370237181284096,17343399549456282617,11172904139037280700,17297174914291204578,153124587053769464,2450556340744093922,146806935638646816,2440963131334811138,17334367520627251488,3315070704994438925,3691574136149589561,16366964679340929460,2175717191288152896,8626393416028986231,3584248756052042063,4606677962626046765,13194169704972500542,1018290848638136753,13034291654376404195,2544355809806176689,16365561956267865139,3622290351563326539,4846122959790781454,4486482632451199455,14936104992738411771,12812516951181967822,12876940272931426091,5111831050748809019,10511325724943692003,4034015678525848379,13510532750028304607,12850161941875477428,17356631617421025067,3815198861947999992,12948379078215618338,12767461619050656291,12745915891349130789,10878709741107779317,4500297247938737011,5455116144936761219,17907564137750682404,16441555878028631809,4805591924648723136,12818418522437987102,4765981770544559171,8376949531160606132,12949893159105098558,8376514378269935475,2173980964543164967,14791092163633804493,1027722639846944996,16439364764140889147,6135513219789341362,17502028475368859058,10439153527280427670,3110620809099629863,12876550270790853554,2500226716555492133,1233427442914179883,12767951460491133312,16375992451702259994,81534688810311152,9651222866715279632,16213487812591345475,75065895986139392,6336850561887899664,16146213975579754768,4467818220875153539,1157443667085328130,2162306649033670930,11460175612019281410,10376489118836261042,13766923565988447690,801680292736709088,12730287326328983728,6773846076282679604,2158172046436794625,1157708645950313658,1225508367483404560,16455590844557169376,1157721990425279729,49662747075485185,2168276447555975006,13105494569703772384,50467036828084414,3796722506969093617,770960051207871243,12869881124649742347,2177876420234743808,16481965949621374539,1998737178356347632,3583488378677431793,2677075224939395507,11212592147354834613,12797855861806154994,1851279062335168019,15117347560888572702,2234220045227986425,1413876692174633227,217048753589923854,82366140674448751,48150039505905139,1216005919273126495,229687201654401712,7688967734687637040,2323578191932851442,12830920196973703712,11457723593378816041,2308975658151051813,9579402835645177888,468093665001016816,16146495942297706256,817948944040462768,16146495452136669216,2308976720165789729,12826932659073712283,17357553691055489536,144151335059803940,8429818398433291,3320052485488390112,4522351478571280,2449993386404465409,16212976328921166387,1013892780550660388,11461693975989117458,2369211273217880321,1153204148245766369,16077856167556750512,2166888284295995649,2068473700476121547,1202777820290539809,2387436797069107201,12686886509897194674,5185532896615534080,1432164335559446635,2513290208263282194,207483419678091553,12324221334279163922,16212976448611562976,288252440218983936,16153866582394341470,4905600751604326417,10022787915311494625,9314304127391021025,12790565452993806660,1911804696739745304,11212583949847106074,1419163413865816353,12799559005310172942,4914614946280622873,9806715196655539265,7933004481310536065,6188014126747358176,31648826412505824,6497774777080350577,12302447770420106292,1880458047933060027,770697870797875066,549184828613529602,10376586779447853586,9151340495534891403,2163748728367456967,12805950867275636849,1959544791686570427,1951034022185603886,8868071115892816689,2484710534777899803,12788950924808755121,4612736082398741272,12764139440173068459,13476446102592663985,1995437114281367315,12876278603502523059,1522981320429123771,5621251804138443051,6568277337801009927,8595135245292799783,4746982040995384544,4775418810880840752,6774619178335789120,16502629397935693403,2187957035554520577,8214880226559213536,12780653759395193127,16270117575936685846,12713627938587093872,2068244849512418843,50630440732712798,7740301138259286286,794038717443339953,7740448195038157792,1009208742173938400,76000515764322322,3491099196049600546,1216124791652691463,4785293652341728,1215993008620757025,12793352240708456755,2181225137010449944,1014504074723832545,11175879514237493579,8134832497011985969,4880538308438636475,3765928696094385204,4759814167357174836,3364715919159325220,5408286652186376260,16731799829248414027,13054699173048124080,9163059103413629625,1025460679590668729,11212267293212143915,16078152123437240987,8078878957196457473,16225109424265206683,3128693016733807281,3110612057130710379,16256618885277494204,12878784969291010737,2382653452198821401,6671976333298939059,16293531973000894740,16252110832562024721,5880344447845322417,10037316240701865490,2441293045171427761,1305113567980413184,1637277787249115595,72984528454365209,1021208536922721118,18303361133428654559,13096995048969472778,12322045256133353257,279506292607104480,1157622952359821566,16213206048935458016,792965595010040577,2169397031763710432,1321003709890605792,2157531817928687888,2160390187945025676,50631084441984924,14708177748321058638,3958314603911839,16243117025802584321,1013311625566884096,1288875146898084576,1780578901628084254,3594192683352689422,16434817097652113950,11867911967380045331,5882230682302521569,135390692179314401,936190038750871041,3738422103861245921,2535961026976932126,16232121166733586913,9086207459102247733,1022846646640390475,216986335322161631,770127828543867694,18166943026174362398,3317378382894772704,2170750491433110281,207484510233699296,10583474586219785729,13321688731898216624,72213795826569228,16213240202311827681,1160997426105213184,2157804818142501298,1733903516400820237,3765921989190039683,6636255542893446625,3738422101217390977,9430961009405596484,10367619361809151809,1004913094873191344,6135276236192424569,9439738383040514818,3581543933267887035,4747677069102412667,4814598914155119747,1949550536643058446,2160570152219517980,13266276408608809964,13023900920078015361,2515812218329318097,2787976667571841883,1009372470357123666,13969887240607768578,16144005801876447279,207480055551389713,16172725403373338990,1689097544443305538,17325349873311096433,12724886073982257063,9621097317538753308,770262735547693191,16177458200571086878,506497590719799416,6271014037396316281,14844118487971370357,207480524520860423,16172610947326730526,1156121115394891909,883952432]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w55,w0,w2,w3,w1,w4,w5,w143],[w55,w7,w0,w2,w3,w12,w1,w4],[w6,w55,w7,w0,w2,w3,w1,w4],[w22,w55,w0,w3,w1,w4,w5],[w6,w55,w0,w2,w3,w1,w4],[w7,w0,w42,w3,w1,w4,w5],[w17,w7,w0,w3,w1,w4,w5],[w7,w0,w2,w3,w1,w51,w5],[w9,w7,w0,w2,w3,w15,w4,w5],[w13,w9,w7,w0,w2,w3,w1,w5],[w9,w7,w0,w2,w3,w12,w4],[w13,w9,w7,w0,w2,w3,w5],[w13,w7,w0,w2,w3,w1,w5,w143],[w7,w50,w2,w3,w1,w4,w5],[w7,w0,w2,w3,w16,w4,w5],[w57,w7,w0,w2,w3,w1,w4,w5],[w57,w0,w2,w3,w1,w4,w5],[w11,w7,w2,w3,w1,w30,w5],[w7,w0,w2,w3,w12,w30,w4],[w113,w7,w0,w2,w3,w1,w5],[w76,w7,w0,w2,w3,w1,w4],[w57,w7,w0,w2,w3,w4,w5],[w57,w0,w2,w3,w4,w5],[w13,w7,w0,w2,w3,w30,w5],[w57,w7,w2,w3,w1,w4,w5],[w57,w2,w3,w1,w4,w5],[w7,w0,w28,w2,w3,w1,w5],[w11,w7,w0,w2,w3,w1,w15,w5],[w11,w22,w7,w0,w2,w3,w1,w5],[w11,w7,w0,w2,w3,w12,w1],[w6,w11,w7,w0,w2,w3,w1],[w13,w7,w0,w2,w3,w1,w5,w35],[w74,w7,w0,w2,w3,w1,w5],[w7,w0,w2,w3,w197,w4,w5],[w95,w7,w0,w2,w3,w1,w4,w5],[w95,w0,w2,w3,w1,w4,w5],[w6,w7,w0,w2,w3,w15,w4,w5],[w6,w7,w0,w2,w3,w15,w4],[w93,w7,w0,w2,w3,w1,w5],[w163,w7,w0,w2,w3,w1,w4],[w0,w186,w2,w3,w1,w4,w5],[w7,w0,w2,w3,w1,w4,w110],[w7,w154,w2,w3,w1,w4,w5],[w7,w0,w2,w3,w1,w126,w5],[w6,w22,w7,w0,w2,w3,w4],[w13,w7,w136,w2,w3,w1,w5],[w13,w7,w10,w2,w3,w1,w5],[w7,w10,w0,w2,w3,w1,w5],[w7,w10,w2,w3,w1,w5],[w13,w7,w0,w2,w3,w122,w1,w5],[w13,w7,w0,w2,w3,w12,w1],[w6,w13,w7,w0,w2,w3,w1,w5],[w6,w13,w7,w0,w2,w3,w1],[w211,w7,w0,w2,w3,w1,w5],[w359,w0,w2,w3,w1,w4,w5],[w354,w0,w2,w3,w1,w4,w5],[w7,w32,w2,w3,w1,w4,w5],[w6,w7,w32,w2,w3,w1,w4],[w6,w7,w50,w2,w3,w1,w4],[w6,w7,w0,w41,w2,w3,w1,w4],[w11,w0,w2,w3,w12,w1,w30],[w76,w11,w0,w2,w3,w1],[w38,w0,w156,w1,w4,w5],[w13,w10,w0,w2,w3,w1,w30,w5],[w10,w0,w2,w3,w1,w30,w5],[w0,w2,w3,w1,w430,w5],[w76,w13,w0,w2,w3,w1],[w128,w0,w2,w3,w1,w4],[w0,w2,w3,w1,w436,w4],[w6,w113,w0,w2,w3,w1],[w76,w113,w0,w2,w3,w1],[w0,w383,w2,w3,w1,w5],[w13,w0,w96,w3,w1,w5],[w11,w20,w0,w2,w3,w1,w81],[w11,w0,w2,w3,w1,w81],[w13,w0,w2,w3,w1,w81],[w20,w9,w0,w2,w3,w159,w4],[w11,w20,w0,w2,w3,w1,w159],[w20,w17,w0,w3,w1,w4,w5],[w20,w0,w2,w3,w1,w51,w5],[w11,w20,w9,w2,w3,w1,w5],[w20,w9,w0,w2,w3,w12,w4],[w20,w57,w0,w2,w3,w4,w5],[w13,w20,w9,w0,w2,w3,w5],[w9,w57,w2,w3,w1,w4,w5],[w20,w9,w17,w3,w1,w4,w5],[w20,w9,w2,w3,w1,w51,w5],[w20,w0,w28,w2,w3,w1,w5],[w11,w20,w0,w2,w3,w12,w1],[w6,w11,w20,w0,w2,w3,w1],[w20,w0,w2,w3,w1,w429,w4,w5],[w13,w20,w0,w2,w3,w1,w5,w35],[w20,w0,w2,w3,w24,w1,w4,w5],[w74,w20,w0,w2,w3,w1,w5],[w20,w0,w2,w3,w16,w1,w4,w5],[w20,w0,w2,w3,w16,w4,w5],[w20,w10,w0,w2,w3,w1,w5],[w285,w0,w2,w3,w1,w4,w5],[w6,w128,w0,w2,w3,w1,w4],[w17,w0,w42,w3,w1,w4,w5],[w0,w2,w42,w3,w1,w51,w5],[w13,w9,w0,w42,w3,w1,w5],[w210,w9,w0,w2,w3,w1,w5],[w0,w42,w3,w1,w51,w5],[w210,w9,w0,w42,w3,w1,w5],[w9,w0,w248,w42,w3,w1,w4],[w9,w0,w42,w3,w12,w1,w4],[w11,w0,w42,w3,w1,w5],[w0,w42,w3,w12,w1,w4,w5],[w0,w42,w3,w12,w1,w4],[w6,w0,w42,w3,w1,w4],[w73,w9,w17,w0,w2,w3,w1,w5],[w73,w9,w0,w2,w3,w1,w5],[w9,w17,w0,w3,w1,w15,w4,w5],[w23,w9,w17,w0,w3,w1,w4,w5],[w13,w9,w17,w0,w2,w3,w1,w5],[w13,w9,w17,w0,w3,w1,w5],[w9,w17,w0,w2,w3,w12,w1,w4],[w17,w0,w3,w1,w51,w5],[w73,w9,w17,w0,w3,w1,w5],[w9,w17,w0,w3,w12,w1,w4],[w17,w0,w3,w1,w15,w4,w5],[w22,w17,w0,w3,w1,w4,w5],[w13,w17,w0,w3,w1,w5],[w6,w17,w0,w2,w3,w1,w4],[w73,w17,w0,w3,w1,w5],[w11,w17,w0,w3,w1,w5],[w17,w0,w3,w12,w1,w4],[w6,w17,w0,w3,w1,w4],[w9,w0,w2,w3,w1,w15,w51,w5],[w23,w9,w0,w2,w3,w1,w51,w5],[w9,w0,w2,w3,w12,w1,w51],[w0,w2,w3,w1,w15,w51,w5],[w22,w0,w2,w3,w1,w51,w5],[w0,w245,w2,w3,w1,w5],[w6,w0,w2,w3,w1,w51],[w11,w9,w0,w27,w2,w3,w1,w5],[w11,w9,w0,w2,w3,w1,w15,w5],[w11,w23,w9,w0,w2,w3,w1,w5],[w11,w22,w9,w0,w2,w3,w1,w5],[w11,w9,w0,w2,w3,w12,w1],[w9,w0,w186,w2,w3,w1,w4,w5],[w9,w34,w0,w2,w3,w1,w4,w5],[w9,w0,w2,w3,w12,w15,w4],[w93,w9,w0,w2,w3,w1,w5],[w9,w95,w0,w2,w3,w1,w4,w5],[w9,w39,w0,w2,w3,w1,w4,w5],[w9,w21,w0,w2,w3,w1,w4,w5],[w9,w21,w2,w3,w1,w4,w5],[w9,w0,w2,w3,w1,w126,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 449) (nx := stop_x_6) (decHints stop_P 4112 [2308939440388116939,10379392033959706800,3738111870889492959,13254707251022704864,9816577438503153,793445043353422594,12725167827810556704,1288080147802562058,5224597815398424590,4831817117749218824,1808504273554956596,16446610040129557177,4726599874418138641,18010347720081408404,1008999833664538104,1809904855067849756,17423038910255194126,5196671909721255965,9223904398126892351,2919942380057821412,1153169392426553360,1691127056647526414,9430943344188330000,1156033129351321713,13654809616768305920,16189034088136486680,16149366497382424593,4684075669775233042,628498636487999770,1225026313224470544,16252102252075070528,8133960020832409584,1156050722773201313,1207247275344005873,1009001893151247888,90373138484871180,2161921383737851968,351630420431003905,80502599444201742,16147621339994264036,12785860109659582737,594903827711328536,16433662188897468688,639793588447751697,1067880053776320688,16442096950751265025,5679565830680872960,795270167607566400,13693495471937425888,18305181490633564171,4072155951657980954,6792137226550752388,18239002468229084232,16275906642853524655,1689999686928111793,18136792551977087281,18239004316576105818,2157543847384202844,3044183767000169408,14772334268981043548,18159040476286162373,2160603980069916701,17412804481879957968,11176452941394784035,12097015068518722347,2067533703157849265,9386546030093172494,17446580472926586735,13697893477523329805,8205592268960739819,828100347851313168,679487942480138256,1234924412720578736,2170165533510478322,12644685883141924832,1011355026928369848,49653922031923211,11889529267871939088,51193948759828277,803265545768132779,828102547914609120,2162056171406363312,65317622261874913,9598162430845267457,16144007107569591125,1013837879635882001,76807544668986336,1960632169003682254,10799763374847240594,1215990593655247504,11171662594570196448,3593972549641240761,9453592472791677059,16078710455593894984,9764792949613645569,13294645749506148216,14437569809442456567,1048442508977308421,17711600854331746304,4284110181558867882,8585931425884436283,2157258819745671044,6865591724362397441,142010481898902524,8590431002977369151,13186854101074544515,9185161069971096567,1287750181093596284,9142834439997324144,16125973060053361119,1287883866913927921,8901286029294533504,4574251074746561992,6871468818098931644,4553620543874856893,3386909420028428477,12492976509662944298,792832410132414640,49701165782016480,16143997920346135644,17297075333126161856,13098071265705462676,52620289689938774,17991638583395229788,3386719057947111338,12707783761858350602,12844580554105626112,16143998074682960678,77933460952322065,4504770836443139,13295053676878189873,799110758245985054,1239458453237334033,10489332620484243680,10024467425133650321,1014455132976209729,5845101730199440921,17423035045360275857,2168798433884633466,17478940659109401,2158932723407723697,2157797003195683247,17982874068189325775,872768908357103901,1418529296627084332,2067909870515989278,868660636303433242,17587705564565739761,16221474244038616115,10020838655742843069,1576277873546756321,3754924696956559486,14776862043672353588,4738037689833626427,16463783604939342015,12917247012887218097,13003048003989030833,2378709136286303671,4835534609024332768,17149901650455278683,12961477668153007643,16139480784295456262,52600683752587522,12961590561078183422,810096166831812096,1512647731629958880,17150000942173744641,279505880255171041,423626428457551198,12539250633266299198,4468418836798242305,5621352165967810052,16152427120553755107,810087058751291442,8155580013335160032,14634192419735630200,1880268336664769505,3312529759234601242,16225478182752162112,4472840411863101551,1046030840520630731,5620686812873032415,13280553123726460600,73112098164468614,76576655833694510,2195520702597545246,8339102074529544047,11606030424925593367,12745204745951570568,76564509615001096,1215998596915134992,5450117173821316624,1886464965906837921,12124124578094092565,4905619222329140289,10048341804008451866,1360104864083976609,1207248241192669408,16145422946725993985,76565608909375668,76578833599545104,1067880052768826398,5471899799173492228,11886144013033582608,7926649807481971729,801095444991069169,16260896378166398784,1813615341303161233,13007583759921530905,2919461616544267843,4806612143296757314,14029480995548637995,3109113410827546530,3322037058787778858,1055935382338775805,11919719855236817121,13410079913859033882,1016228104603016098,2168677703697015083,2788919132892921865,4683755778260175708,1373019675109167630,5849206252756472364,1351514301350931217,3178609000196399563,1257878099332238340,14392691562649870592,1983620402403038992,13003927575593546615,5942306391664829505,9778512054039577719,49683494989850552,5876019253950558,792965595008991969,12889335230989603296,10329614943885724416,1720393753883125075,16455590844557169120,1225029762933868785,1216124791653720080,9288997427950304,2168678434594807825,4841161456258036409,5425590573985215201,3320580865434263113,1287777987459199371,290187562923011912,2161921610871791627,13010340790277616644,9508450174427798337,289550090216604672,289449026955370507,12878340108646867310,2234593642976240786,84989080363961150,17618396141196101089,49610442474054706,296675382445933582,10489356339398788532,17370403416722964993,1274994916272873757,2312845317970649104,1225420626081132560,4824532850901382191,16183087199879794945,1233506584749510672,16252091368588185108,6780367021093809072,836508987849315775,5302301654110967776,810094954009406980,3405550212901605600,794601666068623124,17956183716096121824,98518308231589698,80503209170370846,16088756781349855518,13915547017799222546,15294704603191581947,3117351090212323148,12746377777808425775,4738546450879424591,3798927070516003868,1359833632667398539,7778643447733360824,49542912977794115,3311431252564885515,13784131834797573025,4958777599659622856,136264831201726384,4604553604635652,14667283904091238411,2094982934644245745,4848489261766363966,2182242006728578100,1359891455453043121,4740248954147380810,5481407611275266292,4486080308441316110,4469171869056093007,1162455374747524881,12835568698313478681,157060914747297564,1015870751770775777,806992116944404633,626809911707205760,14370626105106448,1166433471755715763,12906754741877399680,12912066637041184772,1309981119026082560,16357129925511226079,208010226847387140,16303040525291822580,2314867460565495809,1153731858146467854,6773607491070460161,1225278170724182562,3310759258136293600,9093014153784852546,4679208273800405727,16305362694922378740,16355942775862065985,1374499774489832949,16234207897092756494,16252086970588810032,2309819805636368821,2238815751171481662,1155473342548024816,17294420849484046626,1297599651728388381,63338333719552526,1160997477707489505,2512764922169036802,21972644933799973,12875949806077350091,3310580244483649492,1264247254246282354,16080979964359652025,16229581185812074514,1342513943454748144,2512758664051169550,13371435309112913815,2182893015133049524,1781914354951558329,6103859699654113818,11227783182132009541,10707608940218913099,12835785952323711205,2203167639567485746,18316670191408464355,2512830612457079821,1014348473096331561,12759231635316382377,4301812518808276499,14817277266290852063,14537365303460150196,13478167074016459280,16073756851519664083,13815686085173885730,872777416057725354,1851561483414135052,1301753202175195918,13771086330165518684,9286437948042750969,15280725733694894091,8921643509976542716,2165034055770574859,3314595788989008975,49704498791051474,16184804614258097999,49345048093786291,8634273096863397,792827370716225034,14991120627346952672,2512727907686653451,5404516425572331688,8921643506372509875,17450875713670610955,690141472178774751,17380199163210361095,795171965833847597,2427925312916460000,15218471342211904153,24076]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w22,w9,w0,w2,w3,w12,w4],[w13,w9,w68,w0,w2,w3,w1,w5],[w9,w68,w0,w2,w3,w1,w5],[w68,w0,w2,w3,w1,w5],[w13,w9,w136,w2,w3,w1,w5],[w13,w9,w10,w0,w2,w3,w1,w5],[w13,w9,w10,w2,w3,w1,w5],[w9,w10,w0,w2,w3,w1,w5],[w9,w10,w2,w3,w1,w5],[w13,w9,w0,w2,w3,w122,w1,w5],[w13,w9,w0,w2,w3,w12,w1],[w6,w13,w9,w0,w2,w3,w1],[w6,w11,w0,w2,w246,w3,w1],[w11,w0,w2,w3,w1,w161,w5],[w11,w84,w0,w2,w3,w1,w5],[w6,w11,w0,w28,w2,w3,w1],[w52,w0,w28,w2,w3,w1,w5],[w0,w28,w2,w3,w1,w161,w5],[w84,w0,w28,w2,w3,w1,w5],[w0,w28,w2,w3,w12,w1],[w0,w28,w2,w3,w1,w5,w111],[w6,w0,w28,w2,w3,w1,w5],[w6,w0,w28,w2,w3,w1],[w6,w11,w0,w2,w3,w1,w258],[w266,w11,w0,w2,w3,w1],[w11,w22,w0,w2,w3,w46,w1,w5],[w6,w11,w0,w2,w3,w46,w1],[w11,w0,w2,w3,w1,w15,w5,w35],[w11,w22,w0,w2,w3,w1,w5,w35],[w11,w0,w2,w3,w24,w1,w5],[w11,w216,w0,w2,w3,w1,w5],[w11,w0,w2,w3,w1,w197,w5],[w11,w0,w2,w3,w16,w1,w5],[w52,w11,w0,w2,w3,w1,w15,w5],[w52,w11,w22,w0,w2,w3,w1,w5],[w11,w67,w0,w2,w3,w1,w5],[w11,w0,w27,w3,w1,w15,w5],[w6,w11,w0,w27,w2,w3,w1],[w0,w2,w3,w1,w160,w5],[w11,w34,w0,w2,w3,w1,w5],[w11,w0,w2,w3,w12,w1,w15],[w6,w11,w0,w2,w3,w1,w15,w5],[w6,w11,w0,w2,w3,w1,w15],[w163,w11,w0,w2,w3,w1],[w11,w39,w0,w2,w3,w1,w5],[w11,w0,w2,w3,w1,w110],[w11,w23,w22,w0,w3,w1,w5],[w6,w11,w23,w0,w2,w3,w1],[w129,w0,w2,w3,w1,w5],[w11,w21,w0,w2,w3,w1,w5],[w11,w22,w0,w2,w3,w12,w1],[w6,w11,w22,w0,w2,w3,w1,w5],[w6,w11,w22,w0,w2,w3,w1],[w0,w2,w3,w1,w451,w5],[w11,w0,w2,w3,w1,w257,w5],[w11,w0,w2,w3,w58,w1,w5],[w6,w11,w275,w0,w2,w3,w1],[w6,w11,w0,w2,w97,w3,w1],[w6,w11,w0,w41,w2,w3,w1],[w67,w0,w2,w3,w1,w4,w5,w35],[w34,w0,w2,w3,w1,w4,w5,w35],[w0,w85,w3,w1,w15,w4,w5],[w0,w2,w3,w24,w1,w15,w4,w5],[w0,w2,w3,w1,w125,w4,w5],[w74,w0,w2,w3,w1,w15,w5],[w39,w0,w2,w3,w1,w4,w5,w35],[w0,w2,w3,w1,w107,w4,w5],[w23,w0,w2,w3,w24,w1,w4,w5],[w21,w0,w2,w3,w1,w4,w5,w35],[w21,w2,w3,w1,w4,w5,w35],[w0,w2,w247,w3,w1,w4,w5],[w74,w22,w0,w2,w3,w1,w5],[w10,w0,w2,w3,w1,w5,w35],[w0,w2,w3,w1,w203,w5],[w13,w0,w2,w3,w24,w1,w5],[w0,w85,w2,w45,w1,w4,w5],[w149,w0,w2,w3,w1,w4,w5],[w38,w0,w85,w1,w4,w5],[w0,w85,w2,w1,w65,w4,w5],[w0,w2,w45,w24,w1,w4,w5],[w56,w0,w2,w24,w1,w4,w5],[w0,w2,w86,w24,w1,w4,w5],[w38,w0,w2,w24,w1,w4,w5],[w0,w2,w3,w24,w1,w440,w4,w5],[w171,w0,w2,w3,w24,w1,w4,w5],[w0,w2,w24,w1,w264,w4,w5],[w214,w0,w2,w24,w1,w4,w5],[w0,w2,w24,w1,w65,w4,w5],[w53,w0,w2,w24,w1,w4,w5],[w74,w56,w0,w2,w1,w5],[w74,w38,w0,w2,w1,w5],[w74,w53,w0,w2,w1,w5],[w0,w119,w2,w45,w1,w4,w5],[w175,w0,w2,w3,w1,w4,w5],[w0,w119,w2,w1,w65,w4,w5],[w0,w2,w45,w16,w1,w4,w5],[w56,w0,w2,w16,w1,w4,w5],[w0,w2,w86,w16,w1,w4,w5],[w38,w0,w2,w16,w1,w4,w5],[w0,w2,w3,w16,w1,w201,w4,w5],[w213,w0,w2,w3,w16,w1,w4,w5],[w0,w2,w3,w16,w1,w15,w4,w5],[w0,w2,w3,w16,w15,w4,w5],[w23,w0,w2,w3,w16,w1,w4,w5],[w22,w0,w2,w3,w16,w4,w5],[w13,w0,w2,w3,w16,w1,w5],[w0,w2,w16,w1,w202,w4,w5],[w173,w0,w2,w16,w1,w4,w5],[w0,w2,w16,w1,w65,w4,w5],[w53,w0,w2,w16,w1,w4,w5],[w0,w2,w3,w16,w1,w204,w5],[w0,w2,w3,w1,w439,w4,w5],[w290,w0,w2,w3,w1,w4,w5],[w312,w0,w2,w3,w1,w4,w5],[w52,w21,w2,w3,w1,w4,w5],[w52,w10,w0,w2,w3,w1,w5],[w67,w40,w0,w2,w3,w1,w5],[w219,w0,w3,w1,w4,w5],[w10,w0,w27,w2,w3,w1,w5],[w0,w32,w27,w2,w3,w1,w4,w5],[w6,w0,w32,w27,w2,w3,w1,w4],[w6,w50,w0,w27,w2,w3,w1,w4],[w6,w0,w27,w41,w3,w1,w4],[w365,w34,w0,w2,w3,w1,w5],[w166,w34,w0,w2,w3,w1,w5],[w34,w0,w2,w3,w1,w4,w5,w461],[w330,w34,w0,w2,w3,w1,w4,w5],[w34,w40,w0,w2,w3,w1,w5],[w179,w34,w0,w2,w3,w1,w4,w5],[w34,w0,w2,w3,w12,w1,w4,w5],[w34,w0,w2,w3,w12,w1,w4],[w6,w34,w0,w2,w3,w1,w4,w5],[w6,w34,w0,w2,w3,w1,w4],[w225,w0,w2,w3,w12,w1,w4],[w60,w0,w2,w3,w1,w4],[w0,w32,w2,w3,w1,w15,w4,w5],[w50,w0,w2,w3,w1,w15,w4,w5],[w6,w0,w32,w2,w3,w1,w15,w4],[w6,w50,w0,w2,w3,w1,w15,w4],[w6,w0,w2,w3,w1,w124,w4],[w0,w2,w3,w1,w124,w4],[w6,w93,w0,w2,w3,w1],[w367,w0,w2,w3,w1,w5],[w0,w105,w2,w3,w1,w199,w4],[w40,w105,w2,w3,w1,w5],[w13,w0,w105,w2,w3,w1,w5],[w0,w105,w2,w3,w12,w1,w4],[w39,w0,w2,w3,w1,w4,w110],[w39,w0,w2,w3,w1,w199,w4],[w39,w0,w2,w3,w1,w4,w5,w460]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 449) (nx := stop_x_6) (decHints stop_P 5151 [80502061831946896,16111909906013555022,11027345784838026017,16076500590780501204,13838225529266952466,4907546035750782392,1027613345369159359,955989375856538651,12984686149181408244,3665720932250103365,1959546441595729333,11392771020498723867,5737334429920936372,12974337556903998587,1964046299919238881,16094558174869766580,5205964168556427058,16443561638214454484,10106574663401399424,3189045845411607387,8037899493488964379,15268395513851117787,5917154650191491532,10113778324443200461,8012942972894260268,15618712209643307227,5202466312184852688,1953228824426132191,1027859633574638404,2021637748732097563,16463824673078900148,14264116208338253553,4739013062893520191,18172833031334523932,502067031917450029,4765616790532337140,4595348520630007540,971445303430661109,959862604874314180,3311756301052115835,8033086115819576068,13313176738627274683,2440752465239848373,2607013287335511989,950742976900848475,13838202968635083568,14007089797196123176,2607015955227642920,17645257309393259274,2440963095617655085,10127470420429007756,7711764413250668847,13980774181065402037,1034514764336592311,795505656184976095,12685236223724598752,13033517380127104512,1032084874743978418,6309788936263755131,6137063900458432949,1853710301840645019,5423493046572067249,1447032392111141348,11823256011719717963,3312873520836460939,4950269771256244804,5418975236649271779,2535830367678239563,11187437578731012625,14223544073654034331,3312874113452825547,2709849635055967108,17488977976989997493,12784341363365081629,4268175587899849673,4912858314759576475,13381956869735446970,4837485171712967609,10677463157311814472,4879054544660742692,12910498754451485906,16445785804522316578,2173623296286925617,16369210542447784491,3594491657672989762,4738881007522079796,2174467721377537826,1025460797384306191,13822074052094910251,12876549309988270770,10439100033443689139,16305361801408358951,4806099680995979827,16080980028822828075,12847981534023813008,2469183287944491563,13557193551869846059,16297184705927635533,15011305844645175985,3310756046035923492,2157984760616135461,5702238534134522482,17560294619960488628,3119577416757623628,3108837495728655659,16080738945748902367,12847910686859066434,14919910043547737586,11798240439215977140,11797841328853066725,13448516131565779644,16237061745417001634,1445970238159016031,11723117477290435598,4916615837641675450,6614012909400994645,16554205416566893627,13937262249104483744,1349306074012037835,16513639058564517435,5971514826721374784,1780138870756909331,5026374881354259281,3570103332819231764,16252236572907385627,1567781884854671537,1459522706056733726,2167667993165804318,12876549589144019339,3655254619942176028,1890976080921762618,3312610192009796110,1466138560668224404,16076497940179837324,16252306956137395794,1783954667773762737,872034023045213470,12885274674271980357,5875914746392081073,10047866192245767732,1015328280591562635,3136794708784919847,13449079603778937528,18035690252775969460,5859498276451681581,13050906944403905323,1347028375149124434,4263548865635426783,1021096855797312299,12270917328071573220,1966695672342393883,18056388831684598852,6292061578894222637,1693668435855373140,1302561607473924977,9834303603898546209,3265918717770051615,11936117540683160350,12669392907357104565,3038551082543324154,4299267394098084394,5971678249857204129,1421539751506399790,13446527733023708571,6510687334670973609,15183938598886583386,1881751339774631855,12254552056725158443,11623896058461004091,12762000340949908401,1999001391579467292,5828162667133152014,10047866192245771828,3684245862858454923,3312888801999223415,1490994085076480501,16234076970126190606,1539699681511815728,16081134134416321310,12669534135367149650,12672657521889173294,1273000398547432738,1919583067575374559,12748049729380268705,16442893152372919970,1966695671453692175,13034574300358318923,3310817386710838777,9288453458413038390,1691304756489228775,16077419803195412785,2273113328059284258,11192961159993883568,2171497167999655723,1237253134239869851,3115131031387398879,2157472821509615915,3004150243155192722,1518480193746483754,13053171086090613170,16081036305396471059,14207620061176133218,12261985348697846459,12878521121944578859,12876549629754077458,11681759857757827763,12878654058712641323,2464280496185081362,1288748658654781731,4993261956221853202,11868006340216873285,5881949207325810913,7124489090731422433,16234092048139203911,1246110838971110583,5880309254868536267,11172890907070018017,13569728054264156385,12770829423632560609,16229587333390081555,3104865465880220337,13048386015872605995,14665459757134195538,4256659396782897377,12817696519132697057,11194177438305299218,11392332801411496370,12797922431324107163,3612195528028597753,15515738342911216459,1023639905132277771,12811649903003691833,1282420108295287583,14194230086008310531,18383429868283163029,2075261992165127469,17343586821621989392,16069126092404820818,13127418092307073634,2304719291419509589,12982827989720949679,5409599120673191412,3183177747944223307,12837705540770646193,1779503683796054729,7124631036204622354,217055151387640077,796964372846866914,2531648677660856496,4116221387755061504,1781471622203375792,17398214379144024658,16126355607201989933,14742857904556995186,16933685012105784268,1186676424571590942,5971722657153232656,14757942747037962261,5998428567091481356,12993428839907677675,1291141337698317646,2211523322754886589,5471066634335620641,16977422616114410059,9170505479213003234,4865369399433176142,5129025709158937011,4878596981192489796,4995888316560568756,1964162190840963634,2677023996559172018,12977996728756348594,1031920366543575873,8277436148842046059,13096946120817755204,6648474273179367382,13096520726807018859,12715682581912029958,7710264011453757392,13695465289181562987,5196671777748582408,12046550114908378171,1276539531981784367,1369253720472101343,4111276327476181249,10356435120236273205,2538220271574403896,2049946045418383630,1288907006313107694,1264257150361820690,17924239520418205705,4268281305453287213,18125735036827209988,16077322628153663371,207510798249799729,578763069374461665,1742312711621432328,9015718138363113744,17371560342484553905,1156097091504781357,5625013724701187856,1239016938029713416,63331951866668046,16213241319694348767,15551422301501253808,7506929591027023031,1233576696229703931,14996055474895631539,3310446772130794263,16111678180174127496,3313385845435730562,4625254958298948040,4913674734404006623,3593591994034888179,13849003164219747858,16110379727849086031,3319348196314955138,11349879251827002251,16279272205429432203,11031867151468442625,17373176022420263313,72305605734430765,1834985899435267297,3321687166539654158,687811287146627332,661458157018517755,10706098849366768924,13387821912739123456,10056838765400399544,4682346468463350161,1155488043408847583,16445819696112046094,16224549653774691861,4264379787726737439,13394020040496590305,5413396988658839828,16445821896616711346,71521800658198037,3320194033685114091,17296163367098039824,1734168299098622253,1626607667068113631,833183529424064705,3310164434508355851,2995987966871206729,2218886808392151193,13812787223043508497,76635632771345916,1066006149294128075,1770723336039306399,16116463252493931231,869212419312974738,15649441987921057039,883844682131194337,10583245891006501041,3310444862990192670,4472092220012552185,16080715935322671112,16406829020780294176,1206980162030420160,220991716226892350,17879108199108501251,1131370849282083696,8012216808912379851,1153888196551042227,17373956948251050443,3310357986368649773,1170401140480675978,3313139554596371984,14056238210651054010,1013310754494932144,3587962322852647104,14321378628166591199,10487875416350306712,1090799080091548051,3314546929441542393,13821352656993635083,12190677528975874246,14290730797931537119,3722838570702992639,17488285610861862809,9825497541035113261,17437884224470692575,2067468621838791391,10443905466585185532,11038570324295252375,2440715900040699665,16094226769782320637,12889251684734811042,14318836243176898200,10102060716578781384,2567860413857841587,11736223367738982432,626808605985747004,795926430020472587,7710317081210517263,10464985777569530987,16072108933217194443,2237386945822957218,11041484439776489720,1808636777516833820,13335500380851260185,1130566101063819664,13487700483025122015,1155530207297049617,2069689560650059790,3310421744853761201,8140291352702007802,43428045137724129,2214024000484475281,1015874772143910385,805564869351706640,13348982325074071033,1801687243552297907,868237408947932190,15721495706050587532,10158763933732567371,7727788666201543609,10858716735111517587,18161904600043359339,1094638661242392332,864885470088935155,14075226307504902320,3459644131730264064,3607384403317820288,16726371290242689059,10444423916001855520,12745396608850534402,13839846794348998670,17514230880205189600,3346176782324656944,10284113197282093945,4000056438949866375,17832972169412033396,8224996176752319277,6175482396033571598,8614132030547223387,3522393351069439761,12747225649444232759,18304796003644453687,9596591269696506630,2531875103552826147,3606962066217730275,4012962575907255310,2529670265722051358,3581237112343683875,3461878345701111731,14041955430521417803,152200661590671394,113367204152478480,16184564917536426286,8574890937008971792,8374306473890264949,2840403791688724938,8208523330403018616,13220448847131211575,8023382259382318011,9774905072700327282,5489311539137282552,15515729847496651211,12895816880651484443,8149124399746208567,8219387298091333818,8824572192155924494,2675573017735719560,5909139559430206193,49669075727229202,792832410397833149,111514632926994912,6035631994615611182,11253914929612914725,5971680468247691999,17324272379161681420,13244011121898863661,3310341512824359680,18357480367636476268,13105593860204788781,5489313599750933248,16114407279569142357,2161921403931987282,2454836803899887809,1153133710535626241,16114090645442469377,12961532476223246546,17303624573775932928,16072962576034816089,3588293515947290194,1779004526639055024,2308957655596806623,1157351925693743360,3312308728253133279,940971604352823788,7718240442328662751,2314862772018860767,12811368486820049152,18429805959585803766,2440963095663766829,712095410150056160,12888749844106239762,16149958986778684928,14979018221796851891,16136944906201391136,810093585254970834,12539532135302713824,4069062797946773515,1034233242995817127,12081603809053738887,6524179464822726234,1009651129590737438,16154468492037459464,4043724363734757506,3536419803481235509,3481248645622149345,16223621326644850913,1964664126684007985,220117890015036163,16149386957984902659,16222546408787468311,2387435615352128000,2585089417892929025,16144006420375802080,16361023292931448373,2729193507167282048,1022916213958894366,9590063682150456]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w39,w40,w0,w2,w3,w1,w5],[w39,w40,w2,w3,w1,w5],[w39,w0,w187,w2,w3,w1,w5],[w13,w39,w0,w2,w3,w1,w5],[w39,w0,w2,w3,w12,w1,w4],[w6,w39,w0,w2,w3,w1,w4,w5],[w6,w39,w0,w2,w3,w1,w4],[w13,w0,w2,w3,w1,w110],[w23,w21,w0,w3,w1,w4,w5],[w23,w10,w0,w2,w3,w1,w5],[w23,w0,w32,w2,w3,w1,w4,w5],[w6,w60,w0,w2,w3,w1,w4],[w6,w23,w0,w32,w2,w3,w1,w4],[w6,w23,w50,w0,w2,w3,w1,w4],[w0,w154,w2,w3,w12,w1,w4],[w133,w21,w0,w2,w3,w1,w5],[w127,w21,w0,w2,w3,w1,w5],[w21,w0,w2,w3,w1,w4,w5,w459],[w338,w21,w0,w2,w3,w1,w4,w5],[w21,w40,w0,w2,w3,w1,w5],[w179,w21,w0,w2,w3,w1,w4,w5],[w21,w0,w2,w3,w12,w1,w4,w5],[w21,w0,w2,w3,w12,w1,w4],[w6,w21,w0,w2,w3,w1,w4,w5],[w6,w21,w0,w2,w3,w1,w4],[w153,w0,w2,w3,w1,w5],[w6,w0,w2,w3,w1,w126],[w22,w0,w32,w2,w3,w1,w4,w5],[w22,w50,w0,w2,w3,w1,w4,w5],[w22,w0,w41,w3,w1,w4,w5],[w6,w22,w0,w32,w2,w3,w1,w4],[w6,w22,w50,w0,w2,w3,w1,w4],[w6,w22,w0,w41,w3,w1,w4],[w13,w236,w0,w2,w3,w1,w5],[w6,w13,w0,w136,w2,w3,w1],[w13,w47,w0,w2,w3,w1,w5],[w13,w0,w2,w3,w1,w75],[w6,w13,w10,w0,w2,w3,w1],[w10,w0,w2,w3,w1,w140,w5],[w47,w10,w0,w2,w3,w1,w5],[w10,w0,w2,w3,w1,w5,w75],[w10,w0,w2,w3,w1,w75],[w103,w10,w0,w2,w3,w1],[w112,w10,w0,w2,w3,w1,w5],[w10,w0,w2,w3,w12,w1],[w10,w0,w2,w3,w1,w5,w111],[w6,w10,w0,w2,w3,w1,w5],[w6,w10,w0,w2,w3,w1],[w13,w361,w0,w2,w3,w1,w5],[w13,w325,w0,w2,w3,w1,w5],[w267,w13,w0,w2,w3,w1],[w13,w0,w2,w3,w1,w431,w5],[w13,w287,w0,w2,w3,w1,w5],[w6,w13,w0,w2,w3,w122,w1],[w13,w0,w243,w2,w3,w1,w5],[w13,w242,w0,w2,w3,w1,w5],[w13,w0,w2,w3,w58,w1,w5],[w13,w185,w0,w2,w3,w1,w5],[w13,w180,w0,w2,w3,w1,w5],[w13,w0,w32,w2,w3,w1,w5],[w13,w50,w0,w2,w3,w1,w5],[w6,w13,w277,w0,w2,w3,w1],[w6,w13,w0,w32,w2,w3,w1],[w6,w13,w50,w0,w2,w3,w1],[w6,w13,w0,w41,w2,w3,w1],[w357,w0,w2,w3,w1,w4,w5],[w355,w0,w2,w3,w1,w4,w5],[w358,w0,w2,w3,w1,w4,w5],[w356,w0,w2,w3,w1,w4,w5],[w0,w2,w45,w58,w1,w4,w5],[w56,w0,w2,w58,w1,w4,w5],[w144,w0,w2,w3,w58,w1,w4,w5],[w144,w0,w2,w3,w1,w4,w5],[w0,w2,w86,w58,w1,w4,w5],[w38,w0,w2,w58,w1,w4,w5],[w0,w2,w58,w1,w441,w4,w5],[w293,w0,w2,w58,w1,w4,w5],[w0,w2,w58,w1,w65,w4,w5],[w53,w0,w2,w58,w1,w4,w5],[w0,w2,w3,w58,w1,w456,w5],[w88,w0,w2,w3,w1,w4,w5],[w0,w41,w2,w45,w1,w4,w5],[w0,w41,w2,w1,w65,w4,w5],[w0,w32,w41,w2,w3,w1,w4],[w6,w230,w0,w2,w3,w1,w4],[w6,w209,w0,w2,w3,w1],[w6,w229,w0,w2,w3,w1,w4],[w6,w276,w0,w2,w3,w1],[w6,w88,w0,w41,w2,w3,w1,w4],[w6,w88,w0,w2,w3,w1,w4],[w6,w313,w0,w41,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 449) (nx := stop_x_6) (decHints stop_P 3213 [1015412983153628387,18048032807238836602,3594619791156392461,8295876424086727331,16866823044665419690,517353081666166307,8071419077943746571,3312202039960809696,2729193504751420333,2161921386154033182,2308939363374862562,1009402263024574466,8922439490210963970,3310442736292769803,3314318234721579469,16143998070388952061,18026235854619563301,1021739748831720749,12961392940020719664,1011085595577044480,9447998875962835176,3312172801128149875,12905983046463906733,2176684687775179569,8867169305928722488,3310562585840038627,219569772544659645,16347944536607764491,12685283365350248689,1432953005656907264,16143998057516445169,2690024326365319204,27830426190197215,76230099231498110,11177946378833547999,16077238100019045087,869215481550913490,1305481698214940928,16146901177313657100,8464247270362972337,3884176755158580151,4914631647274943352,17380199233934027555,16076493329999013677,8194145004079150818,13219115727937089144,9615870564030446513,9832328714173411815,3312646976474052795,16965648202373122974,2360932652295503216,9328983802295412517,3536189337548583191,4500752852228448530,9734299693409574520,3313209923745972664,1320144818217413566,16078152283288842251,8921643510162750690,2161921383738499807,2374507373715971858,2691150226137735903,68363227149372160,7124604647846915568,16144030282958179844,17500758551346163184,49552242825563155,2153529776191640146,13038729103355616543,49552094488878848,6476984792421424990,16122374228607172645,8324766957125371234,5888205212937034523,8336646177953829301,2185146179572407067,1982067737584841144,6796179999598686693,3312801244155081439,136520990123614335,2185920235173841726,1446202536813977568,374325455326546700,580402191129163521,5417842446626409987,10317168205468021483,2069952543362200031,16114037846179246815,17500738219476585202,3310163356991665847,356592512154995087,2157382600227086588,665971996980600786,217070114669914120,12845392621468352560,17708631852799525510,6573948597730787117,13573056921290821858,169899791028970069,3310151983359569952,12707816036579868863,13237453388435357921,14928853185122730033,14447549463800238131,15162331176765927976,17924804606416159154,2428884635935239981,2689305530755011157,12806050529768120757,1953170416909966209,12833888611965448626,18387624110364799201,279059717819801195,8965396282486945728,5934430554431847483,17561036670543188725,2306092032889025309,17296004033472934832,3313153423987371821,12261924630834199427,1980206678162217755,3251065875019727839,8887774622971836187,3761035345286349637,1964615836322462491,6591962887575271182,17596562218724623327,17586023511589450541,12804530577540862013,2739278701022785971,2883393770265376181,3322380778483715099,8138532284152617773,4463545320206185183,16076473111196983184,4259883140301042179,2541533614512582427,4259055277022976795,13050096587956663579,6320157466912839093,12805734334262087255,13200118616191343473,13194288524503699889,6570503328505754321,1983085455464068535,1982067739299264539,13852497279066366392,16104940393002238943,2679119669741575683,8659910827158164773,8194047851709445922,1978120061461209627,18028717937960613659,12833881394651468845,8323512046428494625,1964470700750369603,16725861248173815731,12839255137459909408,12837431241772573107,5914316279237178083,17849933307422381023,3331294263112798269,13645898016138466271,4261041725997184951,2860597551893295675,7007022555506561659,6582920281125246267,6573885950843640693,13003160127240887163,1959544517305646581,16310671411921574715,8483114698704640848,12818287089954288711,6573881226868955973,13352991729714050485,6582949510662282069,6580415718428619701,6611633876536089381,17705817159730987999,17704694461782282557,8969863858942735133,2158829189841247083,2664446387927350387,4277269512676815695,18135840796957717967,13092882068776114978,16696868978877488371,13200577566294128049,512135505869551411,16144006420476136968,1964048197674887973,121669431742841667,7720823474113152094,16149463121838081060,360768617067708595,12988486741209777422,4629753417707490881,4809897402382041796,12880347934243206208,9833331624738468901,16177790236754407863,216322363401188224,3208863175332508208,16308942405064469531,12817280687289124096,10235045171785595904,12987875756748049163,12988434115354451505,14065304740858692672,216258781019288129,9393101997709766840,17523754702057119968,3472297162118945714,5208413741672682288,4467765142727603632,17836638507032022531,16144006489194332477,4469940338175798053,17621475124045365683,2624240548642591037,4846792657171910148,7715216038901268915,216232919791170020,4621854310555454276,2252299752697872896,14047491422434993,2449993418180442115,16747626634162998792,12850660275646565873,8959547668135882278,13092649645326644917,8939094658441553861,4286366350103807232,13165623590548106108,12762935725494498997,16094594194736883125,7735938541841465107,144156688991869803,16077856168798456667,6587459567380445489,14004830824712330091,6603154424119801271,12745386713514404715,12618511891736567813,6603154419883302747,12745222158789369634,7710974900327023104,49576988925866498,795173397698977794,16213009318246617568,1378723672302808576,13529963044069422,3765872405395478531,1808622445424152577,3842416479046759648,639931164305261281,12734069235800858384,81695892283723776,5196888144577043984,135401618572775604,16239420758954941953,16410787195058839809,1157437273990778800,14950774058087617715,76756289065260822,3843632302908244240,8179910698928115216,1159703361429118136,3319082276921062579,136035103464816891,4468619570635911550,16213487528425300959,136035103464848898,13599941657596858750,795729808822307230,13372229328174059776,12795169507387216335,2166759236038561948,11448072462728703504,72562377542730825,1157453556760755377,14634975461667191700,135422503792017664,11041484418295136993,2160018849105698884,5926167301106286019,16398533357928541003,11446456161238881457,12819814000771654414,1202865789524462486,148073559741198337,5625590440489443632,4661234672171802880,4391291184142488712,1009105969989845176,1156494690245217041,12993149887905341131,9367399525907448755,17736265146526863840,72586497548710461,872769107795120144,17492789217077935391,13167984209218473773,76579894994145308,3036147437066586898,5561365964649473294,16518663590133936354,1289452351962365426,3312875580233432030,819093315583152559,16094225910586015920,1288041592353282339,810087073311964673,4470425021580333536,1184411567790558725,14637015495565779935,1157715108462441457,1153222920604106225,5949265003647016112,2584982562211238437,49551694857510064,3525177858]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 541 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w36,w8,w0,w3,w1,w4,w5],[w69,w0,w2,w3,w1,w4,w5],[w8,w0,w2,w3,w1,w72,w4,w5],[w0,w2,w3,w1,w72,w4,w5],[w284,w0,w2,w3,w1,w4,w5],[w14,w8,w0,w2,w3,w1,w4,w5],[w14,w0,w2,w3,w1,w4,w5],[w26,w8,w0,w2,w3,w1,w5],[w26,w0,w2,w3,w1,w5],[w8,w0,w49,w3,w1,w4,w5],[w8,w7,w0,w2,w3,w1,w4,w5],[w8,w0,w2,w3,w1,w30,w4,w5],[w20,w8,w0,w2,w3,w1,w4,w5],[w9,w8,w0,w2,w3,w1,w4,w5],[w11,w8,w0,w2,w3,w1,w5],[w8,w0,w2,w3,w1,w4,w5,w35],[w52,w8,w0,w2,w3,w1,w4,w5],[w8,w0,w3,w1,w15,w4,w5],[w23,w8,w0,w3,w1,w4,w5],[w13,w8,w0,w2,w3,w1,w5],[w8,w0,w2,w3,w12,w1,w4],[w8,w0,w2,w3,w1,w4,w5,w111],[w6,w8,w0,w2,w3,w1,w4,w5],[w6,w8,w0,w2,w3,w1,w4],[w7,w0,w2,w49,w3,w1,w4,w5],[w11,w0,w2,w49,w3,w1,w5],[w0,w2,w192,w3,w1,w4,w5],[w172,w0,w2,w3,w1,w4,w5],[w167,w0,w2,w3,w1,w5],[w0,w2,w49,w3,w12,w1,w4],[w6,w0,w2,w49,w3,w1,w4],[w0,w2,w3,w1,w63,w4,w5],[w0,w2,w78,w3,w1,w4,w5],[w0,w2,w3,w1,w162,w5],[w0,w2,w3,w1,w4,w205],[w18,w36,w0,w3,w1,w4,w5],[w18,w7,w0,w2,w3,w1,w4,w5],[w18,w9,w0,w2,w3,w1,w4,w5],[w11,w18,w0,w2,w3,w1,w5],[w18,w0,w2,w3,w1,w4,w5,w35],[w52,w18,w0,w2,w3,w1,w4,w5],[w23,w18,w0,w3,w1,w4,w5],[w18,w0,w2,w3,w12,w1,w4],[w6,w18,w0,w2,w3,w1,w4,w5],[w6,w18,w0,w2,w3,w1,w4],[w320,w0,w2,w3,w1,w4,w5],[w36,w0,w2,w3,w1,w123,w4,w5],[w0,w2,w3,w1,w123,w4,w5],[w282,w0,w2,w3,w1,w4,w5],[w36,w0,w62,w2,w3,w1,w4,w5],[w0,w62,w2,w3,w1,w4,w5],[w36,w0,w2,w3,w1,w108,w5],[w0,w2,w3,w1,w108,w5],[w36,w7,w0,w2,w3,w1,w4,w5],[w20,w36,w0,w2,w3,w1,w4,w5],[w11,w36,w0,w2,w3,w1,w5],[w13,w36,w0,w2,w3,w1,w5],[w36,w0,w2,w3,w12,w1,w4],[w6,w36,w0,w2,w3,w1,w4],[w20,w7,w0,w2,w3,w1,w4,w5],[w20,w7,w2,w3,w1,w4,w5],[w69,w7,w0,w2,w3,w1,w4,w5],[w7,w0,w2,w193,w3,w1,w4,w5],[w217,w7,w0,w2,w3,w1,w4,w5],[w55,w7,w0,w2,w3,w1,w4,w5],[w55,w0,w2,w3,w1,w4,w5],[w9,w7,w0,w2,w3,w1,w4,w5],[w9,w7,w0,w2,w3,w4,w5],[w7,w0,w2,w3,w1,w4,w5,w143],[w265,w7,w0,w2,w3,w1,w4,w5],[w7,w0,w2,w3,w1,w30,w4,w5],[w7,w0,w2,w3,w30,w4,w5],[w7,w2,w3,w1,w30,w4,w5],[w11,w7,w0,w2,w3,w1,w5],[w7,w0,w2,w3,w1,w4,w5,w35],[w52,w7,w0,w2,w3,w1,w4,w5],[w7,w0,w27,w2,w3,w1,w4,w5],[w7,w0,w2,w3,w1,w15,w4,w5],[w23,w7,w0,w2,w3,w1,w4,w5],[w22,w7,w0,w2,w3,w1,w4,w5],[w13,w7,w0,w2,w3,w1,w5],[w7,w0,w2,w3,w1,w4,w5,w206],[w112,w7,w0,w2,w3,w1,w4,w5],[w7,w0,w2,w3,w12,w1,w4],[w7,w0,w2,w3,w1,w4,w5,w111],[w6,w7,w0,w2,w3,w1,w4,w5],[w6,w7,w0,w2,w3,w1,w4],[w20,w0,w2,w3,w30,w4,w5],[w9,w2,w3,w1,w30,w4,w5],[w11,w0,w2,w3,w1,w30,w5],[w0,w156,w2,w3,w1,w4,w5],[w13,w0,w2,w3,w1,w30,w5],[w0,w2,w3,w12,w1,w30,w4],[w6,w0,w2,w3,w1,w30,w4],[w113,w0,w2,w3,w1,w30,w5],[w113,w0,w2,w3,w1,w5],[w0,w2,w3,w1,w435,w30,w4],[w76,w0,w2,w3,w1,w30,w4],[w76,w0,w2,w3,w1,w4],[w0,w96,w2,w3,w1,w4,w5],[w20,w0,w2,w3,w1,w4,w5,w81],[w20,w0,w2,w3,w1,w4,w81],[w0,w2,w3,w1,w4,w81],[w20,w0,w2,w3,w1,w159,w4],[w20,w9,w0,w2,w3,w1,w4,w5],[w20,w9,w0,w2,w3,w4,w5],[w20,w9,w2,w3,w1,w4,w5],[w11,w20,w0,w2,w3,w1,w5],[w20,w0,w2,w3,w1,w4,w5,w35],[w52,w20,w0,w2,w3,w1,w4,w5],[w13,w20,w0,w2,w3,w1,w5],[w112,w20,w0,w2,w3,w1,w4,w5],[w20,w0,w2,w3,w12,w1,w4],[w6,w20,w0,w2,w3,w1,w4,w5],[w6,w20,w0,w2,w3,w1,w4],[w9,w0,w2,w42,w3,w1,w4,w5],[w9,w0,w42,w3,w1,w4,w5],[w0,w42,w3,w1,w4,w5],[w9,w17,w0,w2,w3,w1,w4,w5],[w9,w17,w0,w3,w1,w4,w5],[w17,w0,w2,w3,w1,w4,w5],[w17,w0,w3,w1,w4,w5],[w9,w0,w2,w3,w1,w51,w5],[w0,w2,w3,w1,w51,w5],[w11,w9,w0,w2,w3,w1,w5],[w9,w0,w27,w2,w3,w1,w4,w5],[w9,w0,w2,w3,w1,w15,w4,w5],[w23,w9,w0,w2,w3,w1,w4,w5],[w22,w9,w0,w2,w3,w1,w4,w5],[w13,w9,w0,w2,w3,w1,w5],[w9,w0,w2,w3,w12,w1,w4],[w6,w9,w0,w2,w3,w1,w4],[w11,w0,w2,w246,w3,w1,w5],[w11,w0,w28,w2,w3,w1,w5],[w0,w28,w2,w3,w1,w5],[w11,w0,w2,w3,w1,w258,w5],[w11,w0,w2,w3,w46,w1,w5],[w11,w0,w2,w3,w1,w5,w35],[w52,w11,w0,w2,w3,w1,w5],[w11,w0,w27,w2,w3,w1,w5],[w11,w0,w2,w3,w1,w15,w5],[w11,w23,w0,w2,w3,w1,w5],[w11,w22,w0,w2,w3,w1,w5],[w11,w0,w2,w3,w1,w5,w206],[w112,w11,w0,w2,w3,w1,w5],[w11,w0,w2,w3,w12,w1],[w11,w0,w2,w3,w1,w5,w111],[w6,w11,w0,w2,w3,w1,w5],[w6,w11,w0,w2,w3,w1],[w0,w27,w2,w3,w1,w4,w5,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 541) (nx := stop_x_7) (decHints stop_P 10260 [1252860471922267878,16363287263702818575,10022424614880550423,2386399146868302102,14610580993557267937,1793349589468906298,12997383039921472275,16299848542292933391,3472470957103263745,12742637041363202819,2450806058733547535,216225566776241952,224620343338340575,3617403086087336991,12904526001609051650,433223023376408068,6947576507678461974,12898365468047323616,16090810128207585284,1010545805114606096,3396653053459968262,17151411653275990256,341957326270107142,5899887262773211662,61662674950036997,1010528182324962083,220116996717666476,17573129635805114654,2171662038430916877,1589877184157298656,16916962076273828143,2176561654869159856,3828054392720859410,16072837103086522115,4549518765004308064,16378245491502034959,5905031731962773424,10377985633768584187,17537122841419711473,12416975162741879752,3329955416842248108,16577173348565897035,14850111843346883,977158862910332675,17632927764333586160,23063368452219894,5196576727706566863,3472284053202329392,3479875192645349600,9160337357409374704,2531903274077441825,4237773028781048035,18425602371506392846,11020558714828612448,17532763079746908387,1079488420443775948,18108466002612709623,18428647087625419823,17677434436000348956,3834062283321856801,14051146981300122165,6855881815782257103,14986627526268237047,3619684342272359217,3441594204424437682,2189356284445349164,1038843251104584159,1386210604413612035,3530840688170513939,2192179201038168545,4627702242163069407,4121129216535154448,17798524820402341494,16424761826945273728,2661881630160386416,7149198769824272756,1312644334972103367,8585846542119731489,16075641810738155521,16079836355366613872,4507446728848240,17317736810978078731,2167487015412687897,135390623455842528,2163469473427620126,4612587482140819462,7124773710914977867,4046232908490246,3490536439914692707,72094977603006720,5181092814695886960,67861047243863055,8232429490270572768,1036174124211106272,1401013185176232753,12686921754450400436,2182276117226155800,1013313082695307151,10019963882087739615,1780117310777127137,11256036727800928079,2003877771174885827,8219390877520446644,6722742928092045131,13020927905865446237,1248613052575864308,17357212400705688083,1382067527178348301,12931820185015503691,10021126223292499444,11178463741204656351,12471063381465489169,1018977808945193441,1279287426284261925,1314785114351144466,1599092489087488622,72795444020123830,7367348791421375265,7147509897166526049,2407156414650887185,2441422766337036593,1319803640594770831,8133234922816803374,11664057031695207961,12891010883871772203,356117525570981482,1509614556554892790,44770372786205235,5451341211600577776,3144039583700246347,3906844926824328038,333048602600539312,1158534386949437926,6931152196022251571,229736563954429795,3472290938031826483,8133407914737540595,12818146070462425787,1132293626825663028,2315416470481679926,5636752889291672159,16587010550110192095,7142255041215397936,16359311481674917547,16621491222831227680,1005963108918689920,2472030570661668551,15141102918386077472,2341349602667670234,16324688277644800752,16212096788837097712,16069051762933957152,8426247623953755760,1004865804835598818,17356888495266783191,2315413304486404226,65036047671488514,1009374636920594946,16315171862383435777,11457788584642089552,2162009356513644037,72163559572123137,17446406672495936286,1217729001412442909,1302127848579995187,2378201668112162307,5481484439172294912,16224183573089952737,72562274201647600,2157525561264578849,17306796390253764427,580384941500562205,151346736743374593,2091937354309755150,3102700321290441245,7418164156053720623,12837499592149986155,1189195561724412166,7418009143435857392,1004320410589685489,108331657326428168,17439748793052449264,1733305348991803524,7358325915016760064,48141801397022848,76001409979580774,16145730179494387201,275896113781833974,4696692565380030272,4691659082873224001,359747783044776161,12805054123268248095,17411183209163395508,6780373617339326855,1360328988179700095,12817034730359139174,6922030852935775262,148061395488269996,1476627511866556686,6957619149494345873,2162587660940928684,16611841644309646769,11475633726492142259,9081761538144349720,7304391940761821460,7688742224775873806,13683675164245614350,18226078270746873450,16073925416168989664,11174416796270729520,1093823650917783935,17482420909004161541,2008617657373417696,662274484812509728,1153253562185277726,16146495448881828320,130727398098657296,5899833621275676462,12245815886924876191,17359717481541923552,17636623674362502069,436298040091892765,16164015019644880638,3666107917368613649,16202247081685947104,2159689186928357809,714923977004408732,16168732641837581870,12762644037070020657,6919378125835533837,16069050307325635424,6919218282606058689,12745292912603324896,361801312123225610,27554919990906965,1157075319420270086,207724263458827115,434140405794472032,434041012779421190,1156613654727820982,7984625324729938139,7351672157552115734,6944657702704776800,6199141195652609,6944656204470683873,16213258730467492704,505372791994260993,12245534622553214766,52950242330013920,7894826372614325204,2164736568805324000,504684775281750785,17429061709279490334,3314932583516624909,919261281575297163,5621071846323520576,1157953604272488193,1153450486488080193,16145831223378317328,6312958110687682577,8379992858698859963,1474944220063054660,1492018866757781435,13480917855607921454,13526480098621366513,13969915017620626939,12817608981895426335,1664004271039705364,9286171404954966862,5457116953308804280,13524723157422947089,11225205669807988251,11523337172091084306,16231607362713992396,1782265614007648498,72929284720675854,1156002065353343371,16220542269700256784,16149362914058768384,1153232327366341392,8205876361921015552,3366242938066442961,1319962478287195735,17423168580375943326,274163834291093952,13511044300312086782,18303347412784313524,16189699598152049414,1067880606448242930,16209051017191379486,17441879166540182240,13583101812737314752,973023114371004857,1134357418164883230,1504414421895553548,135404861288947184,1288217514289856814,131413702232591120,2163612385497973006,4472092090969481233,1084817819291357664,17302299738804121884,16149362964771647005,1207230644694833906,15411431106061212975,15861103521807937025,796575481283916256,14410726185058366688,1228354665928678913,72368484725560307,14059698390684922134,4786040988528153,3473152727279732961,72075783459373315,1157708847762178305,16143998453427535902,17515035444098633745,76001411838598685,6920551447958389008,1225015383337014240,13841215368683523840,207564654480076301,1179908334085216254,369823282384340911,16145406936967131422,3593964097217891013,73484626367209628,16220556317726474558,17298723028274851329,12623837149945469197,72125843498807576,1923471360868475137,2175574937940582657,3593892141679583627,10489128729294471424,2158370534846435344,10016061775267684766,1805363649767458447,2537016792248803680,1004309928155946514,3470320325244235801,16070689610627484079,5405181639489749392,841926285948792608,16240247305333186835,16239450226752556530,18308185928047364848,16252151952611087108,1016600985870605880,2225305127037769231,12961734771685188063,12951001850744889599,10021091032990228283,1375032420740306447,2373923744087626526,1733623103640051987,17158138511619120129,12695650648596927505,16227669085000936216,3963262124228866,129181120852439265,1011819940742372849,148619955984928257,16087163395945594896,1216022563080183777,5698203480851747040,1014454727950406429,3320792165330588132,16275743068929268239,12902272788224261657,16256690740114049844,2159163007926283825,243303645514149679,13129682190472326704,11165300900321691242,27268120848834787,6918059267264113334,12745292936896513536,963524177298458122,151674133216813598,148867349843611394,17429516727035294238,1004585196648932064,17369857262337589593,144143440674881738,2306441290339975712,10439068581042856450,1162014606984486918,16222213251679715502,2093628496593096193,8858598135206776849,16091891136838177024,1215991052446339313,12683509840983679232,17440067370035974156,148636384397156565,1156792749772890267,493426273872265328,5148757942950627118,5620686342389297431,8620717514477940481,12736145033336494059,16183565306850909696,10047679469180318127,8596685146114455567,3706715314160472436,10951355133289499504,1040332506723923827,16568866182611310984,9358668045120209376,548751614055842224,1120834354198089735,17870350885014212104,17799197558486118173,17297693814268551176,276690791667531993,17326438952596508432,10585437274767388922,1040839492172122007,10376816945638902656,505308058769520775,12720585432660185007,9349230157735444367,17909006918346508146,13767554615067253005,3459014592369466882,2162068682681531059,14393788741150963,18088876188736961151,135728877397602312,230403821292159024,12725217550316613683,2450806058733547535,1228921822855225120,17370449699379621360,8148347912212976000,10379653687885816125,1226352518607476913,5299135398076818160,10899962211666565967,17334321352343156209,16649272021334126882,17358122977795309073,2015900663826749240,8554911819097747857,5627562272455792337,10490167457018399504,1157585156207382544,1382342470063952249,10510276833219512320,1763283984648179823,15092091347204688663,1808625263288196630,3310165382220264672,16149364984767181040,11821967719148859410,39351533528937489,508358926359535105,4427039602029563908,1154840153222411264,111200757861975743,16221539586932924177,10016214547436670978,74238201666863360,1157442765156584961,135390632314212366,581772493277104958,18305181490365403871,15512463405424383027,1878809491715093459,4935260054519090676,13204829189168002119,16107987508385004420,15640422662207487120,10439095538705080561,17373920750177032030,5627862867116153101,17931378722448924555,16793343673264288045,10077100973329610929,17374063690362253793,13601467628435530029,8238530544952455470,16941996505339978065,583481331415561953,74624614403246849,1162736931096565569,9223619594743273278,16069157656199229712,8149007410108891426,8584953448230975521,1751362723064000018,4468422952378035079,16189043194156941569,1432270683556556945,1011074806730792456,706503329861533916,5701005929516763935,5418713117865729802,49550535132193611,797945966588743454,2512795345873276878,3312960739761860084,514218567401013346,1093819460510474112,17366003861971275272,16154570222462865965,17453844426761351299,15997041092101417104,702297673874565369,15856620199307415408,276690667382231520,12324384668635760897,804334783234609632,11160073746526474720,5729062752111266495,2512933793290182530,16071943903598816767,3310154771552305824,2162713947181271059,9996498726908788792,4105962759987785899,2722065795716909343,16071141509632655368,4105962406956434336,3030342031926963704,1011067041347591936,49543585372217567,17524314300588448779,1288217512967684909,16950988277061735728,1360104687723741472,3665654943958728160,8205949045133152277,1733623108391613151,3593997303922416641,5984738622892933888,3319153892301922613,16149540936941144088,792669830634144400,1004315476458053855,3016170234899918954,3051564516682757625,1004497102560793055,10513329429666597722,11592176790862321904,1004314610439144903,3316567520967589978,9902157704334842,405569160086580491,17787260300857614559,651171938581272979,1320997326848461150,8463903374641438,10378296856714264065,1329091137924316929,5399762139537166,13948171418199855368,1283965835926177557,10655887882270597377,3310650737230405969,1157586950942882114,10448471089910648345,16073726475895904529,3310147526479386930,12253714154008809651,17946292668666926809,12683265608120393954,16069047004857765360,10661912638080879264,16073364677294007701,1215990221954357664,135440012326551457,17296814198518058480,4542231701761315373,693799538007420409,49551281964584433,15998666045833939211,16221119267674856961,72077248076787201,17587733104999562774,4692259197970146421,1781984387796144625,13487740685195553550,11597016831605912545,5628429567954842849,3316339400524115477,3545263096530546177,16168732638834778443,1009666156935552055,1375566073144770049,16137292416991308849,5779772034884304962,1293308535962186464,8931165874941927212,16160520827032433632,16164243722358927615,1009006290815284913,17573143534303645983,18303124962847399968,364525534641654542,12264478197574271310,2165685130454019359,80503209170370645,89511109617119248,1296478007652647198,483781683216179229,6774505656023905566,89511111090789892,1152360620553535774,5903672245629093391,5842664079405027808,1031452055400633756,72140405659927888,3543768448700080369,11591984382218526976,16070548873139265038,4818588083837472416,135440046131072517,12492423597455040769,2139227620813893856,383334807883612190,16235502907844206096,16213308308029783553,16072784879788621315,3311304640176193968,2139506347591401572,4745410662721330608,17298520640823755903,17588443375667714829,16068855624947061549,4818687802845561264,121842383999405570,85008743296942144,2543159627026742787,247141824369909790,215610991852782350,1161419354571812339,7712992709518865632,75999484958414048,11607923684945037281,16153019859655258592,482132154574900722,8076607845648630000,1944995256947570458,16073364664987132183,1155541894452744880,207627575155059563,2162766717894987248,986486427899423595,265957580665196033,482002876867741360,61662652424848859,3316073391053267053,4468149195178356751,8074796644785577995,18304832504361283599,1359823924620142362,4674754969806438656,1504238495002067008,80502599536881136,135573159350760465,16150735173267947822,207452752762217488,16073351498213395342,17376345250407121234,72210692461228484,1012257542066210567,44490698905420033,1155366856601690369,1153204093370449991,17605379085210488848,23975884786536749,7290751721925632011,8723826176828512833,8373589918658950261,17398725733361462772,17816547183630441229,5443646590620745122,10049176414120282897,1544982753548373489,1004613066393469663,17357279187752378219,1886856171408673549,12745058500440416030,1261773878838817156,6561165536807924011,1752708855888994699,3228168470152949233,3319809487921682609,2591489142969143311,5971563698557202657,1085385208415420811,1880042842208001808,6273515250871300417,797427405350240737,18325955097295650833,2846863278136751405,8277940961705382257,14665717572667578193,17870336214163325169,12745362893859514420,4395644045833555456,12889447466417545952,811456534843633162,5971594988027400734,18437867685018466307,16216900412386439184,16172849977602609154,364229779684384784,1157671472416755715,12514947934461222942,4912846715751559904,1009004091736609760,16861849598354907151,16144002778384379377,2161985111063527675,49560349688274689,15339278886989005086,1233425568679136769,16158370177716916704,11608606382916558875,135446835705032176,727911886017792830,796906244569863152,6773611616015353150,9214392681329961473,1215989598422502896,16189034397930237424,1963873327395180561,1009088959756632801,4912865403294900241,12817262201847804928,3311271918853754376,1576278561830010982,12325806827701153265,2167641952741232657,1851224920897760756,1009053710422179950,4746811636747591937,676348156122625028,1157442700861038609,76743909912609808,16095894415750488545,16087309828175693058,7052742595351288674,770362243603785222,12744909937522532358,16073582563081510665,1360257571647393378,8003179117529657374,3536649594680836376,1264131264886095379,17651346306470250768,10019963884235130669,8277360126350727345,5129024068476069010,17357250293700173332,16081818185985570349,8277407075759365040,1782266339783810582,16470353089739487502,1536536567805849073,9740706681446304670,3459012032804042209,2162631632634952371,2176696807334302195,79797060734431713,3545194962427676401,3496755608399569227,10893627165766447408,14631615624949657648,16213208296845155888,3472292563555189248,8277352378395725840,17920306638320898828,4139616454970381190,15505316534097493135,12744924741749575987,12744960326574881787,9725721178134148124,3594208135205293553,3310461779324390219,17609883019375620616,16242001110114596397,13768026388804231410,7290747735096639764,16075649417605593569,4473208223798956674,16228771770848043403,17372089165962745013,12979166176998316813,17387097407679976470,3311470100209195789,5842647445622617176,4723109487158818993,3310450653045842241,1447695160708253048,2179989889236616436,17632122188703971553,1877770240903997229,4472165547827401681,17979178438395748747,16252151968177301549,16145422264392232437,770274074577350803,10534932502019246366,16072794018710161705,1011254793771810480,17307298254757576705,12322042743842936621,3310383417939784160,13007204187420619650,794409451045168036,11601527924118824176,2162009896571732703,306492131189411594,1153501565719601056,72940360563552257,16145651552500224735,16150182042431144096,16189034042235497972,3720224747559006337,9226471831405302002,5906996522999849184,4120213121468010976,16145651552500355807,306250903026666993,651459398367840513,6354003725510631595,1011340358394688409,10419324819570999519,1979664033980519135,3311216208832402143,10583252758878176519,10583398848675372874,13897839073557032445,3310159829730787506,1010144283893419513,8277335053892972596,17582254353237356019,13897838746179152909,13092601642647614979,17583179136990145350,10355169452932475917,5022739554258324995,16157804887588003584,13897842392684039665,16071940451178962690,1886433955371939008,7124424555287941600,16080228773092257805,1932244080122662770,17951718583210733579,17444375808240890144,2508405028482637612,6633222812791537167,10452328007161929473,3240904337287679839,13897827097543388401,1009385799626387461,3241018527868486367,2373590520403274992,1004403931835080944,1090144948785381484,1156546633251486354,16149365169666919952,17370399580578971920,2093628471155607341,2168834040771121169,6393324595850741,16213255530448216321,13898004958802653187,12745215730207743752,5972908940328960268,1217115803342730468,9563409496909569252,1289257709140567371,4975990164826049039,17430423995615691073,4986664443455023661,16081872412113519902,1027423544004659904,3595052503051547173,15052177106920548324,11736174170102359093,2391732685599884339,2543184359128871989,5918928439344055331,4162529690841702158,1005503134421007603,17627420971505763484,6139085987661509933,17558424389802843971,12908200033357363757,13491307698886282751,11244914390009527219,2469678101805403636,18132300971755807455,10251774146476427821,1098386888601042501,16450315407887896134,4692264893147929522,6076733177170517262,4905639646230404894,5773584296286236145,16456427796343037668,16090002795491183539,4703395063867006882,1028349337104435727,1447075147246027073,4692259197970146388,12722635670148956897,3312874382721486360,1277665585725002027,16229616203346076043,16235724338329497074,3320792165324299187,16072807978122484239,3311364350427403954,4819209239154463082,8876023180111667169,1539699681516006904,9814262059419951902,9563476596442314803,3312424237180170827,14703688563049042843,12864582879489743800,10037198740764963465,13021236996505645917,12919502647604618555,3616641961100702180,3165392598193060786,13487701345551759794,5456971091917082274,13424029430540459963,13498612607041712836,11190208448965770164,16121660370878750539,18062551482635107776,13520278540112336941,13236887562623758779,5425636492296565945,13020728634040300255,12374444878752101563,11600060591136881178,17992132006288009402,11584067461451541293,3310633613369129915,9431456091093555740,5441672953400623928,9309367809761551544,5425451390202987231,13022737837726064011,1386033299694369716,15580536124302775474,3312583264625757694,13020833734000751272,11687461994552511284,2497723932420607482,13498610092114295451,13500583643515321268,13524561175835107764,5457161308515204020,13022638532682795819,8948084775421275065,1291325627083857595,1995582112386038287,18139290642565871035,17488243433758522381,10028938795293587501,5457161307436043163,13025218586795031371,13545717107621411764,11253917919226075982,2473921031446381279,1519171103699637521,13477864230046602286,1530684132059455713,3321882881174915854,16237694719000568219,14041957668251112914,3680318433664110108,3319686248994517845,12919473700226792981,16237132293785071124,16544586702360999249,17502036764999023037,18172833535905359267,12948897572920984877,16946475515322299321,4548137812653957019,16081880731511772090,5972087913596394146,11172899270743376609,1277665585724992426,16281041878300615115,1016609418766270689,5844000157075693899,5844444020881838561,8061815935651959009,17996299309444635824,16270117126471261229,2216579232084087129,1212276577222471189,1032116921104666097,16092103497879981675,2093607242328569250,16095199723342847765,17357374278812430514,16225892011395325197,12812987003135405553,14042147969186193180,16126012315003530736,3310476347614106064,11179289832261021981,1234702677526325282,3607701413177740978,12745766044777320498,770374930880740910,3617008566178591403,136624562]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w0,w2,w3,w1,w15,w4,w5,w35],[w23,w0,w2,w3,w1,w4,w5,w35],[w22,w0,w2,w3,w1,w4,w5,w35],[w13,w0,w2,w3,w1,w5,w35],[w0,w85,w2,w3,w1,w4,w5],[w0,w2,w3,w24,w1,w4,w5],[w216,w0,w2,w3,w1,w4,w5],[w74,w0,w2,w3,w1,w5],[w0,w119,w2,w3,w1,w4,w5],[w0,w2,w3,w1,w197,w4,w5],[w0,w2,w3,w16,w1,w4,w5],[w52,w0,w27,w2,w3,w1,w4,w5],[w52,w0,w2,w3,w1,w15,w4,w5],[w52,w23,w0,w2,w3,w1,w4,w5],[w52,w22,w0,w2,w3,w1,w4,w5],[w52,w13,w0,w2,w3,w1,w5],[w0,w2,w402,w3,w1,w4,w5],[w67,w0,w2,w3,w1,w4,w5],[w23,w0,w27,w3,w1,w4,w5],[w0,w27,w3,w1,w15,w4,w5],[w13,w0,w27,w2,w3,w1,w5],[w0,w27,w2,w3,w12,w1,w4],[w6,w0,w27,w2,w3,w1,w4,w5],[w6,w0,w27,w2,w3,w1,w4],[w34,w0,w2,w3,w1,w4,w5],[w225,w0,w2,w3,w1,w4,w5],[w0,w2,w3,w12,w1,w15,w4],[w6,w0,w2,w3,w1,w15,w4,w5],[w6,w0,w2,w3,w1,w15,w4],[w93,w0,w2,w3,w1,w5],[w163,w0,w2,w3,w1,w4],[w23,w0,w105,w2,w3,w1,w4,w5],[w0,w105,w2,w3,w1,w4,w5],[w23,w39,w0,w2,w3,w1,w4,w5],[w39,w0,w2,w3,w1,w4,w5],[w23,w0,w2,w3,w1,w4,w110],[w0,w2,w3,w1,w4,w110],[w23,w0,w2,w3,w1,w199,w4],[w23,w22,w0,w3,w1,w4,w5],[w13,w23,w0,w2,w3,w1,w5],[w23,w0,w2,w3,w12,w1,w4],[w6,w23,w0,w2,w3,w1,w4,w5],[w6,w23,w0,w2,w3,w1,w4],[w0,w154,w2,w3,w1,w4,w5],[w21,w0,w2,w3,w1,w4,w5],[w0,w2,w3,w1,w126,w5],[w22,w0,w2,w3,w12,w1,w4],[w6,w22,w0,w2,w3,w1,w4,w5],[w6,w22,w0,w2,w3,w1,w4],[w13,w0,w136,w2,w3,w1,w5],[w13,w10,w0,w2,w3,w1,w5],[w10,w0,w2,w3,w1,w5],[w13,w0,w2,w3,w1,w416,w5],[w13,w0,w2,w3,w122,w1,w5],[w112,w13,w0,w2,w3,w1,w5],[w13,w0,w2,w3,w12,w1],[w13,w0,w2,w3,w1,w5,w111],[w6,w13,w0,w2,w3,w1,w5],[w6,w13,w0,w2,w3,w1],[w372,w0,w2,w3,w1,w4,w5],[w328,w0,w2,w3,w1,w4,w5],[w0,w2,w3,w412,w1,w4,w5],[w300,w0,w2,w3,w1,w4,w5],[w211,w0,w2,w3,w1,w5],[w0,w243,w2,w3,w1,w4,w5],[w242,w0,w2,w3,w1,w4,w5],[w0,w2,w3,w1,w257,w4,w5],[w0,w2,w3,w58,w1,w4,w5],[w185,w0,w2,w3,w1,w4,w5],[w180,w0,w2,w3,w1,w4,w5],[w0,w388,w2,w3,w1,w4,w5],[w0,w32,w2,w3,w1,w4,w5],[w50,w0,w2,w3,w1,w4,w5],[w0,w41,w2,w3,w1,w4,w5],[w6,w0,w32,w2,w3,w1,w4],[w6,w50,w0,w2,w3,w1,w4],[w6,w0,w2,w97,w3,w1,w4],[w6,w0,w41,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 541) (nx := stop_x_7) (decHints stop_P 5712 [15195088367810037119,17416228368473508882,3364977048382587600,4408460823765978859,10024104371505905712,12324857441782172620,1134991966057860898,13930421195691607244,73696828382257436,18175701246357279180,14971885870692119738,13308719811084095791,16222601533552923176,1089888775563137568,17857018641104317945,3365845345202507021,15050758439775183646,10444598548225658359,2531904837814702815,12745727817171049251,2075802992634572286,6824116795726531563,5974884855639763726,18356302714275303088,12469900886981725485,14703741176288293599,282335674922611404,16999869280846342915,5412177982027139337,5975128665829061811,6063342516997846340,6076818407277351506,5531598825055802676,17378823411610172174,4775703626007260660,14032387356179088418,4630582685399698476,13533562362119063219,3077089578964895043,4629949866140152037,1166738202691660651,12759228667227476273,3489749520612426127,3462764550329907891,5972735239550852912,3534816703158509795,9093843928670416369,13812907491474878945,12759297953639895832,1013502410673427245,2146367841016079071,5971510945665854961,15065581850429440284,10051521964484178198,16071626193619529201,15194948527618341602,7895951637165290649,13703884912293698321,10023527797980332459,4702214183194583775,2799326201698796769,15657163504599371285,10510016822925528598,359740142280302699,5917182014775299589,3311300494076457952,12759824859689836875,1636025290490713421,12615906442693857604,16140388628022890001,1120057227997024290,7867213164912252086,1120012096664428363,1248937563078713110,17515397342844630491,1800051370396541226,2386257859251876632,6931378113904574945,7413838878165106915,2169014357224075745,3601748394405526291,3664541560029176113,1309969011198264081,12889198410390852320,436297971372404245,2441039921843078654,18280425004454714885,1251769734026424679,10454298325486596831,12823206084342648943,15784578701488494262,2069389596798619409,3310320745826546399,14928865360354513839,17430829358127117023,12378989723466333997,10813210806765749215,3476199608181109163,16099024300516928281,17972518896310506499,10860721999506919968,11086487553231092075,3602897328762136849,10378697875831062542,2918738426555676928,1234740060920621096,3364718959871020722,216227958265473822,16212109839785962492,18166662039704829888,4463929230661521345,11664266943500956496,1663852449730867451,15059969513258602719,17361010336535097586,10021370969206230832,1090586973751137039,4995353276748726221,2882323629970105103,14108942100988895,16068984244633516035,1308033056701038066,4766211524633745586,9404094924789440802,15051009123848991970,279201096471744303,216227895380667159,1012950379799686123,16948369982606932459,9240814599360395243,2213724656927636715,1327241036869354017,17429175959216512801,1094641005991463725,17200108104964041507,578767399690326817,13454692639499290674,17775848928085149366,4464515641180028717,5931897277985280656,16085595301995905762,5938930855578403552,17450900946425690914,1004834545023906352,174248756560149294,18304847073051017550,16171080323874990863,647956556046796097,445305210897695201,2165581738293462414,11546652673431691346,2818459460177158007,18304403506832986080,5412821939011846914,12821781337071427107,16090037259546047456,4465846996887026354,16081846510559420592,220116743979469827,229124127196373854,16189136647698123440,1006519542265012322,12961398073588703294,3004431044941319680,1009374829239522784,15997522558035574274,4465633507540123138,3315496216002922960,2463506244997546754,16945270788997521411,144133742824129259,2328325896496553986,16113320775538314754,1431913806308642563,187376581675626496,2657136141084266031,196801559306494175,482413685698993502,99607395822339342,15885891360225930080,3536415812735594976,2825820892460177259,442500512274912223,531537642445473310,17831180150264487710,1431989456544979757,459479441127530502,434034829274514950,1431987717371098630,13650587758103879432,1225084720766651351,1252018364479311878,12906776954796773856,12325806891348295190,27031360728272913,1009088918406438401,4629982995736957099,17302284483790364432,1139676847679987842,9312864553185501229,12889036750478766816,16189805145640394798,940971744605262064,7929188374750696415,4467500484455882994,12685283413417000145,237366083521224202,16070007711549372912,14776305077313341715,1153431814917914575,482481151519270368,11592284261484332368,161566426511965214,4463081589303194592,332987002557165586,17501078509246745406,877623490048467261,16190705505747861002,2584874735454183594,6919327982732333059,27836337323660806,17295549761753626118,2163417083346749741,6198642352308749830,432396211324843269,12780564890404265393,17726637693783694109,3312029651798356525,6946272486390497564,11575946490894028294,16180076694386803936,17437956449684742160,3521955659027337789,770260535184935694,16149384119710770014,1225226492535910684,4098665154094174688,12745468493467355247,2166760131608510746,626009012564793011,1185077765908586512,1157442700861038608,76704396213486352,1005956935907279329,3472522075987566686,11690766291991130624,3882290930681840384,16361023293185188382,14388223067305136,17342089732454145803,10583210693872348685,2584822315037963026,17343418240954668827,17429061266110373389,15149532737132767533,8634208777891143543,495641151681720322,1090960935800927006,16203676447675384579,5405199209442095110,4463405738574995232,16072785279809892387,16081799981788170531,369298528163203296,2543159627026742787,17366161836522594334,10533348748187237901,16229897686108287232,639756340294447106,1166488644652282654,39984773251068128,369377645970862155,5926157530107678129,3317699236283150560,1009666193447847183,16365558640590848771,63933516829701297,3737718301963575054,13022779412041694724,18303451230729154036,16357126833086604038,3882156618234936818,4463314011994251310,17459899600179945714,12339303349619798845,9384922386435810528,3317699233615573216,161568989722445071,2170981359282160142,146364800058663392,1084539706854736574,805590802044805005,1216027025330801328,76000248925994480,2675666017757299214,184921428241547440,4463100357272273406,9456988638609797235,2161925598262196495,4463313593809150466,4470683745369055267,16144065503504764421,1368533931698219556,702298762365705729,12745468493953224208,16221410119454359834,432484193992272689,16145422694503014416,292751636953107120,135390634767675652,13162719894973736462,17311588492849317482,16101906556911482705,8201967457900256307,12348977794609528305,16084938052955239942,8948080160358233234,4465245560740437879,6919218289822654336,6944662802976161264,6944656590939795680,163219289546996999,15545704927152260063,2512833128532672619,16524901056701657099,459479441127530501,434034829274514950,7223198780543227398,17357052450315443792,364560718913086525,16164912208248250126,2243038953320877857,16079701006820192755,9079973927823456736,2319912222762861343,1514702624994243058,4890794038117064720,12324392042385452552,76001865630753248,16145651080053867487,2162028951682155857,14042133538058275666,17440473222568733593,342520527661883441,811738211513503745,2242230420597104430,16145651683497474307,1093813777599839728,7755726754449542667,18022854574741697504,18437924628397469197,5887668520248806896,3838004990402752949,4914416952336856373,17619438737058120763,3677193713462978861,122911427293983748,2457628941457022854,3581542303080255060,12987003921576866587,16446566281140052401,3833437456161682770,6034275882429133237,5988473849478322958,589467035153805749,13306917656902251272,12718195152720605626,6043639063371857393,1982490397156648272,17522938525101701179,3626854084247105016,3581236028938328859,6134150854375223858,1949585939884991778,16203699789698571115,6043579796765651387,16088333367220498866,10961187908179047763,13668195199748258511,16203699927707939761,301160851399912956,6814755310036607711,17415900865138447071,4466692179281821197,16076533133530307520,17418763233159501651,4464564437889306125,6043730910549106565,364234124756865883,16151374063162229534,16081804873755918515,16189053068171881811,16518628517549629536,6125376193298780928,3616444240265872643,16262510602650583090,12803843550512233969,6138286303605894641,229687092937076738,12803980238185825038,48162327396790714,5917979638285578299,16357465132362687006,16372341600164396536,3702011892175417344,17501847988910109152,14356198784726333,37724980002162147,216225562470589019,27209615894655774,17664615302140405254,2666787448231724349,793196643286667858,16079349158266276667,16607067346305586,2667630576364544223,16282008942474705664,5827746519737247058,12961450850405721312,16165176014120570368,6187982789835898354,17358758771906765296,227541590852990525,7758483260920836638,6134149043850752171,168047936265248594,10455415605493797,3665781594078776066,371183491899305987,2307287632082633648,13046373481362612331,16091957425995063302,17778632290228156771,796121043573651005,9159854963923345631,6043572580817059314,17320809940457154235,17296161325863404920,8714478464745386197,16068872255060587231,18306556205758156768,4818073137740016,2162314964660564193,16180893746448773601,48994242698022929,1157537281832128518,1157442765157216480,1009335186189517314,1225012152764588049,16236072718202507744,63333098235980593,2162009708613926929,12325790400018538598,1161964992057114640,2164740346063360258,16256623710339935746,3449863832624954882,80507486391558192,16145651096764658078,3521850436051418608,12339305672106250720,14979023048530863328,7380081565584400401,2383055122459551232,5993717166125355014,440796412209455360,369577745554542081,85744182473330097,6926002623933899009,7724202230361243121,16252151919510110689,2755625952654630192,16074266506108288531,1156879815515445552,1671643697321716494,1607245267211259920,3522319640243150352,3703048730563957661,17380715545205978081,17299979882503463360,16089979052082857789,1011816229078179010,16163665559412932102,225482348695520545,2827680098807648272,4464039057561955833,5410708887945417031,224918138924155615,231499832476777968,3488935319096394544,12732203980927820767,7526604596235943418,12051052710283184825,5418707830996749056,7725559387201958879,337825909997449714,1238730818098049522,1013311092445744642,16221418032026620331,1013327546484318512,1156492765100376336,73574780504863200,72340168808009217,135390633858732145,8461854672163086,2167711233964367889,1225226493063206579,2162009893126410720,1009088918464708676,4629982995736957067,16154444917731626768,5418168236815671314,3954269189918556897,8061461888071905504,16122344680582012944,1013327589982214194,1158856676454632976,279597140080270864,4463315218346127585,4890736838237741008,16272052217586851399,7934532280206104755,1013325378310315540,1013327586023039403,18149790014699277843,4465334546915647794,4465467153293637857,7740413295739148166,4463930567973408535,16073369811940479431,12903711235827047795,3674952766706093588,3593928990860225451,3459694759465025077,482135385962504240,4463595056703680563,220694180891963623,14849231297902027267,1635120160272511967,1190040527957057518,135421410033930256,13164550580213652239,2067681198174707222,3737971464297766670,13430823835496889848,5755915244977041686,16213241756838330608,5886468724911825152,12543947827729989889,4463315495371289311,4890789614578819056,14632595094770935483,12961377448907683041,1635095500756291078,2899740781048623211,1636694388945982176,483783879803723627,13166239086234574206,17374289469627506182,1009106346147182397,7714915110898831361,4464338124725154337,1159024895664984408,806952607723557839,2166463277781398032,17296955974100126464,4463595351461338893,30158664001277032,89491583785763791,17438191412649521376,1004369718505686589,117656877989919]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 228 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w8,w0,w2,w3,w1,w4,w5],[w0,w2,w49,w3,w1,w4,w5],[w18,w0,w2,w3,w1,w4,w5],[w36,w0,w2,w3,w1,w4,w5],[w7,w0,w2,w3,w1,w4,w5],[w0,w2,w3,w1,w30,w4,w5],[w20,w0,w2,w3,w1,w4,w5],[w9,w0,w2,w3,w1,w4,w5],[w11,w0,w2,w3,w1,w5],[w0,w2,w3,w1,w4,w5,w35],[w52,w0,w2,w3,w1,w4,w5],[w0,w27,w2,w3,w1,w4,w5],[w0,w2,w3,w1,w15,w4,w5],[w23,w0,w2,w3,w1,w4,w5],[w22,w0,w2,w3,w1,w4,w5],[w13,w0,w2,w3,w1,w5],[w0,w2,w3,w1,w4,w5,w206],[w112,w0,w2,w3,w1,w4,w5],[w0,w2,w3,w12,w1,w4],[w0,w2,w3,w1,w4,w5,w111],[w6,w0,w2,w3,w1,w4,w5],[w6,w0,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 228) (nx := stop_x_8) (decHints stop_P 2097 [14607661520072421606,1007313183483891194,4752297670197769760,11024301538107585631,12174184115668280307,4445699593151444543,17362236816998318811,213411768473143990,17358631319729535887,14315873338895835922,3904866808419448378,17525264501185966838,1006181423213064964,4235262042581478499,14921547682112861759,6874251383448721655,17358749892178034277,8018321926952873190,12397000641575917263,9155365601452544742,9211253110651756128,12330413436332412513,14957314115852257510,12422650522066809112,2157477715553994214,14922380388384958104,14771157956873166443,1039925993391047142,17415788099613550251,2665021718163033633,16628149598971557727,16293898565903070449,7574476775654146289,7696386990893048304,7693182446754200246,10511380586100043999,4033978278371130616,2247753344427702723,4445699593250545468,7966602136000971483,16361004239147629238,13975632859368965247,7404318160557186924,3908615262665117174,7365134047819603766,7691638949763145643,2288378003236206251,2531907268802507324,2268158296404129615,11664155866876499956,14828887683679153611,2270651350938144202,17638024421712708569,213013737913703225,9294811449806880367,8427817671178784476,2157756214137976927,7884101667483630907,16103166846694317276,17430014340835571633,7893113048120797981,15124170489415589084,15753479340750247926,17358773386938016726,11958817188869854221,14672565639673673807,11477079775065903606,4674462388952241868,13969935173519633413,522213050286892740,13839792485177358143,13863220906475708166,7406949419585399910,7802146359587782879,339445692221888196,13969903097567184703,5133941520121197575,14324193255296123359,2141115022355586841,5507000873550332383,17355894361215463700,17321086188011938006,7656364603805051974,17586446624852668557,16090246306362093632,59074406053183169,517716375396945883,1004318414741315056,18050345876168593316,4682722296102625207,7998393991543582735,1099144256205746180,15559937746711875332,1081044290341630176,4680487977577877252,17415139035700019440,8357448820228943914,16100036474593791852,16077320656511225809,12418384354602578657,10190872860154424492,16714156108448725343,2254367638771595551,15811253274071910857,17358774360612140225,3428925146380659798,5737506736805902024,13937539989404829983,18248831345295292102,2254526182118174586,13983414201250148585,8058080986798184182,2252200133702469317,13470582591316070905,1653078113263895055,18311057122996911679,17714347142471021023,1656391276184952086,1366023303884632543,11597584681609789295,17684224375163957727,10734909353600311258,2161357691050717743,17667161334055556527,6872404078248451848,14325034583423514310,10589867842040303094,5482795749060555884,14178676075320422732,860839399302024182,6155086704109547967,15802246059877221007,14329287898036437727,13773430389030767606,7404318107414316748,14147296022047272044,5777552849973089476,1496250452217224044,7826371716678205915,5482217595155016923,13120916298383278555,12401447508711154941,12805138631690644913,13668809396450622909,1684099144791824845,1630097516313558798,12762461722337023295,1219841208394832669,8012735583018569951,15810994996994553520,5827409152706730769,6155046398544960500,15785414502961175403,17535873461953511923,12345789323956085740,17544599213904825846,2562279847968575211,14218109242346264816,7554336535608036042,343289542788891406,7300580626423198683,10305101123058732534,3906428420069733989,6945973351928950886,1062572071847343787,2524196968730799602,16072901441038251555,16609607437635291057,2517774215232433650,7858580077927267919,16621381041836449630,17797092021577345733,725888578447798500,7622841962268922591,7261141696324171038,2226175068451363614,17294436092612695792,6408659850462682889,777657433874394815,13839113976594429612,2512767526769067321,2512777352143830451,7148609401781535941,18181277345196859307,17361305343860080759,17753808691764601762,7318081460985312525,3311113018085138206,17777130430273042034,12351885273936741645,3310288859963571971,3310398764703399826,3344703267793856178,15145030632972707469,13900038154876469734,43661541889490532,13717699298218588591,11412999995389850097,124102614523978463,3310352378989727967,13641648578365677554,5850985036082646513,13118594508204946143,17655814742250687994,356317990955074349,7691955610155634534,17708681135832195295,7345421512051699655,7777823069090156022,7377791150598532598,7687751076682981291,17884602756026947243,7688742263926526765,16930463328198229774,3665699659652752097,18332666335798034028,6979189969818812929,2143206406812938975,16097323474944290225,301162673387302706,7371507694720458161,10191002583972892081,18283964831142624689,7621175878716830765,17731059719198892814,1635683521376757261,7260116719835749877,3905290339490336246,7904774139644635958,1006015816060558110,3842439191733906214,18280414197467663579,12488749219764031432,14150555568096633055,18410445886134415844,5836118698269478880,6980386985665945517,18019710598818948292,17680586646073868845,12488749930733597485,18074177716796743903,16487149698414368080,72079575937835251,2159582532242640369,14924354218078830827,17427555830230545377,1004592304519992365,9452480602104258694,12709268296902446512,9659641165610223117,986393940505330944,2140561880055000070,15785639903830585563,15786765802691140827,12786895758798233563,13120916298441875229,1930581552011685373,12775827978960351707,15842284485647359421,1085680931450066895,17660503860557486587,1495717471838802200,3313611047225335213,7740546663833591729,15786468778515291989,12750004649278160305,15788970808987177389,14822698458193245377,12775827977877052180,13421535972497808157,18283562116448529917,1089267602995008557,15633891749027439819,17501502995750058447,13471022383032344496,3322930825597427563,3665820114369641231,15472735403393545904,7718357682279739873,463353028459]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 22 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w2,w3,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 22) (nx := stop_x_9) (decHints stop_P 53 [10200004394192338703,18316094539725668575,5520537871398375320,62924557811643743,3418785376489236690,18392503637813356993,16776472522061073650,14479159680405989832,8216953151]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 9852336886876099890
def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [5, 0]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [11, 3]⟩, ⟨.or, [12, 7]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [17, 13]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 4) (p1 := 6) (p2 := 14) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127069__k13

theorem PEqualNP.Outside.V_meta_127069__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9852336886876099890 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9852336886876099890 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127069__k13.upper, PEqualNP.Outside.V_meta_127069__k13.lower⟩
